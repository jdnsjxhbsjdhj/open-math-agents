import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H2_R1
import Mathlib

-- Source: https://github.com/sidequestbob/fonollosa-minimum-modulus (v1.0.0)
-- Credit: Robert Renneson (CC BY 4.0, https://doi.org/10.5281/zenodo.25136977)

section
namespace FormalLayers
open Finset
variable {R : Type}
noncomputable section
open Classical
private def unitRow (r : R) : R → ℝ := fun i => if r = i then 1 else 0
private def Supported (f : (R → ℝ) → ℝ) : Prop :=
  ∃ S : Finset R, ∀ T : Finset R, S ⊆ T → ∀ w : R → ℝ,
    f w = ∑ r ∈ T, w r * f (unitRow r)
private theorem Supported.single (r : R) : Supported (fun w => w r) := by
  refine ⟨{r}, fun T h w => ?_⟩
  have hr : r ∈ T := h (by simp)
  simp [unitRow, mul_ite, hr]
private theorem Supported.zero : Supported (fun _ : R → ℝ => (0 : ℝ)) := by
  exact ⟨∅, by simp⟩
private theorem Supported.add {f g : (R → ℝ) → ℝ} (hf : Supported f) (hg : Supported g) :
    Supported (fun w => f w + g w) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, fun T h w => ?_⟩
  simp only [mul_add, sum_add_distrib]
  exact congrArg₂ (· + ·) (hs T (subset_trans subset_union_left h) w)
    (ht T (subset_trans subset_union_right h) w)
private theorem Supported.smul {f : (R → ℝ) → ℝ} (hf : Supported f) (a : ℝ) :
    Supported (fun w => a * f w) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, fun T h w => ?_⟩
  change a * f w = _
  rw [hs T h w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
private theorem Supported.sum {ι : Type} (s : List ι) (f : ι → (R → ℝ) → ℝ)
    (hf : ∀ i, Supported (f i)) :
    Supported (fun w => (s.map fun i => f i w).sum) := by
  induction s with
  | nil => exact Supported.zero
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf i).add ih
end
private def weights (eqn : R → Bool) (y : R → ℤ) (r : R) : ℤ :=
  if eqn r then y r else max 0 (y r)
private noncomputable def Meets (eqn : R → Bool) (f : (R → ℝ) → ℝ) : Prop :=
  ∀ r, if eqn r then f (unitRow r) = 0 else f (unitRow r) ≤ 0
private theorem Meets.weighted {eqn : R → Bool} {f : (R → ℝ) → ℝ}
    (h : Meets eqn f) (hf : Supported f) (y : R → ℤ) :
    f (fun r => (weights eqn y r : ℝ)) ≤ 0 := by
  obtain ⟨s, hs⟩ := hf
  rw [hs s (Finset.Subset.refl _)]
  refine Finset.sum_nonpos fun r _ => ?_
  specialize h r
  by_cases e : eqn r = true
  · simp [e] at h
    simp [h]
  · simp [e] at h
    apply mul_nonpos_of_nonneg_of_nonpos _ h
    have hp : 0 ≤ weights eqn y r := by simp [weights, e]
    exact_mod_cast hp
private structure Term (R : Type) where
  row : R
  numerator : ℤ
  denominator : ℕ := 1
private abbrev Col (R : Type) := List (Term R)
private noncomputable def evalCol (a : Col R) (w : R → ℝ) : ℝ :=
  (a.map fun t => (t.numerator : ℝ) / t.denominator * w t.row).sum
private theorem supported_col (a : Col R) : Supported (evalCol a) :=
  Supported.sum a (fun t w => (t.numerator : ℝ) / t.denominator * w t.row)
    fun t => (Supported.single t.row).smul _
private def floorTerm (w : R → ℤ) (t : Term R) : ℤ :=
  (t.numerator * w t.row) / (t.denominator : ℤ)
private def floorCol (w : R → ℤ) : Col R → ℤ
  | [] => 0
  | t :: ts => floorTerm w t + floorCol w ts
private theorem floorTerm_le (w : R → ℤ) (t : Term R) :
    (floorTerm w t : ℝ) ≤ (t.numerator : ℝ) / t.denominator * (w t.row : ℝ) := by
  by_cases h : t.denominator = 0
  · simp [floorTerm, h]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  unfold floorTerm
  exact_mod_cast Int.ediv_mul_le (t.numerator * w t.row)
    (show (t.denominator : ℤ) ≠ 0 from by exact_mod_cast h)
private theorem floorCol_le (w : R → ℤ) (a : Col R) :
    (floorCol w a : ℝ) ≤ evalCol a (fun r => w r) := by
  induction a with
  | nil => simp [floorCol, evalCol]
  | cons t ts ih =>
    rw [floorCol, Int.cast_add]
    simp only [evalCol, List.map_cons, List.sum_cons]
    exact add_le_add (floorTerm_le w t) ih
end FormalLayers
end

section
namespace FormalLayers
private def quad {α : Type} [Ring α] (c b a y : α) : α := c + b*y + a*(y*(y-1))
private theorem nonneg_prod (y : ℕ) :
    0 ≤ (y : ℝ) * ((y : ℝ)-1) := by
  cases y with
  | zero => simp
  | succ k =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    positivity
private theorem quad_vertex (c b a k y : ℤ) (ha : 0 ≤ a)
    (hl : b+2*a*(k-1) ≤ 0) (hr : 0 ≤ b+2*a*k) :
    quad c b a k ≤ quad c b a y := by
  have hh : 0 ≤ (y-k)*(b+a*(y+k-1)) := by
    rcases lt_trichotomy y k with h | h | h
    · refine mul_nonneg_of_nonpos_of_nonpos (by omega) ?_
      nlinarith only [hl, mul_nonneg ha (show 0 ≤ k-1-y from by omega)]
    · simp [h]
    · refine mul_nonneg (by omega) ?_
      nlinarith only [hr, mul_nonneg ha (show 0 ≤ y-1-k from by omega)]
  rw [← sub_nonneg]
  convert hh using 1
  unfold quad
  ring
private def quadBound (c b a : ℤ) (stop : ℕ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ b then c
  else
    let k := (2*a-1-b) / (2*a)
    if 0 ≤ a ∧ b+2*a*(k-1) ≤ 0 ∧ 0 ≤ b+2*a*k then quad c b a k
    else c + min 0 b*stop + min 0 a*(stop*stop)
private theorem rough_term (a t u : ℤ) (ht : 0 ≤ t) (hu : t ≤ u) :
    min 0 a*u ≤ a*t := by
  calc
    _ ≤ min 0 a*t := mul_le_mul_of_nonpos_left hu (min_le_left _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) ht
private theorem quadBound_le (c b a : ℤ) (stop y : ℕ) (h : y ≤ stop) :
    quadBound c b a stop ≤ quad c b a (y : ℤ) := by
  have ht : 0 ≤ (y : ℤ)*((y : ℤ)-1) := by
    cases y with
    | zero => simp
    | succ y =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      positivity
  unfold quadBound
  split
  · rename_i h
    exact le_trans (le_add_of_nonneg_right (mul_nonneg h.2 (Int.natCast_nonneg y)))
      (le_add_of_nonneg_right (mul_nonneg h.1 ht))
  · dsimp only
    split
    · rename_i h'
      exact quad_vertex _ _ _ _ _ h'.1 h'.2.1 h'.2.2
    · have h' : (y : ℤ) ≤ stop := by exact_mod_cast h
      have hs : (y : ℤ)*((y : ℤ)-1) ≤ (stop : ℤ)*stop :=
        (mul_le_mul_of_nonneg_left (show (y : ℤ)-1 ≤ y from by omega)
          (Int.natCast_nonneg y)).trans (mul_self_le_mul_self (Int.natCast_nonneg y) h')
      exact add_le_add (add_le_add le_rfl (rough_term b _ _ (Int.natCast_nonneg y) h'))
        (rough_term a _ _ ht hs)
variable {R V : Type}
private inductive Block (R V : Type) where
  | scalar (var : V) (column : Col R)
  | run (start count : ℕ) (var : ℕ → V) (constant linear quadratic : Col R)
private def Bounded (x : V → ℝ) : Prop := ∀ v, 0 ≤ x v ∧ x v ≤ 1
private noncomputable def Block.value (x : V → ℝ) (w : R → ℝ) : Block R V → ℝ
  | .scalar v c => x v * evalCol c w
  | .run start count v c b a => ((List.range' start count).map fun y =>
      x (v y) * quad (evalCol c w) (evalCol b w) (evalCol a w) (y : ℝ)).sum
private def Block.lower (w : R → ℤ) : Block R V → ℤ
  | .scalar _ c => min 0 (floorCol w c)
  | .run start count _ c b a =>
    count * min 0 (quadBound (floorCol w c) (floorCol w b) (floorCol w a) (start+count))
private theorem Block.supported (x : V → ℝ) (g : Block R V) :
    Supported (fun w => value x w g) := by
  cases g with
  | scalar v c => exact (supported_col c).smul (x v)
  | run s k v c b a =>
    simp only [value, quad, mul_comm (evalCol b _) _, mul_comm (evalCol a _) _]
    apply Supported.sum
    intro i
    exact (((supported_col c).add ((supported_col b).smul _)).add
      ((supported_col a).smul _)).smul _
private theorem var_bound {x c : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    {a : ℤ} (ha : (a : ℝ) ≤ c) :
    (↑(min 0 a) : ℝ) ≤ x*c := by
  have h0 : min 0 a ≤ 0 := min_le_left _ _
  have h1 : min 0 a ≤ a := min_le_right _ _
  calc
    _ = 1 * (↑(min 0 a) : ℝ) := (one_mul _).symm
    _ ≤ x * (↑(min 0 a) : ℝ) :=
      mul_le_mul_of_nonpos_right hx.2 (by exact_mod_cast h0)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast h1) ha) hx.1
private theorem sum_floor {ι : Type} (f : ι → ℝ) (s : List ι) (c : ℝ)
    (h : ∀ i ∈ s, c ≤ f i) :
    (s.length : ℝ)*c ≤ (s.map f).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      List.map_cons, List.sum_cons]
    exact add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
private theorem Block.lower_le {x : V → ℝ} (hx : Bounded x) (w : R → ℤ) (g : Block R V) :
    (lower w g : ℝ) ≤ value x (fun r => w r) g := by
  cases g with
  | scalar v c => exact var_bound (hx v) (floorCol_le w c)
  | run s k v c b a =>
    simp only [lower, value, Int.cast_mul, Int.cast_natCast]
    conv_lhs =>
      lhs
      rw [← List.length_range' (s := s) (n := k) (step := 1)]
    refine sum_floor _ _ _ ?_
    intro y hy
    apply var_bound (hx (v y))
    have hys : y ≤ s+k := by
      obtain ⟨i, hi, hiy⟩ := List.mem_range'.mp hy
      simp only [one_mul] at hiy
      omega
    have hh := quadBound_le (floorCol w c) (floorCol w b) (floorCol w a) _ _ hys
    apply le_trans (show (_ : ℝ) ≤ (quad (floorCol w c) (floorCol w b)
      (floorCol w a) (y : ℤ) : ℤ) by exact_mod_cast hh)
    simp only [quad, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast]
    exact add_le_add (add_le_add (floorCol_le w c)
      (mul_le_mul_of_nonneg_right (floorCol_le w b) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_right (floorCol_le w a) (nonneg_prod _))
private structure System (R V : Type) where
  eqn : R → Bool
  fixed : Col R
  blocks : List (Block R V)
private noncomputable def System.eval (s : System R V) (x : V → ℝ) (w : R → ℝ) : ℝ :=
  evalCol s.fixed w + (s.blocks.map (Block.value x w)).sum
private noncomputable def System.Feasible (s : System R V) (x : V → ℝ) : Prop :=
  Bounded x ∧ Meets s.eqn (s.eval x)
private def blockSum (w : R → ℤ) : List (Block R V) → ℤ
  | [] => 0
  | g :: gs => Block.lower w g + blockSum w gs
private def System.score (s : System R V) (y : R → ℤ) : ℤ :=
  let w := weights s.eqn y
  floorCol w s.fixed + blockSum w s.blocks
private theorem blockSum_le {x : V → ℝ} (hx : Bounded x) (w : R → ℤ)
    (gs : List (Block R V)) :
    (blockSum w gs : ℝ) ≤ (gs.map (Block.value x (fun r => w r))).sum := by
  induction gs with
  | nil => simp [blockSum]
  | cons g gs ih =>
    simp only [blockSum, Int.cast_add, List.map_cons, List.sum_cons]
    exact add_le_add (Block.lower_le hx w g) ih
private theorem System.refute (s : System R V) (y : R → ℤ) (hp : 0 < s.score y) :
    ∀ x, ¬s.Feasible x := by
  rintro x ⟨hx, h⟩
  have hs : Supported (s.eval x) :=
    (supported_col s.fixed).add (Supported.sum s.blocks
      (fun g w => Block.value x w g) fun g => g.supported x)
  have he := h.weighted hs y
  have hl : (s.score y : ℝ) ≤ 0 :=
    le_trans (by
      unfold score eval
      rw [Int.cast_add]
      exact add_le_add (floorCol_le _ _) (blockSum_le hx _ _)) he
  exact (not_lt_of_ge hl) (by exact_mod_cast hp)
end FormalLayers
end

section
namespace FormalLayers
private def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0
private theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
private def pairs (n : ℕ) : ℕ := n*(n-1)/2
private theorem pairs_eq (n : ℕ) : pairs n = n.choose 2 :=
  (Nat.choose_two_right n).symm
private inductive Var where
  | p (m j : ℤ)
  | mass (m j : ℤ) (t r : ℕ)
  | exchange (t r : ℕ)
  | tri
  | U (s : ℕ)
  | q (k : ℕ)
  | vacancy (s x : ℕ)
  | Z (s x y : ℕ)
  deriving Repr
private inductive Limit where
  | separation | twos | threes | mass | slope | proper | properSep | endpoint | joint
  deriving Repr
private inductive Row where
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
private def Row.eqn : Row → Bool
  | .total | .helpers | .rank .. | .plain .. | .triple .. | .moment .. | .uses .. => true
  | _ => false
private abbrev C := Col Row
private abbrev Part := Block Row Var
private def e (row : Row) (num : ℤ) (den : ℕ := 1) : Term Row := ⟨row, num, den⟩
private def classes : List (ℤ × ℤ) :=
  [(-1,-2), (-1,0), (-1,1), (-1,2), (-1,3), (-1,4), (-1,5),
    (0,0), (0,1), (1,0), (1,1), (1,2), (1,3), (1,4), (2,-2), (2,0)]
private def higherClasses : List (ℤ × ℤ) := classes.filter fun p => decide (p.1 ≤ 0)
private def ranks (n : ℕ) : List (ℕ × ℕ) :=
  [0,1,2].flatMap fun t =>
    (List.range' 1 ((n+t-2)/2)).map fun r => (t,r)
private def classLimits (m j : ℤ) : C :=
  let r := Row.cap m j
  if m = 0 then
    [e (r .separation) (-1), e (r .twos) (-1), e (r .threes) (j-3),
     e (r .mass) (-67) 1024, e (r .slope) (-137) 2048]
  else if m = -1 then
    [e (r .separation) (-1), e (r .twos) (if 3 ≤ j then -2 else -3),
     e (r .mass) (-67) 256, e (r .slope) (-137) 512] ++
    (if j ≤ 0 then [] else
      [e (r .proper) (if j = 1 then -9 else -1)
        (if j = 1 then 64 else 2^(j.toNat+2)), e (r .properSep) (-1)] ++
      (if 2 ≤ j then [e (r .endpoint) (-9) 64, e (r .joint) (-9) 64,
        e (r .joint) (-1) (2^(j.toNat+2))] else []))
  else []
private def incidences (n : ℕ) (i4 i5 i6 : ℤ) : C :=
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
private def pairTerms (n : ℕ) (m j : ℤ) : C :=
  let d : ℤ := pairs n
  let v (k : ℤ) : ℤ := if m = -1 ∧ j = k then 1 else 0
  let b (k : ℤ) : ℤ := if m = 1 ∧ j = k then 1 else 0
  [e .total 1, e .helpers (↑j.natAbs - if m = 0 then 2 else 0)] ++
  (if m = 2 then [e .orderThree d] else []) ++
  classLimits m j ++
  (if 0 ≤ m then [e (.rank m.toNat 1) 1 4] else []) ++
  (if (m = 0 ∨ m = 1) ∧ j = 1 then [e .siblings (-1)] else []) ++
  (if 3 ≤ j then [e .domain 1] else if j = 2 then [e .domain 1 3] else []) ++
  [e .triangle (-b 2), e .isolated (-3*(v 4-b 4))] ++
  (if 2 ≤ j ∧ j ≤ 4 then [e (.last j.toNat) (b j - v j)] else []) ++
  incidences n (v 3-b 3+2*b 2) (v 4-b 4+2*b 3) (v 5+2*b 4) ++
  (if n ≤ 7 then [e .small (3*(v 4-b 4)+b 3)] else []) ++
  (if 10 ≤ n ∧ n ≤ 12 then [e .pathMin (-d*b 4), e .pathMax (d*b 4)] else []) ++
  (if n = 10 then [e .three (d*v 2)] else []) ++
  (if n = 12 then [e .tail12 (-10*d*b 4) (2^n)] else [])
private def triTerms (n : ℕ) : C :=
  [e .triangle 1, e .isolated 2, e (.last 2) (-1)] ++
  incidences n (-2) 1 0 ++
  (if n ≤ 7 then [e .small (-2)] else []) ++
  (if n = 7 then [e .tail7x 21 (2^n), e .tail7y 7 (2^n)] else [])
private def massLimits (m j : ℤ) (t r : ℕ) : C :=
  let f := Row.cap m j
  let h := if m = 0 then 1 else 0
  let sep := binom (2*r-t-2*h) (r-h-(if t = 2 then 1 else 0))
  [e (f .separation) (4^r) sep] ++
  (if r = 2 then [e (f .twos) 16] else []) ++
  (if m = 0 then
    if r = 2 then [e (f .threes) 32, e (f .mass) 137 192, e (f .slope) 137 192]
    else if r = 3 then [e (f .threes) 64, e (f .mass) 1, e (f .slope) 35 32]
    else [e (f .mass) 1, e (f .slope) 1]
  else
    [e (f .mass) 1, if r = 2 then e (f .slope) 35 32 else e (f .slope) 1] ++
    (if 1 ≤ j ∧ t = 0 then
      [e (f .proper) 1, e (f .properSep) (4^r) (binom (2*r-j.toNat) r)] else []) ++
    (if 2 ≤ j then [e (f .joint) 1] ++
      (if t = 2 ∨ r < j.toNat then [e (f .endpoint) 1] else []) else []))
private def massTerms (m j : ℤ) (t r : ℕ) : C :=
  [e (.rank t r) 1] ++ massLimits m j t r ++
  (if m = 0 ∧ j = 1 ∧ r = 2 then [e .siblings 32] else []) ++
  (if m = -1 ∧ 2 ≤ j ∧ j ≤ 4 ∧ t = 0 then [e (.last j.toNat) (2^(j.toNat+2))] else [])
private def massAllowed (m j : ℤ) (t r : ℕ) : Prop :=
  r ≥ 2 ∧ (t ≠ 0 ∨ (j ≠ -2 ∧ r ≥ j.toNat ∧ ¬(m = 0 ∧ j = 1)))
private instance (m j : ℤ) (t r : ℕ) : Decidable (massAllowed m j t r) := by
  unfold massAllowed
  infer_instance
private def massBlocks (n : ℕ) : List Part :=
  higherClasses.flatMap fun p =>
    ((ranks n).filter fun z => decide (massAllowed p.1 p.2 z.1 z.2)).map fun z =>
      .scalar (.mass p.1 p.2 z.1 z.2) (massTerms p.1 p.2 z.1 z.2)
private def profileBlocks (n : ℕ) : List Part :=
  (.scalar .tri (triTerms n)) ::
  ((classes.map fun p => .scalar (.p p.1 p.2) (pairTerms n p.1 p.2)) ++ massBlocks n)
private def profileConstant (n : ℕ) : C :=
  let d := pairs n
  [e .total (-1), e .orderThree (-1), e .siblings (-2) d, e .domain (-(n : ℤ)) d,
   e .five (-5*↑(n/5)) d, e .six (-6*↑(n/6)) d] ++
  (if n ≤ 13 then [e .together (-30*↑(n/5)) d] else []) ++
  (if n ≤ 14 then [e .oneSix (-6) d] else []) ++
  (if n ≤ 12 then [e .excludeFive (-5*↑(n/5)) d] else []) ++
  (if n = 10 then [e .four (-8), e .three (-30)] else [])
end FormalLayers
end

section
namespace Research
namespace Modulus
open Finset
private def Valid {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, (∑ a ∈ A, m a) = A.card →
    (∑ a ∈ A, m a • a) = (∑ a ∈ A, a) → ∀ a ∈ A, m a = 1
private def threshold (n : ℕ) := 2 ^ n - 2 ^ (Nat.log 2 n)
private def MinimumConjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 0 < N → N < threshold n →
    ∀ A : Finset (ZMod N), A.card = n → ¬ Valid A
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}
private def tupleValid (b : Fin k → G) : Prop :=
  ∀ m : Fin k → ℕ, (∑ i, m i) = k →
    (∑ i, m i • b i) = ∑ i, b i → ∀ i, m i = 1
end Modulus
end Research
end

section
namespace Research.Modulus
open Finset
private theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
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
private theorem subword_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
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

section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
private def wordVal (w : Multiset G) : G × ℕ := (w.sum, w.card)
private def Supported (A : Finset G) (w : Multiset G) : Prop :=
  ∀ x ∈ w, x ∈ A
private def UniqueSums (A : Finset G) : Prop :=
  ∀ {v w : Multiset G}, v ≤ A.val → Supported A w → wordVal v = wordVal w → v = w
private theorem unique_of_valid {M : ℕ} {A : Finset (ZMod M)}
    (hv : Research.Modulus.Valid A) : UniqueSums A := by
  intro v w hsub hw h
  exact (Research.Modulus.subword_eq_of_valid hv hsub hw
    (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm).symm
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}
omit [DecidableEq G] in
private lemma val_cons_word (a : G) (w : Multiset G) :
    wordVal (a ::ₘ w) = wordVal w + (a,1) := by
  ext <;> simp [wordVal, add_comm]
omit [DecidableEq G] in
private lemma val_add_word (w v : Multiset G) : wordVal (w+v) = wordVal w + wordVal v := by
  simp [wordVal, Prod.mk_add_mk]
private lemma val_complement (h : S ⊆ A) :
    wordVal (A\S).val + wordVal S.val = wordVal A.val := by
  ext
  · simp only [wordVal, Prod.fst_add, sum_val]
    exact sum_sdiff h
  · exact card_sdiff_add_card_eq_card h
section
omit [AddCommGroup G] [DecidableEq G]
private lemma Supported.of_sub (h : S ⊆ A) : Supported A S.val := fun _ hx => h hx
private lemma Supported.of_le (h : w ≤ A.val) : Supported A w :=
  fun _ hx => Multiset.mem_of_le h hx
private lemma Supported.cons (ha : a ∈ A) (h : Supported A w) : Supported A (a ::ₘ w) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx
private lemma Supported.add (h : Supported A w) (g : Supported A v) : Supported A (w+v) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (h x) (g x)
end
omit [DecidableEq G] in
private lemma same_subset (hv : UniqueSums A) (hs : S ⊆ A) (ht : T ⊆ A)
    (e : wordVal S.val = wordVal T.val) : S = T :=
  val_injective (hv (val_le_iff.mpr hs) (Supported.of_sub ht) e)
private def stamp (S : Finset G) (b : G) : G × ℕ := wordVal S.val + (b,1)
private def pivots (A : Finset G) (z : G × ℕ) : Finset G :=
  A.filter fun b => ∃ S : Finset G, S ⊆ A ∧ b ∈ S ∧ stamp S b = z
private def Used (A : Finset G) (a : G) (z : G × ℕ) : Prop :=
  ∃ w : Multiset G, Supported A w ∧ wordVal (a ::ₘ w) = z
private lemma used_of_mem (hw : Supported A w) (ha : a ∈ w) : Used A a (wordVal w) := by
  refine ⟨w.erase a, ?_, by rw [Multiset.cons_erase ha]⟩
  exact fun x hx => hw x (Multiset.mem_of_le (Multiset.erase_le ..) hx)
private lemma pivot_self (hs : S ⊆ A) (hb : b ∈ S) : b ∈ pivots A (stamp S b) :=
  mem_filter.mpr ⟨hs hb, S, hs, hb, rfl⟩
omit [DecidableEq G] in
private lemma stamp_represented (hs : S ⊆ A) (hb : b ∈ S) :
    ∃ w, Supported A w ∧ wordVal w = stamp S b :=
  ⟨b ::ₘ S.val, (Supported.of_sub hs).cons (hs hb), val_cons_word ..⟩
omit [DecidableEq G] in
private lemma stamp_not_subset (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (hw : w ≤ A.val) : wordVal w ≠ stamp S b := by
  intro e
  have eq := hv hw ((Supported.of_sub hs).cons (hs hb)) (e.trans (val_cons_word ..).symm)
  have hn := Multiset.nodup_of_le hw A.nodup
  rw [eq] at hn
  exact (Multiset.nodup_cons.mp hn).1 hb
private def marks (A : Finset G) : Finset (Σ _ : Finset G, G) :=
  A.powerset.sigma fun S => S
private def stamps (A : Finset G) : Finset (G × ℕ) :=
  (marks A).image fun m => stamp m.1 m.2
private lemma mem_stamps : z ∈ stamps A ↔ ∃ S : Finset G, S ⊆ A ∧ ∃ b ∈ S, stamp S b = z := by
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

section
namespace FormalCuts
noncomputable section
private def mu : ℝ := 968/100
private def weight : ℝ := 57/10
private def target : ℝ := 461/100
private def V (x u : ℝ) : ℝ :=
  596/100 - 16*x + 33/2*x^2 + u*(-146/10 + 10*x + 5*x^2)
private def A (x y : ℝ) : ℝ :=
  2196/100 - 65/2*(x+y) + 33/2*(x^2 + x*y + y^2)
private def B (x : ℝ) : ℝ := (1-x)*(-146/10 + 10*x + 5*x^2)
private def Q (x y u t : ℝ) : ℝ :=
  (x^2 - x*y + y - t)*V x u + (y^2 - x*y + x - t)*V y (-u)
private def H (x y u : ℝ) : ℝ :=
  (x-y)*((1-x)*V x u - (1-y)*V y (-u))
private def corr (x y t i : ℝ) : ℝ := (x-t)*(i-x) - (1-x)*(y-t)
private def G4 (x y : ℝ) : ℝ := 40 * A x y - (B x + B y)^2
private def G5 (x y u t : ℝ) : ℝ :=
  (1-t)^2 + (1/50 + (1+u)*x) *
  ((1-t)*(mu*t + weight*u^2 - target + 2*(1-2*t)*Q x y u t) - 20*(1-2*t)*t*u^2)
private def G4pos : Prop := ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ G4 x y
private def G5pos : Prop := ∀ x y u t : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    -1 ≤ u → u ≤ 1 → 0 ≤ t → t ≤ 1/2 → 0 ≤ G5 x y u t
private theorem hdecomp (x y u : ℝ) :
    H x y u = - A x y * (x-y)^2 + u*(x-y)*(B x+B y) := by
  unfold H A B V
  ring
private theorem hbound (x y u : ℝ) (hp : 0 ≤ G4 x y) : H x y u ≤ 10*u^2 := by
  have he : 40*(10*u^2 - H x y u) =
      (20*u-(x-y)*(B x+B y))^2 + G4 x y*(x-y)^2 := by
    rw [hdecomp]
    unfold G4
    ring
  have h : 0 ≤ (20*u-(x-y)*(B x+B y))^2 + G4 x y*(x-y)^2 := by positivity
  linarith only [he, h]
private theorem correction (x y u t i : ℝ) :
    i * H x y u - (1-i) * Q x y u t =
    V x u * corr x y t i + V y (-u) * corr y x t i := by
  unfold H Q corr
  ring
private def slack (u t : ℝ) : ℝ := mu*t + weight*u^2 - target
private def extra (x y u t : ℝ) : ℝ :=
    (1-t)*(slack u t + 2*(1-2*t)*Q x y u t) - 20*(1-2*t)*t*u^2
private def price (x y u e : ℝ) : ℝ := (e + max ((1+u)*x) ((1-u)*y))⁻¹
private theorem price_pos {x y u e : ℝ} (hx : 0 ≤ x) (hu : -1 ≤ u) (he : 0 < e) :
    0 < price x y u e := by
  have hm : 0 ≤ max ((1+u)*x) ((1-u)*y) :=
    le_trans (mul_nonneg (by linarith : 0 ≤ 1+u) hx) (le_max_left _ _)
  unfold price
  positivity
private theorem extra_swap (x y u t : ℝ) : extra y x (-u) t = extra x y u t := by
  unfold extra slack Q
  rw [neg_neg]
  ring
private theorem nonedge_one {x y u t e : ℝ} (hx : 0 ≤ x) (hu : -1 ≤ u) (he : 0 < e)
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
private theorem nonedge (hp : G5pos) {x y u t e : ℝ}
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
private def coeff (u t : ℝ) : ℝ := 20*(1-2*t)*u^2 - (1-t)*slack u t
private def term (x y u t i : ℝ) : ℝ := V x u * corr x y t i
private theorem price_certificate (hp : G4pos) (hq : G5pos) {x y u t i e : ℝ}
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
private theorem term_sum_zero (f : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) (u t : ℝ)
    (hr : ∀ a, ∑ b, f a b = Fintype.card β * x a)
    (hm : ∑ b, y b = Fintype.card β * t) :
    ∑ a, ∑ b, term (x a) (y b) u t (f a b) = 0 := by
  apply sum_eq_zero
  intro a _
  simp only [term, corr, ← mul_sum, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, hr, hm, sub_self, mul_zero]
private theorem graph_of_signs (hp : G4pos) (hq : G5pos)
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

section
namespace FormalCuts
open Finset
noncomputable section
private def cost (n l r : ℝ) : ℝ := n / (2 * (1 + max l r))
private def imbalance (r s : ℝ) : ℝ := (s-r)/(r+s)
private lemma weight_cost {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (l k : ℝ) :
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
private theorem finite_graph_bound (hp : G4pos) (hq : G5pos)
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
private theorem graph_finset_of_signs (hp : G4pos) (hq : G5pos)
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

section
namespace FormalCuts
variable {X : Type}
private noncomputable def step (r : Bool) (z : ℝ) : ℝ := if r then (1+z)/2 else z/2
private theorem cover {z : ℝ} (h : 0 ≤ z) (h' : z ≤ 1) :
    ∃ r : Bool, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ z = step r w := by
  by_cases h0 : z ≤ 1/2
  · exact ⟨false, 2*z, by linarith, by linarith, by simp [step]⟩
  · exact ⟨true, 2*z-1, by linarith, by linarith, by simp [step]⟩
set_option maxHeartbeats 1500000 in
private abbrev C3 (X : Type) := X × X × X × X
set_option maxHeartbeats 1500000 in
private def lift3 (f : X → X) (p : C3 X) : C3 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2)
set_option maxHeartbeats 1500000 in
private def check3 (positive : X → Bool) (p : C3 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2
set_option maxHeartbeats 1500000 in
private def half3 [AddCommMonoid X] (r : Bool) (p : C3 X) : C3 X :=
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
private noncomputable def ev3 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C3 X →+ ℝ where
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
private theorem ev3_check {positive : X → Bool} {g : X →+ ℝ}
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
private theorem ev3_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C3 X) :
    ev3 g z (lift3 f p) = k * ev3 g' z p := by
  simp only [lift3, ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring
set_option maxHeartbeats 1500000 in
private theorem ev3_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C3 X) :
    ev3 g z (half3 r p) = 8 * ev3 g (step r z) p := by
  cases r <;>
    simp only [ev3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half3, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end
set_option maxHeartbeats 1500000 in
private abbrev C4 (X : Type) := X × X × X × X × X
set_option maxHeartbeats 1500000 in
private def lift4 (f : X → X) (p : C4 X) : C4 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2)
set_option maxHeartbeats 1500000 in
private def check4 (positive : X → Bool) (p : C4 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2
set_option maxHeartbeats 1500000 in
private def half4 [AddCommMonoid X] (r : Bool) (p : C4 X) : C4 X :=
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
private noncomputable def ev4 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C4 X →+ ℝ where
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
private theorem ev4_check {positive : X → Bool} {g : X →+ ℝ}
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
private theorem ev4_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C4 X) :
    ev4 g z (lift4 f p) = k * ev4 g' z p := by
  simp only [lift4, ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring
set_option maxHeartbeats 1500000 in
private theorem ev4_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C4 X) :
    ev4 g z (half4 r p) = 16 * ev4 g (step r z) p := by
  cases r <;>
    simp only [ev4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half4, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end
set_option maxHeartbeats 1500000 in
private abbrev C5 (X : Type) := X × X × X × X × X × X
set_option maxHeartbeats 1500000 in
private def lift5 (f : X → X) (p : C5 X) : C5 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2.1,
      f p.2.2.2.2.2)
set_option maxHeartbeats 1500000 in
private def check5 (positive : X → Bool) (p : C5 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2.1 && positive p.2.2.2.2.2
set_option maxHeartbeats 1500000 in
private def half5 [AddCommMonoid X] (r : Bool) (p : C5 X) : C5 X :=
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
private noncomputable def ev5 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C5 X →+ ℝ where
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
private theorem ev5_check {positive : X → Bool} {g : X →+ ℝ}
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
private theorem ev5_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C5 X) :
    ev5 g z (lift5 f p) = k * ev5 g' z p := by
  simp only [lift5, ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring
set_option maxHeartbeats 1500000 in
private theorem ev5_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C5 X) :
    ev5 g z (half5 r p) = 32 * ev5 g (step r z) p := by
  cases r <;>
    simp only [ev5, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half5, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end
set_option maxHeartbeats 1500000 in
private abbrev C6 (X : Type) := X × X × X × X × X × X × X
set_option maxHeartbeats 1500000 in
private def lift6 (f : X → X) (p : C6 X) : C6 X :=
    (f p.1,
      f p.2.1,
      f p.2.2.1,
      f p.2.2.2.1,
      f p.2.2.2.2.1,
      f p.2.2.2.2.2.1,
      f p.2.2.2.2.2.2)
set_option maxHeartbeats 1500000 in
private def check6 (positive : X → Bool) (p : C6 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2.1 && positive p.2.2.2.2.2.1 && positive p.2.2.2.2.2.2
set_option maxHeartbeats 1500000 in
private def half6 [AddCommMonoid X] (r : Bool) (p : C6 X) : C6 X :=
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
private noncomputable def ev6 [AddCommMonoid X] (g : X →+ ℝ) (z : ℝ) : C6 X →+ ℝ where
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
private theorem ev6_check {positive : X → Bool} {g : X →+ ℝ}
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
private theorem ev6_lift (g g' : X →+ ℝ) (f : X → X) (k z : ℝ)
    (h : ∀ a, g (f a) = k * g' a) (p : C6 X) :
    ev6 g z (lift6 f p) = k * ev6 g' z p := by
  simp only [lift6, ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
  ring
set_option maxHeartbeats 1500000 in
private theorem ev6_half (g : X →+ ℝ) (z : ℝ) (r : Bool) (p : C6 X) :
    ev6 g z (half6 r p) = 64 * ev6 g (step r z) p := by
  cases r <;>
    simp only [ev6, AddMonoidHom.coe_mk, ZeroHom.coe_mk, half6, step, map_add,
      Bool.false_eq_true, if_true, if_false, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] <;>
    ring
end
end FormalCuts
end

section
namespace FormalCuts.Two
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
private abbrev Net := (C6 (C6 ℤ))
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
private noncomputable def evaluate (x y : ℝ) : Net →+ ℝ := (ev6 (ev6 (Int.castAddHom ℝ) y) x)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
private def positive : Net → Bool := (check6 (check6 (fun z : ℤ => decide (0 ≤ z))))
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
private theorem cast_pos (z : ℤ) (h : decide (0 ≤ z) = true) :
    0 ≤ Int.castAddHom ℝ z := by
  have hz : 0 ≤ z := of_decide_eq_true h
  change 0 ≤ (z : ℝ)
  exact_mod_cast hz
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
private inductive Tree where
  | leaf
  | cut0 (l r : Tree)
  | cut1 (l r : Tree)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
private def verify : Tree → Net → Bool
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
private theorem correct (tree : Tree) (p : Net) (h : verify tree p = true)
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

section
namespace FormalCuts.Two
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly0 : (C6 ℤ) :=
    (644, 7280, 20811, 22174, 10321, 3578, 631)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly0 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly0 =
    644 + (-1150)*y^3 + (-5929)*y^2 + 3416*y + (-625)*y^6 + (-1250)*y^5 + 5525*y^4 := by
  norm_num [poly0, ev6] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly1 : (C6 ℤ) :=
    (7280, 50418, 113466, 94534, 30936, 16224, 5744)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly1 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly1 =
    7280 + (-750)*y^3 + (-29424)*y^2 + 6738*y + (-3750)*y^6 + (-7500)*y^5 + 33150*y^4 := by
  norm_num [poly1, ev6] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly2 : (C6 ℤ) :=
    (20811, 113466, 195730, 76730, -38820, 13876, 16976)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly2 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly2 =
    20811 + 12250*y^3 + (-59435)*y^2 + (-11400)*y + (-9375)*y^6 + (-18750)*y^5 + 82875*y^4 := by
  norm_num [poly2, ev6] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly3 : (C6 ℤ) :=
    (22174, 94534, 76730, -162690, -225220, -20076, 25584)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly3 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly3 =
    22174 + 32250*y^3 + (-63330)*y^2 + (-38510)*y + (-12500)*y^6 + (-25000)*y^5 + 110500*y^4 := by
  norm_num [poly3, ev6] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly4 : (C6 ℤ) :=
    (10321, 30936, -38820, -225220, -205320, -1764, 28396)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly4 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly4 =
    10321 + 33000*y^3 + (-38685)*y^2 + (-30990)*y + (-9375)*y^6 + (-18750)*y^5 + 82875*y^4 := by
  norm_num [poly4, ev6] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly5 : (C6 ℤ) :=
    (3578, 16224, 13876, -20076, -1764, 45052, 21760)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly5 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly5 =
    3578 + 15100*y^3 + (-13574)*y^2 + (-5244)*y + (-3750)*y^6 + (-7500)*y^5 + 33150*y^4 := by
  norm_num [poly5, ev6] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly6 : (C6 ℤ) :=
    (631, 5744, 16976, 25584, 28396, 21760, 6460)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly6 (y : ℝ) :
    (ev6 (Int.castAddHom ℝ) y) poly6 =
    631 + 2500*y^3 + (-2279)*y^2 + 1958*y + (-625)*y^6 + (-1250)*y^5 + 5525*y^4 := by
  norm_num [poly6, ev6] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly : (C6 (C6 ℤ)) :=
    (poly0, poly1, poly2, poly3, poly4, poly5, poly6)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly (x y : ℝ) :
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
private def witness : Tree :=
    (.cut0 (.cut1 .leaf (.cut1 .leaf .leaf)) (.cut1 (.cut0 .leaf .leaf) (.cut0 (.cut1 (.cut0 (.cut1 .leaf .leaf) .leaf) .leaf) .leaf)))
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
private theorem certified : verify witness poly = true := by decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem sign : G4pos := by
  intro x y hx hx' hy hy'
  have h := correct _ _ certified x y hx hx' hy hy'
  unfold evaluate at h
  rw [eq_poly] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 25)
end FormalCuts.Two
end

section
namespace FormalCuts.Four
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private abbrev Net := (C5 (C4 (C3 (C3 ℤ))))
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private noncomputable def evaluate (x y a v : ℝ) : Net →+ ℝ := (ev5 (ev4 (ev3 (ev3 (Int.castAddHom ℝ) v) a) y) x)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private def positive : Net → Bool := (check5 (check4 (check3 (check3 (fun z : ℤ => decide (0 ≤ z))))))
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
private inductive Tree where
  | leaf
  | cut0 (l r : Tree)
  | cut1 (l r : Tree)
  | cut2 (l r : Tree)
  | cut3 (l r : Tree)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private noncomputable def verify : Tree → Net → Bool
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
private theorem correct (tree : Tree) (p : Net) (h : verify tree p = true)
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

section
namespace FormalCuts.Four
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly000 : (C3 ℤ) :=
    (3093, 11196, 17129, 10218)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly000 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly000 =
    4016*v^2 + 1917*v + 1192*v^3 + 3093 := by
  norm_num [poly000, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly001 : (C3 ℤ) :=
    (6999, 32468, 47987, 26094)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly001 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly001 =
    4048*v^2 + 11471*v + 3576*v^3 + 6999 := by
  norm_num [poly001, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly002 : (C3 ℤ) :=
    (6999, 32468, 47987, 26094)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly002 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly002 =
    4048*v^2 + 11471*v + 3576*v^3 + 6999 := by
  norm_num [poly002, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly003 : (C3 ℤ) :=
    (3093, 11196, 17129, 10218)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly003 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly003 =
    4016*v^2 + 1917*v + 1192*v^3 + 3093 := by
  norm_num [poly003, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly00 : (C3 (C3 ℤ)) :=
    (poly000, poly001, poly002, poly003)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly00 (a v : ℝ) :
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
private def poly010 : (C3 ℤ) :=
    (12372, 49496, 82052, 49096)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly010 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly010 =
    20176*v^2 + 12380*v + 4168*v^3 + 12372 := by
  norm_num [poly010, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly011 : (C3 ℤ) :=
    (27996, 140168, 219036, 117368)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly011 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly011 =
    22688*v^2 + 56180*v + 10504*v^3 + 27996 := by
  norm_num [poly011, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly012 : (C3 ℤ) :=
    (27996, 136328, 205516, 105688)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly012 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly012 =
    16848*v^2 + 52340*v + 8504*v^3 + 27996 := by
  norm_num [poly012, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly013 : (C3 ℤ) :=
    (12372, 45656, 68532, 37416)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly013 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly013 =
    14336*v^2 + 8540*v + 2168*v^3 + 12372 := by
  norm_num [poly013, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly01 : (C3 (C3 ℤ)) :=
    (poly010, poly011, poly012, poly013)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly01 (a v : ℝ) :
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
private def poly020 : (C3 ℤ) :=
    (18558, 77434, 133898, 82524)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly020 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly020 =
    34704*v^2 + 21760*v + 7502*v^3 + 18558 := by
  norm_num [poly020, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly021 : (C3 ℤ) :=
    (41994, 220902, 360254, 196852)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly021 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly021 =
    44432*v^2 + 94920*v + 15506*v^3 + 41994 := by
  norm_num [poly021, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly022 : (C3 ℤ) :=
    (41994, 216222, 339214, 173492)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly022 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly022 =
    32752*v^2 + 90240*v + 8506*v^3 + 41994 := by
  norm_num [poly022, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly023 : (C3 ℤ) :=
    (18558, 72754, 112858, 59164)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly023 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly023 =
    23024*v^2 + 17080*v + 502*v^3 + 18558 := by
  norm_num [poly023, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly02 : (C3 (C3 ℤ)) :=
    (poly020, poly021, poly022, poly023)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly02 (a v : ℝ) :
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
private def poly030 : (C3 ℤ) :=
    (12372, 49964, 86556, 56232)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly030 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly030 =
    23744*v^2 + 12848*v + 7268*v^3 + 12372 := by
  norm_num [poly030, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly031 : (C3 ℤ) :=
    (27996, 143572, 232548, 130776)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly031 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly031 =
    29392*v^2 + 59584*v + 13804*v^3 + 27996 := by
  norm_num [poly031, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly032 : (C3 ℤ) :=
    (27996, 141732, 219028, 111096)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly032 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly032 =
    19552*v^2 + 57744*v + 5804*v^3 + 27996 := by
  norm_num [poly032, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly033 : (C3 ℤ) :=
    (12372, 48124, 73036, 36552)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly033 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly033 =
    13904*v^2 + 11008*v + (-732)*v^3 + 12372 := by
  norm_num [poly033, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly03 : (C3 (C3 ℤ)) :=
    (poly030, poly031, poly032, poly033)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly03 (a v : ℝ) :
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
private def poly040 : (C3 ℤ) :=
    (3093, 15130, 30481, 21186)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly040 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly040 =
    9500*v^2 + 5851*v + 2742*v^3 + 3093 := by
  norm_num [poly040, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly041 : (C3 ℤ) :=
    (6999, 41270, 76043, 46998)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly041 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly041 =
    14500*v^2 + 20273*v + 5226*v^3 + 6999 := by
  norm_num [poly041, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly042 : (C3 ℤ) :=
    (6999, 38270, 64043, 34998)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly042 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly042 =
    8500*v^2 + 17273*v + 2226*v^3 + 6999 := by
  norm_num [poly042, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly043 : (C3 ℤ) :=
    (3093, 12130, 18481, 9186)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly043 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly043 =
    3500*v^2 + 2851*v + (-258)*v^3 + 3093 := by
  norm_num [poly043, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly04 : (C3 (C3 ℤ)) :=
    (poly040, poly041, poly042, poly043)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly04 (a v : ℝ) :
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
private def poly0 : (C4 (C3 (C3 ℤ))) :=
    (poly00, poly01, poly02, poly03, poly04)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly0 (y a v : ℝ) :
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
private def poly100 : (C3 ℤ) :=
    (15465, 56852, 85661, 47634)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly100 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly100 =
    18352*v^2 + 10457*v + 3360*v^3 + 15465 := by
  norm_num [poly100, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly101 : (C3 ℤ) :=
    (94295, 38396, -33597, 153582)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly101 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly101 =
    172496*v^2 + (-244489)*v + 131280*v^3 + 94295 := by
  norm_num [poly101, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly102 : (C3 ℤ) :=
    (-74405, -200164, -647177, -268938)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly102 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly102 =
    (-470064)*v^2 + 23051*v + 252480*v^3 + (-74405) := by
  norm_num [poly102, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly103 : (C3 ℤ) :=
    (74765, -69708, -187919, 81114)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly103 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly103 =
    175792*v^2 + (-294003)*v + 124560*v^3 + 74765 := by
  norm_num [poly103, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly10 : (C3 (C3 ℤ)) :=
    (poly100, poly101, poly102, poly103)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly10 (a v : ℝ) :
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
private def poly110 : (C3 ℤ) :=
    (61860, 242184, 383972, 214088)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly110 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly110 =
    85184*v^2 + 56604*v + 10440*v^3 + 61860 := by
  norm_num [poly110, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly111 : (C3 ℤ) :=
    (377180, 649912, 1275596, 1448984)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly111 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly111 =
    1107312*v^2 + (-481628)*v + 446120*v^3 + 377180 := by
  norm_num [poly111, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly112 : (C3 ℤ) :=
    (-297620, -236328, -1244724, -645096)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly112 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly112 =
    (-1664928)*v^2 + 656532*v + 660920*v^3 + (-297620) := by
  norm_num [poly112, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly113 : (C3 ℤ) :=
    (299060, -196056, -776348, -55992)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly113 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly113 =
    512944*v^2 + (-1093236)*v + 225240*v^3 + 299060 := by
  norm_num [poly113, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly11 : (C3 (C3 ℤ)) :=
    (poly110, poly111, poly112, poly113)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly11 (a v : ℝ) :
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
private def poly120 : (C3 ℤ) :=
    (92790, 371550, 607030, 350180)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly120 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly120 =
    142300*v^2 + 93180*v + 21910*v^3 + 92790 := by
  norm_num [poly120, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly121 : (C3 ℤ) :=
    (565770, 1326090, 3090810, 3123420)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly121 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly121 =
    2135940*v^2 + (-371220)*v + 792930*v^3 + 565770 := by
  norm_num [poly121, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly122 : (C3 ℤ) :=
    (-446430, 431130, 318530, 261100)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly122 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly122 =
    (-1883020)*v^2 + 1770420*v + 820130*v^3 + (-446430) := by
  norm_num [poly122, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly123 : (C3 ℤ) :=
    (448590, 148590, -125250, 223860)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly123 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly123 =
    923340*v^2 + (-1197180)*v + 49110*v^3 + 448590 := by
  norm_num [poly123, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly12 : (C3 (C3 ℤ)) :=
    (poly120, poly121, poly122, poly123)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly12 (a v : ℝ) :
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
private def poly130 : (C3 ℤ) :=
    (61860, 233656, 373888, 228032)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly130 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly130 =
    92156*v^2 + 48076*v + 25940*v^3 + 61860 := by
  norm_num [poly130, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly131 : (C3 ℤ) :=
    (377180, 687128, 1713744, 2176416)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly131 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly131 =
    1471028*v^2 + (-444412)*v + 772620*v^3 + 377180 := by
  norm_num [poly131, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly132 : (C3 ℤ) :=
    (-297620, 63688, -338176, -32064)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly132 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly132 =
    (-1358412)*v^2 + 956548*v + 667420*v^3 + (-297620) := by
  norm_num [poly132, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly133 : (C3 ℤ) :=
    (299060, 58216, -318032, -156448)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly133 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly133 =
    462716*v^2 + (-838964)*v + (-79260)*v^3 + 299060 := by
  norm_num [poly133, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly13 : (C3 (C3 ℤ)) :=
    (poly130, poly131, poly132, poly133)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly13 (a v : ℝ) :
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
private def poly140 : (C3 ℤ) :=
    (15465, 68938, 129669, 87306)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly140 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly140 =
    38188*v^2 + 22543*v + 11110*v^3 + 15465 := by
  norm_num [poly140, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly141 : (C3 ℤ) :=
    (94295, 457054, 1385627, 1317398)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly141 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly141 =
    754404*v^2 + 174169*v + 294530*v^3 + 94295 := by
  norm_num [poly141, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly142 : (C3 ℤ) :=
    (-74405, 300894, 859247, 739678)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly142 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly142 =
    34244*v^2 + 524109*v + 255730*v^3 + (-74405) := by
  norm_num [poly142, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly143 : (C3 ℤ) :=
    (74765, 24778, -56711, -34414)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly143 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly143 =
    118028*v^2 + (-199517)*v + (-27690)*v^3 + 74765 := by
  norm_num [poly143, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly14 : (C3 (C3 ℤ)) :=
    (poly140, poly141, poly142, poly143)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly14 (a v : ℝ) :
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
private def poly1 : (C4 (C3 (C3 ℤ))) :=
    (poly10, poly11, poly12, poly13, poly14)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly1 (y a v : ℝ) :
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
private def poly200 : (C3 ℤ) :=
    (30930, 118410, 181390, 96580)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly200 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly200 =
    37360*v^2 + 25620*v + 2670*v^3 + 30930 := by
  norm_num [poly200, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly201 : (C3 ℤ) :=
    (307190, -81850, -602070, 20780)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly201 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly201 =
    483200*v^2 + (-1003420)*v + 233810*v^3 + 307190 := by
  norm_num [poly201, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly202 : (C3 ℤ) :=
    (-367610, -571730, -1722310, -858580)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly202 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly202 =
    (-1681680)*v^2 + 531100*v + 659610*v^3 + (-367610) := by
  norm_num [poly202, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly203 : (C3 ℤ) :=
    (268130, 76530, 421150, 1041220)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly203 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly203 =
    1072480*v^2 + (-727860)*v + 428470*v^3 + 268130 := by
  norm_num [poly203, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly20 : (C3 (C3 ℤ)) :=
    (poly200, poly201, poly202, poly203)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly20 (a v : ℝ) :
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
private def poly210 : (C3 ℤ) :=
    (123720, 493124, 778012, 413288)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly210 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly210 =
    162924*v^2 + 121964*v + 4680*v^3 + 123720 := by
  norm_num [poly210, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly211 : (C3 ℤ) :=
    (1228760, 697052, 387076, 1576024)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly211 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly211 =
    2679252*v^2 + (-2989228)*v + 657240*v^3 + 1228760 := by
  norm_num [poly211, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly212 : (C3 ℤ) :=
    (-1470440, -1832468, -6863884, -5201416)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly212 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly212 =
    (-7610268)*v^2 + 2578852*v + 1300440*v^3 + (-1470440) := by
  norm_num [poly212, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly213 : (C3 ℤ) :=
    (1072520, -244396, -1032948, 931848)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly213 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly213 =
    2673404*v^2 + (-3461956)*v + 647880*v^3 + 1072520 := by
  norm_num [poly213, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly21 : (C3 (C3 ℤ)) :=
    (poly210, poly211, poly212, poly213)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly21 (a v : ℝ) :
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
private def poly220 : (C3 ℤ) :=
    (185580, 752132, 1216856, 669824)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly220 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly220 =
    269332*v^2 + 195392*v + 19520*v^3 + 185580 := by
  norm_num [poly220, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly221 : (C3 ℤ) :=
    (1843140, 1607116, 2762728, 4482112)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly221 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly221 =
    5077916*v^2 + (-3922304)*v + 1483360*v^3 + 1843140 := by
  norm_num [poly221, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly222 : (C3 ℤ) :=
    (-2205660, -1030964, -5785112, -5651648)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly222 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly222 =
    (-10340164)*v^2 + 5586016*v + 1308160*v^3 + (-2205660) := by
  norm_num [poly222, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly223 : (C3 ℤ) :=
    (1608780, 802052, 829016, 1480064)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly223 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly223 =
    4051252*v^2 + (-4024288)*v + (-155680)*v^3 + 1608780 := by
  norm_num [poly223, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly22 : (C3 (C3 ℤ)) :=
    (poly220, poly221, poly222, poly223)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly22 (a v : ℝ) :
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
private def poly230 : (C3 ℤ) :=
    (123720, 469332, 737636, 427704)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly230 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly230 =
    170132*v^2 + 98172*v + 35680*v^3 + 123720 := by
  norm_num [poly230, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly231 : (C3 ℤ) :=
    (1228760, -233924, -1132852, 2260072)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly231 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly231 =
    3021276*v^2 + (-3920204)*v + 1930240*v^3 + 1228760 := by
  norm_num [poly231, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly232 : (C3 ℤ) :=
    (-1470440, -2223044, -7982612, -5876568)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly232 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly232 =
    (-7947844)*v^2 + 2188276*v + 1353440*v^3 + (-1470440) := by
  norm_num [poly232, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly233 : (C3 ℤ) :=
    (1072520, 272212, -672124, -412936)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly233 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly233 =
    2001012*v^2 + (-2945348)*v + (-541120)*v^3 + 1072520 := by
  norm_num [poly233, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly23 : (C3 (C3 ℤ)) :=
    (poly230, poly231, poly232, poly233)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly23 (a v : ℝ) :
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
private def poly240 : (C3 ℤ) :=
    (30930, 134914, 246402, 160588)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly240 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly240 =
    69364*v^2 + 42124*v + 18170*v^3 + 30930 := by
  norm_num [poly240, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly241 : (C3 ℤ) :=
    (307190, 766862, 2580566, 2991204)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly241 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly241 =
    1968412*v^2 + (-154708)*v + 870310*v^3 + 307190 := by
  norm_num [poly241, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly242 : (C3 ℤ) :=
    (-367610, 276182, 847926, 890244)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly242 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly242 =
    (-807268)*v^2 + 1379012*v + 686110*v^3 + (-367610) := by
  norm_num [poly242, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly243 : (C3 ℤ) :=
    (268130, 92234, -126238, -116372)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly243 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly243 =
    493684*v^2 + (-712156)*v + (-166030)*v^3 + 268130 := by
  norm_num [poly243, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly24 : (C3 (C3 ℤ)) :=
    (poly240, poly241, poly242, poly243)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly24 (a v : ℝ) :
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
private def poly2 : (C4 (C3 (C3 ℤ))) :=
    (poly20, poly21, poly22, poly23, poly24)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly2 (y a v : ℝ) :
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
private def poly300 : (C3 ℤ) :=
    (30930, 120878, 185894, 95716)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly300 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly300 =
    36928*v^2 + 28088*v + (-230)*v^3 + 30930 := by
  norm_num [poly300, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly301 : (C3 ℤ) :=
    (425790, 133354, -155958, 200988)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly301 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly301 =
    854704*v^2 + (-1144016)*v + 64510*v^3 + 425790 := by
  norm_num [poly301, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly302 : (C3 ℤ) :=
    (-586410, -288726, -771598, -239572)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly302 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly302 =
    (-1953376)*v^2 + 1470504*v + 829710*v^3 + (-586410) := by
  norm_num [poly302, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly303 : (C3 ℤ) :=
    (386730, 370798, 1610254, 2391156)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly303 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly303 =
    2028848*v^2 + (-789392)*v + 764970*v^3 + 386730 := by
  norm_num [poly303, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly30 : (C3 (C3 ℤ)) :=
    (poly300, poly301, poly302, poly303)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly30 (a v : ℝ) :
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
private def poly310 : (C3 ℤ) :=
    (123720, 498128, 781424, 400096)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly310 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly310 =
    156328*v^2 + 126968*v + (-6920)*v^3 + 123720 := by
  norm_num [poly310, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly311 : (C3 ℤ) :=
    (1703160, 1472864, 1796512, 1886848)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly311 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly311 =
    3960264*v^2 + (-3636616)*v + (-139960)*v^3 + 1703160 := by
  norm_num [poly311, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly312 : (C3 ℤ) :=
    (-2345640, -1823856, -7071248, -6252192)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly312 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly312 =
    (-10460456)*v^2 + 5213064*v + 1340840*v^3 + (-2345640) := by
  norm_num [poly312, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly313 : (C3 ℤ) :=
    (1546920, -110592, 73664, 3205056)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly313 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly313 =
    4935608*v^2 + (-4751352)*v + 1473880*v^3 + 1546920 := by
  norm_num [poly313, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly31 : (C3 (C3 ℤ)) :=
    (poly310, poly311, poly312, poly313)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly31 (a v : ℝ) :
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
private def poly320 : (C3 ℤ) :=
    (185580, 763336, 1233068, 657432)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly320 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly320 =
    263136*v^2 + 206596*v + 2120*v^3 + 185580 := by
  norm_num [poly320, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly321 : (C3 ℤ) :=
    (2554740, 3004728, 5828564, 5916136)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly321 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly321 =
    7483328*v^2 + (-4659492)*v + 537560*v^3 + 2554740 := by
  norm_num [poly321, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly322 : (C3 ℤ) :=
    (-3518460, -245352, -4078076, -6282424)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly322 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly322 =
    (-14142752)*v^2 + 10310028*v + 1068760*v^3 + (-3518460) := by
  norm_num [poly322, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly323 : (C3 ℤ) :=
    (2320380, 1545256, 3566428, 4874872)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly323 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly323 =
    7437056*v^2 + (-5415884)*v + 533320*v^3 + 2320380 := by
  norm_num [poly323, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly32 : (C3 (C3 ℤ)) :=
    (poly320, poly321, poly322, poly323)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly32 (a v : ℝ) :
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
private def poly330 : (C3 ℤ) :=
    (123720, 478000, 752040, 421840)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly330 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly330 =
    167200*v^2 + 106840*v + 24080*v^3 + 123720 := by
  norm_num [poly330, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly331 : (C3 ℤ) :=
    (1703160, -27120, -810440, 2672880)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly331 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly331 =
    4353280*v^2 + (-5136600)*v + 1753040*v^3 + 1703160 := by
  norm_num [poly331, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly332 : (C3 ℤ) :=
    (-2345640, -2163440, -7997000, -6745360)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly332 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly332 =
    (-10707040)*v^2 + 4873480*v + 1433840*v^3 + (-2345640) := by
  norm_num [poly332, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly333 : (C3 ℤ) :=
    (1546920, 1029680, 1725480, 1947600)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly333 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly333 =
    4306880*v^2 + (-3611080)*v + (-295120)*v^3 + 1546920 := by
  norm_num [poly333, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly33 : (C3 (C3 ℤ)) :=
    (poly330, poly331, poly332, poly333)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly33 (a v : ℝ) :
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
private def poly340 : (C3 ℤ) :=
    (30930, 134914, 243502, 154788)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly340 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly340 =
    66464*v^2 + 42124*v + 15270*v^3 + 30930 := by
  norm_num [poly340, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly341 : (C3 ℤ) :=
    (425790, 996662, 3380466, 3820604)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly341 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly341 =
    2664512*v^2 + (-280708)*v + 1011010*v^3 + 425790 := by
  norm_num [poly341, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly342 : (C3 ℤ) :=
    (-586410, 595782, 1928426, 1622444)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly342 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly342 =
    (-1022368)*v^2 + 2355012*v + 876210*v^3 + (-586410) := by
  norm_num [poly342, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly343 : (C3 ℤ) :=
    (386730, 406034, 831462, 692628)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly343 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly343 =
    1179584*v^2 + (-754156)*v + (-119530)*v^3 + 386730 := by
  norm_num [poly343, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly34 : (C3 (C3 ℤ)) :=
    (poly340, poly341, poly342, poly343)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly34 (a v : ℝ) :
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
private def poly3 : (C4 (C3 (C3 ℤ))) :=
    (poly30, poly31, poly32, poly33, poly34)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly3 (y a v : ℝ) :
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
private def poly400 : (C3 ℤ) :=
    (15465, 60254, 91517, 45738)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly400 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly400 =
    17404*v^2 + 13859*v + (-990)*v^3 + 15465 := by
  norm_num [poly400, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly401 : (C3 ℤ) :=
    (272195, -7598, -413329, -198706)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly401 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly401 =
    418452*v^2 + (-824183)*v + (-65170)*v^3 + 272195 := by
  norm_num [poly401, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly402 : (C3 ℤ) :=
    (-402605, -454358, -1092209, -367826)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly402 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly402 =
    (-1391308)*v^2 + 753457*v + 672630*v^3 + (-402605) := by
  norm_num [poly402, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly403 : (C3 ℤ) :=
    (252665, 61494, 772637, 1700618)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly403 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly403 =
    1407644*v^2 + (-696501)*v + 736810*v^3 + 252665 := by
  norm_num [poly403, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly40 : (C3 (C3 ℤ)) :=
    (poly400, poly401, poly402, poly403)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly40 (a v : ℝ) :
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
private def poly410 : (C3 ℤ) :=
    (61860, 247340, 382040, 189600)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly410 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly410 =
    72940*v^2 + 61760*v + (-6960)*v^3 + 61860 := by
  norm_num [poly410, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly411 : (C3 ℤ) :=
    (1088780, 478980, -384200, -294080)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly411 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly411 =
    1924180*v^2 + (-2787360)*v + (-519680)*v^3 + 1088780 := by
  norm_num [poly411, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly412 : (C3 ℤ) :=
    (-1610420, -2953660, -9086520, -6361760)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly412 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly412 =
    (-8010460)*v^2 + 1877600*v + 1381520*v^3 + (-1610420) := by
  norm_num [poly412, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly413 : (C3 ℤ) :=
    (1010660, -1393300, -2880280, 1417920)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly413 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly413 =
    2938300*v^2 + (-4425280)*v + 1894240*v^3 + 1010660 := by
  norm_num [poly413, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly41 : (C3 (C3 ℤ)) :=
    (poly410, poly411, poly412, poly413)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly41 (a v : ℝ) :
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
private def poly420 : (C3 ℤ) :=
    (92790, 383106, 615598, 321092)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly420 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly420 =
    127756*v^2 + 104736*v + (-4190)*v^3 + 92790 := by
  norm_num [poly420, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly421 : (C3 ℤ) :=
    (1633170, 1631358, 2661114, 2382156)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly421 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly421 =
    4297908*v^2 + (-3268152)*v + (-280770)*v^3 + 1633170 := by
  norm_num [poly421, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly422 : (C3 ℤ) :=
    (-2415630, -2509002, -8486566, -6942164)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly422 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly422 =
    (-10715452)*v^2 + 4737888*v + 1451030*v^3 + (-2415630) := by
  norm_num [poly422, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly423 : (C3 ℤ) :=
    (1515990, -1069254, -2372082, 1940772)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly423 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly423 =
    4314396*v^2 + (-5617224)*v + 1727610*v^3 + 1515990 := by
  norm_num [poly423, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly42 : (C3 (C3 ℤ)) :=
    (poly420, poly421, poly422, poly423)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly42 (a v : ℝ) :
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
private def poly430 : (C3 ℤ) :=
    (61860, 242008, 381544, 209936)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly430 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly430 =
    83108*v^2 + 56428*v + 8540*v^3 + 61860 := by
  norm_num [poly430, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly431 : (C3 ℤ) :=
    (1088780, -56216, -733288, 1148528)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly431 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly431 =
    2645484*v^2 + (-3322556)*v + 736820*v^3 + 1088780 := by
  norm_num [poly431, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly432 : (C3 ℤ) :=
    (-1610420, -2608056, -7983208, -5537552)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly432 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly432 =
    (-7598356)*v^2 + 2223204*v + 1448020*v^3 + (-1610420) := by
  norm_num [poly432, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly433 : (C3 ℤ) :=
    (1010660, -517832, -1428376, 819856)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly433 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly433 =
    2639268*v^2 + (-3549812)*v + 719740*v^3 + 1010660 := by
  norm_num [poly433, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly43 : (C3 (C3 ℤ)) :=
    (poly430, poly431, poly432, poly433)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly43 (a v : ℝ) :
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
private def poly440 : (C3 ℤ) :=
    (15465, 67488, 120969, 75706)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly440 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly440 =
    32388*v^2 + 21093*v + 6760*v^3 + 15465 := by
  norm_num [poly440, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly441 : (C3 ℤ) :=
    (272195, 573504, 1958227, 2219998)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly441 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly441 =
    1627804*v^2 + (-243081)*v + 563080*v^3 + 272195 := by
  norm_num [poly441, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly442 : (C3 ℤ) :=
    (-402605, 86144, 562547, 779678)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly442 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly442 =
    (-817556)*v^2 + 1293959*v + 705880*v^3 + (-402605) := by
  norm_num [poly442, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly443 : (C3 ℤ) :=
    (252665, 28128, 85289, 459386)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly443 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly443 =
    787028*v^2 + (-729867)*v + 149560*v^3 + 252665 := by
  norm_num [poly443, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly44 : (C3 (C3 ℤ)) :=
    (poly440, poly441, poly442, poly443)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly44 (a v : ℝ) :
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
private def poly4 : (C4 (C3 (C3 ℤ))) :=
    (poly40, poly41, poly42, poly43, poly44)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly4 (y a v : ℝ) :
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
private def poly500 : (C3 ℤ) :=
    (3093, 12130, 18481, 9186)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly500 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly500 =
    3500*v^2 + 2851*v + (-258)*v^3 + 3093 := by
  norm_num [poly500, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly501 : (C3 ℤ) :=
    (66299, 1270, -87857, -46402)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly501 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly501 =
    108500*v^2 + (-197627)*v + (-23574)*v^3 + 66299 := by
  norm_num [poly501, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly502 : (C3 ℤ) :=
    (-102401, 155270, 632243, 628198)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly502 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly502 =
    14500*v^2 + 462473*v + 253626*v^3 + (-102401) := by
  norm_num [poly502, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly503 : (C3 ℤ) :=
    (62393, 278130, 1078581, 1139786)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly503 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly503 =
    709500*v^2 + 90951*v + 276942*v^3 + 62393 := by
  norm_num [poly503, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly50 : (C3 (C3 ℤ)) :=
    (poly500, poly501, poly502, poly503)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly50 (a v : ℝ) :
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
private def poly510 : (C3 ℤ) :=
    (12372, 49648, 76708, 37800)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly510 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly510 =
    14528*v^2 + 12532*v + (-1632)*v^3 + 12372 := by
  norm_num [poly510, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly511 : (C3 ℤ) :=
    (265196, 113424, -90196, -96520)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly511 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly511 =
    478544*v^2 + (-682164)*v + (-158096)*v^3 + 265196 := by
  norm_num [poly511, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly512 : (C3 ℤ) :=
    (-409604, 50384, 491084, 719800)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly512 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly512 =
    (-838496)*v^2 + 1279196*v + 688704*v^3 + (-409604) := by
  norm_num [poly512, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly513 : (C3 ℤ) :=
    (249572, 434608, 2017988, 2678120)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly513 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly513 =
    1897488*v^2 + (-314108)*v + 845168*v^3 + 249572 := by
  norm_num [poly513, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly51 : (C3 (C3 ℤ)) :=
    (poly510, poly511, poly512, poly513)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly51 (a v : ℝ) :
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
private def poly520 : (C3 ℤ) :=
    (18558, 77786, 126254, 65828)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly520 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly520 =
    26356*v^2 + 22112*v + (-1198)*v^3 + 18558 := by
  norm_num [poly520, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly521 : (C3 ℤ) :=
    (397794, 508558, 1004722, 781564)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly521 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly521 =
    1180988*v^2 + (-684824)*v + (-112394)*v^3 + 397794 := by
  norm_num [poly521, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly522 : (C3 ℤ) :=
    (-614406, 450478, 1707082, 1521004)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly522 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly522 =
    (-1037092)*v^2 + 2293696*v + 878806*v^3 + (-614406) := by
  norm_num [poly522, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly523 : (C3 ℤ) :=
    (374358, 691706, 2868614, 3541268)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly523 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly523 =
    2608276*v^2 + (-431368)*v + 990002*v^3 + 374358 := by
  norm_num [poly523, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly52 : (C3 (C3 ℤ)) :=
    (poly520, poly521, poly522, poly523)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly52 (a v : ℝ) :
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
private def poly530 : (C3 ℤ) :=
    (12372, 49648, 79808, 44000)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly530 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly530 =
    17628*v^2 + 12532*v + 1468*v^3 + 12372 := by
  norm_num [poly530, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly531 : (C3 ℤ) :=
    (265196, 113424, 223104, 530080)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly531 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly531 =
    791844*v^2 + (-682164)*v + 155204*v^3 + 265196 := by
  norm_num [poly531, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly532 : (C3 ℤ) :=
    (-409604, 50384, 508384, 754400)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly532 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly532 =
    (-821196)*v^2 + 1279196*v + 706004*v^3 + (-409604) := by
  norm_num [poly532, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly533 : (C3 ℤ) :=
    (249572, 434608, 1725088, 2092320)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly533 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly533 =
    1604588*v^2 + (-314108)*v + 552268*v^3 + 249572 := by
  norm_num [poly533, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly53 : (C3 (C3 ℤ)) :=
    (poly530, poly531, poly532, poly533)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly53 (a v : ℝ) :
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
private def poly540 : (C3 ℤ) :=
    (3093, 13680, 24681, 15386)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly540 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly540 =
    6600*v^2 + 4401*v + 1292*v^3 + 3093 := by
  norm_num [poly540, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly541 : (C3 ℤ) :=
    (66299, 157920, 538743, 580198)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly541 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly541 =
    421800*v^2 + (-40977)*v + 133076*v^3 + 66299 := by
  norm_num [poly541, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly542 : (C3 ℤ) :=
    (-102401, 163920, 666843, 662798)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly542 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly542 =
    31800*v^2 + 471123*v + 262276*v^3 + (-102401) := by
  norm_num [poly542, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly543 : (C3 ℤ) :=
    (62393, 131680, 492781, 553986)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly543 (v : ℝ) :
    (ev3 (Int.castAddHom ℝ) v) poly543 =
    416600*v^2 + (-55499)*v + 130492*v^3 + 62393 := by
  norm_num [poly543, ev3] <;> ring
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def poly54 : (C3 (C3 ℤ)) :=
    (poly540, poly541, poly542, poly543)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly54 (a v : ℝ) :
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
private def poly5 : (C4 (C3 (C3 ℤ))) :=
    (poly50, poly51, poly52, poly53, poly54)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly5 (y a v : ℝ) :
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
private def poly : (C5 (C4 (C3 (C3 ℤ)))) :=
    (poly0, poly1, poly2, poly3, poly4, poly5)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem eq_poly (x y a v : ℝ) :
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
set_option maxRecDepth 8192 in
private def witness : Tree :=
    (.cut0 (.cut2 (.cut1 (.cut3 (.cut2 .leaf (.cut1 (.cut0 (.cut3 .leaf (.cut3 .leaf .leaf)) (.cut3 .leaf (.cut0 (.cut3 .leaf (.cut2 .leaf (.cut1 (.cut0 (.cut3 .leaf (.cut2 .leaf (.cut1 (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf .leaf)) .leaf))) (.cut3 .leaf (.cut2 .leaf (.cut1 .leaf .leaf)))) .leaf))) (.cut2 .leaf (.cut3 .leaf (.cut1 .leaf .leaf)))))) (.cut0 .leaf .leaf))) (.cut2 .leaf (.cut1 (.cut0 .leaf (.cut2 .leaf (.cut3 (.cut0 (.cut1 (.cut2 .leaf (.cut0 (.cut1 .leaf .leaf) .leaf)) .leaf) (.cut1 .leaf .leaf)) .leaf))) (.cut0 .leaf (.cut3 .leaf .leaf))))) (.cut3 .leaf .leaf)) (.cut1 (.cut3 (.cut0 (.cut1 (.cut3 .leaf (.cut2 (.cut2 (.cut3 .leaf (.cut1 (.cut2 (.cut3 .leaf .leaf) .leaf) .leaf)) (.cut3 .leaf .leaf)) .leaf)) (.cut2 .leaf .leaf)) (.cut3 (.cut2 .leaf .leaf) (.cut1 (.cut2 (.cut2 (.cut0 (.cut3 (.cut1 .leaf .leaf) (.cut1 (.cut0 (.cut2 (.cut3 (.cut1 (.cut0 (.cut2 .leaf .leaf) (.cut2 .leaf .leaf)) .leaf) (.cut1 (.cut0 (.cut2 (.cut3 (.cut1 (.cut2 (.cut0 .leaf (.cut3 .leaf .leaf)) (.cut0 .leaf .leaf)) .leaf) (.cut1 (.cut0 .leaf (.cut2 .leaf .leaf)) .leaf)) (.cut3 .leaf .leaf)) (.cut2 (.cut1 (.cut3 (.cut2 .leaf .leaf) (.cut2 .leaf .leaf)) (.cut3 (.cut0 .leaf .leaf) .leaf)) (.cut1 .leaf (.cut3 .leaf .leaf)))) (.cut2 (.cut0 .leaf .leaf) (.cut0 .leaf (.cut3 .leaf .leaf))))) (.cut3 .leaf (.cut1 .leaf .leaf))) (.cut2 (.cut3 (.cut1 .leaf .leaf) (.cut1 (.cut2 .leaf .leaf) (.cut2 .leaf (.cut0 (.cut1 .leaf .leaf) .leaf)))) (.cut3 .leaf .leaf))) (.cut2 (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf (.cut1 (.cut2 .leaf (.cut0 .leaf (.cut3 .leaf .leaf))) (.cut2 .leaf (.cut3 .leaf .leaf))))) (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf (.cut1 (.cut2 (.cut0 .leaf .leaf) .leaf) (.cut2 (.cut0 .leaf (.cut3 .leaf .leaf)) .leaf))))))) (.cut3 .leaf (.cut1 (.cut2 .leaf .leaf) (.cut2 (.cut3 .leaf (.cut0 (.cut1 (.cut2 .leaf .leaf) (.cut2 .leaf (.cut0 (.cut3 .leaf .leaf) (.cut3 .leaf .leaf)))) .leaf)) (.cut3 .leaf (.cut0 (.cut1 .leaf (.cut2 (.cut3 .leaf (.cut0 (.cut1 .leaf .leaf) .leaf)) .leaf)) .leaf)))))) (.cut0 (.cut3 .leaf (.cut1 .leaf .leaf)) .leaf)) .leaf) (.cut2 (.cut2 (.cut0 (.cut3 .leaf (.cut2 .leaf (.cut1 (.cut3 .leaf .leaf) .leaf))) (.cut1 (.cut3 .leaf (.cut2 (.cut0 (.cut3 .leaf (.cut1 (.cut0 .leaf .leaf) .leaf)) (.cut3 .leaf (.cut1 .leaf .leaf))) (.cut0 (.cut3 .leaf (.cut1 (.cut2 (.cut0 (.cut3 .leaf (.cut1 .leaf .leaf)) (.cut3 .leaf (.cut1 .leaf .leaf))) .leaf) .leaf)) (.cut3 .leaf (.cut1 .leaf .leaf))))) (.cut2 .leaf .leaf))) (.cut0 .leaf (.cut3 .leaf (.cut1 .leaf .leaf)))) .leaf)))) (.cut0 (.cut1 (.cut2 (.cut2 (.cut1 (.cut2 .leaf .leaf) .leaf) .leaf) .leaf) (.cut2 .leaf .leaf)) (.cut2 (.cut1 (.cut3 (.cut2 (.cut0 (.cut1 (.cut0 (.cut2 (.cut1 (.cut0 .leaf .leaf) .leaf) .leaf) (.cut2 (.cut1 .leaf .leaf) .leaf)) (.cut2 (.cut0 .leaf (.cut1 (.cut2 .leaf .leaf) .leaf)) (.cut0 .leaf (.cut1 .leaf (.cut2 .leaf .leaf))))) (.cut1 .leaf (.cut2 (.cut0 (.cut2 .leaf (.cut1 .leaf (.cut0 .leaf .leaf))) .leaf) (.cut0 (.cut2 (.cut1 .leaf .leaf) .leaf) .leaf)))) (.cut0 .leaf .leaf)) .leaf) (.cut2 (.cut3 (.cut0 (.cut1 (.cut3 (.cut2 .leaf .leaf) .leaf) .leaf) (.cut1 (.cut3 (.cut2 (.cut0 (.cut3 (.cut1 (.cut0 .leaf .leaf) .leaf) .leaf) .leaf) (.cut0 (.cut1 (.cut2 (.cut0 .leaf .leaf) .leaf) (.cut3 (.cut2 .leaf .leaf) .leaf)) (.cut1 .leaf .leaf))) .leaf) (.cut3 (.cut2 .leaf .leaf) .leaf))) .leaf) (.cut3 (.cut0 (.cut1 .leaf .leaf) (.cut3 (.cut1 .leaf .leaf) .leaf)) .leaf))) .leaf))) (.cut3 (.cut0 .leaf (.cut2 .leaf .leaf)) (.cut0 (.cut2 .leaf .leaf) (.cut2 (.cut2 .leaf .leaf) .leaf))))) (.cut2 (.cut1 (.cut2 (.cut3 .leaf .leaf) (.cut3 (.cut1 (.cut3 .leaf .leaf) .leaf) (.cut1 .leaf .leaf))) (.cut3 .leaf .leaf)) (.cut1 (.cut3 (.cut3 .leaf (.cut2 (.cut1 (.cut2 .leaf .leaf) (.cut2 (.cut3 .leaf (.cut1 .leaf .leaf)) .leaf)) .leaf)) (.cut2 (.cut1 .leaf (.cut2 (.cut1 .leaf .leaf) .leaf)) .leaf)) (.cut3 (.cut2 .leaf .leaf) (.cut2 .leaf .leaf)))))
set_option maxHeartbeats 100000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
private theorem certified : verify witness poly = true := by decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem sign : G5pos := by
  intro x y u t hx hx' hy hy' hu hu' ht ht'
  have h := correct _ _ certified x y ((1+u)/2) (1-2*t) hx hx' hy hy'
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold evaluate at h
  rw [eq_poly, show 2*((1+u)/2)-1 = u by ring,
      show (1-(1-2*t))/2 = t by ring] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 10000)
end FormalCuts.Four
end

section
namespace FormalCuts
open Finset
noncomputable section
private theorem graph_of_means {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) (u t e : ℝ)
    (hx : ∀ a, 0 ≤ x a) (hx' : ∀ a, x a ≤ 1) (hy : ∀ b, 0 ≤ y b) (hy' : ∀ b, y b ≤ 1)
    (hu : -1 ≤ u) (hu' : u ≤ 1) (ht : 0 ≤ t)
    (he : 0 < e) (he' : e ≤ 1/50)
    (hf : ∀ a b, 0 ≤ f a b) (hf' : ∀ a b, f a b ≤ 1)
    (hr : ∀ a, ∑ b, f a b = Fintype.card β * x a)
    (hc : ∀ b, ∑ a, f a b = Fintype.card α * y b)
    (hm : ∑ b, y b = Fintype.card β * t)
    (hm' : ∑ a, x a = Fintype.card α * t) :
    0 ≤ ∑ a, ∑ b, ((1-f a b)*price (x a) (y b) u e + slack u t) :=
  graph_of_signs Two.sign Four.sign f x y u t e hx hx' hy hy' hu hu' ht he he' hf hf' hr hc hm hm'
private theorem graph {α β : Type*} (S : Finset α) (T : Finset β)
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

section
namespace FormalCuts
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α]
private def diff (A S : Finset α) : ℝ := (A.card : ℝ) - 2*S.card
private theorem flip (A : Finset α) (a : α) (ha : a ∉ A) (f : ℝ → ℝ) :
    ∑ S ∈ (insert a A).powerset, f (diff (insert a A) S) =
      ∑ S ∈ A.powerset, (f (diff A S + 1)+f (diff A S - 1)) := by
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have h := notMem_of_mem_powerset_of_notMem hS ha
  simp only [diff, card_insert_of_notMem h, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring
private theorem moment2 (A : Finset α) :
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
private theorem moment4 (A : Finset α) :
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
private def total (A : Finset α) : ℝ :=
  A.card*((A.card : ℝ)-1) * (2:ℝ)^A.card/4
private lemma totals (A : Finset α) (a b : ℝ) :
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
private lemma complement_card (A S : Finset α) (h : S ∈ A.powerset) :
    (↑(A\S).card : ℝ) = A.card - (S.card : ℝ) := by
  have hh := mem_powerset.mp h
  rw [card_sdiff_of_subset hh, Nat.cast_sub (card_le_card hh)]
private def cutTarget (A : Finset α) : ℝ :=
  target - weight*((A.card:ℝ)-2)/(A.card:ℝ)^2
private theorem sum_cut_target (A : Finset α) :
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

section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α]
private def sumCuts (A : Finset α) (f : Finset α → α → α → ℝ) : ℝ :=
  ∑ S ∈ A.powerset, ∑ b ∈ S, ∑ a ∈ A\S, f S b a
private def leftDeg (A : Finset α) (I : Finset α → α → α → Prop) (S : Finset α) (b : α) : ℕ :=
  ((A\S).filter (I S b)).card
private def rightDeg (I : Finset α → α → α → Prop) (S : Finset α) (a : α) : ℕ :=
  (S.filter (fun b => I S b a)).card
private def nonedgeCost (A : Finset α) (I : Finset α → α → α → Prop) (S : Finset α) (b a : α) : ℝ :=
  if I S b a then 0 else cost A.card (leftDeg A I S b) (rightDeg I S a)
private def incidences (A : Finset α) (I : Finset α → α → α → Prop) : ℝ :=
  sumCuts A (fun S b a => if I S b a then 1 else 0)
private lemma sumCuts_add (A : Finset α) (f g : Finset α → α → α → ℝ) :
    sumCuts A (fun S a b => f S a b + g S a b) = sumCuts A f + sumCuts A g := by
  simp only [sumCuts, sum_add_distrib]
private lemma sumCuts_mul (A : Finset α) (f : Finset α → α → α → ℝ) (x : ℝ) :
    sumCuts A (fun S a b => x * f S a b) = x * sumCuts A f := by
  simp only [sumCuts, mul_sum]
private theorem combined (A : Finset α) (I : Finset α → α → α → Prop)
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
private theorem gap_at_100 (n : ℝ) (hn : 100 ≤ n) :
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
private theorem excess (A : Finset α) (hn : 100 ≤ A.card) :
    (A.card : ℝ)^2 * 2^A.card / 2 + mu * (67/256 * total A) < total A * cutTarget A := by
  have hr : 100 ≤ (A.card : ℝ) := by exact_mod_cast hn
  have hh : 0 < (A.card : ℝ) * 2^A.card := by
    have hh : 0 < (A.card : ℝ) := by linarith
    positivity
  have h := mul_lt_mul_of_pos_left (gap_at_100 A.card hr) hh
  unfold total cutTarget
  linarith only [h]
private theorem many_edges (A : Finset α) (I : Finset α → α → α → Prop)
    (hn : 100 ≤ A.card)
    (hc : sumCuts A (nonedgeCost A I) ≤ (A.card : ℝ)^2 * 2^A.card / 2) :
    67/256 * total A < incidences A I := by
  have hm : 0 < mu := by unfold mu; norm_num
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [combined A I hn, excess A hn, hc]
end
end FormalCuts
end

section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}
private def edge (A S : Finset G) (b a : G) : Prop :=
  a ∈ pivots A (stamp S b)
private lemma internal_pivot (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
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
private lemma edge_flip (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S)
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
private lemma edge_flip_iff (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S) :
    edge A S b a ↔ edge A (A\S) a b := by
  refine ⟨edge_flip hv hs hb ha, fun g => ?_⟩
  have hb' : b ∈ A\(A\S) := by rwa [Finset.sdiff_sdiff_eq_self hs]
  simpa only [Finset.sdiff_sdiff_eq_self hs] using edge_flip hv sdiff_subset ha hb' g
private lemma left_pivot_count (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) :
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
private lemma right_pivot_count (hv : UniqueSums A) (hs : S ⊆ A) (ha : a ∈ A\S) :
    (pivots A (stamp (A\S) a)).card = rightDeg (edge A) S a + 1 := by
  rw [left_pivot_count hv sdiff_subset ha, leftDeg,rightDeg,Finset.sdiff_sdiff_eq_self hs]
  congr 2
  exact filter_congr fun b hb => (edge_flip_iff hv hs hb ha).symm
private lemma edge_of_used (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S)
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

section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S P Q : Finset G} {a b : G}
private def onPair (A : Finset G) (b a : G) :=
  A.powerset.filter (fun S => b ∈ S ∧ a ∉ S)
private lemma sumCuts_by_pair (A : Finset G) (f : Finset G → G → G → ℝ) :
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
private def cylinder (A P Q : Finset G) :=
  A.powerset.filter (fun S => P ⊆ S ∧ Disjoint S Q)
private theorem cylinder_card (hp : P ⊆ A) (hq : Q ⊆ A) (hd : Disjoint P Q) :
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
private lemma cylinder_onPair (A P Q : Finset G) (b a : G) :
    (onPair A b a).filter (fun S => P ⊆ S ∧ Disjoint S Q) = cylinder A (insert b P) (insert a Q) := by
  ext S
  simp only [onPair, cylinder, mem_filter, insert_subset_iff, disjoint_insert_right]
  tauto
end
end FormalCuts
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
open scoped Classical in
private def ind (p : Prop) : ℚ := if p then 1 else 0
@[simp] theorem ind_true {p : Prop} (hp : p) : ind p = 1 := by simp [ind, hp]
@[simp] theorem ind_false {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind, hp]
private theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases hp : p <;> simp [hp]
private theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases hp : p <;> simp [hp]
private theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]
    exact ind_nonneg q
section Mean
variable {Ω ι : Type*} [Fintype Ω]
private def mean (f : Ω → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card Ω
private def prob (E : Ω → Prop) : ℚ := mean (fun ω => ind (E ω))
private theorem mean_mono {f g : Ω → ℚ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun ω _ => h ω)) (by positivity)
@[simp] theorem mean_const [Nonempty Ω] (q : ℚ) : mean (fun _ : Ω => q) = q := by
  have hc : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, mul_div_cancel_left₀ q hc]
private theorem mean_sum (s : Finset ι) (f : ι → Ω → ℚ) :
    mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]
private theorem mean_add (f g : Ω → ℚ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]
private theorem mean_sub (f g : Ω → ℚ) :
    mean (fun ω => f ω - g ω) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]
private theorem mean_mul (q : ℚ) (f : Ω → ℚ) :
    mean (fun ω => q * f ω) = q * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]
private theorem prob_congr {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by rw [show E = F from funext (fun ω => propext (h ω))]
private theorem prob_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := mean_mono (fun ω => ind_mono (h ω))
private theorem prob_nonneg (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob mean
  exact div_nonneg (sum_nonneg (fun _ _ => ind_nonneg _)) (by positivity)
@[simp] theorem prob_true [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  simp [prob]
private theorem prob_le_sum {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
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
private theorem prob_partition {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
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
private theorem prob_disjoint_sum_le [Nonempty Ω] (s : Finset ι) (F : ι → Ω → Prop)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    ∑ i ∈ s, prob (F i) ≤ 1 := by
  rw [← prob_partition (E := fun ω => ∃ i ∈ s, F i ω) s F (fun _ => Iff.rfl) unique,
    ← prob_true (Ω := Ω)]
  exact prob_mono fun _ _ => trivial
end Mean
private abbrev Ranking (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)
variable {α : Type*} [Fintype α] [DecidableEq α]
private instance rankingNonempty (α : Type*) [Fintype α] : Nonempty (Ranking α) :=
  ⟨Fintype.equivFin α⟩
private def flipAt (x y : α) (σ : Ranking α) : Ranking α := (Equiv.swap x y).trans σ
@[simp] theorem flipAt_apply (x y z : α) (σ : Ranking α) :
    flipAt x y σ z = σ (Equiv.swap x y z) := rfl
@[simp] theorem flipAt_twice (x y : α) (σ : Ranking α) :
    flipAt x y (flipAt x y σ) = σ := by
  ext i
  simp
private theorem prob_flip (x y : α) (E : Ranking α → Prop) :
    prob (fun σ => E (flipAt x y σ)) = prob E := by
  let e : Equiv.Perm (Ranking α) :=
    ⟨flipAt x y, flipAt x y, flipAt_twice x y, flipAt_twice x y⟩
  unfold prob mean
  exact congrArg (fun q : ℚ => q / Fintype.card (Ranking α))
    (Equiv.sum_comp e (fun σ => ind (E σ)))
omit [Fintype α] in
private theorem swap_mem {x y : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S) {z : α}
    (hz : z ∈ S) : Equiv.swap x y z ∈ S := by
  by_cases h : z = x
  · simpa [h] using hy
  by_cases k : z = y
  · simpa [k] using hx
  rwa [Equiv.swap_apply_of_ne_of_ne h k]
private def Stable (S : Finset α) (E : Ranking α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ σ, E (flipAt x y σ) ↔ E σ
private theorem Stable.mono {S T : Finset α} {E : Ranking α → Prop}
    (h : Stable S E) (ht : T ⊆ S) : Stable T E :=
  fun x hx y hy => h x (ht hx) y (ht hy)
private theorem Stable.and {S : Finset α} {E F : Ranking α → Prop}
    (he : Stable S E) (hf : Stable S F) : Stable S (fun σ => E σ ∧ F σ) :=
  fun x hx y hy σ => and_congr (he x hx y hy σ) (hf x hx y hy σ)
private def Extreme (first : Bool) (σ : Ranking α) (S : Finset α) (x : α) : Prop :=
  ∀ y ∈ S, if first then σ x ≤ σ y else σ y ≤ σ x
omit [DecidableEq α] in
private theorem extreme_exists (first : Bool) (σ : Ranking α) (S : Finset α) (hne : S.Nonempty) :
    ∃ x ∈ S, Extreme first σ S x := by
  cases first
  · simpa [Extreme] using S.exists_max_image (fun x => σ x) hne
  · simpa [Extreme] using S.exists_min_image (fun x => σ x) hne
omit [DecidableEq α] in
private theorem extreme_unique {first : Bool} {σ : Ranking α} {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (ex : Extreme first σ S x) (ey : Extreme first σ S y) :
    x = y := by
  have h := ex y hy
  have k := ey x hx
  apply σ.injective
  cases first <;> simp only [Bool.false_eq_true, if_false, if_true] at h k
  · exact le_antisymm k h
  · exact le_antisymm h k
private theorem extreme_flip {first : Bool} {x y z : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S)
    (σ : Ranking α) :
    Extreme first (flipAt x y σ) S z ↔ Extreme first σ S (Equiv.swap x y z) := by
  constructor
  · intro h t ht
    simpa only [flipAt_apply, Equiv.swap_apply_self] using h _ (swap_mem hx hy ht)
  · intro h t ht
    exact h _ (swap_mem hx hy ht)
private theorem extreme_stable {x : α} {S T : Finset α} (hT : T ⊆ S) (hx : x ∉ T)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
  have hxz : x ≠ z := fun e => hx (e.symm ▸ hz)
  change Extreme first (flipAt y z σ) S x ↔ Extreme first σ S x
  rw [extreme_flip (hT hy) (hT hz), Equiv.swap_apply_of_ne_of_ne hxy hxz]
private theorem extreme_stable_off {x : α} {S T : Finset α} (hx : x ∈ S) (hd : Disjoint T S)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have fixed (u : α) (hu : u ∈ S) : flipAt y z σ u = σ u := by
    have ne (v : α) (hv : v ∈ T) : u ≠ v :=
      fun h => disjoint_left.mp hd hv (h ▸ hu)
    rw [flipAt_apply, Equiv.swap_apply_of_ne_of_ne (ne y hy) (ne z hz)]
  unfold Extreme
  exact forall_congr' (fun u => forall_congr' (fun hu => by rw [fixed x hx, fixed u hu]))
private theorem prob_extreme {S : Finset α} {x : α} {E : Ranking α → Prop}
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
private def cost (p q : ℕ) : ℚ := 1 / ((p+q).choose p : ℚ)
private def mass (p q : ℕ) : ℚ := 1 / (2 : ℚ)^(p+q)
private def ratio (p q : ℕ) : ℚ := ((p+q).choose p : ℚ) / 2^(p+q)
private theorem choose_pos (p q : ℕ) : (0 : ℚ) < (p+q).choose p := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)
private theorem cost_pos (p q : ℕ) : 0 < cost p q :=
  div_pos one_pos (choose_pos p q)
private theorem mass_pos (p q : ℕ) : 0 < mass p q := by
  unfold mass
  positivity
private theorem ratio_mul_cost (p q : ℕ) : ratio p q * cost p q = mass p q := by
  have hc := (choose_pos p q).ne'
  unfold ratio cost mass
  field_simp
variable {α ι : Type*}
private def Crossing (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x ∈ P i, x ∈ Q j
private theorem Crossing.mono {s t : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (ht : t ⊆ s) : Crossing t P Q :=
  fun i hi j hj => h i (ht hi) j (ht hj)
private theorem Crossing.symm {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) : Crossing s Q P := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h j hj i hi hne.symm
  exact ⟨x,hy,hx⟩
private theorem Crossing.strip [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (U : Finset α)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ P i, x ∈ Q j → x ∉ U) :
    Crossing s (fun i => P i \ U) (fun i => Q i \ U) := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h i hi j hj hne
  have no := hu i hi j hj x hx hy
  exact ⟨x,mem_sdiff.mpr ⟨hx,no⟩,mem_sdiff.mpr ⟨hy,no⟩⟩
variable [Fintype α]
private def Sep (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, σ x < σ y
private theorem Sep.mono {σ : Ranking α} {P Q P' Q' : Finset α}
    (h : Sep σ P Q) (hl : P' ⊆ P) (hr : Q' ⊆ Q) : Sep σ P' Q' :=
  fun x hx y hy => h x (hl hx) y (hr hy)
private theorem Crossing.unique_sep {s : Finset ι} {P Q : ι → Finset α} (h : Crossing s P Q)
    (σ : Ranking α) (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s)
    (h1 : Sep σ (P i) (Q i)) (h2 : Sep σ (P j) (Q j)) : i = j := by
  by_contra ne
  obtain ⟨x,hx,hy⟩ := h i hi j hj ne
  obtain ⟨y,hz,hw⟩ := h j hj i hi (Ne.symm ne)
  exact lt_asymm (h1 x hx y hw) (h2 y hz x hy)
variable [DecidableEq α]
private theorem sep_stable {S P Q : Finset α} (hp : S ⊆ P ∨ Disjoint S P)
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
private theorem prob_sep_mul_of_stable (P Q : Finset α) (E : Ranking α → Prop)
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
private theorem prob_sep (P Q : Finset α) (hd : Disjoint P Q) :
    prob (fun σ => Sep σ P Q) = cost P.card Q.card := by
  have h := prob_sep_mul_of_stable P Q (fun _ => True) hd (fun _ _ _ _ _ => Iff.rfl)
  simp only [true_and, prob_true] at h
  exact (eq_div_iff (choose_pos _ _).ne').mpr ((mul_comm _ _).trans h)
private theorem bollobas {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q) :
    ∑ i ∈ s, cost (P i).card (Q i).card ≤ 1 := by
  calc
    _ = ∑ i ∈ s, prob (fun σ => Sep σ (P i) (Q i)) :=
      sum_congr rfl (fun i hi => (prob_sep _ _ (hd i hi)).symm)
    _ ≤ 1 := prob_disjoint_sum_le _ _ h.unique_sep
private theorem mass_bound {s : Finset ι} {P Q : ι → Finset α}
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
private theorem ratio_from {k : ℕ} {c : ℚ} (hc : 0 ≤ c)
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
private theorem ratio_one {p q : ℕ} (h : 1 ≤ p+q) : ratio p q ≤ 1/2 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
private theorem ratio_three {p q : ℕ} (h : 3 ≤ p+q) : ratio p q ≤ 3/8 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
private theorem ratio_five {p q : ℕ} (h : 5 ≤ p+q) : ratio p q ≤ 5/16 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
private theorem ratio_seven {p q : ℕ} (h : 7 ≤ p+q) : ratio p q ≤ 35/128 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
private theorem ratio_ten {p q : ℕ} (h : 10 ≤ p+q) : ratio p q ≤ 63/256 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
private theorem ratio_two_except {p q : ℕ} (h : 2 ≤ p+q) (no : ¬(p = 1 ∧ q = 1)) :
    ratio p q ≤ 3/8 := by
  by_cases big : 3 ≤ p+q
  · exact ratio_three big
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]
private theorem ratio_four_except {p q : ℕ} (h : 4 ≤ p+q) (no : ¬(p = 2 ∧ q = 2)) :
    ratio p q ≤ 5/16 := by
  by_cases big : 5 ≤ p+q
  · exact ratio_five big
  have hp : p ≤ 4 := by omega
  have hq : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]
private theorem mass_remove (p q i j : ℕ) :
    mass (p+i) (q+j) = mass i j * mass p q := by
  unfold mass
  rw [show p + i + (q + j) = i + j + (p + q) by omega, pow_add]
  ring
private def interleave (p q i j : ℕ) : ℚ :=
  (((p+q).choose p : ℚ) * (i+j).choose i) / ((p+i+(q+j)).choose (p+i) : ℚ)
private theorem interleave_cost (p q i j : ℕ) :
    cost (p+i) (q+j) = interleave p q i j * cost p q * cost i j := by
  have hp := (choose_pos p q).ne'
  have hi := (choose_pos i j).ne'
  have ha := (choose_pos (p+i) (q+j)).ne'
  unfold cost interleave
  field_simp
private theorem interleave_bound {p q : ℕ} {c : ℚ}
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private structure Board (A : Finset (ZMod N)) : Prop where
  valid : Valid A
  double : ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y
private def disp {G : Type*} [AddCommGroup G] (P Q : Finset G) : G := P.val.sum - Q.val.sum
private structure Rows (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) : Prop where
  pos : ∀ i ∈ s, P i ⊆ A
  neg : ∀ i ∈ s, Q i ⊆ A
  disj : ∀ i ∈ s, Disjoint (P i) (Q i)
  inj : ∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j
private structure Fixed (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) (z : ZMod N) : Prop extends Rows A s P Q where
  shift : ∀ i ∈ s, disp (P i) (Q i) = z
private theorem Rows.mono (h : Rows A s P Q) (ht : t ⊆ s) : Rows A t P Q where
  pos i hi := h.pos i (ht hi)
  neg i hi := h.neg i (ht hi)
  disj i hi := h.disj i (ht hi)
  inj i hi j hj := h.inj i (ht hi) j (ht hj)
private theorem Fixed.mono (h : Fixed A s P Q z) (ht : t ⊆ s) : Fixed A t P Q z where
  toRows := h.toRows.mono ht
  shift i hi := h.shift i (ht hi)
private theorem Fixed.symm (h : Fixed A s P Q z) : Fixed A s Q P (-z) where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj eq eq' := h.inj i hi j hj eq' eq
  shift i hi := by rw [← h.shift i hi]; exact (neg_sub _ _).symm
private theorem val_sum_id {G : Type*} [AddCommGroup G] (s : Finset G) :
    s.val.sum = ∑ x ∈ s, x := by
  rw [sum_eq_multiset_sum]; exact (congrArg Multiset.sum (Multiset.map_id _)).symm
private theorem cross_of_disp (hv : Valid A) {L R S T : Finset (ZMod N)}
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
private theorem Fixed.crossing (h : Fixed A s P Q z) (hv : Valid A)
    (gain : ∀ i ∈ s, ∀ j ∈ s, (P i).card + (Q j).card = (P j).card + (Q i).card) :
    Crossing s P Q := by
  intro i hi j hj hne
  exact cross_of_disp hv (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (gain i hi j hj)
    ((h.shift i hi).trans (h.shift j hj).symm) (fun p q => hne (h.inj i hi j hj p q))
private theorem Fixed.crossing_of_gain (h : Fixed A s P Q z) (hv : Valid A)
    {k : ℕ} (gain : ∀ i ∈ s, (P i).card = (Q i).card + k) :
    Crossing s P Q :=
  h.crossing hv (fun i hi j hj => by rw [gain i hi, gain j hj]; omega)
private theorem Fixed.crossing_of_balanced (h : Fixed A s P Q z) (hv : Valid A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : Crossing s P Q :=
  h.crossing_of_gain hv (k := 0) bal
private theorem Board.difference (h : Board A) {x y u v : ZMod N}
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
private theorem Board.singleton_unique (h : Board A) {L R S T : Finset (ZMod N)}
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
private theorem Fixed.singleton_bound (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 1) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have eq := board.singleton_unique (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (hp i hi) (hq i hi) (hp j hj) (hq j hj)
    ((h.shift i hi).trans (h.shift j hj).symm)
  exact h.inj i hi j hj eq.1 eq.2
private theorem disp_strip {G : Type*} [AddCommGroup G] [DecidableEq G]
    {L R X Y : Finset G} (hl : X ⊆ L) (hr : Y ⊆ R) :
    disp (L \ X) (R \ Y) = disp L R - disp X Y := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f := fun x => x) hl, ← sum_sdiff (f := fun x => x) hr]
  abel
private theorem Fixed.strip (h : Fixed A s P Q z) {X Y : Finset (ZMod N)}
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

section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}
open Research.Modulus.SignedRows
variable {P Q U V : Finset G}
private def dblStamp (b : G) (U : Finset G) := wordVal U.val + (b+b,2)
private structure Exterior (A : Finset G) (b a : G) (U : Finset G) : Prop where
  sub : U ⊆ A
  out_b : b ∉ U
  out_a : a ∉ U
private structure ProperRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : Exterior A b a P
  neg : Exterior A b a Q
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q
private def proper (A : Finset G) (b a : G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter (fun t => ProperRow A b a t.1 t.2)
omit [DecidableEq G] in
private lemma mem_proper {i : Finset G × Finset G} :
    i ∈ proper A b a ↔ ProperRow A b a i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_powerset.mpr h.pos.sub, mem_powerset.mpr h.neg.sub⟩
omit [DecidableEq G] in
private lemma dblStamp_iff :
    dblStamp b P = dblStamp a Q ↔
      P.card = Q.card ∧ b+b+P.val.sum = a+a+Q.val.sum := by
  simp only [dblStamp,wordVal, Prod.mk_add_mk, Prod.mk.injEq, add_left_inj]
  rw [and_comm, add_comm (b+b), add_comm (a+a)]
  rfl
omit [DecidableEq G] in
private lemma ProperRow.balanced (h : ProperRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp h.equal).1
omit [DecidableEq G] in
private lemma ProperRow.eq (h : ProperRow A b a P Q) :
    b+b+P.val.sum = a+a+Q.val.sum := (dblStamp_iff.mp h.equal).2
omit [DecidableEq G] in
private lemma ProperRow.symm (h : ProperRow A b a P Q) : ProperRow A a b Q P :=
  ⟨⟨h.neg.sub,h.neg.out_a,h.neg.out_b⟩, ⟨h.pos.sub,h.pos.out_a,h.pos.out_b⟩,
    h.disj.symm,h.equal.symm⟩
private theorem proper_fixed {M : ℕ} (D : Finset (ZMod M)) (x y : ZMod M) :
    Fixed D (proper D x y) Prod.fst Prod.snd ((y+y)-(x+x)) where
  pos _ hi := (mem_proper.mp hi).pos.sub
  neg _ hi := (mem_proper.mp hi).neg.sub
  disj _ hi := (mem_proper.mp hi).disj
  inj _ _ _ _ hp hq := Prod.ext hp hq
  shift i hi := by
    unfold disp
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (x+x)]
    exact (mem_proper.mp hi).eq
private lemma stamp_to_dblStamp (hb : b ∈ S) : stamp S b = dblStamp b (S.erase b) := by
  have eq : b ::ₘ (S.erase b).val = S.val := by rw [erase_val, Multiset.cons_erase hb]
  unfold stamp dblStamp
  rw [← eq, val_cons_word, add_assoc]
  rfl
private lemma cancel_masks (h : dblStamp b U = dblStamp a V) :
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
private lemma Exterior.sdiff (h : Exterior A b a U) (V : Finset G) : Exterior A b a (U\V) :=
  ⟨sdiff_subset.trans h.sub, fun k => h.out_b (mem_sdiff.mp k).1,
    fun k => h.out_a (mem_sdiff.mp k).1⟩
private lemma proper_of_edge (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∉ S)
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
private lemma edge_of_proper (hs : S ⊆ A) (ha : a ∈ A\S) (hb : b ∈ S)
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
private lemma ProperRow.pinned (h : ProperRow A b a P Q) (hne : a ≠ b) :
    Disjoint (insert b P) (insert a Q) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [hne.symm,h.neg.out_b], h.pos.out_a,h.disj⟩
private lemma row_count (h : ProperRow A b a P Q) (ha : a ∈ A.erase b) (hb : b ∈ A) :
    ((onPair A b a).filter (fun S => P ⊆ S ∧ Disjoint S Q)).card =
      2^(A.card-(P.card+Q.card+2)) := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  rw [cylinder_onPair,cylinder_card (insert_subset hb h.pos.sub) (insert_subset ha h.neg.sub)
    (h.pinned hne), card_insert_of_notMem h.pos.out_b,card_insert_of_notMem h.neg.out_a]
  rw [show P.card+1+(Q.card+1) = P.card+Q.card+2 by omega]
private lemma row_size (h : ProperRow A b a P Q) (ha : a ∈ A.erase b) (hb : b ∈ A) :
    P.card + Q.card + 2 ≤ A.card := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  have hn := card_le_card (union_subset (insert_subset hb h.pos.sub) (insert_subset ha h.neg.sub))
  rw [card_union_of_disjoint (h.pinned hne),card_insert_of_notMem h.pos.out_b,
    card_insert_of_notMem h.neg.out_a] at hn
  omega
end
end FormalCuts
end

section
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A P Q U V : Finset G} {a b : G} {t r : ℕ}
private abbrev Doubling (A : Finset G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y
private structure FullRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : P ⊆ A
  neg : Q ⊆ A
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q
private def full (A : Finset G) (b a : G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter (fun i => FullRow A b a i.1 i.2)
omit [DecidableEq G] in
private lemma mem_full {i : Finset G × Finset G} :
    i ∈ full A b a ↔ FullRow A b a i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_powerset.mpr h.pos, mem_powerset.mpr h.neg⟩
omit [DecidableEq G] in
private lemma FullRow.balanced (h : FullRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp h.equal).1
omit [DecidableEq G] in
private lemma FullRow.eq (h : FullRow A b a P Q) :
    b+b+P.val.sum = a+a+Q.val.sum := (dblStamp_iff.mp h.equal).2
omit [DecidableEq G] in
private lemma FullRow.symm (h : FullRow A b a P Q) : FullRow A a b Q P :=
  ⟨h.neg,h.pos,h.disj.symm,h.equal.symm⟩
omit [DecidableEq G] in
private lemma wordVal_double (b : G) (P : Finset G) :
    wordVal (b ::ₘ b ::ₘ P.val) = dblStamp b P := by
  rw [val_cons_word, val_cons_word, add_assoc]
  rfl
private lemma avoids_plain (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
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
private lemma FullRow.out_b (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : b ∉ Q := by
  intro hin
  exact avoids_plain hv hb ha h.pos h.neg (fun k => disjoint_left.mp h.disj k hin) h.equal hin
private lemma FullRow.out_a (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : a ∉ P := h.symm.out_b hv ha hb
omit [DecidableEq G] in
private lemma FullRow.positive (h : FullRow A b a P Q) (hd : Doubling A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) : 0 < P.card := by
  by_contra! hzero
  have hp := card_eq_zero.mp (Nat.eq_zero_of_le_zero hzero)
  have hq := card_eq_zero.mp (h.balanced.symm.trans (Nat.eq_zero_of_le_zero hzero))
  exact hne (hd a ha b hb (by simpa [hp,hq] using h.eq.symm))
private def rowType (b a : G) (P Q : Finset G) : ℕ :=
  (if b ∈ P then 1 else 0) + (if a ∈ Q then 1 else 0)
omit [AddCommGroup G] in
private lemma rowType_le (b a : G) (P Q : Finset G) : rowType b a P Q ≤ 2 := by
  unfold rowType
  split_ifs <;> omega
omit [AddCommGroup G] in
private lemma rowType_symm (b a : G) (P Q : Finset G) : rowType b a P Q = rowType a b Q P :=
  Nat.add_comm _ _
omit [AddCommGroup G] in
private lemma card_insert_indicator (b : G) (P : Finset G) :
    (insert b P).card + (if b ∈ P then 1 else 0) = P.card + 1 := by
  by_cases hb : b ∈ P
  · simp [hb]
  · simp [hb]
private lemma FullRow.pinned (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    Disjoint (insert b P) (insert a Q) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [hne.symm,h.out_b hv hb ha],h.out_a hv hb ha,h.disj⟩
private lemma FullRow.size (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    2 * P.card + 2 ≤ A.card + rowType b a P Q := by
  have hh := card_le_card (union_subset (insert_subset hb h.pos) (insert_subset ha h.neg))
  rw [card_union_of_disjoint (h.pinned hv hb ha hne)] at hh
  have h1 := card_insert_indicator b P
  have h2 := card_insert_indicator a Q
  have h3 := h.balanced
  unfold rowType
  omega
private def fullAt (A : Finset G) (b a : G) (t r : ℕ) :=
  (full A b a).filter (fun i => rowType b a i.1 i.2 = t ∧ i.1.card = r)
private lemma mem_fullAt {i : Finset G × Finset G} :
    i ∈ fullAt A b a t r ↔
      FullRow A b a i.1 i.2 ∧ rowType b a i.1 i.2 = t ∧ i.1.card = r := by
  rw [fullAt,mem_filter,mem_full]
private def fullCount (A : Finset G) (t r : ℕ) : ℕ :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, (fullAt A b a t r).card
private def exchangeMass (A : Finset G) (t r : ℕ) : ℝ :=
  (fullCount A t r : ℝ) / (2 * (pairs A.card : ℝ) * 4^r)
end
end FormalLayers
end

section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}
private def baseVals (A : Finset G) (a : G) : Finset (G × ℕ) :=
  (A.erase a).powerset.image fun S => wordVal S.val
private def unusedStamps (A : Finset G) (a : G) : Finset (G × ℕ) :=
  (stamps A).filter fun z => ¬ Used A a z
private def offset (a : G) (z : G × ℕ) : G := z.1 - z.2 • a
private lemma baseVals_size (hv : UniqueSums A) (ha : a ∈ A) :
    (baseVals A a).card = 2^(A.card-1) := by
  unfold baseVals
  rw [card_image_of_injOn, card_powerset, card_erase_of_mem ha]
  intro S hs T ht e
  exact same_subset hv ((mem_powerset.mp hs).trans (erase_subset a A))
    ((mem_powerset.mp ht).trans (erase_subset a A)) e
private lemma baseVals_disjoint (hv : UniqueSums A) (a : G) :
    Disjoint (baseVals A a) (unusedStamps A a) := by
  refine disjoint_left.mpr ?_
  intro z hz h
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
  obtain ⟨T,ht,b,hb,e⟩ := mem_stamps.mp (mem_filter.mp h).1
  exact stamp_not_subset hv ht hb
    (val_le_iff.mpr ((mem_powerset.mp hs).trans (erase_subset a A))) e.symm
private lemma unused_union (hv : UniqueSums A) (ha : a ∈ A)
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
private lemma offset_pad (ha : a ∈ A) {x y : G × ℕ} (e : offset a x = offset a y)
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
private theorem offset_injective (hv : UniqueSums A) (ha : a ∈ A) :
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
private theorem capacity [Fintype G] (hv : UniqueSums A) (ha : a ∈ A) :
    2^(A.card-1) + (unusedStamps A a).card ≤ Fintype.card G := by
  have h := card_le_univ ((baseVals A a ∪ unusedStamps A a).image (offset a))
  rwa [card_image_of_injOn (offset_injective hv ha), card_union_of_disjoint
    (baseVals_disjoint hv a), baseVals_size hv ha] at h
end
end FormalCuts
end

section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}
private def stamped (m : Σ _ : Finset G, G) := stamp m.1 m.2
private def charge (A : Finset G) (a : G) (z : G × ℕ) : ℝ :=
  if Used A a z then 0 else ((pivots A z).card : ℝ)⁻¹
private lemma charge_nonneg (A : Finset G) (a : G) (z : G × ℕ) : 0 ≤ charge A a z := by
  unfold charge
  split_ifs <;> positivity
private lemma charge_at (hv : UniqueSums A) (a : G) (hz : z ∈ stamps A) :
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
private theorem charge_count (hv : UniqueSums A) (a : G) :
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

section
namespace FormalCuts
open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}
private lemma cost_le_max (n l r : ℕ) {x y : ℝ} (h : 0 ≤ x) (g : 0 ≤ y)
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
private lemma cost_pointwise (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S) :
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
private lemma sumCuts_complement (A : Finset G) (f : Finset G → G → G → ℝ) :
    sumCuts A (fun S b a => f (A\S) a b) = sumCuts A f := by
  unfold sumCuts
  refine sum_bij' (fun S _ => A\S) (fun S _ => A\S)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs))
    (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)) ?_
  intro S hs
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs), sum_comm]
private lemma one_side [Fintype G] (hv : UniqueSums A) :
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
private theorem cut_cost [Fintype G] (hv : UniqueSums A) :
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
private theorem cut_density [Fintype G] (hv : UniqueSums A)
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
private theorem cyclic_cut_density {M : ℕ} [NeZero M] {B : Finset (ZMod M)}
    (hv : Research.Modulus.Valid B) (hn : 100 ≤ B.card) (hM : M ≤ 2^B.card) :
    67/256 * total B < incidences B (edge B) :=
  cut_density (unique_of_valid hv) hn (by rwa [ZMod.card])
end
end FormalCuts
end

section
namespace FormalCuts
open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] {K : Type*} [AddCommMonoid K]
private def overPairs (A : Finset G) (f : G → G → K) : K :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, f b a
variable [AddCommGroup G]
private def properMass (A : Finset G) (b a : G) : ℚ :=
  ∑ i ∈ proper A b a, mass i.1.card i.2.card
variable {M : ℕ} {A S : Finset (ZMod M)} {b a : ZMod M}
private lemma proper_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (proper A b a) Prod.fst Prod.snd :=
  (proper_fixed A b a).crossing_of_balanced hv (fun _ hi => (mem_proper.mp hi).balanced)
private lemma edge_indicator (hv : Research.Modulus.Valid A)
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
private lemma cylinder_mass (p q n : ℕ) (h : p+q+2 ≤ n) :
    (↑(2^(n-(p+q+2)):ℕ):ℝ) = 2^n / 4 * (mass p q : ℝ) := by
  have eq : (2:ℝ)^n = 2^(n-(p+q+2)) * (2^(p+q)*4) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add, ← pow_add, Nat.sub_add_cancel h]
  rw [eq, mass]
  push_cast
  field_simp
private lemma cut_pair (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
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
private theorem cut_exchange_identity (hv : Research.Modulus.Valid A) :
    incidences A (edge A) = 2^A.card / 4 * ((overPairs A (properMass A) : ℚ) : ℝ) := by
  rw [incidences, sumCuts_by_pair,overPairs,Rat.cast_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [Rat.cast_sum,mul_sum]
  exact sum_congr rfl fun _ ha => cut_pair hv hb ha
private theorem many_exchanges [NeZero M] (hv : Research.Modulus.Valid A)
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

section
namespace FormalCuts
open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
private def matched (A : Finset (ZMod M)) (b c : ZMod M) : Prop :=
  ∃ u a : ZMod M, ProperRow A b c {u} {a}
private def helpers (A : Finset (ZMod M)) (b a : ZMod M) : Finset (ZMod M) :=
  A.filter (fun u => ∃ c ∈ A.erase b, ProperRow A b c {u} {a})
private lemma helper_iff : u ∈ helpers A b a ↔ ∃ c ∈ A.erase b, ProperRow A b c {u} {a} := by
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨c,hc,h⟩
  exact mem_filter.mpr ⟨h.pos.sub (mem_singleton_self u),c,hc,h⟩
private lemma matched_flip : matched A b a ↔ matched A a b := by
  constructor <;> rintro ⟨x,y,h⟩ <;> exact ⟨y,x,h.symm⟩
private lemma single_eq (h : ProperRow A b c {u} {a}) : b+b+u = c+c+a := by
  simpa using h.eq
private lemma single_data (h : ProperRow A b c {u} {a}) :
    u ∈ A ∧ a ∈ A ∧ u ≠ b ∧ u ≠ c ∧ a ≠ b ∧ a ≠ c ∧ u ≠ a := by
  refine ⟨h.pos.sub (mem_singleton_self u),h.neg.sub (mem_singleton_self a),
    ?_,?_,?_,?_,?_⟩
  · exact fun e => h.pos.out_b (mem_singleton.mpr e.symm)
  · exact fun e => h.pos.out_a (mem_singleton.mpr e.symm)
  · exact fun e => h.neg.out_b (mem_singleton.mpr e.symm)
  · exact fun e => h.neg.out_a (mem_singleton.mpr e.symm)
  · simpa using h.disj
private lemma helper_data (h : u ∈ helpers A b a) :
    u ∈ A ∧ a ∈ A ∧ u ≠ b ∧ a ≠ b ∧ u ≠ a := by
  obtain ⟨_,_,r⟩ := helper_iff.mp h
  obtain ⟨hu,ha,ub,_,ab,_,ua⟩ := single_data r
  exact ⟨hu,ha,ub,ab,ua⟩
private lemma single_unique (board : Board A) {x y : ZMod M}
    (h : ProperRow A b c {u} {a}) (g : ProperRow A b c {x} {y}) :
    u = x ∧ a = y := by
  obtain ⟨hu,ha,_,_,_,_,ua⟩ := single_data h
  obtain ⟨hx,hy,_,_,_,_,xy⟩ := single_data g
  apply board.difference hu ha hx hy ua xy
  have hh := single_eq h
  have hg := single_eq g
  linear_combination hh - hg
private lemma helper_unique (board : Board A) {d : ZMod M} (hc : c ∈ A) (hd : d ∈ A)
    (h : ProperRow A b c {u} {a}) (g : ProperRow A b d {u} {a}) : c = d := by
  apply board.double c hc d hd
  exact add_right_cancel ((single_eq h).symm.trans (single_eq g))
private lemma impossible_twice {w v : Multiset (ZMod M)}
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
private lemma helper_forced (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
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
private lemma shared_helper (hv : Research.Modulus.Valid A)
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
private lemma proper_one_sided (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    helpers A b a = ∅ ∨ helpers A a b = ∅ := by
  by_contra! hne
  obtain ⟨u,hu⟩ := hne.1
  obtain ⟨v,hv'⟩ := hne.2
  obtain rfl := shared_helper hv hu hv'
  exact disjoint_left.mp h.disj (helper_forced hv h.symm hv') (helper_forced hv h hu)
end
end FormalCuts
end

section
namespace FormalCuts
open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
private lemma helper_total (board : Board A) (b : ZMod M) :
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
private lemma overPairs_swap {G K : Type*} [DecidableEq G] [AddCommMonoid K]
    (D : Finset G) (f : G → G → K) :
    overPairs D (fun b a => f a b) = overPairs D f := by
  have he (b : G) : D.erase b = D.filter (fun a => a ≠ b) := by
    ext x; simp [and_comm]
  unfold overPairs
  simp only [he, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr ne_comm rfl rfl
private def matchWeight (A : Finset (ZMod M)) (b a : ZMod M) : ℚ :=
  if matched A b a then 1 else 0
private def helpCount (A : Finset (ZMod M)) (b a : ZMod M) : ℕ :=
  (helpers A b a).card + (helpers A a b).card
private lemma helpCount_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    helpCount A b a = helpCount A a b := Nat.add_comm ..
private lemma helper_balance (board : Board A) :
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α]
private def block (P : Finset α) (x y : α) : Finset α := insert y (P.erase x)
variable {P Q L R : Finset α} {x y : α}
private theorem mem_block_iff {a : α} : a ∈ block P x y ↔ a = y ∨ a ≠ x ∧ a ∈ P := by
  simp [block]
@[simp] theorem mem_block (P : Finset α) (x y : α) : y ∈ block P x y :=
  mem_insert_self _ _
private theorem block_subset (P : Finset α) {Q : Finset α} (hy : y ∈ Q) (x : α) :
    block P x y ⊆ P ∪ Q := by
  intro u hu
  rcases mem_block_iff.mp hu with rfl | ⟨_,h⟩
  · exact mem_union_right _ hy
  · exact mem_union_left _ h
private theorem block_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    (block P x y).card = P.card := by
  have hn := disjoint_right.mp hd hy
  have hp := card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  rw [block, card_insert_of_notMem (by simp [hn]), card_erase_of_mem hx]
  omega
private theorem block_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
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
private theorem prob_extremes {E : Ranking α → Prop} (hp : Stable P E) (hq : Stable Q E)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => (E σ ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      prob E / ((P.card : ℚ)*Q.card) := by
  have cp : (0:ℚ) < P.card := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  have cq : (0:ℚ) < Q.card := by exact_mod_cast card_pos.mpr (show Q.Nonempty from ⟨y,hy⟩)
  have one := prob_extreme hp false hx
  have two := prob_extreme (hq.and (extreme_stable_off hx hd.symm false)) true hy
  apply (eq_div_iff (mul_pos cp cq).ne').mpr
  rw [mul_comm, mul_assoc, two, one]
private def Image (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop :=
  (Sep σ (block P x y) (block Q y x) ∧ Extreme false σ (block P x y) y) ∧
    Extreme true σ (block Q y x) x
private theorem Image.mid (h : Image σ P Q x y) : σ y < σ x :=
  h.1.1 _ (mem_block _ _ _) _ (mem_block _ _ _)
private theorem Image.left (h : Image σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x)
    (hd : Disjoint P Q) (hy : y ∈ Q) : σ a < σ y := by
  have le : σ a ≤ σ y := h.1.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd ha ((σ.injective eq).symm ▸ hy))
private theorem Image.right (h : Image σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y)
    (hd : Disjoint P Q) (hx : x ∈ P) : σ x < σ a := by
  have le : σ x ≤ σ a := h.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ ha))
private theorem image_of_bounds (mid : σ y < σ x)
    (left : ∀ a ∈ P, a ≠ x → σ a < σ y)
    (right : ∀ a ∈ Q, a ≠ y → σ x < σ a) : Image σ P Q x y := by
  have a : ∀ u ∈ block P x y, σ u ≤ σ y := by
    intro u hu
    rcases mem_block_iff.mp hu with rfl | ⟨hne,hp⟩
    · exact le_rfl
    · exact (left _ hp hne).le
  have b : ∀ v ∈ block Q y x, σ x ≤ σ v := by
    intro v hv
    rcases mem_block_iff.mp hv with rfl | ⟨hne,hq⟩
    · exact le_rfl
    · exact (right _ hq hne).le
  exact ⟨⟨fun u hu v hv => lt_of_le_of_lt (a u hu) (mid.trans_le (b v hv)),a⟩,b⟩
private theorem prob_image (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => Image σ P Q x y) = cost P.card Q.card / ((P.card : ℚ)*Q.card) := by
  have hb := block_disjoint hd hx hy
  unfold Image
  rw [prob_extremes (sep_stable (Or.inl (Subset.refl _)) (Or.inr hb))
    (sep_stable (Or.inr hb.symm) (Or.inl (Subset.refl _))) hb (mem_block _ _ _) (mem_block _ _ _),
    prob_sep _ _ hb, block_card hd hx hy, block_card hd.symm hy hx]
private theorem Image.pins {x' y' : α} (h : Image σ P Q x y)
    (h' : Image σ P Q x' y') (hx : x ∈ P) (hy : y ∈ Q)
    (hx' : x' ∈ P) (hy' : y' ∈ Q) (hd : Disjoint P Q) : x = x' ∧ y = y' := by
  constructor
  · by_contra ne
    exact lt_asymm ((h.left hx' (Ne.symm ne) hd hy).trans h.mid) ((h'.left hx ne hd hy').trans h'.mid)
  · by_contra ne
    exact lt_asymm (h.mid.trans (h.right hy' (Ne.symm ne) hd hx))
      (h'.mid.trans (h'.right hy ne hd hx'))
private def Inverted (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, Image σ P Q x y
private theorem prob_inverted_partition (hd : Disjoint P Q) :
    prob (fun σ => Inverted σ P Q) =
      ∑ x ∈ P, ∑ y ∈ Q, prob (fun σ => Image σ P Q x y) := by
  let E (x : α) (σ : Ranking α) := ∃ y ∈ Q, Image σ P Q x y
  have hp : prob (fun σ => Inverted σ P Q) = ∑ x ∈ P, prob (E x) := by
    apply prob_partition _ _ (fun _ => Iff.rfl)
    rintro σ x hx u hu ⟨y,hy,h⟩ ⟨v,hv,h'⟩
    exact (h.pins h' hx hy hu hv hd).1
  rw [hp]
  apply sum_congr rfl
  intro x hx
  exact prob_partition Q (fun y σ => Image σ P Q x y) (fun _ => Iff.rfl)
    (fun _ _ hy _ hv h h' => (h.pins h' hx hy hx hv hd).2)
private theorem prob_inverted (hd : Disjoint P Q) (hp : P.Nonempty) (hq : Q.Nonempty) :
    prob (fun σ => Inverted σ P Q) = cost P.card Q.card := by
  have p := card_pos.mpr hp
  have q := card_pos.mpr hq
  rw [prob_inverted_partition hd]
  calc
    _ = ∑ _x ∈ P, ∑ _y ∈ Q, cost P.card Q.card / ((P.card : ℚ)*Q.card) :=
      sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => prob_image hd hx hy
    _ = _ := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      field_simp
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α]
variable {P Q L R : Finset α} {x y : α}
private structure Fits (P Q : Finset α) (x y : α) (L R : Finset α) : Prop where
  pinL : y ∈ L
  pinR : x ∈ R
  sideL : ∀ a ∈ L, a ∈ P ∪ Q → a ∈ block P x y
  sideR : ∀ a ∈ R, a ∈ P ∪ Q → a ∈ block Q y x
private theorem Fits.internal (h : Fits P Q x y L R)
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
private theorem Fits.exact_of_size (h : Fits P Q x y L R)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (e : (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0)
    (hl : P.card ≤ L.card) (hr : Q.card ≤ R.card) :
    L = block P x y ∧ R = block Q y x := by
  exact ⟨eq_of_subset_of_card_le (h.internal e).1 ((block_card hd hx hy).le.trans hl),
    eq_of_subset_of_card_le (h.internal e).2 ((block_card hd.symm hy hx).le.trans hr)⟩
private theorem fits_crossing {s : Finset ι} {U V : ι → Finset α}
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hc : Crossing s U V) (hf : ∀ i ∈ s, Fits P Q x y (U i) (V i)) :
    Crossing s (fun i => U i \ (P ∪ Q)) (fun i => V i \ (P ∪ Q)) := by
  apply hc.strip
  intro i hi j hj a ha hb hmem
  exact disjoint_left.mp (block_disjoint hd hx hy)
    ((hf i hi).sideL a ha hmem) ((hf j hj).sideR a hb hmem)
variable [Fintype α] {σ : Ranking α}
private structure Gap (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop where
  disj : Disjoint P Q
  pos : x ∈ P
  neg : y ∈ Q
  img : Image σ P Q x y
private theorem Gap.left (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x) :
    σ a < σ y := h.img.left ha hne h.disj h.neg
private theorem Gap.right (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y) :
    σ x < σ a := h.img.right ha hne h.disj h.pos
private theorem Gap.le_last (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) :
    σ a ≤ σ x := by
  by_cases e : a = x
  · rw [e]
  exact ((h.left ha e).trans h.img.mid).le
private theorem Gap.first_le (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) :
    σ y ≤ σ a := by
  by_cases e : a = y
  · rw [e]
  exact (h.img.mid.trans (h.right ha e)).le
private theorem Gap.outside (h : Gap σ P Q x y) {a : α} (l : σ y < σ a) (r : σ a < σ x) :
    a ∉ P ∪ Q := by
  intro hmem
  rcases mem_union.mp hmem with hp | hq
  · exact lt_asymm l (h.left hp (fun e => r.ne (congrArg σ e)))
  · exact lt_asymm r (h.right hq (fun e => l.ne (congrArg σ e.symm)))
private theorem Gap.fits (h : Gap σ P Q x y)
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
private theorem Gap.fits_sep (h : Gap σ P Q x y)
    (hd : Disjoint L R) (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (sep : Sep σ L R) : Fits P Q x y L R :=
  h.fits hd lc rc (fun a ha b hb _ _ => sep a ha b hb)
private theorem Gap.fits_nested {a b : α} (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (left : σ y < σ b) (right : σ a < σ x) : Fits P Q x y L R := by
  have outsideA := h.outside (left.trans k.img.mid) right
  have outsideB := h.outside left (k.img.mid.trans right)
  apply h.fits k.disj lc rc
  intro u hu v hv uq vp
  have ua : u ≠ a := fun e => outsideA (mem_union_right _ (e ▸ uq))
  have vb : v ≠ b := fun e => outsideB (mem_union_left _ (e ▸ vp))
  exact ((k.left hu ua).trans k.img.mid).trans (k.right hv vb)
private theorem Gap.merge (h : Gap σ P Q x y) (hl : y ∈ L) (hr : x ∈ R)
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
private theorem merged_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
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
private theorem merged_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) (L : Finset α) :
    (block P x y ∪ (L \ (P ∪ Q))).card = P.card + (L \ (P ∪ Q)).card := by
  have d : Disjoint (block P x y) (L \ (P ∪ Q)) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (block_subset _ hy _ ha)
  rw [card_union_of_disjoint d, block_card hd hx hy]
private theorem prob_pinned (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hp : P ⊆ L) (hq : Q ⊆ R) (he : Disjoint L R) :
    prob (fun σ => (Sep σ L R ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      cost L.card R.card / ((P.card : ℚ)*Q.card) := by
  rw [prob_extremes (sep_stable (Or.inl hp) (Or.inr (he.mono_left hp)))
    (sep_stable (Or.inr (he.symm.mono_left hq)) (Or.inl hq)) hd hx hy, prob_sep _ _ he]
private theorem prob_image_sep_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}
private theorem Gap.compare (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (order : σ y ≤ σ b) :
    x = b ∨ σ a < σ x := by
  obtain ⟨t,ht,hr⟩ := cross
  have eq : t = x := by
    by_contra ne
    exact (h.left ht ne).not_ge (order.trans (k.first_le hr))
  subst t
  exact or_iff_not_imp_left.mpr (fun ne => k.right hr ne)
private theorem Gap.left_ne (h : Gap σ P Q x y) (k : Gap σ L R a b)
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
private def Nested (σ : Ranking α) (P Q L R : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, ∃ a ∈ L, ∃ b ∈ R,
    Image σ P Q x y ∧ Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x
private theorem first_gap (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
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
private theorem first_pins (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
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
private theorem nested_weight (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (w : ι → ℚ) (bounds : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ s, w i ≤ 2 + (∑ i ∈ s, w i * ∑ j ∈ s, ind (Nested σ (U i) (V i) (U j) (V j))) / 2 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let f (i j : ι) := ind (Nested σ (U i) (V i) (U j) (V j))
    have nonneg (i j : ι) : 0 ≤ f i j := ind_nonneg _
    by_cases small : s.card ≤ 2
    · apply le_add_of_le_of_nonneg
      · have val := sum_le_sum (s:=s) (fun i hi => (bounds i hi).2)
        rw [sum_const, nsmul_eq_mul, mul_one] at val
        exact val.trans (by exact_mod_cast small)
      · exact div_nonneg (sum_nonneg fun i hi => mul_nonneg (bounds i hi).1
          (sum_nonneg fun j _ => nonneg i j)) (by norm_num)
    obtain ⟨i,hi,x,y,g,pins⟩ := first_pins σ hd cross active (by omega)
    have sub := erase_subset i s
    have rest := ih _ (erase_ssubset hi) (fun j hj => hd j (sub hj))
      (cross.mono sub) (fun j hj => active j (sub hj)) (fun j hj => bounds j (sub hj))
    have inc : (∑ j ∈ s.erase i, w j * ∑ k ∈ s.erase i, f j k) ≤
        ∑ j ∈ s.erase i, w j * ∑ k ∈ s, f j k := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun k _ _ => nonneg j k)) (bounds j (sub hj)).1
    have two : 2 ≤ ∑ j ∈ s, f i j := by
      have count : (∑ j ∈ s.erase i, f i j) = (s.erase i).card := by
        have one (j : ι) (hj : j ∈ s.erase i) : f i j = 1 :=
          ind_true (pins j (sub hj) (mem_erase.mp hj).1).2.2
        rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f:=f i) (fun j _ _ => nonneg i j))
      rw [count, card_erase_of_mem hi]
      exact_mod_cast (show 2 ≤ s.card-1 by omega)
    have credit := mul_le_mul_of_nonneg_left two (bounds i hi).1
    change _ ≤ 2 + (∑ j ∈ s, w j * ∑ k ∈ s, f j k) / 2
    rw [← add_sum_erase s w hi, ← add_sum_erase s (fun j => w j * ∑ k ∈ s, f j k) hi]
    change _ ≤ 2 + (∑ j ∈ s.erase i, w j * ∑ k ∈ s.erase i, f j k) / 2 at rest
    linarith
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private theorem disp_block {L R : Finset (ZMod N)} {x y : ZMod N}
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    disp (block L x y) (block R y x) = disp L R - ((x-y)+(x-y)) := by
  have hn := disjoint_right.mp hd hy
  have hm := disjoint_left.mp hd hx
  simp only [disp,val_sum_id,block]
  rw [sum_insert (by simp [hn]),sum_insert (by simp [hm]),
    sum_erase_eq_sub hx, sum_erase_eq_sub hy]
  abel
private theorem Board.no_exact_swap (board : Board A)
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
private theorem Fixed.empty_singleton_bound (h : Fixed A s P Q z)
    (hp : ∀ i ∈ s, (P i).card = 0) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨x,hx⟩ := card_eq_one.mp (hq i hi)
  obtain ⟨y,hy⟩ := card_eq_one.mp (hq j hj)
  have pi := card_eq_zero.mp (hp i hi)
  have pj := card_eq_zero.mp (hp j hj)
  have eq := (h.shift i hi).trans (h.shift j hj).symm
  simp [disp,pi,pj,hx,hy] at eq
  exact h.inj i hi j hj (pi.trans pj.symm) (by rw [hx,hy,eq])
variable [NeZero N]
private theorem Fixed.image_bound22 (h : Fixed A s P Q z) (board : Board A)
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
private theorem Fixed.image_bound23 (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 2) (hq : ∀ i ∈ s, (Q i).card = 3)
    (σ : Ranking (ZMod N)) (active : ∀ i ∈ s, Inverted σ (P i) (Q i)) :
    s.card ≤ 3 := by
  classical
  by_contra no
  have hc := h.crossing board.valid (by
    intro i hi j hj
    rw [hp i hi, hq i hi, hp j hj, hq j hj])
  obtain ⟨i,hi,x,y,outer,strict⟩ := first_gap σ h.disj hc active (by omega)
  have sub := erase_subset i s
  obtain ⟨j,hj,a,b,gj,pins⟩ := first_pins σ (h.mono sub).disj (hc.mono sub)
    (fun j hj => active j (sub hj)) (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨l,r⟩ := strict j (sub hj) (mem_erase.mp hj).1 a b gj
  have ax : x ≠ a := fun e => r.ne (congrArg σ e.symm)
  have by' : y ≠ b := fun e => l.ne (congrArg σ e)
  have rest := erase_subset j (s.erase i)
  have ss := rest.trans sub
  have fit (k : ι) (hk : k ∈ (s.erase i).erase j) : Fits (P i) (Q i) x y (P k) (Q k) := by
    obtain ⟨m,hm,n,hn,img⟩ := active k (ss hk)
    have gk := Gap.mk (h.disj _ (ss hk)) hm hn img
    have ne := (mem_erase.mp (rest hk)).1
    obtain ⟨l',r'⟩ := strict k (ss hk) ne m n gk
    exact outer.fits_nested gk (hc k (ss hk) i hi ne) (hc i hi k (ss hk) ne.symm) l' r'
  have low (k : ι) (hk : k ∈ (s.erase i).erase j) : ({y,b} : Finset _) ⊆ P k :=
    insert_subset (fit k hk).pinL
      (singleton_subset_iff.mpr (pins k (rest hk) (mem_erase.mp hk).1).1)
  have high (k : ι) (hk : k ∈ (s.erase i).erase j) : ({x,a} : Finset _) ⊆ Q k :=
    insert_subset (fit k hk).pinR
      (singleton_subset_iff.mpr (pins k (rest hk) (mem_erase.mp hk).1).2.1)
  have small := ((h.mono ss).strip low high).empty_singleton_bound (by
    intro k hk
    rw [card_sdiff_of_subset (low k hk), hp k (ss hk), card_pair by']) (by
    intro k hk
    rw [card_sdiff_of_subset (high k hk), hq k (ss hk), card_pair ax])
  rw [card_erase_of_mem hj, card_erase_of_mem hi] at small
  omega
private theorem double_half_inj {x y : ZMod N}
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
private theorem Board.two_differences (board : Board A) {X Y : ι → ZMod N}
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
section
variable {Ω ι : Type*} [Fintype Ω]
private theorem prob_split (E F : Ω → Prop) :
    prob (fun ω => E ω ∧ F ω) + prob (fun ω => E ω ∧ ¬ F ω) = prob E := by
  unfold prob
  rw [← mean_add]
  congr 1
  funext ω
  by_cases h : F ω <;> simp [h]
private theorem sum_ind_eq (s : Finset ι) (G : ι → Prop) [DecidablePred G] :
    (∑ i ∈ s, ind (G i)) = ((s.filter G).card : ℚ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro i hi
  by_cases h : G i <;> simp [h]
private theorem ind_sum_le_card (s : Finset ι) (G : ι → Prop) :
    ∑ i ∈ s, ind (G i) ≤ s.card := by
  classical
  rw [sum_ind_eq]
  exact_mod_cast card_filter_le s G
private theorem prob_mult {s : Finset ι} {F : ι → Ω → Prop} (E : Ω → Prop) {k : ℕ}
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
private def Covered (s : Finset ι) (P Q : ι → Finset α) (σ : Ranking α) : Prop :=
  ∃ i ∈ s, Sep σ (P i) (Q i)
private def slack (s : Finset ι) (P Q : ι → Finset α) : ℚ :=
  1 - ∑ i ∈ s, cost (P i).card (Q i).card
private theorem slack_eq (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q) :
    slack s P Q = prob (fun σ => ¬ Covered s P Q σ) := by
  have split := prob_split (fun _ => True) (Covered s P Q)
  simp only [true_and,prob_true] at split
  have eq : prob (Covered s P Q) = ∑ i ∈ s, cost (P i).card (Q i).card := by
    rw [prob_partition (E:=Covered s P Q) s (fun i σ => Sep σ (P i) (Q i)) (fun _ => Iff.rfl) hc.unique_sep]
    exact sum_congr rfl fun i hi => prob_sep _ _ (hd i hi)
  unfold slack
  rw [← eq, ← split]
  ring
private theorem slack_nonneg (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q) :
    0 ≤ slack s P Q := sub_nonneg.mpr (bollobas hd hc)
private theorem uncovered_bound (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q)
    {k : ℕ} (cap : ∀ σ, ∀ u ⊆ t, (∀ i ∈ u, Inverted σ (P i) (Q i)) → u.card ≤ k) :
    ∑ i ∈ t, prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) ≤
      (k : ℚ) * slack s P Q := by
  rw [slack_eq hd hc]
  exact prob_mult _ cap
private theorem image_covered {i : ι} {x y : α}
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
private theorem image_inverted_split {L R : Finset α} (d : Disjoint L R)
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
private theorem one_image_charge {i : ι} (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α] {L R : Finset α} {x y : α}
private theorem block_undo (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    block (block L x y) y x = L := by
  have hn := disjoint_right.mp hd hy
  rw [block,block,erase_insert (by simp [hn]),insert_erase hx]
private theorem block_endpoint (hd : Disjoint L R) {v : α} (hy : y ∈ R)
    (h : y ∈ block L x v) : y = v := by
  rcases mem_block_iff.mp h with e | ⟨_,h'⟩
  · exact e
  · exact False.elim (disjoint_left.mp hd h' hy)
private def ExactSwap (L R U V : Finset α) (x y : α) : Prop :=
  U = block L x y ∧ V = block R y x
private theorem ExactSwap.symm {U V : Finset α} (h : ExactSwap L R U V x y)
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    ExactSwap U V L R y x := by
  rw [h.1,h.2]
  exact ⟨(block_undo hd hx hy).symm,(block_undo hd.symm hy hx).symm⟩
private theorem ExactSwap.unique {U V : Finset α} {u v : α} (h : ExactSwap L R U V x y)
    (g : ExactSwap L R U V u v) (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    x = u ∧ y = v := by
  have h1 : x ∈ block R v u := by rw [← g.2,h.2]; exact mem_block _ _ _
  have h2 : y ∈ block L u v := by rw [← g.1,h.1]; exact mem_block _ _ _
  exact ⟨block_endpoint hd.symm hx h1,block_endpoint hd hy h2⟩
omit [DecidableEq α] in
private theorem sum_pairs (P Q : Finset α) (f : α → α → Prop)
    [DecidablePred (fun a : α × α => f a.1 a.2)] :
    (∑ x ∈ P, ∑ y ∈ Q, ind (f x y)) =
      (((P ×ˢ Q).filter (fun a => f a.1 a.2) : Finset (α × α)).card : ℚ) := by
  classical
  rw [← sum_ind_eq,sum_product]
private theorem swap_uniqueness_count (hd : Disjoint L R) (U V : Finset α) :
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
private theorem Board.swaps_at_most_two (board : Board A)
    {L R : Finset (ZMod N)} (hl : L ⊆ A) (hr : R ⊆ A) (hd : Disjoint L R)
    (z : ZMod N) :
    ∑ x ∈ L, ∑ y ∈ R, ind (disp (block L x y) (block R y x) = z) ≤ 2 := by
  classical
  rw [sum_pairs]
  norm_cast
  apply board.two_differences (X:=Prod.fst) (Y:=Prod.snd) (z:=disp L R-z)
  · exact fun _ hi => hl (mem_product.mp (mem_filter.mp hi).1).1
  · exact fun _ hi => hr (mem_product.mp (mem_filter.mp hi).1).2
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact fun eq => disjoint_left.mp hd hx (eq.symm ▸ hy)
  · exact fun _ _ _ _ a b => Prod.ext a b
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp mem
    rw [disp_block hd hx hy] at eq
    rw [← eq]
    abel
private theorem Fixed.reverse_swaps (h : Fixed A s P Q z) (board : Board A)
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
private theorem Fixed.exceptions (h : Fixed A s P Q z) (board : Board A)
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private def small22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α) :=
  s.filter (fun i => (P i).card = 2 ∧ (Q i).card = 2)
private theorem basic22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α)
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
private theorem mass_s4 (h : Rows A s P Q) (board : Board A)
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
private theorem Fixed.balanced_medium (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 5/16 := by
  have ht : small22 s P Q ⊆ s := filter_subset _ _
  have bound := mass_s4 h.toRows board (h.crossing_of_balanced board.valid bal) (fun i hi => by
    have := big i hi
    have := bal i hi
    omega) (h.mono ht) (Subset.refl _)
  simpa using bound
private theorem sum_mass_strip {α : Type*} [DecidableEq α] {U V : ι → Finset α} {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ U i) (hy : ∀ i ∈ s, Y ⊆ V i) :
    ∑ i ∈ s, mass (U i).card (V i).card =
      mass X.card Y.card * ∑ i ∈ s, mass (U i \ X).card (V i \ Y).card := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mass_remove, card_sdiff_of_subset (hx i hi), card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]
private theorem Fixed.balanced_strict (h : Fixed A s P Q z) (board : Board A)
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
private theorem ratio_imbalance {p q : ℕ} (h : q+2 ≤ p) : ratio p q ≤ 1/4 := by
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
private theorem ratio_comm (p q : ℕ) : ratio p q = ratio q p := by
  unfold ratio
  rw [Nat.choose_symm_add, Nat.add_comm]
end
end Research.Modulus.SignedRows
end

section
namespace FormalCuts
open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
private lemma proper_mass_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    properMass A b a = properMass A a b := by
  refine sum_bij' (fun t _ => t.swap) (fun t _ => t.swap)
    (fun _ h => mem_proper.mpr (mem_proper.mp h).symm)
    (fun _ h => mem_proper.mpr (mem_proper.mp h).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i _
  simp [mass,add_comm]
private lemma proper_rank_pos (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (h : ProperRow A b a P Q) : 0 < P.card := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  by_contra! h'
  have he := h.eq
  rw [card_eq_zero.mp (by omega : P.card = 0),
    card_eq_zero.mp (by have := h.balanced; omega : Q.card = 0)] at he
  exact hne (board.double a ha b hb (by simpa using he.symm))
private lemma unmatched_rank (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (no : ¬ matched A b a) (h : ProperRow A b a P Q) : 2 ≤ P.card := by
  have hp := proper_rank_pos board hb ha h
  by_contra! lo
  obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : P.card = 1)
  obtain ⟨y,hy⟩ := card_eq_one.mp (by have := h.balanced; omega : Q.card = 1)
  exact no ⟨x,y,hx ▸ hy ▸ h⟩
private lemma proper_mass_third [NeZero M] (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    properMass A b a < 1/3 := by
  apply (proper_fixed A b a).balanced_strict board (fun _ hi => (mem_proper.mp hi).balanced)
  exact sub_ne_zero.mpr fun h => (mem_erase.mp ha).1
    (board.double a (mem_erase.mp ha).2 b hb h)
private lemma helper_matched (hv : Research.Modulus.Valid A) (m : matched A b a)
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
private lemma strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (cross : Crossing s P Q)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    Crossing s P (fun i => Q i \ H) := by
  intro i hi j hj ne
  obtain ⟨x,hx,hx'⟩ := cross i hi j hj ne
  exact ⟨x,hx,mem_sdiff.mpr ⟨hx',fun h => disjoint_left.mp (hd i hi) hx (fixed i hi h)⟩⟩
private lemma mass_strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    ∑ i ∈ s, mass (P i).card (Q i).card =
      1 / 2^H.card * ∑ i ∈ s, mass (P i).card ((Q i)\H).card := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simpa only [add_zero, card_sdiff_add_card_eq_card (fixed i hi), mass, zero_add]
    using mass_remove (P i).card ((Q i)\H).card 0 H.card
private def strippedPrice (k : ℕ) : ℚ := if k = 1 then 3/8 else 1/4
private lemma helper_unmatched [NeZero M] (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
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

section
namespace FormalCuts
open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
private def rowBound : ℚ := 67 / 256
private def slope : ℚ := 1/3 - rowBound
private def UnassistedBound (A : Finset (ZMod M)) : Prop :=
  ∀ b ∈ A, ∀ a ∈ A.erase b, ¬ matched A b a → helpCount A b a = 0 →
    properMass A b a ≤ rowBound
private def FewHelpers (A : Finset (ZMod M)) : Prop :=
  ∀ b ∈ A, ∀ a ∈ A.erase b, (helpers A b a).card ≤ 7
private lemma few_both (hv : Research.Modulus.Valid A) (few : FewHelpers A)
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
private lemma stripped_bound (k : ℕ) (hk : k ≤ 7) (hpos : 0 < k) :
    1 / 2^k * strippedPrice k ≤ rowBound - slope * k / 2 := by
  interval_cases k <;> norm_num [rowBound,slope,strippedPrice]
private lemma helper_active [NeZero M] (board : Board A) (few : FewHelpers A) (hb : b ∈ A)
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
private lemma pair_bound [NeZero M] (board : Board A) (few : FewHelpers A) (sharp : UnassistedBound A)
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
private lemma pair_rhs_sum (board : Board A) :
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
private theorem average_upper [NeZero M] (board : Board A) (few : FewHelpers A) (sharp : UnassistedBound A) :
    overPairs A (properMass A) ≤ rowBound * ((A.card:ℚ)*(A.card-1)) := by
  rw [← pair_rhs_sum board]
  exact sum_le_sum fun _ hb => sum_le_sum fun _ ha => pair_bound board few sharp hb ha
private theorem large_alternative [NeZero M] (board : Board A) (sharp : UnassistedBound A)
    (hn : 100 ≤ A.card) (hM : M ≤ 2^A.card) :
    ∃ b ∈ A, ∃ a ∈ A.erase b, 8 ≤ (helpers A b a).card := by
  by_contra! h
  have few : FewHelpers A := fun _ hb _ ha => Nat.lt_succ_iff.mp (h _ hb _ ha)
  exact (many_exchanges board.valid hn hM).not_ge (average_upper board few sharp)
end
end FormalCuts
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
private def step (c b : ZMod M) : ZMod M := b+b-c
private def domain (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  A.filter fun b => step c b ∈ A
private def triangles (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  (domain A c).filter fun b =>
    step c b ∈ domain A c ∧ step c (step c b) ∈ domain A c ∧
    step c (step c (step c b)) = b ∧ step c b ≠ b
private def matchType (A : Finset (ZMod M)) (b a : ZMod M) : ℤ :=
  if matched A b a then 0
  else if (fullAt A b a 1 1).Nonempty then 1
  else if (fullAt A b a 2 1).Nonempty then 2 else -1
private def helpTag (A : Finset (ZMod M)) (b a : ZMod M) : ℤ :=
  if (helpers A b a).Nonempty ∧ (helpers A a b).Nonempty then -2
  else (helpCount A b a : ℤ)
private def classTag (A : Finset (ZMod M)) (b a : ZMod M) : ℤ × ℤ :=
  (matchType A b a,helpTag A b a)
private def ordered (A : Finset (ZMod M)) : Finset (ZMod M × ZMod M) :=
  (A ×ˢ A).filter fun i => i.2 ≠ i.1
private def classPairs (A : Finset (ZMod M)) (m j : ℤ) : Finset (ZMod M × ZMod M) :=
  (ordered A).filter fun i => classTag A i.1 i.2 = (m,j)
private def classP (A : Finset (ZMod M)) (m j : ℤ) : ℝ :=
  (classPairs A m j).card / (2 * (pairs A.card : ℝ))
private def classMass (A : Finset (ZMod M)) (m j : ℤ) (t r : ℕ) : ℝ :=
  if 2 ≤ r then
    (∑ i ∈ classPairs A m j, ((fullAt A i.1 i.2 t r).card : ℝ)) /
      (2 * (pairs A.card : ℝ) * 4^r)
  else 0
private def triFreq [NeZero M] (A : Finset (ZMod M)) : ℝ :=
  (∑ c : ZMod M, if (domain A c).card = 5 then ((triangles A c).card : ℝ) else 0) /
    (pairs A.card : ℝ)
private def profile [NeZero M] (A : Finset (ZMod M)) : Var → ℝ
  | .p m j => classP A m j
  | .mass m j t r => classMass A m j t r
  | .tri => triFreq A
  | .exchange t r => exchangeMass A t r
  | _ => 0
private lemma mem_ordered {i : ZMod M × ZMod M} :
    i ∈ ordered A ↔ i.1 ∈ A ∧ i.2 ∈ A.erase i.1 := by
  simp only [ordered,mem_filter,mem_product,mem_erase]
  tauto
private lemma mem_classPairs {i : ZMod M × ZMod M} {m j : ℤ} :
    i ∈ classPairs A m j ↔ i.1 ∈ A ∧ i.2 ∈ A.erase i.1 ∧ classTag A i.1 i.2 = (m,j) := by
  rw [classPairs,mem_filter,mem_ordered,and_assoc]
private lemma sum_ordered {K : Type*} [AddCommMonoid K] (A : Finset (ZMod M)) (f : ZMod M → ZMod M → K) :
    (∑ i ∈ ordered A, f i.1 i.2) = overPairs A f := by
  rw [ordered,sum_filter,sum_product,overPairs]
  refine sum_congr rfl fun b _ => ?_
  have eq : A.erase b = A.filter (fun a => a ≠ b) := by ext a; simp [and_comm]
  rw [eq,sum_filter]
end
end FormalExchange
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
private abbrev Inventory (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)
private def higher (A : Finset (ZMod M)) (b a : ZMod M) : Finset (Inventory M) :=
  (full A b a).filter fun i => 2 ≤ i.1.card
private lemma mem_higher {i : Inventory M} :
    i ∈ higher A b a ↔ FullRow A b a i.1 i.2 ∧ 2 ≤ i.1.card := by
  rw [higher,mem_filter,mem_full]
private lemma full_fixed (A : Finset (ZMod M)) (b a : ZMod M) :
    Fixed A (full A b a) Prod.fst Prod.snd ((a+a)-(b+b)) where
  pos _ hi := (mem_full.mp hi).pos
  neg _ hi := (mem_full.mp hi).neg
  disj _ hi := (mem_full.mp hi).disj
  inj _ _ _ _ hp hq := Prod.ext hp hq
  shift i hi := by
    unfold disp
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (b+b)]
    exact (mem_full.mp hi).eq
private lemma full_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (full A b a) Prod.fst Prod.snd :=
  (full_fixed A b a).crossing_of_balanced hv (fun _ hi => (mem_full.mp hi).balanced)
private lemma higher_fixed (A : Finset (ZMod M)) (b a : ZMod M) :
    Fixed A (higher A b a) Prod.fst Prod.snd ((a+a)-(b+b)) :=
  (full_fixed A b a).mono (filter_subset ..)
private lemma higher_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (higher A b a) Prod.fst Prod.snd :=
  (full_cross hv b a).mono (filter_subset ..)
private lemma proper_full (h : ProperRow A b a P Q) : FullRow A b a P Q :=
  ⟨h.pos.sub,h.neg.sub,h.disj,h.equal⟩
private lemma proper_type (h : ProperRow A b a P Q) : rowType b a P Q = 0 := by
  simp [rowType,h.pos.out_b,h.neg.out_a]
private lemma type_zero (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (h : FullRow A b a P Q) (t : rowType b a P Q = 0) : ProperRow A b a P Q := by
  have hp : b ∉ P := by intro k; simp [rowType,k] at t
  have hq : a ∉ Q := by intro k; simp [rowType,k] at t
  have uni : UniqueSums A := unique_of_valid hv
  exact ⟨⟨h.pos,hp,h.out_a uni hb ha⟩,⟨h.neg,h.out_b uni hb ha,hq⟩,h.disj,h.equal⟩
private lemma full_forces (hv : Research.Modulus.Valid A) (h : FullRow A b a P Q)
    (miss : a ∉ Q) : helpers A b a ⊆ Q := by
  intro u hu
  obtain ⟨huA,haA,_,_,hua⟩ := helper_data hu
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  by_contra miss'
  refine impossible_twice hv (mem_erase.mp hc).2
    (((Supported.of_sub h.neg).cons haA).cons huA) ?_ (Supported.of_sub h.pos) ?_ ?_
  · simp [Multiset.nodup_cons,hua,miss,miss',Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def, h.balanced]
  · rw [Multiset.sum_cons,Multiset.sum_cons]
    linear_combination single_eq g - h.eq
private lemma full_unique (board : Board A) {i j : Inventory M}
    (hi : i ∈ full A b a) (hj : j ∈ full A b a)
    (ri : i.1.card = 1) (rj : j.1.card = 1) : i = j := by
  have h := mem_full.mp hi
  have g := mem_full.mp hj
  have eq := ((full_fixed A b a).shift i hi).trans ((full_fixed A b a).shift j hj).symm
  obtain ⟨hp,hq⟩ := board.singleton_unique h.pos h.neg g.pos g.neg h.disj g.disj
    ri (h.balanced.symm.trans ri) rj (g.balanced.symm.trans rj) eq
  exact Prod.ext hp hq
private lemma single_uniq_type (board : Board A) {t r : ℕ}
    (h : (fullAt A b a t 1).Nonempty) (g : (fullAt A b a r 1).Nonempty) : t = r := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  obtain ⟨hi,ti,ri⟩ := mem_fullAt.mp hi
  obtain ⟨hj,tj,rj⟩ := mem_fullAt.mp hj
  obtain rfl := full_unique board (i:=i) (j:=j) (mem_full.mpr hi) (mem_full.mpr hj) ri rj
  exact ti.symm.trans tj
private lemma full_match_iff (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A) :
    (fullAt A b a 0 1).Nonempty ↔ matched A b a := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨h,t,k⟩ := mem_fullAt.mp hi
    have row := type_zero hv hb ha h t
    obtain ⟨x,hx⟩ := card_eq_one.mp k
    obtain ⟨y,hy⟩ := card_eq_one.mp (h.balanced.symm.trans k)
    rw [hx,hy] at row
    exact ⟨x,y,row⟩
  · rintro ⟨x,y,h⟩
    exact ⟨({x},{y}), mem_fullAt.mpr ⟨proper_full h, proper_type h,card_singleton x⟩⟩
private lemma matchType_zero : matchType A b a = 0 ↔ matched A b a := by
  unfold matchType
  split_ifs <;> simp_all
private lemma matchType_full (board : Board A) (hb : b ∈ A) (ha : a ∈ A) {t : ℕ}
    (ht : (fullAt A b a t 1).Nonempty) : matchType A b a = t := by
  have bound : t ≤ 2 := by
    obtain ⟨i,hi⟩ := ht
    rw [← (mem_fullAt.mp hi).2.1]
    exact rowType_le ..
  unfold matchType
  rw [← full_match_iff board.valid hb ha]
  split_ifs with h0 h1 h2
  · exact_mod_cast single_uniq_type board h0 ht
  · exact_mod_cast single_uniq_type board h1 ht
  · exact_mod_cast single_uniq_type board h2 ht
  · interval_cases t <;> contradiction
private lemma single_type_match (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (h : FullRow A b a P Q) (r : P.card = 1) : matchType A b a = rowType b a P Q :=
  matchType_full board hb ha (t:=rowType b a P Q)
    ⟨(P,Q),mem_fullAt.mpr ⟨h,rfl,r⟩⟩
private lemma full_if_matchType (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    {t : ℕ} (ht : matchType A b a = t) : (fullAt A b a t 1).Nonempty := by
  unfold matchType at ht
  rw [← full_match_iff hv hb ha] at ht
  split_ifs at ht with h k l
  · have : t = 0 := by omega
    rwa [this]
  · have : t = 1 := by omega
    rwa [this]
  · have : t = 2 := by omega
    rwa [this]
private lemma fullAt_flip {i : Inventory M} {t r : ℕ} (h : i ∈ fullAt A b a t r) :
    i.swap ∈ fullAt A a b t r := by
  obtain ⟨h,t',r'⟩ := mem_fullAt.mp h
  exact mem_fullAt.mpr ⟨h.symm,(rowType_symm ..).symm.trans t',h.balanced.symm.trans r'⟩
private lemma fullAt_nonempty_flip {t r : ℕ} :
    (fullAt A b a t r).Nonempty ↔ (fullAt A a b t r).Nonempty := by
  constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i.swap,fullAt_flip hi⟩
private lemma matchType_swap : matchType A b a = matchType A a b := by
  unfold matchType
  simp only [matched_flip (A:=A) (b:=b) (a:=a),fullAt_nonempty_flip (A:=A) (b:=b) (a:=a)]
private lemma helpTag_swap : helpTag A b a = helpTag A a b := by
  simp only [helpTag, and_comm, helpCount_swap A b a]
private lemma classTag_swap : classTag A b a = classTag A a b := by
  rw [classTag,classTag,matchType_swap,helpTag_swap]
private lemma singleton_reversed (hv : Research.Modulus.Valid A)
    (h : FullRow A b a {u} {v}) {i : Inventory M} (hi : i ∈ higher A b a) :
    u ∈ i.2 ∧ v ∈ i.1 := by
  have g : ({u},{v}) ∈ full A b a := mem_full.mpr h
  have hl := (mem_higher.mp hi).2
  have k := (mem_filter.mp hi).1
  have ne : i ≠ ({u},{v}) := by rintro rfl; simp at hl
  obtain ⟨x,hx,hx'⟩ := full_cross hv b a i k _ g ne
  obtain ⟨y,hy,hy'⟩ := full_cross hv b a _ g i k ne.symm
  exact ⟨mem_singleton.mp hy ▸ hy',mem_singleton.mp hx' ▸ hx⟩
private lemma higher_matchType (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (h : (higher A b a).Nonempty) : matchType A b a ≤ 0 := by
  by_contra! hpos
  have hm := full_if_matchType board.valid hb ha (Int.toNat_of_nonneg hpos.le).symm
  obtain ⟨⟨P,Q⟩,hp⟩ := hm
  obtain ⟨hp,_,r⟩ := mem_fullAt.mp hp
  change FullRow A b a P Q at hp
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show P.card = 1 from r)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (hp.balanced.symm.trans r)
  obtain ⟨i,hi⟩ := h
  have g := (mem_higher.mp hi).1
  obtain ⟨hu,hv⟩ := singleton_reversed board.valid hp hi
  have bne : b ≠ u := fun e => g.out_b (unique_of_valid board.valid) hb ha (e.symm ▸ hu)
  have ane : a ≠ v := fun e => g.out_a (unique_of_valid board.valid) hb ha (e.symm ▸ hv)
  rw [single_type_match board hb ha hp r] at hpos
  simp [rowType,bne,ane] at hpos
end
end FormalExchange
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
private def center (b a : ZMod M) := b+b-a
private lemma center_swap : center b a = center a b ↔ b+b+b = a+a+a := by
  unfold center
  rw [sub_eq_sub_iff_add_eq_add]
@[simp] lemma step_center (b a : ZMod M) : step (center b a) b = a := by
  unfold step center; abel
@[simp] lemma center_step (c b : ZMod M) : center b (step c b) = c := by
  unfold center step; abel
private lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter
private lemma step_inj (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (e : step c b = step c a) : b = a :=
  board.double b hb a ha (sub_left_inj.mp e)
private lemma domain_input (hb : b ∈ A) (ha : a ∈ A) : b ∈ domain A (center b a) :=
  mem_domain.mpr ⟨hb,by rwa [step_center]⟩
private lemma center_out (board : Board A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    center b a ∉ A := by
  intro hc
  have eq : b - a = center b a - b := by unfold center; abel
  have neq : center b a ≠ b := by
    intro same
    rw [same,sub_self] at eq
    exact hne (sub_eq_zero.mp eq).symm
  exact hne (board.difference hb ha hc hb hne.symm neq eq).2
private lemma center_outside (board : Board A) (h : 2 ≤ (domain A c).card) : c ∉ A := by
  by_contra hc
  have sub : domain A c ⊆ {c} := by
    intro b hb
    obtain ⟨hb,ha⟩ := mem_domain.mp hb
    by_cases h : step c b = b
    · exact mem_singleton.mpr (by unfold step at h; linear_combination h)
    · exact (center_out board hb ha h (by rwa [center_step])).elim
  have k := card_le_card sub
  simp at k
  omega
private def others (A : Finset (ZMod M)) (b a : ZMod M) :=
  ((domain A (center b a)).erase b).erase a
private def otherInputs (A : Finset (ZMod M)) (b a : ZMod M) :=
  (others A b a).filter (fun x => step (center b a) x ≠ b)
private lemma mem_others : c ∈ others A b a ↔
    c ≠ a ∧ c ≠ b ∧ c ∈ A ∧ step (center b a) c ∈ A := by
  rw [others, mem_erase,mem_erase,mem_domain]
private lemma mem_otherInputs : c ∈ otherInputs A b a ↔
    c ≠ a ∧ c ≠ b ∧ c ∈ A ∧ step (center b a) c ∈ A ∧ step (center b a) c ≠ b := by
  simp only [otherInputs,mem_filter,mem_others,and_assoc]
private lemma properRow_single (hu : u ∈ A) (ha : a ∈ A)
    (ub : u ≠ b) (uc : u ≠ c) (ab : a ≠ b) (ac : a ≠ c) (ua : u ≠ a)
    (eq : b+b+u = c+c+a) : ProperRow A b c {u} {a} := by
  refine ⟨⟨singleton_subset_iff.mpr hu,by simp [ub.symm],by simp [uc.symm]⟩,
    ⟨singleton_subset_iff.mpr ha,by simp [ab.symm],by simp [ac.symm]⟩,
    by simp [ua], dblStamp_iff.mpr ⟨by simp,by simpa using eq⟩⟩
private lemma helper_image (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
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
private theorem helper_card (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (helpers A b a).card = (otherInputs A b a).card := by
  rw [helper_image board hb ha]
  apply card_image_of_injOn
  intro c hc d hd e
  exact step_inj board (mem_otherInputs.mp hc).2.2.1 (mem_otherInputs.mp hd).2.2.1 e
private lemma helper_size (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (helpers A b a).card + 1 ≤ (domain A (center b a)).card := by
  rw [helper_card board hb ha]
  have sub : otherInputs A b a ⊆ (domain A (center b a)).erase b :=
    (filter_subset ..).trans (erase_subset ..)
  exact (Nat.add_le_add_right (card_le_card sub) 1).trans_eq
    (card_erase_add_one (domain_input hb (mem_erase.mp ha).2))
private lemma helper_followed (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (f : a ∈ domain A (center b a)) :
    (helpers A b a).card + 2 ≤ (domain A (center b a)).card := by
  rw [helper_card board hb ha]
  have h := card_le_card (show otherInputs A b a ⊆ others A b a from filter_subset ..)
  have st := card_erase_add_one (domain_input hb (mem_erase.mp ha).2)
  have ht := card_erase_add_one (mem_erase.mpr ⟨(mem_erase.mp ha).1,f⟩)
  unfold others at h
  omega
private theorem nine_arrows [NeZero M] (board : Board A) (sharp : UnassistedBound A)
    (hn : 100 ≤ A.card) (hM : M ≤ 2^A.card) :
    ∃ c : ZMod M, 9 ≤ (domain A c).card := by
  obtain ⟨b,hb,a,ha,hk⟩ := large_alternative board sharp hn hM
  exact ⟨center b a, (Nat.add_le_add_right hk 1).trans (helper_size board hb ha)⟩
end
end FormalExchange
end

section
namespace Research.Modulus
private theorem triple_ne_repeated {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {a b z x y : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    a+b+z ≠ x+x+y := by
  intro eq
  let v : Multiset (ZMod N) := {a,b,z}
  let w : Multiset (ZMod N) := {x,x,y}
  have nd : v.Nodup := by simp [v, hab, haz, hbz]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro p hp
    simp [v] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have mem : ∀ p ∈ w, p ∈ A := by
    intro p hp
    simp [w] at hp
    rcases hp with rfl | rfl <;> assumption
  have same := subword_eq_of_valid hv sub mem (by simp [v,w])
    (by simpa [v,w,add_assoc] using eq.symm)
  have bad : w.Nodup := same ▸ nd
  simp [w] at bad
private theorem antipodal_edge_transfer {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {a h x y z : ZMod N} (hh : h ≠ 0) (order : h+h=0)
    (ha : a ∈ A) (hb : a+h ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (edge : z=x+x-(a+a-y)) (occupied : z ∈ A ∨ z+h ∈ A) : z ∈ A := by
  rcases occupied with good | wrong
  · exact good
  by_contra absent
  have hab : a ≠ a+h := by intro e; exact hh (by simpa using e.symm)
  have invol : z+h+h=z := by rw [add_assoc,order,add_zero]
  have haz : a ≠ z+h := by
    intro e
    apply absent
    rwa [e,invol] at hb
  have hbz : a+h ≠ z+h := by
    intro e
    exact absent (add_right_cancel e ▸ ha)
  apply triple_ne_repeated hv ha hb wrong hx hy hab haz hbz
  calc
    a+(a+h)+(z+h) = (a+a+z)+(h+h) := by abel
    _ = x+x+y := by rw [order,add_zero,edge]; abel
private theorem affine_doubling_lifts {N : ℕ} {Q : Type*} [AddCommGroup Q]
    (π : ZMod N →+ Q) {A : Finset (ZMod N)} (hv : Valid A)
    {a h : ZMod N} (hh : h ≠ 0) (order : h+h=0)
    (kernel : ∀ t, π t=0 → t=0 ∨ t=h) (ha : a ∈ A) (hb : a+h ∈ A)
    {C : Q} (closed : ∀ x ∈ A, ∃ w ∈ A, π w=π x+π x-C) :
    ∃ c : ZMod N, π c=C ∧ ∀ x ∈ A, x+x-c ∈ A := by
  obtain ⟨y,hy,ey⟩ := closed a ha
  let c := a+a-y
  have ec : π c=C := by simp [c,map_sub,map_add,ey]
  refine ⟨c,ec,?_⟩
  intro x hx
  obtain ⟨w,hw,ew⟩ := closed x hx
  let z := x+x-c
  have ez : π z=π w := by simp [z,map_sub,map_add,ec,ew]
  have ek : π (w-z)=0 := by rw [map_sub,ez,sub_self]
  apply antipodal_edge_transfer hv hh order ha hb hx hy (z:=z) rfl
  rcases kernel (w-z) ek with e | e
  · exact Or.inl (sub_eq_zero.mp e ▸ hw)
  · have eq : w=z+h := by rw [add_comm]; exact (sub_eq_iff_eq_add).mp e
    exact Or.inr (eq ▸ hw)
end Research.Modulus
end

section
namespace Research.Modulus
open Finset
section FullFiber
variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)
private theorem antipodal_erase_injective (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Set.InjOn π ↑(A.erase b) := by
  intro x hx y hy he
  obtain ⟨hxb, hxA⟩ := mem_erase.mp hx
  obtain ⟨hyb, hyA⟩ := mem_erase.mp hy
  rcases kernel (x-y) (by rw [map_sub, he, sub_self]) with e | e
  · exact sub_eq_zero.mp e
  exfalso
  let v : Multiset (ZMod N) := {y,a}
  let w : Multiset (ZMod N) := {x,b}
  have nd : w.Nodup := by simp [w,hxb]
  have sub : w ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro z hz
    simp [w] at hz
    rcases hz with rfl | rfl <;> assumption
  have within : ∀ z ∈ v, z ∈ A := by
    intro z hz
    simp [v] at hz
    rcases hz with rfl | rfl <;> assumption
  have eq : y+a = x+b := by rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  have same := subword_eq_of_valid hv sub within (by simp [w,v])
    (by simpa [w,v] using eq)
  have impossible : b ∈ v := by rw [same]; simp [w]
  simp [v, Ne.symm hyb, Ne.symm hab] at impossible
private theorem antipodal_projected_counts (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b)
    (f : ZMod N → ℕ)
    (length : ∑ x ∈ A.erase b, f x = (A.erase b).card)
    (weight : ∑ x ∈ A.erase b, f x • π x = ∑ x ∈ A.erase b, π x) :
    ∀ x ∈ A.erase b, f x = 1 := by
  let base : ZMod N → ℕ := fun x => if x = b then 0 else f x
  have length' : (∑ x ∈ A, base x) = (A.erase b).card := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], add_zero, ← length]
    exact sum_congr rfl fun x hx => if_neg (mem_erase.mp hx).1
  have weight' : π (∑ x ∈ A, base x • x) = π (∑ x ∈ A.erase b, x) := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], zero_smul, add_zero,
      map_sum, map_sum, ← weight]
    apply sum_congr rfl
    intro x hx
    simp only [map_nsmul,base, if_neg (mem_erase.mp hx).1]
  let d := (∑ x ∈ A.erase b, x) - ∑ x ∈ A, base x • x
  have hd : π d = 0 := by simp only [d, map_sub, weight', sub_self]
  obtain ⟨c,hc,hval⟩ : ∃ c ∈ A, (∑ x ∈ A, base x • x) + c = ∑ x ∈ A, x := by
    rw [← sum_erase_add _ (fun x => x) hb]
    rcases kernel d hd with e | e
    · exact ⟨b,hb,congrArg (· + b) (sub_eq_zero.mp e).symm⟩
    · refine ⟨a,ha,?_⟩
      change (∑ x ∈ A.erase b, x) - (∑ x ∈ A, base x • x) = a - b at e
      rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  let g : ZMod N → ℕ := fun x => base x + if x = c then 1 else 0
  have gl : (∑ x ∈ A, g x) = A.card := by
    simp only [g, sum_add_distrib, length']
    simp [hc, card_erase_add_one hb]
  have gw : (∑ x ∈ A, g x • x) = ∑ x ∈ A, x := by
    simp only [g, add_smul, sum_add_distrib]
    simpa [ite_smul, hc] using hval
  have ones := hv g gl gw
  have cb : b = c := by
    by_contra h
    simpa [g,base,h] using ones b hb
  intro x hx
  simpa [g, base, ← cb, (mem_erase.mp hx).1] using ones x (mem_of_mem_erase hx)
private theorem antipodal_projection (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (same : π a = π b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Valid (A.image π) ∧ (A.image π).card + 1 = A.card := by
  have inj := antipodal_erase_injective π hv ha hb hab kernel
  have eq : A.image π = (A.erase b).image π := by
    apply Subset.antisymm _ (image_mono π (erase_subset _ _))
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : x = b
    · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab,ha⟩, h.symm ▸ same⟩
    · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨h,hx⟩, rfl⟩
  rw [eq]
  constructor
  · intro f length weight z hz
    rw [sum_image inj, card_image_of_injOn inj] at length
    rw [sum_image inj, sum_image inj] at weight
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact antipodal_projected_counts π hv ha hb kernel (f ∘ π) length weight x hx
  · rw [card_image_of_injOn inj, card_erase_add_one hb]
end FullFiber
section Cyclic
variable {N m : ℕ}
private def DoubleInj {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Set.InjOn (fun x : ZMod N => x+x) ↑A
private def foldMap (m : ℕ) : ZMod (2*m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 2) (ZMod m)
private theorem double_collision {x y : ZMod N} (h : x+x = y+y) (hne : x ≠ y) :
    2*(x-y).val = N := by
  have e : -(x-y) = x-y := by
    rw [neg_eq_iff_add_eq_zero]
    linear_combination h
  exact ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr hne)
private theorem even_of_not_doubleInj {A : Finset (ZMod N)} (h : ¬ DoubleInj A) :
    ∃ m, N = 2*m := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, _, y, _, he, hn⟩ := h
  exact ⟨(x-y).val, (double_collision he hn).symm⟩
private theorem foldMap_eq_zero_iff [NeZero m] (x : ZMod (2*m)) :
    foldMap m x = 0 ↔ x+x = 0 := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ZMod.natCast_eq_zero_iff, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    ← two_mul, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
private theorem foldMap_eq_iff [NeZero m] (x y : ZMod (2*m)) :
    foldMap m x = foldMap m y ↔ x+x = y+y := by
  rw [← sub_eq_zero, ← map_sub, foldMap_eq_zero_iff, ← sub_eq_zero (a := x+x),
    show (x-y)+(x-y) = (x+x)-(y+y) by abel]
private theorem foldMap_kernel [NeZero m] (x : ZMod (2*m)) (hx : foldMap m x = 0) :
    x = 0 ∨ x = (m : ZMod (2*m)) := by
  have h : -x = x := neg_eq_iff_add_eq_zero.mpr ((foldMap_eq_zero_iff x).mp hx)
  rcases (ZMod.neg_eq_self_iff _).mp h with h | h
  · exact Or.inl h
  · have hv : x.val = m := by omega
    exact Or.inr (by simpa only [hv] using (ZMod.natCast_zmod_val x).symm)
private theorem foldMap_full_fiber [NeZero m] {A : Finset (ZMod (2*m))}
    (h : ¬ DoubleInj A) :
    ∃ a ∈ A, a + (m : ZMod (2*m)) ∈ A := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, hx, y, hy, he, hn⟩ := h
  have e : x-y = (m : ZMod (2*m)) :=
    (foldMap_kernel _ (by rw [map_sub, (foldMap_eq_iff x y).mpr he, sub_self])).resolve_left
      (sub_ne_zero.mpr hn)
  exact ⟨y,hy, by rwa [add_comm, ← sub_eq_iff_eq_add.mp e]⟩
private theorem half_ne_zero [NeZero m] : (m : ZMod (2*m)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) (by have := NeZero.pos m; omega)
private theorem half_add_half (m : ℕ) : (m : ZMod (2*m)) + m = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
private theorem fold_preserves [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) :
    Valid (A.image (foldMap m)) ∧ (A.image (foldMap m)).card + 1 = A.card := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  have ne : a + (m : ZMod (2*m)) ≠ a := by
    simpa using (half_ne_zero (m := m))
  apply antipodal_projection (foldMap m).toAddMonoidHom hv hb ha ne
  · change foldMap m (a+m) = foldMap m a
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  · intro t ht
    simpa using foldMap_kernel t ht
private theorem valid_fold_step {A : Finset (ZMod N)} (hN : 0 < N)
    (hv : Valid A) (h : ¬ DoubleInj A) :
    ∃ m > 0, N = 2*m ∧ ∃ B : Finset (ZMod m),
      Valid B ∧ B.card + 1 = A.card ∧
      (m < 2^B.card ↔ N < 2^A.card) := by
  obtain ⟨m, rfl⟩ := even_of_not_doubleInj h
  have hm : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨vb,card⟩ := fold_preserves hv h
  refine ⟨m,hm,rfl,_,vb,card,?_⟩
  rw [← card, pow_succ, mul_comm _ 2, Nat.mul_lt_mul_left (by decide : 0 < 2)]
private theorem valid_fold_to_injective {A : Finset (ZMod N)}
    (hN : 0 < N) (hv : Valid A) :
    ∃ (m k : ℕ) (hm : m ∣ N), 0 < m ∧ N = 2^k * m ∧
      let B := A.image (ZMod.castHom hm (ZMod m))
      Valid B ∧ DoubleInj B ∧ B.card + k = A.card ∧
        (m < 2^B.card ↔ N < 2^A.card) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : DoubleInj A
    · refine ⟨N,0,dvd_refl N,hN,by simp,?_⟩
      have eq : A.image (ZMod.castHom (dvd_refl N) (ZMod N)) = A := by
        rw [ZMod.castHom_self]
        exact image_id
      simpa only [eq, Nat.add_zero, iff_self, and_true] using And.intro hv h
    obtain ⟨p,rfl⟩ := even_of_not_doubleInj h
    have hp : 0 < p := by omega
    have : NeZero p := ⟨by omega⟩
    obtain ⟨hb, card⟩ := fold_preserves hv h
    obtain ⟨m,k,hm,pos,eq,rest⟩ := ih p (by omega) hp hb
    let dv := dvd_trans hm (dvd_mul_left p 2)
    refine ⟨m,k+1,dv,pos,?_,?_⟩
    · rw [pow_succ, mul_comm _ 2, mul_assoc, ← eq]
    · have comp :
          (A.image (foldMap p)).image (ZMod.castHom hm (ZMod m)) =
          A.image (ZMod.castHom dv (ZMod m)) := by
        rw [image_image]
        change A.image ((ZMod.castHom hm (ZMod m)).comp (foldMap p)) = _
        rw [foldMap, ZMod.castHom_comp]
      simp only [comp] at rest
      obtain ⟨valid, inj, size, small⟩ := rest
      exact ⟨valid, inj, by omega, small.trans (by
        rw [← card, pow_succ, mul_comm _ 2, Nat.mul_lt_mul_left (by decide : 0 < 2)])⟩
private theorem fold_lifts_closure [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) {C : ZMod m}
    (closed : ∀ x ∈ A.image (foldMap m), x+x-C ∈ A.image (foldMap m)) :
    ∃ c : ZMod (2*m), foldMap m c = C ∧ ∀ x ∈ A, x+x-c ∈ A := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  apply affine_doubling_lifts (foldMap m).toAddMonoidHom hv half_ne_zero
    (half_add_half m) foldMap_kernel ha hb
  intro x hx
  exact mem_image.mp (closed _ (mem_image_of_mem _ hx))
private theorem valid_fold_induction
    (P : ∀ M : ℕ, Finset (ZMod M) → Prop)
    (base : ∀ (M) (B : Finset (ZMod M)), 0 < M → Valid B → DoubleInj B → P M B)
    (lift : ∀ (m) (A : Finset (ZMod (2*m))), 0 < m → Valid A → ¬ DoubleInj A →
      P m (A.image (foldMap m)) → P (2*m) A)
    {A : Finset (ZMod N)} (hN : 0 < N) (hv : Valid A) :
    P N A := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : DoubleInj A
    · exact base N A hN hv hn
    obtain ⟨m,rfl⟩ := even_of_not_doubleInj hn
    have hm : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    exact lift m A hm hv hn (ih m (by omega) hm (fold_preserves hv hn).1)
end Cyclic
end Research.Modulus
end

section
namespace Research.Modulus
open Finset
variable {N m : ℕ} {A B C : Finset (ZMod N)}
private def AffineEquivalent {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  ∃ (u v : ZMod N), IsUnit u ∧ A.image (fun x => u*x+v) = B
private theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)
private theorem AffineEquivalent.trans (ab : AffineEquivalent A B) (bc : AffineEquivalent B C) :
    AffineEquivalent A C := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,z,hw,rfl⟩ := bc
  refine ⟨w*u,w*v+z,hw.mul hu,?_⟩
  rw [image_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring
private theorem AffineEquivalent.refl (A : Finset (ZMod N)) : AffineEquivalent A A :=
  ⟨1,0,isUnit_one, by simp⟩
private theorem AffineEquivalent.symm (ab : AffineEquivalent A B) : AffineEquivalent B A := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,rfl⟩ := hu
  refine ⟨↑(w⁻¹),-(↑(w⁻¹)*v),(w⁻¹).isUnit,?_⟩
  rw [image_image]
  have id' :
      (fun x : ZMod N => ↑(w⁻¹)*x + -(↑(w⁻¹)*v)) ∘ (fun x => ↑w*x+v) = id := by
    funext x
    simp [mul_add, ← mul_assoc]
  rw [id', image_id]
private theorem AffineEquivalent.card_eq (ab : AffineEquivalent A B) : A.card = B.card := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  exact (card_image_of_injective _ (affine_injective hu v)).symm
private theorem AffineEquivalent.valid (ab : AffineEquivalent A B) (hv : Valid A) : Valid B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  have inj := (affine_injective hu v).injOn (s := (A : Set _))
  intro f length weight y hy
  rw [card_image_of_injOn inj, sum_image inj] at length
  rw [sum_image inj, sum_image inj] at weight
  let g := fun x => f (u*x+v)
  change ∑ x ∈ A, g x = A.card at length
  have term (x : ZMod N) : g x • (u*x+v) = u*(g x • x) + g x • v := by
    simp only [nsmul_eq_mul]
    ring
  change (∑ x ∈ A, g x • (u*x+v)) = ∑ x ∈ A, (u*x+v) at weight
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_smul, length, sum_const] at weight
  rw [← Finset.mul_sum A (fun x => x) u] at weight
  have same := hu.mul_right_injective (add_right_cancel weight)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hv g length same x hx
private theorem AffineEquivalent.valid_iff (ab : AffineEquivalent A B) : Valid A ↔ Valid B :=
  ⟨ab.valid,ab.symm.valid⟩
private theorem AffineEquivalent.doubleInj (ab : AffineEquivalent A B) (h : DoubleInj A) :
    DoubleInj B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have eq : u*(x+x) = u*(y+y) := by
    change u*x+v+(u*x+v) = u*y+v+(u*y+v) at he
    linear_combination he
  rw [h hx hy (hu.mul_right_injective eq)]
private theorem AffineEquivalent.doubleInj_iff (ab : AffineEquivalent A B) :
    DoubleInj A ↔ DoubleInj B := ⟨ab.doubleInj,ab.symm.doubleInj⟩
private theorem exists_unit_lift [NeZero N] (d : m ∣ N) {u : ZMod m} (hu : IsUnit u) :
    ∃ U : ZMod N, IsUnit U ∧ ZMod.castHom d (ZMod m) U = u := by
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective d hu.unit
  exact ⟨v.val,v.isUnit, (congrArg Units.val hv).trans hu.unit_spec⟩
private theorem lift_affine_equivalence [NeZero N] (d : m ∣ N)
    {D : Finset (ZMod m)}
    (ab : AffineEquivalent (A.image (ZMod.castHom d (ZMod m))) D) :
    ∃ A' : Finset (ZMod N), AffineEquivalent A A' ∧ A'.image (ZMod.castHom d (ZMod m)) = D := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨U,hU,rfl⟩ := exists_unit_lift d hu
  obtain ⟨V,rfl⟩ := ZMod.castHom_surjective d v
  refine ⟨_, ⟨U,V,hU,rfl⟩, ?_⟩
  rw [image_image,image_image]
  congr 1
  funext x
  simp only [Function.comp_apply,map_add,map_mul]
end Research.Modulus
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
private def shift (A : Finset (ZMod M)) (c : ZMod M) := A.image fun x => x-c
private lemma shift_equiv (A : Finset (ZMod M)) (c : ZMod M) : AffineEquivalent A (shift A c) :=
  ⟨1,-c,isUnit_one,by simp [shift,sub_eq_add_neg]⟩
private lemma shift_board (board : Board A) (c : ZMod M) : Board (shift A c) := by
  have he := shift_equiv A c
  have hd : DoubleInj A := fun _ hx _ hy e => board.double _ hx _ hy e
  exact ⟨he.valid board.valid,fun _ hx _ hy e => he.doubleInj hd hx hy e⟩
@[simp] lemma shift_size (A : Finset (ZMod M)) (c : ZMod M) : (shift A c).card = A.card :=
  (shift_equiv A c).card_eq.symm
@[simp] lemma mem_shift : x ∈ shift A c ↔ x+c ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩
@[simp] lemma sub_mem_shift : x-c ∈ shift A c ↔ x ∈ A := by simp
private lemma shift_step (b a c : ZMod M) : step (b-c) (a-c) = step b a - c := by
  unfold step; abel
private lemma shift_domain (A : Finset (ZMod M)) (b c : ZMod M) :
    domain (shift A c) (b-c) = shift (domain A b) c := by
  ext x
  rw [mem_domain,mem_shift,mem_shift,mem_shift,mem_domain]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]
private lemma shift_domain_zero (A : Finset (ZMod M)) (c : ZMod M) :
    domain (shift A c) 0 = shift (domain A c) c := by simpa using shift_domain A c c
private def outputs (A : Finset (ZMod M)) (c : ZMod M) := (domain A c).image (step c)
private def starts (A : Finset (ZMod M)) (c : ZMod M) :=
  (domain A c).filter fun b => step c b ∈ domain A c
private def ends (A : Finset (ZMod M)) (c : ZMod M) :=
  (starts A c).image (step c)
private def isolated (A : Finset (ZMod M)) (c : ZMod M) :=
  domain A c \ (starts A c ∪ ends A c)
private lemma mem_starts : b ∈ starts A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c := mem_filter
private lemma shift_starts (A : Finset (ZMod M)) (b c : ZMod M) :
    starts (shift A c) (b-c) = shift (starts A b) c := by
  ext x
  rw [mem_starts,shift_domain,mem_shift,mem_shift,mem_shift,mem_starts]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]
private lemma shift_starts_zero (A : Finset (ZMod M)) (c : ZMod M) :
    starts (shift A c) 0 = shift (starts A c) c := by simpa using shift_starts A c c
private lemma shift_outputs (A : Finset (ZMod M)) (b c : ZMod M) :
    outputs (shift A c) (b-c) = shift (outputs A b) c := by
  rw [outputs,shift_domain,shift,outputs,shift,image_image,image_image]
  congr 1
  funext x
  exact shift_step b x c
private lemma domain_sub (A : Finset (ZMod M)) (c : ZMod M) : domain A c ⊆ A := filter_subset ..
private lemma outputs_sub (A : Finset (ZMod M)) (c : ZMod M) : outputs A c ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_domain.mp hy).2
private lemma outputs_card (board : Board A) (c : ZMod M) : (outputs A c).card = (domain A c).card :=
  card_image_of_injOn (fun _ hx _ hy e => step_inj board (mem_domain.mp hx).1 ((mem_domain.mp hy).1) e)
private lemma ends_card (board : Board A) (c : ZMod M) : (ends A c).card = (starts A c).card :=
  card_image_of_injOn fun _ hx _ hy e => step_inj board
    (mem_domain.mp (mem_starts.mp hx).1).1 (mem_domain.mp (mem_starts.mp hy).1).1 e
private lemma ends_eq (A : Finset (ZMod M)) (c : ZMod M) :
    ends A c = domain A c ∩ outputs A c := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hx⟩ := mem_starts.mp hy
    exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨y,hy,rfl⟩⟩
  · intro h
    obtain ⟨hd,ho⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨y,mem_starts.mpr ⟨hy,hd⟩,rfl⟩
private lemma occupancy (board : Board A) (c : ZMod M) :
    2*(domain A c).card ≤ A.card + (starts A c).card := by
  have sub := card_le_card (union_subset (domain_sub A c) (outputs_sub A c))
  have eq := card_union_add_card_inter (domain A c) (outputs A c)
  rw [← ends_eq,ends_card board,outputs_card board] at eq
  omega
private def NoFour (A : Finset (ZMod M)) : Prop :=
  ∀ c b, b ∈ domain A c → step c b ∈ domain A c →
    step c (step c b) ∈ domain A c →
    ¬ [b,step c b,step c (step c b),step c (step c (step c b))].Nodup
private def Short (A : Finset (ZMod M)) (c : ZMod M) : Prop :=
  ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c
private lemma Short.disjoint (h : Short A c) : Disjoint (starts A c) (ends A c) := by
  refine disjoint_left.mpr ?_
  intro x hs he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hy,hx⟩ := mem_starts.mp hy
  exact h y hy hx (mem_starts.mp hs).2
private lemma Short.isolated_count (board : Board A) (h : Short A c) :
    (isolated A c).card + 2*(starts A c).card = (domain A c).card := by
  have sub : starts A c ∪ ends A c ⊆ domain A c := by
    rw [ends_eq]
    exact union_subset (filter_subset ..) inter_subset_left
  rw [isolated,two_mul]
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint h.disjoint,ends_card board c] at eq
  exact eq
private lemma Short.translate (h : Short A c) : Short (shift A c) 0 := by
  rw [← show c-c = 0 by abel]
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, x = y-c := ⟨x+c,(add_sub_cancel_right ..).symm⟩
  simpa only [shift_domain,shift_step,sub_mem_shift] using h y
end
end FormalCenters
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
variable {w v : Multiset (ZMod M)} {r s : ℕ}
private def Capacity (A : Finset (ZMod M)) (c : ZMod M) (w : Multiset (ZMod M)) (r : ℕ) : Prop :=
  ∀ j ≤ r, ∃ v, Supported A v ∧ v.card = w.card + j ∧ v.sum = w.sum + j • c ∧
    (0 < j → ¬ v.Nodup)
private lemma cap_zero (hw : Supported A w) (c : ZMod M) : Capacity A c w 0 := by
  intro j hj
  have : j = 0 := by omega
  subst j
  exact ⟨w,hw,by simp,by simp,by simp⟩
private lemma cap_empty (A : Finset (ZMod M)) (c : ZMod M) : Capacity A c 0 0 :=
  cap_zero (by intro x hx; simp at hx) c
private lemma Capacity.weaken (h : Capacity A c w r) (le : s ≤ r) : Capacity A c w s :=
  fun _ hj => h _ (hj.trans le)
private lemma Capacity.add (h : Capacity A c w r) (g : Capacity A c v s) :
    Capacity A c (w+v) (r+s) := by
  intro j hj
  let i := min j r
  let k := j-i
  have ki : i + k = j := by dsimp [i,k]; omega
  obtain ⟨u,hu,cu,su,du⟩ := h i (min_le_right ..)
  obtain ⟨t,ht,ct,st,dt⟩ := g k (by dsimp [i,k]; omega)
  refine ⟨u+t,hu.add ht,?_,?_,?_⟩
  · rw [Multiset.card_add,cu,ct,Multiset.card_add]; omega
  · rw [Multiset.sum_add,su,st,Multiset.sum_add,← ki, add_smul]
    abel
  · intro jpos hn
    obtain ⟨nd,nd',_⟩ := Multiset.nodup_add.mp hn
    by_cases h : 0 < i
    · exact du h nd
    · exact dt (by omega) nd'
private lemma Capacity.before (hx : x ∈ A) (hy : step c x ∈ A)
    (h : Capacity A c ({x} + {x}) r) : Capacity A c {step c x} (r+1) := by
  intro j hj
  cases j with
  | zero =>
    exact cap_zero (A:=A) (w:={step c x}) (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c 0 le_rfl
  | succ k =>
    obtain ⟨v,hv,len,sum,rep⟩ := h k (by omega)
    by_cases eq : k = 0
    · subst k
      refine ⟨x ::ₘ x ::ₘ 0,?_,by simp,?_,by simp⟩
      · exact fun a ha => (by simpa using ha : a = x) ▸ hx
      · simp [step]
    · refine ⟨v,hv,?_,?_,fun _ => rep (by omega)⟩
      · simp at len ⊢; omega
      · simp only [Multiset.sum_add, Multiset.sum_singleton] at sum ⊢
        rw [sum,step,succ_nsmul]; abel
private lemma cap_single (hx : x ∈ A) (c : ZMod M) : Capacity A c {x} 0 :=
  cap_zero (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c
private lemma cap_step (hx : x ∈ domain A c) : Capacity A c {step c x} 1 := by
  obtain ⟨xA,yA⟩ := mem_domain.mp hx
  exact ((cap_single xA c).add (cap_single xA c)).before xA yA
private lemma cap_output (hx : x ∈ outputs A c) : Capacity A c {x} 1 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact cap_step hy
private lemma cap_start (hx : x ∈ starts A c) : Capacity A c {step c (step c x)} 3 := by
  obtain ⟨xD,yD⟩ := mem_starts.mp hx
  obtain ⟨yA,zA⟩ := mem_domain.mp yD
  exact ((cap_step xD).add (cap_step xD)).before yA zA
private lemma cap_sum (S : Finset (ZMod M)) (f : ZMod M → ℕ)
    (h : ∀ x ∈ S, Capacity A c {x} (f x)) :
    Capacity A c S.val (∑ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using cap_empty A c
  | @insert x S hx ih =>
    have g := h x (mem_insert_self ..)
    have k := ih (fun y hy => h y (mem_insert_of_mem hy))
    rw [sum_insert hx,insert_val_of_notMem hx]
    simpa using g.add k
private lemma cap_outputs (sub : S ⊆ outputs A c) : Capacity A c S.val S.card := by
  simpa using cap_sum S (fun _ => 1) (fun _ hx => cap_output (sub hx))
private lemma Capacity.more (h : Capacity A c v r) (hw : Supported A w) (cover : v ≤ w) :
    Capacity A c w r := by
  have g : Supported A (w-v) := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have f := (cap_zero g c).add h
  rwa [zero_add,tsub_add_cancel_of_le cover] at f
private theorem split_outputs {F : Finset (ZMod M)} (hw : Supported A w)
    (sub : F ⊆ outputs A c) (cover : F.val ≤ w) :
    ∃ v, Supported A v ∧ v.card = w.card + F.card ∧ v.sum = w.sum + F.card • c ∧
      w - F.val ≤ v ∧ (F.Nonempty → ¬ v.Nodup) := by
  obtain ⟨u,hu,cu,su,du⟩ := cap_outputs sub F.card le_rfl
  let t := w-F.val
  have ht : Supported A t := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have hh : t + F.val = w := tsub_add_cancel_of_le cover
  refine ⟨t+u,ht.add hu,?_,?_,Multiset.le_add_right t u,?_⟩
  · rw [Multiset.card_add,cu,← add_assoc,← Multiset.card_add,hh]
  · rw [Multiset.sum_add,su,← add_assoc,← Multiset.sum_add,hh]
  · exact fun g h => du (card_pos.mpr g) (Multiset.nodup_add.mp h).2.1
end
end FormalCenters
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
private lemma impossible_cap {w : Multiset (ZMod M)} {r j : ℕ} (hv : Valid A)
    (h : Capacity A c w r) (pos : 0 < j) (le : j ≤ r)
    (len : w.card + j = A.card) (sum : w.sum + j • c = A.val.sum) : False := by
  obtain ⟨v,hv',kv,sv,dv⟩ := h j le
  have eq := word_eq_of_valid hv hv' (kv.trans len) (sv.trans sum)
  exact dv pos (eq.symm ▸ A.nodup)
private lemma impossible_deletion (hv : Valid A) (sub : S ⊆ A) (some : S.Nonempty)
    (sum : S.val.sum = S.card • c)
    (can : Capacity A c (A\S).val S.card) : False := by
  refine impossible_cap hv can (card_pos.mpr some) le_rfl (card_sdiff_add_card_eq_card sub) ?_
  rw [← sum]
  exact congrArg Prod.fst (val_complement sub)
private lemma zero_sum_bound (board : Board A) (sub : S ⊆ A) (some : S.Nonempty)
    (sum : S.val.sum = S.card • c) : (domain A c).card < 2*S.card := by
  by_contra! h
  have k := card_le_card (show outputs A c ∩ S ⊆ S from inter_subset_right)
  have f := card_sdiff_add_card_inter (outputs A c) S
  rw [outputs_card board] at f
  have hc := cap_outputs (show outputs A c \ S ⊆ outputs A c from sdiff_subset)
  have sub' : outputs A c \ S ⊆ A \ S := fun _ hx =>
    mem_sdiff.mpr ⟨outputs_sub A c (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  exact impossible_deletion board.valid sub some sum
    ((hc.weaken (s:=S.card) (by omega)).more
      (Supported.of_sub (show A\S ⊆ A from sdiff_subset)) (val_le_iff.mpr sub'))
private lemma step_ne (out : c ∉ A) (h : b ∈ A) : step c b ≠ b := by
  intro e
  have f : b = c := by unfold step at e; linear_combination e
  exact out (f ▸ h)
private lemma is_two_cycle (c b : ZMod M) : step c (step c b) = b ↔ step c b + b = 2*c := by
  unfold step
  constructor <;> intro e <;> linear_combination e
private lemma three_sum (e : step c (step c (step c b)) = b) :
    b + (step c b + step c (step c b)) = 3*c := by
  unfold step at *
  linear_combination e
private lemma no_two (board : Board A) (size : 4 ≤ (domain A c).card) (hb : b ∈ domain A c) :
    step c (step c b) ≠ b := by
  intro e
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  have ne := step_ne out hb
  let S := ({step c b,b} : Finset _)
  have sub : S ⊆ A := insert_subset ha (singleton_subset_iff.mpr hb)
  have k : S.card = 2 := by simp [S,ne]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,sum_pair ne,nsmul_eq_mul]
    simpa using (is_two_cycle c b).mp e
  have g := zero_sum_bound board sub (card_pos.mp (by omega)) sum
  omega
private lemma no_three (board : Board A) (size : 6 ≤ (domain A c).card)
    (hb : b ∈ domain A c) (ha : step c b ∈ domain A c) :
    step c (step c (step c b)) ≠ b := by
  intro e
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  have bA := (mem_domain.mp hb).1
  obtain ⟨aA,dA⟩ := mem_domain.mp ha
  have ba := Ne.symm (step_ne out bA)
  have bd := Ne.symm (no_two board (by omega) hb)
  have ad := Ne.symm (step_ne out aA)
  let S := ({b,step c b,step c (step c b)} : Finset _)
  have sub : S ⊆ A := insert_subset bA (insert_subset aA (singleton_subset_iff.mpr dA))
  have k : S.card = 3 := by simp [S,ba,bd,ad]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,nsmul_eq_mul]
    simpa [S,ba,bd,ad] using three_sum e
  have g := zero_sum_bound board sub (card_pos.mp (by omega)) sum
  omega
private lemma NoFour.return_third (h : NoFour A) (board : Board A)
    (size : 4 ≤ (domain A c).card)
    (hb : b ∈ domain A c) (ha : step c b ∈ domain A c)
    (hd : step c (step c b) ∈ domain A c) :
    step c (step c (step c b)) = b := by
  by_contra ne
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  have f := step_ne out (mem_domain.mp hb).1
  have g := step_ne out (mem_domain.mp ha).1
  have k := step_ne out (mem_domain.mp hd).1
  exact h c b hb ha hd (by simp [Ne.symm f,Ne.symm g,Ne.symm k,
    Ne.symm (no_two board size hb),Ne.symm (no_two board size ha),Ne.symm ne])
private theorem short_at_six (board : Board A) (h : NoFour A) (size : 6 ≤ (domain A c).card) :
    Short A c := by
  intro b hb ha hd
  exact no_three board size hb ha (h.return_third board (by omega) hb ha hd)
end
end FormalCenters
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
variable {z : ZMod M}
@[simp] lemma step_zero (b : ZMod M) : step 0 b = 2*b := by simp [step,two_mul]
private structure Anchor (A : Finset (ZMod M)) (g : ZMod M) : Prop where
  out : (0 : ZMod M) ∉ A
  one : g ∈ A
  two : 2*g ∈ A
  four : 4*g ∉ A
  nz : 4*g ≠ 0
private def exterior (A : Finset (ZMod M)) (g : ZMod M) := (A.erase g).erase (2*g)
private def LowOutputs (A : Finset (ZMod M)) (g : ZMod M) : Prop :=
  ∃ K : Finset (ZMod M), K ⊆ exterior A g ∧ K ⊆ outputs A 0 ∧ K.card = 6
private structure Three (A : Finset (ZMod M)) (g y z : ZMod M) : Prop where
  from_g : g ∈ outputs A 0
  from_y : y ∈ outputs A 0
  from_z : z ∈ outputs A 0
  to_y : 2*y ∈ A
  to_z : 2*z ∈ A
  separate : [g,2*g,y,2*y,z,2*z].Nodup
private lemma mem_ext : x ∈ exterior A g ↔ x ≠ 2*g ∧ x ≠ g ∧ x ∈ A := by
  rw [exterior,mem_erase,mem_erase]
private lemma ext_sub (A : Finset (ZMod M)) (g : ZMod M) : exterior A g ⊆ A :=
  fun _ h => (mem_ext.mp h).2.2
@[simp] lemma anchor_not_ext (A : Finset (ZMod M)) (g : ZMod M) : g ∉ exterior A g :=
  fun h => (mem_ext.mp h).2.1 rfl
@[simp] lemma double_not_ext (A : Finset (ZMod M)) (g : ZMod M) : 2*g ∉ exterior A g :=
  fun h => (mem_ext.mp h).1 rfl
private lemma Anchor.first_nonzero (h : Anchor A g) : g ≠ 0 := fun e => h.out (e ▸ h.one)
private lemma Anchor.second_nonzero (h : Anchor A g) : 2*g ≠ 0 := by
  intro e
  have g' := h.two
  exact h.out (e ▸ g')
private lemma Anchor.ne (h : Anchor A g) : 2*g ≠ g := by
  intro e
  exact h.first_nonzero (by linear_combination e)
private lemma Anchor.ext_size (h : Anchor A g) : (exterior A g).card + 2 = A.card := by
  have p := card_erase_add_one h.one
  have q := card_erase_add_one (mem_erase.mpr ⟨h.ne,h.two⟩)
  unfold exterior
  omega
private lemma Anchor.ext_sum (h : Anchor A g) : (exterior A g).val.sum + 3*g = A.val.sum := by
  have p := add_sum_erase A id h.one
  have q := add_sum_erase (A.erase g) id (mem_erase.mpr ⟨h.ne,h.two⟩)
  simp only [id_eq] at p q
  rw [exterior,val_sum_id,val_sum_id]
  linear_combination q + p
private lemma Anchor.no_small (h : Anchor A g) {m : ℕ} (hm : 0 < m) (small : m ≤ 4) :
    m • g ≠ 0 := by
  interval_cases m
  · simpa using h.first_nonzero
  · simpa [nsmul_eq_mul] using h.second_nonzero
  · intro e
    rw [nsmul_eq_mul] at e
    norm_num at e
    have eq : 4*g = g := by linear_combination e
    exact h.four (eq.symm ▸ h.one)
  · simpa [nsmul_eq_mul] using h.nz
private lemma fourth_injective (board : Board A) {x y : ZMod M}
    (hx : x ∈ domain A 0) (hy : y ∈ domain A 0) (h : 4*x = 4*y) : x = y := by
  have e : step 0 x = step 0 y := by
    refine board.double _ (mem_domain.mp hx).2 _ (mem_domain.mp hy).2 ?_
    rw [step_zero,step_zero]
    linear_combination h
  exact step_inj board (mem_domain.mp hx).1 (mem_domain.mp hy).1 e
private lemma good_terminal (board : Board A) (out : (0 : ZMod M) ∉ A)
    (cand : K ⊆ domain A 0) (terminal : ∀ x ∈ K, step 0 x ∉ domain A 0)
    (size : 2 ≤ K.card) : ∃ g ∈ K, Anchor A g := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  have w : ∃ g ∈ K, 4*g ≠ 0 := by
    by_cases h : 4*x = 0
    · exact ⟨y,hy,fun l => ne (fourth_injective board (cand hx) (cand hy) (h.trans l.symm))⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨g,hg,nz⟩ := w
  obtain ⟨gA,g2⟩ := mem_domain.mp (cand hg)
  refine ⟨g,hg,out,gA,by simpa using g2,?_,nz⟩
  intro g4
  apply terminal g hg
  refine mem_domain.mpr ⟨g2,?_⟩
  rwa [step_zero,step_zero,show 2*(2*g) = 4*g by ring]
private lemma terminal_ends (h : Short A 0) : ∀ x ∈ ends A 0, step 0 x ∉ domain A 0 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact h y (mem_starts.mp hy).1 (mem_starts.mp hy).2
private lemma ends_domain (A : Finset (ZMod M)) : ends A 0 ⊆ domain A 0 := by
  rw [ends_eq]
  exact inter_subset_left
private lemma low_isolated (board : Board A) (size : 7 ≤ (domain A 0).card)
    (hg : g ∈ isolated A 0) : LowOutputs A g := by
  obtain ⟨hd,hno⟩ := mem_sdiff.mp hg
  have gn : g ∉ outputs A 0 := fun h =>
    hno (mem_union_right _ (by rw [ends_eq]; exact mem_inter.mpr ⟨hd,h⟩))
  have sub : (outputs A 0).erase (2*g) ⊆ exterior A g := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact mem_ext.mpr ⟨ne,fun e => gn (e ▸ hx),outputs_sub A 0 hx⟩
  have k := card_erase_add_one (a:=2*g) (s:=outputs A 0)
    (by exact mem_image.mpr ⟨g,hd,step_zero g⟩)
  rw [outputs_card board] at k
  obtain ⟨K,hK,eq⟩ := exists_subset_card_eq
    (show 6 ≤ ((outputs A 0).erase (2*g)).card by omega)
  exact ⟨K,hK.trans sub,hK.trans (erase_subset ..),eq⟩
private lemma three_ends (board : Board A) (h : Short A 0)
    (hg : g ∈ ends A 0) (hy : y ∈ ends A 0) (hz : z ∈ ends A 0)
    (gy : g ≠ y) (gz : g ≠ z) (yz : y ≠ z) :
    Three A g y z := by
  have e := ends_domain A
  have steps (x : ZMod M) (hx : x ∈ ends A 0) : 2*x ∈ A :=
    by simpa using (mem_domain.mp (e hx)).2
  have outs : ends A 0 ⊆ outputs A 0 := by rw [ends_eq]; exact inter_subset_right
  have cross (u v : ZMod M) (hu : u ∈ ends A 0) (hv : v ∈ ends A 0) : u ≠ 2*v := by
    intro he
    exact terminal_ends h v hv (by rw [step_zero,← he]; exact e hu)
  have both (u v : ZMod M) (hu : u ∈ ends A 0) (hv : v ∈ ends A 0) (ne : u ≠ v) :
      2*u ≠ 2*v := by
    intro he
    exact ne (step_inj board (mem_domain.mp (e hu)).1 (mem_domain.mp (e hv)).1
      (by rw [step_zero,step_zero,he] : step 0 u = step 0 v))
  exact ⟨outs hg,outs hy,outs hz,steps y hy,steps z hz,
    by simp [gy,gz,yz,cross _ _ hg hg,cross _ _ hg hy,cross _ _ hg hz,
      cross _ _ hy hy,cross _ _ hy hz,cross _ _ hz hz,
      (cross _ _ hy hg).symm,(cross _ _ hz hg).symm,(cross _ _ hz hy).symm,
      both _ _ hg hy gy,both _ _ hg hz gz,both _ _ hy hz yz]⟩
private lemma choose_anchor (board : Board A) (h : Short A 0)
    (size : 6 ≤ (domain A 0).card)
    (many : 7 ≤ (domain A 0).card ∨ 3 ≤ (starts A 0).card) :
    ∃ g, Anchor A g ∧ (LowOutputs A g ∨ ∃ y z, Three A g y z) := by
  have out := center_outside board (show 2 ≤ (domain A 0).card by omega)
  by_cases large : 3 ≤ (starts A 0).card
  · have k : 3 ≤ (ends A 0).card := (ends_card board 0).symm ▸ large
    obtain ⟨g,hg,u⟩ := good_terminal board out (ends_domain A) (terminal_ends h) (by omega)
    have ek := card_erase_add_one hg
    obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < ((ends A 0).erase g).card by omega)
    obtain ⟨gy,hy⟩ := mem_erase.mp hy
    obtain ⟨gz,hz⟩ := mem_erase.mp hz
    exact ⟨g,u,.inr ⟨y,z,three_ends board h hg hy hz gy.symm gz.symm ne⟩⟩
  · have count := h.isolated_count board
    have term (x : ZMod M) (hx : x ∈ isolated A 0) : step 0 x ∉ domain A 0 := by
      obtain ⟨hd,no⟩ := mem_sdiff.mp hx
      exact fun t => no (mem_union_left _ (mem_starts.mpr ⟨hd,t⟩))
    obtain ⟨g,hg,u⟩ := good_terminal (K:=isolated A 0) board out sdiff_subset term (by omega)
    exact ⟨g,u,.inl (low_isolated board (by omega) hg)⟩
end
end FormalCenters
end

section
namespace Research.Modulus.Witness
variable {N : ℕ} [NeZero N]
private def shifts (mask : ℕ) : List (ZMod N) → ℕ
  | [] => 0
  | a :: rest => (mask <<< a.val) ||| (mask >>> (N-a.val)) ||| shifts mask rest
private def layer (coins : List (ZMod N)) : ℕ → ℕ
  | 0 => 1
  | k+1 => shifts (layer coins k) coins
private theorem shifts_contains {mask : ℕ} {a x : ZMod N}
    (hx : mask.testBit x.val = true) (coins : List (ZMod N)) (ha : a ∈ coins) :
    (shifts mask coins).testBit (a+x).val = true := by
  induction coins with
  | nil => simp at ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      simp only [shifts, Nat.testBit_or, Bool.or_eq_true]
      apply Or.inl
      by_cases small : a.val+x.val < N
      · left
        rw [ZMod.val_add_of_lt small, Nat.testBit_shiftLeft]
        simp [hx]
      · right
        have wrap := ZMod.val_add_val_of_le (a:=a) (b:=x) (by omega)
        have less := ZMod.val_lt a
        rw [Nat.testBit_shiftRight, show N-a.val+(a+x).val = x.val by omega]
        exact hx
    · simp only [shifts, Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr (ih h)
private theorem layer_contains (coins w : List (ZMod N)) (hw : ∀ x ∈ w, x ∈ coins) :
    (layer coins w.length).testBit w.sum.val = true := by
  induction w with
  | nil => simp [layer]
  | cons a rest ih =>
    simp only [List.length_cons, List.sum_cons, layer]
    apply shifts_contains (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)))
    exact hw a List.mem_cons_self
private theorem shifts_witness {mask i : ℕ} (coins : List (ZMod N))
    (hit : (shifts mask coins).testBit i = true) :
    ∃ a ∈ coins, ∃ j : ℕ, mask.testBit j = true ∧ a + (j : ZMod N) = (i : ZMod N) := by
  induction coins with
  | nil => simp [shifts] at hit
  | cons a rest ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with (⟨hle, h⟩ | h) | h
    · refine ⟨a, List.mem_cons_self, i-a.val, h, ?_⟩
      rw [Nat.cast_sub hle, ZMod.natCast_zmod_val]
      abel
    · refine ⟨a, List.mem_cons_self, N-a.val+i, h, ?_⟩
      rw [Nat.cast_add, Nat.cast_sub (ZMod.val_lt a).le, ZMod.natCast_zmod_val]
      simp
    · obtain ⟨b,hb,j,hj,he⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,j,hj,he⟩
private theorem layer_witness (coins : List (ZMod N)) (k i : ℕ)
    (hit : (layer coins k).testBit i = true) :
    ∃ w : List (ZMod N), w.length = k ∧ (∀ x ∈ w, x ∈ coins) ∧ w.sum = (i : ZMod N) := by
  induction k generalizing i with
  | zero =>
    have hi := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst i
    exact ⟨[], rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,j,hj,he⟩ := shifts_witness coins hit
    obtain ⟨w,hw,hm,hs⟩ := ih j hj
    exact ⟨a::w, by simp [hw], by simpa using And.intro ha hm, by simpa [hs] using he⟩
private theorem layer_iff (coins : List (ZMod N)) (k : ℕ) (s : ZMod N) :
    (layer coins k).testBit s.val = true ↔
      ∃ w : List (ZMod N), w.length = k ∧ (∀ x ∈ w, x ∈ coins) ∧ w.sum = s := by
  constructor
  · intro h
    simpa using layer_witness coins k s.val h
  · rintro ⟨w,rfl,hm,rfl⟩
    exact layer_contains coins w hm
private def omissions (board : List (ZMod N)) : Bool :=
  board.all (fun a => !(layer (board.erase a) board.length).testBit board.sum.val)
private theorem sum_distinct {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (f : α → R) {l : List α} (hl : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hl
    simp [ha,ih hs]
private def word {α : Type*} (m : α → ℕ) : List α → List α
  | [] => []
  | a :: rest => List.replicate (m a) a ++ word m rest
private theorem word_length {α : Type*} (m : α → ℕ) (l : List α) :
    (word m l).length = (l.map m).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [word,ih]
private theorem word_sum {α : Type*} [AddCommMonoid α] (m : α → ℕ) (l : List α) :
    (word m l).sum = (l.map (fun x => m x • x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [word,ih]
private theorem word_mem {α : Type*} (m : α → ℕ) {l : List α} {x : α}
    (hx : x ∈ word m l) : x ∈ l ∧ 0 < m x := by
  induction l with
  | nil => simp [word] at hx
  | cons a l ih =>
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨hn,rfl⟩ := List.mem_replicate.mp h
      exact ⟨List.mem_cons_self, Nat.pos_of_ne_zero hn⟩
    · obtain ⟨hx,hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hx,hp⟩
private theorem valid_of_omissions (board : List (ZMod N)) (distinct : board.Nodup)
    (guard : omissions board = true) : Valid board.toFinset := by
  intro m len total a ha
  have pos (x : ZMod N) (hx : x ∈ board.toFinset) : 1 ≤ m x := by
    by_contra! h
    have allowed (y : ZMod N) (hy : y ∈ word m board) : y ∈ board.erase x := by
      obtain ⟨inboard,nonzero⟩ := word_mem m hy
      have ne : y ≠ x := by rintro rfl; omega
      exact (List.mem_erase_of_ne ne).mpr inboard
    have present := layer_contains (board.erase x) (word m board) allowed
    have original := sum_distinct id distinct
    simp only [List.map_id_fun, id_eq] at original
    rw [word_length, sum_distinct m distinct, len, List.toFinset_card_of_nodup distinct,
      word_sum, sum_distinct _ distinct, total, ← original] at present
    have absent := List.all_eq_true.mp guard x (List.mem_toFinset.mp hx)
    simp [present] at absent
  have totalOnes : (∑ _x ∈ board.toFinset, (1:ℕ)) = ∑ x ∈ board.toFinset, m x := by
    simpa using len.symm
  exact ((Finset.sum_eq_sum_iff_of_le pos).mp totalOnes a ha).symm
private theorem anchored_sum_injective {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) :
    (↑(A.erase a).powerset : Set (Finset (ZMod M))).InjOn
      (fun S => S.val.sum-S.card • a) := by
  classical
  let B := A.erase a
  let eval (S : Finset (ZMod M)) := S.val.sum-S.card • a
  have direction (S T : Finset (ZMod M)) (hs : S ⊆ B) (ht : T ⊆ B)
      (len : T.card ≤ S.card) (eq : eval S=eval T) : S=T := by
    let k := S.card-T.card
    have slots : k+T.card=S.card := Nat.sub_add_cancel len
    have mem : ∀ x ∈ T.val+Multiset.replicate k a, x ∈ A := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact Finset.mem_of_mem_erase (ht hx)
      · exact Multiset.eq_of_mem_replicate hx ▸ ha
    have length : (T.val+Multiset.replicate k a).card=S.val.card := by
      simpa [add_comm,Multiset.card_add] using slots
    have sum : (T.val+Multiset.replicate k a).sum=S.val.sum := by
      change S.val.sum-S.card • a=T.val.sum-T.card • a at eq
      rw [← slots,add_smul] at eq
      rw [Multiset.sum_add,Multiset.sum_replicate]
      abel_nf at eq ⊢
      linear_combination -eq
    have same := subword_eq_of_valid hv
      (Finset.val_le_iff.mpr (hs.trans (Finset.erase_subset a A))) mem length sum
    have non (U : Finset (ZMod M)) (h : U ⊆ B) : ∀ x ∈ U.val, x ≠ a :=
      fun x hx => (Finset.mem_erase.mp (h hx)).1
    have empty : (Multiset.replicate k a).filter (· ≠ a)=0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => not_not.mpr (Multiset.eq_of_mem_replicate hx))
    have same' := congrArg (fun w : Multiset (ZMod M) => w.filter (· ≠ a)) same
    simp only [Multiset.filter_add, Multiset.filter_eq_self.mpr (non T ht),
      Multiset.filter_eq_self.mpr (non S hs),empty,add_zero] at same'
    exact Finset.val_inj.mp same'.symm
  have inj : (↑B.powerset : Set (Finset (ZMod M))).InjOn eval := by
    intro S hS T hT eq
    have hs := Finset.mem_powerset.mp hS
    have ht := Finset.mem_powerset.mp hT
    rcases le_total T.card S.card with h | h
    · exact direction S T hs ht h eq
    · exact (direction T S ht hs h eq.symm).symm
  exact inj
private theorem subset_sum_floor {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) : 2^(A.card-1) ≤ M := by
  classical
  have bound := Finset.card_le_card_of_injOn (s:=(A.erase a).powerset) (t:=Finset.univ)
    _ (fun _ _ => Finset.mem_univ _) (anchored_sum_injective hv ha)
  simpa [Finset.card_erase_of_mem ha,ZMod.card] using bound
end Research.Modulus.Witness
end

section
namespace Research.Modulus
open Finset
private theorem gap_permutation {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G) (b : I → G) (inj : Function.Injective b) :
    ∃ (f : Equiv.Perm I) (d : I → ℕ),
      (∀ i, 0 < d i) ∧ (∀ i, b (f i) = b i + d i • g) ∧
      (∑ i, d i) ≤ Fintype.card G ∧
      ∀ i j k, 0 < k → b j = b i + k • g → d i ≤ k := by
  classical
  have hits (i : I) : ∃ k : ℕ, 0 < k ∧ ∃ j, b j = b i + k • g :=
    ⟨Fintype.card G,Fintype.card_pos, i,by simp⟩
  let d (i : I) := Nat.find (hits i)
  have pos (i : I) : 0 < d i := (Nat.find_spec (hits i)).1
  have next (i : I) : ∃ j, b j = b i + d i • g := (Nat.find_spec (hits i)).2
  choose f step using next
  have least (i j : I) (k : ℕ) (hk : 0 < k) (e : b j = b i + k • g) : d i ≤ k :=
    Nat.find_min' (hits i) ⟨hk,j,e⟩
  have before (i j : I) (u v : ℕ) (hu : u ≤ d i) (hv : 0 < v)
      (e : b i + u • g = b j + v • g) : u ≤ v := by
    by_contra! h
    have jump : b j = b i + (u-v) • g := by
      apply add_right_cancel (b := v • g)
      rw [← e,add_assoc,← add_nsmul,Nat.sub_add_cancel h.le]
    have := least i j _ (by omega) jump
    omega
  have unique (i j : I) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
      (hi : u ≤ d i) (hj : v ≤ d j) (e : b i + u • g = b j + v • g) :
      i = j ∧ u = v := by
    have eq := le_antisymm (before i j u v hi hv e) (before j i v u hj hu e.symm)
    rw [eq] at e
    exact ⟨inj (add_right_cancel e),eq⟩
  have fi : Function.Injective f := by
    intro i j h
    exact (unique i j (d i) (d j) (pos i) (pos j) le_rfl le_rfl
      (by rw [← step,← step,h])).1
  let arc (p : Σ i, Fin (d i)) := b p.1 + (p.2.val+1) • g
  have ai : Function.Injective arc := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨rfl,eq⟩ := unique i j (u.val+1) (v.val+1) (by omega) (by omega) u.isLt v.isLt e
    have same : u = v := Fin.ext (Nat.succ.inj eq)
    rw [same]
  have bound := Fintype.card_le_of_injective arc ai
  simp only [Fintype.card_sigma,Fintype.card_fin] at bound
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.injective_iff_surjective.mp fi⟩,d,pos,step,bound,least⟩
variable {N : ℕ} [NeZero N] {A E : Finset (ZMod N)} {g : ZMod N}
private def extMark (g : ZMod N) (S : Finset (ZMod N)) : ZMod N := S.val.sum - S.card • g
private theorem exterior_mark_injective (hv : Valid A) (hg : g ∈ A)
    (hE : E ⊆ A) (avoid : g ∉ E) :
    Function.Injective (fun S : ↥E.powerset => extMark g S.val) := by
  have sub : E ⊆ A.erase g := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => avoid (h ▸ hx),hE hx⟩
  intro S T e
  apply Subtype.ext
  exact Witness.anchored_sum_injective hv hg (mem_powerset.mpr ((mem_powerset.mp S.prop).trans sub))
    (mem_powerset.mpr ((mem_powerset.mp T.prop).trans sub)) e
private theorem exterior_gaps (hv : Valid A) (hg : g ∈ A) (hE : E ⊆ A) (avoid : g ∉ E) :
    ∃ (f : Equiv.Perm ↥E.powerset) (d : ↥E.powerset → ℕ),
      (∀ S, 0 < d S) ∧ (∀ S, extMark g (f S).val = extMark g S.val + d S • g) ∧
      (∑ S, d S) ≤ N ∧
      ∀ (S T : ↥E.powerset) (k : ℕ), 0 < k →
        extMark g T.val = extMark g S.val + k • g → d S ≤ k := by
  have gaps := gap_permutation g _ (exterior_mark_injective hv hg hE avoid)
  rwa [ZMod.card] at gaps
omit [NeZero N] in
private theorem extMark_step {S T : Finset (ZMod N)} {k : ℕ}
    (step : extMark g T = extMark g S + k • g) :
    T.val.sum - S.val.sum = ((k : ℤ) + (T.card : ℤ) - (S.card : ℤ)) • g := by
  unfold extMark at step
  rw [sub_smul,add_smul,natCast_zsmul,natCast_zsmul,natCast_zsmul]
  linear_combination step
private theorem permutation_gains_sum_zero {I : Type*} [Fintype I] (f : Equiv.Perm I)
    (r : I → ℕ) : ∑ i, ((r (f i) : ℤ) - (r i : ℤ)) = 0 := by
  rw [sum_sub_distrib,Equiv.sum_comp f (fun i => (r i : ℤ)),sub_self]
end Research.Modulus
end

section
namespace Research.Modulus
open Finset
private theorem exterior_word_unique {N : ℕ} {A E : Finset (ZMod N)}
    (hv : Valid A) (hE : E ⊆ A)
    {C D U V : Multiset (ZMod N)}
    (inside : ∀ x ∈ C, x ∈ A) (outside : ∀ x ∈ C, x ∉ E)
    (paid : ∀ x ∈ D, x ∈ C) (old : ∀ x ∈ U, x ∈ E) (new : ∀ x ∈ V, x ∈ E)
    (core : C.Nodup) (sq : U.Nodup)
    (len : D.card + V.card = C.card + U.card)
    (sum : D.sum + V.sum = C.sum + U.sum) : D = C ∧ V = U := by
  have disj : Disjoint C U := Multiset.disjoint_left.mpr fun {x} hx hu => outside x hx (old x hu)
  have sub : C+U ≤ A.val := by
    apply (Multiset.le_iff_subset (Multiset.nodup_add.mpr ⟨core,sq,disj⟩)).mpr
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x h
    · exact hE (old x h)
  have allowed : ∀ x ∈ D+V, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x (paid x h)
    · exact hE (new x h)
  have e := subword_eq_of_valid hv sub allowed (by simpa only [Multiset.card_add])
    (by simpa only [Multiset.sum_add])
  have eq := congrArg (fun w : Multiset (ZMod N) => w.filter (· ∈ E)) e
  have notin : ∀ x ∈ D, x ∉ E := fun x hx => outside x (paid x hx)
  simp only [Multiset.filter_add,Multiset.filter_eq_nil.mpr outside,
    Multiset.filter_eq_nil.mpr notin,Multiset.filter_eq_self.mpr old,
    Multiset.filter_eq_self.mpr new,zero_add] at eq
  rw [eq] at e
  exact ⟨add_right_cancel e,eq⟩
namespace Path
private abbrev Step := ℤ × ℤ
private def Pay (v t : ℤ) : Prop :=
  0 ≤ t ∧ t ≤ v ∧ v/8 + v%2 + (v/2)%2 + (v/4)%2 ≤ t
private instance (v t : ℤ) : Decidable (Pay v t) := by unfold Pay; infer_instance
private def value (a : Step) := a.1 + a.2
private def Test (a b : Step) : Prop := Pay (15 + value a - value b) (4 + a.2 - b.2)
private instance (a b : Step) : Decidable (Test a b) := by unfold Test; infer_instance
private theorem test_self (a : Step) : Test a a := by
  unfold Test
  rw [add_sub_cancel_right,add_sub_cancel_right]
  decide
private theorem pay_counts {v t : ℤ} (pay : Pay v t) :
    ∃ a b c e : ℕ, (a : ℤ) + 2*b + 4*c + 8*e = v ∧
      (a : ℤ) + b + c + e = t := by
  unfold Pay at pay
  let q := v/8
  let b₀ := v%2
  let b₁ := (v/2)%2
  let b₂ := (v/4)%2
  let r := t-(q+b₀+b₁+b₂)
  let u := min q r
  let z := min (b₂+2*u) (r-u)
  let w := r-u-z
  have hu : 0 ≤ u ∧ u ≤ q := by unfold u r b₀ b₁ b₂ q; omega
  have hz : 0 ≤ z ∧ z ≤ b₂+2*u := by
    have := min_le_right q r
    unfold z
    have : 0 ≤ b₂ := by unfold b₂; omega
    omega
  have hw : 0 ≤ w ∧ w ≤ b₁+2*z := by unfold w z u r b₀ b₁ b₂ q; omega
  refine ⟨(b₀+2*w).toNat,(b₁+2*z-w).toNat,(b₂+2*u-z).toNat,(q-u).toNat,?_⟩
  have nn : 0 ≤ b₀ := by unfold b₀; omega
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
  constructor
  · have isv : b₀+2*b₁+4*b₂+8*q = v := by unfold b₀ b₁ b₂ q; omega
    omega
  · unfold w r
    omega
private theorem slope {a : Step} (pos : 0 < a.1) (fwd : ¬ Test a 0) (rev : ¬ Test 0 a) :
    12 ≤ a.1 ∧ 7*a.2 < a.1 := by
  simp only [Test,Pay,value,Prod.fst_zero,Prod.snd_zero] at fwd rev
  omega
variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
private structure Core (A E : Finset (ZMod N)) (g : ZMod N) : Prop where
  valid : Valid A
  nd : [g,2*g,4*g,8*g].Nodup
  inside : ∀ x ∈ [g,2*g,4*g,8*g], x ∈ A
  exterior : E ⊆ A
  outside : ∀ x ∈ [g,2*g,4*g,8*g], x ∉ E
private theorem Core.compare (h : Core A E g)
    {a b : Step} {U V : Multiset (ZMod N)}
    (old : ∀ x ∈ U, x ∈ E) (new : ∀ x ∈ V, x ∈ E) (sq : U.Nodup)
    (length : (U.card : ℤ) - V.card = a.2 - b.2)
    (sum : U.sum - V.sum = (value a - value b) • g) (can : Test a b) :
    a = b ∧ V = U := by
  obtain ⟨x,y,z,w,amt,cost⟩ := pay_counts can
  let C : Multiset (ZMod N) := ↑[g,2*g,4*g,8*g]
  let D := Multiset.replicate x g + Multiset.replicate y (2*g) +
    Multiset.replicate z (4*g) + Multiset.replicate w (8*g)
  have paid : ∀ t ∈ D, t ∈ C := by
    intro t ht
    simp only [D,Multiset.mem_add] at ht
    rcases ht with ((hx|hx)|hx)|hx <;> rw [Multiset.eq_of_mem_replicate hx] <;> simp [C]
  have len : D.card + V.card = C.card + U.card := by
    simp [C,D]
    omega
  have ds : D.sum = (15 + value a - value b) • g := by
    rw [← amt]
    simp only [D,Multiset.sum_add,Multiset.sum_replicate,zsmul_eq_mul,nsmul_eq_mul,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    ring
  have cs : C.sum = (15 : ℤ) • g := by
    simp [C,zsmul_eq_mul]
    ring
  have total : D.sum + V.sum = C.sum + U.sum := by
    rw [ds,cs,sub_smul,add_smul]
    rw [sub_smul] at sum
    linear_combination -sum
  obtain ⟨same,eq⟩ := exterior_word_unique h.valid h.exterior
    (C := C) (D := D) (U := U) (V := V)
    (fun t ht => h.inside t (Multiset.mem_coe.mp ht))
    (fun t ht => h.outside t (Multiset.mem_coe.mp ht))
    paid old new (Multiset.coe_nodup.mpr h.nd) sq len total
  have one (t : ZMod N) (ht : t ∈ C) : D.count t = 1 := by
    rw [same]
    exact Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr h.nd) ht
  have hx := one g (by simp [C])
  have hy := one (2*g) (by simp [C])
  have hz := one (4*g) (by simp [C])
  have hw := one (8*g) (by simp [C])
  have nd := h.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  obtain ⟨⟨n12,n14,n18,_⟩,⟨n24,n28,_⟩,⟨n48,_⟩,_⟩ := nd
  simp [D,Multiset.count_replicate,n12,n14,n18,n24,n28,n48,
    Ne.symm n12,Ne.symm n14,Ne.symm n18,Ne.symm n24,Ne.symm n28,Ne.symm n48] at hx hy hz hw
  refine ⟨Prod.ext ?_ ?_,eq⟩ <;> unfold value at amt <;> omega
end Path
end Research.Modulus
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
variable {T P' Q' : Finset (ZMod M)} {m k n l : ℕ}
private lemma Anchor.pay (h : Anchor A g) (hv : Valid A)
    {U V : Multiset (ZMod M)}
    (old : Supported (exterior A g) U) (new : Supported (exterior A g) V)
    (sq : U.Nodup) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (len : (U.card : ℤ) - V.card = a + b - 2)
    (sum : U.sum - V.sum = (2*a + b - 3) • g) :
    a = 1 ∧ b = 1 ∧ V = U := by
  let C : Multiset (ZMod M) := ↑[g,2*g]
  let D := Multiset.replicate a.toNat (2*g) + Multiset.replicate b.toNat g
  have inside (x : ZMod M) (hx : x ∈ C) : x ∈ A := by
    simp [C] at hx
    rcases hx with rfl | rfl
    · exact h.one
    · exact h.two
  have outside (x : ZMod M) (hx : x ∈ C) : x ∉ exterior A g := by
    simp [C] at hx
    rcases hx with rfl | rfl <;> simp
  have paid (x : ZMod M) (hx : x ∈ D) : x ∈ C := by
    rcases Multiset.mem_add.mp hx with hx|hx <;>
      rw [Multiset.eq_of_mem_replicate hx] <;> simp [C]
  have len' : D.card + V.card = C.card + U.card := by
    simp [C,D]
    omega
  have ds : D.sum = (2*a+b) • g := by
    rw [← Int.toNat_of_nonneg ha,← Int.toNat_of_nonneg hb]
    simp only [D,Multiset.sum_add,Multiset.sum_replicate,zsmul_eq_mul,nsmul_eq_mul,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    ring
  have cs : C.sum = (3:ℤ) • g := by simp [C,zsmul_eq_mul]; ring
  have sum' : D.sum + V.sum = C.sum + U.sum := by
    rw [ds,cs]
    rw [sub_smul] at sum
    linear_combination -sum
  obtain ⟨eq,same⟩ := exterior_word_unique hv (ext_sub A g) inside outside paid old new
    (by simp [C,h.ne.symm]) sq len' sum'
  have ea := congrArg (Multiset.count (2*g)) eq
  have eb := congrArg (Multiset.count g) eq
  simp [C,D,Multiset.count_replicate,h.ne,h.ne.symm] at ea eb
  exact ⟨by omega,by omega,same⟩
private structure Rule (A : Finset (ZMod M)) (g : ZMod M) (m k : ℕ)
    (P Q : Finset (ZMod M)) : Prop where
  src : P ⊆ exterior A g
  dst : Q ⊆ exterior A g
  size : m + P.card = k + Q.card
  diff : Q.val.sum - P.val.sum = (2*(m:ℤ) - k) • g
private lemma rule_of_gap [NeZero M] (h : Anchor A g) (hv : Valid A)
    (src : S ⊆ exterior A g) (dst : T ⊆ exterior A g)
    (pos : 0 < m) (gap : extMark g T = extMark g S + m • g) :
    2 ≤ m ∧ ∃ k, 2 ≤ k ∧ Rule A g m k S T := by
  have eq := extMark_step gap
  have lower : (T.card : ℤ) - S.card + 2 ≤ m := by
    by_contra! hle
    have e := h.pay hv (Supported.of_sub dst) (Supported.of_sub src) T.nodup
      (a := 1 + (m:ℤ)) (b := 1 + (T.card : ℤ) - S.card - m) (by omega) (by omega)
      (by change (T.card:ℤ) - S.card = _; omega) (by convert eq using 2; omega)
    omega
  have two : 2 ≤ m := by
    by_contra! hm
    have e := h.pay hv (Supported.of_sub src) (Supported.of_sub dst) S.nodup
      (a := 0) (b := 2 + (S.card : ℤ) - T.card) le_rfl (by omega)
      (by change (S.card:ℤ) - T.card = _; omega) (by
        rw [show (2*0 + (2 + (S.card:ℤ) - T.card) - 3) =
          -((m:ℤ) + T.card - S.card) by omega,neg_smul,← eq,neg_sub])
    omega
  refine ⟨two,m + S.card - T.card,by omega,src,dst,by omega,?_⟩
  convert eq using 2
  omega
private lemma sum_reduce (S T : Finset (ZMod M)) :
    (T\S).val.sum - (S\T).val.sum = T.val.sum - S.val.sum := by
  have p := sum_sdiff (show T ∩ S ⊆ T from inter_subset_left) (f:=id)
  have q := sum_sdiff (show S ∩ T ⊆ S from inter_subset_left) (f:=id)
  simp only [sdiff_inter_self_left, id_eq] at p q
  rw [inter_comm] at q
  rw [val_sum_id,val_sum_id,val_sum_id,val_sum_id]
  linear_combination p - q
private lemma Rule.reduce (h : Rule A g m k S T) : Rule A g m k (S\T) (T\S) where
  src := sdiff_subset.trans h.src
  dst := sdiff_subset.trans h.dst
  size := by
    have p := card_sdiff_add_card_inter S T
    have q := card_sdiff_add_card_inter T S
    rw [inter_comm] at q
    have := h.size
    omega
  diff := (sum_reduce S T).trans h.diff
private lemma Rule.displacement (h : Rule A g m k P Q) :
    disp P Q = -((2*(m:ℤ) - k) • g) := by
  rw [← h.diff,neg_sub]; rfl
private lemma Rule.force (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (t : Rule A g n l P' Q')
    (up : m ≤ n + 1) (dn : l ≤ k + 1) (dj : Disjoint P Q') :
    m = n ∧ k = l ∧ Q.val + P'.val = P.val + Q'.val := by
  have sq : (P.val + Q'.val).Nodup := (P.disjUnion Q' dj).nodup
  have o := (Supported.of_sub r.src).add (Supported.of_sub t.dst)
  have f := (Supported.of_sub r.dst).add (Supported.of_sub t.src)
  have s := r.size
  have s' := t.size
  obtain ⟨eq,eq',word⟩ := h.pay hv o f sq
    (a:=1 + (n:ℤ) - m) (b:=1 + (k:ℤ) - l) (by omega) (by omega)
    (by rw [Multiset.card_add,Multiset.card_add]; simp only [← Finset.card_def]; omega)
    (by
      rw [Multiset.sum_add,Multiset.sum_add,
        show 2 * (1 + (n:ℤ) - m) + (1 + (k:ℤ) - l) - 3 =
          (2 * (n:ℤ) - l) - (2 * (m:ℤ) - k) by ring,sub_smul,← r.diff,← t.diff]
      abel)
  exact ⟨by omega,by omega,word⟩
private lemma Rule.cross (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (t : Rule A g n l P' Q')
    (dr : Disjoint P Q) (dt : Disjoint P' Q')
    (up : m ≤ n + 1) (dn : l ≤ k + 1)
    (distinct : P = P' → Q = Q' → False) : ∃ x ∈ P, x ∈ Q' := by
  by_contra f
  obtain ⟨rfl,rfl,_⟩ := r.force h hv t up dn (not_not.mp (mt not_disjoint_iff.mp f))
  have s := r.size
  have s' := t.size
  exact f (cross_of_disp hv (r.src.trans (ext_sub A g)) (r.dst.trans (ext_sub A g))
    (t.src.trans (ext_sub A g)) (t.dst.trans (ext_sub A g)) dr dt (by omega)
    (r.displacement.trans t.displacement.symm) distinct)
end
end FormalCenters
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
variable {T L H : Finset (ZMod M)} {m k j u v w : ℕ}
private lemma cap_copies (hx : Capacity A c {x} j) (i : ℕ) :
    Capacity A c (Multiset.replicate i x) (i*j) := by
  induction i with
  | zero => simpa using cap_empty A c
  | succ i ih =>
    rw [Multiset.replicate_succ,Nat.succ_mul,add_comm]
    simpa using hx.add ih
private lemma Rule.insufficient (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k S T) (pos : 2 ≤ m) (low : 2*m ≤ 3+k)
    (left : Capacity A 0 (exterior A g\S).val u) (right : Capacity A 0 T.val v)
    (extra : Capacity A 0 (Multiset.replicate (3+k-2*m) g) w) :
    u+v+w ≤ m-2 := by
  by_contra! no
  refine impossible_cap hv ((left.add right).add extra) (j:=m-1) (by omega) (by omega) ?_ ?_
  · rw [Multiset.card_add,Multiset.card_add,Multiset.card_replicate,← card_def,← card_def]
    have := r.size
    have := card_sdiff_add_card_eq_card r.src
    have := h.ext_size
    omega
  · have eq : (exterior A g\S).val.sum + S.val.sum = (exterior A g).val.sum :=
      congrArg Prod.fst (val_complement r.src)
    have add : (3+k-2*m) • g = (3-(2*(m:ℤ)-k)) • g := by
      rw [← natCast_zsmul]
      congr 1
      omega
    rw [Multiset.sum_add,Multiset.sum_add,Multiset.sum_replicate,smul_zero,add_zero,add,
      sub_smul,← r.diff,show (3:ℤ) • g = 3*g by simp [zsmul_eq_mul],← h.ext_sum]
    linear_combination eq
private lemma Rule.low_six (h : Anchor A g) (hv : Valid A) (r : Rule A g m k S T)
    (pos : 2 ≤ m) (low : 2*m ≤ 3+k)
    (incl : K ⊆ exterior A g) (out : K ⊆ outputs A 0) :
    (K\S).card + (K∩T).card ≤ m-2 := by
  have p := cap_outputs (sdiff_subset.trans out : K\S ⊆ outputs A 0)
  have q := cap_outputs (inter_subset_left.trans out : K∩T ⊆ outputs A 0)
  have left := p.more (Supported.of_sub (sdiff_subset.trans (ext_sub A g) : exterior A g\S ⊆ A))
    (val_le_iff.mpr (sdiff_subset_sdiff incl (Subset.refl S)))
  have right := q.more (Supported.of_sub (r.dst.trans (ext_sub A g))) (val_le_iff.mpr inter_subset_right)
  have e := cap_copies (cap_single h.one 0) (3+k-2*m)
  simpa using r.insufficient h hv pos low left right e
private lemma Rule.low_three (h : Anchor A g) (hv : Valid A) (r : Rule A g m k P Q)
    (pos : 2 ≤ m) (low : 2*m ≤ 3+k) (split : g ∈ outputs A 0)
    (lh : Disjoint L H) (l : L ⊆ exterior A g) (z : H ⊆ exterior A g)
    (ones : L ⊆ outputs A 0) (threes : ∀ x ∈ H, Capacity A 0 {x} 3) :
    (L\P).card + 3*(H\P).card + k + 5 ≤ 3*m := by
  have p := cap_outputs (sdiff_subset.trans ones : L\P ⊆ outputs A 0)
  have q : Capacity A 0 (H\P).val ((H\P).card * 3) := by
    simpa using cap_sum (H\P) (fun _ => 3) (fun x hx => threes x (sdiff_subset hx))
  have sub : (L\P).val + (H\P).val ≤ (exterior A g\P).val := by
    have d := lh.mono (show L\P ⊆ L from sdiff_subset) (show H\P ⊆ H from sdiff_subset)
    change ((L\P).disjUnion (H\P) d).val ≤ _
    apply val_le_iff.mpr
    intro x hx
    rcases mem_disjUnion.mp hx with hx | hx
    · exact sdiff_subset_sdiff l (Subset.refl P) hx
    · exact sdiff_subset_sdiff z (Subset.refl P) hx
  have left := (p.add q).more
    (Supported.of_sub (sdiff_subset.trans (ext_sub A g) : exterior A g\P ⊆ A)) sub
  have right := cap_zero (Supported.of_sub (r.dst.trans (ext_sub A g))) 0
  have e := cap_copies (cap_output split) (3+k-2*m)
  have := r.insufficient h hv pos low left right e
  omega
end
end FormalCenters
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
variable {z : ZMod M}
private lemma carried (hy : y ∈ P) : (P.erase y).val.sum + y = P.val.sum := by
  rw [val_sum_id,val_sum_id]
  exact sum_erase_add _ _ hy
private lemma no_equal_three (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 3 3 P Q) (dj : Disjoint P Q)
    (hy : y ∈ P) (y2 : 2*y ∈ A) : False := by
  have yA := ext_sub A g (r.src hy)
  have old := ((Supported.of_sub (r.dst.trans (ext_sub A g))).cons yA).cons h.one
  have new := (Supported.of_sub ((erase_subset y P).trans (r.src.trans (ext_sub A g)))).cons y2
  have yn : y ∉ Q := disjoint_left.mp dj hy
  have gn : g ∉ Q := fun gh => anchor_not_ext A g (r.dst gh)
  have gy : g ≠ y := fun e => anchor_not_ext A g (r.src (e.symm ▸ hy))
  refine impossible_twice hv h.two old ?_ new ?_ ?_
  · simp [gy,gn,yn,Q.nodup]
  · have := r.size
    have := card_erase_add_one hy
    simp only [Multiset.card_cons,← card_def]
    omega
  · have diff := r.diff
    norm_num [zsmul_eq_mul, -sum_val] at diff
    simp only [Multiset.sum_cons]
    linear_combination diff - carried hy
private lemma no_negative_three (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 3 4 P Q) (dj : Disjoint P Q)
    (hy : y ∈ P) (hz : z ∈ P) (h2 : 2*y ∈ P) (z2 : 2*z ∈ A)
    (sep : [y,z,2*y].Nodup) : False := by
  have yA := ext_sub A g (r.src hy)
  have zA := ext_sub A g (r.src hz)
  have y2 := ext_sub A g (r.src h2)
  have old := (((Supported.of_sub (r.dst.trans (ext_sub A g))).cons y2).cons zA).cons yA
  have sub := (erase_subset z (P.erase y)).trans ((erase_subset y P).trans (r.src.trans (ext_sub A g)))
  have new := ((Supported.of_sub sub).cons h.two).cons z2
  have yn := disjoint_left.mp dj hy
  have zn := disjoint_left.mp dj hz
  have tn := disjoint_left.mp dj h2
  simp only [List.nodup_cons,List.mem_cons,not_or] at sep
  have hz' := mem_erase.mpr ⟨Ne.symm sep.1.1,hz⟩
  refine impossible_twice hv y2 old ?_ new ?_ ?_
  · simp [sep.1.1,sep.1.2.1,sep.2.1.1,yn,zn,tn,Q.nodup]
  · have := r.size
    have := card_erase_add_one hy
    have := card_erase_add_one hz'
    simp only [Multiset.card_cons,← card_def]
    omega
  · have diff := r.diff
    norm_num [zsmul_eq_mul, -sum_val] at diff
    simp only [Multiset.sum_cons]
    linear_combination diff - carried hy - carried hz'
private def mids (y z : ZMod M) : Finset (ZMod M) := {y,z}
private def tips (y z : ZMod M) : Finset (ZMod M) := {2*y,2*z}
private def otherFour (y z : ZMod M) := mids y z ∪ tips y z
private structure Branches (A : Finset (ZMod M)) (g y z : ZMod M) : Prop where
  separated : Disjoint (mids y z) (tips y z)
  mid_ext : mids y z ⊆ exterior A g
  tip_ext : tips y z ⊆ exterior A g
  low : mids y z ⊆ outputs A 0
  high : ∀ x ∈ tips y z, Capacity A 0 {x} 3
  step_in : ∀ x ∈ mids y z, 2*x ∈ A
  mid_card : (mids y z).card = 2
  tip_card : (tips y z).card = 2
  distinct : [y,z,2*y].Nodup
private lemma Three.branches (t : Three A g y z) : Branches A g y z := by
  have yA := outputs_sub A 0 t.from_y
  have zA := outputs_sub A 0 t.from_z
  have m := t.separate
  simp only [List.nodup_cons,List.mem_cons,not_or] at m
  obtain ⟨⟨_,gy,gy',gz,gz',_⟩,⟨dy,dy',dz,dz',_⟩,⟨yy',yz,yz',_⟩,⟨uy,uv,_⟩,⟨zz',_⟩,_⟩ := m
  refine ⟨by simp [mids,tips,Ne.symm yy',Ne.symm yz',uy,Ne.symm zz'],?_,?_,?_,?_,?_,
    by simp [mids,yz],by simp [tips,uv],by simp [yz,yy',Ne.symm uy]⟩
  · exact insert_subset (mem_ext.mpr ⟨Ne.symm dy,Ne.symm gy,yA⟩)
      (singleton_subset_iff.mpr (mem_ext.mpr ⟨Ne.symm dz,Ne.symm gz,zA⟩))
  · exact insert_subset (mem_ext.mpr ⟨Ne.symm dy',Ne.symm gy',t.to_y⟩)
      (singleton_subset_iff.mpr (mem_ext.mpr ⟨Ne.symm dz',Ne.symm gz',t.to_z⟩))
  · exact insert_subset t.from_y (singleton_subset_iff.mpr t.from_z)
  · intro x hx
    simp only [tips,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using ((cap_output t.from_y).add (cap_output t.from_y)).before yA
        (by simpa using t.to_y)
    · simpa using ((cap_output t.from_z).add (cap_output t.from_z)).before zA
        (by simpa using t.to_z)
  · intro x hx
    simp only [mids,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact t.to_y
    · exact t.to_z
private lemma Branches.four (b : Branches A g y z) : (otherFour y z).card = 4 := by
  rw [otherFour,card_union_of_disjoint b.separated,b.mid_card,b.tip_card]
end
end FormalCenters
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
variable {m k : ℕ} {z : ZMod M}
private lemma Three.mid_hit (t : Three A g y z) (le : (mids y z\P).card ≤ 1) :
    ∃ x ∈ mids y z, x ∈ P := by
  have := card_sdiff_add_card_inter (mids y z) P
  rw [t.branches.mid_card] at this
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (mids y z ∩ P).card by omega)
  exact ⟨x,mem_inter.mp hx⟩
private lemma Three.score (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (pos : 2 ≤ m) (low : 2*m ≤ 3+k) :
    (mids y z\P).card + 3*(tips y z\P).card + k + 5 ≤ 3*m := by
  have b := t.branches
  exact r.low_three h hv pos low t.from_g b.separated b.mid_ext b.tip_ext b.low b.high
private lemma Three.restrict (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (dj : Disjoint P Q)
    (pos : 2 ≤ m) (big : 2 ≤ k) (short : m ≤ 4) (low : 2*m ≤ 3+k) :
    m = 4 ∧ 5 ≤ k ∧ k ≤ 7 := by
  have sc := t.score h hv r pos low
  by_cases four : m = 4
  · omega
  have three : m = 3 := by omega
  subst m
  have alt : k = 3 ∨ k = 4 := by omega
  exfalso
  rcases alt with rfl | rfl
  · obtain ⟨x,hx,xp⟩ := t.mid_hit (P:=P) (by omega)
    exact no_equal_three h hv r dj xp (t.branches.step_in x hx)
  · have ml : mids y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have tl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    exact no_negative_three (y:=y) (z:=z) h hv r dj (ml (by simp [mids])) (ml (by simp [mids]))
      (tl (by simp [tips])) t.to_z t.branches.distinct
private lemma Three.strip_two (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 4 k P Q) (lo : 5 ≤ k) (hi : k ≤ 6) :
    tips y z ⊆ P ∧ 1 ≤ (P\tips y z).card + Q.card := by
  have sc := t.score h hv r (by decide) (by omega)
  have incl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  refine ⟨incl,?_⟩
  by_cases six : k = 6
  · obtain ⟨x,hx,xp⟩ := t.mid_hit (P:=P) (by omega)
    have one := card_pos.mpr (show (P\tips y z).Nonempty from
      ⟨x,mem_sdiff.mpr ⟨xp,disjoint_left.mp t.branches.separated hx⟩⟩)
    omega
  · have sz := r.size
    have := card_le_card incl
    rw [t.branches.tip_card] at this
    omega
private lemma Three.strip_four (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 4 7 P Q) :
    otherFour y z ⊆ P ∧ 1 ≤ (P\otherFour y z).card + Q.card := by
  have sc := t.score h hv r (by decide) (by decide)
  have ml : mids y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have tl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have incl : otherFour y z ⊆ P := union_subset ml tl
  have := card_le_card incl
  rw [t.branches.four] at this
  have sz := r.size
  exact ⟨incl,by omega⟩
end
end FormalCenters
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
private abbrev Mask (E : Finset (ZMod M)) := ↥E.powerset
variable {T : Finset (ZMod M)} {s t : Finset (Inventory M)}
variable {i : Inventory M} {w : Inventory M → ℚ}
private lemma cube_size (E : Finset (ZMod M)) : (Fintype.card (Mask E) : ℚ) = 2^E.card := by
  rw [Fintype.card_coe,card_powerset]
  norm_cast
private lemma sum_masks (E : Finset (ZMod M)) (f : Finset (ZMod M) → ℚ) :
    (∑ S : Mask E, f S.val) = ∑ S ∈ E.powerset, f S := by
  rw [univ_eq_attach, sum_attach]
private def prescribed (P Q S : Finset (ZMod M)) : ℚ := if P ⊆ S ∧ Disjoint S Q then 1 else 0
private lemma prescribed_nonneg (P Q S : Finset (ZMod M)) : 0 ≤ prescribed P Q S := by
  unfold prescribed; split <;> norm_num
private lemma sum_prescribed (hp : P ⊆ E) (hq : Q ⊆ E) (dj : Disjoint P Q) :
    (∑ S : Mask E, prescribed P Q S.val) = mass P.card Q.card * 2^E.card := by
  have le := card_le_card (union_subset hp hq)
  rw [card_union_of_disjoint dj] at le
  have eq : (∑ S ∈ E.powerset, prescribed P Q S) = ((cylinder E P Q).card : ℚ) := by
    unfold prescribed cylinder
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_masks E (prescribed P Q),eq,cylinder_card hp hq dj,mass]
  push_cast
  have pw := pow_add (2:ℚ) (P.card+Q.card) (E.card-(P.card+Q.card))
  rw [Nat.add_sub_of_le le] at pw
  rw [pw]
  field_simp
private def cover (s : Finset (Inventory M)) (w : Inventory M → ℚ) (S : Finset (ZMod M)) :=
  ∑ i ∈ s, w i * prescribed i.1 i.2 S
private def measure (s : Finset (Inventory M)) (w : Inventory M → ℚ) :=
  ∑ i ∈ s, w i * mass i.1.card i.2.card
private lemma sum_cover (rows : Rows E s Prod.fst Prod.snd) (w : Inventory M → ℚ) :
    (∑ S : Mask E, cover s w S.val) = measure s w * 2^E.card := by
  unfold cover measure
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum,sum_prescribed (rows.pos i hi) (rows.neg i hi) (rows.disj i hi),mul_assoc]
private lemma cover_nonneg (s : Finset (Inventory M)) (S : Finset (ZMod M))
    (pos : ∀ i, 0 ≤ w i) : 0 ≤ cover s w S :=
  sum_nonneg fun i _ => mul_nonneg (pos i) (prescribed_nonneg ..)
private lemma cover_low (pos : ∀ i, 0 ≤ w i) (hit : i ∈ s) (src : i.1 ⊆ S) (dst : Disjoint S i.2) :
    w i ≤ cover s w S := by
  have h : w i * prescribed i.1 i.2 S = w i := by simp [prescribed,src,dst]
  exact h ▸ (single_le_sum (f:=fun i => w i * prescribed i.1 i.2 S)
    (fun j _ => mul_nonneg (pos j) (prescribed_nonneg ..)) hit)
private lemma cover_rule (pos : ∀ i, 0 ≤ w i) (hit : (S\T,T\S) ∈ s) :
    w (S\T,T\S) ≤ cover s w S :=
  cover_low pos hit sdiff_subset (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)
private abbrev unitWt (M : ℕ) : Inventory M → ℚ := fun _ => 1
private lemma unitWt_pos (i : Inventory M) : 0 ≤ unitWt M i := zero_le_one
private lemma measure_unit (s : Finset (Inventory M)) :
    measure s (unitWt M) = ∑ i ∈ s, mass i.1.card i.2.card := by
  simp [measure,unitWt]
end
end FormalCenters
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
private def toll (K S : Finset (ZMod M)) : ℚ :=
  3/2 * prescribed ∅ K S + ∑ x ∈ K, 1/2 * prescribed {x} (K.erase x) S
private lemma toll_nonneg (K S : Finset (ZMod M)) : 0 ≤ toll K S :=
  add_nonneg (mul_nonneg (by norm_num) (prescribed_nonneg ..))
    (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (prescribed_nonneg ..))
private lemma toll_lower (K S : Finset (ZMod M)) :
    3/2 - ((K ∩ S).card : ℚ) ≤ toll K S := by
  by_cases many : 2 ≤ (K ∩ S).card
  · have h : (2:ℚ) ≤ (K ∩ S).card := by exact_mod_cast many
    linarith [toll_nonneg K S]
  have pos (x : ZMod M) (_ : x ∈ K) : 0 ≤ 1/2 * prescribed {x} (K.erase x) S :=
    mul_nonneg (by norm_num) (prescribed_nonneg ..)
  unfold toll
  by_cases dj : Disjoint S K
  · have e : prescribed ∅ K S = 1 := by simp [prescribed,dj]
    rw [e]
    linarith [sum_nonneg pos, Nat.cast_nonneg (α:=ℚ) (K ∩ S).card]
  obtain ⟨x,hx,hk⟩ := not_disjoint_iff.mp dj
  have one : (K ∩ S).card = 1 := by
    have := card_pos.mpr (show (K ∩ S).Nonempty from ⟨x,mem_inter.mpr ⟨hk,hx⟩⟩)
    omega
  have dj' : Disjoint S (K.erase x) := by
    apply disjoint_left.mpr
    intro y hy he
    obtain ⟨ne,hK⟩ := mem_erase.mp he
    have := one_lt_card.mpr
      (show ∃ a ∈ K ∩ S, ∃ b ∈ K ∩ S, a ≠ b from
        ⟨y,mem_inter.mpr ⟨hK,hy⟩,x,mem_inter.mpr ⟨hk,hx⟩,ne⟩)
    omega
  have b := single_le_sum pos hk
  have e : prescribed {x} (K.erase x) S = 1 := by simp [prescribed,hx,dj']
  rw [e] at b
  rw [one,Nat.cast_one]
  linarith [prescribed_nonneg ∅ K S]
private lemma sum_toll (sub : K ⊆ E) (size : K.card = 6) :
    (∑ S : Mask E, toll K S.val) = 9/128 * 2^E.card := by
  unfold toll
  rw [sum_add_distrib,← mul_sum,sum_prescribed (empty_subset _) sub (by simp),sum_comm]
  have each (x : ZMod M) (hx : x ∈ K) :
      (∑ S : Mask E, 1/2 * prescribed {x} (K.erase x) S.val) = 1/128 * 2^E.card := by
    have sz := card_erase_add_one hx
    rw [← mul_sum,sum_prescribed (singleton_subset_iff.mpr (sub hx))
      ((erase_subset x K).trans sub) (by simp),show (K.erase x).card = 5 by omega]
    norm_num [mass]
    ring
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,size]
  norm_num [mass]
  ring
private def flipMask (E : Finset (ZMod M)) (S : Mask E) : Mask E :=
  ⟨E\S.val,mem_powerset.mpr sdiff_subset⟩
private lemma flip_flip (E : Finset (ZMod M)) (S : Mask E) :
    flipMask E (flipMask E S) = S := by
  apply Subtype.ext
  change E\(E\S.val) = S.val
  ext x
  rw [mem_sdiff,mem_sdiff]
  exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩,fun h => ⟨mem_powerset.mp S.prop h,fun a => a.2 h⟩⟩
private def complementPerm (E : Finset (ZMod M)) : Equiv.Perm (Mask E) :=
  ⟨flipMask E,flipMask E,flip_flip E,flip_flip E⟩
private lemma endpoints_toll (sub : K ⊆ E) (size : K.card = 6) (f : Equiv.Perm (Mask E)) :
    (∑ S : Mask E, (toll K (E\S.val) + toll K (f S).val)) = 9/64 * 2^E.card := by
  change (∑ S, (toll K (complementPerm E S).val + toll K (f S).val)) = _
  rw [sum_add_distrib,Equiv.sum_comp (complementPerm E) (fun S => toll K S.val),
    Equiv.sum_comp f (fun S => toll K S.val),sum_toll sub size]
  ring
end
end FormalCenters
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}
private theorem mass_comm (p q : ℕ) : mass p q = mass q p := by
  unfold mass
  rw [Nat.add_comm]
private theorem charge23 (h : Rows A s P Q) (board : Board A)
    (hc : Crossing s P Q) (hp : ∀ i ∈ s, 2 ≤ (P i).card) (hq : ∀ i ∈ s, 3 ≤ (Q i).card)
    (hm : Fixed A t P Q z) (sub : t ⊆ s)
    (tp : ∀ i ∈ t, (P i).card = 2) (tq : ∀ i ∈ t, (Q i).card = 3)
    (d : ∀ j ∈ s, (P j).card = 2 → (Q j).card = 3 →
      disp (P j) (Q j) = z ∨ disp (P j) (Q j) = z') :
    (t.card : ℚ) * (if z' = z then 1/90 else 1/135) ≤ slack s P Q := by
  have upper := uncovered_bound (t:=t) (k:=3) h.disj hc (by
    intro σ u hu active
    exact (hm.mono hu).image_bound23 board (fun i hi => tp i (hu hi))
      (fun i hi => tq i (hu hi)) σ active)
  let bad (i : ι) (x y : ZMod N) := disp (block (P i) x y) (block (Q i) y x) = z'
  have lower (i : ι) (hi : i ∈ t) :
      3 * (if z' = z then 1/90 else 1/135) ≤
        prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
    have exc (x : ZMod N) (hx : x ∈ P i) (y : ZMod N) (hy : y ∈ Q i)
        (j : ι) (hj : j ∈ s) (f : Fits (P i) (Q i) x y (P j) (Q j))
        (e : (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0) : bad i x y := by
      have disj := hm.disj _ hi
      have pair := f.exact_of_size disj hx hy e ((tp _ hi).le.trans (hp _ hj))
        ((tq _ hi).le.trans (hq _ hj))
      have dj := d j hj (by rw [pair.1,block_card disj hx hy,tp _ hi])
        (by rw [pair.2,block_card disj.symm hy hx,tq _ hi])
      rw [pair.1,pair.2] at dj
      exact dj.resolve_left (fun u => board.no_exact_swap (hm.pos i hi) (hm.neg i hi)
        disj hx hy (u.trans (hm.shift i hi).symm))
    have ch := one_image_charge h.disj hc (sub hi) (bad i) (c:=2/3) (by norm_num)
      (by rw [tp i hi,tq i hi]; norm_num [interleave,Nat.choose])
      (by rw [tp i hi,tq i hi]; norm_num [interleave,Nat.choose]) exc
    rw [tp i hi,tq i hi] at ch
    norm_num [cost,Nat.choose] at ch
    split
    · next eq =>
      have no : ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y) = 0 := by
        apply sum_eq_zero
        intro x hx
        apply sum_eq_zero
        intro y hy
        exact ind_false (fun a => board.no_exact_swap (hm.pos i hi) (hm.neg i hi)
          (hm.disj i hi) hx hy ((show disp _ _ = z' from a).trans (eq.trans (hm.shift i hi).symm)))
      rw [no] at ch
      linarith
    · have u : ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y) ≤ 2 :=
        board.swaps_at_most_two (hm.pos i hi) (hm.neg i hi) (hm.disj i hi) z'
      linarith
  have total := (sum_le_sum lower).trans upper
  rw [sum_const,nsmul_eq_mul] at total
  push_cast at total
  linarith
private theorem Fixed.mass23 (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, 2 ≤ (P i).card) (g : ∀ i ∈ s, (Q i).card = (P i).card + 1) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 9/32 := by
  let T := s.filter (fun i => (P i).card = 2)
  have hc := (h.symm.crossing_of_gain board.valid g).symm
  have sub : T ⊆ s := filter_subset _ _
  have tp (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2
  have tq (i : ι) (hi : i ∈ T) : (Q i).card = 3 := by rw [g i (sub hi),tp i hi]
  have ch := charge23 h.toRows board hc hp (fun i hi => by rw [g i hi]; have := hp i hi; omega)
    (h.mono sub) sub tp tq (z':=z) (fun i hi _ _ => Or.inl (h.shift i hi))
  rw [if_pos rfl] at ch
  have bound : ∑ i ∈ s, mass (P i).card (Q i).card ≤
      9/32 * (1 - slack s P Q + T.card * (1/90)) := by
    unfold slack T
    rw [sub_sub_cancel,← sum_ind_eq,sum_mul,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    by_cases small : (P i).card = 2
    · rw [ind_true small,g i hi,small]
      norm_num [mass,cost,Nat.choose]
    · rw [ind_false small,zero_mul,add_zero,← ratio_mul_cost]
      have size := hp i hi
      have q := g i hi
      exact mul_le_mul_of_nonneg_right
        ((ratio_seven (show 7 ≤ (P i).card + (Q i).card by omega)).trans (by norm_num))
        (cost_pos _ _).le
  linarith
omit [NeZero N] in
private theorem Fixed.two_small_force (h : Fixed A s P Q z) (board : Board A)
    (gain : ∀ i ∈ s, (P i).card = (Q i).card + 1)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (one : (Q i).card = 1) (two : (Q j).card = 1) :
    ∃ X Y : Finset (ZMod N), X.card = 2 ∧ Y.card = 2 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  have hc := h.crossing_of_gain board.valid gain
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy⟩ := card_eq_one.mp two
  have xp (k : ι) (hk : k ∈ s) (hne : k ≠ i) : x ∈ P k := by
    obtain ⟨a,ha,ha'⟩ := hc k hk i hi hne
    exact (show a = x by simpa [hx] using ha') ▸ ha
  have yp (k : ι) (hk : k ∈ s) (hne : k ≠ j) : y ∈ P k := by
    obtain ⟨a,ha,ha'⟩ := hc k hk j hj hne
    exact (show a = y by simpa [hy] using ha') ▸ ha
  have yi := yp i hi ne
  have xj := xp j hj ne.symm
  have xy : x ≠ y := fun e => disjoint_left.mp (h.disj i hi) yi (by simp [hx,e])
  obtain ⟨u,hu⟩ := card_eq_one.mp (show ((P i).erase y).card = 1 by
    rw [card_erase_of_mem yi,gain i hi,one])
  obtain ⟨v,hv⟩ := card_eq_one.mp (show ((P j).erase x).card = 1 by
    rw [card_erase_of_mem xj,gain j hj,two])
  have yu : y ≠ u := fun eq => notMem_erase y (P i) (by rw [hu,eq]; simp)
  have xv : x ≠ v := fun eq => notMem_erase x (P j) (by rw [hv,eq]; simp)
  have up : P i = {y,u} := by rw [← hu,insert_erase yi]
  have vp : P j = {x,v} := by rw [← hv,insert_erase xj]
  have uv : u ≠ v := by
    intro same
    have eq := (h.shift i hi).trans (h.shift j hj).symm
    rw [up,vp,hx,hy] at eq
    simp [disp,yu,xv] at eq
    rw [same] at eq
    apply xy
    apply board.double _ (h.pos _ hj xj) _ (h.pos _ hi yi)
    linear_combination -eq
  refine ⟨{x,y},{u,v},card_pair xy,card_pair uv,?_⟩
  intro k hk ki kj
  have xk := xp k hk ki
  have yk := yp k hk kj
  have uk : u ∈ Q k := by
    obtain ⟨a,ha,hak⟩ := hc i hi k hk ki.symm
    rw [up,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) yk hak)
    · exact hak
  have vk : v ∈ Q k := by
    obtain ⟨a,ha,hak⟩ := hc j hj k hk kj.symm
    rw [vp,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) xk hak)
    · exact hak
  exact ⟨insert_subset xk (singleton_subset_iff.mpr yk),insert_subset uk (singleton_subset_iff.mpr vk)⟩
omit [NeZero N] in
private theorem Fixed.gain_one_count (h : Fixed A s P Q z) (board : Board A)
    (gain : ∀ i ∈ s, (P i).card = (Q i).card + 1) :
    (s.filter (fun i => (Q i).card = 1)).card ≤ 2 := by
  by_contra no
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp (lt_of_not_ge no)
  obtain ⟨hi,one⟩ := mem_filter.mp hi
  obtain ⟨hj,two⟩ := mem_filter.mp hj
  obtain ⟨hk,three⟩ := mem_filter.mp hk
  obtain ⟨_,Y,_,size,f⟩ := h.two_small_force board gain hi hj ij one two
  have := card_le_card (f k hk ik.symm jk.symm).2
  omega
private theorem Fixed.gain_one (h : Fixed A s P Q z) (board : Board A)
    (gain : ∀ i ∈ s, (P i).card = (Q i).card + 1)
    (pos : ∀ i ∈ s, 1 ≤ (Q i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 9/32 := by
  classical
  by_cases first : ∃ i ∈ s, (Q i).card = 1
  · obtain ⟨i,hi,one⟩ := first
    have sub := erase_subset i s
    rw [← add_sum_erase s _ hi, gain i hi, one]
    by_cases second : ∃ j ∈ s.erase i, (Q j).card = 1
    · obtain ⟨j,hj,two⟩ := second
      obtain ⟨X,Y,x,y,pins⟩ := h.two_small_force board gain hi (sub hj)
        (mem_erase.mp hj).1.symm one two
      have rest := erase_subset j (s.erase i)
      have ss := rest.trans sub
      have force (k : ι) (hk : k ∈ (s.erase i).erase j) :=
        pins k (ss hk) (mem_erase.mp (rest hk)).1 (mem_erase.mp hk).1
      have p (k : ι) (hk : k ∈ (s.erase i).erase j) := (force k hk).1
      have q (k : ι) (hk : k ∈ (s.erase i).erase j) := (force k hk).2
      have rem := (h.mono ss).strip p q
      have diff (k : ι) (hk : k ∈ (s.erase i).erase j) :
          (P k \ X).card = (Q k \ Y).card + 1 := by
        have := card_le_card (q k hk)
        rw [card_sdiff_of_subset (p k hk), card_sdiff_of_subset (q k hk),gain k (ss hk)]
        omega
      have low := mass_bound rem.disj (rem.crossing_of_gain board.valid diff)
        (c:=1/2) (by norm_num) (fun k hk => ratio_one (by rw [diff k hk]; omega))
      rw [← add_sum_erase _ _ hj, gain j (sub hj),two,sum_mass_strip p q,x,y]
      norm_num [show mass (1+1) 1 = 1/8 by norm_num [mass],
        show mass 2 2 = 1/16 by norm_num [mass]]
      linarith
    · push Not at second
      obtain ⟨x,hx⟩ := card_eq_one.mp one
      have p (j : ι) (hj : j ∈ s.erase i) : ({x} : Finset _) ⊆ P j := by
        obtain ⟨a,ha,ha'⟩ := h.crossing_of_gain board.valid gain j (sub hj) i hi (mem_erase.mp hj).1
        exact singleton_subset_iff.mpr ((show a = x by simpa [hx] using ha') ▸ ha)
      have q (j : ι) (_ : j ∈ s.erase i) : (∅ : Finset (ZMod N)) ⊆ Q j := empty_subset _
      have rem := (h.mono sub).strip p q
      have bal (j : ι) (hj : j ∈ s.erase i) :
          (P j \ {x}).card = (Q j \ ∅).card := by
        rw [card_sdiff_of_subset (p j hj),card_singleton,gain j (sub hj)]
        simp
      have low := rem.balanced_medium board bal (by
        intro j hj
        have := second j hj
        have := pos j (sub hj)
        rw [bal j hj,sdiff_empty]
        omega)
      rw [sum_mass_strip p q,card_singleton,card_empty]
      rw [show mass (1+1) 1 = 1/8 by norm_num [mass],show mass 1 0 = 1/2 by norm_num [mass]]
      linarith
  · push Not at first
    have rev := h.symm.mass23 board (by
      intro i hi
      have := first i hi
      have := pos i hi
      omega) gain
    exact le_trans (sum_le_sum fun i _ => (mass_comm _ _).le) rev
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}
private def FourPins (σ : Ranking α) (P Q L R : Finset α) (x y a b : α) : Prop :=
  (((Sep σ L R ∧ Extreme false σ L a) ∧ Extreme true σ R b) ∧
     Extreme false σ P x) ∧ Extreme true σ Q y
private theorem prob_four_pins (hd : Disjoint L R)
    (hp : P ⊆ L) (hq : Q ⊆ R) (hx : x ∈ P) (hy : y ∈ Q)
    (ha : a ∈ L) (hb : b ∈ R) (na : a ∉ P) (nb : b ∉ Q) :
    prob (fun σ => FourPins σ P Q L R x y a b) =
      cost L.card R.card / ((L.card:ℚ)*R.card) / ((P.card:ℚ)*Q.card) := by
  have p := ((sep_stable (Or.inl hp) (Or.inr (hd.mono_left hp))).and
    (extreme_stable hp na false)).and (extreme_stable_off hb (hd.mono_left hp) true)
  have q := ((sep_stable (Or.inr (hd.symm.mono_left hq)) (Or.inl hq)).and
    (extreme_stable_off ha (hd.symm.mono_left hq) false)).and (extreme_stable hq nb true)
  unfold FourPins
  rw [prob_extremes p q (hd.mono hp hq) hx hy,prob_pinned hd ha hb (Subset.refl _) (Subset.refl _) hd]
private theorem Gap.nested_swap (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (left : σ y < σ b) (right : σ a < σ x) :
    FourPins (flipAt a b σ) (block P x y) (block Q y x)
      (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) y x a b := by
  have na := h.outside (left.trans k.img.mid) right
  have nb := h.outside left (k.img.mid.trans right)
  have off (u : α) (hu : u ∈ P ∪ Q) : flipAt a b σ u = σ u := by
    have ua : u ≠ a := fun e => na (e ▸ hu)
    have ub : u ≠ b := fun e => nb (e ▸ hu)
    rw [flipAt_apply,Equiv.swap_apply_of_ne_of_ne ua ub]
  have sub : block Q y x ⊆ P ∪ Q := by rw [union_comm]; exact block_subset _ h.pos _
  have ea : Extreme false (flipAt a b σ) (block P x y ∪ (L \ (P ∪ Q))) a := by
    intro u hu
    change flipAt a b σ u ≤ flipAt a b σ a
    rcases mem_union.mp hu with hm | hm
    · rw [off _ (block_subset _ h.neg _ hm),flipAt_apply,Equiv.swap_apply_left]
      exact ((show σ u ≤ σ y from h.img.1.2 u hm).trans_lt left).le
    · have hl := (mem_sdiff.mp hm).1
      by_cases ua : u = a
      · rw [ua]
      have ub : u ≠ b := fun e => disjoint_left.mp k.disj hl (e.symm ▸ k.neg)
      rw [flipAt_apply,flipAt_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne ua ub]
      exact (k.left hl ua).le
  have eb : Extreme true (flipAt a b σ) (block Q y x ∪ (R \ (P ∪ Q))) b := by
    intro u hu
    change flipAt a b σ b ≤ flipAt a b σ u
    rcases mem_union.mp hu with hm | hm
    · rw [off _ (sub hm),flipAt_apply,Equiv.swap_apply_right]
      exact (right.trans_le (show σ x ≤ σ u from h.img.2 u hm)).le
    · have hr := (mem_sdiff.mp hm).1
      by_cases ub : u = b
      · rw [ub]
      have ua : u ≠ a := fun e => disjoint_right.mp k.disj hr (e.symm ▸ k.pos)
      rw [flipAt_apply,flipAt_apply,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne ua ub]
      exact (k.right hr ub).le
  have mid : flipAt a b σ a < flipAt a b σ b := by simpa using k.img.mid
  refine ⟨⟨⟨⟨?_,ea⟩,eb⟩,?_⟩,?_⟩
  · intro u hu v hv
    exact lt_of_le_of_lt (ea u hu) (mid.trans_le (eb v hv))
  · intro u hu
    change flipAt a b σ u ≤ flipAt a b σ y
    rw [off _ (block_subset _ h.neg _ hu),off _ (mem_union_right _ h.neg)]
    exact h.img.1.2 u hu
  · intro u hu
    change flipAt a b σ x ≤ flipAt a b σ u
    rw [off _ (mem_union_left _ h.pos),off _ (sub hu)]
    exact h.img.2 u hu
private def Within (σ : Ranking α) (x y : α) (L R : Finset α) : Prop :=
  ∃ a ∈ L, ∃ b ∈ R, Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x
private def nestingRatio (p q i j : ℕ) : ℚ := ((i:ℚ)*j) / (((p+i:ℕ):ℚ)*(q+j:ℕ))
private theorem prob_image_within_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) :
    prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) ≤
      prob (fun σ => Image σ P Q x y) *
      interleave P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      nestingRatio P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card := by
  let I := L \ (P ∪ Q)
  let J := R \ (P ∪ Q)
  let U := block P x y ∪ I
  let V := block Q y x ∪ J
  let F (e : α × α) (σ : Ranking α) :=
    FourPins (flipAt e.1 e.2 σ) (block P x y) (block Q y x) U V y x e.1 e.2
  have start : prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) ≤
      ∑ e ∈ I ×ˢ J, prob (F e) := by
    apply prob_le_sum
    rintro σ ⟨img,a,ha,b,hb,invert,left,right⟩
    have h := Gap.mk hd hx hy img
    have k := Gap.mk he ha hb invert
    have ai : a ∈ I := mem_sdiff.mpr ⟨ha,h.outside (left.trans invert.mid) right⟩
    have bj : b ∈ J := mem_sdiff.mpr ⟨hb,h.outside left (invert.mid.trans right)⟩
    exact ⟨(a,b),mem_product.mpr ⟨ai,bj⟩,h.nested_swap k left right⟩
  have each (e : α × α) (h : e ∈ I ×ˢ J) :
      prob (F e) = cost U.card V.card / ((U.card:ℚ)*V.card) / ((P.card:ℚ)*Q.card) := by
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have ne1 : e.1 ∉ block P x y := fun hu => (mem_sdiff.mp ha).2 (block_subset _ hy _ hu)
    have ne2 : e.2 ∉ block Q y x := fun hv => (mem_sdiff.mp hb).2 (by
      rw [union_comm]; exact block_subset _ hx _ hv)
    let G (σ : Ranking α) := FourPins σ (block P x y) (block Q y x) U V y x e.1 e.2
    have val := prob_four_pins (show Disjoint U V from merged_disjoint hd hx hy he)
      (show block P x y ⊆ U from subset_union_left) (show block Q y x ⊆ V from subset_union_left)
      (mem_block _ _ _) (mem_block _ _ _) (mem_union_right _ ha) (mem_union_right _ hb) ne1 ne2
    rw [block_card hd hx hy,block_card hd.symm hy hx] at val
    exact (prob_flip e.1 e.2 G).trans val
  have u : U.card = P.card+I.card := merged_card hd hx hy L
  have v : V.card = Q.card+J.card := by
    simpa [V,J,union_comm Q P] using merged_card hd.symm hy hx R
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,card_product,u,v,interleave_cost] at start
  apply start.trans_eq
  rw [prob_image hd hx hy]
  unfold nestingRatio I J
  push_cast
  ring
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
private def saving (k : ℕ) : ℚ := if k = 3 then 23/56 else 13/30
private theorem saving_pos (k : ℕ) : 0 < saving k := by unfold saving; split <;> norm_num
private theorem saving_le (k : ℕ) : saving k ≤ 1 := by unfold saving; split <;> norm_num
private theorem outer_interleave {k i j : ℕ} (rank : k = 3 ∨ k = 4) (pos : 1 ≤ i+j) :
    interleave k k i j ≤ 1 - saving k := by
  apply interleave_bound _ _ _ pos
  · exact sub_nonneg.mpr (saving_le _)
  all_goals rcases rank with rfl | rfl <;> norm_num [interleave,saving,Nat.choose]
set_option maxHeartbeats 1500000 in
private theorem inner_interleave {k i j : ℕ} (rank : k = 3 ∨ k = 4) (pos : 1 ≤ i+j)
    (hi : i ≤ 3) (hj : j ≤ 3) :
    interleave k k i j * (1 + nestingRatio k k i j / 2) ≤ 1 - saving k := by
  rcases rank with rfl | rfl <;> interval_cases i <;> interval_cases j <;>
    first | omega | norm_num [interleave,saving,nestingRatio,Nat.choose]
variable {α ι : Type*} [DecidableEq α]
private def Internal (P Q : Finset α) (x y : α) (L R : Finset α) : Prop :=
  x ∈ P ∧ y ∈ Q ∧ Fits P Q x y L R ∧
  (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0
private def lost (s : Finset ι) (P Q : ι → Finset α) (i : ι) : ℚ :=
  ∑ x ∈ P i, ∑ y ∈ Q i, ∑ j ∈ s, ind (Internal (P i) (Q i) x y (P j) (Q j))
variable [Fintype α] {P Q L R : Finset α} {x y : α}
private theorem pin_pair (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) (fit : Fits P Q x y L R)
    {k : ℕ} (pk : P.card = k) (qk : Q.card = k)
    (rank : k = 3 ∨ k = 4) (mark : Prop) (sizes : mark → L.card ≤ 4 ∧ R.card ≤ 4) :
    prob (fun σ => Image σ P Q x y ∧ Sep σ L R) +
      ind mark * prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) / 2 ≤
    prob (fun σ => Image σ P Q x y) *
      ((1-saving k) * cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card +
      saving k * ind (Internal P Q x y L R)) := by
  let i := (L \ (P ∪ Q)).card
  let j := (R \ (P ∪ Q)).card
  have sep := prob_image_sep_le hd hx hy he fit.pinL fit.pinR
  have nest := prob_image_within_le hd hx hy he
  rw [pk,qk] at sep nest
  apply le_trans (add_le_add sep
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left nest (ind_nonneg mark))
      (by norm_num : (0:ℚ) ≤ 2)))
  let pr := prob (fun σ => Image σ P Q x y)
  have factor : pr * interleave k k i j * cost i j +
      ind mark * (pr * interleave k k i j * cost i j * nestingRatio k k i j) / 2 =
      pr * (interleave k k i j * (1 + ind mark * nestingRatio k k i j / 2) * cost i j) := by
    ring
  rw [factor]
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg _)
  by_cases zero : i+j=0
  · rw [ind_true (show Internal P Q x y L R from ⟨hx,hy,fit,zero⟩)]
    change interleave k k i j * (1 + ind mark * nestingRatio k k i j / 2) * cost i j ≤
      (1-saving k) * cost i j + saving k * 1
    obtain ⟨zi,zj⟩ := Nat.add_eq_zero_iff.mp zero
    rw [zi,zj]
    rcases rank with rfl | rfl <;> norm_num [interleave,nestingRatio,Nat.choose,cost,saving]
  have pos : 1 ≤ i+j := by omega
  apply le_add_of_le_of_nonneg _ (mul_nonneg (saving_pos _).le (ind_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (cost_pos _ _).le
  by_cases h : mark
  · rw [ind_true h,one_mul]
    have bound {U : Finset α} {a : α} (ha : a ∈ U) (hu : a ∈ P ∪ Q) (l : U.card ≤ 4) :
        (U \ (P ∪ Q)).card ≤ 3 := by
      have sub : U \ (P ∪ Q) ⊆ U.erase a := by
        intro u h
        obtain ⟨i,j⟩ := mem_sdiff.mp h
        exact mem_erase.mpr ⟨fun e => j (e.symm ▸ hu),i⟩
      have c := card_le_card sub
      rw [card_erase_of_mem ha] at c
      omega
    exact inner_interleave rank pos (bound fit.pinL (mem_union_right _ hy) (sizes h).1)
      (bound fit.pinR (mem_union_left _ hx) (sizes h).2)
  · rw [ind_false h,zero_mul,zero_div,add_zero,mul_one]
    exact outer_interleave rank pos
variable {s t : Finset ι} {U V : ι → Finset α}
private theorem pinned_deductions (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (sub : t ⊆ s)
    (sizes : ∀ j ∈ t, (U j).card ≤ 4 ∧ (V j).card ≤ 4)
    {i : ι} (hi : i ∈ s) (hx : x ∈ U i) (hy : y ∈ V i)
    {k : ℕ} (pk : (U i).card = k) (qk : (V i).card = k) (rank : k = 3 ∨ k = 4) :
    prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ) +
      (∑ j ∈ t, prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))) / 2 ≤
    prob (fun σ => Image σ (U i) (V i) x y) *
      ((1-saving k) + saving k * ∑ j ∈ s, ind (Internal (U i) (V i) x y (U j) (V j))) := by
  classical
  let T := s.filter (fun j => Fits (U i) (V i) x y (U j) (V j))
  let C (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Sep σ (U j) (V j))
  let D (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))
  let B (j : ι) := ind (Internal (U i) (V i) x y (U j) (V j))
  let W := U i ∪ V i
  let ext (j : ι) := cost (U j \ W).card (V j \ W).card
  let pr := prob (fun σ => Image σ (U i) (V i) x y)
  have ts : T ⊆ s := filter_subset _ _
  have fit (j : ι) (hj : j ∈ T) := (mem_filter.mp hj).2
  have hcross := fits_crossing (hd i hi) hx hy (cross.mono ts) fit
  have budget : ∑ j ∈ T, ext j ≤ 1 :=
    bollobas (fun j hj => (hd j (ts hj)).mono sdiff_subset sdiff_subset) hcross
  have cover : prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ) ≤
      ∑ j ∈ T, C j := by
    apply prob_le_sum
    rintro σ ⟨im,j,hj,sep⟩
    have ne : i ≠ j := by
      intro e
      subst j
      exact lt_asymm im.mid (sep x hx y hy)
    have f := (Gap.mk (hd i hi) hx hy im).fits_sep (hd j hj)
      (cross j hj i hi ne.symm) (cross i hi j hj ne) sep
    exact ⟨j,mem_filter.mpr ⟨hj,f⟩,im,sep⟩
  have nested : (∑ j ∈ t, D j) = ∑ j ∈ T, ind (j ∈ t) * D j := by
    have zero (j : ι) (hj : j ∈ s) (no : j ∉ T) : D j = 0 := by
      unfold D prob
      have impossible (σ : Ranking α) : ¬ (Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j)) := by
        rintro ⟨im,a,ha,b,hb,m,l,r⟩
        have g := Gap.mk (hd i hi) hx hy im
        have g' := Gap.mk (hd j hj) ha hb m
        have ne : i ≠ j := by
          intro e
          subst j
          have eq := (im.pins m hx hy ha hb (hd i hi)).2
          exact l.ne (congrArg σ eq)
        exact no (mem_filter.mpr ⟨hj,g.fits_nested g' (cross j hj i hi ne.symm)
          (cross i hi j hj ne) l r⟩)
      simpa only [ind_false (impossible _)] using mean_const (Ω:=Ranking α) 0
    have e : T.filter (· ∈ t) ⊆ t := fun _ h => (mem_filter.mp h).2
    rw [← sum_subset e (f:=D) (by
      intro j hj nj
      exact zero j (sub hj) (fun u => nj (mem_filter.mpr ⟨u,hj⟩))),sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases h : j ∈ t <;> simp [h]
  change _ + (∑ j ∈ t, D j)/2 ≤ pr * ((1-saving k)+saving k * ∑ j ∈ s, B j)
  rw [nested]
  apply le_trans (add_le_add_left cover _)
  rw [sum_div,← sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ T, pr * ((1-saving k)*ext j + saving k*B j) := by
      apply sum_le_sum
      intro j hj
      exact pin_pair (hd i hi) hx hy (hd j (ts hj)) (fit j hj) pk qk rank (j ∈ t)
        (fun h => sizes j h)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (prob_nonneg _)
      exact add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr (saving_le _)) budget)
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ts (fun _ _ _ => ind_nonneg _))
          (saving_pos _).le)
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {s t : Finset ι} {U V : ι → Finset α}
private def retained (s t : Finset ι) (U V : ι → Finset α) (i : ι) : ℚ :=
  prob (fun σ => Inverted σ (U i) (V i) ∧ ¬ Covered s U V σ) -
  (∑ j ∈ t, prob (fun σ => Nested σ (U i) (V i) (U j) (V j))) / 2
private theorem retained_lower (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (sub : t ⊆ s)
    (sizes : ∀ j ∈ t, (U j).card ≤ 4 ∧ (V j).card ≤ 4)
    {i : ι} (hi : i ∈ s) {k : ℕ} (pk : (U i).card = k) (qk : (V i).card = k)
    (rank : k = 3 ∨ k = 4) :
    cost k k * saving k - (cost k k / ((k:ℚ)*k)) * saving k * lost s U V i ≤
      retained s t U V i := by
  let G (x y : α) (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))
  let C (x y : α) := prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ)
  let B (x y : α) := ∑ j ∈ s, ind (Internal (U i) (V i) x y (U j) (V j))
  let p := cost k k / ((k:ℚ)*k)
  have both (x : α) (hx : x ∈ U i) (y : α) (hy : y ∈ V i) :
      C x y + (∑ j ∈ t, G x y j) / 2 ≤
        p * (1-saving k) + p * saving k * B x y := by
    have d := pinned_deductions hd cross sub sizes hi hx hy pk qk rank
    rw [prob_image (hd i hi) hx hy, pk,qk,mul_add,← mul_assoc] at d
    exact d
  have inv := prob_inverted (hd i hi)
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  rw [pk,qk] at inv
  have split := prob_split (fun σ => Inverted σ (U i) (V i)) (Covered s U V)
  rw [inv,image_inverted_split (hd i hi) (Covered s U V)] at split
  have within : (∑ j ∈ t, prob (fun σ => Nested σ (U i) (V i) (U j) (V j))) ≤
      ∑ x ∈ U i, ∑ y ∈ V i, ∑ j ∈ t, G x y j := by
    rw [sum_comm (s:=U i) (t:=V i)]
    simp_rw [sum_comm (s:=U i) (t:=t)]
    rw [sum_comm (s:=V i) (t:=t)]
    apply sum_le_sum
    intro j hj
    rw [← sum_product']
    apply prob_le_sum
    rintro σ ⟨x,hx,y,hy,a,ha,b,hb,img,inner,l,r⟩
    exact ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,img,a,ha,b,hb,inner,l,r⟩
  have total := sum_le_sum (s:=U i) (fun x hx =>
    sum_le_sum (s:=V i) (fun y hy => both x hx y hy))
  simp only [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul,← mul_sum,pk,qk] at total
  have pp : (k : ℚ) * (k * (p * (1 - saving k))) = cost k k * (1-saving k) := by
    have kp : 0 < k := by omega
    unfold p
    field_simp
  rw [pp] at total
  change (∑ x ∈ U i, ∑ y ∈ V i, C x y) + _ = cost k k at split
  change cost k k * saving k - p * saving k *
    (∑ x ∈ U i, ∑ y ∈ V i, B x y) ≤ _
  unfold retained
  linarith
private theorem retained_upper (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (sub : t ⊆ s)
    (w : ι → ℚ) (bounds : ∀ i ∈ t, 0 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ t, w i * retained s t U V i ≤ 2 * slack s U V := by
  classical
  let term (i : ι) (σ : Ranking α) :=
    ind (Inverted σ (U i) (V i) ∧ ¬ Covered s U V σ) -
      (∑ j ∈ t, ind (Nested σ (U i) (V i) (U j) (V j))) / 2
  have point (σ : Ranking α) :
      ∑ i ∈ t, w i * term i σ ≤ 2 * ind (¬ Covered s U V σ) := by
    let T := t.filter (fun i => Inverted σ (U i) (V i))
    let g (i j : ι) := ind (Nested σ (U i) (V i) (U j) (V j))
    have st : T ⊆ t := filter_subset _ _
    have ss := st.trans sub
    have gn (i j : ι) : 0 ≤ g i j := ind_nonneg _
    by_cases cov : Covered s U V σ
    · rw [ind_false (not_not.mpr cov),mul_zero]
      apply sum_nonpos
      intro i hi
      apply mul_nonpos_of_nonneg_of_nonpos (bounds i hi).1
      unfold term
      rw [ind_false (fun h => h.2 cov),zero_sub]
      exact neg_nonpos.mpr (div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (by norm_num))
    rw [ind_true cov,mul_one]
    have active (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2
    have nested := nested_weight σ (fun i hi => hd i (ss hi)) (cross.mono ss)
      active w (fun i hi => bounds i (st hi))
    have outside (i : ι) (hi : i ∈ t) (hn : i ∉ T) : w i * term i σ ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (bounds i hi).1
      unfold term
      rw [ind_false (fun h => hn (mem_filter.mpr ⟨hi,h.1⟩)),zero_sub]
      exact neg_nonpos.mpr (div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (by norm_num))
    have smaller : ∑ i ∈ t, w i * term i σ ≤ ∑ i ∈ T, w i * term i σ := by
      rw [← sum_sdiff st,add_le_iff_nonpos_left]
      exact sum_nonpos fun i hi => outside i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
    apply smaller.trans
    have each (i : ι) (hi : i ∈ T) :
        w i * term i σ ≤ w i - w i * (∑ j ∈ T, g i j) / 2 := by
      unfold term
      rw [ind_true (And.intro (active i hi) cov),mul_sub,mul_one,← mul_div_assoc]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg st (fun j _ _ => gn i j))
          (bounds i (st hi)).1) (by norm_num)) _
    apply (sum_le_sum each).trans
    rw [sum_sub_distrib,← sum_div]
    exact sub_le_iff_le_add.mpr nested
  have avg := mean_mono point
  rw [mean_sum,mean_mul] at avg
  have eq (i : ι) : mean (term i) = retained s t U V i := by
    have divmean (f : Ranking α → ℚ) :
        mean (fun σ => f σ / 2) = mean f / 2 := by
      unfold mean
      rw [← sum_div]
      ring
    unfold term retained prob
    rw [mean_sub,divmean,mean_sum]
  simp_rw [mean_mul,eq] at avg
  rw [slack_eq hd cross]
  exact avg
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
section
variable {α ι : Type*} [DecidableEq α]
private theorem Internal.reverse {P Q L R : Finset α} {x y : α}
    (h : Internal P Q x y L R) :
    block L y x ⊆ P ∧ block R x y ⊆ Q := by
  obtain ⟨hx,hy,f,e⟩ := h
  obtain ⟨left,right⟩ := f.internal e
  constructor
  · intro a ha
    rcases mem_block_iff.mp ha with rfl | ⟨neq,h⟩
    · exact hx
    · exact ((mem_block_iff.mp (left h)).resolve_left neq).2
  · intro a ha
    rcases mem_block_iff.mp ha with rfl | ⟨neq,h⟩
    · exact hy
    · exact ((mem_block_iff.mp (right h)).resolve_left neq).2
private theorem sum_change {S T : Finset α} {f : α → ℚ}
    (h : ∀ a, f a ≠ 0 → a ∈ S ∧ a ∈ T) :
    ∑ a ∈ S, f a = ∑ a ∈ T, f a := by
  have l : ∑ a ∈ S ∩ T, f a = ∑ a ∈ S, f a := by
    exact sum_subset inter_subset_left (fun a _ no =>
      Classical.byContradiction fun ne => no (mem_inter.mpr (h a ne)))
  have r : ∑ a ∈ S ∩ T, f a = ∑ a ∈ T, f a := by
    exact sum_subset inter_subset_right (fun a _ no =>
      Classical.byContradiction fun ne => no (mem_inter.mpr (h a ne)))
  exact l.symm.trans r
private theorem lost_sum_eq (s t : Finset ι) (P Q : ι → Finset α) :
    ∑ i ∈ t, lost s P Q i =
      ∑ j ∈ s, ∑ x ∈ Q j, ∑ y ∈ P j, ∑ i ∈ t, ind (Internal (P i) (Q i) x y (P j) (Q j)) := by
  let g (i j : ι) (x y : α) := ind (Internal (P i) (Q i) x y (P j) (Q j))
  have changeXY (i j : ι) :
      ∑ x ∈ P i, ∑ y ∈ Q i, g i j x y = ∑ x ∈ Q j, ∑ y ∈ P j, g i j x y := by
    calc
      _ = ∑ x ∈ Q j, ∑ y ∈ Q i, g i j x y := by
        apply sum_change
        intro x hx
        by_contra bad
        apply hx
        apply sum_eq_zero
        intro y _
        exact ind_false (fun h => bad ⟨h.1,h.2.2.1.pinR⟩)
      _ = _ := by
        apply sum_congr rfl
        intro x _
        apply sum_change
        intro y hy
        by_contra bad
        exact hy (ind_false (fun h => bad ⟨h.2.1,h.2.2.1.pinL⟩))
  have one (i : ι) : lost s P Q i = ∑ j ∈ s, ∑ x ∈ Q j, ∑ y ∈ P j, g i j x y := by
    unfold lost
    simp_rw [sum_comm (s:=Q i) (t:=s)]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => changeXY i j
  simp_rw [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  exact sum_comm
end
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private theorem Fixed.internal_lt (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) {x y : ZMod N}
    (inte : Internal (P i) (Q i) x y (P j) (Q j)) :
    (P j).card < (P i).card := by
  obtain ⟨hx,hy,f,e⟩ := inte
  by_contra no
  have l := le_of_not_gt no
  have r : (Q i).card ≤ (Q j).card := by rwa [← bal i hi,← bal j hj]
  have eq := f.exact_of_size (h.disj i hi) hx hy e l r
  apply board.no_exact_swap (h.pos _ hi) (h.neg _ hi) (h.disj _ hi) hx hy
  rw [← eq.1, ← eq.2, h.shift i hi,h.shift j hj]
private theorem Fixed.lost_three (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (large : ∀ i ∈ s, 3 ≤ (P i).card)
    {i : ι} (hi : i ∈ s) (rank : (P i).card = 3) : lost s P Q i = 0 := by
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y _
  apply sum_eq_zero
  intro j hj
  exact ind_false (fun u => (h.internal_lt board bal hi hj u).not_ge
    (rank.le.trans (large _ hj)))
private theorem Fixed.internal_count (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (sub : t ⊆ s) (rank : ∀ i ∈ t, (P i).card = 4)
    {j : ι} (hj : j ∈ s) (three : (P j).card = 3)
    {x y : ZMod N} (hx : x ∈ Q j) (hy : y ∈ P j) :
    ∑ i ∈ t, ind (Internal (P i) (Q i) x y (P j) (Q j)) ≤ 1 := by
  classical
  let K := t.filter (fun i => Internal (P i) (Q i) x y (P j) (Q j))
  have kt : K ⊆ t := filter_subset _ _
  have ks := kt.trans sub
  have both (i : ι) (hi : i ∈ K) := Internal.reverse (mem_filter.mp hi).2
  have low (i : ι) (hi : i ∈ K) := (both i hi).1
  have high (i : ι) (hi : i ∈ K) := (both i hi).2
  have reduced := (h.mono ks).strip low high
  rw [sum_ind_eq]
  norm_cast
  apply reduced.singleton_bound board
  · intro i hi
    rw [card_sdiff_of_subset (low i hi),rank i (kt hi),block_card (h.disj j hj) hy hx,three]
  · intro i hi
    rw [card_sdiff_of_subset (high i hi),← bal i (ks hi),rank i (kt hi),
        block_card (h.disj j hj).symm hx hy, ← bal j hj,three]
private theorem Fixed.lost_four (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (large : ∀ i ∈ s, 3 ≤ (P i).card)
    (sub : t ⊆ s) (rank : ∀ i ∈ t, (P i).card = 4) :
    ∑ i ∈ t, lost s P Q i ≤ ((s.filter (fun j => (P j).card = 3)).card : ℚ) * 9 := by
  rw [lost_sum_eq, ← sum_ind_eq,sum_mul]
  apply sum_le_sum
  intro j hj
  by_cases three : (P j).card = 3
  · rw [ind_true three,one_mul]
    have m := sum_le_sum (s:=Q j) (fun x hx =>
      sum_le_sum (s:=P j) (fun y hy => h.internal_count board bal sub rank hj three hx hy))
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← bal j hj,three] at m
    norm_num at m
    exact m
  · rw [ind_false three,zero_mul]
    apply le_of_eq
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    apply sum_eq_zero
    intro i hi
    apply ind_false
    intro u
    have := h.internal_lt board bal (sub hi) hj u
    have := rank i hi
    have := large j hj
    omega
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
private def rankRows {ι α : Type*} (s : Finset ι) (P : ι → Finset α) (k : ℕ) :=
  s.filter (fun i => (P i).card = k)
variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private theorem mass_relaxed {α : Type*} (s : Finset ι) (P Q : ι → Finset α)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (large : ∀ i ∈ s, 3 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
    2555/9792 * (1 - slack s P Q) +
      (1/64 - (2555/9792)/20) * (rankRows s P 3).card +
      (1/256 - (2555/9792)/70) * (rankRows s P 4).card := by
  unfold slack rankRows
  rw [sub_sub_cancel,← sum_ind_eq,← sum_ind_eq,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← bal i hi]
  by_cases three : (P i).card = 3
  · rw [three]
    norm_num [mass,cost,Nat.choose]
  by_cases four : (P i).card = 4
  · rw [four]
    norm_num [mass,cost,Nat.choose]
  rw [ind_false three,ind_false four,mul_zero,mul_zero,add_zero,add_zero,← ratio_mul_cost]
  have := large _ hi
  exact mul_le_mul_of_nonneg_right
    ((ratio_ten (show 10 ≤ (P i).card + (P i).card by omega)).trans (by norm_num)) (cost_pos _ _).le
set_option maxHeartbeats 800000 in
private theorem Fixed.balanced_large (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (large : ∀ i ∈ s, 3 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 2555/9792 := by
  classical
  let L := rankRows s P 3
  let H := rankRows s P 4
  let T := L ∪ H
  let w (i : ι) : ℚ := if (P i).card = 3 then 1 else 210/949
  have ls : L ⊆ s := filter_subset _ _
  have hs : H ⊆ s := filter_subset _ _
  have sub : T ⊆ s := union_subset ls hs
  have three (i : ι) (hi : i ∈ L) := (mem_filter.mp hi).2
  have four (i : ι) (hi : i ∈ H) := (mem_filter.mp hi).2
  have disjoint : Disjoint L H := disjoint_left.mpr fun i hi hj =>
    (by have := three i hi; have := four i hj; omega)
  have size (i : ι) (hi : i ∈ T) : (P i).card ≤ 4 ∧ (Q i).card ≤ 4 := by
    rw [← bal _ (sub hi)]
    rcases mem_union.mp hi with a | b
    · rw [three i a]; omega
    · rw [four i b]; omega
  have cross := h.crossing_of_balanced board.valid bal
  have upper := retained_upper h.disj cross sub w (by
    intro i hi
    unfold w
    split <;> norm_num)
  have lower3 (i : ι) (hi : i ∈ L) :
      1/20 * (23/56) ≤ w i * retained s T P Q i := by
    have r := three i hi
    have le := retained_lower h.disj cross sub size (ls hi) r
      ((bal i (ls hi)).symm.trans r) (Or.inl rfl)
    rw [h.lost_three board bal large (ls hi) r] at le
    unfold w
    rw [if_pos r,one_mul]
    norm_num [cost,saving,Nat.choose] at le ⊢
    exact le
  have lower4 (i : ι) (hi : i ∈ H) :
      (210/949) * (1/70 * (13/30)) -
        ((210/949) * (1/70 / (4*4) * (13/30))) * lost s P Q i ≤ w i * retained s T P Q i := by
    have r := four i hi
    have le := retained_lower h.disj cross sub size (hs hi) r
      ((bal i (hs hi)).symm.trans r) (Or.inr rfl)
    have m := mul_le_mul_of_nonneg_left le (show (0:ℚ) ≤ 210/949 by norm_num)
    unfold w
    rw [if_neg (by omega)]
    rw [mul_sub,← mul_assoc] at m
    norm_num [cost,saving,Nat.choose] at m ⊢
    linarith only [m]
  have low := sum_le_sum lower3
  have high := sum_le_sum lower4
  rw [sum_const,nsmul_eq_mul] at low
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at high
  have internal := h.lost_four board bal large hs four
  have rest := mass_relaxed s P Q bal large
  rw [show T = L ∪ H from rfl,sum_union disjoint] at upper
  change _ ≤ (L.card:ℚ)*9 at internal
  change _ ≤ 2555/9792 * (1 - slack s P Q) +
    (1/64 - (2555/9792)/20) * L.card + (1/256 - (2555/9792)/70) * H.card at rest
  linarith only [low,high,upper,internal,rest]
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α]
private def trim (C : Finset α) (P : ι → Finset α) (i : ι) := P i \ C
private abbrev Matches (C T P Q : Finset α) : Prop := P ∩ C ⊆ T ∧ Disjoint Q T
private def chosen (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) : Finset ι :=
  s.filter (fun i => Matches C T (P i) (Q i))
private def total (s : Finset ι) (P Q : ι → Finset α) : ℚ := ∑ i ∈ s, mass (P i).card (Q i).card
private def localMass (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) : ℚ :=
  total (chosen s P Q C T) (trim C P) (trim C Q)
variable {s t : Finset ι} {P Q : ι → Finset α} {C T D : Finset α} {i : ι}
private theorem mem_chosen : i ∈ chosen s P Q C T ↔ i ∈ s ∧ Matches C T (P i) (Q i) :=
  mem_filter
private theorem chosen_subset : chosen s P Q C T ⊆ s := filter_subset _ _
private theorem Matches.negative {L R : Finset α} (h : Matches C T L R) : R ∩ C ⊆ C \ T := by
  intro x hx
  obtain ⟨hr,hc⟩ := mem_inter.mp hx
  exact mem_sdiff.mpr ⟨hc,disjoint_left.mp h.2 hr⟩
private theorem Matches.symm {L R : Finset α} (h : Matches C T L R) :
    Matches C (C \ T) R L := by
  refine ⟨h.negative,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hy
  exact hn (h.1 (mem_inter.mpr ⟨hx,hc⟩))
private theorem chosen_symm (s : Finset ι) (P Q : ι → Finset α) (ht : T ⊆ C) :
    chosen s Q P C (C \ T) = chosen s P Q C T := by
  ext i
  rw [mem_chosen,mem_chosen]
  refine and_congr_right (fun _ => ⟨?_,fun h => h.symm⟩)
  intro h
  have eq : C \ (C \ T) = T := by
    ext x
    simp only [mem_sdiff]
    specialize @ht x
    tauto
  simpa only [eq] using h.symm
omit [DecidableEq α] in
private theorem total_symm (s : Finset ι) (P Q : ι → Finset α) : total s Q P = total s P Q :=
  sum_congr rfl fun _ _ => mass_comm _ _
private theorem localMass_symm (s : Finset ι) (P Q : ι → Finset α) (ht : T ⊆ C) :
    localMass s Q P C (C \ T) = localMass s P Q C T := by
  rw [localMass,chosen_symm _ _ _ ht,total_symm]
  rfl
private theorem trim_disjoint {i : ι} (h : Disjoint (P i) (Q i)) (C : Finset α) :
    Disjoint (trim C P i) (trim C Q i) := h.mono sdiff_subset sdiff_subset
private theorem Crossing.chosen (h : Crossing s P Q) (C T : Finset α) :
    Crossing (SignedRows.chosen s P Q C T) (trim C P) (trim C Q) := by
  apply (h.mono chosen_subset).strip
  intro i hi j hj x hpi hqj hc
  exact disjoint_left.mp (mem_chosen.mp hj).2.2 hqj
    ((mem_chosen.mp hi).2.1 (mem_inter.mpr ⟨hpi,hc⟩))
private theorem match_count {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
    (C.powerset.filter (fun T => Matches C T L R)).card = 2^(C \ (L ∪ R)).card := by
  rw [← card_powerset]
  apply card_bij' (fun T _ => T \ L) (fun W _ => W ∪ (L ∩ C))
  · intro T ht
    obtain ⟨sub,_,dis⟩ := mem_filter.mp ht
    rw [mem_powerset]
    intro x h
    obtain ⟨mem,no⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_powerset.mp sub mem,fun e =>
      disjoint_right.mp dis mem ((mem_union.mp e).resolve_left no)⟩
  · intro W hw
    have ws := mem_powerset.mp hw
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (ws.trans sdiff_subset) inter_subset_right),
      subset_union_right,disjoint_left.mpr ?_⟩
    intro x hr hx
    rcases mem_union.mp hx with h | h
    · exact (mem_sdiff.mp (ws h)).2 (mem_union_right _ hr)
    · exact disjoint_right.mp d hr (mem_inter.mp h).1
  · intro T ht
    obtain ⟨sub,pos,_⟩ := mem_filter.mp ht
    ext x
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact (mem_sdiff.mp h).1
      · exact pos h
    · intro h
      by_cases hl : x ∈ L
      · exact mem_union_right _ (mem_inter.mpr ⟨hl,mem_powerset.mp sub h⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hl⟩)
  · intro W hw
    ext x
    constructor
    · intro h
      obtain ⟨hu,hl⟩ := mem_sdiff.mp h
      exact (mem_union.mp hu).resolve_right (fun a => hl (mem_inter.mp a).1)
    · intro h
      exact mem_sdiff.mpr ⟨mem_union_left _ h,fun a =>
        (mem_sdiff.mp (mem_powerset.mp hw h)).2 (mem_union_left _ a)⟩
private theorem match_mass {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
    (2:ℚ)^(C \ (L ∪ R)).card * mass (L \ C).card (R \ C).card =
      2^C.card * mass L.card R.card := by
  have eq : (C \ (L ∪ R)).card + (L.card + R.card) =
      C.card + ((L \ C).card + (R \ C).card) := by
    have e := card_sdiff_add_card_inter C (L ∪ R)
    rw [inter_union_distrib_left,card_union_of_disjoint
      (d.mono inter_subset_right inter_subset_right),inter_comm C L,inter_comm C R] at e
    have := card_sdiff_add_card_inter L C
    have := card_sdiff_add_card_inter R C
    omega
  unfold mass
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add,eq]
private theorem cube_split (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (C : Finset α) :
    ∑ T ∈ C.powerset, localMass s P Q C T = 2^C.card * total s P Q := by
  unfold localMass total chosen trim
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul,match_count (hd i hi),Nat.cast_pow,Nat.cast_ofNat]
  exact match_mass (hd i hi) C
private theorem localMass_nonneg (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) :
    0 ≤ localMass s P Q C T := sum_nonneg fun _ _ => (mass_pos _ _).le
private theorem localMass_zero (h : ∀ i ∈ s, ¬ Matches C T (P i) (Q i)) :
    localMass s P Q C T = 0 := by
  have empty : chosen s P Q C T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact h i (mem_chosen.mp hi).1 (mem_chosen.mp hi).2
  simp [localMass,empty,total]
section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {U V : ι → Finset (ZMod N)} {z : ZMod N}
private theorem Fixed.trim_of_common (h : Fixed A s U V z) {X Y C : Finset (ZMod N)}
    (hx : ∀ i ∈ s, U i ∩ C = X) (hy : ∀ i ∈ s, V i ∩ C = Y) :
    Fixed A s (trim C U) (trim C V) (z - disp X Y) := by
  have strip := h.strip (X:=X) (Y:=Y)
    (fun i hi => by rw [← hx i hi]; exact inter_subset_left)
    (fun i hi => by rw [← hy i hi]; exact inter_subset_left)
  have a (i : ι) (hi : i ∈ s) : trim C U i = U i \ X := by
    rw [trim,← hx i hi,sdiff_inter_self_left]
  have b (i : ι) (hi : i ∈ s) : trim C V i = V i \ Y := by
    rw [trim,← hy i hi,sdiff_inter_self_left]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [a i hi]; exact strip.pos i hi
  · intro i hi
    rw [b i hi]; exact strip.neg i hi
  · intro i hi
    rw [a i hi,b i hi]; exact strip.disj i hi
  · intro i hi j hj p q
    rw [a i hi,a j hj] at p
    rw [b i hi,b j hj] at q
    exact strip.inj i hi j hj p q
  · intro i hi
    rw [a i hi,b i hi]; exact strip.shift i hi
private theorem Rows.trim_of_crossing (h : Rows A s U V) {C : Finset (ZMod N)}
    (hc : Crossing s (trim C U) (trim C V)) :
    Rows A s (trim C U) (trim C V) where
  pos i hi := sdiff_subset.trans (h.pos _ hi)
  neg i hi := sdiff_subset.trans (h.neg _ hi)
  disj i hi := trim_disjoint (h.disj _ hi) _
  inj i hi j hj p _ := by
    by_contra no
    obtain ⟨x,hx,hy⟩ := hc i hi j hj no
    rw [p] at hx
    exact disjoint_left.mp (trim_disjoint (h.disj _ hj) _) hx hy
end
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} {s : Finset ι} {P Q : ι → Finset α} {i j : ι}
private theorem Crossing.singleton (h : Crossing s P Q) (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) {x : α} (eq : Q j = {x}) : x ∈ P i := by
  obtain ⟨y,hy,hx⟩ := h i hi j hj ne
  exact (show y = x by simpa [eq] using hx) ▸ hy
private theorem Crossing.alone (h : Crossing s P Q) (hi : i ∈ s) (empty : P i = ∅) :
    s = {i} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨hi,?_⟩
  intro j hj
  by_contra no
  obtain ⟨x,hx,_⟩ := h i hi j hj (Ne.symm no)
  simp [empty] at hx
private theorem Crossing.pin [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Crossing s (fun i => P i \ X) (fun i => Q i \ Y) := by
  intro i hi j hj ne
  obtain ⟨x,a,b⟩ := h i hi j hj ne
  exact ⟨x,mem_sdiff.mpr ⟨a,fun e => disjoint_right.mp (hd j hj) b (hx j hj e)⟩,
    mem_sdiff.mpr ⟨b,fun e => disjoint_left.mp (hd i hi) a (hy i hi e)⟩⟩
private theorem Crossing.pin_pos (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) [DecidableEq α] :
    Crossing s (fun i => P i \ X) Q := by
  simpa using h.pin hd hx (Y:=∅) (fun _ _ => empty_subset _)
private theorem Crossing.forced (h : Crossing s P Q)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (one : (Q j).card = 1) : Q j ⊆ P i := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  rw [hx,singleton_subset_iff]
  exact h.singleton hi hj ne hx
private theorem Crossing.le_default [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) : total s P Q ≤ 1 := by
  apply mass_bound hd h (by norm_num)
  intro i hi
  by_cases pos : 1 ≤ (P i).card + (Q i).card
  · exact (ratio_one pos).trans (by norm_num)
  have a : (P i).card = 0 := by omega
  have b : (Q i).card = 0 := by omega
  simp [ratio,a,b]
private theorem Crossing.support_one [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 1 ≤ (P i).card + (Q i).card) : total s P Q ≤ 1/2 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_one (big i hi))
private theorem Crossing.support_three [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 3 ≤ (P i).card + (Q i).card) : total s P Q ≤ 3/8 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_three (big i hi))
private def Opposite (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ (P i).card = 1 ∧ (Q i).card = 1 ∧ P j = Q i ∧ Q j = P i
private theorem Crossing.support_two [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 2 ≤ (P i).card + (Q i).card)
    (no : ¬ Opposite s P Q) : total s P Q ≤ 3/8 := by
  classical
  by_cases small : ∃ i ∈ s, (P i).card = 1 ∧ (Q i).card = 1
  · obtain ⟨i,hi,p,q⟩ := small
    have sub := erase_subset i s
    have x (j : ι) (hj : j ∈ s.erase i) : Q i ⊆ P j :=
      h.forced (sub hj) hi (mem_erase.mp hj).1 q
    have y (j : ι) (hj : j ∈ s.erase i) : P i ⊆ Q j :=
      h.symm.forced (sub hj) hi (mem_erase.mp hj).1 p
    have pinned := (h.mono sub).pin (fun j hj => hd j (sub hj)) x y
    have bound := pinned.support_one
      (fun j hj => (hd j (sub hj)).mono sdiff_subset sdiff_subset) (by
        intro j hj
        rw [card_sdiff_of_subset (x j hj),card_sdiff_of_subset (y j hj),p,q]
        have := card_le_card (x j hj)
        have := card_le_card (y j hj)
        by_contra low
        exact no ⟨i,hi,j,sub hj,(mem_erase.mp hj).1.symm,p,q,
          (eq_of_subset_of_card_le (x j hj) (by omega)).symm,
          (eq_of_subset_of_card_le (y j hj) (by omega)).symm⟩)
    unfold total at *
    rw [← add_sum_erase s _ hi,sum_mass_strip x y,p,q,show mass 1 1 = 1/4 by norm_num [mass]]
    linarith
  · apply mass_bound hd h (by norm_num)
    exact fun i hi => ratio_two_except (big i hi) (fun a => small ⟨i,hi,a⟩)
private theorem no_opposite_of_unique (unique : ∀ i ∈ s, ∀ j ∈ s,
    (P i).card = 1 → (Q i).card = 1 → (P j).card = 1 → (Q j).card = 1 → i = j) :
    ¬ Opposite s P Q := by
  rintro ⟨i,hi,j,hj,ne,p,q,a,b⟩
  exact ne (unique i hi j hj p q (a ▸ q) (b ▸ p))
end
end Research.Modulus.SignedRows
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
private abbrev Tags := ℕ → ℕ → Prop
variable {tags : Tags} {i : Inventory M} {m k : ℕ} {T : Finset (ZMod M)}
private def family (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) : Finset (Inventory M) :=
  ((exterior A g).powerset ×ˢ (exterior A g).powerset).filter fun i =>
    Disjoint i.1 i.2 ∧ ∃ m k, tags m k ∧ Rule A g m k i.1 i.2
private lemma mem_family :
    i ∈ family A g tags ↔ Disjoint i.1 i.2 ∧ ∃ m k, tags m k ∧ Rule A g m k i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨_,m,k,_,r⟩ := h
  exact mem_product.mpr ⟨mem_powerset.mpr r.src,mem_powerset.mpr r.dst⟩
private lemma Rule.member (r : Rule A g m k S T) (type : tags m k) :
    (S\T,T\S) ∈ family A g tags := by
  refine mem_family.mpr ⟨?_,m,k,type,r.reduce⟩
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
private lemma family_rows (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) :
    Rows (exterior A g) (family A g tags) Prod.fst Prod.snd where
  pos i hi := by obtain ⟨_,m,k,_,r⟩ := mem_family.mp hi; exact r.src
  neg i hi := by obtain ⟨_,m,k,_,r⟩ := mem_family.mp hi; exact r.dst
  disj _ hi := (mem_family.mp hi).1
  inj _ _ _ _ p q := Prod.ext p q
private lemma rows_A (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) :
    Rows A (family A g tags) Prod.fst Prod.snd where
  pos _ hi := ((family_rows A g tags).pos _ hi).trans (ext_sub A g)
  neg _ hi := ((family_rows A g tags).neg _ hi).trans (ext_sub A g)
  disj := (family_rows A g tags).disj
  inj _ _ _ _ p q := Prod.ext p q
private lemma family_cross (h : Anchor A g) (hv : Valid A)
    (close : ∀ m k n l, tags m k → tags n l → m ≤ n + 1 ∧ l ≤ k + 1) :
    Crossing (family A g tags) Prod.fst Prod.snd := by
  intro i hi j hj ne
  obtain ⟨di,m,k,ti,r⟩ := mem_family.mp hi
  obtain ⟨dj,n,l,tj,t⟩ := mem_family.mp hj
  obtain ⟨up,dn⟩ := close m k n l ti tj
  exact r.cross h hv t di dj up dn (fun a b => ne (Prod.ext a b))
private lemma family_strip [NeZero M] (h : Anchor A g) (hv : Valid A)
    (close : ∀ m k n l, tags m k → tags n l → m ≤ n + 1 ∧ l ≤ k + 1)
    (forced : ∀ i ∈ family A g tags, K ⊆ i.1 ∧ 1 ≤ (i.1\K).card + i.2.card) :
    measure (family A g tags) (unitWt M) ≤ mass K.card 0 * (1/2) := by
  have hc := family_cross h hv close
  have hd := (family_rows A g tags).disj
  have hx (i : Inventory M) (hi : i ∈ family A g tags) := (forced i hi).1
  have hy (i : Inventory M) (_ : i ∈ family A g tags) := empty_subset i.2
  rw [measure_unit,sum_mass_strip (U:=Prod.fst) (V:=Prod.snd) hx hy,card_empty]
  apply mul_le_mul_of_nonneg_left _ (mass_pos _ _).le
  simp only [sdiff_empty]
  exact (hc.pin_pos hd hx).support_one
    (fun i hi => (hd i hi).mono_left sdiff_subset) (fun i hi => (forced i hi).2)
private def band (m k : ℕ) : Tags := fun a b => a = m ∧ b = k
private lemma mem_band :
    i ∈ family A g (band m k) ↔ Disjoint i.1 i.2 ∧ Rule A g m k i.1 i.2 := by
  rw [mem_family]
  unfold band
  simp
end
end FormalCenters
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
private def Budget (A : Finset (ZMod M)) (g : ZMod M) (f : Equiv.Perm (Mask (exterior A g)))
    (tags : Tags) (q : ℚ) : Prop :=
  ∃ F : Mask (exterior A g) → ℚ,
    (∀ S, 0 ≤ F S) ∧ (∑ S, F S) ≤ q * 2^(exterior A g).card ∧
    ∀ S m k, Rule A g m k S.val (f S).val → 2 ≤ m → 2 ≤ k → m ≤ 4 → tags m k →
      5 - (m:ℚ) ≤ F S
private def lowTag : Tags := fun m k => 2*m ≤ 3+k
private def highTag : Tags := fun m k => 3+k < 2*m
private def negTag : Tags := fun m k => m = 4 ∧ 5 ≤ k ∧ k ≤ 6
private lemma budget_six (h : Anchor A g) (hv : Valid A) (six : LowOutputs A g)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  obtain ⟨K,incl,out,size⟩ := six
  refine ⟨fun S => toll K (exterior A g\S.val) + toll K (f S).val,
    fun _ => add_nonneg (toll_nonneg ..) (toll_nonneg ..),?_,?_⟩
  · rw [endpoints_toll incl size f]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  intro S m k r pos _ _ low
  have b := r.low_six h hv pos low incl out
  have take : K ∩ (exterior A g\S.val) = K\S.val := by
    ext x
    rw [mem_inter,mem_sdiff,mem_sdiff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,incl a.1,a.2⟩⟩
  have p := toll_lower K (exterior A g\S.val)
  rw [take] at p
  have q := toll_lower K (f S).val
  have b' : ((K\S.val).card : ℚ) + (K∩(f S).val).card + 2 ≤ m := by
    exact_mod_cast (show (K\S.val).card + (K∩(f S).val).card + 2 ≤ m by omega)
  linarith
variable [NeZero M] {z : ZMod M}
private lemma Three.bound_two (t : Three A g y z) (h : Anchor A g) (hv : Valid A) :
    measure (family A g negTag) (unitWt M) ≤ 1/8 := by
  have b := family_strip (tags:=negTag) (K:=tips y z) h hv
    (by unfold negTag; intros; omega) (by
      intro i hi
      obtain ⟨_,m,k,⟨rfl,lo,hi⟩,r⟩ := mem_family.mp hi
      exact t.strip_two h hv r lo hi)
  rw [t.branches.tip_card] at b
  norm_num [mass] at b
  exact b
private lemma Three.bound_four (t : Three A g y z) (h : Anchor A g) (hv : Valid A) :
    measure (family A g (band 4 7)) (unitWt M) ≤ 1/32 := by
  have b := family_strip (tags:=band 4 7) (K:=otherFour y z) h hv
    (by unfold band; intros; omega) (fun _ hi => t.strip_four h hv (mem_band.mp hi).2)
  rw [t.branches.four] at b
  norm_num [mass] at b
  exact b
private lemma budget_three (h : Anchor A g) (hv : Valid A) (t : Three A g y z)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  refine ⟨fun S => cover (family A g negTag) (unitWt M) S.val +
    cover (family A g (band 4 7)) (unitWt M) S.val,
    fun _ => add_nonneg (cover_nonneg _ _ unitWt_pos) (cover_nonneg _ _ unitWt_pos),?_,?_⟩
  · rw [sum_add_distrib,sum_cover (family_rows ..),sum_cover (family_rows ..),← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith [t.bound_two h hv,t.bound_four h hv]) (by positivity)
  intro S m k r pos big short low
  have dj : Disjoint (S.val\(f S).val) ((f S).val\S.val) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  obtain ⟨rfl,lo,hi⟩ := t.restrict h hv r.reduce dj pos big short low
  norm_num
  by_cases eq : k = 7
  · exact le_add_of_nonneg_of_le (cover_nonneg _ _ unitWt_pos)
      (cover_rule unitWt_pos (r.member (tags:=band 4 7) ⟨rfl,eq⟩))
  · exact le_add_of_le_of_nonneg
      (cover_rule unitWt_pos (r.member (tags:=negTag) ⟨rfl,lo,by omega⟩))
      (cover_nonneg _ _ unitWt_pos)
private lemma budget_low (h : Anchor A g) (hv : Valid A)
    (data : LowOutputs A g ∨ ∃ y z, Three A g y z)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  rcases data with six | ⟨y,z,t⟩
  · exact budget_six h hv six f
  · exact budget_three h hv t f
end
end FormalCenters
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
private def SixBound (A : Finset (ZMod M)) : Prop := ∀ c, (domain A c).card ≤ 6
private lemma both_helpers (hv : Research.Modulus.Valid A)
    (hu : (helpers A b a).Nonempty) (hv' : (helpers A a b).Nonempty) :
    (helpers A b a).card = 1 ∧ (helpers A a b).card = 1 := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv'
  have ex : helpers A b a = {x} := by
    refine Subset.antisymm (fun _ hz => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hx)
    exact (shared_helper hv hz hy).trans (shared_helper hv hx hy).symm
  have ey : helpers A a b = {y} := by
    refine Subset.antisymm (fun _ hz => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hy)
    exact (shared_helper hv hx hz).symm.trans (shared_helper hv hx hy)
  simp [ex,ey]
private lemma tag_abs (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    (helpTag A b a).natAbs = helpCount A b a := by
  unfold helpTag
  split_ifs with h
  · obtain ⟨k,l⟩ := both_helpers hv h.1 h.2
    rw [helpCount,k,l]
    rfl
  · rfl
private lemma tag_good (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    helpTag A b a = (helpCount A b a : ℤ) := by
  rcases proper_one_sided hv h with he | he <;> simp [helpTag,he]
private lemma tag_positive {j : ℤ} (hj : helpTag A b a = j) (pos : 1 ≤ j) :
    ((helpers A b a).card = j.toNat ∧ helpers A a b = ∅) ∨
    ((helpers A a b).card = j.toNat ∧ helpers A b a = ∅) := by
  unfold helpTag at hj
  split_ifs at hj with h
  · omega
  push Not at h
  unfold helpCount at hj
  by_cases u : (helpers A b a).Nonempty
  · have g := h u
    rw [g,card_empty] at hj
    exact .inl ⟨by omega,g⟩
  · have g := not_nonempty_iff_eq_empty.mp u
    rw [g,card_empty] at hj
    exact .inr ⟨by omega,g⟩
private lemma tag_unmatched (board : Board A) (six : SixBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b) :
    helpTag A b a = -2 ∨ (0 ≤ helpTag A b a ∧ helpTag A b a ≤ 5) := by
  by_cases neg : (helpers A b a).Nonempty ∧ (helpers A a b).Nonempty
  · left; simp [helpTag,neg]
  right
  have ab := (mem_erase.mp ha).1
  have ha' := (mem_erase.mp ha).2
  have g := (helper_size board hb ha).trans (six _)
  have f := (helper_size board ha' (mem_erase.mpr ⟨ab.symm,hb⟩)).trans (six _)
  rw [helpTag,if_neg neg,helpCount]
  by_cases h : (helpers A b a).Nonempty
  · have e := not_nonempty_iff_eq_empty.mp (fun h' => neg ⟨h,h'⟩)
    rw [e,card_empty]; omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]; omega
private lemma tag_matched (hv : Research.Modulus.Valid A) (m : matched A b a) :
    0 ≤ helpTag A b a ∧ helpTag A b a ≤ 1 := by
  obtain ⟨u,v,h⟩ := m
  have g := card_le_card (helper_forced hv h)
  have f := card_le_card (helper_forced hv h.symm)
  simp only [card_singleton] at g f
  rw [tag_good hv h,helpCount]
  rcases proper_one_sided hv h with he | he <;> rw [he,card_empty] <;> omega
private lemma type_one_orientation (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (m : matchType A b a = 1) :
    (∃ u, FullRow A b a {u} {a} ∧ u ≠ b) ∨
    (∃ u, FullRow A a b {u} {b} ∧ u ≠ a) := by
  obtain ⟨⟨P,Q⟩,hp⟩ := full_if_matchType hv hb ha (t:=1) m
  obtain ⟨h,t,k⟩ := mem_fullAt.mp hp
  change FullRow A b a P Q at h
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show P.card = 1 from k)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (h.balanced.symm.trans k)
  change rowType b a {u} {v} = 1 at t
  by_cases bu : b = u
  · subst u
    exact .inr ⟨v,h.symm, by intro e; subst v; simp [rowType] at t⟩
  have va : v = a := by
    by_contra vne
    simp [rowType, bu,Ne.symm vne] at t
  subst v
  exact .inl ⟨u,h,Ne.symm bu⟩
private lemma type_one_follow {x : ZMod M} (h : FullRow A b a {x} {a}) :
    step (center b a) a = x := by
  have e : b+b+x = a+a+a := by simpa using h.eq
  unfold step center
  linear_combination - e
private lemma tag_one_oriented (board : Board A) (six : SixBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b)
    (h : FullRow A b a {u} {a}) (ne : u ≠ b) :
    0 ≤ helpTag A b a ∧ helpTag A b a ≤ 4 := by
  have f := type_one_follow h
  have ha' := (mem_erase.mp ha).2
  have follow : a ∈ domain A (center b a) :=
    mem_domain.mpr ⟨ha', f.symm ▸ h.pos (mem_singleton_self u)⟩
  have g := (helper_followed board hb ha follow).trans (six _)
  have rev := full_forces board.valid h.symm (by simpa using ne.symm)
  by_cases h' : (helpers A a b).Nonempty
  · obtain ⟨x,hx⟩ := h'
    have hx' := mem_singleton.mp (rev hx)
    subst x
    have e : helpers A b a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain rfl := shared_helper board.valid hy hx
      rw [helper_image board hb ha] at hy
      obtain ⟨c,hc,ey⟩ := mem_image.mp hy
      have hh := mem_otherInputs.mp hc
      exact hh.1 (step_inj board hh.2.2.1 ha' (ey.trans f.symm))
    have r := card_le_card rev
    simp only [card_singleton] at r
    simp [helpTag,e,helpCount]
    omega
  · simp [helpTag,not_nonempty_iff_eq_empty.mp h',helpCount]
    omega
private lemma tag_type_one (board : Board A) (six : SixBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b) (m : matchType A b a = 1) :
    0 ≤ helpTag A b a ∧ helpTag A b a ≤ 4 := by
  obtain ⟨ab,ha'⟩ := mem_erase.mp ha
  rcases type_one_orientation board.valid hb ha' m with ⟨u,h,ne⟩ | ⟨u,h,ne⟩
  · exact tag_one_oriented board six hb ha h ne
  · rw [helpTag_swap]
    exact tag_one_oriented board six ha' (mem_erase.mpr ⟨ab.symm,hb⟩) h ne
private lemma type_two_eq (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (m : matchType A b a = 2) : b+b+b = a+a+a := by
  obtain ⟨⟨P,Q⟩,hp⟩ := full_if_matchType hv hb ha (t:=2) m
  obtain ⟨h,t,k⟩ := mem_fullAt.mp hp
  change FullRow A b a P Q at h
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show P.card = 1 from k)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (h.balanced.symm.trans k)
  change rowType b a {u} {v} = 2 at t
  have bu : b = u := by by_contra e; simp [rowType,e] at t; split_ifs at t; omega
  have av : a = v := by by_contra e; simp [rowType,e] at t; split_ifs at t; omega
  subst u v
  simpa using h.eq
private lemma type_two_flip (hb : b ∈ A) (e : b+b+b = a+a+a) (h : u ∈ helpers A b a) :
    u ∈ helpers A a b := by
  obtain ⟨c,hc,g⟩ := helper_iff.mp h
  obtain ⟨hu,_,ub,uc,ab,ac,ua⟩ := single_data g
  obtain ⟨cb,hc⟩ := mem_erase.mp hc
  exact helper_iff.mpr ⟨c,mem_erase.mpr ⟨ac.symm,hc⟩,
    properRow_single hu hb ua uc ab.symm cb.symm ub (by linear_combination single_eq g - e)⟩
private lemma tag_type_two (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (m : matchType A b a = 2) : helpTag A b a = -2 ∨ helpTag A b a = 0 := by
  have eq := type_two_eq hv hb ha m
  have same : helpers A b a = helpers A a b :=
    Subset.antisymm (fun _ hx => type_two_flip hb eq hx) (fun _ hx => type_two_flip ha eq.symm hx)
  by_cases h : (helpers A a b).Nonempty
  · simp [helpTag,same,h]
  · simp [helpTag,helpCount,same,not_nonempty_iff_eq_empty.mp h]
private lemma match_cases (A : Finset (ZMod M)) (b a : ZMod M) :
    matchType A b a = -1 ∨ matchType A b a = 0 ∨ matchType A b a = 1 ∨ matchType A b a = 2 := by
  unfold matchType
  split_ifs <;> simp
private theorem classes_cover (board : Board A) (six : SixBound A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    classTag A b a ∈ classes := by
  rw [classTag]
  rcases match_cases A b a with h|h|h|h
  · rw [h]
    rcases tag_unmatched board six hb ha with e|⟨l,u⟩
    · rw [e]; decide
    · interval_cases helpTag A b a <;> decide
  · rw [h]
    obtain ⟨l,u⟩ := tag_matched board.valid (matchType_zero.mp h)
    interval_cases helpTag A b a <;> decide
  · rw [h]
    obtain ⟨l,u⟩ := tag_type_one board six hb ha h
    interval_cases helpTag A b a <;> decide
  · rw [h]
    rcases tag_type_two board.valid hb (mem_erase.mp ha).2 h with e|e <;> rw [e] <;> decide
end
end FormalExchange
end

section
namespace FormalLayers
open Finset
noncomputable section
private def higherRanks (n : ℕ) (m j : ℤ) : Finset (ℕ × ℕ) :=
  ((ranks n).filter (fun z => decide (massAllowed m j z.1 z.2))).toFinset
private def frac (x : Var → ℝ) (m j : ℤ) := x (.p m j)
private def unmatched (x : Var → ℝ) (j : ℤ) := frac x (-1) j
private def singleMatch (x : Var → ℝ) (j : ℤ) := frac x 1 j
private def weightedMass (n : ℕ) (x : Var → ℝ) (m j : ℤ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ z ∈ higherRanks n m j, f z.1 z.2 * x (.mass m j z.1 z.2)
private def higherMass (n : ℕ) (x : Var → ℝ) (m j : ℤ) :=
  weightedMass n x m j (fun _ _ => 1)
private def properPart (n : ℕ) (x : Var → ℝ) (m j : ℤ) :=
  weightedMass n x m j (fun t _ => if t = 0 then 1 else 0)
private def countAt (n : ℕ) (x : Var → ℝ) (m j : ℤ) (i : ℕ) :=
  weightedMass n x m j (fun _ r => if r = i then 4^i else 0)
private def helperLimit (j : ℤ) : ℝ := if j = 1 then 9/64 else 1/2^(j.toNat+2)
private def sepWeight (m : ℤ) (t r : ℕ) : ℝ :=
  let η := if m = 0 then 1 else 0
  (4 : ℝ)^r / (Nat.choose (2*r-t-2*η) (r-η-(if t = 2 then 1 else 0)) : ℝ)
private def I4' (x : Var → ℝ) :=
  unmatched x 3 - singleMatch x 3 + 2*(singleMatch x 2 - x .tri)
private def I5 (x : Var → ℝ) :=
  unmatched x 4 - singleMatch x 4 + 2*singleMatch x 3 + x .tri
private def I6 (x : Var → ℝ) :=
  unmatched x 5 + 2*singleMatch x 4
private def H6 (n : ℕ) (x : Var → ℝ) := (pairs n : ℝ)*I6 x / 6
private def rankValue (n : ℕ) (x : Var → ℝ) (t r : ℕ) : ℝ :=
  if r = 1 then
    ∑ c ∈ classes.toFinset, if c.1 = (t : ℤ) then frac x c.1 c.2 / 4 else 0
  else
    ∑ c ∈ higherClasses.toFinset,
      if (t,r) ∈ higherRanks n c.1 c.2 then x (.mass c.1 c.2 t r) else 0
private def inUnit (z : ℝ) : Prop := 0 ≤ z ∧ z ≤ 1
private structure ExchangeProfile (n : ℕ) (x : Var → ℝ) : Prop where
  fracBounds : ∀ m j, inUnit (x (.p m j))
  massBounds : ∀ m j t r, inUnit (x (.mass m j t r))
  exchangeBounds : ∀ t r, inUnit (x (.exchange t r))
  triBounds : inUnit (x .tri)
  rank : ∀ t r, (t,r) ∈ ranks n → x (.exchange t r) = rankValue n x t r
  total : (∑ c ∈ classes.toFinset, frac x c.1 c.2) = 1
  helpers : (∑ c ∈ classes.toFinset, (c.2.natAbs : ℝ)*frac x c.1 c.2) =
    2 * (∑ c ∈ classes.toFinset, if c.1 = 0 then frac x c.1 c.2 else 0)
  orderThree : (pairs n : ℝ) * (frac x 2 (-2) + frac x 2 0) ≤ 1
  separation : ∀ m j, (m,j) ∈ higherClasses →
    weightedMass n x m j (sepWeight m) ≤ frac x m j
  matchTwo : ∀ j, (0,j) ∈ higherClasses → countAt n x 0 j 2 ≤ frac x 0 j
  matchThree : ∀ j, (0,j) ∈ higherClasses →
    countAt n x 0 j 3 + 2*countAt n x 0 j 2 ≤ (3-(j:ℝ))*frac x 0 j
  matchMass : ∀ j, (0,j) ∈ higherClasses → ∀ e : ℝ, e = 0 ∨ e = 3/512 →
    higherMass n x 0 j ≤ (67/256+e)/4*frac x 0 j - e*countAt n x 0 j 3/4 +
      (1/12-67/1024)*countAt n x 0 j 2
  missingTwo : ∀ j, (-1,j) ∈ higherClasses →
    countAt n x (-1) j 2 ≤ (if 3 ≤ j then 2 else 3)*unmatched x j
  missingMass : ∀ j, (-1,j) ∈ higherClasses → ∀ e : ℝ, e = 0 ∨ e = 3/512 →
    higherMass n x (-1) j ≤ (67/256+e)*unmatched x j - e*countAt n x (-1) j 2
  properLimit : ∀ j, (-1,j) ∈ higherClasses → 1 ≤ j →
    properPart n x (-1) j ≤ helperLimit j * unmatched x j
  properSep : ∀ j, (-1,j) ∈ higherClasses → 1 ≤ j →
    weightedMass n x (-1) j (fun t r =>
      if t = 0 then (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ) else 0) ≤ unmatched x j
  endpoints : ∀ j, (-1,j) ∈ higherClasses → 2 ≤ j →
    weightedMass n x (-1) j (fun t r =>
      if t = 2 ∨ r < j.toNat then 1 else 0) ≤ 9/64 * unmatched x j
  joint : ∀ j, (-1,j) ∈ higherClasses → 2 ≤ j →
    higherMass n x (-1) j ≤ (9/64 + helperLimit j)*unmatched x j
  siblings : 2*countAt n x 0 1 2 ≤ frac x 0 1 + frac x 1 1 + 2/(pairs n : ℝ)
  triangle : x .tri ≤ singleMatch x 2
  isolated : 2*x .tri ≤ 3*(unmatched x 4-singleMatch x 4)
  last : ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    2^(j+2)*properPart n x (-1) j ≤
      unmatched x j - singleMatch x j + (if j = 2 then x .tri else 0)
  domain : (∑ c ∈ classes.toFinset, if 3 ≤ c.2 then frac x c.1 c.2
    else if c.2 = 2 then frac x c.1 c.2 / 3 else 0) ≤ (n:ℝ)/(pairs n : ℝ)
  five : I5 x ≤ (5:ℝ)*↑(n/5)/(pairs n : ℝ)
  six : I6 x ≤ (6:ℝ)*↑(n/6)/(pairs n : ℝ)
  together : n ≤ 13 → (pairs n : ℝ)*(I5 x/5 + I6 x/6) ≤ (↑(n/5):ℝ)
  small : n ≤ 7 → 3*(unmatched x 4-singleMatch x 4) - 2*x .tri + singleMatch x 3 ≤ 0
  noneSix : n ≤ 9 → I6 x ≤ 0
  oneSix : n ≤ 14 → H6 n x ≤ 1
  excludeFive : n ≤ 12 →
    (pairs n : ℝ)*I5 x/5 + ↑(n/5)*H6 n x ≤ (↑(n/5):ℝ)
  pathMin : 10 ≤ n → n ≤ 12 → (12-(n:ℝ))*H6 n x ≤ (pairs n : ℝ)*singleMatch x 4
  pathMax : 10 ≤ n → n ≤ 12 → (pairs n : ℝ)*singleMatch x 4 ≤ 2*H6 n x
  four : n = 10 → (pairs n : ℝ)*I4' x + 8*H6 n x ≤ 8
  three : n = 10 → (pairs n : ℝ)*unmatched x 2 + 27*H6 n x ≤ 30
end
end FormalLayers
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
private lemma rank_membership {n t r : ℕ} :
    (t,r) ∈ ranks n ↔ t ≤ 2 ∧ 1 ≤ r ∧ 2*r+2 ≤ n+t := by
  simp only [ranks,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t',ht,r',hr,rfl,rfl⟩
    rw [List.mem_range'_1] at hr
    omega
  · rintro ⟨ht,hr,k⟩
    refine ⟨t,by omega,r,?_,rfl,rfl⟩
    rw [List.mem_range'_1]
    omega
private lemma higherRank_iff {n t r : ℕ} {m j : ℤ} :
    (t,r) ∈ higherRanks n m j ↔ (t,r) ∈ ranks n ∧ massAllowed m j t r := by
  rw [higherRanks,List.mem_toFinset,List.mem_filter,decide_eq_true_iff]
private lemma higherClass_iff {m j : ℤ} :
    (m,j) ∈ higherClasses ↔ (m,j) ∈ classes ∧ m ≤ 0 := by
  rw [higherClasses,List.mem_filter,decide_eq_true_iff]
private lemma proper_matching_forces_none (board : Board A)
    (h : ProperRow A b a P Q) (hi : 2 ≤ P.card) (m : matched A b a) :
    helpers A b a = ∅ ∧ helpers A a b = ∅ := by
  obtain ⟨u,v,k⟩ := m
  have hc : (P,Q) ∈ higher A b a := mem_higher.mpr ⟨proper_full h,hi⟩
  obtain ⟨uq,vp⟩ := singleton_reversed board.valid (proper_full k) hc
  constructor
  · apply eq_empty_of_forall_notMem
    intro x hx
    have e := mem_singleton.mp (helper_forced board.valid k hx)
    subst x
    exact disjoint_left.mp h.disj vp (helper_forced board.valid h hx)
  · apply eq_empty_of_forall_notMem
    intro x hx
    have e := mem_singleton.mp (helper_forced board.valid k.symm hx)
    subst x
    exact disjoint_left.mp h.disj (helper_forced board.valid h.symm hx) uq
private lemma proper_tag_limit (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    (helpTag A b a).toNat ≤ P.card := by
  rw [tag_good hv h,Int.toNat_natCast,helpCount]
  rcases proper_one_sided hv h with e|e
  · rw [e,card_empty,zero_add]
    exact card_le_card (helper_forced hv h.symm)
  · rw [e,card_empty,add_zero,h.balanced]
    exact card_le_card (helper_forced hv h)
private lemma support_higher (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    {i : Inventory M} (h : i ∈ higher A b a) :
    (rowType b a i.1 i.2, i.1.card) ∈ higherRanks A.card (matchType A b a) (helpTag A b a) := by
  obtain ⟨ab,ha'⟩ := mem_erase.mp ha
  obtain ⟨hr,hi⟩ := mem_higher.mp h
  refine higherRank_iff.mpr ⟨rank_membership.mpr
    ⟨rowType_le ..,by omega,hr.size (unique_of_valid board.valid) hb ha' ab⟩,hi,?_⟩
  by_cases t : rowType b a i.1 i.2 = 0
  · have g := type_zero board.valid hb ha' hr t
    have e := tag_good board.valid g
    refine .inr ⟨by omega,proper_tag_limit board.valid g,?_⟩
    rintro ⟨m,j⟩
    obtain ⟨k,l⟩ := proper_matching_forces_none board g hi (matchType_zero.mp m)
    simp [e,helpCount,k,l] at j
  · exact .inl t
private lemma class_tag_eq {p : ZMod M × ZMod M} {m j : ℤ} (h : p ∈ classPairs A m j) :
    matchType A p.1 p.2 = m ∧ helpTag A p.1 p.2 = j := by
  simpa only [classTag,Prod.mk.injEq] using (mem_classPairs.mp h).2.2
private lemma class_rank (board : Board A) {m j : ℤ} {p : ZMod M × ZMod M}
    (h : p ∈ classPairs A m j) {i : Inventory M} (hi : i ∈ higher A p.1 p.2) :
    (rowType p.1 p.2 i.1 i.2,i.1.card) ∈ higherRanks A.card m j := by
  obtain ⟨l,k⟩ := class_tag_eq h
  obtain ⟨hb,ha,_⟩ := mem_classPairs.mp h
  rw [← l,← k]
  exact support_higher board hb ha hi
private lemma class_higher (board : Board A) (six : SixBound A)
    {m j : ℤ} {p : ZMod M × ZMod M} (h : p ∈ classPairs A m j)
    (hi : (higher A p.1 p.2).Nonempty) : (m,j) ∈ higherClasses := by
  obtain ⟨l,k⟩ := class_tag_eq h
  obtain ⟨hb,ha,tag⟩ := mem_classPairs.mp h
  exact higherClass_iff.mpr ⟨tag ▸ classes_cover board six hb ha,
    l ▸ higher_matchType board hb (mem_erase.mp ha).2 hi⟩
private lemma highAt (b a : ZMod M) (A : Finset (ZMod M)) {t r : ℕ} (hr : 2 ≤ r) :
    (higher A b a).filter (fun i => (rowType b a i.1 i.2,i.1.card) = (t,r)) =
      fullAt A b a t r := by
  ext i
  rw [mem_filter,mem_higher,mem_fullAt, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
private lemma rank_allowed {n t r : ℕ} {m j : ℤ} (h : (t,r) ∈ higherRanks n m j) : 2 ≤ r :=
  (higherRank_iff.mp h).2.1
end
end FormalExchange
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable {m j : ℤ}
private lemma ordered_card (A : Finset (ZMod M)) : (ordered A).card = 2 * pairs A.card := by
  calc
    _ = ∑ _i ∈ ordered A, 1 := by simp
    _ = overPairs A (fun _ _ => (1:ℕ)) := sum_ordered A (fun _ _ => (1:ℕ))
    _ = A.card * (A.card-1) := by
      unfold overPairs
      calc
        _ = ∑ _b ∈ A, (A.card-1) := by
          refine sum_congr rfl fun b hb => ?_
          simp [card_erase_of_mem hb]
        _ = _ := by simp
    _ = _ := by
      rw [pairs_eq]
      cases A.card with
      | zero => norm_num
      | succ n => simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n 1
private lemma pairs_positive {n : ℕ} (size : 2 ≤ n) : 0 < (pairs n : ℝ) := by
  rw [pairs_eq]
  exact_mod_cast Nat.choose_pos size
private def classAvg (A : Finset (ZMod M)) (m j : ℤ) (f : ZMod M → ZMod M → ℝ) : ℝ :=
  (∑ p ∈ classPairs A m j, f p.1 p.2) / (2 * (pairs A.card : ℝ))
private def rowWeight (A : Finset (ZMod M)) (f : ℕ → ℕ → ℝ) (b a : ZMod M) : ℝ :=
  ∑ i ∈ higher A b a, f (rowType b a i.1 i.2) i.1.card / 4^i.1.card
private lemma avg_le {f g : ZMod M → ZMod M → ℝ}
    (h : ∀ b ∈ A, ∀ a ∈ A.erase b, classTag A b a = (m,j) → f b a ≤ g b a) :
    classAvg A m j f ≤ classAvg A m j g := by
  unfold classAvg
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro p hp
  obtain ⟨hb,ha,t⟩ := mem_classPairs.mp hp
  exact h _ hb _ ha t
private lemma avg_const [NeZero M] (A : Finset (ZMod M)) (m j : ℤ) (c : ℝ) :
    classAvg A m j (fun _ _ => c) = c * frac (profile A) m j := by
  change _ = c * classP A m j
  rw [classAvg,sum_const,nsmul_eq_mul,classP]
  ring
private lemma avg_add (A : Finset (ZMod M)) (m j : ℤ) (f g : ZMod M → ZMod M → ℝ) :
    classAvg A m j (fun b a => f b a + g b a) = classAvg A m j f + classAvg A m j g := by
  simp only [classAvg,sum_add_distrib,add_div]
private lemma avg_sub (A : Finset (ZMod M)) (m j : ℤ) (f g : ZMod M → ZMod M → ℝ) :
    classAvg A m j (fun b a => f b a - g b a) = classAvg A m j f - classAvg A m j g := by
  simp only [classAvg,sum_sub_distrib,sub_div]
private lemma avg_mul (A : Finset (ZMod M)) (m j : ℤ) (c : ℝ) (f : ZMod M → ZMod M → ℝ) :
    classAvg A m j (fun b a => c*f b a) = c * classAvg A m j f := by
  simp only [classAvg,← mul_sum, mul_div_assoc]
private lemma row_weight_collapse (board : Board A) {p : ZMod M × ZMod M}
    (hp : p ∈ classPairs A m j) (f : ℕ → ℕ → ℝ) :
    rowWeight A f p.1 p.2 =
      ∑ z ∈ higherRanks A.card m j,
        (fullAt A p.1 p.2 z.1 z.2).card * (f z.1 z.2 / 4^z.2) := by
  let g (i : Inventory M) := (rowType p.1 p.2 i.1 i.2,i.1.card)
  have covers : ∀ i ∈ higher A p.1 p.2, g i ∈ higherRanks A.card m j :=
    fun _ hi => class_rank board hp hi
  unfold rowWeight
  rw [← sum_fiberwise_of_maps_to covers]
  refine sum_congr rfl ?_
  rintro ⟨t,r⟩ hz
  have he : (higher A p.1 p.2).filter (fun i => g i = (t,r)) = fullAt A p.1 p.2 t r :=
    highAt _ _ _ (rank_allowed hz)
  rw [he, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨_,et,er⟩ := mem_fullAt.mp hi
  simp only [et,er]
private theorem weighted_identity [NeZero M] (board : Board A) (m j : ℤ) (f : ℕ → ℕ → ℝ) :
    weightedMass A.card (profile A) m j f = classAvg A m j (rowWeight A f) := by
  let X := classPairs A m j
  let R := higherRanks A.card m j
  let D := 2 * (pairs A.card : ℝ)
  let c (p : ZMod M × ZMod M) (z : ℕ × ℕ) := ((fullAt A p.1 p.2 z.1 z.2).card : ℝ)
  calc
    _ = (∑ z ∈ R, ∑ p ∈ X, c p z * (f z.1 z.2 / 4^z.2)) / D := by
      rw [sum_div]
      refine sum_congr rfl fun z hz => ?_
      change f z.1 z.2 * classMass A m j z.1 z.2 = _
      rw [classMass,if_pos (rank_allowed hz), ← sum_mul]
      change f z.1 z.2 * ((∑ p ∈ X, c p z) / (D * 4^z.2)) = _
      ring
    _ = _ := by
      rw [sum_comm]
      unfold classAvg
      exact congrArg (fun x => x/D) (sum_congr rfl fun _ hp => (row_weight_collapse board hp f).symm)
private def rankRows (A : Finset (ZMod M)) (b a : ZMod M) (k : ℕ) :=
  (higher A b a).filter (fun i => i.1.card = k)
private lemma rowWeight_count (A : Finset (ZMod M)) (k : ℕ) :
    rowWeight A (fun _ r => if r = k then 4^k else 0) =
      fun b a => ((rankRows A b a k).card : ℝ) := by
  funext b a
  calc
    _ = ∑ i ∈ higher A b a, if i.1.card = k then (1:ℝ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i.1.card = k
      · simp [h]
      · simp [h]
    _ = _ := by rw [← sum_filter,rankRows]; simp
private lemma count_identity [NeZero M] (board : Board A) (m j : ℤ) (k : ℕ) :
    countAt A.card (profile A) m j k =
    classAvg A m j (fun b a => ((rankRows A b a k).card : ℝ)) := by
  rw [countAt, weighted_identity board, rowWeight_count]
private def totalHigh (A : Finset (ZMod M)) := rowWeight A (fun _ _ => 1)
private def properHigh (A : Finset (ZMod M)) := rowWeight A (fun t _ => if t = 0 then 1 else 0)
private lemma mass_identity [NeZero M] (board : Board A) (m j : ℤ) :
    higherMass A.card (profile A) m j = classAvg A m j (totalHigh A) :=
  weighted_identity board m j _
private lemma proper_identity [NeZero M] (board : Board A) (m j : ℤ) :
    properPart A.card (profile A) m j = classAvg A m j (properHigh A) :=
  weighted_identity board m j _
end
end FormalExchange
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable {m j : ℤ}
private lemma crossing_cost [NeZero M] {ι : Type*} {s : Finset ι}
    {P Q : ι → Finset (ZMod M)}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q) :
    (∑ i ∈ s, 1 / (((P i).card + (Q i).card).choose (P i).card : ℝ)) ≤ 1 := by
  have k := (Rat.cast_le (K:=ℝ)).mpr (bollobas hd h)
  simpa [Research.Modulus.SignedRows.cost] using k
private lemma sep_number (p q f g r h t : ℕ) (hp : p + h + f = r) (hq : q + h + g = r)
    (lf : f ≤ 1) (lg : g ≤ 1) (ht : t = f+g) :
    Nat.choose (2*r-t-2*h) (r-h-(if t = 2 then 1 else 0)) = (p+q).choose p := by
  have he : 2*r-t-2*h = p+q := by omega
  have k : r-h-(if t = 2 then 1 else 0) = p ∨ r-h-(if t = 2 then 1 else 0) = q := by
    split_ifs <;> omega
  rw [he]
  rcases k with k|k
  · rw [k]
  · rw [k,Nat.choose_symm_add]
private lemma card_strip {H : Finset (ZMod M)}
    (sub : H ⊆ P) (miss : b ∉ H) :
    ((P\H).erase b).card + H.card + (if b ∈ P then 1 else 0) = P.card := by
  have h := card_sdiff_add_card_eq_card sub
  split_ifs with k
  · have g := card_erase_add_one (mem_sdiff.mpr ⟨k,miss⟩)
    omega
  · rw [erase_eq_of_notMem (fun g => k (mem_sdiff.mp g).1),add_zero]
    exact h
private lemma sep_cost (P Q H K : Finset (ZMod M)) (b a : ZMod M) (m : ℤ)
    (bal : P.card = Q.card) (pos : H ⊆ P) (neg : K ⊆ Q)
    (hb : b ∉ H) (ha : a ∉ K) (h : H.card = if m = 0 then 1 else 0) (k : K.card = H.card) :
    sepWeight m (rowType b a P Q) P.card / 4^P.card =
      1 / (((((P\H).erase b).card + ((Q\K).erase a).card).choose ((P\H).erase b).card) : ℝ) := by
  have hp := card_strip pos hb
  have hq := card_strip neg ha
  rw [k, ← bal] at hq
  have g := sep_number _ _ _ _ _ _ (rowType b a P Q) hp hq
    (by split_ifs <;> omega) (by split_ifs <;> omega) rfl
  rw [h] at g
  unfold sepWeight
  dsimp only
  rw [g]
  have nn : (4:ℝ)^P.card ≠ 0 := by positivity
  rw [div_right_comm,div_self nn]
private lemma sep_stripped [NeZero M] (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (H K : Finset (ZMod M)) (m : ℤ)
    (out : b ∉ H) (out' : a ∉ K) (h : H.card = if m = 0 then 1 else 0) (k : K.card = H.card)
    (pos : ∀ i ∈ higher A b a, H ⊆ i.1) (neg : ∀ i ∈ higher A b a, K ⊆ i.2) :
    rowWeight A (sepWeight m) b a ≤ 1 := by
  let T := higher A b a
  let P (i : Inventory M) := (i.1\H).erase b
  let Q (i : Inventory M) := (i.2\K).erase a
  have hd : ∀ i ∈ T, Disjoint (P i) (Q i) := by
    intro i hi
    exact (mem_higher.mp hi).1.disj.mono ((erase_subset ..).trans sdiff_subset)
      ((erase_subset ..).trans sdiff_subset)
  have hc : Crossing T P Q := by
    intro i hi j hj ne
    obtain ⟨x,hx,hx'⟩ := higher_cross hv b a i hi j hj ne
    have g := (mem_higher.mp hi).1
    have f := (mem_higher.mp hj).1
    have xb : x ≠ b := fun e => f.out_b (unique_of_valid hv) hb ha (e ▸ hx')
    have xa : x ≠ a := fun e => g.out_a (unique_of_valid hv) hb ha (e ▸ hx)
    have h1 : x ∉ H := fun t => disjoint_left.mp f.disj (pos j hj t) hx'
    have h2 : x ∉ K := fun t => disjoint_left.mp g.disj hx (neg i hi t)
    exact ⟨x,mem_erase.mpr ⟨xb,mem_sdiff.mpr ⟨hx,h1⟩⟩,
      mem_erase.mpr ⟨xa,mem_sdiff.mpr ⟨hx',h2⟩⟩⟩
  apply le_trans (le_of_eq _) (crossing_cost hd hc)
  exact sum_congr rfl fun i hi => sep_cost i.1 i.2 H K b a m (mem_higher.mp hi).1.balanced
    (pos i hi) (neg i hi) out out' h k
private lemma sep_at_pair [NeZero M] (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (tag : matchType A b a = m) : rowWeight A (sepWeight m) b a ≤ 1 := by
  by_cases z : m = 0
  · obtain ⟨x,y,g⟩ := matchType_zero.mp (tag.trans z)
    refine sep_stripped hv hb ha {y} {x} m g.neg.out_b g.pos.out_a (by simp [z])
      (by simp) ?_ ?_
    · exact fun _ hi => singleton_subset_iff.mpr (singleton_reversed hv (proper_full g) hi).2
    · exact fun _ hi => singleton_subset_iff.mpr (singleton_reversed hv (proper_full g) hi).1
  · exact sep_stripped hv hb ha ∅ ∅ m (notMem_empty _) (notMem_empty _) (by simp [z])
      rfl (fun _ _ => empty_subset _) (fun _ _ => empty_subset _)
private theorem separation [NeZero M] (board : Board A) (m j : ℤ) :
    weightedMass A.card (profile A) m j (sepWeight m) ≤ frac (profile A) m j := by
  rw [weighted_identity board,← one_mul (frac _ _ _),← avg_const]
  apply avg_le
  intro b hb a ha h
  exact sep_at_pair board.valid hb (mem_erase.mp ha).2 (congrArg Prod.fst h)
end
end FormalExchange
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable [NeZero M] {m j : ℤ}
omit [NeZero M] in
private lemma sum_by_class {K : Type*} [AddCommMonoid K]
    (board : Board A) (six : SixBound A) (f : ZMod M → ZMod M → K) :
    (∑ z ∈ classes.toFinset, ∑ p ∈ classPairs A z.1 z.2, f p.1 p.2) = overPairs A f := by
  let g (p : ZMod M × ZMod M) := classTag A p.1 p.2
  have covers : ∀ p ∈ ordered A, g p ∈ classes.toFinset := by
    intro p hp
    obtain ⟨hb,ha⟩ := mem_ordered.mp hp
    exact List.mem_toFinset.mpr (classes_cover board six hb ha)
  exact (sum_fiberwise_of_maps_to covers (fun p => f p.1 p.2)).trans (sum_ordered A f)
private lemma on_classes (board : Board A) (six : SixBound A) (f : ℤ → ℤ → ℝ) :
    (∑ z ∈ classes.toFinset, f z.1 z.2 * frac (profile A) z.1 z.2) =
      (overPairs A (fun b a => f (matchType A b a) (helpTag A b a))) / (2 * (pairs A.card : ℝ)) := by
  rw [← sum_by_class board six,sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← avg_const,classAvg]
  refine congrArg (fun y => y / (2 * (pairs A.card : ℝ))) ?_
  exact sum_congr rfl fun p hp => by
    obtain ⟨e,g⟩ := class_tag_eq hp
    rw [e,g]
private theorem fraction_total (board : Board A) (six : SixBound A) (size : 2 ≤ A.card) :
    (∑ z ∈ classes.toFinset, frac (profile A) z.1 z.2) = 1 := by
  have g := on_classes board six (fun _ _ => 1)
  simp only [one_mul] at g
  rw [g,← sum_ordered,sum_const,nsmul_eq_mul, mul_one,ordered_card,Nat.cast_mul,Nat.cast_ofNat]
  have h := pairs_positive size
  exact div_self (by positivity)
omit [NeZero M] in
private lemma helper_total_real (board : Board A) :
    overPairs A (fun b a => ((helpTag A b a).natAbs:ℝ)) =
    2 * overPairs A (fun b a => if matchType A b a = 0 then (1:ℝ) else 0) := by
  have h := congrArg (fun q : ℚ => (q:ℝ)) (helper_balance board)
  unfold overPairs matchWeight at h
  have hi (p : Prop) [Decidable p] : ((if p then (1:ℚ) else 0 : ℚ):ℝ) = if p then 1 else 0 := by
    split_ifs <;> norm_num
  push_cast at h
  simp only [hi] at h
  simpa only [overPairs,tag_abs board.valid,matchType_zero] using h
private theorem fraction_helpers (board : Board A) (six : SixBound A) :
    (∑ z ∈ classes.toFinset, (z.2.natAbs:ℝ) * frac (profile A) z.1 z.2) =
    2 * (∑ z ∈ classes.toFinset, if z.1 = 0 then frac (profile A) z.1 z.2 else 0) := by
  have m := on_classes board six (fun i _ => if i = 0 then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at m
  rw [m,on_classes board six (fun _ j => (j.natAbs:ℝ)),helper_total_real board,mul_div_assoc]
private lemma classP_unit (A : Finset (ZMod M)) (m j : ℤ) :
    inUnit (frac (profile A) m j) := by
  change inUnit (classP A m j)
  unfold classP inUnit
  have h := card_le_card (show classPairs A m j ⊆ ordered A from filter_subset ..)
  rw [ordered_card] at h
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast h
omit [NeZero M] in
private lemma mass_balanced (p q : ℕ) (h : p = q) : mass p q = 1 / 4^p := by
  subst q
  rw [mass,pow_add, ← mul_pow]
  norm_num
private lemma at_count (hv : Research.Modulus.Valid A) (b a : ZMod M) (t r : ℕ) :
    ((fullAt A b a t r).card : ℝ) ≤ 4^r := by
  let R := fullAt A b a t r
  have sub : R ⊆ full A b a := filter_subset ..
  have h : (∑ i ∈ R, mass i.1.card i.2.card) ≤ 1 := by
    refine mass_bound (fun _ hi => (mem_full.mp (sub hi)).disj)
      ((full_cross hv b a).mono sub) zero_le_one ?_
    intro i hi
    by_cases h : 1 ≤ i.1.card + i.2.card
    · exact (ratio_one h).trans (by norm_num)
    have e : i.1.card = 0 := by omega
    have d : i.2.card = 0 := by omega
    simp [e,d,ratio]
  have same (i : Inventory M) (hi : i ∈ R) : mass i.1.card i.2.card = 1 / 4^r := by
    obtain ⟨k,_,hr⟩ := mem_fullAt.mp hi
    rw [mass_balanced _ _ k.balanced,hr]
  rw [sum_congr rfl same, sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h
private lemma sum_count {X : Finset (ZMod M × ZMod M)} (hv : Research.Modulus.Valid A)
    (sub : X ⊆ ordered A) (t r : ℕ) :
    (∑ p ∈ X, ((fullAt A p.1 p.2 t r).card : ℝ)) ≤ 2 * (pairs A.card : ℝ) * 4^r := by
  calc
    _ ≤ ∑ _p ∈ X, (4:ℝ)^r := sum_le_sum fun _ _ => at_count hv _ _ _ _
    _ = (X.card:ℝ) * 4^r := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := (card_le_card sub).trans_eq (ordered_card A)
      exact_mod_cast h
private lemma classMass_unit (hv : Research.Modulus.Valid A) (m j : ℤ) (t r : ℕ) :
    inUnit (classMass A m j t r) := by
  unfold classMass inUnit
  split_ifs
  · exact ⟨by positivity,div_le_one_of_le₀ (sum_count hv (filter_subset ..) t r) (by positivity)⟩
  · norm_num
private lemma exchangeMass_unit (hv : Research.Modulus.Valid A) (t r : ℕ) :
    inUnit (exchangeMass A t r) := by
  have h := sum_count hv (Subset.refl (ordered A)) t r
  rw [sum_ordered A (fun b a => ((fullAt A b a t r).card : ℝ))] at h
  unfold exchangeMass inUnit fullCount
  push_cast
  exact ⟨by positivity,div_le_one_of_le₀ h (by positivity)⟩
end
end FormalExchange
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable {s : Finset (Inventory M)}
private def rMass (s : Finset (Inventory M)) := ∑ i ∈ s, 1 / (4:ℝ)^i.1.card
private lemma rMass_mono {u : Finset (Inventory M)} (h : s ⊆ u) : rMass s ≤ rMass u :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
private lemma rMass_cast (h : s ⊆ higher A b a) :
    rMass s = ((∑ i ∈ s, mass i.1.card i.2.card : ℚ):ℝ) := by
  rw [rMass,Rat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mass_balanced _ _ (mem_higher.mp (h hi)).1.balanced]
  push_cast
  rfl
private lemma totalHigh_mass (A : Finset (ZMod M)) (b a : ZMod M) :
    totalHigh A b a = rMass (higher A b a) := rfl
private lemma rowWeight_filter (A : Finset (ZMod M)) (b a : ZMod M) (C : ℕ → ℕ → Prop)
    [DecidableRel C] (f : ℕ → ℕ → ℝ) :
    rowWeight A (fun t r => if C t r then f t r else 0) b a =
      ∑ i ∈ higher A b a with C (rowType b a i.1 i.2) i.1.card,
        f (rowType b a i.1 i.2) i.1.card / 4^i.1.card := by
  rw [sum_filter,rowWeight]
  exact sum_congr rfl fun _ _ => by split_ifs <;> simp
private lemma rowWeight_ones (A : Finset (ZMod M)) (b a : ZMod M)
    (C : ℕ → ℕ → Prop) [DecidableRel C] :
    rowWeight A (fun t r => if C t r then 1 else 0) b a =
      rMass ((higher A b a).filter (fun i => C (rowType b a i.1 i.2) i.1.card)) :=
  rowWeight_filter A b a C (fun _ _ => 1)
private lemma higher_swap {i : Inventory M} (hi : i ∈ higher A b a) : i.swap ∈ higher A a b := by
  obtain ⟨h,r⟩ := mem_higher.mp hi
  exact mem_higher.mpr ⟨h.symm,r.trans_eq h.balanced⟩
private lemma rowWeight_swap (A : Finset (ZMod M)) (f : ℕ → ℕ → ℝ) (b a : ZMod M) :
    rowWeight A f b a = rowWeight A f a b := by
  refine sum_bij' (fun i _ => i.swap) (fun i _ => i.swap)
    (fun _ h => higher_swap h) (fun _ h => higher_swap h) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i hi
  simp only [Prod.fst_swap, Prod.snd_swap, (mem_higher.mp hi).1.balanced,
    rowType_symm b a]
private lemma properHigh_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    properHigh A b a = properHigh A a b := rowWeight_swap _ _ _ _
private lemma totalHigh_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    totalHigh A b a = totalHigh A a b := rowWeight_swap _ _ _ _
private lemma rankRows_swap (A : Finset (ZMod M)) (b a : ZMod M) (k : ℕ) :
    (rankRows A b a k).card = (rankRows A a b k).card := by
  have g := rowWeight_swap A (fun _ r => if r = k then 4^k else 0) b a
  rw [rowWeight_count] at g
  dsimp only at g
  exact_mod_cast g
private lemma strip_Q_fixed (s : Finset (Inventory M)) (sub : s ⊆ higher A b a)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    Fixed A s Prod.fst (fun i => i.2\H) ((a+a)-(b+b) - disp ∅ H) := by
  simpa only [sdiff_empty] using ((higher_fixed A b a).mono sub).strip
    (X:=∅) (fun _ _ => empty_subset _) fixed
private lemma card_Q_strip (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (fixed : ∀ i ∈ s, H ⊆ i.2) (i : Inventory M) (hi : i ∈ s) :
    i.1.card = (i.2\H).card + H.card :=
  (mem_higher.mp (sub hi)).1.balanced.trans (card_sdiff_add_card_eq_card (fixed i hi)).symm
private lemma rank_two_after_strip [NeZero M] (board : Board A) (sub : s ⊆ higher A b a)
    (H : Finset (ZMod M)) (size : H.card = 1) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    (s.filter (fun i => i.1.card = 2)).card ≤ 2 := by
  have gain : ∀ i ∈ s, i.1.card = (i.2\H).card + 1 := fun i hi =>
    by rw [card_Q_strip sub H fixed i hi,size]
  have h := (strip_Q_fixed s sub H fixed).gain_one_count board gain
  have sub2 : s.filter (fun i => i.1.card = 2) ⊆ s.filter (fun i => (i.2\H).card = 1) := by
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have := gain i hi
    exact mem_filter.mpr ⟨hi,by omega⟩
  exact (card_le_card sub2).trans h
end
end FormalExchange
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable [NeZero M] {s : Finset (Inventory M)}
variable {j : ℤ}
private lemma common_Q_bound (board : Board A) (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (size : H.card = j.toNat) (pos : 1 ≤ j) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    rMass s ≤ helperLimit j := by
  have K := strip_Q_fixed s sub H fixed
  have len := card_Q_strip sub H fixed
  rw [rMass_cast sub, mass_strip_negative (P:=Prod.fst) (Q:=Prod.snd) H fixed,size]
  have zero : (0:ℚ) ≤ 1 / 2^j.toNat := by positivity
  by_cases e : j = 1
  · have gain : ∀ i ∈ s, i.1.card = (i.2\H).card + 1 := fun i hi => by
      rw [len i hi,size,e]; rfl
    have low : ∀ i ∈ s, 1 ≤ (i.2\H).card := by
      intro i hi
      have := gain i hi
      have := (mem_higher.mp (sub hi)).2
      omega
    have h := mul_le_mul_of_nonneg_left (K.gain_one board gain low) zero
    have w := (Rat.cast_le (K:=ℝ)).mpr h
    apply w.trans
    norm_num [helperLimit,e]
  · have g := higher_cross board.valid b a
    have cross := strip_negative (fun _ hi => (mem_higher.mp (sub hi)).1.disj) (g.mono sub) H fixed
    have bound := mass_bound K.disj cross (by norm_num : (0:ℚ) ≤ 1/4) (fun i hi =>
      ratio_imbalance (by have := len i hi; omega))
    have w := (Rat.cast_le (K:=ℝ)).mpr (mul_le_mul_of_nonneg_left bound zero)
    apply w.trans
    rw [helperLimit,if_neg e,pow_add]
    push_cast
    exact le_of_eq (by ring)
private lemma common_Q_separation (board : Board A) (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (size : H.card = j.toNat) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    (∑ i ∈ s, ((4:ℝ)^i.1.card / (Nat.choose (2*i.1.card-j.toNat) i.1.card : ℝ)) /
      4^i.1.card) ≤ 1 := by
  have K := strip_Q_fixed s sub H fixed
  have cross := strip_negative (fun _ hi => (mem_higher.mp (sub hi)).1.disj)
    ((higher_cross board.valid b a).mono sub) H fixed
  apply le_trans (le_of_eq _) (crossing_cost K.disj cross)
  refine sum_congr rfl fun i hi => ?_
  have h := card_Q_strip sub H fixed i hi
  have e : 2*i.1.card-j.toNat = i.1.card + (i.2\H).card := by omega
  rw [div_right_comm,div_self (by positivity),e]
private def endpointRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => a ∈ i.2)
private def interiorRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => a ∉ i.2)
private def properRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => rowType b a i.1 i.2 = 0)
private def shortRows (A : Finset (ZMod M)) (b a : ZMod M) (j : ℤ) :=
  (higher A b a).filter (fun i => rowType b a i.1 i.2 = 2 ∨ i.1.card < j.toNat)
omit [NeZero M] in
private lemma interior_helpers (hv : Research.Modulus.Valid A) (b a : ZMod M)
    (i : Inventory M) (hi : i ∈ interiorRows A b a) : helpers A b a ⊆ i.2 :=
  full_forces hv (mem_higher.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
omit [NeZero M] in
private lemma proper_interior (A : Finset (ZMod M)) (b a : ZMod M) :
    properRows A b a ⊆ interiorRows A b a := by
  intro i hi
  obtain ⟨hi,t⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun k => by simp [rowType,k] at t⟩
omit [NeZero M] in
private lemma short_endpoint (hv : Research.Modulus.Valid A) (h : (helpers A b a).card = j.toNat) :
    shortRows A b a j ⊆ endpointRows A b a := by
  intro i hi
  obtain ⟨hi,g⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  by_contra miss
  rcases g with t|k
  · simp [rowType,miss] at t
    split_ifs at t; omega
  · have u := (mem_higher.mp hi).1
    have d := card_le_card (full_forces hv u miss)
    rw [h,← u.balanced] at d
    omega
private lemma endpoint_bound (board : Board A) (b a : ZMod M) : rMass (endpointRows A b a) ≤ 9/64 := by
  apply le_trans _ (le_of_eq (show helperLimit 1 = 9/64 by norm_num [helperLimit]))
  exact common_Q_bound board (filter_subset _ (higher A b a)) {a} (card_singleton a) le_rfl
    (fun _ hi => singleton_subset_iff.mpr (mem_filter.mp hi).2)
private lemma interior_bound (board : Board A) (h : (helpers A b a).card = j.toNat) (pos : 1 ≤ j) :
    rMass (interiorRows A b a) ≤ helperLimit j :=
  common_Q_bound board (filter_subset ..) (helpers A b a) h pos (interior_helpers board.valid b a)
private lemma twos_oriented (board : Board A) (h : (helpers A b a).card = j.toNat) (big : 3 ≤ j) :
    (rankRows A b a 2).card ≤ 2 := by
  have t := rank_two_after_strip board
    (show endpointRows A b a ⊆ higher A b a from filter_subset ..) {a}
    (card_singleton a) (fun _ hi => singleton_subset_iff.mpr (mem_filter.mp hi).2)
  apply (card_le_card _).trans t
  intro i hi
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨short_endpoint board.valid h (mem_filter.mpr ⟨hi,.inr (by omega)⟩),e⟩
private def sepProper (j : ℤ) (t r : ℕ) : ℝ :=
  if t = 0 then (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ) else 0
private def shortWeight (j : ℤ) (t r : ℕ) : ℝ := if t = 2 ∨ r < j.toNat then 1 else 0
private lemma pointwise_proper (board : Board A) (h : (helpers A b a).card = j.toNat)
    (pos : 1 ≤ j) :
    properHigh A b a ≤ helperLimit j ∧ rowWeight A (sepProper j) b a ≤ 1 := by
  have sub := proper_interior A b a
  constructor
  · rw [properHigh, rowWeight_ones A b a (fun t _ => t = 0)]
    exact (rMass_mono sub).trans (interior_bound board h pos)
  · unfold sepProper
    rw [rowWeight_filter A b a (fun t _ => t = 0)
      (fun _ r => (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ))]
    exact common_Q_separation board
      (show properRows A b a ⊆ higher A b a from filter_subset ..) (helpers A b a) h
      (fun i hi => interior_helpers board.valid b a i (sub hi))
private lemma pointwise_joint (board : Board A) (h : (helpers A b a).card = j.toNat)
    (pos : 1 ≤ j) :
    rowWeight A (shortWeight j) b a ≤ 9/64 ∧ totalHigh A b a ≤ 9/64 + helperLimit j := by
  have g := endpoint_bound board b a
  constructor
  · rw [show shortWeight j = (fun t r => if t = 2 ∨ r < j.toNat then 1 else 0) by rfl,
      rowWeight_ones A b a (fun t r => t = 2 ∨ r < j.toNat)]
    exact (rMass_mono (short_endpoint board.valid h)).trans g
  · rw [totalHigh_mass,rMass, ← sum_filter_add_sum_filter_not
      (higher A b a) (fun i => a ∈ i.2)]
    exact add_le_add g (interior_bound board h pos)
end
end FormalExchange
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
variable [NeZero M] {j m : ℤ}
private lemma proper_and_separation (board : Board A) (tag : helpTag A b a = j) (pos : 1 ≤ j) :
    properHigh A b a ≤ helperLimit j ∧ rowWeight A (sepProper j) b a ≤ 1 := by
  rcases tag_positive tag pos with ⟨h,_⟩|⟨h,_⟩
  · exact pointwise_proper board h pos
  · rw [properHigh_swap,rowWeight_swap]
    exact pointwise_proper board h pos
private lemma joint_and_endpoints (board : Board A) (tag : helpTag A b a = j) (pos : 1 ≤ j) :
    rowWeight A (shortWeight j) b a ≤ 9/64 ∧ totalHigh A b a ≤ 9/64 + helperLimit j := by
  rcases tag_positive tag pos with ⟨h,_⟩|⟨h,_⟩
  · exact pointwise_joint board h pos
  · rw [rowWeight_swap,totalHigh_swap]
    exact pointwise_joint board h pos
private lemma twos_large (board : Board A) (tag : helpTag A b a = j) (big : 3 ≤ j) :
    (rankRows A b a 2).card ≤ 2 := by
  rcases tag_positive tag (by omega) with ⟨h,_⟩|⟨h,_⟩
  · exact twos_oriented board h big
  · rw [rankRows_swap]
    exact twos_oriented board h big
private theorem proper_limit (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    properPart A.card (profile A) m j ≤ helperLimit j * frac (profile A) m j := by
  rw [proper_identity board,← avg_const]
  exact avg_le fun _ _ _ _ e => (proper_and_separation board (congrArg Prod.snd e) pos).1
private theorem proper_sep (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    weightedMass A.card (profile A) m j (sepProper j) ≤ frac (profile A) m j := by
  rw [weighted_identity board,← one_mul (frac _ _ _), ← avg_const]
  exact avg_le fun _ _ _ _ e => (proper_and_separation board (congrArg Prod.snd e) pos).2
private theorem endpoints (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    weightedMass A.card (profile A) m j (shortWeight j) ≤ 9/64 * frac (profile A) m j := by
  rw [weighted_identity board, ← avg_const]
  exact avg_le fun _ _ _ _ e => (joint_and_endpoints board (congrArg Prod.snd e) pos).1
private theorem joint (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    higherMass A.card (profile A) m j ≤ (9/64 + helperLimit j) * frac (profile A) m j := by
  rw [mass_identity board, ← avg_const]
  exact avg_le fun _ _ _ _ e => (joint_and_endpoints board (congrArg Prod.snd e) pos).2
end
end FormalExchange
end

section
namespace FormalExchange
open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}
private abbrev Side (M : ℕ) := Inventory M → Finset (ZMod M)
private def atRank (s : Finset (Inventory M)) (P : Side M) (k : ℕ) :=
  s.filter (fun i => (P i).card = k)
private structure Sharp (A : Finset (ZMod M)) : Prop where
  twos : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) → (atRank s P 2).card ≤ 3
  bound : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) →
    (∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3/512 →
    (∑ i ∈ s, mass (P i).card (Q i).card) ≤
      67/256 + e - e * (atRank s P 2).card
private lemma unassisted (board : Board A) (sharp : Sharp A) : UnassistedBound A := by
  intro b hb a ha no _
  have g := sharp.bound (proper_fixed A b a) (fun _ hi => (mem_proper.mp hi).balanced)
    (fun _ hi => unmatched_rank board hb ha no (mem_proper.mp hi)) 0 (.inl rfl)
  simpa [properMass,rowBound] using g
variable {s : Finset (Inventory M)} {U V : Side M} {z : ZMod M}
private lemma atRank_mono (s : Finset (Inventory M)) (U : Side M) (k : ℕ) : atRank s U k ⊆ s :=
  filter_subset ..
private lemma atRank_one (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) : (atRank s U 1).card ≤ 1 := by
  refine (h.mono (atRank_mono s U 1)).singleton_bound board (fun _ hi => (mem_filter.mp hi).2) ?_
  intro i hi
  obtain ⟨hi,k⟩ := mem_filter.mp hi
  exact (bal i hi).symm.trans k
private lemma atRank_next (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) (one : (atRank s U 1).Nonempty) :
    (atRank s U 2).card ≤ 1 := by
  obtain ⟨i,hi⟩ := one
  obtain ⟨hi,rank⟩ := mem_filter.mp hi
  obtain ⟨x,hx⟩ := card_eq_one.mp rank
  obtain ⟨y,hy⟩ := card_eq_one.mp ((bal i hi).symm.trans rank)
  have hc := h.crossing_of_balanced board.valid bal
  have neq (j : Inventory M) (hj : j ∈ atRank s U 2) : j ≠ i := by
    intro e
    have := (mem_filter.mp hj).2
    subst j; omega
  have hp (j : Inventory M) (hj : j ∈ atRank s U 2) : ({y} : Finset _) ⊆ U j := by
    obtain ⟨u,hu,hu'⟩ := hc j (mem_filter.mp hj).1 i hi (neq j hj)
    rw [hy] at hu'
    exact singleton_subset_iff.mpr (mem_singleton.mp hu' ▸ hu)
  have hq (j : Inventory M) (hj : j ∈ atRank s U 2) : ({x} : Finset _) ⊆ V j := by
    obtain ⟨u,hu,hu'⟩ := hc i hi j (mem_filter.mp hj).1 (neq j hj).symm
    rw [hx] at hu
    exact singleton_subset_iff.mpr (mem_singleton.mp hu ▸ hu')
  apply ((h.mono (atRank_mono s U 2)).strip hp hq).singleton_bound board
  · intro j hj
    rw [card_sdiff_of_subset (hp j hj),(mem_filter.mp hj).2,card_singleton]
  · intro j hj
    rw [card_sdiff_of_subset (hq j hj),← bal j (mem_filter.mp hj).1,(mem_filter.mp hj).2,
      card_singleton]
private lemma atRank_pinned [NeZero M] (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) (pin : ∀ i ∈ s, a ∈ V i) :
    (atRank s U 2).card + 2*(atRank s U 1).card ≤ 2 := by
  have one := atRank_one board h bal
  by_cases some : (atRank s U 1).Nonempty
  · have empty : atRank s U 2 = ∅ := by
      obtain ⟨i,hi⟩ := some
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      have vi : V i = {a} := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (pin i hi))
        (by rw [card_singleton,← bal i hi,e]) |>.symm
      refine eq_empty_of_forall_notMem fun j hj => ?_
      obtain ⟨hj,k⟩ := mem_filter.mp hj
      have ne : j ≠ i := by rintro rfl; omega
      obtain ⟨x,hx,hx'⟩ := h.crossing_of_balanced board.valid bal j hj i hi ne
      rw [vi] at hx'
      exact disjoint_left.mp (h.disj j hj) (mem_singleton.mp hx' ▸ hx) (pin j hj)
    rw [empty,card_empty]
    omega
  · rw [not_nonempty_iff_eq_empty.mp some,card_empty,mul_zero,add_zero]
    have strip : ∀ i ∈ s, ({a} : Finset _) ⊆ V i := fun i hi => singleton_subset_iff.mpr (pin i hi)
    have g := h.strip (X:=∅) (fun _ _ => empty_subset _) strip
    have gain : ∀ i ∈ s, (U i \ ∅).card = (V i \ {a}).card + 1 := by
      intro i hi
      rw [sdiff_empty,bal i hi]
      simpa using (card_sdiff_add_card_eq_card (strip i hi)).symm
    apply (card_le_card _).trans (g.gain_one_count board gain)
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by simp [card_sdiff_of_subset (strip i hi),← bal i hi,e]⟩
private lemma atRank_swap (bal : ∀ i ∈ s, (U i).card = (V i).card) (k : ℕ) :
    atRank s U k = atRank s V k :=
  filter_congr fun i hi => by rw [bal i hi]
private lemma count_pair_bound (board : Board A) (sharp : Sharp A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) :
    (atRank s U 2).card + 2*(atRank s U 1).card ≤ 3 := by
  have one := atRank_one board h bal
  by_cases some : (atRank s U 1).Nonempty
  · have := atRank_next board h bal some
    omega
  · rw [not_nonempty_iff_eq_empty.mp some,card_empty,mul_zero,add_zero]
    exact sharp.twos h bal
private lemma shifted_mass_bound [NeZero M] (board : Board A) (sharp : Sharp A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card)
    (nonzero : z ≠ 0) (pos : ∀ i ∈ s, 1 ≤ (U i).card) (e : ℚ) (he : e = 0 ∨ e = 3/512) :
    (∑ i ∈ s, mass (U i).card (V i).card) ≤
      67/256 + e - e*(atRank s U 2).card + (1/3-67/256)*(atRank s U 1).card := by
  by_cases some : (atRank s U 1).Nonempty
  · have one : (atRank s U 1).card = 1 :=
      Nat.le_antisymm (atRank_one board h bal) (card_pos.mpr some)
    have two : ((atRank s U 2).card:ℚ) ≤ 1 := by exact_mod_cast atRank_next board h bal some
    have third := h.balanced_strict board bal nonzero
    rw [one,Nat.cast_one]
    rcases he with rfl|rfl <;> linarith
  · have big (i : Inventory M) (hi : i ∈ s) : 2 ≤ (U i).card := by
      have h := pos i hi
      by_contra! h'
      exact some ⟨i,mem_filter.mpr ⟨hi,by omega⟩⟩
    rw [not_nonempty_iff_eq_empty.mp some,card_empty,Nat.cast_zero,mul_zero,add_zero]
    exact sharp.bound h bal big e he
end
end FormalExchange
end

section
namespace FormalCenters
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}
variable {i j : Inventory M}
private def rise : Tags := fun m k => 3 ≤ m ∧ m ≤ 4 ∧ 2 ≤ k ∧ k ≤ 3 ∧ k < m
private abbrev flat (A : Finset (ZMod M)) (g : ZMod M) := family A g (band 4 4)
private abbrev marked (A : Finset (ZMod M)) (g : ZMod M) := family A g (band 3 2)
private def wt (A : Finset (ZMod M)) (g : ZMod M) (i : Inventory M) : ℚ :=
  if i ∈ marked A g then 2 else 1
private lemma wt_pos (A : Finset (ZMod M)) (g : ZMod M) (i : Inventory M) :
    0 ≤ wt A g i := by unfold wt; split <;> norm_num
private lemma flat_fixed (A : Finset (ZMod M)) (g : ZMod M) :
    Fixed A (flat A g) Prod.fst Prod.snd (-(4*g)) where
  toRows := rows_A A g _
  shift i hi := by
    have e := (mem_band.mp hi).2.displacement
    norm_num [zsmul_eq_mul] at e
    exact e
private lemma flat_balanced (hi : i ∈ flat A g) : i.1.card = i.2.card :=
  Nat.add_left_cancel (mem_band.mp hi).2.size
private lemma flat_pos (h : Anchor A g) (hi : i ∈ flat A g) : 1 ≤ i.1.card := by
  by_contra! p
  have a := flat_balanced hi
  have e := (flat_fixed A g).shift i hi
  rw [card_eq_zero.mp (show i.1.card = 0 by omega),card_eq_zero.mp (show i.2.card = 0 by omega)] at e
  simp [disp,h.nz] at e
private lemma marked_props (h : Anchor A g) (hi : i ∈ marked A g) :
    1 ≤ i.1.card ∧ i.2.card = i.1.card + 1 ∧ disp i.1 i.2 = -(4*g) := by
  have r := (mem_band.mp hi).2
  have s := r.size
  have d := r.displacement
  norm_num [zsmul_eq_mul] at d
  refine ⟨?_,by omega,d⟩
  by_contra! p
  obtain ⟨x,hx⟩ := card_eq_one.mp (show i.2.card = 1 by omega)
  have xA := (rows_A A g (band 3 2)).neg _ hi (show x ∈ i.2 by simp [hx])
  rw [card_eq_zero.mp (show i.1.card = 0 by omega),hx] at d
  have same : x = 4*g := by simpa [disp] using d
  exact h.four (same ▸ xA)
private lemma rise_others (hi : i ∈ family A g rise) (unmarked : i ∉ marked A g) :
    (i.2.card = i.1.card + 1 ∧ disp i.1 i.2 = -(5*g)) ∨ i.2.card = i.1.card + 2 := by
  obtain ⟨di,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  have s := r.size
  have diff : ¬(m = 3 ∧ k = 2) := fun p => unmarked (mem_family.mpr ⟨di,m,k,p,r⟩)
  by_cases e : k = 2
  · exact .inr (by omega)
  · have m4 : m = 4 := by omega
    have k3 : k = 3 := by omega
    subst m k
    have d := r.displacement
    norm_num [zsmul_eq_mul] at d
    exact .inl ⟨by omega,d⟩
private lemma rise_cross (h : Anchor A g) (hv : Valid A) :
    Crossing (family A g rise) Prod.fst Prod.snd :=
  family_cross h hv (by unfold rise; intros; omega)
private lemma rise_pin (h : Anchor A g) (hv : Valid A) (hj : j ∈ flat A g) (one : j.1.card = 1) :
    ∃ a, ∀ i ∈ family A g rise, a ∈ i.2 := by
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  refine ⟨a,?_⟩
  intro i hi
  obtain ⟨_,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  by_contra hn
  have d : Disjoint j.1 i.2 := by simp [ha,hn]
  have := ((mem_band.mp hj).2.force h hv r (by omega) (by omega) d).2.1
  omega
private lemma rise_pos (h : Anchor A g) (hv : Valid A) (hj : j ∈ flat A g)
    (hi : i ∈ family A g rise) (gain : i.2.card = i.1.card + 1) : 1 ≤ i.1.card := by
  by_cases hi' : i ∈ marked A g
  · exact (marked_props h hi').1
  obtain ⟨di,m,k,ty,r⟩ := mem_family.mp hi
  unfold rise at ty
  have s := r.size
  have diff : ¬(m = 3 ∧ k = 2) := fun p => hi' (mem_family.mpr ⟨di,m,k,p,r⟩)
  by_contra! p
  have d : Disjoint i.1 j.2 := by rw [card_eq_zero.mp (show i.1.card = 0 by omega)]; simp
  have := (r.force h hv (mem_band.mp hj).2 (by omega) (by omega) d).2.1
  omega
private lemma cover_high (A : Finset (ZMod M)) (g : ZMod M) {S T : Finset (ZMod M)} {m k : ℕ}
    (r : Rule A g m k S T) (big : 2 ≤ k) (short : m ≤ 4) (high : highTag m k) :
    5 - (m:ℚ) ≤ cover (flat A g) (unitWt M) S + cover (family A g rise) (wt A g) S := by
  unfold highTag at high
  by_cases eq : k = 4
  · have four : m = 4 := by omega
    subst m k
    norm_num
    exact le_add_of_le_of_nonneg
      (cover_rule unitWt_pos (r.member (tags:=band 4 4) ⟨rfl,rfl⟩))
      (cover_nonneg _ _ (wt_pos A g))
  · have hr : rise m k := by unfold rise; omega
    have hit := cover_rule (wt_pos A g) (r.member hr)
    refine le_add_of_nonneg_of_le (cover_nonneg _ _ unitWt_pos) (le_trans ?_ hit)
    by_cases three : m = 3
    · have hC := r.member (tags:=band 3 2) ⟨three,by omega⟩
      rw [wt,if_pos hC,three]
      norm_num
    · have four : m = 4 := by omega
      rw [four,wt]
      split <;> norm_num
end
end FormalCenters
end

section
open Finset Arxiv.«2607.08366» Research.Modulus Research.Modulus.SignedRows FormalExchange FormalCenters

private theorem valid_iff_isValidMod {N : ℕ} {A : Finset (ZMod N)} : Valid A ↔ IsValidMod A := by
  constructor <;> intro hv w hlen hsum
  · exact hv w hlen (by simpa only [nsmul_eq_mul] using hsum)
  · exact hv w hlen (by simpa only [nsmul_eq_mul] using hsum)

private lemma budget_high' {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {g : ZMod M}
    (h : Anchor A g) (board : Board A)
    (hbal : ∀ {s : Finset (Inventory M)} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card ∧ 2 ≤ i.1.card) →
      (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 67 / 256)
    (hgen : measure (family A g rise) (wt A g) ≤ 135 / 232)
    (hpin : ∀ i ∈ flat A g, i.1.card = 1 → measure (family A g rise) (wt A g) ≤ 1 / 2)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f highTag (27 / 32) := by
  refine ⟨fun S => cover (flat A g) (unitWt M) S.val + cover (family A g rise) (wt A g) S.val,
    fun _ => add_nonneg (cover_nonneg _ _ unitWt_pos) (cover_nonneg _ _ (wt_pos A g)), ?_,
    fun _ _ _ r _ b t u => cover_high A g r b t u⟩
  rw [sum_add_distrib, sum_cover (family_rows ..), sum_cover (family_rows ..), ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [measure_unit]
  have bal (i : Inventory M) (hi : i ∈ flat A g) := flat_balanced hi
  by_cases one : ∃ i ∈ flat A g, i.1.card = 1
  · obtain ⟨i, hi, e⟩ := one
    have first := (flat_fixed A g).balanced_strict board bal (neg_ne_zero.mpr h.nz)
    linarith [hpin i hi e]
  · have big (i : Inventory M) (hi : i ∈ flat A g) : 2 ≤ i.1.card := by
      have := flat_pos h hi
      have : i.1.card ≠ 1 := fun e => one ⟨i, hi, e⟩
      omega
    have ff := flat_fixed A g
    have first : ∑ i ∈ flat A g, mass i.1.card i.2.card ≤ 67 / 256 :=
      hbal (fun i hi => ⟨ff.pos i hi, ff.neg i hi, ff.disj i hi, ff.shift i hi, bal i hi, big i hi⟩)
    linarith [hgen]

private lemma budget_exclusion' {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {g : ZMod M}
    (h : Anchor A g) (board : Board A)
    (hbal : ∀ {s : Finset (Inventory M)} {z : ZMod M},
      (∀ i ∈ s, i.1 ⊆ A ∧ i.2 ⊆ A ∧ Disjoint i.1 i.2 ∧ i.1.val.sum - i.2.val.sum = z ∧ i.1.card = i.2.card ∧ 2 ≤ i.1.card) →
      (∑ i ∈ s, (1 : ℚ) / 2 ^ (i.1.card + i.2.card)) ≤ 67 / 256)
    (hgen : measure (family A g rise) (wt A g) ≤ 135 / 232)
    (hpin : ∀ i ∈ flat A g, i.1.card = 1 → measure (family A g rise) (wt A g) ≤ 1 / 2)
    (data : LowOutputs A g ∨ ∃ y z, Three A g y z) : 2 ^ A.card ≤ M := by
  obtain ⟨f, d, pos, gaps, size, _⟩ :=
    exterior_gaps board.valid h.one (ext_sub A g) (anchor_not_ext A g)
  obtain ⟨L, lp, ls, low⟩ := budget_low h board.valid data f
  obtain ⟨H, hp, hs, high⟩ := budget_high' h board hbal hgen hpin f
  have point (S : Mask (exterior A g)) (_ : S ∈ univ) : 5 ≤ (d S : ℚ) + (L S + H S) := by
    have l := lp S
    have u := hp S
    by_cases small : d S ≤ 4
    · obtain ⟨p, k, b, r⟩ := rule_of_gap h board.valid (mem_powerset.mp S.prop)
        (mem_powerset.mp (f S).prop) (pos S) (gaps S)
      rcases le_or_gt (2 * d S) (3 + k) with le | lt
      · linarith [low S (d S) k r p b small le]
      · linarith [high S (d S) k r p b small lt]
    · have ge : (5 : ℚ) ≤ d S := by exact_mod_cast (show 5 ≤ d S by omega)
      linarith
  have full := sum_le_sum point
  rw [sum_const, card_univ, nsmul_eq_mul, cube_size, sum_add_distrib, sum_add_distrib] at full
  have top : (∑ S, (d S : ℚ)) ≤ (M : ℚ) := by exact_mod_cast size
  have lower : (2 : ℚ) ^ A.card ≤ M := by
    rw [← h.ext_size, pow_add]
    linarith
  exact_mod_cast lower

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H2_R1.H2 := by
  intro M _ A hrb hvm hinj short hno4
  have board : Board A := ⟨valid_iff_isValidMod.mpr hvm, fun x hx y hy e => hinj x hx y hy e⟩
  have excl : ∀ c : ZMod M, 6 ≤ (domain A c).card →
      (7 ≤ (domain A c).card ∨ 3 ≤ (starts A c).card) → False := by
    intro c size many
    have sub := shift_board board c
    obtain ⟨g, hg, data⟩ := choose_anchor sub (short_at_six board hno4 size).translate
      (by rwa [shift_domain_zero, shift_size])
      (by rwa [shift_domain_zero, shift_starts_zero, shift_size, shift_size])
    have rb := hrb (valid_iff_isValidMod.mp sub.valid) (fun x hx y hy e => sub.double x hx y hy e)
    have hr := rows_A (shift A c) g rise
    have hw := rb.2 (C := marked (shift A c) g) (z := -(4 * g)) (z' := -(5 * g))
      (fun i hi => ⟨hr.pos i hi, hr.neg i hi, hr.disj i hi⟩)
      (rise_cross hg sub.valid) (fun _ _ => marked_props hg) (fun _ hi => rise_others hi)
    have hgen : measure (family (shift A c) g rise) (wt (shift A c) g) ≤ 135 / 232 := hw.1
    have hpin : ∀ i ∈ flat (shift A c) g, i.1.card = 1 →
        measure (family (shift A c) g rise) (wt (shift A c) g) ≤ 1 / 2 :=
      fun i hi one => hw.2 (rise_pin hg sub.valid hi one) (fun _ hj => rise_pos hg sub.valid hi hj)
    have := budget_exclusion' hg sub rb.1 hgen hpin data
    rw [shift_size] at this
    omega
  constructor
  · intro c
    by_contra! h
    exact excl c (by change 6 ≤ (A.filter (fun x => x + x - c ∈ A)).card; omega)
      (.inl (by change 7 ≤ (A.filter (fun x => x + x - c ∈ A)).card; omega))
  · intro c size
    by_contra! h
    exact excl c (by change 6 ≤ (A.filter (fun x => x + x - c ∈ A)).card; omega)
      (.inr (by change 3 ≤ ((A.filter (fun x => x + x - c ∈ A)).filter (fun b => b + b - c ∈ A.filter (fun x => x + x - c ∈ A))).card; omega))

end
