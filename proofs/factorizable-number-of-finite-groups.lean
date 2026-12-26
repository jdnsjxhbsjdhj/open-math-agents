import OMAStatements.S_factorizable_number_of_finite_groups

/-!
# A finite group with intermediate factorizable number

M. H. Hooshmand, MathOverflow 518284
https://mathoverflow.net/questions/518284/the-factorizable-number-of-finite-groups-and-related-question

Credit: @Cameron-Lyons

Take the group on F₈ × F₈ × C₇ with multiplication
(a,b,i)(x,y,j) = (a + tⁱx, b + t³ⁱy + a(tⁱx)², i+j).
The candidate group and the order of the obstructed factors were suggested
in the earlier project note by @Cameron-Lyons.

Its order is 448 = 2⁶ · 7. We give explicit witnesses for all 75 ordered
five-factor decompositions. Hence 5 ≤ k₀(G) ≤ 6, as proved in five_bounds.
For the upper bound we exclude the ordering (2,2,2,2,2,7,2). This suffices
for both strict inequalities without computing the maximum itself.

The proof of the obstruction normalizes the endpoints. If the first is
an involution, projection onto the affine group gives a contradiction by
successive cancellation. In the other case we examine each fixed output
exponent. The first coordinate of the transversal must have the form
c + tᵏd. A change of coordinates makes it zero. Sums in characteristic
two then rule out the remaining central labels.
-/

/-! ## The field and the group -/

namespace Tiles

/-- Binary coordinates for the field with eight elements, in the basis
`1, t, t²` with `t³ = 1 + t`. -/
def F := Fin 8
def f (i : ℕ) : F := (⟨i % 8, Nat.mod_lt i (by decide)⟩ : Fin 8)
def num (x : F) : ℕ := (x : Fin 8).val
instance : DecidableEq F := inferInstanceAs (DecidableEq (Fin 8))
instance : Fintype F := inferInstanceAs (Fintype (Fin 8))
instance : Zero F := ⟨f 0⟩
instance : One F := ⟨f 1⟩
instance : Neg F := ⟨id⟩
instance : Add F := ⟨fun x y => f (num x ^^^ num y)⟩
/- Entry i occupies bits 3i through 3i+2. The tables below are used for multiplication,
inversion, and the seven powers of t. Their field and action laws are checked below. -/
def tab (n i : ℕ) : F := f ((n >>> (3*i)) &&& 7)
instance : Mul F := ⟨fun x y => tab 0x73157889d3f0cfa868356ee0467b98bcbd10fac688000000 (8*num x + num y)⟩
instance : Inv F := ⟨fun x => tab 0x8d7d48 (num x)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
instance : Field F :=
  Field.ofMinimalAxioms F (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨0,1,by decide⟩
instance : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by decide)
@[simp] theorem cancel₂ (x : F) : x + x = 0 := by
  exact (show ∀ x : F, x + x = 0 by decide +kernel) x
@[simp] theorem negF (x : F) : -x = x := rfl
@[simp] theorem subF (x y : F) : x - y = x + y := rfl
theorem sqSum (x y : F) : (x+y)^2 = x^2+y^2 := by
  exact (show ∀ x y : F, (x+y)^2 = x^2+y^2 by decide +kernel) x y
abbrev K := Fin 7
/-- The action of the cyclic complement on the first coordinate. -/
def t (k : K) : F := tab 0x17e711 k.val
@[simp] theorem t_zero : t 0 = 1 := by decide
theorem t_add (i j : K) : t (i+j) = t i * t j :=
  (show ∀ i j : K, t (i+j) = t i * t j by decide +kernel) i j
@[simp] theorem t_ne (i : K) : t i ≠ 0 := (show ∀ i : K, t i ≠ 0 by decide +kernel) i
theorem t_inj : Function.Injective t := by
  exact (show ∀ i j : K, t i = t j → i = j by decide +kernel)
theorem t_surj (x : F) (h : x ≠ 0) : ∃ i, t i = x :=
  (show ∀ y : F, y ≠ 0 → ∃ i, t i = y by decide +kernel) x h
@[simp] theorem t_inv (i : K) : t (-i) * t i = 1 := by rw [← t_add, neg_add_cancel, t_zero]

structure E where
  a : F
  b : F
  k : K
deriving DecidableEq, Fintype

theorem E.ext {x y : E} (ha : x.a = y.a) (hb : x.b = y.b) (hk : x.k = y.k) :
    x = y := by
  cases x
  cases y
  simp_all only

instance : One E := ⟨⟨0,0,0⟩⟩
instance : Mul E := ⟨fun x y =>
  ⟨x.a + t x.k * y.a, x.b + t x.k ^ 3 * y.b + x.a * (t x.k * y.a)^2, x.k + y.k⟩⟩
instance : Inv E := ⟨fun x =>
  ⟨t (-x.k) * x.a, t (-x.k)^3 * (x.b+x.a^3), -x.k⟩⟩
@[simp] theorem one_a : (1 : E).a = 0 := rfl
@[simp] theorem one_b : (1 : E).b = 0 := rfl
@[simp] theorem one_k : (1 : E).k = 0 := rfl
@[simp] theorem mul_a (x y : E) : (x*y).a = x.a + t x.k * y.a := rfl
@[simp] theorem mul_b (x y : E) :
    (x*y).b = x.b + t x.k ^ 3 * y.b + x.a * (t x.k * y.a)^2 := rfl
@[simp] theorem mul_k (x y : E) : (x*y).k = x.k + y.k := rfl
@[simp] theorem inv_a (x : E) : (x⁻¹).a = t (-x.k) * x.a := rfl
@[simp] theorem inv_b (x : E) : (x⁻¹).b = t (-x.k)^3 * (x.b+x.a^3) := rfl
@[simp] theorem inv_k (x : E) : (x⁻¹).k = -x.k := rfl
instance : Group E where
  one_mul x := by apply E.ext <;> simp
  mul_one x := by apply E.ext <;> simp
  mul_assoc x y z := by
    apply E.ext <;> simp only [mul_a,mul_b,mul_k,t_add,sqSum,mul_add,mul_pow]
    · ring
    · ring
    · exact add_assoc x.k y.k z.k
  inv_mul_cancel x := by
    apply E.ext
    · simp
    · simp only [mul_b,one_b,inv_b,inv_k,inv_a]
      rw [show t (-x.k)^3 * (x.b+x.a^3) + t (-x.k)^3 * x.b =
        t (-x.k)^3 * (x.b+x.b+x.a^3) by ring]
      rw [cancel₂, zero_add, ← mul_pow, show (3 : ℕ) = 2+1 by rfl, pow_succ', cancel₂]
    · simp

theorem e_card : Nat.card E = 448 := by
  rw [Nat.card_eq_fintype_card]
  let e : E ≃ F × F × K := ⟨fun x => (x.a,x.b,x.k),fun x => ⟨x.1,x.2.1,x.2.2⟩,
    fun _ => rfl,fun _ => rfl⟩
  have h : Fintype.card F = 8 := Fintype.card_fin 8
  rw [Fintype.card_congr e, Fintype.card_prod,Fintype.card_prod,h,Fintype.card_fin]

end Tiles

/-! ## Binary choices in an ordered product -/

namespace Tiles

abbrev I := Bool × Bool × Bool × Bool

def pick (g : E) (i : Bool) : E := if i then g else 1
@[simp] theorem pick_false (g : E) : pick g false = 1 := rfl
@[simp] theorem pick_true (g : E) : pick g true = g := rfl

def block (p q r s : E) (i : I) : E :=
  pick p i.1 * pick q i.2.1 * pick r i.2.2.1 * pick s i.2.2.2

/-- The middle four binary choices, between the first set and the seven-element set. -/
def Exact (u p q r s : E) (b : K → E) (v : E) : Prop :=
  Function.Bijective (fun z : Bool × I × K × Bool =>
    pick u z.1 * block p q r s z.2.1 * b z.2.2.1 * pick v z.2.2.2)

def Endpoints (u v : E) : Prop :=
  (u.a = 1 ∧ u.k = 0 ∧ v = ⟨0,1,0⟩) ∨
  (u = ⟨0,1,0⟩ ∧ v.a = 1 ∧ v.k = 0)

end Tiles

/-! ## All ordered five-factor decompositions -/

namespace Tiles
namespace Pos

open scoped Pointwise

/-!
Six products of subsets cover the group. Grouping consecutive factors into
five blocks and optionally reversing the order by inversion gives every desired shape.
We certify coverage by computing the union of the singleton bit masks of the
products. The bit positions are the mixed-radix coordinates of `E`.
-/

def code (g : E) : ℕ := num g.a + 8 * num g.b + 64 * g.k.val

theorem code_lt (g : E) : code g < 448 := by
  unfold code num
  omega

theorem code_inj : Function.Injective code := by
  intro x y h
  unfold code num at h
  apply E.ext <;> apply Fin.ext <;> omega

/-- Start at `x` and multiply on the right by a choice from each successive list. -/
def mask (L : List (List E)) : E → ℕ :=
  L.foldr (fun S m x => S.foldr (fun y n => m (x * y) ||| n) 0) (fun x => 2 ^ code x)

theorem fold_hit (S : List E) (m : E → ℕ) (i : ℕ)
    (h : (S.foldr (fun y n => m y ||| n) 0).testBit i = true) :
    ∃ y ∈ S, (m y).testBit i = true := by
  induction S with
  | nil => simp at h
  | cons y S ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨y, List.mem_cons_self, h⟩
    · obtain ⟨z, hz, h⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, h⟩

theorem mask_hit (L : List (List E)) (x g : E)
    (h : (mask L x).testBit (code g) = true) :
    ∃ y ∈ (L.map List.toFinset).prod, x * y = g := by
  induction L generalizing x with
  | nil =>
    simp [mask, Nat.testBit_two_pow] at h
    exact ⟨1, by simp, by rw [mul_one, code_inj h]⟩
  | cons S L ih =>
    obtain ⟨y, hy, hm⟩ := fold_hit S (fun z => mask L (x * z)) (code g) h
    obtain ⟨z, hz, hxyz⟩ := ih (x * y) hm
    rw [List.map_cons, List.prod_cons]
    exact ⟨y * z, Finset.mem_mul.mpr ⟨y, List.mem_toFinset.mpr hy, z, hz, rfl⟩,
      by rw [← mul_assoc, hxyz]⟩

def Supports (s : List ℕ) : Prop :=
  ∃ L : List (Finset E), L.map Finset.card = s ∧ ∀ g : E, g ∈ L.prod

theorem full (L : List (List E)) {s : List ℕ}
    (hs : (L.map List.toFinset).map Finset.card = s)
    (h : mask L 1 = 2 ^ 448 - 1) : Supports s := by
  refine ⟨_, hs, fun g => ?_⟩
  obtain ⟨y, hy, he⟩ := mask_hit L 1 g (by
    rw [h, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (code_lt g))
  rw [one_mul] at he
  exact he ▸ hy

/- The first two products use bases of the two field coordinates and the
cyclic complement. The third uses factors of sizes 4, 7 and 2. Three more
products in Five.seed_support use these building blocks and a transversal. -/
def zz (n : ℕ) : List E := [1, ⟨0, f n, 0⟩]
def aa (n : ℕ) : List E := [1, ⟨f n, 0, 0⟩]
def cyclic : List E := [1, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩, ⟨0, 0, 6⟩]
def four : List E := [1, ⟨f 7, 0, 1⟩, ⟨f 2, 0, 2⟩, ⟨f 3, 0, 4⟩]
def seven : List E := [1, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨1, 0, 5⟩, ⟨1, 0, 6⟩]

def cyclicLast := [zz 1, zz 2, zz 4, aa 1, aa 2, aa 4, cyclic]
def cyclicMiddle := [zz 1, zz 2, zz 4, cyclic, aa 1, aa 2, aa 4]
def specialLeft := [four, zz 1, zz 2, zz 4, seven, aa 1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem cyclicLast_ok : mask cyclicLast 1 = 2 ^ 448 - 1 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem cyclicMiddle_ok : mask cyclicMiddle 1 = 2 ^ 448 - 1 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem specialLeft_ok : mask specialLeft 1 = 2 ^ 448 - 1 := by decide +kernel

theorem card_bound (L : List (Finset E)) : L.prod.card ≤ (L.map Finset.card).prod := by
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact Finset.card_mul_le.trans (Nat.mul_le_mul_left _ ih)

end Pos
end Tiles

namespace Tiles
open OMA.S_factorizable_number_of_finite_groups

namespace Five
open Pos
open scoped Pointwise

def transversal : List E :=
  [1, ⟨f 2, 0, 1⟩, ⟨0, f 2, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 1, 5⟩, ⟨0, f 2, 6⟩]

def shifted := [aa 4, aa 2, aa 1, [1, ⟨0, 0, 2⟩], transversal, zz 1, zz 2]
def fourThird := [zz 1, zz 2, four, zz 5, seven, aa 1]
def fourFourth := [zz 1, zz 2, zz 4, four, seven, aa 1]

def seeds : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 2, 7], [2, 2, 2, 7, 2, 2, 2], [2, 2, 2, 2, 7, 2, 2],
   [4, 2, 2, 2, 7, 2], [2, 2, 4, 2, 7, 2], [2, 2, 2, 4, 7, 2]]

theorem seed_support {s : List ℕ} (hs : s ∈ seeds) : Supports s := by
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact full cyclicLast (by decide +kernel) cyclicLast_ok
  · exact full cyclicMiddle (by decide +kernel) cyclicMiddle_ok
  · exact full shifted (by decide +kernel) (by decide +kernel)
  · exact full specialLeft (by decide +kernel) specialLeft_ok
  · exact full fourThird (by decide +kernel) (by decide +kernel)
  · exact full fourFourth (by decide +kernel) (by decide +kernel)

/-- Recursively take one part and the remaining total from a finite set of splits. -/
def decompose (splits : ℕ → Finset (ℕ × ℕ)) (unit : ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = unit then {[]} else ∅
  | k + 1, n => (splits n).biUnion fun p =>
      (decompose splits unit k p.2).image (p.1 :: ·)

/-- Ordered multiplicative factorizations into integers greater than one. -/
def factorizations := decompose (fun n => n.divisorsAntidiagonal.filter (fun p => 1 < p.1)) 1

/-- Positive block lengths with a prescribed sum. -/
def cuts := decompose (fun n => (Finset.range n).image (fun i => (i + 1, n - (i + 1)))) 0

theorem mem_factorizations {s : List ℕ} {k n : ℕ} :
    s ∈ factorizations k n ↔ s.length = k ∧ s.prod = n ∧ ∀ a ∈ s, 1 < a := by
  unfold factorizations
  induction k generalizing s n with
  | zero =>
    cases s <;> by_cases h : n = 1 <;> simp [decompose, h, eq_comm]
  | succ k ih =>
    rw [decompose]
    cases s with
    | nil => simp
    | cons a s =>
      simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisorsAntidiagonal,
        Finset.mem_image, ih, Prod.exists, List.cons.injEq, List.length_cons, Nat.succ.injEq,
        List.prod_cons, List.forall_mem_cons]
      constructor
      · rintro ⟨b, m, ⟨⟨hm, _⟩, hb⟩, t, ⟨ht, rfl, hu⟩, rfl, rfl⟩
        exact ⟨ht, hm, hb, hu⟩
      · rintro ⟨hs, rfl, ha, hu⟩
        have hp := List.prod_pos (s := s) (fun i hi => Nat.zero_lt_of_lt (hu i hi))
        exact ⟨a, s.prod, ⟨⟨rfl, (Nat.mul_pos (Nat.zero_lt_of_lt ha) hp).ne'⟩, ha⟩,
          s, ⟨hs, rfl, hu⟩, rfl, rfl⟩

/-- The same operation groups sizes in ℕ and pointwise products in Finset E. -/
def blocks {M : Type} [Monoid M] (d : List ℕ) (s : List M) : List M :=
  (d.splitLengths s).map List.prod

/-- A seed and a partition into five consecutive blocks, in either orientation. -/
abbrev Certified (t : List ℕ) : Prop :=
  ∃ s ∈ seeds, ∃ d ∈ cuts 5 s.length, s.prod = 448 ∧ s.length = d.sum ∧
    (blocks d s = t ∨ (blocks d s).reverse = t)

theorem count : (factorizations 5 448).card = 75 := by decide +kernel

theorem complete : ∀ t ∈ factorizations 5 448, Certified t := by decide +kernel

/-- In a product attaining the cardinality bound, every consecutive
block also attains it. Apply this at the first cut and recurse on the tail. -/
theorem block_cards (d : List ℕ) (L : List (Finset E))
    (he : (L.map Finset.card).prod ≤ L.prod.card) (hp : 0 < L.prod.card) :
    (blocks d L).map Finset.card = blocks d (L.map Finset.card) := by
  induction d generalizing L with
  | nil => rfl
  | cons i d ih =>
    rw [← List.prod_take_mul_prod_drop (L.map Finset.card) i, ← List.map_take,
        ← List.map_drop, ← List.prod_take_mul_prod_drop L i] at he
    rw [← List.prod_take_mul_prod_drop L i] at hp
    have hs := he.trans Finset.card_mul_le
    have hpos := hp.trans_le Finset.card_mul_le
    have hl := card_bound (L.take i)
    have hr := card_bound (L.drop i)
    have ha := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hr).trans hs)
      (Nat.pos_of_mul_pos_left hpos)
    have hb := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hl).trans hs)
      (Nat.pos_of_mul_pos_right hpos)
    simp only [blocks, List.splitLengths_cons, List.map_cons, ← List.map_take, ← List.map_drop]
    exact congrArg₂ List.cons (le_antisymm hl ha) (ih _ hb (Nat.pos_of_mul_pos_left hpos))

theorem group_support {s d : List ℕ} (h : Supports s) (hp : s.prod = 448)
    (hd : s.length ≤ d.sum) : Supports (blocks d s) := by
  obtain ⟨L, rfl, hc⟩ := h
  have he : L.prod.card = 448 := by
    rw [Finset.eq_univ_of_forall hc, Finset.card_univ, ← Nat.card_eq_fintype_card, e_card]
  have hpos : 0 < L.prod.card := he.symm ▸ (by decide : 0 < 448)
  refine ⟨blocks d L, block_cards d L (by rw [he, hp]) hpos, fun g => ?_⟩
  rw [List.length_map] at hd
  rw [blocks, ← List.prod_flatten, List.flatten_splitLengths L d hd]
  exact hc g

theorem inv_mem {L : List (Finset E)} {g : E} (h : g ∈ L.prod) :
    g⁻¹ ∈ (L.map (·⁻¹)).reverse.prod := by
  induction L generalizing g with
  | nil => simp_all
  | cons A L ih =>
    rw [List.prod_cons] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp h
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, mul_inv_rev]
    exact Finset.mem_mul.mpr ⟨_, ih hy, _, Finset.mem_inv.mpr ⟨x, hx, rfl⟩, rfl⟩

theorem reverse_support {s : List ℕ} (h : Supports s) : Supports s.reverse := by
  obtain ⟨L, rfl, hc⟩ := h
  refine ⟨(L.map (·⁻¹)).reverse, ?_, fun g => ?_⟩
  · simp only [List.map_reverse, List.map_map, Function.comp_def, Finset.card_inv]
  · simpa only [inv_inv] using inv_mem (hc g⁻¹)

/-- Extract a choice of one element per factor, in the indexed order. -/
theorem select {k : ℕ} (A : Fin k → Finset E) {g : E} (hg : g ∈ (List.ofFn A).prod) :
    ∃ x : Fin k → E, (∀ i, x i ∈ A i) ∧ (List.ofFn x).prod = g := by
  induction k generalizing g with
  | zero =>
    have h : g = 1 := by simpa using hg
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [h]⟩
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨xs, hxs, rfl⟩ := ih (fun i => A i.succ) hy
    refine ⟨Fin.cons x xs, ?_, by rw [List.ofFn_cons, List.prod_cons]⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ j => simpa using hxs j

theorem realize {k : ℕ} {a : Fin k → ℕ} (h : Supports (List.ofFn a)) :
    HasFactorization E a := by
  obtain ⟨L, hl, hg⟩ := h
  have hlen : L.length = k := by simpa using congrArg List.length hl
  subst k
  refine ⟨L.get, ?_, fun g => select _ ?_⟩
  · have e : List.ofFn (Finset.card ∘ L.get) = List.ofFn a := by
      rw [← List.map_ofFn, List.ofFn_get, hl]
    exact congrFun (List.ofFn_injective e)
  · simpa only [List.ofFn_get] using hg g

theorem supported {t : List ℕ} (h : Certified t) : Supports t := by
  obtain ⟨s, hs, d, _, hp, hd, he⟩ := h
  have hg := group_support (seed_support hs) hp hd.le
  rcases he with rfl | rfl
  · exact hg
  · exact reverse_support hg

end Five

/-- Every ordered five-term factorization of 448 occurs in the group. -/
theorem positive_five : IsFactorizable E 5 := by
  refine Or.inr ⟨by decide, fun a ha hp => ?_⟩
  apply Five.realize
  apply Five.supported
  apply Five.complete
  rw [Five.mem_factorizations, List.length_ofFn, List.prod_ofFn, hp, e_card]
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
  exact ha j

end Tiles

/-! ## Reduction of a seven-factor decomposition to two endpoint cases -/

namespace Tiles

/-- A product of these sizes is exact once it covers the group. -/
theorem normExact {u p q r s : E} {b : K → E} {v : E}
    (hc : ∀ g : E, ∃ (i : Bool) (l : I) (j : K) (m : Bool),
      pick u i * block p q r s l * b j * pick v m = g) :
    Exact u p q r s b v := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro g
    obtain ⟨i, l, j, m, h⟩ := hc g
    exact ⟨(i,l,j,m), h⟩
  · rw [← Nat.card_eq_fintype_card (α := E), e_card]
    simp [I, K]

/-- Carry the common right multiplier to the next set. -/
theorem normPair (c : E) {A : Finset E} (ha : A.card = 2) :
    ∃ u d : E, ∀ x ∈ A, ∃ i, c * x = pick u i * d := by
  obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp ha
  refine ⟨c * y * (c * x)⁻¹, c * x, ?_⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ⟨false, (one_mul _).symm⟩
  · exact ⟨true, (inv_mul_cancel_right _ _).symm⟩

theorem normStep {c x y d z w : E} (h : c * x = y * d) (h' : d * z = w) :
    c * (x * z) = y * w := by rw [← mul_assoc, h, mul_assoc, h']

/-- Move the first five common multipliers into the seven-element set.
The last common multiplier is removed by targeting its right translate. -/
theorem normExtract (h : OMA.S_factorizable_number_of_finite_groups.IsFactorizable E 7) :
    ∃ (u p q r s : E) (b : K → E) (v : E), Exact u p q r s b v := by
  let a : Fin 7 → ℕ := ![2,2,2,2,2,7,2]
  obtain ⟨A, hA, cover⟩ := (h.resolve_left (by decide)).2 a
    (by unfold a; decide) (by rw [Fin.prod_univ_seven, e_card]; unfold a; decide)
  obtain ⟨u, c₁, hu⟩ := normPair 1 (hA 0)
  obtain ⟨p, c₂, hp⟩ := normPair c₁ (hA 1)
  obtain ⟨q, c₃, hq⟩ := normPair c₂ (hA 2)
  obtain ⟨r, c₄, hr⟩ := normPair c₃ (hA 3)
  obtain ⟨s, c₅, hs⟩ := normPair c₄ (hA 4)
  obtain ⟨v, d, hv⟩ := normPair 1 (hA 6)
  let e : K ≃ ↥(A 5) := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hA 5))).symm
  refine ⟨u, p, q, r, s, fun j => c₅ * (e j).val, v, normExact ?_⟩
  intro g
  obtain ⟨x, hx, hg⟩ := cover (g * d)
  obtain ⟨i₀, h₀⟩ := hu _ (hx 0)
  obtain ⟨i₁, h₁⟩ := hp _ (hx 1)
  obtain ⟨i₂, h₂⟩ := hq _ (hx 2)
  obtain ⟨i₃, h₃⟩ := hr _ (hx 3)
  obtain ⟨i₄, h₄⟩ := hs _ (hx 4)
  obtain ⟨i₆, h₆⟩ := hv _ (hx 6)
  refine ⟨i₀, (i₁,i₂,i₃,i₄), e.symm ⟨x 5, hx 5⟩, i₆, ?_⟩
  have h₅ : c₅ * (x 5 * x 6) = c₅ * x 5 * (pick v i₆ * d) := by
    rw [← h₆, one_mul, mul_assoc]
  have ht := normStep h₀ (normStep h₁ (normStep h₂ (normStep h₃ (normStep h₄ h₅))))
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hg
  rw [one_mul] at ht
  have he := ht.symm.trans hg
  simp only [← mul_assoc] at he
  simpa only [block, Equiv.apply_symm_apply, ← mul_assoc] using mul_right_cancel he

/-- Alternating complementary values around an odd cycle force equality. -/
theorem normOdd {α : Type} (τ : α → α) (x : α)
    (h₇ : τ (τ (τ (τ (τ (τ (τ x)))))) = x) (f : α → ℕ) (c : ℕ)
    (h : ∀ y, f y + f (τ y) = c) : f x + f x = c := by
  have h₂ (y : α) : f (τ (τ y)) = f y := by
    have := h y
    have := h (τ y)
    omega
  have he : f (τ x) = f x := by
    calc
      _ = f (τ (τ (τ (τ (τ (τ (τ x))))))) := by rw [h₂, h₂, h₂]
      _ = f x := by rw [h₇]
  simpa only [he] using h x

def normCount {α : Type} [Fintype α] (f : α → K) (x : K) : ℕ :=
  ∑ i, if f i = x then 1 else 0

def normLift {α : Type} (g : E) (f : α → K) (z : Bool × α) : K :=
  (pick g z.1).k + f z.2

/-- Cancel a binary choice in the projected multiplicities on the cyclic quotient. -/
theorem normCancel {α : Type} [Fintype α] {n : ℕ} {g : E} {f : α → K}
    (h : ∀ x, normCount (normLift g f) x = n + n) : ∀ x, normCount f x = n := by
  have hc (x : K) : normCount f x + normCount f (g.k + x) = n + n := by
    have ht := h (g.k + x)
    unfold normCount at *
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at ht
    simpa only [normLift, pick_true, pick_false, one_k, zero_add, add_right_inj] using ht
  intro x
  have h₇ : ∀ r y : K, r + (r + (r + (r + (r + (r + (r + y)))))) = y := by decide
  have := normOdd (g.k + ·) x (h₇ _ _) (normCount f) (n+n) hc
  omega

/-- Every fiber of the quotient map has size 64. Reorder the binary
choices in the abelian quotient and cancel all six to leave one point
from the seven-element set in each fiber. -/
theorem normProjection {u p q r s : E} {b : K → E} {v : E} (h : Exact u p q r s b v) :
    Function.Bijective (fun j => (b j).k) := by
  let c : (Bool × Bool × Bool × Bool × Bool × Bool × K) ≃ (Bool × I × K × Bool) :=
    ⟨fun ⟨a,d,e,f,g,m,j⟩ => (a,(d,e,f,g),j,m),
     fun ⟨a,(d,e,f,g),j,m⟩ => (a,d,e,f,g,m,j), fun _ => rfl, fun _ => rfl⟩
  let d : E ≃ F × F × K := ⟨fun x => (x.a,x.b,x.k), fun x => ⟨x.1,x.2.1,x.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  let e := (c.trans (Equiv.ofBijective _ h)).trans d
  let w := fun j => (b j).k
  have hu : ∀ x, normCount (normLift u (normLift p (normLift q (normLift r
      (normLift s (normLift v w)))))) x = 64 := by
    intro x
    unfold normCount
    trans ∑ y : F × F × K, if y.2.2 = x then (1 : ℕ) else 0
    · apply Fintype.sum_equiv e
      rintro ⟨a,i,l,t,g,m,j⟩
      change _ = if (pick u a * block p q r s (i,l,t,g) * b j * pick v m).k = x then 1 else 0
      simp only [w, normLift, block, mul_k, add_assoc, add_comm (pick v m).k (b j).k]
    · have hf : Fintype.card F = 8 := Fintype.card_fin 8
      simp only [Fintype.sum_prod_type, Fintype.sum_ite_eq', Finset.sum_const,
        Finset.card_univ, hf, smul_eq_mul, mul_one]
  have hw : ∀ x, normCount w x = 1 :=
    normCancel (normCancel (normCancel (normCancel (normCancel (normCancel hu)))))
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro x
  have hx : (Finset.univ.filter (fun j => w j = x)).card = 1 := by
    rw [Finset.card_filter]
    exact hw x
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun j => w j = x)).card)
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- A seventh power lies in the kernel and commutes with the element.
Outside the kernel both scalar actions have no nonzero fixed points. -/
theorem normSeven (x : E) (hx : x.k ≠ 0) : x ^ 7 = 1 := by
  have hk : (x^7).k = 0 := by
    simp only [pow_succ, pow_zero, mul_k, one_k, zero_add]
    exact (show ∀ j : K, j+j+j+j+j+j+j = 0 by decide) x.k
  have h : x * x^7 = x^7 * x := (Commute.self_pow x 7).eq
  have ha : (x^7).a = 0 := by
    have h₁ := congrArg E.a h
    simp only [mul_a, hk, t_zero, one_mul] at h₁
    rw [add_comm (x^7).a, add_right_inj] at h₁
    by_contra hn
    exact hx (t_inj ((mul_right_cancel₀ hn (h₁.trans (one_mul _).symm)).trans t_zero.symm))
  have hb : (x^7).b = 0 := by
    have h₂ := congrArg E.b h
    simp [hk, ha] at h₂
    rw [add_comm (x^7).b, add_right_inj] at h₂
    by_contra hn
    exact (show ∀ i : K, i ≠ 0 → t i ^ 3 ≠ 1 by decide) x.k hx
      (mul_right_cancel₀ hn (h₂.trans (one_mul _).symm))
  exact E.ext ha hb hk

/-- The two halves of an exact factorization are interchanged by translation
by the endpoint. In particular this translation cannot have a seven-cycle. -/
theorem normFlip {α : Type} (e : Bool × α ≃ E) (τ : E ≃ E)
    (ht : ∀ a, τ (e (false,a)) = e (true,a)) :
    τ (τ (τ (τ (τ (τ (τ 1)))))) ≠ 1 := by
  let f : E → ℕ := fun x => if (e.symm x).1 then 1 else 0
  have hf (y : E) : f y + f (τ y) = 1 := by
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective y
    cases i
    · rw [ht]
      simp [f]
    · obtain ⟨⟨i,b⟩,hb⟩ := e.surjective (τ (e (true,a)))
      cases i
      · rw [← hb]
        simp [f]
      · have he := e.injective (τ.injective ((ht b).trans hb))
        simp at he
  intro h
  have := normOdd τ 1 h f 1 hf
  omega

theorem normNotSeven {u p q r s : E} {b : K → E} {v : E} (h : Exact u p q r s b v) :
    u^7 ≠ 1 ∧ v^7 ≠ 1 := by
  let e := Equiv.ofBijective _ h
  constructor
  · intro hu
    apply normFlip e (Equiv.mulLeft u)
    · rintro ⟨i,j,m⟩
      change u * (pick u false * block p q r s i * b j * pick v m) =
        pick u true * block p q r s i * b j * pick v m
      simp only [pick_false, pick_true, one_mul, mul_assoc]
    · simp only [pow_succ', pow_zero] at hu
      exact hu
  · let c : Bool × Bool × I × K ≃ Bool × I × K × Bool :=
      ⟨fun ⟨m,a,i,j⟩ => (a,i,j,m), fun ⟨a,i,j,m⟩ => (m,a,i,j), fun _ => rfl, fun _ => rfl⟩
    intro hv
    apply normFlip (c.trans e) (Equiv.mulRight v)
    · rintro ⟨a,i,j⟩
      change pick u a * block p q r s i * b j * pick v false * v =
        pick u a * block p q r s i * b j * pick v true
      simp only [pick_true, pick_false, mul_one]
    · simp only [pow_succ, pow_zero] at hv
      exact hv

/-- Two endpoints in the same inverse pair give a collision in the double
coset containing the identity. -/
theorem normApart {u p q r s : E} {b : K → E} {v : E} (h : Exact u p q r s b v) :
    u ≠ v ∧ u ≠ v⁻¹ := by
  obtain ⟨⟨i,l,j,m⟩, hg⟩ := h.2 1
  let y := block p q r s l * b j
  have he : pick u i * y * pick v m = 1 := by
    unfold y
    rw [← mul_assoc]
    exact hg
  have hy : y = (pick u i)⁻¹ * (pick v m)⁻¹ := by
    apply mul_left_cancel (a := pick u i)
    apply mul_right_cancel (b := pick v m)
    rw [he, mul_inv_cancel_left, inv_mul_cancel]
  have hn (a c : Bool) : pick u false * y * pick v a ≠ pick u true * y * pick v c := by
    intro ha
    unfold y at ha
    rw [← mul_assoc, ← mul_assoc (pick u true)] at ha
    have hne := @h.1 (false,l,j,a) (true,l,j,c) ha
    simp at hne
  constructor
  · rintro rfl
    apply hn true false
    rw [hy]
    cases i <;> cases m <;> simp [mul_assoc]
  · intro hu
    apply hn false true
    rw [hy, hu]
    cases i <;> cases m <;> simp [mul_assoc]

/-- Normalize a nonidentity kernel element. The scalar action is transitive
on the nonzero central elements and on nonzero first coordinates. In the
latter case conjugating by a translation leaves just two inverse options. -/
theorem normConjugate (u : E) (hu : u ^ 7 ≠ 1) :
    ∃ x : E, MulAut.conj x u = ⟨0,1,0⟩ ∨ MulAut.conj x u = ⟨1,0,0⟩ ∨
      MulAut.conj x u = (⟨1,0,0⟩ : E)⁻¹ := by
  have hk : u.k = 0 := by_contra fun hn => hu (normSeven u hn)
  by_cases ha : u.a = 0
  · have hb : u.b ≠ 0 := by
      intro h
      exact hu (by rw [show u = 1 from E.ext ha h hk, one_pow])
    obtain ⟨i, hi⟩ := (show ∀ b : F, b ≠ 0 → ∃ i : K, t i ^ 3 * b = 1 by decide +kernel) u.b hb
    refine ⟨⟨0,0,i⟩, Or.inl ?_⟩
    apply E.ext <;> simp [MulAut.conj_apply, hk, ha, hi]
  · obtain ⟨i, hi⟩ := t_surj u.a⁻¹ (inv_ne_zero ha)
    let y : E := ⟨0,0,i⟩
    have hy : MulAut.conj y u = ⟨1, t i ^ 3 * u.b, 0⟩ := by
      apply E.ext <;> simp [MulAut.conj_apply, y, hk, hi, ha]
    obtain ⟨x, hx⟩ := (show ∀ b : F, ∃ x : F, MulAut.conj (⟨x,0,0⟩ : E) ⟨1,b,0⟩ = ⟨1,0,0⟩ ∨
        MulAut.conj (⟨x,0,0⟩ : E) ⟨1,b,0⟩ = (⟨1,0,0⟩ : E)⁻¹ by decide +kernel) (t i ^ 3 * u.b)
    refine ⟨(⟨x,0,0⟩ : E) * y, Or.inr ?_⟩
    rw [map_mul, MulAut.mul_apply, hy]
    exact hx

theorem normPick (x g : E) (i : Bool) :
    pick (MulAut.conj x g) i = MulAut.conj x (pick g i) := by
  cases i <;> simp

/-- Independent changes of coordinates at the left and right endpoints.
Their multipliers are absorbed by the unrestricted seven-element set. -/
theorem normMove {u p q r s : E} {b : K → E} {v : E} (h : Exact u p q r s b v)
    (x y : E) :
    Exact (MulAut.conj x u) (MulAut.conj x p) (MulAut.conj x q)
      (MulAut.conj x r) (MulAut.conj x s) (fun j => x * b j * y⁻¹) (MulAut.conj y v) := by
  apply normExact
  intro g
  obtain ⟨⟨a,i,j,m⟩,hg⟩ := h.2 (x⁻¹ * g * y)
  change pick u a * block p q r s i * b j * pick v m = x⁻¹ * g * y at hg
  refine ⟨a,i,j,m,?_⟩
  trans x * (pick u a * block p q r s i * b j * pick v m) * y⁻¹
  · simp only [block, normPick]
    simp only [MulAut.conj_apply, mul_assoc, inv_mul_cancel_left]
  · rw [hg, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]

theorem normEnds {u v : E}
    (hu : u = ⟨0,1,0⟩ ∨ u = ⟨1,0,0⟩ ∨ u = (⟨1,0,0⟩ : E)⁻¹)
    (hv : v = ⟨0,1,0⟩ ∨ v = ⟨1,0,0⟩ ∨ v = (⟨1,0,0⟩ : E)⁻¹)
    (hn : u ≠ v ∧ u ≠ v⁻¹) : Endpoints u v := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp [Endpoints] at hn ⊢

theorem normReindex {u p q r s : E} {b : K → E} {v : E} (h : Exact u p q r s b v) :
    ∃ b' : K → E, (∀ j, (b' j).k = j) ∧ Exact u p q r s b' v := by
  let e := Equiv.ofBijective _ (normProjection h)
  refine ⟨b ∘ e.symm, fun j => e.apply_symm_apply j, normExact ?_⟩
  intro g
  obtain ⟨⟨a,i,j,m⟩,hg⟩ := h.2 g
  refine ⟨a,i,e j,m,?_⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact hg

/-- Normalize the binary choices and the two endpoints, then index the
seven-element set by its projection to the cyclic quotient. -/
theorem normalized (h : OMA.S_factorizable_number_of_finite_groups.IsFactorizable E 7) :
    ∃ (u p q r s : E) (b : K → E) (v : E), (∀ j, (b j).k = j) ∧ Endpoints u v ∧
      Exact u p q r s b v := by
  obtain ⟨u,p,q,r,s,b,v,h₀⟩ := normExtract h
  obtain ⟨hu,hv⟩ := normNotSeven h₀
  obtain ⟨x,hx⟩ := normConjugate u hu
  obtain ⟨y,hy⟩ := normConjugate v hv
  have h₁ := normMove h₀ x y
  obtain ⟨b',hb,h₂⟩ := normReindex h₁
  exact ⟨_,_,_,_,_,b',_,hb,normEnds hx hy (normApart h₁),h₂⟩

end Tiles

/-! ## An involution on the left and an element of order four on the right -/

namespace Tiles
namespace C4

def z : E := ⟨0,1,0⟩

def bit (i : Bool) : F := if i then 1 else 0

@[local simp] theorem z_a (i : Bool) : (pick z i).a = 0 := by cases i <;> rfl
@[local simp] theorem z_b (i : Bool) : (pick z i).b = bit i := by cases i <;> rfl
@[local simp] theorem z_k (i : Bool) : (pick z i).k = 0 := by cases i <;> rfl

theorem pick_k {p : E} (hp : p.k = 0) (i : Bool) : (pick p i).k = 0 := by
  cases i <;> simp [hp]

/-- The commutator term, unchanged by adding a to x. -/
def cross (a x : F) := a * x * (a+x)

@[local simp] theorem cross_left (a x : F) : cross a (a+x) = cross a x := by
  unfold cross
  rw [← add_assoc, cancel₂, zero_add]
  ring

@[local simp] theorem cross_right (a x : F) : cross a (x+a) = cross a x := by
  rw [add_comm x a, cross_left]

/-- Putting v on the other side of a collision allows the extra summand a³. -/
theorem field_hit (a c : F) (ha : a ≠ 0) :
    ∃ x : F, ∃ i j : Bool, c + cross a x = bit i + a^3 * bit j :=
  (show ∀ a c : F, a ≠ 0 →
    ∃ x : F, ∃ i j : Bool, c + cross a x = bit i + a^3 * bit j by decide +kernel) a c ha

/-- Compare the two products in the row where t(y.k) equals p.a. -/
theorem collision {p v y : E} (hp : p.k = 0) (ha : v.a = 1) (hk : v.k = 0)
    (hy : t y.k = p.a) (i j : Bool)
    (hc : p.b + p.a^3 * v.b + cross p.a y.a = bit i + p.a^3 * bit j) :
    pick z i * y * pick v (!j) = p * y * pick v j := by
  apply E.ext
  · cases j <;> simp [hp, ha, hy, add_comm]
    rw [← add_assoc, cancel₂, zero_add]
  · apply sub_eq_zero.mp
    rw [subF]
    calc
      _ = (y.b + y.b) + ((p.b + p.a^3 * v.b + cross p.a y.a) +
            (bit i + p.a^3 * bit j)) := by
        cases j <;> simp [hp, ha, hy, bit, cross, -cancel₂] <;> ring
      _ = 0 := by rw [hc, cancel₂, cancel₂, add_zero]
  · simp [hp, pick_k hk]

variable {α : Type} [Fintype α]

/-- Add a binary choice on the left. -/
def step (p : E) (g : α → E) (i : Bool × α) := pick p i.1 * g i.2

def full (v : E) (g : α → E) (i : Bool × α × Bool) :=
  pick z i.1 * g i.2.1 * pick v i.2.2

/-- The two choices of the last factor give disjoint images. -/
def Separated (v : E) (g : α → E) : Prop :=
  ∀ (a b : α) (i j : Bool), pick z i * g a * pick v (!j) ≠ g b * pick v j

def wt (y x : E) : ℕ := if y.a = x.a ∧ y.k = x.k then 1 else 0

/-- Multiplicity of a projected point after appending the last pair. -/
def count (v : E) (g : α → E) (x : E) :=
  ∑ i : α × Bool, wt (g i.1 * pick v i.2) x

def Good (v : E) (g : α → E) (n : ℕ) : Prop :=
  Separated v g ∧ ∀ x, count v g x = n

theorem wt_left (p y x : E) : wt (p * y) (p * x) = wt y x := by
  simp [wt, mul_right_inj' (t_ne p.k)]

theorem wt_z (y x : E) : wt (z * y) x = wt y x := by simp [wt, z]

theorem sum_wt (x : E) : ∑ y : E, wt y x = 8 := by
  let e : F × F × K ≃ E := ⟨fun y => ⟨y.2.1, y.1, y.2.2⟩,
    fun y => (y.b,y.a,y.k), fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp (fun y => wt y x)]
  have h : Fintype.card F = 8 := Fintype.card_fin 8
  simp [wt, e, Fintype.sum_prod_type, ite_and, h]

theorem good_full {v : E} {g : α → E} (h : Function.Bijective (full v g)) :
    Good v g 4 := by
  constructor
  · intro a b i j he
    have he' : full v g (i,a,!j) = full v g (false,b,j) := by
      simpa [full] using he
    have hj := congrArg (fun w : Bool × α × Bool => w.2.2) (h.1 he')
    cases j <;> contradiction
  · intro x
    have hs : ∑ i, wt (full v g i) x = 8 :=
      ((Equiv.ofBijective _ h).sum_comp (fun y => wt y x)).trans (sum_wt x)
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at hs
    simp only [full, pick_true, pick_false, one_mul, mul_assoc, wt_z] at hs
    change count v g x + count v g x = 8 at hs
    omega

theorem count_step (p v : E) (g : α → E) (x : E) :
    count v (step p g) (p*x) = count v g x + count v g (p*x) := by
  simp [count, step, Fintype.sum_prod_type, mul_assoc, wt_left]

/-- A pure nonzero translation cannot be the current first choice.  It suffices
to find a suffix above x or x+a, since these give the same commutator. -/
theorem exclude_translation {p v : E} {g : α → E} {n : ℕ} (hn : n ≠ 0)
    (ha : v.a = 1) (hk : v.k = 0) (h : Good v (step p g) n)
    (hp : p.k = 0) : p.a = 0 := by
  by_contra hpa
  obtain ⟨k, ht⟩ := t_surj p.a hpa
  obtain ⟨x, i, j, hx⟩ := field_hit p.a (p.b + p.a^3 * v.b) hpa
  have hn' : count v (step p g) ⟨x,0,k⟩ ≠ 0 := (h.2 _).trans_ne hn
  unfold count at hn'
  obtain ⟨⟨⟨c,l⟩,d⟩, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn'
  simp only [wt, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hw
  obtain ⟨hax,hkx⟩ := hw
  have hl : (g l).k = k := by simpa [step, pick_k hp, pick_k hk] using hkx
  have hcross : cross p.a (g l).a = cross p.a x := by
    change (step p g (c,l) * pick v d).a = x at hax
    rw [← hax]
    cases c <;> cases d <;> simp [step, hp, ha, hl, ht]
  have he := collision (y := g l) hp ha hk (hl ▸ ht) i j (by rw [hcross]; exact hx)
  exact h.1 (false,l) (true,l) i j (by simpa [step] using he)

/-- Unless p is a pure nonzero translation, its projection has order dividing 7. -/
theorem seventh (p : E) (hp : p.k = 0 → p.a = 0) :
    (p^7).k = 0 ∧ (p^7).a = 0 := by
  have exp (m : ℕ) : (p^m).k = m • p.k := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_k, ih, succ_nsmul]
  have hk : (p^7).k = 0 := by
    rw [exp]
    exact (show ∀ x : K, 7 • x = 0 by decide +kernel) p.k
  refine ⟨hk, ?_⟩
  by_cases h : p.k = 0
  · have H (m : ℕ) : (p^m).a = 0 := by
      induction m with
      | zero => simp
      | succ m ih => simp [pow_succ, hp h, ih]
    exact H 7
  · have H := congrArg E.a (show p * p^7 = p^7 * p by rw [← pow_succ', ← pow_succ])
    simp only [mul_a, hk, t_zero, one_mul] at H
    have H' : t p.k * (p^7).a = 1 * (p^7).a := by
      rw [one_mul]
      exact add_left_cancel (H.trans (add_comm _ _))
    by_contra hne
    exact h (t_inj ((mul_right_cancel₀ hne H').trans t_zero.symm))

/-- Delete a leading pair. The count is unchanged by two steps around any
orbit, and seven steps return to the initial projected point. -/
theorem peel {p v : E} {g : α → E} {n : ℕ} (hn : n ≠ 0)
    (ha : v.a = 1) (hk : v.k = 0) (h : Good v (step p g) n) :
    ∃ m : ℕ, n = m + m ∧ Good v g m := by
  obtain ⟨hk7, ha7⟩ := seventh p (exclude_translation hn ha hk h)
  have H (x : E) : count v g x + count v g (p*x) = n := by
    rw [← count_step, h.2]
  have H₂ (x : E) : count v g (p*(p*x)) = count v g x := by
    have h₁ := H x
    have h₂ := H (p*x)
    omega
  have H₁ (x : E) : count v g (p*x) = count v g x := by
    have H₇ : count v g (p^7*x) = count v g x := by
      simp only [count, wt, mul_a (p^7), mul_k (p^7), hk7, ha7, t_zero, one_mul, zero_add]
    simpa only [pow_succ', pow_zero, one_mul, mul_assoc, H₂] using H₇
  have H' (x : E) : count v g x + count v g x = n := by
    simpa only [H₁] using H x
  refine ⟨count v g 1, (H' 1).symm, ?_, ?_⟩
  · intro a b i j
    simpa [step] using h.1 (false,a) (false,b) i j
  · intro x
    have hx := H' x
    have hy := H' 1
    omega

/-- Regroup the middle indices to peel off their leftmost choices. -/
def regroup : Bool × (Bool × Bool × Bool × Bool × K) × Bool ≃ Bool × I × K × Bool :=
  ⟨fun ⟨i, ⟨a,b,c,d,j⟩, l⟩ => (i, (a,b,c,d), j, l),
   fun ⟨i, ⟨a,b,c,d⟩, j, l⟩ => (i, (a,b,c,d,j), l), fun _ => rfl, fun _ => rfl⟩

theorem start {p q r s v : E} {b : K → E} (h : Exact z p q r s b v) :
    Good v (step p (step q (step r (step s b)))) 4 := by
  apply good_full
  unfold Exact at h
  have he := h.comp regroup.bijective
  unfold full
  simpa only [Function.comp_def, regroup, Equiv.coe_fn_mk, step, block, mul_assoc] using he

end C4

-- The contradiction works for arbitrary b, so the common hypothesis hb is unused.
theorem case_four (u p q r s : E) (b : K → E) (v : E) (_hb : ∀ j, (b j).k = j)
    (hu : u = ⟨0,1,0⟩) (ha : v.a = 1) (hk : v.k = 0)
    (he : Exact u p q r s b v) : False := by
  subst u
  obtain ⟨m, hm, hq⟩ := C4.peel (by decide) ha hk (C4.start he)
  obtain ⟨n, hn, hr⟩ := C4.peel (by omega) ha hk hq
  obtain ⟨l, hl, _⟩ := C4.peel (by omega) ha hk hr
  omega

end Tiles

/-! ## An element of order four on the left, with zero transversal first coordinate -/

namespace Tiles
namespace CA

/- Normalize the last bit to translation by 1 and pass to x ↦ x² + x.
Exactness forces every binary test of the first coordinate to yield a Flat
sum of shifts. The unshifted sequence itself cannot be Flat. We contradict
this by choosing a test according to which pairs have exponent zero. -/

abbrev J := Bool × I

def pref (u p q r s : E) (i : J) : E := pick u i.1 * block p q r s i.2

def scale (k : K) : F := t (-k) ^ 3

theorem scale_sub (k j : K) : scale (k-j) = scale k * t j ^ 3 := by
  rw [scale, neg_sub, sub_eq_neg_add, t_add, mul_pow, scale]

theorem scale_mul (k : K) : scale k * t k ^ 3 = 1 := by
  rw [scale, ← mul_pow, t_inv, one_pow]

def bit (m : Bool) : F := if m then 1 else 0

def seqB (b : K → E) (k : K) : F := scale k * (b k).b

def row (P : J → E) (z : K → F) (k : K) (i : J × Bool) : F × F :=
  ((P i.1).a, scale k * (P i.1).b + z (k - (P i.1).k) + bit i.2)

/-- At exponent k divide the second coordinate by t(k)³. The final pair
adds a bit, and the seven-element set contributes a shifted sequence. -/
theorem rows {u p q r s v : E} {b : K → E} (hb : ∀ j, (b j).k = j)
    (hz : ∀ j, (b j).a = 0) (hv : v = ⟨0,1,0⟩) (he : Exact u p q r s b v)
    (k : K) : Function.Bijective (row (pref u p q r s) (seqB b) k) := by
  let P := pref u p q r s
  let R := row P (seqB b) k
  let Y (i : J × Bool) := P i.1 * b (k - (P i.1).k) * pick v i.2
  have key (i : J × Bool) : (Y i).a = (R i).1 ∧
      scale k * (Y i).b = (R i).2 ∧ (Y i).k = k := by
    have hbit (m : Bool) : pick v m = ⟨0,bit m,0⟩ := by cases m <;> simp [hv, bit]; rfl
    have hk : (P i.1 * b (k - (P i.1).k)).k = k := by simp [hb]
    unfold Y R row
    rw [hbit]
    refine ⟨by simp [hz], ?_, by rw [mul_k, hk]; exact add_zero _⟩
    rw [mul_b, hk, mul_b, hz]
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, seqB, scale_sub, mul_add,
      ← mul_assoc, scale_mul, one_mul]
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j hij
    change R i = R j at hij
    obtain ⟨ia, ib, ik⟩ := key i
    obtain ⟨ja, jb, jk⟩ := key j
    have hy : Y i = Y j := by
      apply E.ext
      · rw [ia, ja, hij]
      · apply mul_left_cancel₀ (show scale k ≠ 0 by simp [scale])
        rw [ib, jb, hij]
      · rw [ik, jk]
    have h := he.1 (a₁ := (i.1.1, i.1.2, k - (P i.1).k, i.2))
      (a₂ := (j.1.1, j.1.2, k - (P j.1).k, j.2)) hy
    exact congrArg (fun x : Bool × I × K × Bool => ((x.1,x.2.1),x.2.2.2)) h
  · have h : Fintype.card F = 8 := Fintype.card_fin 8
    simp [J, I, h]

def theta : F →+ F := AddMonoidHom.mk' (fun x => x^2 + x) (by
  intro x y
  rw [sqSum, add_add_add_comm])

theorem sum_zero_iff (x y : F) : x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, negF]

def shift (r : K) (w : K → F) : K → F := fun k => w (k-r)
def diff (r : K) (w : K → F) : K → F := shift r w + w

/-- The sequences that arise from a constant central coordinate after
rescaling and applying x ↦ x² + x, up to a constant. -/
def Flat (w : K → F) : Prop := ∃ C d : F, ∀ k, w k = theta (scale k * C) + d

/-- Two distinct prefixes share a first coordinate. If the sequence were
Flat, some scale would make their second coordinates equal modulo the
last bit, contradicting injectivity of that row. -/
theorem not_flat {P : J → E} {z : K → F} (h : ∀ k, Function.Bijective (row P z k)) :
    ¬ Flat (fun k => theta (z k)) := by
  rintro ⟨C, d, hw⟩
  dsimp only at hw
  let A (i : J) := (P i).b + t (P i).k ^ 3 * C
  let B (k : K) (i : J) := scale k * (P i).b + z (k - (P i).k)
  have eqn (k : K) (i : J) : theta (B k i) = theta (scale k * A i) + d := by
    unfold A B
    rw [map_add, hw, scale_sub, mul_add, ← mul_assoc, map_add, add_assoc]
  have hf : Fintype.card F = 8 := Fintype.card_fin 8
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (P i).a)
    (by simp [J, I, hf])
  obtain ⟨k, hk⟩ := (show ∀ a : F, ∃ k : K, theta (scale k * a) = 0 by decide +kernel) (A i + A j)
  rw [mul_add, map_add, sum_zero_iff] at hk
  have he : theta (B k i) = theta (B k j) := by rw [eqn, eqn, hk]
  obtain ⟨m, hm⟩ := (show ∀ x y : F, theta x = theta y → ∃ m : Bool,
    x + bit m = y + bit false by decide +kernel) _ _ he
  exact hij (congrArg Prod.fst ((h k).1 (a₁ := (i,m)) (a₂ := (j,false)) (Prod.ext heq hm)))

/-- Sum the cubes of the second coordinates against a binary test of
the first. The sum over the field vanishes, while the two last-bit
choices contribute (y + 1)³ + y³ = theta(y) + 1. -/
theorem sum_flat {P : J → E} {z : K → F} (h : ∀ k, Function.Bijective (row P z k))
    (l : F → F) (hl : ∀ x, l x = 0 ∨ l x = 1) :
    Flat (∑ i, l (P i).a • shift (P i).k (fun k => theta (z k))) := by
  have cube : (∑ y : F, y ^ 3) = 0 := by decide +kernel
  have hs (k : K) : (∑ i, l (P i).a *
      (theta (scale k * (P i).b + z (k - (P i).k)) + 1)) = 0 := by
    calc
      _ = ∑ i : J × Bool, l (row P z k i).1 * (row P z k i).2 ^ 3 := by
        rw [Fintype.sum_prod_type (α₁ := J) (α₂ := Bool)]
        apply Fintype.sum_congr
        intro i
        rw [Fintype.sum_bool]
        simp only [row, ← mul_add]
        exact congrArg (l (P i).a * ·) ((show ∀ y : F, theta y + 1 =
          (y + bit true)^3 + (y + bit false)^3 by decide +kernel) _)
      _ = ∑ xy : F × F, l xy.1 * xy.2 ^ 3 :=
        Fintype.sum_equiv (Equiv.ofBijective _ (h k)) _ _ (fun _ => rfl)
      _ = 0 := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, cube, mul_zero, Finset.sum_const_zero]
  refine ⟨∑ i, l (P i).a * (P i).b, ∑ i, l (P i).a, ?_⟩
  intro k
  rw [← sum_zero_iff, Finset.sum_apply, Finset.mul_sum, map_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Eq.trans (Fintype.sum_congr _ _ ?_) (hs k)
  intro i
  rcases hl (P i).a with hi | hi <;>
    simp [hi, shift, map_add, add_left_comm, add_comm]

theorem shift_zero (w : K → F) : shift 0 w = w := by funext k; simp [shift]

theorem shift_shift (a b : K) (w : K → F) : shift a (shift b w) = shift (a+b) w := by
  funext k
  simp only [shift, sub_add_eq_sub_sub]

theorem shift_add (a : K) (u v : K → F) : shift a (u+v) = shift a u + shift a v := rfl

theorem shift_smul (a : K) (x : F) (w : K → F) :
    shift a (x • w) = x • shift a w := rfl

theorem Flat.unshift {r : K} {w : K → F} (h : Flat (shift r w)) : Flat w := by
  obtain ⟨C, d, hw⟩ := h
  refine ⟨t (-r) ^ 3 * C, d, ?_⟩
  intro k
  specialize hw (k - -r)
  rw [shift, sub_neg_eq_add, add_sub_cancel_right, ← sub_neg_eq_add k r, scale_sub, mul_assoc] at hw
  exact hw

/-- A difference along a nonzero step can be cancelled modulo Flat.
After solving for the rescaled term, the remainder has period twice the step. -/
theorem Flat.undiff {r : K} {w : K → F} (h : Flat (diff r w)) (hr : r ≠ 0) : Flat w := by
  obtain ⟨C, d, hw⟩ := h
  have hn := (show ∀ j : K, j ≠ 0 → t j ^ 3 + 1 ≠ 0 by decide +kernel) r hr
  let B := C / (t r ^ 3 + 1)
  have hh (k : K) : theta (scale (k-r) * B) + theta (scale k * B) = theta (scale k * C) := by
    unfold B
    rw [← map_add, scale_sub, mul_assoc, ← mul_add, ← add_one_mul, mul_div_cancel₀ _ hn]
  let G (k : K) := w k + theta (scale k * B)
  have h1 (k : K) : G (k-r) + G k = d := by
    unfold G
    rw [add_add_add_comm, hh]
    change diff r w k + theta (scale k * C) = d
    rw [hw, add_comm _ d, add_assoc, cancel₂, add_zero]
  have h2 (k : K) : G (k - (r+r)) = G k := by
    rw [sub_add_eq_sub_sub]
    exact add_right_cancel ((h1 (k-r)).trans ((h1 k).symm.trans (add_comm _ _)))
  have hall (n : ℕ) : G (n • (r+r)) = G 0 := by
    induction n with
    | zero => rw [zero_smul]
    | succ n ih => rw [succ_nsmul, ← h2 (_ + _), add_sub_cancel_right, ih]
  refine ⟨B, G 0, ?_⟩
  intro k
  obtain ⟨n, rfl⟩ := (show ∀ a k : K, a ≠ 0 → ∃ n : K, k = n.val • (a+a)
    by decide +kernel) r k hr
  rw [← hall n.val]
  unfold G
  rw [add_left_comm, cancel₂, add_zero]

def low (x : F) : F := if num x % 2 = 1 then 1 else 0

/-- The three nonzero linear bits vanishing at 1. -/
def lin (d : Fin 3) (x : F) : F :=
  let n := num x &&& (2 * d.val + 2)
  if n = 2 ∨ n = 4 then 1 else 0

theorem lin_bit : ∀ d x, lin d x = 0 ∨ lin d x = 1 := by decide +kernel
theorem lin_add : ∀ d x y, lin d (x+y) = lin d x + lin d y := by decide +kernel
theorem lin_sel : ∀ x : F, x ≠ 0 → x ≠ 1 → ∃ d, lin d x = 1 := by decide +kernel

def mask (d : Fin 3) (x : F) (a b : K) : F × F × F × F :=
  (lin d (t (a+b) * x), lin d (t a * x), lin d (t b * x), lin d (t 0 * x))

set_option synthInstance.maxSize 1024 in
/-- With two preceding nonzero exponents, a linear bit can select
one term or two terms with distinct exponents. -/
theorem lin_sel₂ : ∀ (x : F) (a b : K), x ≠ 0 → x ≠ 1 → a ≠ 0 → b ≠ 0 →
    ∃ d, let v := mask d x a b
      v = (1,0,0,0) ∨ v = (0,1,0,0) ∨ v = (0,0,1,0) ∨ v = (0,0,0,1) ∨
      v = (1,1,0,0) ∨ v = (1,0,1,0) ∨ v = (0,1,0,1) ∨ v = (0,0,1,1) ∨
      (v = (1,0,0,1) ∧ a+b ≠ 0) ∨ (v = (0,1,1,0) ∧ a ≠ b) := by
  decide +kernel

def weight (d : Fin 3) (x : F) (w : K → F) (a : K) : K → F :=
  lin d (t a * x) • shift a w

theorem Flat.unpair {w : K → F} {a b : K} (h : Flat (shift a w + shift b w))
    (hne : a ≠ b) : Flat w := by
  have h' : Flat (diff (a-b) (shift b w)) := by
    rw [diff, shift_shift, sub_add_cancel]
    exact h
  exact (h'.undiff (sub_ne_zero.mpr hne)).unshift

theorem sel₂ {w : K → F} {x : F} {a b : K} (hx : x ≠ 0 ∧ x ≠ 1) (ha : a ≠ 0)
    (hb : b ≠ 0) (h : ∀ d, Flat (weight d x w (a+b) + weight d x w a +
      (weight d x w b + weight d x w 0))) : Flat w := by
  obtain ⟨d, hd⟩ := lin_sel₂ x a b hx.1 hx.2 ha hb
  specialize h d
  unfold weight at h
  simp only [mask, Prod.mk.injEq] at hd
  rcases hd with ⟨i,j,k,l⟩ | ⟨i,j,k,l⟩ | ⟨i,j,k,l⟩ | ⟨i,j,k,l⟩ |
    ⟨i,j,k,l⟩ | ⟨i,j,k,l⟩ | ⟨i,j,k,l⟩ | ⟨i,j,k,l⟩ |
    ⟨⟨i,j,k,l⟩, hn⟩ | ⟨⟨i,j,k,l⟩, hn⟩ <;>
    simp only [i, j, k, l, one_smul, zero_smul, add_zero, zero_add] at h
  · exact h.unshift
  · exact h.unshift
  · exact h.unshift
  · exact h.unshift
  · exact h.unpair (by simpa using hb)
  · exact h.unpair (by simpa using ha)
  · exact h.unpair ha
  · exact h.unpair hb
  · exact h.unpair hn
  · exact h.unpair hn

structure Data (u p q r s : E) (w : K → F) : Prop where
  hu : u.a = 1
  huk : u.k = 0
  hs : s.k ≠ 0
  hi : Function.Injective (fun i : J => ((pref u p q r s i).a, (block p q r s i.2).k))
  flat : ∀ l : F → F, (∀ x, l x = 0 ∨ l x = 1) →
    Flat (∑ i : J, l (pref u p q r s i).a • shift (block p q r s i.2).k w)

variable {u p q r s : E} {w : K → F}

theorem Data.pure (h : Data u p q r s w) (i : I)
    (hne : i ≠ (false,false,false,false)) (hk : (block p q r s i).k = 0) :
    (block p q r s i).a ≠ 0 ∧ (block p q r s i).a ≠ 1 := by
  have hz : block p q r s (false,false,false,false) = 1 := by simp [block]
  have aux (m : Bool) (hm : (block p q r s i).a = (pick u m).a) : False := by
    apply hne
    exact congrArg Prod.snd (h.hi (a₁ := (false,i)) (a₂ := (m,false,false,false,false))
      (by simp only [pref, pick_false, one_mul, hz, mul_one, hk, hm, one_k]))
  exact ⟨aux false, fun he => aux true (he.trans h.hu.symm)⟩

/-- Sum over the first bit. -/
theorem Data.dropU (h : Data u p q r s w) (l g : F → F)
    (hl : ∀ x, l x = 0 ∨ l x = 1) (hg : ∀ x, l (1+x) + l x = g x) :
    Flat (∑ i : I, g (block p q r s i).a • shift (block p q r s i).k w) := by
  have hh := h.flat l hl
  rw [Fintype.sum_prod_type_right (α₁ := Bool) (α₂ := I)] at hh
  simp only [Fintype.sum_bool, pref, pick_true, pick_false, one_mul, mul_a, h.hu, h.huk,
    one_a, one_k, zero_add, t_zero, ← add_smul, hg] at hh
  exact hh

/-- When all four exponents are nonzero, the low bit leaves one term
for each choice of the four middle bits. -/
theorem Data.none (h : Data u p q r s w) (hp : p.k ≠ 0) (hq : q.k ≠ 0)
    (hr : r.k ≠ 0) : Flat w := by
  have hh := h.dropU low (fun _ => 1) (by decide +kernel) (by decide +kernel)
  have he : (∑ i : I, (1 : F) • shift (block p q r s i).k w) =
      diff p.k (diff q.k (diff r.k (diff s.k w))) := by
    simp only [I, Fintype.sum_prod_type, Fintype.sum_bool, one_smul, block, mul_k, pick_true,
      pick_false, one_k, zero_add, add_zero, diff, shift_add, shift_shift, shift_zero, @add_assoc K]
  rw [he] at hh
  exact (((hh.undiff hp).undiff hq).undiff hr).undiff h.hs

abbrev T := Bool × Bool × Bool

/-- Group the bits so that the pure one is last in the summation.
The quadratic test low(x) lin(x) leaves exactly the linear bit of the
translated pure coordinate. -/
theorem Data.one (h : Data u p q r s w) (e : T × Bool ≃ I) (x : F) (a b : T → K)
    (ha : ∀ i, (block p q r s (e (i,true))).a =
      t (a i) * x + (block p q r s (e (i,false))).a)
    (hk : ∀ i m, (block p q r s (e (i,m))).k = b i + a i) (d : Fin 3) :
    Flat (∑ i : T, shift (b i) (weight d x w (a i))) := by
  have hl : ∀ d y, low y * lin d y = 0 ∨ low y * lin d y = 1 := by decide +kernel
  have hg : ∀ d y, low (1+y) * lin d (1+y) + low y * lin d y = lin d y := by decide +kernel
  have hh := h.dropU (fun y => low y * lin d y) (lin d) (hl d) (hg d)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type (α₁ := T) (α₂ := Bool)] at hh
  simp only [Fintype.sum_bool, hk, ← add_smul, ha, lin_add, @add_assoc F, cancel₂, add_zero] at hh
  simp only [weight, shift_smul, shift_shift]
  exact hh

/-- With two pure pairs the three free binary choices (including u)
fill the field at each fixed choice of the remaining two bits. -/
theorem Data.two (h : Data u p q r s w) (a : E) (e : (Bool × Bool) × T ≃ J)
    (hk : ∀ i j, (block p q r s (e (i,j)).2).k = (pick a i.1).k + (pick s i.2).k) :
    Flat w := by
  let k (i : Bool × Bool) := (pick a i.1).k + (pick s i.2).k
  let f (i : Bool × Bool) (j : T) := (pref u p q r s (e (i,j))).a
  have eq (i i' : Bool × Bool) (j j' : T) (hx : f i j = f i' j') (he : k i = k i') :
      (i,j) = (i',j') := by
    apply e.injective
    apply h.hi
    exact Prod.ext hx ((hk i j).trans (he.trans (hk i' j').symm))
  have hf (i) : Function.Bijective (f i) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun j j' he => congrArg Prod.snd (eq i i j j' he rfl), ?_⟩
    have hc : Fintype.card F = 8 := Fintype.card_fin 8
    simp [T, hc]
  have ha : a.k ≠ 0 := by
    intro ha
    obtain ⟨j, hj⟩ := (hf (true,false)).2 0
    obtain ⟨j', hj'⟩ := (hf (false,false)).2 0
    have := eq (true,false) (false,false) j j' (hj.trans hj'.symm) (by simp [k, ha])
    simp at this
  let l (x : F) : F := if x = 0 then 1 else 0
  have hl : ∀ x, l x = 0 ∨ l x = 1 := by intro x; unfold l; split <;> simp
  have hh := h.flat l hl
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type (α₁ := Bool × Bool) (α₂ := T)] at hh
  have step (i) : (∑ j : T, l (pref u p q r s (e (i,j))).a •
      shift (block p q r s (e (i,j)).2).k w) = shift (k i) w := by
    simp only [hk]
    change (∑ j : T, l (f i j) • shift (k i) w) = _
    trans ∑ y : F, l y • shift (k i) w
    · exact Fintype.sum_equiv (Equiv.ofBijective _ (hf i)) _ _ (fun _ => rfl)
    · simp [l, ite_smul]
  simp only [step] at hh
  have he : (∑ i, shift (k i) w) = diff a.k (diff s.k w) := by
    simp only [k, Fintype.sum_prod_type, Fintype.sum_bool, pick_true, pick_false,
      one_k, add_zero, zero_add, shift_zero, diff, shift_add, shift_shift]
  rw [he] at hh
  exact (hh.undiff ha).undiff h.hs

theorem pick_zero (g : E) (hg : g.k = 0) (m : Bool) : (pick g m).k = 0 := by
  cases m <;> simp [hg]

theorem Data.onlyP (h : Data u p q r s w) (hp : p.k = 0) (hq : q.k ≠ 0)
    (hr : r.k ≠ 0) : Flat w := by
  have hx : p.a ≠ 0 ∧ p.a ≠ 1 := by
    simpa [block] using h.pure (true,false,false,false) (by decide) (by simp [block,hp])
  obtain ⟨d, hd⟩ := lin_sel p.a hx.1 hx.2
  let e : T × Bool ≃ I :=
    ⟨fun ⟨(i,j,k),m⟩ => (m,i,j,k), fun ⟨m,i,j,k⟩ => ((i,j,k),m), fun _ => rfl, fun _ => rfl⟩
  let b (i : T) := (pick q i.1).k + (pick r i.2.1).k + (pick s i.2.2).k
  have hh := h.one e p.a (fun _ => 0) b
    (by rintro ⟨i,j,k⟩; simp [e,block,hp]; ac_rfl)
    (by rintro ⟨i,j,k⟩ m; simp [e,b,block,pick_zero p hp]) d
  have he : (∑ i : T, shift (b i) (weight d p.a w 0)) =
      diff q.k (diff r.k (diff s.k w)) := by
    simp only [b, T, Fintype.sum_prod_type, Fintype.sum_bool, pick_true, pick_false,
      one_k, zero_add, add_zero, weight, t_zero, one_mul, hd, one_smul, diff,
      shift_zero, shift_add, shift_shift, @add_assoc K]
  rw [he] at hh
  exact ((hh.undiff hq).undiff hr).undiff h.hs

theorem Data.onlyQ (h : Data u p q r s w) (hp : p.k ≠ 0) (hq : q.k = 0)
    (hr : r.k ≠ 0) : Flat w := by
  have hx : q.a ≠ 0 ∧ q.a ≠ 1 := by
    simpa [block] using h.pure (false,true,false,false) (by decide) (by simp [block,hq])
  obtain ⟨d, hd⟩ := lin_sel q.a hx.1 hx.2
  let e : T × Bool ≃ I :=
    ⟨fun ⟨(i,j,k),m⟩ => (k,m,i,j), fun ⟨k,m,i,j⟩ => ((i,j,k),m), fun _ => rfl, fun _ => rfl⟩
  let a (i : T) := (pick p i.2.2).k
  let b (i : T) := (pick r i.1).k + (pick s i.2.1).k
  have hh := h.one e q.a a b
    (by rintro ⟨i,j,k⟩; simp [e,a,block,hq]; ac_rfl)
    (by rintro ⟨i,j,k⟩ m; simp [e,a,b,block,pick_zero q hq]; ac_rfl) d
  have he : (∑ i : T, shift (b i) (weight d q.a w (a i))) =
      diff r.k (diff s.k (weight d q.a w p.k + weight d q.a w 0)) := by
    simp only [a, b, T, Fintype.sum_prod_type, Fintype.sum_bool, pick_true, pick_false,
      one_k, zero_add, add_zero, diff, shift_zero, shift_add, shift_shift]
  rw [he] at hh
  have hj := (hh.undiff hr).undiff h.hs
  rcases lin_bit d (t p.k * q.a) with h₀ | h₁
  · simpa [weight,hd,h₀,shift_zero] using hj
  · apply Flat.undiff (r := p.k) _ hp
    simpa [weight,hd,h₁,shift_zero,diff] using hj

theorem Data.onlyR (h : Data u p q r s w) (hp : p.k ≠ 0) (hq : q.k ≠ 0)
    (hr : r.k = 0) : Flat w := by
  have hx : r.a ≠ 0 ∧ r.a ≠ 1 := by
    simpa [block] using h.pure (false,false,true,false) (by decide) (by simp [block,hr])
  let e : T × Bool ≃ I :=
    ⟨fun ⟨(i,j,k),m⟩ => (j,k,m,i), fun ⟨j,k,m,i⟩ => ((i,j,k),m), fun _ => rfl, fun _ => rfl⟩
  let a (i : T) := (pick p i.2.1).k + (pick q i.2.2).k
  let b (i : T) := (pick s i.1).k
  apply sel₂ hx hp hq
  intro d
  have hh := h.one e r.a a b
    (by rintro ⟨i,j,k⟩; simp [e,a,block,hr]; ac_rfl)
    (by rintro ⟨i,j,k⟩ m; simp [e,a,b,block,pick_zero r hr]; ac_rfl) d
  have he : (∑ i : T, shift (b i) (weight d r.a w (a i))) =
      diff s.k (weight d r.a w (p.k+q.k) + weight d r.a w p.k +
        (weight d r.a w q.k + weight d r.a w 0)) := by
    simp only [a, b, T, Fintype.sum_prod_type, Fintype.sum_bool, pick_true, pick_false,
      one_k, zero_add, add_zero, diff, shift_zero, shift_add]
  rw [he] at hh
  exact hh.undiff h.hs

/-- A pure pair has exponent zero. Since the last exponent is nonzero,
a unique pure pair can have at most two preceding nonzero exponents. -/
theorem Data.solve (h : Data u p q r s w) : Flat w := by
  by_cases hp : p.k = 0
  · by_cases hq : q.k = 0
    · apply h.two r ⟨fun ⟨(l,m),(i,j,k)⟩ => (i,j,k,l,m),
        fun ⟨i,j,k,l,m⟩ => ((l,m),(i,j,k)), fun _ => rfl, fun _ => rfl⟩
      intro i j
      simp [block, pick_zero p hp, pick_zero q hq]
    · by_cases hr : r.k = 0
      · apply h.two q ⟨fun ⟨(k,m),(i,j,l)⟩ => (i,j,k,l,m),
          fun ⟨i,j,k,l,m⟩ => ((k,m),(i,j,l)), fun _ => rfl, fun _ => rfl⟩
        intro i j
        simp [block, pick_zero p hp, pick_zero r hr]
      · exact h.onlyP hp hq hr
  · by_cases hq : q.k = 0
    · by_cases hr : r.k = 0
      · apply h.two p ⟨fun ⟨(j,m),(i,k,l)⟩ => (i,j,k,l,m),
          fun ⟨i,j,k,l,m⟩ => ((j,m),(i,k,l)), fun _ => rfl, fun _ => rfl⟩
        intro i j
        simp [block, pick_zero q hq, pick_zero r hr]
      · exact h.onlyQ hp hq hr
    · by_cases hr : r.k = 0
      · exact h.onlyR hp hq hr
      · exact h.none hp hq hr

end CA

theorem case_affine (u p q r s : E) (b : K → E) (v : E) (hb : ∀ j, (b j).k = j)
    (hu : u.a = 1) (huk : u.k = 0) (hv : v = ⟨0,1,0⟩)
    (he : Exact u p q r s b v) (hz : ∀ j, (b j).a = 0) (hs : s.k ≠ 0)
    (hi : Function.Injective (fun z : Bool × I =>
      ((pick u z.1 * block p q r s z.2).a, (block p q r s z.2).k))) : False := by
  have h := CA.rows hb hz hv he
  apply CA.not_flat h
  apply CA.Data.solve (u := u) (p := p) (q := q) (r := r) (s := s)
  refine ⟨hu, huk, hs, hi, ?_⟩
  intro l hl
  have hk (i : CA.J) : (CA.pref u p q r s i).k = (block p q r s i.2).k := by
    simp [CA.pref, CA.pick_zero u huk]
  simpa only [hk] using CA.sum_flat h l hl

end Tiles

/-! ## Coordinates at fixed output exponent -/

namespace Tiles.C3

def bit (i : Bool) : F := if i then 1 else 0
@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

/-- First two coordinates of a product with the output exponent held fixed. -/
structure Row (ι : Type) where
  x : K → ι → F
  y : K → ι → F

variable {ι : Type}
def fromSeven (b : K → E) : Row Unit :=
  ⟨fun k _ => (b k).a, fun k _ => (b k).b⟩

def addPair (p : E) (R : Row ι) : Row (Bool × ι) where
  x k i := if i.1 then p.a + t p.k * R.x (k - p.k) i.2 else R.x k i.2
  y k i := if i.1 then p.b + t p.k ^ 3 * R.y (k - p.k) i.2 +
      p.a * (t p.k * R.x (k - p.k) i.2)^2 else R.y k i.2

def frame (c w : F) (X Y : ι → F) (z : Bool × ι × Bool) : F × F :=
  (bit z.1 + X z.2.1,
   Y z.2.1 + bit z.1 * (c + X z.2.1 ^ 2) + w * bit z.2.2)

def Covers (c : F) (R : Row ι) : Prop :=
  ∀ k : K, Function.Bijective (frame c (t k ^ 3) (R.x k) (R.y k))

def Binary (v : F → F) : Prop :=
  (∀ x, v x = 0 ∨ v x = 1) ∧ ∀ x y, v (x+y) = v x + v y

def Balanced [Fintype ι] (X : ι → F) : Prop :=
  ∀ v : F → F, Binary v → 4 ∣ ∑ i, if v (X i) = 1 then (1:ℕ) else 0

def total [Fintype ι] (R : Row ι) (k : K) : F := ∑ i, R.x k i

end Tiles.C3

/-! ## Counting identities away from exponent zero -/

namespace Tiles.C3
namespace Reg

variable {ι : Type}

/-- Passing from the false half of the frame to the true half. -/
def step (c : F) (z : F × F) : F × F :=
  (1 + z.1, z.2 + (c + z.1 ^ 2))

theorem step_injective (c : F) : Function.Injective (step c) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  simp only [step, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨rfl, hy⟩ := h
  exact Prod.ext rfl (add_right_cancel hy)

theorem step_twice (c x y : F) : step c (step c (x,y)) = (x,y+1) := by
  simp only [step, Prod.mk.injEq]
  constructor
  · rw [← add_assoc, cancel₂, zero_add]
  · rw [sqSum, one_pow, add_comm 1 (x^2), ← add_assoc c, add_assoc y,
        ← add_assoc (c + x^2), cancel₂, zero_add]

theorem step_frame (c w : F) (X Y : ι → F) (i : ι) (b : Bool) :
    step c (frame c w X Y (false,i,b)) = frame c w X Y (true,i,b) := by
  simp [step, frame, add_right_comm]

/-- The labels in one fiber differ by 1 modulo the subgroup {0,w}. -/
def Mates (w : F) (X Y : ι → F) (i j : ι) : Prop :=
  X j = X i ∧ ∃ b : Bool, Y j = Y i + (1 + w * bit b)

theorem mates_iff (c w : F) (X Y : ι → F) (i j : ι) :
    Mates w X Y i j ↔ ∃ b, frame c w X Y (false,j,b) = (X i, Y i + 1) := by
  simp only [Mates, frame, bit_false, zero_mul, zero_add, add_zero, Prod.mk.injEq,
    ← eq_sub_iff_add_eq, subF, add_assoc, exists_and_left]

variable {c w : F} {X Y : ι → F} {i j k : ι}

theorem Mates.symm (h : Mates w X Y i j) : Mates w X Y j i := by
  obtain ⟨hx,b,hy⟩ := h
  exact ⟨hx.symm, b, by rw [hy, add_assoc, cancel₂, add_zero]⟩

theorem Mates.unique (hf : Function.Bijective (frame c w X Y))
    (h : Mates w X Y i j) (h' : Mates w X Y i k) : j = k := by
  obtain ⟨b,hb⟩ := (mates_iff c w X Y i j).mp h
  obtain ⟨d,hd⟩ := (mates_iff c w X Y i k).mp h'
  exact congrArg (fun z => z.2.1) (hf.1 (hb.trans hd.symm))

/-- The image of the true half under `step` is disjoint from that half
by injectivity, so its preimages under the frame start with false. -/
theorem exists_mate (hf : Function.Bijective (frame c w X Y)) (i : ι) :
    ∃ j, Mates w X Y i j := by
  obtain ⟨⟨a,j,b⟩,h⟩ := hf.2 (step c (frame c w X Y (true,i,false)))
  cases a with
  | false =>
    refine ⟨j, (mates_iff c w X Y i j).mpr ⟨b, h.trans ?_⟩⟩
    rw [← step_frame]
    simpa [frame] using step_twice c (X i) (Y i)
  | true =>
    rw [← step_frame c w X Y j b] at h
    have he := hf.1 (step_injective c h)
    simp at he

/-- This additive polynomial is constant on each coset of {0,w}. -/
def label (w y : F) : F := y^2 + w * y

theorem label_add (w x y : F) : label w (x+y) = label w x + label w y := by
  simp only [label, sqSum, mul_add, add_add_add_comm (x^2) (y^2)]

theorem Mates.label_sum (h : Mates w X Y i j) :
    label w (Y i) + label w (Y j) = 1 + w := by
  obtain ⟨_, b, hb⟩ := h
  rw [hb, label_add, ← add_assoc, cancel₂, zero_add]
  cases b
  · simp [label]
  · rw [bit_true, mul_one, label_add]
    simp [label, sq]

theorem Mates.ne (h : Mates w X Y i j) (hm : w ≠ 1) : j ≠ i := by
  rintro rfl
  have he := h.label_sum
  rw [cancel₂] at he
  exact hm (add_eq_zero_iff_eq_neg.mp he.symm).symm

/-- Sum one pair at a time on any union of pairs. -/
theorem pair_sum (hm : w ≠ 1) (hf : Function.Bijective (frame c w X Y))
    (g : ι → F) (d : F) (hg : ∀ i j, Mates w X Y i j → g i + g j = d)
    (s : Finset ι) (hs : ∀ i ∈ s, ∀ j, Mates w X Y i j → j ∈ s) :
    ∃ n : ℕ, s.card = 2*n ∧ (∑ i ∈ s, g i) = n • d := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨j, hij⟩ := exists_mate hf i
    have hj : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.ne hm, hs i hi j hij⟩
    have small := Finset.ssubset_of_subset_of_ssubset
      (Finset.erase_subset j (s.erase i)) (Finset.erase_ssubset hi)
    have closed : ∀ a ∈ (s.erase i).erase j, ∀ b, Mates w X Y a b →
        b ∈ (s.erase i).erase j := by
      intro a ha b hab
      simp only [Finset.mem_erase] at ha ⊢
      refine ⟨?_, ?_, hs a ha.2.2 b hab⟩
      · rintro rfl
        exact ha.2.1 (hab.symm.unique hf hij.symm)
      · rintro rfl
        exact ha.1 (hab.symm.unique hf hij)
    obtain ⟨n,hn,he⟩ := ih _ small closed
    refine ⟨n+1, ?_, ?_⟩
    · have hi' := Finset.card_erase_add_one hi
      have hj' := Finset.card_erase_add_one hj
      omega
    · rw [← Finset.add_sum_erase s g hi, ← Finset.add_sum_erase _ g hj,
          ← add_assoc, hg i j hij, he, add_nsmul, one_nsmul, add_comm]

theorem label_sum_zero (hm : w ≠ 1) (hf : Function.Bijective (frame c w X Y))
    (s : Finset ι) (hs : ∀ i ∈ s, ∀ j, Mates w X Y i j → j ∈ s)
    (h4 : 4 ∣ s.card) : (∑ i ∈ s, label w (Y i)) = 0 := by
  obtain ⟨n,hn,he⟩ := pair_sum hm hf (fun i => label w (Y i)) (1+w)
    (fun _ _ h => h.label_sum) s hs
  rw [hn] at h4
  obtain ⟨m, hm'⟩ := (Nat.mul_dvd_mul_iff_left (a:=2) (b:=2) (c:=n) (by decide)).mp h4
  rw [he, hm', mul_nsmul, two_nsmul, cancel₂, smul_zero]

variable [Fintype ι]

theorem binary_sum (hm : w ≠ 1) (hf : Function.Bijective (frame c w X Y))
    (hB : Balanced X) (v : F → F) (hv : Binary v) :
    (∑ i, v (X i) * label w (Y i)) = 0 := by
  have h := label_sum_zero hm hf (Finset.univ.filter (fun i => v (X i) = 1))
    (by
      intro i hi j hij
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hij.1] using hi)
    (by rw [Finset.card_filter]; exact hB v hv)
  rw [Finset.sum_filter] at h
  refine (Finset.sum_congr rfl ?_).trans h
  intro i _
  rcases hv.1 (X i) with hi | hi <;> simp [hi]

def coord (n : ℕ) (x : F) : F := bit ((num x).testBit n)

theorem coords : Binary (coord 0) ∧ Binary (coord 1) ∧ Binary (coord 2) := by
  unfold Binary
  decide +kernel

/-- In the chosen basis the squares of 1, t, t² are 1, t², t² + t. -/
theorem square_expand (x : F) :
    x^2 = coord 0 x + f 4 * coord 1 x + f 6 * coord 2 x :=
  (show ∀ y : F, y^2 = coord 0 y + f 4 * coord 1 y + f 6 * coord 2 y by
    decide +kernel) x

theorem weighted_sum (hm : w ≠ 1) (hf : Function.Bijective (frame c w X Y))
    (hB : Balanced X) : (∑ i, X i ^ 2 * label w (Y i)) = 0 := by
  obtain ⟨hv₀,hv₁,hv₂⟩ := coords
  simp only [square_expand, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    binary_sum hm hf hB _ hv₀, binary_sum hm hf hB _ hv₁, binary_sum hm hf hB _ hv₂,
    mul_zero, add_zero]

theorem square_sum (g : ι → F) : (∑ i, g i) ^ 2 = ∑ i, g i ^ 2 :=
  map_sum (frobenius F 2) g Finset.univ

end Reg

theorem regular {ι : Type} [Fintype ι] (c w : F) (X Y : ι → F)
    (hw : w ≠ 0) (hm : w ≠ 1) (hf : Function.Bijective (frame c w X Y)) :
    (∀ f : F → F, (∑ i, f (X i)) = 0) ∧
    ((∑ i, Y i) ^ 2 + w * (∑ i, Y i) = 0) ∧
    (Balanced X → (∑ i, X i * Y i) ^ 2 + w * (∑ i, X i ^ 2 * Y i) = 0) := by
  -- Bijectivity already excludes w = 0, and the pairing only needs w ≠ 1.
  have _ := hw
  refine ⟨?_, ?_, ?_⟩
  · intro g
    obtain ⟨n,_,hn⟩ := Reg.pair_sum hm hf (fun i => g (X i)) 0
      (fun i j h => by rw [h.1, cancel₂]) Finset.univ (by simp)
    exact hn.trans (smul_zero _)
  · have card := Fintype.card_congr (Equiv.ofBijective _ hf)
    simp only [Fintype.card_prod, Fintype.card_bool,
      show Fintype.card F = 8 from Fintype.card_fin 8] at card
    have card16 : Fintype.card ι = 16 := by omega
    rw [Reg.square_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Reg.label_sum_zero hm hf Finset.univ (by simp)
      (by rw [Finset.card_univ, card16]; decide)
  · intro hB
    rw [Reg.square_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans (Reg.weighted_sum hm hf hB)
    intro i _
    simp only [Reg.label, mul_pow, mul_add, ← mul_assoc, mul_comm w (X i ^ 2)]

end Tiles.C3

/-! ## The exceptional exponent -/

namespace Tiles.C3
namespace ZR

variable {ι : Type} [Fintype ι]

def px (a : F) (d : Bool) (z : F) := a * bit d + z
def py (a b : F) (d : Bool) (z y : F) := y + bit d * (b + a*z^2)

/-- The half-row at exponent zero, before adding the last bit. -/
def X (R : Row ι) (i : Bool × ι) : F := px 1 i.1 (R.x 0 i.2)
def Y (c : F) (R : Row ι) (i : Bool × ι) : F :=
  py 1 c i.1 (R.x 0 i.2) (R.y 0 i.2)

def fiber (R : Row ι) (x : F) := Finset.univ.filter (fun i => X R i = x)

def theta : F →+ F := AddMonoidHom.mk' (fun y => y^2 + y) (by
  intro y z
  rw [sqSum, add_add_add_comm])

/-- The two labels over each half-row index differ by one. -/
theorem moment {c : F} {R : Row ι} (h : Covers c R) (x : F) (G g : F → F)
    (hG : ∑ y, G y = 0) (hg : ∀ y, G (y + 1) + G y = g y) :
    ∑ i ∈ fiber R x, g (Y c R i) = 0 := by
  have hv : Function.Bijective (fun z : (Bool × ι) × Bool =>
      (X R z.1, Y c R z.1 + bit z.2)) := by
    have he := (h 0).comp (Equiv.prodAssoc Bool ι Bool).bijective
    simp only [t_zero, one_pow, Function.comp_def, frame, Equiv.prodAssoc_apply, one_mul] at he
    simpa only [X, Y, px, py, one_mul] using he
  calc
    _ = ∑ z : (Bool × ι) × Bool, if X R z.1 = x then G (Y c R z.1 + bit z.2) else 0 := by
      rw [Fintype.sum_prod_type, fiber, Finset.sum_filter]
      apply Fintype.sum_congr
      intro i
      rw [Fintype.sum_bool]
      by_cases hi : X R i = x <;> simp [hi, hg]
    _ = ∑ xy : F × F, if xy.1 = x then G xy.2 else 0 :=
      Fintype.sum_equiv (Equiv.ofBijective _ hv) _ _ (fun _ => rfl)
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : z = x <;> simp [hz, hG]

theorem even {c : F} {R : Row ι} (h : Covers c R) (x : F) :
    ∑ _i ∈ fiber R x, (1 : F) = 0 :=
  moment h x (fun y => y) (fun _ => 1) (by decide +kernel) (by decide +kernel)

theorem labels {c : F} {R : Row ι} (h : Covers c R) (x : F) :
    ∑ i ∈ fiber R x, theta (Y c R i) = 0 :=
  moment h x (fun y => y^3 + y) theta (by decide +kernel) (by decide +kernel)

/-- Compare labels at two targets related by toggling a prefix bit.
The part of the change depending only on the target cancels by parity. -/
theorem toggle {c : F} {R : Row ι} (h : Covers c R) (x a b : F)
    (σ : Equiv.Perm (Bool × ι)) (L : Bool × ι → F)
    (hx : ∀ i, X R (σ i) = X R i + a)
    (hy : ∀ i, Y c R (σ i) = Y c R i + (b + a * (X R i)^2) + L i) :
    theta (∑ i ∈ fiber R x, L i) = 0 := by
  have hc : ∑ _i ∈ fiber R x, theta (b + a*x^2) = 0 := by
    simpa only [Finset.sum_mul, one_mul, zero_mul] using
      congrArg (· * theta (b + a*x^2)) (even h x)
  calc
    _ = (∑ i ∈ fiber R x, theta (Y c R i)) +
        (∑ _i ∈ fiber R x, theta (b + a*x^2)) + ∑ i ∈ fiber R x, theta (L i) := by
      rw [labels h x, hc, zero_add, zero_add, map_sum]
    _ = ∑ i ∈ fiber R x, theta (Y c R (σ i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have he : X R i = x := (Finset.mem_filter.mp hi).2
      simp only [hy, he, map_add]
    _ = ∑ i ∈ fiber R (x + a), theta (Y c R i) := by
      simp only [fiber, Finset.sum_filter]
      apply Fintype.sum_equiv σ
      intro i
      simp only [hx, add_left_inj]
    _ = 0 := labels h _

theorem bit_sum {α : Type} (s : Finset α) (v : α → Bool) :
    theta (∑ i ∈ s, bit (v i)) = 0 := by
  rw [map_sum]
  apply Finset.sum_eq_zero
  exact fun i _ => (show ∀ b, theta (bit b) = 0 by decide +kernel) (v i)

theorem independent : ∀ (a e d : F), a ≠ 0 → a ≠ 1 → theta e = 0 → theta d = 0 →
    theta ((a + a^2)*e + a^3*d) = 0 → e = 0 ∧ d = 0 := by decide +kernel

omit [Fintype ι] in
theorem pairX (p : E) (hp : p.k = 0) (R : Row ι) (i : Bool × ι) :
    (addPair p R).x 0 i = px p.a i.1 (R.x 0 i.2) := by
  rcases i with ⟨_ | _, i⟩ <;> simp [addPair, hp, px]

omit [Fintype ι] in
theorem pairY (p : E) (hp : p.k = 0) (R : Row ι) (i : Bool × ι) :
    (addPair p R).y 0 i = py p.a p.b i.1 (R.x 0 i.2) (R.y 0 i.2) := by
  rcases i with ⟨_ | _, i⟩ <;> simp [addPair, hp, py]
  ring

theorem bit_not (d : Bool) : bit (!d) = bit d + 1 := by cases d <;> simp
theorem bit_sq (d : Bool) : (bit d)^2 = bit d := by cases d <;> simp

theorem flipX (a : F) (d : Bool) (z : F) : px a (!d) z = px a d z + a := by
  rw [px, px, bit_not]
  ring

theorem flipY (a b : F) (d : Bool) (z y : F) :
    py a b (!d) z y = py a b d z y + (b + a * (px a d z)^2) + a^3 * bit d := by
  simp only [py, px, bit_not, sqSum, mul_pow, bit_sq]
  ring_nf
  simp [show (2 : F) = 0 by decide]

theorem liftX (r : F) (e : Bool) (z a : F) : px r e (z + a) = px r e z + a :=
  (add_assoc _ _ _).symm

/-- Propagating a toggle past another prefix bit contributes the commutator. -/
theorem liftY (r s : F) (e : Bool) (z y a b L : F) :
    py r s e (z+a) (y + (b + a*z^2) + L) =
    py r s e z y + (b + a * (px r e z)^2) + ((a*r^2 + r*a^2)*bit e + L) := by
  simp only [py, px, sqSum, mul_pow, bit_sq]
  ring_nf
  simp [show (2 : F) = 0 by decide]

def swapD (ι : Type) : Equiv.Perm (Bool × Bool × ι) :=
  ⟨fun i => (i.1, !i.2.1, i.2.2), fun i => (i.1, !i.2.1, i.2.2),
   fun i => by simp, fun i => by simp⟩

def swapH (ι : Type) : Equiv.Perm (Bool × Bool × Bool × ι) :=
  ⟨fun i => (i.1, i.2.1, !i.2.2.1, i.2.2.2), fun i => (i.1, i.2.1, !i.2.2.1, i.2.2.2),
   fun i => by simp, fun i => by simp⟩

theorem first_bits {c : F} {p : E} {R : Row ι} (hp : p.k = 0) (hp0 : p.a ≠ 0)
    (hp1 : p.a ≠ 1) (h : Covers c (addPair p R)) (x : F) :
    (∑ i ∈ fiber (addPair p R) x, bit i.1) = 0 ∧
    (∑ i ∈ fiber (addPair p R) x, bit i.2.1) = 0 := by
  have hs := toggle h x p.a p.b (swapD ι)
    (fun i => (p.a + p.a^2)*bit i.1 + p.a^3 * bit i.2.1)
    (by
      intro i
      simp only [swapD, Equiv.coe_fn_mk, X, pairX p hp, flipX, liftX])
    (by
      intro i
      simp only [swapD, Equiv.coe_fn_mk, X, Y, pairX p hp, pairY p hp, flipX, flipY,
        liftY, one_pow, mul_one, one_mul])
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have he := bit_sum (fiber (addPair p R) x) (fun i => i.1)
  have hd := bit_sum (fiber (addPair p R) x) (fun i => i.2.1)
  exact independent p.a _ _ hp0 hp1 he hd hs

theorem last_bit {c : F} {p q : E} {R : Row ι} (hp : p.k = 0) (hq : q.k = 0)
    (hp0 : p.a ≠ 0) (hp1 : p.a ≠ 1) (hq0 : q.a ≠ 0) (hq1 : q.a ≠ 1)
    (h : Covers c (addPair p (addPair q R))) (x : F) :
    (∑ i ∈ fiber (addPair p (addPair q R)) x, bit i.2.2.1) = 0 := by
  have hs := toggle h x q.a q.b (swapH ι)
    (fun i => (q.a + q.a^2)*bit i.1 + ((q.a*p.a^2 + p.a*q.a^2)*bit i.2.1 +
      q.a^3 * bit i.2.2.1))
    (by
      intro i
      simp only [swapH, Equiv.coe_fn_mk, X, pairX p hp, pairX q hq, flipX, liftX])
    (by
      intro i
      simp only [swapH, Equiv.coe_fn_mk, X, Y, pairX p hp, pairY p hp, pairX q hq, pairY q hq,
        flipX, flipY, liftX, liftY, one_pow, mul_one, one_mul])
  have hd := (first_bits hp hp0 hp1 h x).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero, zero_add] at hs
  have he := bit_sum (fiber (addPair p (addPair q R)) x) (fun i => i.1)
  have hh := bit_sum (fiber (addPair p (addPair q R)) x) (fun i => i.2.2.1)
  exact (independent q.a _ _ hq0 hq1 he hh hs).2

/-- In each fiber the first coordinate of the suffix has zero sum. -/
theorem suffix {c : F} {p : E} {R : Row ι} (hp : p.k = 0) (hp0 : p.a ≠ 0)
    (hp1 : p.a ≠ 1) (h : Covers c (addPair p R)) (x : F) :
    (∑ i ∈ fiber (addPair p R) x, R.x 0 i.2.2) = 0 := by
  have ht : (∑ i ∈ fiber (addPair p R) x, X (addPair p R) i) = 0 := by
    calc
      _ = ∑ _i ∈ fiber (addPair p R) x, x :=
        Finset.sum_congr rfl (fun _ hi => (Finset.mem_filter.mp hi).2)
      _ = 0 := by
        simpa only [Finset.sum_mul, one_mul, zero_mul] using congrArg (· * x) (even h x)
  obtain ⟨he, hd⟩ := first_bits hp hp0 hp1 h x
  simpa only [X, pairX p hp, px, one_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, he, hd, mul_zero, zero_add] using ht

def code (p q : F) (u : Bool × Bool × Bool) := bit u.1 + (p * bit u.2.1 + q * bit u.2.2)

theorem span : ∀ p q : F, p ≠ 0 → p ≠ 1 → q ≠ 0 → q ≠ 1 → q ≠ p → q ≠ p + 1 →
    ∀ z, ∃ u, code p q u = z := by decide +kernel

/-- The three binary coordinates select each suffix index exactly once. -/
theorem collapse (z : ι → F) {p q : F} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqp : q ≠ p) (hqp1 : q ≠ p + 1) :
    (∑ e : Bool, ∑ d : Bool, ∑ b : Bool, ∑ i : ι,
      if bit e + (p * bit d + q * bit b) = z i then z i else 0) = ∑ i, z i := by
  have hb : Function.Bijective (code p q) := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    have hf : Fintype.card F = 8 := Fintype.card_fin 8
    exact ⟨span p q hp0 hp1 hq0 hq1 hqp hqp1, by simp [hf]⟩
  calc
    _ = ∑ u : Bool × Bool × Bool, ∑ i, if code p q u = z i then z i else 0 := by
      simp only [Fintype.sum_prod_type, code]
      rfl
    _ = ∑ y : F, ∑ i, if y = z i then z i else 0 :=
      Fintype.sum_equiv (Equiv.ofBijective _ hb) _ _ (fun _ => rfl)
    _ = _ := by rw [Finset.sum_comm]; simp

theorem shift_one (a b z c : F) : a + (b + z) = c ↔ a + (b + c) = z := by
  rw [← add_assoc, ← add_assoc, add_comm _ c, ← subF c _, sub_eq_iff_eq_add, add_comm z, eq_comm]

theorem shift_two (a b c z : F) : a + (b + (c + z)) = 0 ↔ a + (b + c) = z := by
  rw [← add_assoc b c z, ← add_assoc, ← subF _ z, sub_eq_zero]

end ZR

theorem zero_one {ι : Type} [Fintype ι] (c : F) (p : E) (R : Row ι)
    (hp : p.k = 0) (hp0 : p.a ≠ 0) (hp1 : p.a ≠ 1)
    (h : Covers c (addPair p R)) : total R 0 = 0 := by
  obtain ⟨q,hq0,hq1,hqp,hqp1⟩ := (show ∀ a : F, ∃ b : F,
    b ≠ 0 ∧ b ≠ 1 ∧ b ≠ a ∧ b ≠ a+1 by decide +kernel) p.a
  rw [total, ← ZR.collapse (R.x 0) hp0 hp1 hq0 hq1 hqp hqp1]
  conv_lhs =>
    enter [2, e]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  simpa only [ZR.fiber, Finset.sum_filter, ZR.X, ZR.pairX p hp, ZR.px, one_mul,
    Fintype.sum_prod_type, ZR.shift_one] using ZR.suffix hp hp0 hp1 h (q * bit b)

theorem zero_two {ι : Type} [Fintype ι] (c : F) (p q : E) (R : Row ι)
    (hp : p.k = 0) (hq : q.k = 0) (hp0 : p.a ≠ 0) (hp1 : p.a ≠ 1)
    (hq0 : q.a ≠ 0) (hq1 : q.a ≠ 1) (hqp : q.a ≠ p.a) (hqp1 : q.a ≠ p.a + 1)
    (h : Covers c (addPair p (addPair q R))) : total R 0 = 0 := by
  have hs := ZR.suffix hp hp0 hp1 h 0
  have hh := ZR.last_bit hp hq hp0 hp1 hq0 hq1 h 0
  simp only [ZR.pairX q hq, ZR.px, Finset.sum_add_distrib, ← Finset.mul_sum,
    hh, mul_zero, zero_add] at hs
  rw [total, ← ZR.collapse (R.x 0) hp0 hp1 hq0 hq1 hqp hqp1]
  simpa only [ZR.fiber, Finset.sum_filter, ZR.X, ZR.pairX p hp, ZR.pairX q hq, ZR.px,
    one_mul, Fintype.sum_prod_type, ZR.shift_two] using hs

end Tiles.C3

/-! ## Cancellation on the cyclic group of order seven -/

namespace Tiles.C3

abbrev SeqF := K → F
/- On a row of exponent k, prepending a two-element set whose second element
has exponent r acts on certain coordinate sums by D. After dividing by
t(k)ⁿ this is just a cyclic difference. Its weighted sum W is zero.
Consequently an identity on the six nonzero rows often extends to the seventh. -/
def D (n : ℕ) (r : K) (z : SeqF) : SeqF := fun k => z k + t r ^ n * z (k-r)
def W (n : ℕ) (z : SeqF) : F := ∑ k, t (-k)^n * z k
def Mode (n : ℕ) (z : SeqF) : Prop := ∃ c, ∀ k, z k = t k ^ n * c
def Flat (z : SeqF) : Prop := ∀ k : K, k ≠ 0 → z k = 0

theorem selfEq {a b : F} : a+b=0 ↔ a=b := by
  rw [← subF, sub_eq_zero]
theorem dup (a b : F) : a + (a + b) = b := by rw [← add_assoc,cancel₂,zero_add]
theorem canc (a b : F) : a + b + a = b := by rw [add_comm _ a,dup]
theorem t_mul_inv (k : K) : t k * t (-k) = 1 := by rw [mul_comm,t_inv]
theorem three_inj (x y : F) : x^3 = y^3 → x = y :=
  (show ∀ x y : F, x^3 = y^3 → x = y by decide +kernel) x y
theorem sqInj (x y : F) : x^2 = y^2 → x = y :=
  (show ∀ x y : F, x^2 = y^2 → x = y by decide +kernel) x y
theorem tc_ne {k : K} (h : k ≠ 0) : t k ^ 3 ≠ 1 := by
  intro he
  exact h (t_inj (three_inj _ _ (by simpa using he)))

theorem ratio (k r : K) : t k * t (-(k-r)) = t r := by
  rw [← t_add, neg_sub, add_sub_cancel]
theorem ratio' (k r : K) : t (-k) * t r = t (-(k-r)) := by
  rw [← t_add, neg_sub, sub_eq_neg_add]

theorem w_diff (n : ℕ) (r : K) (z : SeqF) : W n (D n r z) = 0 := by
  unfold W D
  simp only [mul_add, ← mul_assoc, ← mul_pow, ratio']
  rw [Finset.sum_add_distrib]
  have h := (Equiv.subRight r).sum_comp (fun k : K => t (-k)^n * z k)
  change (∑ k, t (-k)^n * z k) + (∑ k, t (-(k-r))^n * z (k-r)) = 0
  rw [show (∑ k, t (-(k-r))^n * z (k-r)) = ∑ k, t (-k)^n * z k from h, cancel₂]

theorem w_single (n : ℕ) (z : SeqF) (h : W n z = 0)
    (j : K) (hh : ∀ k, k ≠ j → z k = 0) : z = 0 := by
  have he : t (-j)^n * z j = 0 := by
    unfold W at h
    rw [Finset.sum_eq_single j] at h
    · exact h
    · intro k _ hk
      rw [hh k hk, mul_zero]
    · simp
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero n (t_ne _))
  funext k
  by_cases h : k = j
  · subst k; exact he'
  · exact hh k h

theorem w_mode (n : ℕ) {z : SeqF} (hz : W n z = 0) (he : Mode n z) : z = 0 := by
  obtain ⟨c,hc⟩ := he
  have h : (7 : F) = 1 := by decide
  unfold W at hz
  simp only [hc, ← mul_assoc, ← mul_pow, t_inv, one_pow, one_mul] at hz
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
  have hc0 : c = 0 := by simpa [h] using hz
  funext k
  simp [hc,hc0]

theorem D_mode (n : ℕ) {r : K} (hr : r ≠ 0) {z : SeqF}
    (h : Flat (D n r z)) : Mode n z := by
  have h0 := w_single n (D n r z) (w_diff n r z) 0 h
  have h1 (k : K) : z (k+r) = t r ^ n * z k := by
    have := congrFun h0 (k+r)
    simp only [D, add_sub_cancel_right, Pi.zero_apply] at this
    exact selfEq.mp this
  have hi (i : ℕ) : z (i • r) = t (i • r) ^ n * z 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [succ_nsmul,h1,ih,t_add,mul_pow]
      ring
  refine ⟨z 0, fun k => ?_⟩
  obtain ⟨i,hi'⟩ := (show ∀ r k : K, r ≠ 0 → ∃ i : Fin 7, i.val • r = k
    by decide +kernel) r k hr
  rw [← hi']
  exact hi i.val

theorem DD_mode (n : ℕ) {r s : K} (hr : r ≠ 0) (hs : s ≠ 0) {z : SeqF}
    (h : Flat (D n r (D n s z))) : Mode n z := by
  have h0 := w_mode n (w_diff n s z) (D_mode n hr h)
  exact D_mode n hs (by rw [h0]; intro k _; rfl)

/-- A cyclic transversal is affine in its multiplicative coordinate. -/
def Aff (b : K → E) : Prop := ∃ c d : F, ∀ k, (b k).a = c + t k * d

/-- Information retained for a suffix whose binary factors have nonzero exponents. -/
def Tail (b : K → E) (z : SeqF) : Prop := W 1 z = 0 ∧ (z = 0 → Aff b)

theorem Tail.step {b : K → E} {z : SeqF} {r : K} (hz : Tail b z) (hr : r ≠ 0) :
    Tail b (D 1 r z) := by
  refine ⟨w_diff _ _ _, fun h => hz.2 (w_mode _ hz.1 (D_mode _ hr ?_))⟩
  rw [h]; intro k _; rfl

theorem Tail.finish {b : K → E} {z : SeqF} (hz : Tail b z) (h : Flat z) :
    Aff b := hz.2 (w_single 1 z hz.1 0 h)

theorem tail_init (b : K → E) (p : E) (hp : p.k ≠ 0) :
    Tail b (fun k => p.a + (b k).a + t p.k * (b (k-p.k)).a) := by
  have h : 1 + t p.k ≠ 0 := by
    intro he; exact hp (t_inj ((selfEq.mp he).symm.trans t_zero.symm))
  let c := p.a / (1 + t p.k)
  have hc : c + t p.k * c = p.a := by
    rw [← one_add_mul]
    exact mul_div_cancel₀ _ h
  let z : SeqF := fun k => c + (b k).a
  have e : (fun k => p.a + (b k).a + t p.k * (b (k-p.k)).a) = D 1 p.k z := by
    funext k
    rw [← hc]
    simp only [D,z,pow_one]
    ring
  rw [e]
  refine ⟨w_diff _ _ _, fun hz => ?_⟩
  obtain ⟨d,hd⟩ := D_mode 1 hp (z:=z) (by rw [hz]; intro k _; rfl)
  refine ⟨c,d, fun k => ?_⟩
  have hk := hd k
  simp only [z,pow_one] at hk
  rw [← hk,dup]

end Tiles.C3

/-! ## Constraints on the first coordinate of the transversal -/

namespace Tiles.C3

def obstruct (z : SeqF) : SeqF := fun k => z k ^ 2 + t k ^ 3 * z k
def twist (p : F) (z : SeqF) : SeqF := fun k => p * (z k)^2
def crossSum (p : F) (z : SeqF) : SeqF := fun k => p * z k ^ 2 + p ^ 2 * z k

theorem obstruct_D (r : K) (z : SeqF) :
    obstruct (D 3 r z) = D 6 r (obstruct z) := by
  funext k
  simp only [obstruct,D,sqSum]
  rw [show t k = t r * t (k-r) by rw [← t_add,add_sub_cancel]]
  ring

theorem mode_nil (n : ℕ) {z : SeqF} (h0 : z 0 = 0) (h : Flat z) : Mode n z := by
  refine ⟨0, fun k => ?_⟩
  rw [mul_zero]
  by_cases hk : k = 0
  · rwa [hk]
  · exact h k hk

theorem cube_surj (x : F) (h : x ≠ 0) : ∃ k : K, t k ^ 3 = x :=
  (show ∀ x : F, x ≠ 0 → ∃ k : K, t k ^ 3 = x by decide +kernel) x h

theorem miss_cross (p : F) : ∃ v : F, v ≠ 0 ∧ ∀ z : F, p*z^2 + p^2*z ≠ v :=
  (show ∀ p : F, ∃ v : F, v ≠ 0 ∧ ∀ z : F, p*z^2+p^2*z ≠ v by decide +kernel) p

theorem cross_zero {p : F} {z : SeqF} (h : Mode 3 (crossSum p z)) :
    crossSum p z = 0 := by
  obtain ⟨v,hv,hm⟩ := miss_cross p
  obtain ⟨c,hc⟩ := h
  have he : c = 0 := by
    by_contra hne
    obtain ⟨k,hk⟩ := cube_surj (v / c) (div_ne_zero hv hne)
    exact hm (z k) ((hc k).trans (by rw [hk, div_mul_cancel₀ _ hne]))
  funext k
  rw [hc, he,mul_zero,Pi.zero_apply]

theorem mode_cross {b : K → E} {p : F} (hp : p ≠ 0) {z : SeqF}
    (ht : Tail b z) (hJ : Mode 3 (crossSum p z)) (hL : Mode 6 (obstruct (twist p z))) :
    Aff b := by
  have hz (k : K) : z k = 0 ∨ z k = p := by
    have g := congrFun (cross_zero hJ) k
    change p * z k ^ 2 + p ^ 2 * z k = 0 at g
    rw [show p * z k ^ 2 + p ^ 2 * z k = p * (z k * (z k + p)) by ring] at g
    have := (mul_eq_zero.mp g).resolve_left hp
    rwa [mul_eq_zero,selfEq] at this
  obtain ⟨c,hc⟩ := hL
  obtain ⟨j,hj⟩ := t_surj p hp
  have c0 : c = 0 := by
    have ho : obstruct (twist p z) j = 0 := by
      simp only [obstruct,twist,hj]
      rcases hz j with h|h
      · simp [h]
      · rw [h,selfEq]
        ring
    exact (mul_eq_zero.mp ((hc j).symm.trans ho)).resolve_left (pow_ne_zero _ (t_ne _))
  apply ht.2
  apply w_single 1 z ht.1 j
  intro k hkj
  refine (hz k).resolve_right fun h => ?_
  have hh := hc k
  simp only [obstruct,twist,h,c0,mul_zero] at hh
  have hh' := selfEq.mp hh
  have e : p^3 = t k ^ 3 := by
    apply mul_right_cancel₀ (mul_ne_zero hp (pow_ne_zero 2 hp))
    exact (show p ^ 3 * (p * p ^ 2) = (p * p ^ 2) ^ 2 by ring).trans hh'
  exact hkj (t_inj ((three_inj _ _ e).symm.trans hj.symm))

/-- A nonzero height q singles out one row. Its cubic coefficient vanishes there. -/
def van (q : F) (z : SeqF) : SeqF := fun k => (q^3 + t k ^ 3) * (z k)^2

theorem mode_van {q : F} (hq : q ≠ 0) {b : K → E} {z : SeqF} (ht : Tail b z)
    (n : ℕ) (hm : Mode n (van q z)) : Aff b := by
  obtain ⟨j,hj⟩ := t_surj q hq
  obtain ⟨c,hc⟩ := hm
  have c0 : c = 0 := by
    have ht := hc j
    have hzero : van q z j = 0 := by simp [van,hj]
    exact (mul_eq_zero.mp (ht.symm.trans hzero)).resolve_left (pow_ne_zero _ (t_ne _))
  apply ht.2
  apply w_single 1 z ht.1 j
  intro k hkj
  have hn : q^3 + t k ^ 3 ≠ 0 := by
    intro he
    exact hkj (t_inj ((three_inj _ _ (selfEq.mp he)).symm.trans hj.symm))
  have he := hc k
  simp only [van,c0,mul_zero] at he
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left hn)

theorem bad_const {c : F} (hc : c ≠ 0) (h : Flat (fun _ => c)) : False :=
  hc (h 1 (by decide))

theorem bad_obstruct {c : F} (hc : c ≠ 0) (h : Flat (obstruct fun _ => c)) : False := by
  have ha (k : K) (hk : k ≠ 0) : c = t k ^ 3 := by
    have he := h k hk
    change c^2+t k ^ 3*c=0 at he
    rw [pow_two] at he
    exact mul_right_cancel₀ hc (selfEq.mp he)
  exact (show (1 : K) ≠ 2 by decide)
    (t_inj (three_inj _ _ ((ha 1 (by decide)).symm.trans (ha 2 (by decide)))))

end Tiles.C3

/-! ## Coordinate sums under multiplication by a binary factor -/

namespace Tiles.C3

variable {ι : Type} [Fintype ι]

/- Write x and y for the first and second coordinates after all the
choices with output exponent k. The five sums used below are those of
x, x³, y, xy and x²y. In the balanced case the last two obey
(∑ xy)² + t(k)³ ∑ x²y = 0. This removes the unknown central labels. -/
def mom (R : Row ι) (f : F → F → F) (k : K) := ∑ i, f (R.x k i) (R.y k i)

def cub (R : Row ι) := mom R (fun x _ => x^3)
def ht (R : Row ι) := mom R (fun _ y => y)
def mx (R : Row ι) := mom R (fun x y => x*y)
def mx₂ (R : Row ι) := mom R (fun x y => x^2*y)
def test (R : Row ι) : SeqF := fun k => mx R k ^ 2 + t k ^ 3 * mx₂ R k

theorem cover_total {R : Row ι} {c : F} (h : Covers c R) : Flat (total R) :=
  fun k hk => (regular _ _ _ _ (pow_ne_zero 3 (t_ne _)) (tc_ne hk) (h k)).1 id
theorem cover_cub {R : Row ι} {c : F} (h : Covers c R) : Flat (cub R) :=
  fun k hk => (regular _ _ _ _ (pow_ne_zero 3 (t_ne _)) (tc_ne hk) (h k)).1 (· ^ 3)
theorem cover_ht {R : Row ι} {c : F} (h : Covers c R) : Flat (obstruct (ht R)) :=
  fun k hk => (regular _ _ _ _ (pow_ne_zero 3 (t_ne _)) (tc_ne hk) (h k)).2.1
theorem cover_test {R : Row ι} {c : F} (h : Covers c R)
    (g : ∀ k, Balanced (R.x k)) : Flat (test R) :=
  fun k hk => (regular _ _ _ _ (pow_ne_zero 3 (t_ne _)) (tc_ne hk) (h k)).2.2 (g k)

theorem mom_step (R : Row ι) (p : E) (f : F → F → F) (k : K) :
    mom (addPair p R) f k = mom R f k +
      mom R (fun x y => f (p.a + t p.k*x) (p.b + t p.k^3*y + p.a*(t p.k*x)^2)) (k-p.k) := by
  simp [mom,Fintype.sum_prod_type,addPair,add_comm]

theorem pair_zero (c : F) : (∑ _ : Bool × ι, c) = 0 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,cancel₂]

theorem sum_fourth (f : ι → F) : (∑ i, f i) ^ 4 = ∑ i, f i ^ 4 := by
  simp only [show 4 = 2*2 by rfl, pow_mul, Reg.square_sum]

theorem total_first (p : E) (b : K → E) :
    total (addPair p (fromSeven b)) = fun k => p.a + (b k).a + t p.k * (b (k - p.k)).a := by
  funext k
  simp [total,Fintype.sum_prod_type,addPair,fromSeven,add_assoc,add_comm,add_left_comm]

variable (p : E) (R : Row (Bool × ι))

theorem total_pair : total (addPair p R) = D 1 p.k (total R) := by
  funext k
  change mom (addPair p R) (fun x _ => x) k = _
  rw [mom_step]
  simp only [mom,total,D,Finset.sum_add_distrib,pair_zero,← Finset.mul_sum,zero_add,pow_one]

theorem cube_bin (a x : F) : (a+x)^3 = a^3 + x^3 + a^2*x + a*x^2 := by
  rw [pow_succ, sqSum]
  ring

theorem cub_pair (k : K) : cub (addPair p R) k = D 3 p.k (cub R) k +
    p.a^2 * t p.k * total R (k-p.k) + p.a * t p.k^2 * (total R (k-p.k))^2 := by
  unfold cub
  rw [mom_step]
  simp only [mom,D,total,cube_bin,mul_pow,Finset.sum_add_distrib,pair_zero,
    ← Finset.mul_sum,Reg.square_sum,zero_add]
  ring

theorem ht_pair (k : K) : ht (addPair p R) k = D 3 p.k (ht R) k +
    p.a * t p.k^2 * (total R (k-p.k))^2 := by
  unfold ht
  rw [mom_step]
  simp only [mom,D,total,mul_pow,Finset.sum_add_distrib,pair_zero,← Finset.mul_sum,
    Reg.square_sum,zero_add]
  ring

theorem prod_xy (a b l x y : F) :
    (a + l*x)*(b + l^3*y + a*(l*x)^2) =
      a*b + b*l*x + a*l^3*y + l^4*(x*y) + a^2*l^2*x^2 + a*l^3*x^3 := by ring
theorem prod_xxy (a b l x y : F) :
    (a + l*x)^2*(b + l^3*y + a*(l*x)^2) =
      a^2*b + b*l^2*x^2 + a^2*l^3*y + l^5*(x^2*y) + a^3*l^2*x^2 + a*l^4*x^4 := by
  rw [sqSum];ring

theorem mx_pair (k : K) : mx (addPair p R) k = D 4 p.k (mx R) k +
    p.b*t p.k*total R (k-p.k) + p.a*t p.k^3*ht R (k-p.k) +
    p.a^2*t p.k^2*(total R (k-p.k))^2 + p.a*t p.k^3*cub R (k-p.k) := by
  unfold mx
  rw [mom_step]
  simp only [prod_xy, mom, D, total, cub, ht, Finset.sum_add_distrib, pair_zero,zero_add,
     Finset.mul_sum,Reg.square_sum]
  simp only [← Finset.mul_sum]
  ring

theorem mx₂_pair (k : K) : mx₂ (addPair p R) k = D 5 p.k (mx₂ R) k +
    p.b*t p.k^2*(total R (k-p.k))^2 + p.a^2*t p.k^3*ht R (k-p.k) +
    p.a^3*t p.k^2*(total R (k-p.k))^2 + p.a*t p.k^4*(total R (k-p.k))^4 := by
  unfold mx₂
  rw [mom_step]
  simp only [prod_xxy, mom, D, total, ht, Finset.sum_add_distrib, pair_zero,zero_add,
     Finset.mul_sum,Reg.square_sum,sum_fourth]
  simp only [← Finset.mul_sum]
  ring

end Tiles.C3

/-! ## Divisibility of counts for linear tests -/

namespace Tiles.C3

variable {ι : Type} [Fintype ι]

def portion (x : ι → F) (v : F → F) : ℕ := ∑ i, if v (x i) = 1 then 1 else 0

def Divides (m : ℕ) (R : Row ι) : Prop :=
  ∀ k v, Binary v → m ∣ portion (R.x k) v

theorem portion_shift (x : ι → F) (v : F → F) (hv : Binary v) (a : F) :
    portion (fun i => a + x i) v = portion x v ∨
    portion (fun i => a + x i) v + portion x v = Fintype.card ι := by
  rcases hv.1 a with ha|ha
  · left; simp [portion,hv.2,ha]
  · right
    unfold portion
    rw [← Finset.sum_add_distrib]
    have g (i : ι) : (if v (a + x i) = 1 then (1:ℕ) else 0) +
        (if v (x i) = 1 then (1:ℕ) else 0) = 1 := by
      rcases hv.1 (x i) with hi|hi <;> simp [hv.2, ha, hi, cancel₂]
    simp [g]

theorem portion_pair (p : E) (R : Row ι) (k : K) (v : F → F) :
    portion ((addPair p R).x k) v =
    portion (fun i => p.a + t p.k * R.x (k-p.k) i) v + portion (R.x k) v := by
  simp [portion, Fintype.sum_prod_type, addPair]

theorem Divides.keep {R : Row ι} {m : ℕ} (h : Divides m R) (p : E)
    (hd : m ∣ Fintype.card ι) : Divides m (addPair p R) := by
  intro k v hv
  rw [portion_pair]
  refine dvd_add ?_ (h k v hv)
  have hm : Binary (fun a => v (t p.k * a)) :=
    ⟨fun x => hv.1 _, fun x y => by simp only [mul_add, hv.2]⟩
  have hw : m ∣ portion (fun i => t p.k * R.x (k-p.k) i) v := h (k-p.k) _ hm
  rcases portion_shift (fun i => t p.k * R.x (k-p.k) i) v hv p.a with h'|h'
  · rwa [h']
  · rw [← h'] at hd
    exact (Nat.dvd_add_iff_left hw).mpr hd

theorem Divides.twice {R : Row ι} {m : ℕ} (h : Divides m R) (p : E)
    (hp : p.k = 0) (hd : 2*m ∣ Fintype.card ι) : Divides (2*m) (addPair p R) := by
  intro k v hv
  rw [portion_pair,hp,t_zero, sub_zero]
  simp only [one_mul]
  rcases portion_shift (R.x k) v hv p.a with h'|h'
  · rw [h',← two_mul]
    exact Nat.mul_dvd_mul_left _ (h k v hv)
  · rwa [h']

theorem div_one (R : Row ι) : Divides 1 R := fun _ _ _ => one_dvd _

theorem div_first (p : E) (R : Row (Bool × ι)) (hp : p.k = 0) : Divides 2 (addPair p R) :=
  (div_one R).twice p hp (by simp)

theorem card_four : 4 ∣ Fintype.card (Bool × Bool × ι) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,← mul_assoc]
  exact dvd_mul_right 4 _

theorem two_pure (p q : E) (R : Row (Bool × ι)) (hp : p.k = 0) (hq : q.k = 0) :
    Divides 4 (addPair p (addPair q R)) :=
  (div_first q R hq).twice p hp card_four

theorem div_between (p r q : E) (R : Row (Bool × ι)) (hp : p.k = 0) (hq : q.k = 0) :
    Divides 4 (addPair p (addPair r (addPair q R))) :=
  ((div_first q R hq).keep r (by simp)).twice p hp card_four

theorem checked_test {R : Row ι} {c : F} (h : Covers c R) (hd : Divides 4 R) :
    Flat (test R) := cover_test h hd

end Tiles.C3

/-! ## Propagation of the summation identities -/

namespace Tiles.C3

variable {ι : Type} [Fintype ι] {p q r : E} {R : Row (Bool × ι)}

theorem D_zero (n : ℕ) (z : SeqF) : D n 0 z = 0 := by
  funext k; simp [D]
theorem D_nul (n : ℕ) (r : K) : D n r 0 = 0 := by
  funext k; simp [D]

theorem total_pure (hp : p.k = 0) (R : Row (Bool × ι)) :
    total (addPair p R) = 0 := by rw [total_pair, hp, D_zero]
theorem total_keep (p : E) (h0 : total R = 0) : total (addPair p R) = 0 := by
  rw [total_pair, h0,D_nul]

theorem cub_keep (p : E) (h0 : total R = 0) : cub (addPair p R) = D 3 p.k (cub R) := by
  funext k; simp [cub_pair,h0]
theorem ht_keep (p : E) (h0 : total R = 0) : ht (addPair p R) = D 3 p.k (ht R) := by
  funext k; simp [ht_pair,h0]
theorem cub_pure (hp : p.k = 0) (R : Row (Bool × ι)) :
    cub (addPair p R) = crossSum p.a (total R) := by
  funext k; simp [cub_pair,hp,D_zero,crossSum,add_comm]
theorem ht_pure (hp : p.k = 0) (R : Row (Bool × ι)) :
    ht (addPair p R) = twist p.a (total R) := by
  funext k; simp [ht_pair,hp,D_zero,twist]

def aux (R : Row ι) : SeqF :=
  fun k => (ht R k + cub R k)^2 + t k ^ 3 * ht R k

theorem aux_pure (hq : q.k = 0) (R : Row (Bool × ι)) :
    aux (addPair q R) = fun k => q.a * van q.a (total R) k := by
  unfold aux
  rw [ht_pure hq,cub_pure hq]
  funext k
  simp only [twist,crossSum,dup,van]
  ring

theorem aux_step (r : E) (h0 : total R = 0) :
    aux (addPair r R) = D 6 r.k (aux R) := by
  unfold aux
  rw [ht_keep r h0, cub_keep r h0]
  funext k
  simp only [D,sqSum]
  rw [show t k = t r.k * t (k-r.k) by rw [← t_add,add_sub_cancel]]
  ring

theorem test_pure (hp : p.k = 0) (h0 : total R = 0) :
    test (addPair p R) = fun k => p.a^2 * aux R k := by
  funext k
  simp only [test,mx_pair,mx₂_pair,hp,h0,D_zero,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 4 ≠ 0),mul_zero,zero_add,add_zero,t_zero,one_pow,mul_one,sub_zero,aux]
  ring

theorem test_step (r : E) (h0 : total R = 0) (hl : ht R = 0) (hc : cub R = 0) :
    test (addPair r R) = D 8 r.k (test R) := by
  funext k
  simp only [test,mx_pair,mx₂_pair,h0,hl,hc,D,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 4 ≠ 0),mul_zero,add_zero,sqSum]
  rw [show t k = t r.k * t (k-r.k) by rw [← t_add,add_sub_cancel]]
  ring

theorem test_two (hp : p.k = 0) (hq : q.k = 0) (R : Row (Bool × ι)) :
    test (addPair p (addPair q R)) = fun k => p.a^2*q.a * van q.a (total R) k := by
  rw [test_pure hp (total_pure hq R),aux_pure hq]
  funext k
  rw [mul_assoc]

theorem test_split (hp : p.k = 0) (r : E) (hq : q.k = 0) (R : Row (Bool × ι)) :
    test (addPair p (addPair r (addPair q R))) =
      fun k => p.a^2*q.a * D 6 r.k (van q.a (total R)) k := by
  have h0 := total_pure hq R
  rw [test_pure hp (total_keep r h0),aux_step r h0,aux_pure hq]
  funext k
  simp only [D]
  ring

theorem test_ahead (r : E) (hp : p.k = 0) (hq : q.k = 0) (R : Row (Bool × ι)) :
    test (addPair r (addPair p (addPair q R))) =
      fun k => p.a^2*q.a * D 8 r.k (van q.a (total R)) k := by
  have h := total_pure hq R
  have hl : ht (addPair p (addPair q R)) = 0 := by
    rw [ht_keep p h, hp, D_zero]
  have hc : cub (addPair p (addPair q R)) = 0 := by
    rw [cub_keep p h, hp, D_zero]
  rw [test_step r (total_pure hp _) hl hc,test_two hp hq]
  funext k
  simp only [D]
  ring

theorem flat_unscale {z : SeqF} {a : F} (ha : a ≠ 0) (h : Flat (fun k => a*z k)) :
    Flat z := fun k hk => (mul_eq_zero.mp (h k hk)).resolve_left ha

theorem tail_1 (b : K → E) {p : E} (hp : p.k ≠ 0) :
    Tail b (total (addPair p (fromSeven b))) := by rw [total_first]; exact tail_init b p hp

theorem tail_succ {b : K → E} (hp : p.k ≠ 0) (ht : Tail b (total R)) :
    Tail b (total (addPair p R)) := by rw [total_pair]; exact ht.step hp

end Tiles.C3

/-! ## Projection, slicing and affine changes of coordinates -/

namespace Tiles.C3

def Proj (u p q r s : E) := Function.Injective (fun z : Bool × I =>
    ((pick u z.1 * block p q r s z.2).a, (block p q r s z.2).k))

theorem lastBit (v : E) (hv : v = ⟨0,1,0⟩) (l : Bool) :
    pick v l = ⟨0,bit l,0⟩ := by cases l <;> simp [hv]; rfl

/-- A repeated projection in the prefix would be an available displacement
of the final pair at some output exponent. -/
theorem projection {u p q r s v : E} {b : K → E} (hb : ∀ j, (b j).k = j)
    (huk : u.k = 0) (hv : v = ⟨0,1,0⟩) (he : Exact u p q r s b v) :
    Proj u p q r s := by
  let P (i : Bool × I) := pick u i.1 * block p q r s i.2
  intro i j heq
  have ha : (P i).a = (P j).a := congrArg Prod.fst heq
  have hk : (P i).k = (P j).k := by
    simp only [P,mul_k,CA.pick_zero u huk,zero_add]
    exact congrArg Prod.snd heq
  obtain ⟨k,d,hd⟩ := (show ∀ a : F, ∃ (k : K) (d : Bool), t k^3 * bit d = a
    by decide +kernel) ((P i).b+(P j).b)
  let l := k - (P j).k
  have h : P i * b l * pick v d = P j * b l * pick v false := by
    rw [pick_false,mul_one,lastBit v hv]
    apply E.ext
    · simp [ha,hk]
    · have hl : (P j).k + (b l).k = k := by simp [hb,l]
      simp only [mul_b,mul_k,mul_a,hk,ha,hl,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,hd]
      rw [show (P i).b + t (P j).k ^ 3 * (b l).b +
          (P j).a * (t (P j).k * (b l).a)^2 + ((P i).b+(P j).b) =
          ((P i).b+(P i).b) + ((P j).b + t (P j).k ^ 3 * (b l).b +
          (P j).a * (t (P j).k * (b l).a)^2) by ring, cancel₂,zero_add]
    · simp [hk]
  have he' := he.1 (a₁ := (i.1,i.2,l,d)) (a₂ := (j.1,j.2,l,false)) h
  exact congrArg (fun x : Bool × I × K × Bool => (x.1,x.2.1)) he'

abbrev Grid := Bool × Bool × Bool × Bool × Unit
def strip (i : Grid) : I := (i.1,i.2.1,i.2.2.1,i.2.2.2.1)
theorem strip_inj : Function.Injective strip := by
  rintro ⟨i,j,k,l,⟨⟩⟩ ⟨i',j',k',l',⟨⟩⟩ h
  simpa [strip] using h

def grid (p q r s : E) (b : K → E) :=
  addPair p (addPair q (addPair r (addPair s (fromSeven b))))

/-- Reconstruct the group product at a fixed output exponent. -/
theorem index_step {ι : Type} (R : Row ι) (W : ι → E) (b : K → E)
    (h : ∀ k i, W i * b (k-(W i).k) = ⟨R.x k i, R.y k i, k⟩)
    (p : E) (k : K) (i : Bool × ι) :
    pick p i.1 * W i.2 * b (k - (pick p i.1 * W i.2).k) =
      ⟨(addPair p R).x k i, (addPair p R).y k i, k⟩ := by
  rcases i with ⟨_|_,i⟩
  · simp [h,addPair]
  · simp only [pick_true,mul_k,mul_assoc,sub_add_eq_sub_sub,h]
    apply E.ext <;> simp [addPair]

theorem index_grid {b : K → E} (hb : ∀ j, (b j).k = j) (p q r s : E) (k : K) (i : Grid) :
    block p q r s (strip i) * b (k - (block p q r s (strip i)).k) =
      ⟨(grid p q r s b).x k i, (grid p q r s b).y k i, k⟩ := by
  have h0 (k : K) (i : Unit) : (fun _ : Unit => (1 : E)) i *
      b (k - ((fun _ : Unit => (1 : E)) i).k) =
      ⟨(fromSeven b).x k i, (fromSeven b).y k i, k⟩ := by
    apply E.ext <;> simp [fromSeven,hb]
  have hs := index_step (fromSeven b) (fun _ : Unit => 1) b h0 s
  have hr := index_step _ _ b hs r
  have hq := index_step _ _ b hr q
  have hp := index_step _ _ b hq p k i
  simpa only [grid,strip,block,mul_one,mul_assoc] using hp

theorem slice {u p q r s v : E} {b : K → E} (hb : ∀ j, (b j).k = j)
    (hu : u.a = 1) (huk : u.k = 0) (hv : v = ⟨0,1,0⟩)
    (he : Exact u p q r s b v) : Covers u.b (grid p q r s b) := by
  intro k
  let R := grid p q r s b
  let Z (i : Bool × Grid × Bool) :=
    (i.1,strip i.2.1,k-(block p q r s (strip i.2.1)).k,i.2.2)
  have calcE (i : Bool × Grid × Bool) :
      pick u (Z i).1 * block p q r s (Z i).2.1 * b (Z i).2.2.1 * pick v (Z i).2.2.2 =
      let m := frame u.b (t k ^ 3) (R.x k) (R.y k) i
      (⟨m.1,m.2,k⟩ : E) := by
    simp only [Z,mul_assoc (pick u _) (block _ _ _ _ _) (b _),index_grid hb]
    rw [lastBit v hv]
    rcases i with ⟨_|_,i,j⟩ <;> apply E.ext <;>
      simp [R,frame,hu,huk,add_comm,add_left_comm,add_assoc]
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro i j h
    have eq := he.1 (a₁:=Z i) (a₂:=Z j)
      ((calcE i).trans ((congrArg (fun a : F × F => (⟨a.1,a.2,k⟩ : E)) h).trans (calcE j).symm))
    have ex := congrArg (fun x : Bool × I × K × Bool => (x.1,x.2.1,x.2.2.2)) eq
    simp only [Z,Prod.mk.injEq,strip_inj.eq_iff] at ex
    exact Prod.ext ex.1 (Prod.ext ex.2.1 ex.2.2)
  · have h : Fintype.card F = 8 := Fintype.card_fin 8
    simp [h]

theorem affine_impossible {u p q r s v : E} {b : K → E} (hb : ∀ j, (b j).k = j)
    (hu : u.a = 1) (huk : u.k = 0) (hv : v = ⟨0,1,0⟩) (he : Exact u p q r s b v)
    (hs : s.k ≠ 0) (hf : Aff b) : False := by
  obtain ⟨c,d,hf⟩ := hf
  let l : E := ⟨c,0,0⟩
  let m : E := ⟨d,0,0⟩
  have he' := normMove he l m
  have hb' (j : K) : (l * b j * m⁻¹).k = j := by simp [l,m,hb]
  have hv' : MulAut.conj m v = (⟨0,1,0⟩ : E) := by
    rw [hv,MulAut.conj_apply]
    apply E.ext <;> simp [m]
    rw [show d * d ^ 2 = d ^ 3 by ring, add_assoc, cancel₂, add_zero]
  have huk' : (MulAut.conj l u).k = 0 := by simp [MulAut.conj_apply,l,huk]
  apply case_affine _ _ _ _ _ _ _ hb' _ huk' hv' he' _ _ (projection hb' huk' hv' he')
  · simp [MulAut.conj_apply,hu,huk,l,add_comm,dup]
  · intro k
    simp [l,m,hf,hb,dup]
  · simpa [MulAut.conj_apply,l] using hs

end Tiles.C3

/-! ## Restrictions on the pure factors -/

namespace Tiles.C3

/-- Restrictions coming just from the injectivity of the prefix modulo the centre. -/
structure Allowed (p q r s : E) : Prop where
  first : p.k = 0 → p.a ≠ 0 ∧ p.a ≠ 1
  second : q.k = 0 → q.a ≠ 0 ∧ q.a ≠ 1
  third : r.k = 0 → r.a ≠ 0 ∧ r.a ≠ 1
  fourth : s.k = 0 → s.a ≠ 0 ∧ s.a ≠ 1
  pair : p.k = 0 → q.k = 0 → q.a ≠ p.a ∧ q.a ≠ p.a + 1
  pqr : p.k = 0 → q.k = 0 → r.k = 0 → False
  pqs : p.k = 0 → q.k = 0 → s.k = 0 → False
  prs : p.k = 0 → r.k = 0 → s.k = 0 → False
  qrs : q.k = 0 → r.k = 0 → s.k = 0 → False

variable {u p q r s : E}

theorem Proj.no_three (h : Proj u p q r s) (ins : Bool × Bool × Bool → I)
    (hi : Function.Injective ins) (hk : ∀ j, (block p q r s (ins j)).k = 0) : False := by
  let X (i : I) := (pick u i.1 * block p q r s (ins i.2)).a
  have hx : Function.Injective X := by
    intro i j e
    have a := h (a₁ := (i.1,ins i.2)) (a₂ := (j.1,ins j.2))
      (Prod.ext e ((hk _).trans (hk _).symm))
    simp only [Prod.mk.injEq,hi.eq_iff] at a
    exact Prod.ext a.1 a.2
  have c := Fintype.card_le_of_injective X hx
  have hf : Fintype.card F = 8 := Fintype.card_fin 8
  simp [I,hf] at c

theorem allowed (hu : u.a = 1) (h : Proj u p q r s) : Allowed p q r s := by
  let z : I := (false,false,false,false)
  have safe (i : I) (hi : i ≠ z) (hk : (block p q r s i).k = 0) :
      (block p q r s i).a ≠ 0 ∧ (block p q r s i).a ≠ 1 := by
    have han (m : Bool) (ha : (block p q r s i).a = (pick u m).a) : False := by
      have a : (false,i) = (m,z) := h (by simp only [z,block,pick_false,one_mul,mul_one,one_k]; exact Prod.ext ha hk)
      exact hi (congrArg Prod.snd a)
    exact ⟨fun e => han false e, fun e => han true (e.trans hu.symm)⟩
  constructor
  · intro hp
    simpa [block] using safe (true,false,false,false) (by decide) (by simp [block,hp])
  · intro hq
    simpa [block] using safe (false,true,false,false) (by decide) (by simp [block,hq])
  · intro hr
    simpa [block] using safe (false,false,true,false) (by decide) (by simp [block,hr])
  · intro hs
    simpa [block] using safe (false,false,false,true) (by decide) (by simp [block,hs])
  · intro hp hq
    have a : p.a+q.a ≠ 0 ∧ p.a+q.a ≠ 1 := by
      simpa [block,hp] using safe (true,true,false,false) (by decide) (by simp [block,hp,hq])
    exact ⟨fun e => a.1 (by rw [e,cancel₂]),fun e => a.2 (by rw [e,dup])⟩
  · intro hp hq hr
    apply h.no_three (fun z => (z.1,z.2.1,z.2.2,false))
    · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e;simpa using e
    · intro j; simp [block,CA.pick_zero p hp,CA.pick_zero q hq,CA.pick_zero r hr]
  · intro hp hq hs
    apply h.no_three (fun z => (z.1,z.2.1,false,z.2.2))
    · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e;simpa using e
    · intro j; simp [block,CA.pick_zero p hp,CA.pick_zero q hq,CA.pick_zero s hs]
  · intro hp hr hs
    apply h.no_three (fun z => (z.1,false,z.2.1,z.2.2))
    · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e;simpa using e
    · intro j; simp [block,CA.pick_zero p hp,CA.pick_zero r hr,CA.pick_zero s hs]
  · intro hq hr hs
    apply h.no_three (fun z => (false,z.1,z.2.1,z.2.2))
    · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e;simpa using e
    · intro j; simp [block,CA.pick_zero q hq,CA.pick_zero r hr,CA.pick_zero s hs]

end Tiles.C3

/-! ## The factor before the transversal has nonzero exponent -/

namespace Tiles.C3

/- Here a pure pair has exponent zero. If the last pair were pure,
the first-coordinate sum would be a nonzero constant. A second pure pair
would move this property to the second-coordinate sum. Both are impossible. -/
/-- A nonzero constant sequence remains one when an earlier binary choice
acts at a nonzero exponent, for the two weights being used here. -/
def ConstantNZ (z : SeqF) : Prop := ∃ a, a ≠ (0 : F) ∧ z = fun _ => a

theorem ConstantNZ.act {n : ℕ} {k : K} {z : SeqF} (h : ConstantNZ z)
    (hn : t k ^ n ≠ 1) : ConstantNZ (D n k z) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨a + t k ^ n*a, ?_,rfl⟩
  intro h
  exact hn (mul_right_cancel₀ ha ((selfEq.mp h).symm.trans (one_mul a).symm))

variable {ι : Type} [Fintype ι] {R : Row (Bool × ι)} {p q r s : E} {b : K → E} {c : F}

def High (A : Row ι) := ConstantNZ (total A)
def Low (A : Row ι) := total A = 0 ∧ ConstantNZ (ht A)

theorem high_last (hs : s.k = 0) (ha : s.a ≠ 0) :
    High (addPair s (fromSeven b)) := by
  refine ⟨s.a,ha,?_⟩
  rw [total_first]
  funext k
  simp [hs,add_assoc]

theorem High.pre (h : High R) (hp : p.k ≠ 0) : High (addPair p R) := by
  unfold High at *
  rw [total_pair]
  exact h.act (by simpa using (fun e : t p.k = 1 => hp (t_inj (e.trans t_zero.symm))))

theorem High.down (h : High R) (hp : p.k = 0) (ha : p.a ≠ 0) : Low (addPair p R) := by
  obtain ⟨a,han,hz⟩ := h
  refine ⟨total_pure hp _, p.a*a^2, mul_ne_zero ha (pow_ne_zero _ han),?_⟩
  rw [ht_pure hp,hz]
  rfl

theorem Low.pre (h : Low R) (hp : p.k ≠ 0) : Low (addPair p R) := by
  refine ⟨total_keep p h.1, ?_⟩
  rw [ht_keep p h.1]
  exact h.2.act (tc_ne hp)

theorem High.out (h : High R) (e : Covers c R) : False := by
  obtain ⟨a,ha,hz⟩ := h
  have g := cover_total e
  rw [hz] at g
  exact bad_const ha g

theorem Low.out (h : Low R) (e : Covers c R) : False := by
  obtain ⟨a,ha,hz⟩ := h.2
  have g := cover_ht e
  rw [hz] at g
  exact bad_obstruct ha g

theorem last_nonzero (ha : Allowed p q r s) (h : Covers c (grid p q r s b)) :
    s.k ≠ 0 := by
  intro hs
  have hS := high_last (b:=b) hs (ha.fourth hs).1
  by_cases hr : r.k = 0
  · have hq : q.k ≠ 0 := fun e => ha.qrs e hr hs
    have hp : p.k ≠ 0 := fun e => ha.prs e hr hs
    exact (((hS.down hr (ha.third hr).1).pre hq).pre hp).out h
  have hR := hS.pre hr
  by_cases hq : q.k = 0
  · have hp : p.k ≠ 0 := fun e => ha.pqs e hq hs
    exact ((hR.down hq (ha.second hq).1).pre hp).out h
  have hQ := hR.pre hq
  by_cases hp : p.k = 0
  · exact (hQ.down hp (ha.first hp).1).out h
  · exact (hQ.pre hp).out h

end Tiles.C3

/-! ## The remaining endpoint case -/

namespace Tiles.C3

variable {ι : Type} [Fintype ι] {R : Row (Bool × ι)} {p q r s : E} {b : K → E} {c : F}

/- Only the first three of the four middle pairs can now be pure.
There are seven patterns with at most two pure pairs. When a pure pair occurs,
consider the suffix after the last pure pair. The identities force its
first-coordinate sum to vanish. Tail then gives the affine form. -/
theorem one_front (hp : p.k = 0) (ha : p.a ≠ 0) (ha' : p.a ≠ 1)
    (htl : Tail b (total R)) (hh : Covers c (addPair p R)) : Aff b := by
  have hz := zero_one c p R hp ha ha' hh
  have hj := cover_cub hh
  have hl := cover_ht hh
  rw [cub_pure hp] at hj
  rw [ht_pure hp] at hl
  exact mode_cross ha htl (mode_nil _ (by simp [crossSum,hz]) hj)
    (mode_nil _ (by simp [obstruct,twist,hz]) hl)

theorem one_middle (hr : r.k ≠ 0) (hp : p.k = 0) (ha : p.a ≠ 0)
    (htl : Tail b (total R)) (hh : Covers c (addPair r (addPair p R))) : Aff b := by
  have hj := cover_cub hh
  have hl := cover_ht hh
  have hz := total_pure hp R
  rw [cub_keep r hz,cub_pure hp] at hj
  rw [ht_keep r hz,ht_pure hp,obstruct_D] at hl
  exact mode_cross ha htl (D_mode _ hr hj) (D_mode _ hr hl)

theorem one_late (hs : s.k ≠ 0) (hr : r.k ≠ 0) (hp : p.k = 0) (ha : p.a ≠ 0)
    (htl : Tail b (total R)) (hh : Covers c (addPair s (addPair r (addPair p R)))) :
    Aff b := by
  have hj := cover_cub hh
  have hl := cover_ht hh
  have hz := total_pure hp R
  have hz' := total_keep r hz
  rw [cub_keep s hz',cub_keep r hz,cub_pure hp] at hj
  rw [ht_keep s hz',ht_keep r hz,ht_pure hp,obstruct_D,obstruct_D] at hl
  exact mode_cross ha htl (DD_mode _ hs hr hj) (DD_mode _ hs hr hl)

/- For two pure pairs the weighted identity produces the factor q³ + t(k)³,
which vanishes in a single row. The weighted sum takes care of that last value. -/
theorem two_front (hp : p.k = 0) (hq : q.k = 0)
    (hp0 : p.a ≠ 0) (hp1 : p.a ≠ 1) (hq0 : q.a ≠ 0) (hq1 : q.a ≠ 1)
    (hqp : q.a ≠ p.a) (hqp1 : q.a ≠ p.a+1)
    (htl : Tail b (total R)) (hh : Covers c (addPair p (addPair q R))) : Aff b := by
  have hz := zero_two c p q R hp hq hp0 hp1 hq0 hq1 hqp hqp1 hh
  have g := checked_test hh (two_pure _ _ _ hp hq)
  rw [test_two hp hq] at g
  have h := flat_unscale (mul_ne_zero (pow_ne_zero 2 hp0) hq0) g
  exact mode_van hq0 htl 1 (mode_nil _ (by simp [van,hz]) h)

theorem two_split (hp : p.k = 0) (hr : r.k ≠ 0) (hq : q.k = 0)
    (hp0 : p.a ≠ 0) (hq0 : q.a ≠ 0) (htl : Tail b (total R))
    (hh : Covers c (addPair p (addPair r (addPair q R)))) : Aff b := by
  have g := checked_test hh (div_between _ _ _ _ hp hq)
  rw [test_split hp r hq] at g
  have h := flat_unscale (mul_ne_zero (pow_ne_zero 2 hp0) hq0) g
  exact mode_van hq0 htl 6 (D_mode 6 hr h)

theorem two_late (hr : r.k ≠ 0) (hp : p.k = 0) (hq : q.k = 0)
    (hp0 : p.a ≠ 0) (hq0 : q.a ≠ 0) (htl : Tail b (total R))
    (hh : Covers c (addPair r (addPair p (addPair q R)))) : Aff b := by
  have g := checked_test hh ((two_pure _ _ _ hp hq).keep _ card_four)
  rw [test_ahead r hp hq] at g
  have h := flat_unscale (mul_ne_zero (pow_ne_zero 2 hp0) hq0) g
  exact mode_van hq0 htl 8 (D_mode 8 hr h)

/-- The first coordinate of the transversal belongs to the span of 1 and t. -/
theorem forced (a : Allowed p q r s) (hs : s.k ≠ 0) (h : Covers c (grid p q r s b)) :
    Aff b := by
  have hS := tail_1 b hs
  by_cases hr : r.k = 0
  · have hr0 := (a.third hr).1
    by_cases hq : q.k = 0
    · have hp : p.k ≠ 0 := fun e => a.pqr e hq hr
      exact two_late hp hq hr (a.second hq).1 hr0 hS h
    by_cases hp : p.k = 0
    · exact two_split hp hq hr (a.first hp).1 hr0 hS h
    · exact one_late hp hq hr hr0 hS h
  have hR := tail_succ hr hS
  by_cases hq : q.k = 0
  · obtain ⟨hq0,hq1⟩ := a.second hq
    by_cases hp : p.k = 0
    · obtain ⟨hp0,hp1⟩ := a.first hp
      obtain ⟨hne,hne'⟩ := a.pair hp hq
      exact two_front hp hq hp0 hp1 hq0 hq1 hne hne' hR h
    · exact one_middle hp hq hq0 hR h
  have hQ := tail_succ hq hR
  by_cases hp : p.k = 0
  · exact one_front hp (a.first hp).1 (a.first hp).2 hQ h
  · exact (tail_succ hp hQ).finish (cover_total h)

theorem case_three (u p q r s : E) (b : K → E) (v : E) (hb : ∀ j, (b j).k = j)
    (hu : u.a = 1) (huk : u.k = 0) (hv : v = ⟨0,1,0⟩)
    (he : Exact u p q r s b v) : False := by
  have a := allowed hu (projection hb huk hv he)
  have h := slice hb hu huk hv he
  have hs := last_nonzero a h
  exact affine_impossible hb hu huk hv he hs (forced a hs h)

end Tiles.C3

/-! ## Bounds on the maximum -/

namespace Tiles
open OMA.S_factorizable_number_of_finite_groups

theorem no_seven : ¬ IsFactorizable E 7 := by
  intro h
  obtain ⟨u,p,q,r,s,b,v,hb,he,hex⟩ := normalized h
  rcases he with ⟨hu,huk,hv⟩ | ⟨hu,ha,hk⟩
  · exact C3.case_three u p q r s b v hb hu huk hv hex
  · exact case_four u p q r s b v hb hu ha hk hex

theorem five_bounds : 5 ≤ factorizableNumber E ∧ factorizableNumber E ≤ 6 := by
  have hΩ : ArithmeticFunction.cardFactors (Nat.card E) = 7 := by
    rw [e_card]
    decide +kernel
  let S : Set ℕ := {k | 1 ≤ k ∧ k ≤ ArithmeticFunction.cardFactors (Nat.card E) ∧ IsFactorizable E k}
  have h5 : 5 ∈ S := ⟨by decide, by rw [hΩ]; decide, positive_five⟩
  have h6 : ∀ k ∈ S, k ≤ 6 := by
    intro k h
    obtain ⟨_, hk, hF⟩ := h
    rw [hΩ] at hk
    have hne : k ≠ 7 := by rintro rfl; exact no_seven hF
    omega
  exact ⟨le_csSup (s := S) ⟨6,h6⟩ h5, csSup_le (s := S) ⟨5,h5⟩ h6⟩

theorem bounds :
    2 < factorizableNumber E ∧
    factorizableNumber E < ArithmeticFunction.cardFactors (Nat.card E) := by
  have hΩ : ArithmeticFunction.cardFactors (Nat.card E) = 7 := by
    rw [e_card]
    decide +kernel
  rw [hΩ]
  obtain ⟨h5,h6⟩ := five_bounds
  omega

end Tiles

theorem OMA.solution : type_of% @OMA.S_factorizable_number_of_finite_groups.main := by
  exact ⟨Tiles.E, inferInstance, inferInstance, Tiles.bounds⟩
