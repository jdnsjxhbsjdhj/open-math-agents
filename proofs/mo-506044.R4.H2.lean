import OMAReductions.R_mo_506044_R4
import Mathlib

/-!
# Balanced domination on the central slice in Brendan McKay's problem

Source https://mathoverflow.net/questions/506044.
We follow the formalization by @SantaDemolisher and the reduction R1 by
@holoiii. See also @snowmanonice in R1.H3.R1 for an attainment construction
at (8,4). We compare with every normalized weight at (2k,k), k ≥ 4,
without a stationarity assumption. We then apply compactness once to get
an actual optimizer. The remaining (6,3) case is due to @LocalSymmetry.
This proves H2 of @samuelmichelich's complementary-slice reduction R4.
The off-middle problem R4.H1 remains open.

Write the quadratic as its scalar, linear and hollow row-zero components.
A common bias followed by coefficient extraction evaluates the slice moments.
Choose balanced signs and put the same squared norms into a multiple of the
sign vector and a multiple of its row-zero outer product. Ordered triples
and ordered quadruples give three nonnegative sums of squares that vanish
on this replacement. A fourth square is the variance of row norms.
Their two positive linear combinations control the pure fourth moment
and the squared norm of a matrix representing the third moment. Three
further squares treat the mixed term. All the comparisons are sharp for
the very same replacement. No stationarity or asymptotic assumption enters.
-/
/-!
Shared notation for Brendan McKay's question MO 506044 on the middle slice.
The functions L and Q use ordered indices in the quadratic part.
-/

open Finset

noncomputable section
namespace MOmid

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ}

structure Good (A : Mat n) : Prop where
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 0
  row : ∀ i, ∑ j, A i j = 0

structure Signs (ε : Vec n) : Prop where
  sq : ∀ i, ε i ^ 2 = 1
  sum : ∑ i, ε i = 0

def bit (W : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ W then 1 else -1
def lin (u x : Vec n) : ℝ := ∑ i, u i * x i
def quad (A : Mat n) (x : Vec n) : ℝ := ∑ i, ∑ j, A i j * x i * x j
def form (c : ℝ) (u : Vec n) (A : Mat n) (W : Finset (Fin n)) : ℝ :=
  c + lin u (bit W) + quad A (bit W)
def canonU (ε : Vec n) (b : ℝ) : Vec n := fun i => b * ε i
def canonA (ε : Vec n) (d : ℝ) : Mat n :=
  fun i j => if i = j then 0 else d * (ε i * ε j + 1 / ((n : ℝ) - 1))

def gram (A : Mat n) (i j : Fin n) : ℝ := ∑ k, A i k * A j k
def act (A : Mat n) (u : Vec n) (i : Fin n) : ℝ := ∑ j, A i j * u j
def U (u : Vec n) : ℝ := ∑ i, u i ^ 2
def S (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 2
def H (A : Mat n) : ℝ := ∑ i, gram A i i ^ 2
def D (A : Mat n) : ℝ := ∑ i, ∑ j, gram A i j ^ 2
def W4 (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 4
def E (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 2 * gram A i j
def tr3 (A : Mat n) : ℝ := ∑ i, ∑ j, A i j * gram A i j
def W3 (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^ 3
def B (A : Mat n) (u : Vec n) : ℝ := ∑ i, act A u i ^ 2
def C (A : Mat n) (u : Vec n) : ℝ := ∑ i, u i ^ 2 * gram A i i
def I (A : Mat n) (u : Vec n) : ℝ := ∑ i, ∑ j, u i * u j * A i j ^ 2

def r1 (v : ℝ) : ℝ := v / (v-1)
def r2 (v : ℝ) : ℝ := r1 v * ((v-2)/(v-3))
def r3 (v : ℝ) : ℝ := r2 v * ((v-4)/(v-5))
def r4 (v : ℝ) : ℝ := r3 v * ((v-6)/(v-7))

def L4 (u : Vec n) : ℝ :=
  3 * U u ^ 2 - (2 * (n : ℝ) / (n-2)) * (∑ i, u i ^ 4)
def Q3 (A : Mat n) : ℝ :=
  tr3 A - (2 / ((n : ℝ)-4)) * W3 A
def L2Q2 (u : Vec n) (A : Mat n) : ℝ :=
  let v : ℝ := n
  2 * U u * S A + 8 * (B A u - ((v-2)/(v-4)) * C A u - (2/(v-4)) * I A u)
def Q4 (A : Mat n) : ℝ :=
  let v : ℝ := n
  let a := 4 * ((v-7)/(v-6)) - 3
  let b := 16 * ((v-7)/(v-6)) * ((v-5)/(v-4)) - 24 * ((v-7)/(v-6)) + 9
  12 * S A ^ 2 + 48 * D A + (-144 + 48*a) * H A + (72-48*a+8*b) * W4 A
    - (384/(v-6)) * E A

def energy (c : ℝ) (u : Vec n) (A : Mat n) : ℝ :=
  c^2 + r1 n * U u + 2*r2 n * S A

def fourth (c : ℝ) (u : Vec n) (A : Mat n) : ℝ :=
  c^4 + 6*c^2*(r1 n * U u + 2*r2 n * S A)
    + 4*c*(3*(2*r2 n * quad A u) + 8*r3 n * Q3 A)
    + r2 n * L4 u + 6*r3 n * L2Q2 u A + r4 n * Q4 A

end MOmid
end

/-!
Evaluate signs with a common bias first. The degree-three integration
identity is proved by conditioning on one coordinate, with no assumption
on its bias. Extracting a coefficient then restricts to subsets of size k.
-/
open Finset
noncomputable section
namespace MOmid.Mom

abbrev Obs (n : ℕ) := Finset (Fin n) → ℝ

variable {n : ℕ} (t : ℝ)

def pp : ℝ := (1+t)/2
def mm : ℝ := (1-t)/2
def b2 : ℝ := 1-t^2
def b3 : ℝ := -2*t*b2 t
def b4 : ℝ := 4*b2 t - 6*b2 t ^ 2

def y (i : Fin n) (W : Finset (Fin n)) : ℝ := bit W i - t

def av (f : Obs n) : ℝ :=
  ∑ W ∈ (univ : Finset (Fin n)).powerset, pp t ^ W.card * mm t ^ (n-W.card) * f W

theorem av_const (a : ℝ) : av (n:=n) t (fun _ => a) = a := by
  have ht := sum_pow_mul_eq_add_pow (pp t) (mm t) (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin, show pp t + mm t = 1 by unfold pp mm; ring, one_pow] at ht
  unfold av
  rw [← sum_mul, ht, one_mul]

theorem av_out (a : ℝ) (f : Obs n) :
    av t (fun W => a * f W) = a * av t f := by
  unfold av
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem av_add (f g : Obs n) :
    av t (fun W => f W + g W) = av t f + av t g := by
  unfold av
  simp only [mul_add, sum_add_distrib]

theorem av_sum (f : Fin n → Obs n) :
    av t (fun W => ∑ i, f i W) = ∑ i, av t (f i) := by
  unfold av
  simp only [mul_sum]
  rw [sum_comm]

theorem av_split (i : Fin n) (f : Obs n) :
    av t f =
      ∑ W ∈ (univ.erase i).powerset,
        pp t ^ W.card * mm t ^ (n-1-W.card) * (mm t * f W + pp t * f (insert i W)) := by
  have ha (W : Finset (Fin n)) (hW : W ∈ (univ.erase i).powerset) : i ∉ W :=
    fun hi => notMem_erase i univ (mem_powerset.mp hW hi)
  have hd : Disjoint (univ.erase i).powerset ((univ.erase i).powerset.image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro W hW h
    obtain ⟨U, _, rfl⟩ := mem_image.mp h
    exact ha _ hW (mem_insert_self ..)
  have hi : Set.InjOn (insert i : Finset (Fin n) → Finset (Fin n)) ↑(univ.erase i).powerset := by
    intro W hW Z hZ h
    simpa only [erase_insert (ha W hW), erase_insert (ha Z hZ)] using congrArg (fun U => U.erase i) h
  have he : (univ : Finset (Fin n)).powerset =
      (univ.erase i).powerset ∪ (univ.erase i).powerset.image (insert i) := by
    rw [← powerset_insert, insert_erase (mem_univ i)]
  unfold av
  rw [he, sum_union hd, sum_image hi, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro W hW
  have h := card_le_card (mem_powerset.mp hW)
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
  rw [card_insert_of_notMem (ha W hW), show n - (W.card+1) = n-1-W.card by omega,
    show n-W.card = n-1-W.card+1 by have := i.isLt; omega, pow_succ, pow_succ]
  ring

def Aff (i : Fin n) (f a : Obs n) : Prop :=
  ∀ W, i ∉ W → f (insert i W) = f W + 2 * a W

def Flat (i : Fin n) (f : Obs n) : Prop :=
  ∀ W, i ∉ W → f (insert i W) = f W

def L (u : Vec n) (W : Finset (Fin n)) : ℝ := lin u (bit W)
def Q (A : Mat n) (W : Finset (Fin n)) : ℝ := quad A (bit W)

theorem bit_add (i j : Fin n) (W : Finset (Fin n)) (hi : i ∉ W) :
    bit (insert i W) j = bit W j + (if i=j then 2 else 0) := by
  by_cases he : i=j
  · subst j
    simp [bit, hi]
    ring
  simp [bit, he, Ne.symm he]

theorem aff_L (i : Fin n) (u : Vec n) : Aff i (L u) (fun _ => u i) := by
  intro W hi
  unfold L lin
  simp only [fun j => bit_add i j W hi, mul_add, mul_ite, mul_zero, sum_add_distrib,
    sum_ite_eq, mem_univ, if_true]
  ring

theorem flat_row (i : Fin n) {A : Mat n} (ha : Good A) : Flat i (L (A i)) := by
  intro W hi
  rw [aff_L i (A i) W hi, ha.diag]
  ring

theorem Q_row (A : Mat n) (W : Finset (Fin n)) :
    Q A W = ∑ j, bit W j * L (A j) W := by
  unfold Q quad L lin
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem aff_Q (i : Fin n) {A : Mat n} (ha : Good A) :
    Aff i (Q A) (fun W => 2 * L (A i) W) := by
  intro W hi
  have h (j : Fin n) : bit (insert i W) j * L (A j) (insert i W) =
      bit W j * L (A j) W + 2 * (A i j * bit W j) +
        (if i=j then 2 * L (A i) W else 0) := by
    rw [bit_add i j W hi, aff_L i (A j) W hi, ha.symm j i]
    by_cases e : i=j
    · subst j
      simp only [ha.diag, if_true]
      ring
    rw [if_neg e, if_neg e]
    ring
  rw [Q_row, Q_row]
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum]
  unfold L lin
  ring

theorem L_center {u : Vec n} (hu : ∑ i, u i = 0) (W : Finset (Fin n)) :
    L u W = ∑ i, u i * y t i W := by
  unfold L lin y
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hu, zero_mul, sub_zero]

theorem Q_center {A : Mat n} (ha : Good A) (W : Finset (Fin n)) :
    Q A W = ∑ i, y t i W * L (A i) W := by
  have h : ∑ i, L (A i) W = 0 := by
    unfold L lin
    rw [sum_comm]
    refine sum_eq_zero ?_
    intro j _
    rw [← sum_mul, show ∑ i, A i j = 0 by simpa only [ha.symm j] using ha.row j, zero_mul]
  rw [Q_row]
  unfold y
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, h, mul_zero, sub_zero]

theorem flat_const (i : Fin n) (a : ℝ) : Flat i (fun _ => a) := fun _ _ => rfl

theorem flat_Q (i : Fin n) {A : Mat n} (ha : Good A) :
    Flat i (fun W => 2 * L (A i) W) :=
  fun W hi => congrArg (fun z => 2*z) (flat_row i ha W hi)

theorem ibp0 {i : Fin n} {r  : Obs n}
    (hr : Flat i r)  :
    av t (fun W => y t i W * r W) =
      av t (n:=n) (fun _ => (0:ℝ)) := by
  rw [av_split t i, av_split t i]
  refine sum_congr rfl ?_
  intro W hW
  have hi : i ∉ W := fun hh => notMem_erase i univ (mem_powerset.mp hW hh)
  congr 1
  simp only [y, bit, mem_insert_self, if_true, if_neg hi, hr W hi]
  simp only [pp, mm]
  ring

theorem ibp1 {i : Fin n} {r f a : Obs n}
    (hr : Flat i r) (hf : Aff i f a) (ha : Flat i a) :
    av t (fun W => y t i W * r W * f W) =
      av t (n:=n) (fun W => r W * (b2 t * (a W))) := by
  rw [av_split t i, av_split t i]
  refine sum_congr rfl ?_
  intro W hW
  have hi : i ∉ W := fun hh => notMem_erase i univ (mem_powerset.mp hW hh)
  congr 1
  simp only [y, bit, mem_insert_self, if_true, if_neg hi, hr W hi, hf W hi, ha W hi]
  simp only [pp, mm, b2]
  ring

theorem ibp2 {i : Fin n} {r f a g b : Obs n}
    (hr : Flat i r) (hf : Aff i f a) (ha : Flat i a) (hg : Aff i g b) (hb : Flat i b) :
    av t (fun W => y t i W * r W * f W * g W) =
      av t (n:=n) (fun W => r W * (b2 t * (a W * g W + f W * b W) +
      b3 t * (a W * b W))) := by
  rw [av_split t i, av_split t i]
  refine sum_congr rfl ?_
  intro W hW
  have hi : i ∉ W := fun hh => notMem_erase i univ (mem_powerset.mp hW hh)
  congr 1
  simp only [y, bit, mem_insert_self, if_true, if_neg hi, hr W hi, hf W hi, ha W hi, hg W hi, hb W hi]
  simp only [pp, mm, b3, b2]
  ring

theorem ibp3 {i : Fin n} {r f a g b h c : Obs n}
    (hr : Flat i r) (hf : Aff i f a) (ha : Flat i a) (hg : Aff i g b) (hb : Flat i b) (hh : Aff i h c) (hc : Flat i c) :
    av t (fun W => y t i W * r W * f W * g W * h W) =
      av t (n:=n) (fun W => r W * (b2 t * (a W * g W * h W + f W * b W * h W + f W * g W * c W) +
      b3 t * (a W * b W * h W + a W * g W * c W + f W * b W * c W) +
      b4 t * (a W * b W * c W))) := by
  rw [av_split t i, av_split t i]
  refine sum_congr rfl ?_
  intro W hW
  have hi : i ∉ W := fun hh => notMem_erase i univ (mem_powerset.mp hW hh)
  congr 1
  simp only [y, bit, mem_insert_self, if_true, if_neg hi, hr W hi, hf W hi, ha W hi, hg W hi, hb W hi, hh W hi, hc W hi]
  simp only [pp, mm, b4, b3, b2]
  ring

end MOmid.Mom
end
open Finset
noncomputable section
namespace MOmid.Mom

variable {n : ℕ} (t : ℝ)


theorem peel_L {u : Vec n} (hu : ∑ i, u i = 0) (f : Obs n) :
    av t (fun W => L u W * f W) =
    ∑ i, u i * av t (fun W => y t i W * 1 * f W) := by
  calc
    _ = av t (fun W => ∑ i, u i * (y t i W * 1 * f W)) := by
      congr 1
      funext W
      rw [L_center t hu, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [av_sum]; simp only [av_out]

theorem peel_Q {A : Mat n} (ha : Good A) (f : Obs n) :
    av t (fun W => Q A W * f W) =
    ∑ i, av t (fun W => y t i W * L (A i) W * f W) := by
  rw [← av_sum t (fun i W => y t i W * L (A i) W * f W)]
  congr 1
  funext W
  rw [Q_center t ha, sum_mul]

theorem av_L {u : Vec n} (hu : ∑ i, u i = 0) :
    av t (L u) = 0 := by
  have h := peel_L t hu (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine sum_eq_zero ?_
  intro i _
  have hi := ibp0 t (flat_const i 1)
  simp only [mul_one, av_const] at hi
  rw [hi, mul_zero]

theorem av_Q {A : Mat n} (ha : Good A) :
    av t (Q A) = 0 := by
  have h := peel_Q t ha (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine sum_eq_zero ?_
  intro i _
  rw [ibp0 t (flat_row i ha), av_const]

theorem av_LL {u : Vec n} (hu : ∑ i, u i = 0) (v : Vec n) :
    av t (fun W => L u W * L v W) = b2 t * ∑ i, u i*v i := by
  rw [peel_L t hu (L v), mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [ibp1 t (flat_const i 1) (aff_L i v) (flat_const i _), av_const]
  ring

theorem av_L2 {u : Vec n} (hu : ∑ i, u i = 0) :
    av t (fun W => L u W ^ 2) = b2 t * U u := by
  simpa only [U, sq] using av_LL t hu u

theorem av_LQ {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    av t (fun W => L u W * Q A W) = 0 := by
  rw [peel_L t hu (Q A)]
  refine sum_eq_zero ?_
  intro i _
  rw [ibp1 t (flat_const i 1) (aff_Q i ha) (flat_Q i ha)]
  simp only [one_mul, av_out, av_L t (ha.row i), mul_zero]

theorem av_Q2 {A : Mat n} (ha : Good A) :
    av t (fun W => Q A W ^ 2) = 2 * b2 t ^ 2 * S A := by
  simp only [sq]
  rw [peel_Q t ha (Q A)]
  unfold S
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [ibp1 t (flat_row i ha) (aff_Q i ha) (flat_Q i ha)]
  simp only [show ∀ x : ℝ, x * (b2 t * (2 * x)) = (2*b2 t) * (x*x) by intros; ring,
    av_out, av_LL t (ha.row i), sq]
  ring

theorem av_eq {f g : Obs n} (h : ∀ W, f W = g W) : av t f = av t g :=
  congrArg (av t) (funext h)

theorem av_LLL {u v w : Vec n} (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (hw : ∑ i, w i = 0) :
    av t (fun W => L u W * L v W * L w W) = b3 t * ∑ i, u i * v i * w i := by
  simp only [mul_assoc (L u _) (L v _)]
  rw [peel_L t hu (fun W => L v W * L w W), mul_sum]
  refine sum_congr rfl ?_
  intro i _
  have hi := ibp2 t (flat_const i 1) (aff_L i v) (flat_const i _)
    (aff_L i w) (flat_const i _)
  conv_lhs =>
    arg 2
    arg 2
    ext W
    rw [← mul_assoc]
  rw [hi]
  simp only [one_mul, mul_comm (L v _) (w i), av_add, av_out,
    av_L t hv, av_L t hw, av_const]
  ring

theorem av_L3 {u : Vec n} (hu : ∑ i, u i = 0) :
    av t (fun W => L u W ^ 3) = b3 t * ∑ i, u i ^ 3 := by
  simpa only [pow_succ, pow_zero, one_mul] using av_LLL t hu hu hu

theorem av_L4 {u : Vec n} (hu : ∑ i, u i = 0) :
    av t (fun W => L u W ^ 4) =
    3 * b2 t ^ 2 * U u ^ 2 + b4 t * ∑ i, u i ^ 4 := by
  have hh (W : Finset (Fin n)) : L u W ^ 4 = L u W * (L u W ^ 3) := by ring
  simp only [hh]
  rw [peel_L t hu (fun W => L u W ^ 3)]
  calc
    _ = ∑ i, (3 * b2 t ^ 2 * U u * u i ^ 2 + b4 t * u i ^ 4) := by
      refine sum_congr rfl ?_
      intro i _
      have hi := ibp3 t (flat_const i 1) (aff_L i u) (flat_const i _)
        (aff_L i u) (flat_const i _) (aff_L i u) (flat_const i _)
      have e := av_eq t (f:=fun W => y t i W * 1 * (L u W)^3)
        (g:=fun W => y t i W * 1 * L u W * L u W * L u W) (fun W => by ring)
      rw [e, hi]
      have eq (x : ℝ) : 1 * (b2 t * (u i * x * x + x * u i * x + x * x * u i) +
          b3 t * (u i * u i * x + u i * x * u i + x * u i * u i) +
          b4 t * (u i * u i * u i)) =
          (3*b2 t*u i) * x^2 + (3*b3 t*u i^2) * x + b4 t * u i^3 := by ring
      simp only [eq, av_add, av_out, av_L2 t hu, av_L t hu, av_const]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      unfold U
      ring

end MOmid.Mom
end
open Finset
noncomputable section
namespace MOmid.Mom

variable {n : ℕ} (t : ℝ)


theorem av_LLQ {u v : Vec n} (hu : ∑ i, u i = 0) (_hv : ∑ i, v i = 0)
    {A : Mat n} (ha : Good A) :
    av t (fun W => L u W * L v W * Q A W) =
      2 * b2 t ^ 2 * ∑ i, u i * act A v i := by
  simp only [mul_assoc (L u _) (L v _)]
  rw [peel_L t hu (fun W => L v W * Q A W), mul_sum]
  refine sum_congr rfl ?_
  intro i _
  have hi := ibp2 t (flat_const i 1) (aff_L i v) (flat_const i _)
    (aff_Q i ha) (flat_Q i ha)
  have e := av_eq t (f:=fun W => y t i W * 1 * (L v W * Q A W))
    (g:=fun W => y t i W * 1 * L v W * Q A W) (fun W => by ring)
  rw [e, hi]
  have eq (x q z : ℝ) : 1 * (b2 t * (v i * q + x * (2 * z)) + b3 t * (v i * (2*z))) =
      (b2 t*v i) * q + (2*b2 t) * (z*x) + (2*b3 t*v i)*z := by ring
  simp only [eq, av_add, av_out, av_LL t (ha.row i), av_Q t ha, av_L t (ha.row i)]
  unfold act
  ring

theorem av_L2Q {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    av t (fun W => L u W ^ 2 * Q A W) = 2 * b2 t ^ 2 * quad A u := by
  rw [show (fun W => L u W ^ 2 * Q A W) = fun W => L u W * L u W * Q A W from
      funext fun W => by ring, av_LLQ t hu hu ha]
  congr 1
  unfold act quad
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem av_L3Q {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    av t (fun W => L u W ^ 3 * Q A W) =
      6 * b2 t * b3 t * (∑ i, u i ^ 2 * act A u i) := by
  rw [show (fun W => L u W ^ 3 * Q A W) = fun W => Q A W * L u W ^ 3 from
      funext fun W => by ring, peel_Q t ha (fun W => L u W ^ 3)]
  calc
    _ = ∑ i, ((3 * b2 t * b3 t) * (∑ j, u i * A i j * u j ^ 2) +
        (3 * b2 t * b3 t) * (u i ^ 2 * act A u i)) := by
      refine sum_congr rfl ?_
      intro i _
      have hi := ibp3 t (flat_row i ha) (aff_L i u) (flat_const i _)
        (aff_L i u) (flat_const i _) (aff_L i u) (flat_const i _)
      have e := av_eq t (f:=fun W => y t i W * L (A i) W * (L u W)^3)
        (g:=fun W => y t i W * L (A i) W * L u W * L u W * L u W) (fun W => by ring)
      rw [e, hi]
      have eq (x z : ℝ) : z * (b2 t * (u i * x * x + x * u i * x + x * x * u i) +
          b3 t * (u i * u i * x + u i * x * u i + x * u i * u i) +
          b4 t * (u i * u i * u i)) =
          (3*b2 t*u i) * (z*x*x) + (3*b3 t*u i^2) * (z*x) + (b4 t * u i^3)*z := by ring
      simp only [eq, av_add, av_out, av_LLL t (ha.row i) hu hu, av_LL t (ha.row i), av_L t (ha.row i)]
      unfold act
      have he : ∑ j, u i * A i j * u j ^ 2 = u i * ∑ j, A i j * u j * u j := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [he]
      ring
    _ = _ := by
      have he : ∑ i, ∑ j, u i * A i j * u j ^ 2 = ∑ i, u i ^ 2 * act A u i := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro i _
        unfold act
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro j _
        rw [ha.symm i j]
        ring
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, he]
      ring

theorem sum_quad_row {A : Mat n} (ha : Good A) :
    ∑ i, quad A (A i) = tr3 A := by
  unfold tr3 quad gram
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [ha.symm i j, ha.symm i k]
  ring

theorem av_Q3 {A : Mat n} (ha : Good A) :
    av t (fun W => Q A W ^ 3) =
      8 * b2 t ^ 3 * tr3 A + 4 * b3 t ^ 2 * W3 A := by
  rw [show (fun W => Q A W ^ 3) = fun W => Q A W * Q A W ^ 2 from
      funext fun W => by ring, peel_Q t ha (fun W => Q A W ^ 2)]
  calc
    _ = ∑ i, (8 * b2 t ^ 3 * quad A (A i) + 4 * b3 t ^ 2 * (∑ j, A i j ^ 3)) := by
      refine sum_congr rfl ?_
      intro i _
      have hi := ibp2 t (flat_row i ha) (aff_Q i ha) (flat_Q i ha)
        (aff_Q i ha) (flat_Q i ha)
      have e := av_eq t (f:=fun W => y t i W * L (A i) W * (Q A W)^2)
        (g:=fun W => y t i W * L (A i) W * Q A W * Q A W) (fun W => by ring)
      rw [e, hi]
      have eq (q z : ℝ) : z * (b2 t * (2*z*q + q*(2*z)) + b3 t * (2*z * (2*z))) =
          (4*b2 t) * (z^2*q) + (4*b3 t) * z^3 := by ring
      simp only [eq, av_add, av_out, av_L2Q t (ha.row i) ha, av_L3 t (ha.row i)]
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_quad_row ha]; rfl

end MOmid.Mom
end
open Finset
noncomputable section
namespace MOmid.Mom

variable {n : ℕ} (t : ℝ)


theorem av_L2Q2 {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    av t (fun W => L u W ^ 2 * Q A W ^ 2) =
      (2*b2 t^3*S A) * U u + (8*b2 t^3) * B A u +
      (4*b4 t*b2 t) * C A u + (4*b3 t^2) * I A u := by
  rw [show (fun W => L u W ^ 2 * Q A W ^ 2) = fun W => L u W * (L u W * Q A W ^ 2)
      from funext fun W => by ring, peel_L t hu (fun W => L u W * Q A W ^ 2)]
  calc
    _ = ∑ i, ((2*b2 t^3*S A) * u i ^ 2 +
        (8*b2 t^3) * (u i * (∑ j, A i j * act A u j)) +
        (4*b4 t*b2 t) * (u i ^ 2 * gram A i i) +
        (4*b3 t^2) * (∑ j, u i * u j * A i j ^ 2)) := by
      refine sum_congr rfl ?_
      intro i _
      have hi := ibp3 t (flat_const i 1) (aff_L i u) (flat_const i _)
        (aff_Q i ha) (flat_Q i ha) (aff_Q i ha) (flat_Q i ha)
      have e := av_eq t (f:=fun W => y t i W * 1 * (L u W * (Q A W)^2))
        (g:=fun W => y t i W * 1 * L u W * Q A W * Q A W) (fun W => by ring)
      rw [e, hi]
      have eq (x q z : ℝ) :
          1 * (b2 t * (u i*q*q + x*(2*z)*q + x*q*(2*z)) +
          b3 t * (u i*(2*z)*q + u i*q*(2*z) + x*(2*z)*(2*z)) +
          b4 t * (u i*(2*z)*(2*z))) =
          (u i*b2 t)*q^2 + (4*b2 t)*(z*x*q) +
          (4*u i*b3 t)*(z*q) + (4*b3 t)*(x*z*z) + (4*u i*b4 t)*z^2 := by ring
      simp only [eq, av_add, av_out, av_Q2 t ha, av_LLQ t (ha.row i) hu ha,
        av_LQ t (ha.row i) ha, av_LLL t hu (ha.row i) (ha.row i), av_L2 t (ha.row i)]
      have e1 : ∑ j, u i * u j * A i j ^ 2 = u i * ∑ j, u j * A i j * A i j := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      have e2 : U (A i) = gram A i i := by simp only [U, gram, sq]
      rw [e1, e2]
      ring
    _ = _ := by
      have he : (∑ i, u i * (∑ j, A i j * act A u j)) = B A u := by
        simp only [mul_sum]
        rw [sum_comm]
        unfold B
        refine sum_congr rfl ?_
        intro i _
        rw [sq, show act A u i * act A u i = (∑ j, A i j * u j) * act A u i by rfl, sum_mul]
        refine sum_congr rfl ?_
        intro j _
        rw [ha.symm j i]
        ring
      simp only [sum_add_distrib, ← mul_sum]
      rw [he]
      rfl

theorem rowU (A : Mat n) (i : Fin n) : U (A i) = gram A i i := by simp [U, gram, sq]

theorem rowsU (A : Mat n) : ∑ i, U (A i) = S A := rfl

theorem rowsB (A : Mat n) : ∑ i, B A (A i) = D A := by
  unfold B D act gram
  rw [sum_comm]

theorem rowsC {A : Mat n} (ha : Good A) : ∑ i, C A (A i) = H A := by
  unfold C H
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_mul, sq]
  congr 1
  unfold gram
  refine sum_congr rfl ?_
  intro j _
  rw [ha.symm i j, sq]

theorem rowsI {A : Mat n} (ha : Good A) : ∑ i, I A (A i) = E A := by
  unfold I E gram
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k _
  rw [ha.symm i k, ha.symm j k]
  ring

theorem row3 (A : Mat n) (i : Fin n) : (∑ j, A i j ^ 2 * act A (A i) j) =
    ∑ j, A i j ^ 2 * gram A i j := by
  refine sum_congr rfl ?_
  intro j _
  unfold act gram
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem av_Q4 {A : Mat n} (ha : Good A) :
    av t (fun W => Q A W ^ 4) =
      12*b2 t^4*S A^2 + 48*b2 t^4*D A + 48*b4 t*b2 t^2*H A +
      8*b4 t^2*W4 A + 96*b3 t^2*b2 t*E A := by
  rw [show (fun W => Q A W ^ 4) = fun W => Q A W * Q A W ^ 3 from
      funext fun W => by ring, peel_Q t ha (fun W => Q A W ^ 3)]
  calc
    _ = ∑ i, ((12*b2 t^4*S A)*U (A i) + 48*b2 t^4*B A (A i) +
        (24*b4 t*b2 t^2)*C A (A i) + (24*b3 t^2*b2 t)*I A (A i) +
        (72*b3 t^2*b2 t)*(∑ j, A i j ^ 2 * gram A i j) +
        (24*b4 t*b2 t^2)*(gram A i i)^2 + (8*b4 t^2)*(∑ j, A i j^4)) := by
      refine sum_congr rfl ?_
      intro i _
      have hi := ibp3 t (flat_row i ha) (aff_Q i ha) (flat_Q i ha)
        (aff_Q i ha) (flat_Q i ha) (aff_Q i ha) (flat_Q i ha)
      have e := av_eq t (f:=fun W => y t i W * L (A i) W * (Q A W)^3)
        (g:=fun W => y t i W * L (A i) W * Q A W * Q A W * Q A W) (fun W => by ring)
      rw [e, hi]
      have eq (q z : ℝ) : z * (b2 t * (2*z*q*q + q*(2*z)*q + q*q*(2*z)) +
          b3 t * (2*z*(2*z)*q + 2*z*q*(2*z) + q*(2*z)*(2*z)) +
          b4 t * (2*z*(2*z)*(2*z))) =
          (6*b2 t) * (z^2*q^2) + (12*b3 t) * (z^3*q) + (8*b4 t)*z^4 := by ring
      simp only [eq, av_add, av_out, av_L2Q2 t (ha.row i) ha, av_L3Q t (ha.row i) ha,
        av_L4 t (ha.row i), row3, rowU]
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, rowsU, rowsB, rowsC ha, rowsI ha]
      unfold H E W4
      ring

end MOmid.Mom
end

open Finset
noncomputable section
namespace MOmid.Mom
open Polynomial

variable {n k : ℕ}

def gen (f : Obs n) : ℝ[X] :=
  ∑ W ∈ (univ : Finset (Fin n)).powerset, Polynomial.C (f W) * X ^ W.card

def mid (k : ℕ) (f : Obs n) : ℝ :=
  ∑ W ∈ (univ : Finset (Fin n)).powersetCard k, f W

theorem gen_coeff (f : Obs n) (k : ℕ) : (gen f).coeff k = mid k f := by
  unfold gen mid
  rw [finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  exact sum_congr rfl fun _ _ => by simp only [coeff_C_mul_X_pow, eq_comm]

theorem gen_eval (f : Obs n) (z : ℝ) (hz : z+1 ≠ 0) :
    eval z (gen f) = (z+1)^n * av ((z-1)/(z+1)) f := by
  have hp : pp ((z-1)/(z+1)) = z/(z+1) := by unfold pp; field_simp; ring
  have hm : mm ((z-1)/(z+1)) = 1/(z+1) := by unfold mm; field_simp; ring
  unfold gen av
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl ?_
  intro W _
  have hw : W.card ≤ n := by simpa using card_le_univ W
  rw [eval_mul, eval_C, eval_pow, eval_X, hp, hm, div_pow, div_pow, one_pow,
    div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hw]
  field_simp

def kernel (n j : ℕ) (a : ℝ) : ℝ[X] :=
    Polynomial.C (a * 4^j) * (X^j * (X+1)^(n-2*j))

theorem kernel_eval {j : ℕ} (hj : 2*j ≤ n) (a z : ℝ) (hz : z+1 ≠ 0) :
    eval z (kernel n j a) = (z+1)^n * (a * b2 ((z-1)/(z+1)) ^ j) := by
  have hb : b2 ((z-1)/(z+1)) = 4*z/(z+1)^2 := by unfold b2; field_simp; ring
  unfold kernel
  rw [eval_mul, eval_C, eval_mul, eval_pow, eval_X, eval_pow, eval_add, eval_X, eval_one,
    hb, div_pow, mul_pow, ← pow_mul]
  have hz' := pow_ne_zero (2*j) hz
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (eq_div_iff hz').2
  calc
    _ = (z+1)^(n-2*j) * (z+1)^(2*j) * (a * (4^j*z^j)) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj]

def comb (n k j : ℕ) : ℝ := 4^j * ((n-2*j).choose (k-j) : ℝ)

theorem kernel_coeff {j : ℕ} (hj : j ≤ k) (a : ℝ) :
    (kernel n j a).coeff k = a * comb n k j := by
  unfold kernel comb
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos hj, coeff_X_add_one_pow]
  ring

theorem twice_step {n k : ℕ} (hk : 2*k=n) (hn : 2≤n) :
    (4:ℝ) * ((n-2).choose (k-1) : ℝ) =
      (n.choose k : ℝ) * ((n:ℝ)/(n-1)) := by
  cases k with
  | zero => omega
  | succ k =>
    subst n
    have h : (2*(k+1)).choose (k+1) = 2 * (2*k+1).choose (k+1) := by
      rw [show 2*(k+1) = 2*k+1+1 by omega, Nat.choose_succ_succ', Nat.choose_symm_half]
      omega
    have hs : ((2*k+1 : ℕ):ℝ) * ((2*k).choose k : ℝ) =
        ((2*k+1).choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (2*k) k
    rw [h, show 2*(k+1) - 2 = 2*k by omega, Nat.add_sub_cancel]
    push_cast at hs ⊢
    have hn' : (2:ℝ)*(k+1)-1 ≠ 0 := by have := Nat.cast_nonneg (α:=ℝ) k; linarith
    rw [← mul_div_assoc, eq_div_iff hn']
    linarith

theorem comb_step {j : ℕ} (hk : 2*k=n) (hj : j<k) :
    comb n k (j+1) =
      comb n k j * (((n:ℝ)-2*j)/((n:ℝ)-2*j-1)) := by
  have e := twice_step (n:=n-2*j) (k:=k-j) (by omega) (by omega)
  rw [Nat.cast_sub (show 2*j≤n by omega), Nat.cast_mul, Nat.cast_ofNat] at e
  unfold comb
  rw [show n-2*(j+1)=n-2*j-2 by omega, show k-(j+1)=k-j-1 by omega,
    pow_succ, mul_assoc, e, mul_assoc]

theorem project (hn : 8 ≤ n) (hk : 2*k=n) (f : Obs n) (a b c d e : ℝ)
    (h : ∀ t, av t f = a + b * b2 t + c * b2 t ^ 2 + d * b2 t ^ 3 + e * b2 t ^ 4) :
    mid k f = (n.choose k : ℝ) * (a + b * r1 n + c * r2 n + d * r3 n + e * r4 n) := by
  have he : gen f = kernel n 0 a + kernel n 1 b + kernel n 2 c +
      kernel n 3 d + kernel n 4 e := by
    apply mul_right_cancel₀ (show (X+1 : ℝ[X]) ≠ 0 by simpa using X_add_C_ne_zero (1:ℝ))
    apply Polynomial.funext
    intro z
    by_cases hz : z+1=0
    · simp only [eval_mul, eval_add, eval_X, eval_one, hz, mul_zero]
    rw [eval_mul, eval_mul, eval_add, eval_add, eval_add, eval_add, eval_add, gen_eval f z hz,
      kernel_eval (n:=n) (j:=0) (by omega) a z hz, kernel_eval (n:=n) (j:=1) (by omega) b z hz,
      kernel_eval (n:=n) (j:=2) (by omega) c z hz, kernel_eval (n:=n) (j:=3) (by omega) d z hz,
      kernel_eval (n:=n) (j:=4) (by omega) e z hz, h]
    ring
  have e0 : comb n k 0 = (n.choose k : ℝ) := by simp [comb]
  have e1 : comb n k 1 = (n.choose k : ℝ) * r1 n := by
    rw [comb_step (j:=0) hk (by omega), e0]
    simp [r1]
  have e2 : comb n k 2 = (n.choose k : ℝ) * r2 n := by
    rw [comb_step (j:=1) hk (by omega), e1]
    unfold r2
    push_cast
    rw [mul_assoc, show (n:ℝ)-2*1-1=n-3 by ring, mul_one]
  have e3 : comb n k 3 = (n.choose k : ℝ) * r3 n := by
    rw [comb_step (j:=2) hk (by omega), e2]
    unfold r3
    push_cast
    rw [mul_assoc, show (n:ℝ)-2*2-1=n-5 by ring, show (n:ℝ)-2*2=n-4 by ring]
  have e4 : comb n k 4 = (n.choose k : ℝ) * r4 n := by
    rw [comb_step (j:=3) hk (by omega), e3]
    unfold r4
    push_cast
    rw [mul_assoc, show (n:ℝ)-2*3-1=n-7 by ring, show (n:ℝ)-2*3=n-6 by ring]
  rw [← gen_coeff, he]
  simp only [coeff_add, kernel_coeff (show 0≤k by omega), kernel_coeff (show 1≤k by omega),
    kernel_coeff (show 2≤k by omega), kernel_coeff (show 3≤k by omega),
    kernel_coeff (show 4≤k by omega), e0, e1, e2, e3, e4]
  ring

end MOmid.Mom
end
open Finset
noncomputable section
namespace MOmid.Mom

variable {n : ℕ} (t : ℝ)


variable {k : ℕ}

/-- Pair each set of size n/2 with its complement. -/
theorem mid_flip (hk : 2*k=n) (f : Obs n) :
    mid k f = mid k (fun W => (f W + f Wᶜ) / 2) := by
  have ht (W : Finset (Fin n)) (hW : W ∈ univ.powersetCard k) :
      Wᶜ ∈ univ.powersetCard k := by
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hW).2]
    omega
  have hh : (∑ W ∈ univ.powersetCard k, f Wᶜ) = ∑ W ∈ univ.powersetCard k, f W := by
    refine sum_nbij' (·ᶜ) (·ᶜ) ht ht ?_ ?_ ?_
    · intros; simp
    · intros; simp
    · intros; rfl
  unfold mid
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, hh]
  ring

theorem form_flip (c : ℝ) (u : Vec n) (A : Mat n) (W : Finset (Fin n)) :
    form c u A Wᶜ = c - L u W + Q A W := by
  have hb (i : Fin n) : bit Wᶜ i = -bit W i := by
    by_cases h : i∈W <;> simp [bit,h]
  unfold form Q L quad lin
  simp only [hb, mul_neg, neg_mul, neg_neg, sum_neg_distrib, sub_eq_add_neg]

theorem mid2 (hn : 8 ≤ n) (hk : 2*k=n) (c : ℝ) (u : Vec n) (A : Mat n)
    (hu : ∑ i, u i = 0) (ha : Good A) :
    mid k (fun W => form c u A W ^ 2) = (n.choose k : ℝ) * energy c u A := by
  have he (W : Finset (Fin n)) :
      (form c u A W ^ 2 + form c u A Wᶜ ^ 2) / 2 =
        c^2 + (2*c) * Q A W + L u W^2 + Q A W^2 := by
    rw [form_flip, show form c u A W = c + L u W + Q A W from rfl]
    ring
  rw [mid_flip hk]
  simp only [he]
  rw [project hn hk _ (c^2) (U u) (2*S A) 0 0]
  · unfold energy; ring
  intro x
  simp only [av_add, av_out, av_const, av_Q x ha, av_L2 x hu, av_Q2 x ha]
  ring

theorem r21 (hn : 8 ≤ n) : r1 n = r2 n * (((n:ℝ)-3)/(n-2)) := by
  have hv : (8:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n:ℝ)-2 ≠ 0 := by linarith
  have h3 : (n:ℝ)-3 ≠ 0 := by linarith
  unfold r2
  field_simp

theorem r32 (hn : 8 ≤ n) : r2 n = r3 n * (((n:ℝ)-5)/(n-4)) := by
  have hv : (8:ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (n:ℝ)-4 ≠ 0 := by linarith
  have h5 : (n:ℝ)-5 ≠ 0 := by linarith
  unfold r3
  field_simp

theorem r43 (hn : 8 ≤ n) : r3 n = r4 n * (((n:ℝ)-7)/(n-6)) := by
  have hv : (8:ℝ) ≤ n := by exact_mod_cast hn
  have h6 : (n:ℝ)-6 ≠ 0 := by linarith
  have h7 : (n:ℝ)-7 ≠ 0 := by linarith
  unfold r4
  field_simp

theorem b3_sq (x : ℝ) : b3 x^2 = 4 * (b2 x^2 - b2 x^3) := by
  unfold b3 b2
  ring

end MOmid.Mom
end
open Finset
noncomputable section
namespace MOmid.Mom

variable {n : ℕ} (t : ℝ)

variable {k : ℕ}

theorem sl_Q (hn : 8 ≤ n) (hk : 2*k=n) {A : Mat n} (ha : Good A) :
    mid k (fun W => Q A W) = (n.choose k : ℝ) * (0) := by
  rw [project hn hk _ 0 0 0 0 0]
  · ring
  intro x
  rw [av_Q x ha]
  ring

theorem sl_L2 (hn : 8 ≤ n) (hk : 2*k=n) {u : Vec n} (hu : ∑ i, u i = 0) :
    mid k (fun W => L u W^2) = (n.choose k : ℝ) * (r1 n * U u) := by
  rw [project hn hk _ 0 (U u) 0 0 0]
  · ring
  intro x
  rw [av_L2 x hu]
  ring

theorem sl_Q2 (hn : 8 ≤ n) (hk : 2*k=n) {A : Mat n} (ha : Good A) :
    mid k (fun W => Q A W^2) = (n.choose k : ℝ) * (2*r2 n * S A) := by
  rw [project hn hk _ 0 0 (2*S A) 0 0]
  · ring
  intro x
  rw [av_Q2 x ha]
  ring

theorem sl_L2Q (hn : 8 ≤ n) (hk : 2*k=n) {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    mid k (fun W => L u W^2 * Q A W) = (n.choose k : ℝ) * (2*r2 n * quad A u) := by
  rw [project hn hk _ 0 0 (2*quad A u) 0 0]
  · ring
  intro x
  rw [av_L2Q x hu ha]
  ring

theorem sl_L4 (hn : 8 ≤ n) (hk : 2*k=n) {u : Vec n} (hu : ∑ i, u i = 0) :
    mid k (fun W => L u W^4) = (n.choose k : ℝ) * (r2 n * L4 u) := by
  rw [project hn hk _ 0 (4*(∑ i, u i ^4)) (3*U u^2-6*(∑ i, u i ^4)) 0 0]
  · have hv : (8:ℝ) ≤ n := by exact_mod_cast hn
    have hx : (n:ℝ)-2 ≠ 0 := by linarith
    rw [r21 hn, L4]
    field_simp
    ring
  intro x
  rw [av_L4 x hu, b4]
  ring

theorem sl_Q3 (hn : 8 ≤ n) (hk : 2*k=n) {A : Mat n} (ha : Good A) :
    mid k (fun W => Q A W^3) = (n.choose k : ℝ) * (8*r3 n * Q3 A) := by
  rw [project hn hk _ 0 0 (16*W3 A) (8*tr3 A - 16*W3 A) 0]
  · have hv : (8:ℝ) ≤ n := by exact_mod_cast hn
    have hx : (n:ℝ)-4 ≠ 0 := by linarith
    rw [r32 hn, Q3]
    field_simp
    ring
  intro x
  rw [av_Q3 x ha, b3_sq]
  ring

theorem sl_L2Q2 (hn : 8 ≤ n) (hk : 2*k=n) {u : Vec n} (hu : ∑ i, u i = 0) {A : Mat n} (ha : Good A) :
    mid k (fun W => L u W^2 * Q A W^2) = (n.choose k : ℝ) * (r3 n * L2Q2 u A) := by
  rw [project hn hk _ 0 0 (16*(C A u + I A u)) (2*S A*U u + 8*B A u - 24*C A u - 16*I A u) 0]
  · have hv : (8:ℝ) ≤ n := by exact_mod_cast hn
    have hx : (n:ℝ)-4 ≠ 0 := by linarith
    rw [r32 hn, L2Q2]
    field_simp
    ring
  intro x
  rw [av_L2Q2 x hu ha, b3_sq, b4]
  ring

theorem sl_Q4 (hn : 8 ≤ n) (hk : 2*k=n) {A : Mat n} (ha : Good A) :
    mid k (fun W => Q A W^4) = (n.choose k : ℝ) * (r4 n * Q4 A) := by
  rw [project hn hk _ 0 0 (128*W4 A) (192*H A - 384*W4 A + 384*E A) (12*S A^2 + 48*D A - 288*H A + 288*W4 A - 384*E A)]
  · have hv : (8:ℝ) ≤ n := by exact_mod_cast hn
    have hx : (n:ℝ)-6 ≠ 0 := by linarith
    have hy : (n:ℝ)-4 ≠ 0 := by linarith
    rw [r32 hn, r43 hn, Q4]
    field_simp
    ring
  intro x
  rw [av_Q4 x ha, b3_sq, b4]
  ring

theorem mid_add (f g : Obs n) : mid k (fun W => f W + g W) = mid k f + mid k g := by
  unfold mid; rw [sum_add_distrib]

theorem mid_out (a : ℝ) (f : Obs n) : mid k (fun W => a * f W) = a * mid k f := by
  unfold mid; rw [mul_sum]

theorem mid_const (a : ℝ) : mid (n:=n) k (fun _ => a) = (n.choose k : ℝ) * a := by
  simp [mid, card_powersetCard]

theorem mid4 (hn : 8 ≤ n) (hk : 2*k=n) (c : ℝ) (u : Vec n) (A : Mat n)
    (hu : ∑ i, u i = 0) (ha : Good A) :
    mid k (fun W => form c u A W ^ 4) = (n.choose k : ℝ) * fourth c u A := by
  have he (W : Finset (Fin n)) :
      (form c u A W ^ 4 + form c u A Wᶜ ^ 4) / 2 =
        c^4 + (4*c^3) * Q A W + (6*c^2) * (L u W^2 + Q A W^2) +
        (4*c) * (3 * (L u W^2 * Q A W) + Q A W^3) +
        L u W^4 + 6 * (L u W^2 * Q A W^2) + Q A W^4 := by
    rw [form_flip, show form c u A W = c + L u W + Q A W from rfl]
    ring
  rw [mid_flip hk]
  simp only [he, mid_add, mid_out, mid_const, sl_Q hn hk ha, sl_L2 hn hk hu,
    sl_Q2 hn hk ha, sl_L2Q hn hk hu ha, sl_Q3 hn hk ha, sl_L4 hn hk hu,
    sl_L2Q2 hn hk hu ha, sl_Q4 hn hk ha]
  unfold fourth
  ring

end MOmid.Mom
end

open Finset
noncomputable section
namespace MOmid

/-- Exact moment formula for a centered quadratic on the half-size slice. -/
theorem moment_eval {n k : ℕ} (hn : 8 ≤ n) (hk : 2*k=n)
    (c : ℝ) (u : Vec n) (A : Mat n) (hu : ∑ i, u i = 0) (ha : Good A) :
    (∑ W ∈ (univ : Finset (Fin n)).powersetCard k, form c u A W ^ 2) =
      (n.choose k : ℝ) * energy c u A ∧
    (∑ W ∈ (univ : Finset (Fin n)).powersetCard k, form c u A W ^ 4) =
      (n.choose k : ℝ) * fourth c u A :=
  ⟨Mom.mid2 hn hk c u A hu ha, Mom.mid4 hn hk c u A hu ha⟩

end MOmid
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

def s2 (F : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≠ j then F i j else 0

lemma s2_congr {F G : Fin n → Fin n → ℝ}
    (h : ∀ i j, i ≠ j → F i j = G i j) : s2 F = s2 G := by
  unfold s2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact h _ _ (by assumption)
  · rfl

lemma s2_nonneg {F : Fin n → Fin n → ℝ}
    (h : ∀ i j, i ≠ j → 0 ≤ F i j) : 0 ≤ s2 F := by
  unfold s2
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split
  · exact h _ _ (by assumption)
  · exact le_rfl

lemma s2_add (F G : Fin n → Fin n → ℝ) :
    s2 (fun i j => F i j + G i j) = s2 F + s2 G := by
  unfold s2
  simp only [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

lemma s2_sub (F G : Fin n → Fin n → ℝ) :
    s2 (fun i j => F i j - G i j) = s2 F - s2 G := by
  unfold s2
  simp only [← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

lemma s2_mul (c : ℝ) (F : Fin n → Fin n → ℝ) :
    s2 (fun i j => c * F i j) = c * s2 F := by
  unfold s2
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

lemma s2_swap0 (F : Fin n → Fin n → ℝ) :
    s2 (fun i j => F j i) = s2 F := by
  unfold s2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [ne_comm]

def s3 (F : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0

lemma s3_congr {F G : Fin n → Fin n → Fin n → ℝ}
    (h : ∀ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k → F i j k = G i j k) : s3 F = s3 G := by
  unfold s3
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split
  · exact h _ _ _ (by assumption)
  · rfl

lemma s3_nonneg {F : Fin n → Fin n → Fin n → ℝ}
    (h : ∀ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k → 0 ≤ F i j k) : 0 ≤ s3 F := by
  unfold s3
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k _
  split
  · exact h _ _ _ (by assumption)
  · exact le_rfl

lemma s3_add (F G : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun i j k => F i j k + G i j k) = s3 F + s3 G := by
  unfold s3
  simp only [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

lemma s3_sub (F G : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun i j k => F i j k - G i j k) = s3 F - s3 G := by
  unfold s3
  simp only [← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

lemma s3_mul (c : ℝ) (F : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun i j k => c * F i j k) = c * s3 F := by
  unfold s3
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

lemma s3_swap0 (F : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun i j k => F j i k) = s3 F := by
  unfold s3
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp only [ne_comm, and_comm]

lemma s3_swap1 (F : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun i j k => F i k j) = s3 F := by
  unfold s3
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  simp only [ne_comm, and_left_comm]

def s4 (F : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then F i j k l else 0

lemma s4_congr {F G : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : ∀ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l → F i j k l = G i j k l) : s4 F = s4 G := by
  unfold s4
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split
  · exact h _ _ _ _ (by assumption)
  · rfl

lemma s4_nonneg {F : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : ∀ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l → 0 ≤ F i j k l) : 0 ≤ s4 F := by
  unfold s4
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k _
  apply Finset.sum_nonneg
  intro l _
  split
  · exact h _ _ _ _ (by assumption)
  · exact le_rfl

lemma s4_add (F G : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => F i j k l + G i j k l) = s4 F + s4 G := by
  unfold s4
  simp only [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp

lemma s4_sub (F G : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => F i j k l - G i j k l) = s4 F - s4 G := by
  unfold s4
  simp only [← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp

lemma s4_mul (c : ℝ) (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => c * F i j k l) = c * s4 F := by
  unfold s4
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp

lemma s4_swap0 (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => F j i k l) = s4 F := by
  unfold s4
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [ne_comm, and_left_comm]

lemma s4_swap1 (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => F i k j l) = s4 F := by
  unfold s4
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  simp only [ne_comm, and_left_comm, and_comm]

lemma s4_swap2 (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => F i j l k) = s4 F := by
  unfold s4
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  simp only [ne_comm, and_left_comm]


lemma s2_reduce (F : Mat n) :
    s2 F = ∑ i, ((∑ j, F i j) - F i i) := by
  unfold s2
  apply Finset.sum_congr rfl
  intro i _
  have cut : F i i = ∑ j, if j=i then F i j else 0 := by simp
  rw [cut]
  rw [← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j
    simp
  · simp [h, Ne.symm h]

lemma s2_full (F : Mat n) :
    s2 F = (∑ i, ∑ j, F i j) - ∑ i, F i i := by
  rw [s2_reduce, sum_sub_distrib]

lemma s3_reduce (F : Fin n → Mat n) :
    s3 F = s2 (fun i j => (∑ k, F i j k) - F i j i - F i j j) := by
  unfold s3 s2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp [hij]
  rw [if_pos hij]
  have cut (a) : F i j a = ∑ k, if k=a then F i j k else 0 := by simp
  dsimp only
  rw [cut i, cut j, ← sum_sub_distrib, ← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i=k
  · subst k
    simp [hij]
  by_cases h' : j=k
  · subst k
    simp [hij, Ne.symm hij]
  · simp [h, h', hij, Ne.symm h, Ne.symm h']

lemma s4_reduce (F : Fin n → Fin n → Mat n) :
    s4 F = s3 (fun i j k => (∑ l, F i j k l) - F i j k i - F i j k j - F i j k k) := by
  unfold s4 s3
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hij : i = j
  · simp [hij]
  by_cases hik : i = k
  · simp [hik]
  by_cases hjk : j = k
  · simp [hjk]
  rw [if_pos (And.intro hij (And.intro hik hjk))]
  have cut (a) : F i j k a = ∑ l, if l=a then F i j k l else 0 := by simp
  dsimp only
  rw [cut i, cut j, cut k, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : i=l
  · subst l
    simp [hij, hik]
  by_cases h' : j=l
  · subst l
    simp [hij, Ne.symm hij, hjk]
  by_cases h'' : k=l
  · subst l
    simp [hik, hjk, Ne.symm hik, Ne.symm hjk]
  · simp [h, h', h'', hij, hik, hjk, Ne.symm h, Ne.symm h', Ne.symm h'']

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

lemma gram_self (A : Mat n) (i : Fin n) : gram A i i = ∑ j, A i j ^ 2 := by
  simp only [gram, pow_two]

lemma gram_trace (A : Mat n) : ∑ i, gram A i i = S A := by
  simp only [gram_self, S]

lemma gram_symm (A : Mat n) (i j : Fin n) : gram A i j = gram A j i := by
  simp only [gram, mul_comm]

lemma gr_row {A : Mat n} (ha : Good A) (i : Fin n) : ∑ j, gram A i j = 0 := by
  unfold gram
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  have hcol (k : Fin n) : ∑ j, A j k = 0 := by
    simpa only [fun j => ha.symm j k] using ha.row k
  simp [hcol]

lemma act_row {A : Mat n} (ha : Good A) (u : Vec n) : ∑ i, act A u i = 0 := by
  unfold act
  rw [sum_comm]
  simp only [← Finset.sum_mul]
  have hcol (k : Fin n) : ∑ j, A j k = 0 := by
    simpa only [fun j => ha.symm j k] using ha.row k
  simp [hcol]

lemma s2_simple {F : Mat n} (h : ∀ i, F i i = 0) :
    s2 F = ∑ i, ∑ j, F i j := by rw [s2_full]; simp [h]

lemma s2_row (F : Vec n) :
    s2 (fun i _ => F i) = ((n : ℝ)-1) * ∑ i, F i := by
  rw [s2_reduce, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma s2_const (c : ℝ) :
    s2 (n:=n) (fun _ _ => c) = ((n : ℝ)-1)*n*c := by
  rw [s2_row]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma s2_gram {A : Mat n} (ha : Good A) :
    s2 (gram A) = -(S A) := by
  rw [s2_reduce]
  simp only [gr_row ha, zero_sub, sum_neg_distrib, gram_trace]

lemma s2_gram_sq (A : Mat n) :
    s2 (fun i j => gram A i j ^ 2) = D A - H A := by
  rw [s2_full]; rfl

lemma s2_hgram {A : Mat n} (ha : Good A) :
    s2 (fun i j => gram A i i * gram A i j) = -(H A) := by
  rw [s2_reduce]
  simp only [← Finset.mul_sum, gr_row ha, mul_zero, zero_sub, sum_neg_distrib, H, pow_two]

lemma s2_hmul (A : Mat n) :
    s2 (fun i j => gram A i i * gram A j j) = S A ^ 2 - H A := by
  rw [s2_reduce, sum_sub_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, gram_trace, H, pow_two]

lemma s2_sq {A : Mat n} (ha : Good A) :
    s2 (fun i j => A i j ^ 2) = S A := by
  exact s2_simple (F := fun i j => A i j ^ 2) (by simp [ha.diag])

lemma s2_hsq {A : Mat n} (ha : Good A) :
    s2 (fun i j => A i j ^ 2 * gram A i i) = H A := by
  rw [s2_simple (by simp [ha.diag])]
  unfold H
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, gram_self, pow_two]

lemma s2_sqgram {A : Mat n} (ha : Good A) :
    s2 (fun i j => A i j ^ 2 * gram A i j) = E A := by
  exact s2_simple (F := fun i j => A i j ^ 2 * gram A i j) (by simp [ha.diag])

lemma s2_fourth {A : Mat n} (ha : Good A) :
    s2 (fun i j => A i j ^ 4) = W4 A := by
  exact s2_simple (F := fun i j => A i j ^ 4) (by simp [ha.diag])

lemma nonneg_s {A : Mat n} : 0 ≤ S A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma nonneg_u {u : Vec n} : 0 ≤ U u := sum_nonneg fun _ _ => sq_nonneg _

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

lemma s3_drop (F : Mat n) :
    s3 (fun i j _ => F i j) = ((n:ℝ)-2)*s2 F := by
  rw [s3_reduce, ← s2_mul]
  apply s2_congr
  intro i j _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma s3_var {A : Mat n} (ha : Good A) :
    s3 (fun i j k => gram A i j * gram A i k) = 2*H A - D A := by
  rw [s3_reduce]
  have e : s2 (fun i j => 0 - gram A i i * gram A i j - gram A i j ^ 2) =
      2*H A - D A := by
    rw [s2_sub, s2_sub, s2_gram_sq, s2_hgram ha, s2_const]
    ring
  rw [← e]
  apply s2_congr
  intro i j _
  simp only [← Finset.mul_sum, gr_row ha]
  ring

lemma s3_XX {A : Mat n} (ha : Good A) :
    s3 (fun i j k => A i j ^ 2 * A i k ^ 2) = H A - W4 A := by
  rw [s3_reduce, ← s2_hsq ha, ← s2_fourth ha, ← s2_sub]
  apply s2_congr
  intro i j _
  simp only [← Finset.mul_sum, ← gram_self, ha.diag]
  ring

lemma s3_XY {A : Mat n} (ha : Good A) :
    s3 (fun i j k => A i j ^ 2 * A i k * A j k) = E A := by
  rw [s3_reduce, ← s2_sqgram ha]
  apply s2_congr
  intro i j _
  simp only [mul_assoc, ← Finset.mul_sum, gram, ha.diag]
  ring

lemma s3_X {A : Mat n} (ha : Good A) :
    s3 (fun i j k => A i j * A i k) = -(S A) := by
  rw [s3_reduce, ← s2_sq ha, ← neg_one_mul, ← s2_mul]
  apply s2_congr
  intro i j _
  simp only [← Finset.mul_sum, ha.row, ha.diag]
  ring

lemma s3_XG {A : Mat n} (ha : Good A) :
    s3 (fun i j k => A i j * A i k * gram A i j) = -(E A) := by
  rw [s3_reduce, ← s2_sqgram ha, ← neg_one_mul, ← s2_mul]
  apply s2_congr
  intro i j _
  simp only [← Finset.sum_mul, ← Finset.mul_sum, ha.row, ha.diag]
  ring

lemma s3_XH {A : Mat n} (ha : Good A) :
    s3 (fun i j k => A i k * A j k * gram A i j) = D A - H A := by
  rw [s3_reduce, ← s2_gram_sq]
  apply s2_congr
  intro i j _
  simp only [← Finset.sum_mul, gram, ha.diag]
  ring

lemma s3_AH {A : Mat n} (ha : Good A) :
    s3 (fun i j k => A i j ^ 2 * gram A k k) = S A ^ 2 - 2 * H A := by
  rw [s3_reduce]
  have hh : s2 (fun i j => A i j ^ 2 * gram A j j) = H A := by
    rw [← s2_swap0]
    simpa only [ha.symm] using s2_hsq ha
  have aux : s2 (fun i j => S A * A i j ^ 2 - A i j ^ 2 * gram A i i -
      A i j ^ 2 * gram A j j) = S A ^ 2 - 2 * H A := by
    rw [s2_sub, s2_sub, s2_mul, s2_sq ha, s2_hsq ha, hh]
    ring
  rw [← aux]
  apply s2_congr
  intro i j _
  simp only [← Finset.mul_sum, gram_trace]
  ring

lemma s3_GH {A : Mat n} (ha : Good A) :
    s3 (fun i j k => gram A i j * gram A k k) = -S A ^ 2 + 2 * H A := by
  rw [s3_reduce]
  have hh : s2 (fun i j => gram A j j * gram A i j) = -(H A) := by
    rw [← s2_swap0]
    simpa only [gram_symm] using s2_hgram ha
  have aux : s2 (fun i j => S A * gram A i j - gram A i i * gram A i j -
      gram A j j * gram A i j) = -S A ^ 2 + 2 * H A := by
    rw [s2_sub, s2_sub, s2_mul, s2_gram ha, s2_hgram ha, hh]
    ring
  rw [← aux]
  apply s2_congr
  intro i j _
  simp only [← Finset.mul_sum, gram_trace]
  ring

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

lemma s4_drop (F : Fin n → Mat n) :
    s4 (fun i j k _ => F i j k) = ((n:ℝ)-3)*s3 F := by
  rw [s4_reduce, ← s3_mul]
  apply s3_congr
  intro i j k _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma s4_XX {A : Mat n} (ha : Good A) :
    s4 (fun i j k l => A i j ^ 2 * A k l ^ 2) = S A ^ 2 - 4*H A + 2*W4 A := by
  have h1 : s3 (fun i j k => A i j ^ 2 * A k i ^ 2) = H A - W4 A := by
    simpa only [ha.symm] using s3_XX ha
  have h2 : s3 (fun i j k => A i j ^ 2 * A k j ^ 2) = H A - W4 A := by
    rw [← s3_swap0]
    simpa only [ha.symm] using s3_XX ha
  rw [s4_reduce]
  calc
    _ = s3 (fun i j k => A i j ^ 2 * gram A k k - A i j ^2 * A k i ^2 -
        A i j ^2 * A k j ^2) := by
      apply s3_congr
      intro i j k _
      simp only [← Finset.mul_sum, ← gram_self, ha.diag]
      ring
    _ = _ := by rw [s3_sub, s3_sub, s3_AH ha, h1, h2]; ring

lemma s4_XY {A : Mat n} (ha : Good A) :
    s4 (fun i j k l => A i j * A i k * (A j l * A k l)) = D A - 2*H A + W4 A := by
  have h : s3 (fun i j k => A i j * A i k * gram A j k) = D A - H A := by
    rw [← s3_swap0, ← s3_swap1]
    simpa only [ha.symm, gram_symm] using s3_XH ha
  rw [s4_reduce]
  calc
    _ = s3 (fun i j k => A i j * A i k * gram A j k - A i j ^2 * A i k ^2) := by
      apply s3_congr
      intro i j k _
      simp only [← Finset.mul_sum, gram, ha.diag, ha.symm j i, ha.symm k i]
      ring
    _ = _ := by rw [s3_sub, h, s3_XX ha]; ring

lemma s4_XG {A : Mat n} (ha : Good A) :
    s4 (fun i j k l => A i j * A k l * gram A i j) = 2*E A := by
  have h1 : s3 (fun i j k => A i j * A k i * gram A i j) = -E A := by
    simpa only [ha.symm] using s3_XG ha
  have h2 : s3 (fun i j k => A i j * A k j * gram A i j) = -E A := by
    rw [← s3_swap0]
    simpa only [ha.symm, gram_symm] using s3_XG ha
  rw [s4_reduce]
  calc
    _ = s3 (fun i j k => (-1:ℝ)*(A i j * A k i * gram A i j) -
        A i j * A k j * gram A i j) := by
      apply s3_congr
      intro i j k _
      simp only [← Finset.sum_mul, ← Finset.mul_sum, ha.row, ha.diag]
      ring
    _ = _ := by rw [s3_sub, s3_mul, h1, h2]; ring

lemma s4_XH {A : Mat n} (ha : Good A) :
    s4 (fun i j k l => A i j * A k l * gram A i k) = E A - D A + H A := by
  have h1 : s3 (fun i j k => A i j * A k i * gram A i k) = -E A := by
    rw [← s3_swap1]
    simpa only [ha.symm, mul_comm] using s3_XG ha
  have h2 : s3 (fun i j k => A i j * A k j * gram A i k) = D A - H A := by
    rw [← s3_swap1]
    exact s3_XH ha
  rw [s4_reduce]
  calc
    _ = s3 (fun i j k => (-1:ℝ)*(A i j * A k i * gram A i k) -
        A i j * A k j * gram A i k) := by
      apply s3_congr
      intro i j k _
      simp only [← Finset.sum_mul, ← Finset.mul_sum, ha.row, ha.diag]
      ring
    _ = _ := by rw [s3_sub, s3_mul, h1, h2]; ring

lemma s4_var {A : Mat n} (ha : Good A) :
    s4 (fun i j k l => gram A i j * gram A k l) = S A ^2 + 2*D A - 6*H A := by
  have h1 : s3 (fun i j k => gram A i j * gram A k i) = 2*H A - D A := by
    simpa only [gram_symm] using s3_var ha
  have h2 : s3 (fun i j k => gram A i j * gram A k j) = 2*H A - D A := by
    rw [← s3_swap0]
    simpa only [gram_symm] using s3_var ha
  rw [s4_reduce]
  calc
    _ = s3 (fun i j k => (-1:ℝ)*(gram A i j * gram A k i) -
        gram A i j * gram A k j - gram A i j * gram A k k) := by
      apply s3_congr
      intro i j k _
      simp only [← Finset.mul_sum, gr_row ha]
      ring
    _ = _ := by rw [s3_sub, s3_sub, s3_mul, h1, h2, s3_GH ha]; ring

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

lemma s3_diff (p : Fin n → Mat n) :
    s3 (fun i j k => (p i j k - p j i k)^2) =
      2*(s3 (fun i j k => p i j k ^ 2) - s3 (fun i j k => p i j k * p j i k)) := by
  have h : s3 (fun i j k => p j i k ^ 2) = s3 (fun i j k => p i j k ^ 2) :=
    s3_swap0 (fun i j k => p i j k ^ 2)
  calc
    _ = s3 (fun i j k => p i j k ^ 2 + p j i k ^ 2 - 2*(p i j k * p j i k)) := by
      apply s3_congr; intros; ring
    _ = _ := by rw [s3_sub, s3_add, s3_mul, h]; ring

lemma s3_plus (p : Fin n → Mat n) (hs : ∀ i j k, p i j k = p i k j) :
    s3 (fun i j k => (p i j k + p j i k + p k i j)^2) =
      3*(s3 (fun i j k => p i j k ^ 2) + 2*s3 (fun i j k => p i j k * p j i k)) := by
  have h : s3 (fun i j k => p j i k ^ 2) = s3 (fun i j k => p i j k ^ 2) :=
    s3_swap0 (fun i j k => p i j k ^ 2)
  have h' : s3 (fun i j k => p k i j ^ 2) = s3 (fun i j k => p i j k ^ 2) := by
    rw [← s3_swap1]
    exact h
  have e : s3 (fun i j k => p i j k * p k i j) = s3 (fun i j k => p i j k * p j i k) := by
    rw [← s3_swap1]
    simp only [hs]
  have e' : s3 (fun i j k => p j i k * p k i j) = s3 (fun i j k => p i j k * p j i k) := by
    rw [← s3_swap0]
    simpa only [hs] using e
  calc
    _ = s3 (fun i j k => p i j k ^ 2 + p j i k ^ 2 + p k i j ^ 2 +
        2*(p i j k * p j i k + p i j k * p k i j + p j i k * p k i j)) := by
      apply s3_congr; intros; ring
    _ = _ := by simp only [s3_add, s3_mul, h, h', e, e']; ring

def wedge (A : Mat n) (c w : ℝ) (i j k : Fin n) : ℝ :=
  A i j * A i k - c * gram A j k - w

lemma wedge_symm (A : Mat n) (c w : ℝ) (i j k : Fin n) :
    wedge A c w i j k = wedge A c w i k j := by
  unfold wedge
  rw [gram_symm A j k, mul_comm (A i j)]

def shift3 (v c w s : ℝ) : ℝ :=
  2*w*s - 2*c*w*(v-2)*s + w^2*(v-2)*(v-1)*v

lemma wedge_sq {A : Mat n} (ha : Good A) (c w : ℝ) :
    s3 (fun i j k => wedge A c w i j k ^ 2) =
      H A - W4 A - 2*c*(D A-H A) + c^2*((n:ℝ)-2)*(D A-H A) + shift3 n c w (S A) := by
  have hx : s3 (fun i j k => A i j * A i k * gram A j k) = D A - H A := by
    rw [← s3_swap0, ← s3_swap1]
    simpa only [ha.symm, gram_symm] using s3_XH ha
  have hg : s3 (fun (_ : Fin n) j k => gram A j k) = -((n:ℝ)-2)*S A := by
    rw [← s3_swap0, ← s3_swap1, s3_drop, s2_gram ha]; ring
  have hg2 : s3 (fun (_ : Fin n) j k => gram A j k ^ 2) =
      ((n:ℝ)-2)*(D A-H A) := by
    rw [← s3_swap0, ← s3_swap1, s3_drop, s2_gram_sq]
  calc
    _ = s3 (fun i j k => A i j ^ 2 * A i k ^ 2 - (2*c)*(A i j*A i k*gram A j k)
        + c^2 * gram A j k ^ 2 - (2*w)*(A i j*A i k) + (2*c*w)*gram A j k + w^2) := by
      apply s3_congr; intros; unfold wedge; ring
    _ = _ := by
      rw [s3_add, s3_add, s3_sub, s3_add, s3_sub, s3_XX ha, s3_mul, hx, s3_mul, hg2,
        s3_mul, s3_X ha, s3_mul, hg, s3_drop, s2_const]
      unfold shift3
      ring

lemma wedge_pair {A : Mat n} (ha : Good A) (c w : ℝ) :
    s3 (fun i j k => wedge A c w i j k * wedge A c w j i k) =
      E A + 2*c*E A + c^2*(2*H A-D A) + shift3 n c w (S A) := by
  have hx : s3 (fun i j k => A i j * A i k * gram A i k) = -E A := by
    rw [← s3_swap1]
    simpa only [mul_comm] using s3_XG ha
  have hy : s3 (fun i j k => A j i * A j k * gram A j k) = -E A := by
    rw [← s3_swap0]
    exact hx
  have hz : s3 (fun i j k => gram A j k * gram A i k) = 2*H A-D A := by
    rw [← s3_swap1, ← s3_swap0]
    simpa only [gram_symm, mul_comm] using s3_var ha
  have ht : s3 (fun i j k => A j i * A j k) = -S A := by
    rw [← s3_swap0]
    exact s3_X ha
  have hg : s3 (fun (_ : Fin n) j k => gram A j k) = -((n:ℝ)-2)*S A := by
    rw [← s3_swap0, ← s3_swap1, s3_drop, s2_gram ha]; ring
  have hg' : s3 (fun i (_ : Fin n) k => gram A i k) = -((n:ℝ)-2)*S A := by
    rw [← s3_swap0]
    exact hg
  calc
    _ = s3 (fun i j k => A i j ^ 2 * A i k * A j k -
        c*(A i j*A i k*gram A i k) - c*(A j i*A j k*gram A j k)
        + c^2*(gram A j k * gram A i k) - w*(A i j*A i k) - w*(A j i*A j k)
        + (c*w)*gram A j k + (c*w)*gram A i k + w^2) := by
      apply s3_congr
      intro i j k _
      unfold wedge
      rw [ha.symm i j]
      ring
    _ = _ := by
      rw [s3_add, s3_add, s3_add, s3_sub, s3_sub, s3_add, s3_sub, s3_sub, s3_XY ha,
        s3_mul, hx, s3_mul, hy, s3_mul, hz, s3_mul, s3_X ha, s3_mul, ht,
        s3_mul, hg, s3_mul, hg', s3_drop, s2_const]
      unfold shift3
      ring

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

lemma s4_diff (p : Fin n → Fin n → Mat n) :
    s4 (fun i j k l => (p i j k l - p i k j l)^2) =
      2*(s4 (fun i j k l => p i j k l ^ 2) - s4 (fun i j k l => p i j k l * p i k j l)) := by
  have h : s4 (fun i j k l => p i k j l ^ 2) = s4 (fun i j k l => p i j k l ^ 2) :=
    s4_swap1 (fun i j k l => p i j k l ^ 2)
  calc
    _ = s4 (fun i j k l => p i j k l ^ 2 + p i k j l ^ 2 - 2*(p i j k l * p i k j l)) := by
      apply s4_congr; intros; ring
    _ = _ := by rw [s4_sub, s4_add, s4_mul, h]; ring

def matching (A : Mat n) (g : ℝ) (i j k l : Fin n) : ℝ :=
  A i j * A k l - g * (gram A i j + gram A k l)

lemma matching_sq {A : Mat n} (ha : Good A) (g : ℝ) :
    s4 (fun i j k l => matching A g i j k l ^ 2) = S A ^2 - 4*H A + 2*W4 A -
      8*g*E A + 2*g^2*(((n:ℝ)-3)*(n-2)*(D A-H A) + S A^2 + 2*D A - 6*H A) := by
  have hg : s4 (fun i j (_ _ : Fin n) => gram A i j ^ 2) =
      ((n:ℝ)-3)*(n-2)*(D A-H A) := by
    rw [s4_drop, s3_drop, s2_gram_sq]; ring
  have hg' : s4 (fun (_ _ : Fin n) k l => gram A k l ^ 2) =
      ((n:ℝ)-3)*(n-2)*(D A-H A) := by
    rw [← s4_swap1, ← s4_swap0, ← s4_swap2, ← s4_swap1]
    exact hg
  have hx : s4 (fun i j k l => A i j * A k l * gram A k l) = 2*E A := by
    rw [← s4_swap1, ← s4_swap0, ← s4_swap2, ← s4_swap1]
    simpa only [mul_comm] using s4_XG ha
  calc
    _ = s4 (fun i j k l => A i j ^2 * A k l ^2 -
        (2*g)*(A i j*A k l*gram A i j) - (2*g)*(A i j*A k l*gram A k l) +
        g^2*(gram A i j ^2 + gram A k l ^2 + 2*(gram A i j * gram A k l))) := by
      apply s4_congr; intros; unfold matching; ring
    _ = _ := by
      rw [s4_add, s4_sub, s4_sub, s4_XX ha, s4_mul, s4_XG ha, s4_mul, hx, s4_mul,
        s4_add, s4_add, hg, hg', s4_mul, s4_var ha]; ring

lemma matching_pair {A : Mat n} (ha : Good A) (g : ℝ) :
    s4 (fun i j k l => matching A g i j k l * matching A g i k j l) =
      D A - 2*H A + W4 A - 4*g*(E A-D A+H A) +
        4*g^2*((n:ℝ)-3)*(2*H A-D A) := by
  have hg : s4 (fun i j k (_ : Fin n) => gram A i j * gram A i k) =
      ((n:ℝ)-3)*(2*H A-D A) := by rw [s4_drop, s3_var ha]
  have hg2 : s4 (fun i j (_ : Fin n) l => gram A i j * gram A j l) =
      ((n:ℝ)-3)*(2*H A-D A) := by
    rw [← s4_swap0, ← s4_swap2]
    simpa only [gram_symm] using hg
  have hg3 : s4 (fun i (_ : Fin n) k l => gram A k l * gram A i k) =
      ((n:ℝ)-3)*(2*H A-D A) := by
    rw [← s4_swap1]
    simpa only [mul_comm] using hg2
  have hg4 : s4 (fun (_ : Fin n) j k l => gram A k l * gram A j l) =
      ((n:ℝ)-3)*(2*H A-D A) := by
    rw [← s4_swap0, ← s4_swap1, ← s4_swap2, ← s4_swap1, ← s4_swap0]
    simpa only [gram_symm, mul_comm] using hg
  have hx1 : s4 (fun i j k l => A i j * A k l * gram A j l) = E A - D A + H A := by
    rw [← s4_swap0, ← s4_swap2]
    simpa only [ha.symm] using s4_XH ha
  have hx2 : s4 (fun i j k l => A i k * A j l * gram A i j) = E A - D A + H A := by
    rw [← s4_swap1]
    exact s4_XH ha
  have hx3 : s4 (fun i j k l => A i k * A j l * gram A k l) = E A - D A + H A := by
    rw [← s4_swap1]
    exact hx1
  calc
    _ = s4 (fun i j k l => A i j * A i k * (A j l * A k l) -
        g*(A i j*A k l*gram A i k + A i j*A k l*gram A j l +
           A i k*A j l*gram A i j + A i k*A j l*gram A k l) +
        g^2*(gram A i j*gram A i k + gram A i j*gram A j l +
             gram A k l*gram A i k + gram A k l*gram A j l)) := by
      apply s4_congr; intros; unfold matching; ring
    _ = _ := by
      simp only [s4_add, s4_sub, s4_mul, s4_XY ha, s4_XH ha, hx1, hx2, hx3,
        hg, hg2, hg3, hg4]
      ring

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

def scaled (v : ℝ) : ℝ := 1/(v*(v-3))
def phi (v d : ℝ) : ℝ := d * (v-1-1/(v-1))
def theta (v d : ℝ) : ℝ := d*v*(v-3)/(v-1)
def beta (v d : ℝ) : ℝ := -(d*phi v d/(v-1))

variable {ε : Vec n}

lemma canon_entry (d : ℝ) (i j : Fin n) (h : i ≠ j) :
    canonA ε d i j = d * (ε i * ε j + 1/((n:ℝ)-1)) := if_neg h

lemma sum_nodiag (i : Fin n) (F : Vec n) :
    ∑ j, (if i = j then 0 else F j) = (∑ j, F j) - F i := by
  have h : F i = ∑ j, if i = j then F j else 0 := by simp
  rw [h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

lemma canon_act (he : Signs ε) (d b : ℝ) (i : Fin n) :
    act (canonA ε d) (canonU ε b) i = phi n d * b * ε i := by
  unfold act
  calc
    _ = ∑ j, if i=j then 0 else d*b*ε i * ε j ^ 2 + (d*b/((n:ℝ)-1))*ε j := by
      apply sum_congr rfl
      intro j _
      by_cases hh : i=j
      · simp [canonA,hh]
      rw [canon_entry d i j hh, if_neg hh]
      unfold canonU
      ring
    _ = _ := by
      rw [sum_nodiag, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [he.sq, he.sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold phi
      ring

lemma canon_gram (he : Signs ε) (d : ℝ) (ha : Good (canonA ε d)) (i j : Fin n) :
    gram (canonA ε d) i j =
      d*phi n d * (ε i*ε j) - d*(1+1/((n:ℝ)-1))*canonA ε d i j := by
  calc
    _ = ∑ k, if j=k then 0 else
        d*ε j * (canonA ε d i k * canonU ε 1 k) +
          (d/((n:ℝ)-1))*canonA ε d i k := by
      unfold gram
      apply sum_congr rfl
      intro k _
      by_cases h : j=k
      · subst k
        simp [ha.diag]
      rw [canon_entry d j k h, if_neg h]
      unfold canonU
      ring
    _ = _ := by
      rw [sum_nodiag, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ha.row, show (∑ k, canonA ε d i k * canonU ε 1 k) =
          phi n d * 1 * ε i from canon_act he d 1 i]
      simp only [canonU, one_mul]
      rw [show d*ε j*(canonA ε d i j * ε j) =
        d*(ε j ^2)*canonA ε d i j by ring, he.sq]
      ring

lemma canon_gram_diag (he : Signs ε) (d : ℝ) (ha : Good (canonA ε d)) (i : Fin n) :
    gram (canonA ε d) i i = d*phi n d := by
  rw [canon_gram he d ha, ← pow_two, he.sq, ha.diag]; ring

lemma canon_gram_off (hn : 8 ≤ (n:ℝ)) (he : Signs ε)
    (d : ℝ) (ha : Good (canonA ε d)) (i j : Fin n) (h : i ≠ j) :
    gram (canonA ε d) i j = theta n d * canonA ε d i j + beta n d := by
  rw [canon_gram he d ha, canon_entry d i j h]
  unfold theta beta phi
  have hv : (n:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

lemma canon_wedge (he : Signs ε) (d : ℝ)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    canonA ε d i j * canonA ε d i k =
      d * canonA ε d j k + d/((n:ℝ)-1)*(canonA ε d i j + canonA ε d i k)
        - d^2*(1/((n:ℝ)-1)+(1/((n:ℝ)-1))^2) := by
  rw [canon_entry d i j hij, canon_entry d i k hik, canon_entry d j k hjk]
  linear_combination d^2 * ε j * ε k * he.sq i

lemma canon_match (ε : Vec n) (d : ℝ) (i j k l : Fin n) (hij : i ≠ j)
    (hik : i ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    canonA ε d i j * canonA ε d k l - canonA ε d i k * canonA ε d j l =
      d/((n:ℝ)-1)*(canonA ε d i j + canonA ε d k l - canonA ε d i k - canonA ε d j l) := by
  rw [canon_entry d i j hij, canon_entry d k l hkl, canon_entry d i k hik, canon_entry d j l hjl]
  ring

lemma canon_entry_sq (he : Signs ε) (d : ℝ) (i j : Fin n) (hij : i ≠ j) :
    canonA ε d i j ^2 = (2*d/((n:ℝ)-1))*canonA ε d i j +
      d^2*(1-(1/((n:ℝ)-1))^2) := by
  rw [canon_entry d i j hij]
  linear_combination d^2 * ε j^2 * he.sq i + d^2 * he.sq j

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

def ndefect (v c h d w e : ℝ) : ℝ :=
  h-w-e-2*c*(e+d-h)+c^2*((v-1)*d-v*h)
def tdefect (v c h d w e : ℝ) : ℝ :=
  h-w+2*e-2*c*(d-h-2*e)+c^2*((v-4)*d+(6-v)*h)
def vdefect (v g h d w e : ℝ) : ℝ :=
  -d-2*h+w-4*g*(e+d-h)+2*g^2*((v-2)*(v-1)*d-v*(v-1)*h)
def ncost (A : Mat n) (c : ℝ) : ℝ :=
  s3 (fun i j k => (wedge A c 0 i j k - wedge A c 0 j i k)^2)
def tcost (A : Mat n) (c w : ℝ) : ℝ :=
  s3 (fun i j k => (wedge A c w i j k + wedge A c w j i k + wedge A c w k i j)^2)
def vcost (A : Mat n) (g : ℝ) : ℝ :=
  s4 (fun i j k l => (matching A g i j k l - matching A g i k j l)^2)

lemma ndiff {A X : Mat n} (ha : Good A) (hx : Good X) (c : ℝ) :
    ncost A c - ncost X c =
      2*ndefect n c (H A-H X) (D A-D X) (W4 A-W4 X) (E A-E X) := by
  unfold ncost
  rw [s3_diff, s3_diff, wedge_sq ha, wedge_sq hx, wedge_pair ha, wedge_pair hx]
  unfold ndefect
  ring

lemma tdiff {A X : Mat n} (ha : Good A) (hx : Good X) (hs : S X=S A) (c w : ℝ) :
    tcost A c w - tcost X c w =
      3*tdefect n c (H A-H X) (D A-D X) (W4 A-W4 X) (E A-E X) := by
  unfold tcost
  rw [s3_plus _ (wedge_symm A c w), s3_plus _ (wedge_symm X c w),
    wedge_sq ha, wedge_sq hx, wedge_pair ha, wedge_pair hx, hs]
  unfold tdefect
  ring

lemma vdiff {A X : Mat n} (ha : Good A) (hx : Good X) (hs : S X=S A) (g : ℝ) :
    vcost A g - vcost X g =
      2*vdefect n g (H A-H X) (D A-D X) (W4 A-W4 X) (E A-E X) := by
  unfold vcost
  rw [s4_diff, s4_diff, matching_sq ha, matching_sq hx, matching_pair ha, matching_pair hx, hs]
  unfold vdefect
  ring

variable {ε : Vec n}

lemma scaled_theta {v : ℝ} (h : 8 ≤ v) (d : ℝ) :
    scaled v * theta v d = d/(v-1) := by
  have hp : 0 < v := by linarith
  have h₁ : 0 < v-1 := by linarith
  have h₃ : 0 < v-3 := by linarith
  unfold scaled theta
  field_simp

lemma canon_ncost (hn : 8 ≤ (n:ℝ)) (he : Signs ε)
    (d : ℝ) (ha : Good (canonA ε d)) :
    ncost (canonA ε d) (((n:ℝ)-2)*scaled n) = 0 := by
  have hx : (n:ℝ)-1 ≠ 0 := by linarith
  have cf : ((n:ℝ)-2)*scaled n * theta n d = d - d/((n:ℝ)-1) := by
    rw [mul_assoc, scaled_theta hn]
    field_simp
    ring
  unfold ncost
  have h0 : s3 (n:=n) (fun _ _ _ => 0) = 0 := by simp [s3]
  refine Eq.trans ?_ h0
  apply s3_congr
  rintro i j k ⟨hij,hik,hjk⟩
  unfold wedge
  rw [canon_wedge he d i j k hij hik hjk, canon_wedge he d j i k (Ne.symm hij) hjk hik,
    canon_gram_off hn he d ha j k hjk, canon_gram_off hn he d ha i k hik, ha.symm j i,
    mul_add (((n:ℝ)-2)*scaled n), mul_add (((n:ℝ)-2)*scaled n),
    ← mul_assoc _ (theta n d), cf, ← mul_assoc _ (theta n d), cf]
  ring

def offset3 (v d : ℝ) : ℝ :=
  -d^2*(1/(v-1)+(1/(v-1))^2) - (v+1)*scaled v * beta v d

lemma canon_tcost (hn : 8 ≤ (n:ℝ)) (he : Signs ε)
    (d : ℝ) (ha : Good (canonA ε d)) :
    tcost (canonA ε d) (((n:ℝ)+1)*scaled n) (offset3 n d) = 0 := by
  have hx : (n:ℝ)-1 ≠ 0 := by linarith
  have cf : ((n:ℝ)+1)*scaled n * theta n d = d + 2*(d/((n:ℝ)-1)) := by
    rw [mul_assoc, scaled_theta hn]
    field_simp
    ring
  unfold tcost
  have h0 : s3 (n:=n) (fun _ _ _ => 0) = 0 := by simp [s3]
  refine Eq.trans ?_ h0
  apply s3_congr
  rintro i j k ⟨hij,hik,hjk⟩
  unfold wedge offset3
  rw [canon_wedge he d i j k hij hik hjk, canon_wedge he d j i k (Ne.symm hij) hjk hik,
    canon_wedge he d k i j (Ne.symm hik) (Ne.symm hjk) hij,
    canon_gram_off hn he d ha j k hjk, canon_gram_off hn he d ha i k hik,
    canon_gram_off hn he d ha i j hij, ha.symm j i, ha.symm k i, ha.symm k j]
  simp only [mul_add (((n:ℝ)+1)*scaled n), ← mul_assoc _ (theta n d), cf]
  ring

lemma canon_vcost (hn : 8 ≤ (n:ℝ)) (he : Signs ε)
    (d : ℝ) (ha : Good (canonA ε d)) :
    vcost (canonA ε d) (scaled n) = 0 := by
  unfold vcost
  have h0 : s4 (n:=n) (fun _ _ _ _ => 0) = 0 := by simp [s4]
  refine Eq.trans ?_ h0
  apply s4_congr
  rintro i j k l ⟨hij,hik,_,_,hjl,hkl⟩
  unfold matching
  rw [canon_gram_off hn he d ha i j hij, canon_gram_off hn he d ha k l hkl,
    canon_gram_off hn he d ha i k hik, canon_gram_off hn he d ha j l hjl]
  simp only [mul_add (scaled n), ← mul_assoc _ (theta n d), scaled_theta hn]
  have h := canon_match ε d i j k l hij hik hjl hkl
  apply sq_eq_zero_iff.mpr
  linear_combination h

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

def Gaps (v h d w e : ℝ) : Prop :=
  0 ≤ h ∧
  0 ≤ ndefect v ((v-2)*scaled v) h d w e ∧
  0 ≤ tdefect v ((v+1)*scaled v) h d w e ∧
  0 ≤ vdefect v (scaled v) h d w e

lemma sum_variance (x y : Vec n) (hs : ∑ i, y i = ∑ i, x i)
    (t : ℝ) (hy : ∀ i, y i = t) :
    (∑ i, y i ^2) ≤ ∑ i, x i ^2 := by
  have h1 : 0 ≤ ∑ i, (x i - t)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ i, (y i - t)^2 = 0 := by simp [hy]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hs] at h1 h2
  linarith

lemma all_gaps {A : Mat n} {ε : Vec n} (hn : 8 ≤ (n:ℝ)) (ha : Good A) (he : Signs ε)
    (d : ℝ) (hx : Good (canonA ε d)) (hs : S (canonA ε d) = S A) :
    Gaps n (H A-H (canonA ε d)) (D A-D (canonA ε d)) (W4 A-W4 (canonA ε d))
      (E A-E (canonA ε d)) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact sub_nonneg.mpr (sum_variance (fun i => gram A i i)
      (fun i => gram (canonA ε d) i i) (by rw [gram_trace, gram_trace, hs])
      (d*phi n d) (canon_gram_diag he d hx))
  · have h := ndiff ha hx (((n:ℝ)-2)*scaled n)
    rw [canon_ncost hn he d hx, sub_zero] at h
    have h' : 0 ≤ ncost A (((n:ℝ)-2)*scaled n) :=
      s3_nonneg (fun _ _ _ _ => sq_nonneg _)
    linarith only [h,h']
  · have h := tdiff ha hx hs (((n:ℝ)+1)*scaled n) (offset3 n d)
    rw [canon_tcost hn he d hx, sub_zero] at h
    have h' : 0 ≤ tcost A (((n:ℝ)+1)*scaled n) (offset3 n d) :=
      s3_nonneg (fun _ _ _ _ => sq_nonneg _)
    linarith only [h,h']
  · have h := vdiff ha hx hs (scaled n)
    rw [canon_vcost hn he d hx, sub_zero] at h
    have h' : 0 ≤ vcost A (scaled n) := s4_nonneg (fun _ _ _ _ _ => sq_nonneg _)
    linarith only [h,h']

def fcost (v h d w e : ℝ) : ℝ :=
  let a := 4 * ((v-7)/(v-6)) - 3
  let b := 16 * ((v-7)/(v-6)) * ((v-5)/(v-4)) - 24 * ((v-7)/(v-6)) + 9
  48*d + (-144 + 48*a)*h + (72-48*a+8*b)*w - (384/(v-6))*e

def pcost (v h d w e : ℝ) : ℝ :=
  d - h - 2*(2/(v-4))*e + (2/(v-4))^2*w

set_option maxHeartbeats 2400000 in
lemma fcost_le {v h d w e : ℝ} (hv : 8 ≤ v) (hg : Gaps v h d w e) :
    fcost v h d w e ≤ 0 := by
  have hv0 : 0 < v := by linarith
  have hv1 : 0 < v-1 := by linarith
  have hv3 : 0 < v-3 := by linarith
  have hv4 : 0 < v-4 := by linarith
  have hv6 : 0 < v-6 := by linarith
  have hv8 : 0 ≤ v-8 := by linarith
  let t0 : ℝ := (112*(v-8)^9 + 5952*(v-8)^8 + 138112*(v-8)^7 + 1829280*(v-8)^6 + 15148016*(v-8)^5 + 80526144*(v-8)^4 + 269967680*(v-8)^3 + 530629376*(v-8)^2 + 503476736*(v-8)^1 + 107559936) /
    (v^3*(v-6)*(v-4)*(v-3)^2*(v-1)^2)
  let t1 : ℝ := (160*(v-8)^5 + 4192*(v-8)^4 + 42688*(v-8)^3 + 213504*(v-8)^2 + 541952*(v-8)^1 + 597504) /
    (3*v*(v-6)*(v-4)*(v-1)^2)
  let t2 : ℝ := (80*(v-8)^5 + 2672*(v-8)^4 + 34976*(v-8)^3 + 225024*(v-8)^2 + 713728*(v-8)^1 + 895488) /
    (3*v*(v-6)*(v-4)*(v-1)^2)
  let t3 : ℝ := (48*(v-8)^4 + 880*(v-8)^3 + 5504*(v-8)^2 + 12736*(v-8)^1 + 5760) /
    ((v-6)*(v-4)*(v-1)^2)
  have eqn : -fcost v h d w e = t0*h +
      t1*ndefect v ((v-2)*scaled v) h d w e +
      t2*tdefect v ((v+1)*scaled v) h d w e +
      t3*vdefect v (scaled v) h d w e := by
    unfold t0 t1 t2 t3 fcost ndefect tdefect vdefect scaled
    dsimp only
    field_simp
    ring
  obtain ⟨hr,hn,ht,hy⟩ := hg
  rw [← neg_nonneg, eqn]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by unfold t0; positivity) hr)
    (mul_nonneg (by unfold t1; positivity) hn)) (mul_nonneg (by unfold t2; positivity) ht))
    (mul_nonneg (by unfold t3; positivity) hy)

set_option maxHeartbeats 2400000 in
lemma pcost_le {v h d w e : ℝ} (hv : 8 ≤ v) (hg : Gaps v h d w e) :
    pcost v h d w e ≤ 0 := by
  have hv0 : 0 < v := by linarith
  have hv1 : 0 < v-1 := by linarith
  have hv3 : 0 < v-3 := by linarith
  have hv4 : 0 < v-4 := by linarith
  have hv6 : 0 < v-6 := by linarith
  have hv8 : 0 ≤ v-8 := by linarith
  let t0 : ℝ := (2*(v-8)^9 + 110*(v-8)^8 + 2658*(v-8)^7 + 36982*(v-8)^6 + 325886*(v-8)^5 + 1881186*(v-8)^4 + 7086812*(v-8)^3 + 16705864*(v-8)^2 + 22159328*(v-8)^1 + 12403936) /
    (v^3*(v-4)^2*(v-3)^2*(v-1)^2)
  let t1 : ℝ := (2*(v-8)^5 + 54*(v-8)^4 + 568*(v-8)^3 + 2932*(v-8)^2 + 7600*(v-8)^1 + 8304) /
    (3*v*(v-4)^2*(v-1)^2)
  let t2 : ℝ := (1*(v-8)^5 + 33*(v-8)^4 + 428*(v-8)^3 + 2732*(v-8)^2 + 8600*(v-8)^1 + 10704) /
    (3*v*(v-4)^2*(v-1)^2)
  let t3 : ℝ := (1*(v-8)^4 + 21*(v-8)^3 + 160*(v-8)^2 + 520*(v-8)^1 + 596) /
    ((v-4)^2*(v-1)^2)
  have eqn : -pcost v h d w e = t0*h +
      t1*ndefect v ((v-2)*scaled v) h d w e +
      t2*tdefect v ((v+1)*scaled v) h d w e +
      t3*vdefect v (scaled v) h d w e := by
    unfold t0 t1 t2 t3 pcost ndefect tdefect vdefect scaled
    field_simp
    ring
  obtain ⟨hr,hn,ht,hy⟩ := hg
  rw [← neg_nonneg, eqn]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by unfold t0; positivity) hr)
    (mul_nonneg (by unfold t1; positivity) hn)) (mul_nonneg (by unfold t2; positivity) ht))
    (mul_nonneg (by unfold t3; positivity) hy)

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

def pairing (M A : Mat n) : ℝ := s2 (fun i j => M i j * A i j)
def sqnorm (M : Mat n) : ℝ := s2 (fun i j => M i j ^2)
def residual (M A : Mat n) (p q : ℝ) : ℝ :=
  s2 (fun i j => (M i j - p*A i j - q)^2)

lemma residual_eq (M : Mat n) {A : Mat n} (ha : Good A) (p q : ℝ) :
    residual M A p q =
      sqnorm M + p^2*S A + (((n:ℝ)-1)*n*q^2) -
        2*p*pairing M A - 2*q*s2 M := by
  have h : s2 A = 0 := by rw [s2_reduce]; simp [ha.row, ha.diag]
  unfold residual sqnorm pairing
  calc
    _ = s2 (fun i j => M i j ^2 + p^2 * A i j ^2 + q^2 -
        (2*p)*(M i j*A i j) - (2*q)*M i j + (2*p*q)*A i j) := by
      apply s2_congr; intros; ring
    _ = _ := by
      rw [s2_add, s2_sub, s2_sub, s2_add, s2_add, s2_mul, s2_sq ha, s2_const,
        s2_mul, s2_mul, s2_mul, h]
      ring

lemma support {M N A X : Mat n} (ha : Good A) (hx : Good X) (hs : S X = S A)
    (hm : s2 N = s2 M) (hmm : sqnorm M ≤ sqnorm N) (p q : ℝ) (hp : 0 < p)
    (he : ∀ i j, i ≠ j → N i j = p*X i j + q) :
    |pairing M A| ≤ pairing N X := by
  have h0 : residual N X p q = 0 := by
    have h : s2 (n:=n) (fun _ _ => 0) = 0 := by simp [s2]
    refine Eq.trans ?_ h
    apply s2_congr
    intro i j hij
    rw [he i j hij]
    ring
  have h1 : 0 ≤ residual M A p q := s2_nonneg (fun _ _ _ => sq_nonneg _)
  have h2 : 0 ≤ residual M A (-p) q := s2_nonneg (fun _ _ _ => sq_nonneg _)
  rw [residual_eq _ hx, hs, hm] at h0
  rw [residual_eq _ ha] at h1 h2
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h2,h0,hmm]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h1,h0,hmm]

lemma zero_of_S {A : Mat n} (hs : S A = 0) : A = 0 := by
  funext i j
  have h1 : A i j ^ 2 ≤ ∑ k, A i k ^ 2 :=
    single_le_sum (f := fun k => A i k ^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have h2 : (∑ k, A i k ^ 2) ≤ S A :=
    single_le_sum (f := fun l => ∑ k, A l k ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm ((h1.trans h2).trans_eq hs) (sq_nonneg _))

lemma zero_of_U {u : Vec n} (hu : U u = 0) : u = 0 := by
  funext i
  have h : u i ^2 ≤ U u :=
    single_le_sum (f := fun k => u k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (h.trans_eq hu) (sq_nonneg _))

lemma canon_zero_A (ε : Vec n) : canonA ε 0 = 0 := by
  funext i j
  simp [canonA]

lemma canon_zero_U (ε : Vec n) : canonU ε 0 = 0 := by
  funext i
  simp [canonU]

lemma lin_fourth {u : Vec n} {ε : Vec n} (he : Signs ε)
    (b : ℝ) (hu : U (canonU ε b) = U u) :
    ∑ i, canonU ε b i ^4 ≤ ∑ i, u i ^4 := by
  have h := sum_variance (fun i => u i ^2) (fun i => canonU ε b i ^2) hu (b^2)
    (by intro i; simp only [canonU, mul_pow, he.sq, mul_one])
  simpa only [← pow_mul, Nat.reduceMul] using h

lemma l4_le {u : Vec n} {ε : Vec n} (hn : 8 ≤ (n:ℝ)) (he : Signs ε)
    (b : ℝ) (hu : U (canonU ε b) = U u) :
    L4 u ≤ L4 (canonU ε b) := by
  have h : 0 ≤ (2*(n:ℝ)/(n-2)) := by
    have hx : 0 < (n:ℝ)-2 := by linarith
    positivity
  unfold L4
  rw [hu]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (lin_fourth he b hu) h) _

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

def dual (A : Mat n) : Mat n := fun i j => gram A i j - (2/((n:ℝ)-4)) * A i j ^ 2

lemma dual_sum {A : Mat n} (ha : Good A) :
    s2 (dual A) = -S A - (2/((n:ℝ)-4))*S A := by
  unfold dual
  rw [s2_sub, s2_mul, s2_gram ha, s2_sq ha]

lemma dual_norm {A : Mat n} (ha : Good A) :
    sqnorm (dual A) = pcost n (H A) (D A) (W4 A) (E A) := by
  unfold dual sqnorm pcost
  calc
    _ = s2 (fun i j => gram A i j ^2 - (2*(2/((n:ℝ)-4)))*(A i j ^2 * gram A i j) +
        (2/((n:ℝ)-4))^2*A i j ^4) := by apply s2_congr; intros; ring
    _ = _ := by rw [s2_add, s2_sub, s2_mul, s2_mul, s2_gram_sq, s2_sqgram ha, s2_fourth ha]

lemma dual_pair {A : Mat n} (ha : Good A) : pairing (dual A) A = Q3 A := by
  unfold Q3 dual pairing tr3 W3
  rw [s2_simple (by simp [ha.diag]), Finset.mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

lemma dual_norm_le {A X : Mat n} (hn : 8 ≤ (n:ℝ)) (ha : Good A) (hx : Good X)
    (hg : Gaps n (H A-H X) (D A-D X) (W4 A-W4 X) (E A-E X)) :
    sqnorm (dual A) ≤ sqnorm (dual X) := by
  rw [dual_norm ha, dual_norm hx]
  have h := pcost_le hn hg
  unfold pcost at h ⊢
  linarith only [h]

lemma q4_le {A X : Mat n} (hn : 8 ≤ (n:ℝ)) (hs : S X = S A)
    (hg : Gaps n (H A-H X) (D A-D X) (W4 A-W4 X) (E A-E X)) :
    Q4 A ≤ Q4 X := by
  have hh (B : Mat n) : Q4 B = 12*S B ^2 + fcost n (H B) (D B) (W4 B) (E B) := by
    unfold Q4 fcost
    dsimp only
    ring
  rw [hh A, hh X, hs]
  apply add_le_add_right
  have h := fcost_le hn hg
  unfold fcost at h ⊢
  dsimp only at h ⊢
  linarith only [h]

lemma theta_pos {v d : ℝ} (hn : 8 ≤ v) (hd : 0 < d) :
    0 < theta v d - (2/(v-4))*(2*d/(v-1)) := by
  have hv1 : 0 < v-1 := by linarith
  have hv4 : 0 < v-4 := by linarith
  have e : theta v d - (2/(v-4))*(2*d/(v-1)) =
      d * ((v-8)^3+17*(v-8)^2+92*(v-8)+156)/((v-1)*(v-4)) := by
    unfold theta
    field_simp
    ring
  rw [e]
  have hx : 0 ≤ v-8 := by linarith
  positivity

lemma q3_le {A : Mat n} {ε : Vec n} (hn : 8 ≤ (n:ℝ)) (ha : Good A) (he : Signs ε)
    (d : ℝ) (hd : 0 ≤ d) (hx : Good (canonA ε d)) (hs : S (canonA ε d) = S A)
    (hg : Gaps n (H A-H (canonA ε d)) (D A-D (canonA ε d)) (W4 A-W4 (canonA ε d))
      (E A-E (canonA ε d))) :
    |Q3 A| ≤ Q3 (canonA ε d) := by
  rcases hd.eq_or_lt with h|h
  · subst d
    rw [canon_zero_A] at hs ⊢
    rw [zero_of_S (hs.symm.trans (by simp [S]))]
    simp [Q3, tr3, W3]
  rw [← dual_pair ha, ← dual_pair hx]
  refine support ha hx hs (by rw [dual_sum ha, dual_sum hx, hs]) (dual_norm_le hn ha hx hg)
    _ (beta n d - (2/((n:ℝ)-4))*(d^2*(1-(1/((n:ℝ)-1))^2))) (theta_pos hn h) ?_
  intro i j hij
  unfold dual
  rw [canon_gram_off hn he d hx i j hij, canon_entry_sq he d i j hij]
  ring

def outer (u : Vec n) : Mat n := fun i j => u i * u j

lemma outer_sum {u : Vec n} (hu : ∑ i, u i = 0) : s2 (outer u) = -U u := by
  unfold outer
  rw [s2_reduce]
  simp only [← Finset.mul_sum, hu, mul_zero, zero_sub, sum_neg_distrib, U, pow_two]

lemma outer_sqnorm (u : Vec n) :
    sqnorm (outer u) = U u ^2 - ∑ i, u i ^4 := by
  unfold sqnorm outer
  rw [s2_full]
  congr 1
  · simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    exact (pow_two (U u)).symm
  · apply sum_congr rfl; intros; ring

lemma outer_pair {A : Mat n} (ha : Good A) (u : Vec n) :
    pairing (outer u) A = quad A u := by
  unfold pairing outer quad
  rw [s2_simple (by simp [ha.diag])]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

lemma quad_le {A : Mat n} {u ε : Vec n} (hu : ∑ i, u i = 0) (ha : Good A)
    (he : Signs ε) (b d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu' : U (canonU ε b) = U u) (hs : S (canonA ε d) = S A)
    (hx : Good (canonA ε d)) :
    |quad A u| ≤ quad (canonA ε d) (canonU ε b) := by
  rcases hd.eq_or_lt with h|h
  · subst d
    rw [canon_zero_A] at hs ⊢
    rw [zero_of_S (hs.symm.trans (by simp [S]))]
    simp [quad]
  rcases hb.eq_or_lt with h'|h'
  · subst b
    rw [canon_zero_U] at hu' ⊢
    rw [zero_of_U (hu'.symm.trans (by simp [U]))]
    simp [quad]
  rw [← outer_pair ha, ← outer_pair hx]
  have hu0 : ∑ i, canonU ε b i = 0 := by
    simp only [canonU, ← Finset.mul_sum, he.sum, mul_zero]
  apply support ha hx hs _ _ (b^2/d) (-(b^2*(1/((n:ℝ)-1)))) (by positivity)
  · intro i j hij
    unfold outer canonU
    rw [canon_entry d i j hij, ← mul_assoc (b^2/d), div_mul_cancel₀ _ h.ne']
    ring
  · rw [outer_sum hu, outer_sum hu0, hu']
  · rw [outer_sqnorm, outer_sqnorm, hu']
    exact sub_le_sub_left (lin_fourth he b hu') _

end MOmid.Square
end

open Finset

noncomputable section
namespace MOmid.Square
variable {n : ℕ}

lemma scalar_step {c x y : ℝ} (h : |x| ≤ y) : c*x ≤ |c| * y := by
  calc
    c*x ≤ |c*x| := le_abs_self _
    _ = |c| * |x| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma fourth_base (c : ℝ) (u : Vec n) (A : Mat n) :
    fourth c u A = (c^2)^2 + 6*c^2*(r1 n * U u + 2*r2 n * S A)
      + 24*r2 n*(c*quad A u) + 32*r3 n*(c*Q3 A) + r2 n * L4 u +
      6*r3 n * L2Q2 u A + r4 n * Q4 A := by
  unfold fourth
  ring

lemma positive_weights {v : ℝ} (hn : 8 ≤ v) : 0 < r2 v ∧ 0 < r3 v ∧ 0 < r4 v := by
  have h0 : 0 < v := by linarith
  have h1 : 0 < v-1 := by linarith
  have h2 : 0 < v-2 := by linarith
  have h3 : 0 < v-3 := by linarith
  have h4 : 0 < v-4 := by linarith
  have h5 : 0 < v-5 := by linarith
  have h6 : 0 < v-6 := by linarith
  have h7 : 0 < v-7 := by linarith
  unfold r4 r3 r2 r1
  exact ⟨by positivity, by positivity, by positivity⟩

lemma compare_fourth {n : ℕ} (hn : 8 ≤ n)
    (c : ℝ) (u : Vec n) (A : Mat n) (hu : ∑ i, u i = 0) (ha : Good A)
    (ε : Vec n) (he : Signs ε) (b d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu' : U (canonU ε b) = U u) (hs' : S (canonA ε d) = S A)
    (ha' : Good (canonA ε d))
    (hM : L2Q2 u A ≤ L2Q2 (canonU ε b) (canonA ε d)) :
    fourth c u A ≤ fourth |c| (canonU ε b) (canonA ε d) := by
  have hv : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have hg := all_gaps hv ha he d ha' hs'
  obtain ⟨hr2,hr3,hr4⟩ := positive_weights hv
  have h1 := scalar_step (c:=c) (quad_le hu ha he b d hb hd hu' hs' ha')
  have h2 := scalar_step (c:=c) (q3_le hv ha he d hd ha' hs' hg)
  have h3 := l4_le hv he b hu'
  have h4 := q4_le hv hs' hg
  rw [fourth_base, fourth_base, sq_abs, hu', hs']
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h4 hr4.le)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hM (by positivity))
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h3 hr2.le)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity))

end MOmid.Square
end

open Finset
noncomputable section
namespace MOmid.Square
variable {n : ℕ}


/- Three sums of squares controlling the mixed fourth moment on the middle slice. -/
def mLin (A : Mat n) (u : Vec n) (r : ℝ) (i j : Fin n) : ℝ :=
  A i j * (u i + r * u j)

def mAct (A : Mat n) (u : Vec n) (r : ℝ) (i j : Fin n) : ℝ :=
  act A u i + r * act A u j

lemma mlin_norm {A : Mat n} (ha : Good A) (u : Vec n) {r : ℝ} (hr : r^2=1) :
    s2 (fun i j => mLin A u r i j ^ 2) = 2*C A u + 2*r*I A u := by
  have h : s2 (fun i j => u i^2*A i j^2) = C A u := by
    rw [s2_simple (fun i => by simp [ha.diag])]
    unfold C
    simp only [gram_self, mul_sum]
  have g : s2 (fun i j => u i*u j*A i j^2) = I A u := by
    rw [s2_simple (fun i => by simp [ha.diag])]
    rfl
  calc
    _ = s2 (fun i j => u i^2*A i j^2 + u j^2*A j i^2 + (2*r)*(u i*u j*A i j^2)) := by
      apply s2_congr
      intro i j _
      unfold mLin
      rw [ha.symm j i]
      linear_combination u j^2*A i j^2 * hr
    _ = _ := by
      rw [s2_add, s2_add, s2_mul, g, s2_swap0 (fun i j => u i^2*A i j^2), h]
      ring

lemma mlin_act {A : Mat n} (ha : Good A) (u : Vec n) {r : ℝ} (hr : r^2=1) :
    s2 (fun i j => mLin A u r i j * mAct A u r i j) = 2*r*B A u := by
  have h : s2 (fun i j => (u i*act A u i)*A i j) = 0 := by
    rw [s2_simple (fun i => by simp [ha.diag])]
    simp [← mul_sum, ha.row]
  have g : s2 (fun i j => (A i j*u j)*act A u i) = B A u := by
    rw [s2_simple (fun i => by simp [ha.diag])]
    simp only [← sum_mul, B, sq, act]
  calc
    _ = s2 (fun i j => (u i*act A u i)*A i j + (u j*act A u j)*A j i +
        r*((A i j*u j)*act A u i + (A j i*u i)*act A u j)) := by
      apply s2_congr
      intro i j _
      unfold mLin mAct
      rw [ha.symm j i]
      linear_combination A i j*u j*act A u j * hr
    _ = _ := by
      rw [s2_add, s2_add, s2_mul, s2_add, s2_swap0 (fun i j => (u i*act A u i)*A i j),
        s2_swap0 (fun i j => (A i j*u j)*act A u i), h, g]
      ring

lemma mact_norm {A : Mat n} (ha : Good A) (u : Vec n) {r : ℝ} (hr : r^2=1) :
    s2 (fun i j => mAct A u r i j ^ 2) = 2*((n:ℝ)-1-r)*B A u := by
  have h : s2 (fun i j => act A u i*act A u j) = -B A u := by
    rw [s2_full]
    simp only [← mul_sum, act_row ha, mul_zero, sum_const_zero, zero_sub, B, sq]
  calc
    _ = s2 (fun i j => act A u i^2 + act A u j^2 + (2*r)*(act A u i*act A u j)) := by
      apply s2_congr
      intro i j _
      unfold mAct
      linear_combination act A u j^2 * hr
    _ = _ := by
      rw [s2_add, s2_add, s2_mul, s2_swap0 (fun i _ => act A u i^2), s2_row, h]
      unfold B
      ring

def mTwo (A : Mat n) (u : Vec n) (r v : ℝ) : ℝ :=
  s2 (fun i j => (mLin A u r i j - v*mAct A u r i j)^2)

lemma mtwo_id {A : Mat n} (ha : Good A) (u : Vec n) {r : ℝ} (hr : r^2=1) (v : ℝ) :
    mTwo A u r v =
    2 * (C A u + r*I A u - 2*v*r*B A u + v^2*((n:ℝ)-1-r)*B A u) := by
  unfold mTwo
  have h (x y : ℝ) : (x - v*y)^2 = x^2 - (2*v)*(x*y) + v^2*y^2 := by ring
  simp only [h, s2_add, s2_sub, s2_mul, mlin_norm ha u hr, mlin_act ha u hr, mact_norm ha u hr]
  ring

end MOmid.Square
end

open Finset
noncomputable section
namespace MOmid.Square
variable {n : ℕ}


def mWedge (A : Mat n) (u : Vec n) (i j k : Fin n) : ℝ :=
  u i*A j k - u j*A i k

lemma mwedge_sq {A : Mat n} (ha : Good A) (u : Vec n) :
    s3 (fun i j k => mWedge A u i j k ^2) = 2*(U u * S A - C A u - B A u) := by
  have h1 : (∑ i, ∑ j, ∑ k, (u i^2 * A j k^2)) = U u * S A := by
    simp only [← mul_sum, ← sum_mul, U, S]
  have h2 : (∑ i, ∑ j, ∑ k, (u j^2 * A i k^2)) = U u * S A := by
    rw [sum_comm]; exact h1
  have h3 : (∑ i, ∑ j, ∑ k, (A k i*u i) * (A k j*u j)) = B A u := by
    calc
      _ = ∑ i, ∑ k, (A k i*u i)*act A u k := by
        refine sum_congr rfl ?_
        intro i _
        rw [sum_comm]
        simp only [← mul_sum, act]
      _ = _ := by rw [sum_comm]; simp only [← sum_mul, B, act, sq]
  have h : (∑ i, ∑ j, ∑ k, mWedge A u i j k ^2) = 2*(U u*S A - B A u) := by
    have h (i j k : Fin n) :
        mWedge A u i j k ^2 = u i^2*A j k^2 + u j^2*A i k^2 -
          2*((A k i*u i)*(A k j*u j)) := by
      unfold mWedge
      rw [ha.symm k i, ha.symm k j]
      ring
    simp only [h, sum_sub_distrib, sum_add_distrib]
    rw [h1, h2]
    simp only [← mul_sum, h3]
    ring
  have ha1 : (∑ i, ∑ j, mWedge A u i j i ^ 2) = C A u := by
    unfold C
    refine sum_congr rfl ?_
    intro i _
    rw [gram_self, mul_sum]
    refine sum_congr rfl ?_
    intro j _
    simp only [mWedge, ha.diag, ha.symm j i]
    ring
  have ha2 : (∑ i, ∑ j, mWedge A u i j j ^ 2) = C A u := by
    unfold C
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    rw [gram_self, mul_sum]
    refine sum_congr rfl ?_
    intro j _
    simp only [mWedge, ha.diag, ha.symm j i]
    ring
  rw [s3_reduce, s2_simple (fun i => by simp [mWedge])]
  simp only [sum_sub_distrib, h, ha1, ha2]
  ring

lemma mwedge_act {A : Mat n} (ha : Good A) (u : Vec n) :
    s3 (fun i j k => mWedge A u i j k * mAct A u (-1) i j) = 2*B A u := by
  rw [s3_reduce]
  calc
    _ = (-1)*s2 (fun i j => mLin A u (-1) i j * mAct A u (-1) i j) := by
      rw [← s2_mul]
      apply s2_congr
      intro i j _
      simp only [mWedge, mLin, ← sum_mul, sum_sub_distrib, ← mul_sum, ha.row, ha.diag]
      rw [ha.symm j i]
      ring
    _ = _ := by rw [mlin_act ha u (by norm_num : (-1:ℝ)^2=1)]; ring

lemma mact_three {A : Mat n} (ha : Good A) (u : Vec n) :
    s3 (fun i j _ => mAct A u (-1) i j^2) = 2*n*((n:ℝ)-2)*B A u := by
  rw [s3_reduce]
  calc
    _ = ((n:ℝ)-2)*s2 (fun i j => mAct A u (-1) i j^2) := by
      rw [← s2_mul]
      apply s2_congr
      intro i j _
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = _ := by rw [mact_norm ha u (by norm_num : (-1:ℝ)^2=1)]; ring

def mThree (A : Mat n) (u : Vec n) (v : ℝ) : ℝ :=
  s3 (fun i j k => (mWedge A u i j k - v * mAct A u (-1) i j)^2)

lemma mthree_id {A : Mat n} (ha : Good A) (u : Vec n) (v : ℝ) :
    mThree A u v =
    2 * (U u * S A - C A u - B A u - 2*v*B A u + v^2*n*((n:ℝ)-2)*B A u) := by
  unfold mThree
  have h (x y : ℝ) : (x - v*y)^2 = x^2 - (2*v)*(x*y) + v^2*y^2 := by ring
  simp only [h, s3_add, s3_sub, s3_mul, mwedge_sq ha u, mwedge_act ha u, mact_three ha u]
  ring

end MOmid.Square
end

open Finset
noncomputable section
namespace MOmid.Square
variable {n : ℕ}


lemma mTwo_ray {ε : Vec n} (he : Signs ε) (b d r v : ℝ) (hr : r^2=1)
    (hv : d*(r+1/((n:ℝ)-1))=v*phi n d) :
    mTwo (canonA ε d) (canonU ε b) r v = 0 := by
  have heq (i j : Fin n) :
      ε i*ε j*(ε i + r*ε j) = r*(ε i+r*ε j) := by
    linear_combination ε j * he.sq i + r*ε i * he.sq j - ε j * hr
  unfold mTwo
  calc
    _ = s2 (n:=n) (fun _ _ => 0) := by
      apply s2_congr
      intro i j hij
      have h : mLin (canonA ε d) (canonU ε b) r i j =
          v * mAct (canonA ε d) (canonU ε b) r i j := by
        unfold mLin mAct
        rw [canon_entry d i j hij, canon_act he d b, canon_act he d b]
        unfold canonU
        linear_combination d*b * heq i j + b*(ε i+r*ε j) * hv
      rw [h, sub_self]
      norm_num
    _ = _ := by simp [s2]

lemma mThree_ray (hn : 8 ≤ (n:ℝ)) {ε : Vec n} (he : Signs ε) (b d : ℝ) :
    mThree (canonA ε d) (canonU ε b) (1/((n:ℝ)*(n-2))) = 0 := by
  have h0 : (n:ℝ) ≠ 0 := by linarith
  have h1 : (n:ℝ)-1 ≠ 0 := by linarith
  have h2 : (n:ℝ)-2 ≠ 0 := by linarith
  unfold mThree
  calc
    _ = s3 (n:=n) (fun _ _ _ => 0) := by
      apply s3_congr
      rintro i j k ⟨_, hik, hjk⟩
      have h : mWedge (canonA ε d) (canonU ε b) i j k =
          (1/((n:ℝ)*(n-2))) * mAct (canonA ε d) (canonU ε b) (-1) i j := by
        unfold mWedge mAct
        rw [canon_entry d j k hjk, canon_entry d i k hik, canon_act he d b, canon_act he d b]
        unfold canonU phi
        field_simp
        ring
      rw [h, sub_self]
      norm_num
    _ = _ := by simp [s3]

def mixCoeff (x : ℝ) : ℝ := (x-2)/(x-1) - ((x-2)/(x-4))/x - (2/(x-4))/(x*(x-1))

lemma mixCoeff_pos {x : ℝ} (hx : 8 ≤ x) : 0 < mixCoeff x := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x-1 := by linarith
  have h4 : 0 < x-4 := by linarith
  have he : mixCoeff x = ((x-2)*(x*(x-5)+1)-2)/(x*(x-1)*(x-4)) := by
    unfold mixCoeff
    field_simp
    ring
  rw [he]
  apply div_pos _ (by positivity)
  have hz := mul_nonneg h0.le (show 0 ≤ x-5 by linarith)
  have hm := mul_nonneg (show 0 ≤ x-2 by linarith) hz
  linarith

def mxP (x : ℝ) : ℝ := (x-2)/(x-4)
def mxQ (x : ℝ) : ℝ := 2/(x-4)

lemma mixScalar {x : ℝ} (hx : 8 ≤ x) (b c i s : ℝ) :
    b - mxP x*c - mxQ x*i +
    (mxP x+mxQ x+mixCoeff x)/2 * (c+i - b/(x-2)) +
    (mxP x-mxQ x+mixCoeff x)/2 * (c-i - b/x) +
    mixCoeff x*(s-c-(1+1/(x*(x-2)))*b) = mixCoeff x*s := by
  have h0 : x ≠ 0 := by linarith
  have h1 : x-1 ≠ 0 := by linarith
  have h2 : x-2 ≠ 0 := by linarith
  have h4 : x-4 ≠ 0 := by linarith
  unfold mxP mxQ mixCoeff
  field_simp
  ring

end MOmid.Square
end

open Finset
noncomputable section
namespace MOmid.Square
variable {n : ℕ}


def mixGap (u : Vec n) (A : Mat n) : ℝ :=
    (mxP n + mxQ n + mixCoeff n)/4 * mTwo A u 1 (1/((n:ℝ)-2)) +
    (mxP n - mxQ n + mixCoeff n)/4 * mTwo A u (-1) (-1/(n:ℝ)) +
    mixCoeff n/2 * mThree A u (1/((n:ℝ)*(n-2)))

lemma mixGap_nonneg (hn : 8 ≤ (n:ℝ)) (u : Vec n) (A : Mat n) : 0 ≤ mixGap u A := by
  have hp : 0 < mxP n := div_pos (by linarith) (by linarith)
  have hq : 0 < mxQ n := div_pos (by norm_num) (by linarith)
  have hm := mixCoeff_pos hn
  have hd : 0 < mxP n - mxQ n := by
    unfold mxP mxQ
    rw [← sub_div]
    apply div_pos <;> linarith
  have h2 (r v : ℝ) : 0 ≤ mTwo A u r v := s2_nonneg (fun _ _ _ => sq_nonneg _)
  have h3 (v : ℝ) : 0 ≤ mThree A u v := s3_nonneg (fun _ _ _ _ => sq_nonneg _)
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (h2 _ _))
    (mul_nonneg (by positivity) (h2 _ _))) (mul_nonneg (by positivity) (h3 _))

lemma mixGap_ray (hn : 8 ≤ (n:ℝ)) {ε : Vec n} (he : Signs ε) (b d : ℝ) :
    mixGap (canonU ε b) (canonA ε d) = 0 := by
  have h0 : (n:ℝ) ≠ 0 := by linarith
  have h1 : (n:ℝ)-1 ≠ 0 := by linarith
  have h2 : (n:ℝ)-2 ≠ 0 := by linarith
  have hp : d*(1+1/((n:ℝ)-1)) = 1/((n:ℝ)-2)*phi n d := by
    unfold phi
    field_simp
    ring
  have hm : d*(-1+1/((n:ℝ)-1)) = (-1/(n:ℝ))*phi n d := by
    unfold phi
    field_simp
    ring
  unfold mixGap
  rw [mTwo_ray he b d _ _ (by norm_num) hp, mTwo_ray he b d _ _ (by norm_num) hm,
    mThree_ray hn he b d]
  ring

lemma mixGap_id (hn : 8 ≤ (n:ℝ)) (u : Vec n) {A : Mat n} (ha : Good A) :
    L2Q2 u A + 8*mixGap u A = 2*U u*S A + 8*(mixCoeff n*(U u*S A)) := by
  have h0 : (n:ℝ) ≠ 0 := by linarith
  have h2 : (n:ℝ)-2 ≠ 0 := by linarith
  have hp : mTwo A u 1 (1/((n:ℝ)-2)) = 2*(C A u + I A u - B A u/((n:ℝ)-2)) := by
    rw [mtwo_id ha u (by norm_num : (1:ℝ)^2=1)]
    field_simp
    ring
  have hm : mTwo A u (-1) (-1/(n:ℝ)) = 2*(C A u - I A u - B A u/(n:ℝ)) := by
    rw [mtwo_id ha u (by norm_num : (-1:ℝ)^2=1)]
    field_simp
    ring
  have ht : mThree A u (1/((n:ℝ)*(n-2))) =
      2*(U u*S A - C A u - (1+1/((n:ℝ)*(n-2)))*B A u) := by
    rw [mthree_id ha]
    field_simp
    ring
  have h := mixScalar hn (B A u) (C A u) (I A u) (U u*S A)
  unfold mixGap L2Q2
  rw [hp, hm, ht]
  unfold mxP mxQ at h ⊢
  linear_combination 8*h

theorem mixed_le {n : ℕ} (hn : 8 ≤ (n:ℝ)) (u : Vec n) (A : Mat n)
    (_hu : ∑ i, u i = 0) (ha : Good A) (ε : Vec n) (he : Signs ε)
    (b d : ℝ) (hu' : U (canonU ε b) = U u) (hs' : S (canonA ε d) = S A)
    (ha' : Good (canonA ε d)) : L2Q2 u A ≤ L2Q2 (canonU ε b) (canonA ε d) := by
  have h1 := mixGap_id hn u ha
  have h2 := mixGap_id hn (canonU ε b) ha'
  rw [hu', hs', mixGap_ray hn he b d] at h2
  linarith [mixGap_nonneg hn u A]


end MOmid.Square
end

open Finset

namespace MOmid

/-- Simultaneous fourth-moment comparison for the canonical balanced signs. -/
theorem fourth_le_canonical {n : ℕ} (hn : 8 ≤ n)
    (c : ℝ) (u : Vec n) (A : Mat n) (hu : ∑ i, u i = 0) (ha : Good A)
    (ε : Vec n) (he : Signs ε) (b d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu' : U (canonU ε b) = U u) (hs' : S (canonA ε d) = S A)
    (ha' : Good (canonA ε d)) :
    fourth c u A ≤ fourth |c| (canonU ε b) (canonA ε d) :=
  Square.compare_fourth hn c u A hu ha ε he b d hb hd hu' hs' ha'
    (Square.mixed_le (by exact_mod_cast hn) u A hu ha ε he b d hu' hs' ha')

end MOmid

open Finset
open OMA.S_mo_506044
noncomputable section
namespace MOmid
namespace MiddleFit
variable {n k : ℕ}

/-- Double-count an unordered pair by its two possible first vertices. -/
lemma ordered_pairs (W : Finset (Fin n)) (B : Mat n) (w : Finset (Fin n) → ℝ)
    (hd : ∀ i, B i i = 0) (he : ∀ i j, i ≠ j → B i j = w {i,j}) :
    ∑ i ∈ W, ∑ j ∈ W, B i j = 2 * ∑ e ∈ W.powersetCard 2, w e := by
  classical
  induction W using Finset.induction_on with
  | empty =>
      have h : powersetCard 2 (∅ : Finset (Fin n)) = ∅ := by simp
      rw [h]; simp
  | @insert x W hx ih =>
      have hdis : Disjoint (W.powersetCard 2) ((W.powersetCard 1).image (insert x)) := by
        rw [disjoint_left]
        intro e he' him
        obtain ⟨e', _, rfl⟩ := mem_image.mp him
        exact hx ((mem_powersetCard.mp he').1 (mem_insert_self _ _))
      have hinj : Set.InjOn (insert x) (↑(W.powersetCard 1) : Set (Finset (Fin n))) := by
        intro e he' f hf' h
        have he0 : x ∉ e := fun h' => hx ((mem_powersetCard.mp he').1 h')
        have hf0 : x ∉ f := fun h' => hx ((mem_powersetCard.mp hf').1 h')
        simpa [he0,hf0] using congrArg (fun s : Finset (Fin n) => s.erase x) h
      have row : ∑ j ∈ W, B x j = ∑ j ∈ W, w {x,j} := by
        refine sum_congr rfl fun j hj => he x j ?_
        exact fun e => hx (e.symm ▸ hj)
      have col : ∑ i ∈ W, B i x = ∑ i ∈ W, w {x,i} := by
        refine sum_congr rfl fun i hi => ?_
        rw [he i x (by rintro rfl; contradiction), pair_comm]
      rw [powersetCard_succ_insert hx 1, sum_union hdis, sum_image hinj, powersetCard_one, sum_map]
      simp only [Function.Embedding.coeFn_mk, sum_insert hx, hd, zero_add, sum_add_distrib]
      rw [row, col, ih]
      ring

lemma bit_mul (W : Finset (Fin n)) (u : Vec n) :
    (∑ i, u i * bit W i) = 2 * ∑ i ∈ W, u i - ∑ i, u i := by
  calc
    _ = ∑ i, (2 * (if i ∈ W then u i else 0) - u i) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ W
      · simp [bit,hi]; ring
      · simp [bit,hi]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]

lemma bit_two (W : Finset (Fin n)) (A : Mat n) (ha : Good A) :
    quad A (bit W) = 4 * ∑ i ∈ W, ∑ j ∈ W, A i j := by
  unfold quad
  calc
    _ = ∑ i, (2 * ∑ j ∈ W, A i j) * bit W i := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sub_zero (2 * ∑ j ∈ W, A i j), ← ha.row i, ← bit_mul W (A i), sum_mul]
      refine sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      rw [bit_mul W (fun i => 2 * ∑ j ∈ W, A i j), ← mul_sum, ← mul_sum,
          sum_comm (s := univ) (t := W)]
      have h (j : Fin n) : ∑ i, A i j = 0 := by
        rw [← ha.row j]
        exact sum_congr rfl fun i _ => ha.symm i j
      simp only [h, sum_const_zero, mul_zero, sub_zero]
      ring

def edgeModel (A : Mat n) (t : Vec n) : Mat n :=
  fun i j => if i=j then 0 else 8 * A i j + t i + t j

lemma model_sum (W : Finset (Fin n)) (A : Mat n) (ha : Good A) (t : Vec n) :
    ∑ i ∈ W, ∑ j ∈ W, edgeModel A t i j =
      8 * (∑ i ∈ W, ∑ j ∈ W, A i j) + 2 * ((W.card:ℝ)-1) * (∑ i ∈ W, t i) := by
  have e : ∀ i j, edgeModel A t i j =
      (8 * A i j + t i + t j) - (if i = j then 2 * t i else 0) := by
    intro i j
    by_cases h : i=j
    · subst j; simp [edgeModel,ha.diag]; ring
    · simp [edgeModel,h]
  have g (i : Fin n) (hi : i ∈ W) :
      ∑ j ∈ W, edgeModel A t i j =
      8 * (∑ j ∈ W, A i j) + (W.card:ℝ) * t i + (∑ j ∈ W, t j) - 2*t i := by
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [sum_ite_eq W i (fun _ => 2*t i), if_pos hi]
  rw [sum_congr rfl g]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

end MiddleFit
end MOmid
end

open Finset
open OMA.S_mo_506044
noncomputable section
namespace MOmid
namespace MiddleFit
variable {n k : ℕ}

/-- A row-zero pair kernel plus a vertex potential gives a function on the slice. -/
lemma representation (hk : 0 < k) (w : Finset (Fin n) → ℝ) (c : ℝ)
    (u t : Vec n) (A : Mat n) (ha : Good A) (hu : ∑ i, u i = 0)
    (hu' : ∀ i, 2 * u i = ((k:ℝ)-1) * t i - c / k)
    (he : ∀ i j, i ≠ j → w {i,j} = 8 * A i j + t i + t j)
    (W : Finset (Fin n)) (hw : W.card = k) :
    ∑ e ∈ W.powersetCard 2, w e = form c u A W := by
  have hpair := ordered_pairs W (edgeModel A t) w (by intro i; simp [edgeModel])
    (by intro i j hij; simp [edgeModel, hij, he i j hij])
  rw [model_sum W A ha t, hw] at hpair
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have hlin := Finset.sum_congr (s₁ := W) rfl (fun i _ => hu' i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, hw, nsmul_eq_mul,
      mul_div_cancel₀ _ hk'] at hlin
  unfold form lin
  rw [bit_mul, hu, bit_two W A ha]
  linarith

lemma split_row (hn : 8 ≤ n) (B : Mat n) :
    ∃ t : Vec n, ∀ i, ∑ j, B i j = ((n:ℝ) - 2) * t i + (∑ j, t j) := by
  let a : Vec n := fun i => ∑ j, B i j
  let total : ℝ := (∑ i, a i) / (2 * (n:ℝ) - 2)
  let t : Vec n := fun i => (a i - total) / ((n:ℝ) - 2)
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 2 * (n:ℝ) - 2 ≠ 0 := by linarith
  have hn2 : (n:ℝ) - 2 ≠ 0 := by linarith
  have hT : ∑ i, a i = total * (2 * (n:ℝ) - 2) := (div_mul_cancel₀ _ hn1).symm
  have ht : ∑ i, t i = total := by
    unfold t
    rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        hT, div_eq_iff hn2]
    ring
  refine ⟨t, fun i => ?_⟩
  rw [ht]
  change a i = ((n:ℝ) - 2) * ((a i - total) / _) + total
  rw [mul_div_cancel₀ _ hn2, sub_add_cancel]

lemma centered_part (hn : 8 ≤ n) (w : Finset (Fin n) → ℝ) :
    ∃ (A : Mat n) (t : Vec n), Good A ∧
      ∀ i j, i ≠ j → w {i,j} = 8 * A i j + t i + t j := by
  let B : Mat n := fun i j => if i=j then 0 else w {i,j}
  have hb : ∀ i j, B i j = B j i := by
    intro i j
    by_cases hij : i = j
    · subst j; rfl
    simp [B,hij,Ne.symm hij,pair_comm i j]
  obtain ⟨t,ht⟩ := split_row hn B
  let A : Mat n := fun i j =>
    (B i j - t i - t j + (if i=j then 2*t i else 0)) / 8
  refine ⟨A,t,⟨?_,?_,?_⟩,?_⟩
  · intro i j
    by_cases hij : i=j
    · subst j; rfl
    simp only [A,if_neg hij, if_neg (Ne.symm hij), hb i j]
    ring
  · intro i
    simp [A,B]
    ring
  · intro i
    unfold A
    rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ht,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_ite_eq univ i (fun _ => 2*t i), if_pos (mem_univ i)]
    ring
  · intro i j hij
    simp [A,B,hij]
    ring

theorem decompose (hn : 8 ≤ n) (hk : 0 < k) (w : Finset (Fin n) → ℝ) :
    ∃ (c : ℝ) (u : Vec n) (A : Mat n), (∑ i, u i = 0) ∧ Good A ∧
      ∀ W : Finset (Fin n), W.card = k →
        (∑ e ∈ W.powersetCard 2, w e) = form c u A W := by
  obtain ⟨A,t,ha,he⟩ := centered_part hn w
  let z : ℝ := (∑ i, t i) / (n:ℝ)
  let c := ((k:ℝ)-1) * z * k
  let u : Vec n := fun i => ((k:ℝ) - 1) * (t i - z) / 2
  have hn' : (n:ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have hu : ∑ i, u i = 0 := by
    simp only [u, ← sum_div, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [show (n:ℝ)*z = ∑ i, t i from mul_div_cancel₀ _ hn', sub_self, mul_zero, zero_div]
  refine ⟨c,u,A,hu,ha,representation hk w c u t A ha hu ?_ he⟩
  intro i
  have hk' : (k:ℝ) ≠ 0 := by positivity
  unfold c u
  rw [mul_div_cancel_right₀ _ hk']
  ring

end MiddleFit
end MOmid
end

open Finset
open OMA.S_mo_506044
noncomputable section
namespace MOmid
namespace MiddleFit
variable {n k : ℕ}

lemma balanced_set (hkn : 2*k = n) :
    ∃ B : Finset (Fin n), B.card = k ∧ Signs (bit B) := by
  have hh : k ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq hh
  refine ⟨B,hB,⟨?_,?_⟩⟩
  · intro i; unfold bit; split <;> norm_num
  · have e := bit_mul B (fun _ => 1)
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, hB, card_univ, Fintype.card_fin] at e
    rw [e, sub_eq_zero]
    exact_mod_cast hkn

lemma good_canon (hn : 8 ≤ n) (ε : Vec n) (he : Signs ε) (d : ℝ) : Good (canonA ε d) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    by_cases h : i=j
    · subst j; rfl
    simp [canonA,h,Ne.symm h,mul_comm (ε i)]
  · intro i; simp [canonA]
  · intro i
    have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
    have hn1 : (n:ℝ)-1 ≠ 0 := by linarith
    let z : ℝ := 1 / ((n:ℝ)-1)
    have h (j : Fin n) : canonA ε d i j =
        d * (ε i * ε j + z) - (if i=j then d * (1 + z) else 0) := by
      by_cases e : i=j
      · subst j; simp [canonA, ← pow_two, he.sq]
      · simp [canonA,e,z]
    simp only [h, sum_sub_distrib, ← mul_sum, sum_add_distrib, he.sum, mul_zero,
      zero_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_ite_eq univ i (fun _ => d * (1+z)), if_pos (mem_univ i)]
    have e : ((n:ℝ)-1)*z = 1 := mul_div_cancel₀ _ hn1
    rw [show (n:ℝ)*z = 1+z by linarith, sub_self]

lemma linear_size (ε : Vec n) (he : Signs ε) (b : ℝ) :
    U (canonU ε b) = b^2 * n := by
  simp [U,canonU,mul_pow,he.sq,mul_comm]

lemma quadratic_size (ε : Vec n) (d : ℝ) :
    S (canonA ε d) = d^2 * S (canonA ε 1) := by
  unfold S
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [canonA, h, mul_pow]

lemma sizes (hn : 8 ≤ n) (B : Finset (Fin n)) (hB : 1 < B.card)
    (he : Signs (bit B)) (u : Vec n) (A : Mat n) :
    ∃ b d : ℝ, 0 ≤ b ∧ 0 ≤ d ∧
      U (canonU (bit B) b) = U u ∧ S (canonA (bit B) d) = S A := by
  have uu : 0 ≤ U u := sum_nonneg fun i _ => sq_nonneg (u i)
  have aa : 0 ≤ S A := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg (A i j)
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hp' : 0 < (n:ℝ) := by linarith
  have pos : 0 < S (canonA (bit B) 1) := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hB
    refine sum_pos' (fun t _ => sum_nonneg fun v _ => sq_nonneg _)
      ⟨i,mem_univ i, sum_pos' (fun t _ => sq_nonneg _) ⟨j,mem_univ j,?_⟩⟩
    simp [canonA,bit,hi,hj,hij]
    positivity
  refine ⟨Real.sqrt (U u / n), Real.sqrt (S A / S (canonA (bit B) 1)),
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [linear_size _ he, Real.sq_sqrt (div_nonneg uu hp'.le), div_mul_cancel₀ _ hp'.ne']
  · rw [quadratic_size, Real.sq_sqrt (div_nonneg aa pos.le), div_mul_cancel₀ _ pos.ne']

end MiddleFit
end MOmid
end

open Finset
open OMA.S_mo_506044
noncomputable section
namespace MOmid
namespace MiddleFit
variable {n k : ℕ}

def fitWeight (n k : ℕ) (c b d : ℝ) :=
  8 * (d * (1 + 1 / ((n:ℝ)-1))) + 2 * ((2*b + c / k) / ((k:ℝ)-1))

lemma positive_fit (hn : 8 ≤ n) (hk : 4 ≤ k) (c b d : ℝ) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (ε : Vec n)
    (hE : (n.choose k : ℝ) * energy c (canonU ε b) (canonA ε d) = 1) :
    0 < fitWeight n k c b d := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hp' : 0 < (k:ℝ)-1 := by linarith
  have hp'' : 0 < (k:ℝ) := by linarith
  unfold fitWeight
  rcases lt_or_eq_of_le hd with h | h
  · positivity
  rcases lt_or_eq_of_le hb with j | j
  · positivity
  rcases lt_or_eq_of_le hc with t | t
  · positivity
  rw [← t, ← j, ← h] at hE
  simp [energy,canonU,canonA,U,S] at hE

lemma realize (hk : 4 ≤ k) (B : Finset (Fin n)) (he : Signs (bit B))
    (c b d : ℝ) (ha : Good (canonA (bit B) d)) (hp : 0 < fitWeight n k c b d) :
    ∃ α β : ℝ, ∀ W : Finset (Fin n), W.card = k →
      form c (canonU (bit B) b) (canonA (bit B) d) W =
        fitWeight n k c b d * ∑ e ∈ W.powersetCard 2, twoClass B α β e := by
  let z : ℝ := 1 / ((n:ℝ)-1)
  let up := (2*b + c / k) / ((k:ℝ)-1)
  let down := (2*(-b) + c / k) / ((k:ℝ)-1)
  let inside := fitWeight n k c b d
  let across := 8 * (d * (-1 + z)) + up + down
  let outside := 8 * (d * (1 + z)) + 2 * down
  let w := fun e => inside * twoClass B (across / inside) (outside / inside) e
  let u := canonU (bit B) b
  let t : Vec n := fun i => (2 * u i + c / k) / ((k:ℝ)-1)
  have hu : ∑ i, u i = 0 := by
    unfold u canonU
    rw [← mul_sum, he.sum, mul_zero]
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hu' (i : Fin n) : 2 * u i = ((k:ℝ)-1) * t i - c / k := by
    unfold t
    rw [mul_div_cancel₀ _ (show (k:ℝ)-1 ≠ 0 by linarith), add_sub_cancel_right]
  have hcross : inside * (across / inside) = across := mul_div_cancel₀ _ hp.ne'
  have hout : inside * (outside / inside) = outside := mul_div_cancel₀ _ hp.ne'
  have hweight (i j : Fin n) (hij : i ≠ j) :
      w {i,j} = 8 * canonA (bit B) d i j + t i + t j := by
    by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;>
      simp [w,t,u,twoClass,insert_subset_iff,singleton_subset_iff,hi,hj,canonU,canonA,bit,hij,disjoint_insert_left,
        disjoint_singleton_left,hcross,hout] <;>
      simp only [across,outside,inside,up,down,z,fitWeight] <;> ring
  refine ⟨across / inside, outside / inside, fun W hW => ?_⟩
  rw [← representation (show 0 < k by omega) w c u t _ ha hu hu' hweight W hW, mul_sum]

end MiddleFit
end MOmid
end

open Finset
open OMA.S_mo_506044
noncomputable section
namespace MOmid
namespace MiddleFit
variable {n k : ℕ}

lemma scaled_moment (w : Finset (Fin n) → ℝ) (f : Finset (Fin n) → ℝ)
    (t : ℝ) (p : ℕ)
    (h : ∀ W : Finset (Fin n), W.card = k → f W = t * ∑ e ∈ W.powersetCard 2, w e) :
    ∑ W ∈ (univ : Finset (Fin n)).powersetCard k, f W ^ p = t^p * moment k p w := by
  unfold moment
  rw [mul_sum]
  refine sum_congr rfl fun W hW => ?_
  rw [h W (mem_powersetCard.mp hW).2, mul_pow]

lemma normalize_ratio (t X Y R : ℝ) (hX : t^2 * X = 1) (hY : R ≤ t^4 * Y) :
    0 < X ∧ R ≤ Y / X^2 := by
  have hp : 0 < X := pos_of_mul_pos_right (show 0 < t^2*X by rw [hX]; norm_num) (sq_nonneg t)
  refine ⟨hp,(le_div_iff₀ (sq_pos_of_pos hp)).mpr ?_⟩
  calc
    _ ≤ (t^4*Y)*X^2 := mul_le_mul_of_nonneg_right hY (sq_nonneg _)
    _ = (t^2*X)^2*Y := by ring
    _ = _ := by rw [hX]; ring

theorem finish_middle
    (mom : ∀ {v j : ℕ}, 8 ≤ v → 2*j = v →
      ∀ (c : ℝ) (u : Vec v) (A : Mat v), (∑ i, u i = 0) → Good A →
        (∑ W ∈ (univ : Finset (Fin v)).powersetCard j, form c u A W ^ 2) =
          (v.choose j : ℝ) * energy c u A ∧
        (∑ W ∈ (univ : Finset (Fin v)).powersetCard j, form c u A W ^ 4) =
          (v.choose j : ℝ) * fourth c u A)
    (best : ∀ {v : ℕ}, 8 ≤ v →
      ∀ (c : ℝ) (u : Vec v) (A : Mat v), (∑ i, u i = 0) → Good A →
      ∀ (ε : Vec v), Signs ε → ∀ b d : ℝ, 0 ≤ b → 0 ≤ d →
        U (canonU ε b) = U u → S (canonA ε d) = S A → Good (canonA ε d) →
        fourth c u A ≤ fourth |c| (canonU ε b) (canonA ε d)) :
    ∀ v k : ℕ, 8 ≤ v → 2*k = v →
  ∀ w : Finset (Fin v) → ℝ, moment k 2 w = 1 →
    ∃ (A : Finset (Fin v)) (α β : ℝ), A.card = k ∧ 0 < moment k 2 (twoClass A α β) ∧
      moment k 4 w ≤ moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2 := by
  intro v j hn hk w hw
  have hj : 4 ≤ j := by omega
  obtain ⟨c,u,A,hu,ha,hrep⟩ := decompose hn (show 0 < j by omega) w
  obtain ⟨B,hB,he⟩ := balanced_set hk
  obtain ⟨b,d,hb,hd,hU,hS⟩ := sizes hn B (by omega) he u A
  have hcan := good_canon hn _ he d
  have hul : ∑ i, canonU (bit B) b i = 0 := by
    unfold canonU; rw [← mul_sum, he.sum, mul_zero]
  obtain ⟨m2,m4⟩ := mom hn hk c u A hu ha
  have same (p : ℕ) : moment j p w =
      ∑ W ∈ (univ : Finset (Fin v)).powersetCard j, form c u A W ^ p := by
    unfold moment
    refine sum_congr rfl fun W hW => ?_
    rw [hrep W (mem_powersetCard.mp hW).2]
  have hE : (v.choose j : ℝ) * energy |c| (canonU (bit B) b) (canonA (bit B) d) = 1 := by
    rw [same, m2] at hw
    simpa only [energy, sq_abs, hU, hS] using hw
  have hp := positive_fit hn hj |c| b d (abs_nonneg c) hb hd _ hE
  obtain ⟨α,β,hreal⟩ := realize hj B he |c| b d hcan hp
  obtain ⟨r2',r4'⟩ := mom hn hk |c| _ _ hul hcan
  let Wt := twoClass B α β
  let t := fitWeight v j |c| b d
  let f := form |c| (canonU (bit B) b) (canonA (bit B) d)
  have h2 : t^2 * moment j 2 Wt = 1 := by
    rw [← scaled_moment Wt f t 2 hreal, r2', hE]
  have h4 : moment j 4 w ≤ t^4 * moment j 4 Wt := by
    rw [same, m4, ← scaled_moment Wt f t 4 hreal, r4']
    exact mul_le_mul_of_nonneg_left (best hn c u A hu ha _ he b d hb hd hU hS hcan) (by positivity)
  exact ⟨B,α,β,hB,normalize_ratio t _ _ _ h2 h4⟩

end MiddleFit
end MOmid
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60b3a7d7fe81ee6ea6829c233d0fe51953541fbb/proofs/mo-506044.R1.H2.lean#L218-L634
-- Credit: @LocalSymmetry for the sharp six-vertex bound and equality witness.
open OMA.S_mo_506044
open Finset
namespace GnomonSix

def Balanced (q : Fin 10 → ℝ) : Prop :=
  ∀ j, ∃ f : Fin 10 → ℝ, f j = 3 ∧ (∀ i, i ≠ j → f i ^ 2 = 1) ∧
     ∑ i, f i * q i = 6 * q j

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pivot {q : Fin 10 → ℝ} (hq : Balanced q) (j : Fin 10) :
    ∃ w : Fin 10 → ℝ, w j = q j ∧ (∀ i, i ≠ j → w i ^ 2 = (q j)^2 / 9) ∧
    (∑ i, w i ^ 4) = 10/9 * ((q j)^2)^2 ∧
    (∑ i, w i ^ 3 * (q i - w i)) = 0 ∧
    (∑ i, (q i - w i)^2) = (∑ i, q i^2) - 2 * (q j)^2 := by
  obtain ⟨f,hj,hf,he⟩ := hq j
  let w : Fin 10 → ℝ := fun i => f i * (q j / 3)
  have wj : w j = q j := by dsimp [w]; rw [hj]; ring
  have wi : ∀ i, i ≠ j → (w i)^2 = (q j)^2/9 := by
    intro i hi
    dsimp [w]
    rw [mul_pow, hf i hi]
    ring
  have wq : ∑ i, w i * q i = 2 * (q j)^2 := by
    calc
      _ = (q j / 3) * ∑ i, f i * q i := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; dsimp [w]; ring
      _ = _ := by rw [he]; ring
  have w2 : ∑ i, w i ^ 2 = 2 * (q j)^2 := by
    calc
      _ = ∑ i : Fin 10, ((q j)^2 / 9 + if i = j then 8 * (q j)^2 / 9 else 0) := by
        apply sum_congr rfl; intro i _
        by_cases h : i = j
        · subst i; rw [wj, if_pos rfl]; ring
        · rw [wi i h, if_neg h, add_zero]
      _ = _ := by rw [sum_add_distrib]; simp; ring
  refine ⟨w,wj,wi,?_,?_,?_⟩
  · calc
      _ = ∑ i : Fin 10, (((q j)^2)^2 / 81 + if i = j then 80 * ((q j)^2)^2 / 81 else 0) := by
        apply sum_congr rfl; intro i _
        by_cases h : i = j
        · subst i; rw [wj, if_pos rfl]; ring
        · rw [if_neg h, add_zero, show w i ^ 4 = (w i ^ 2)^2 by ring, wi i h]; ring
      _ = _ := by rw [sum_add_distrib]; simp; ring
  · calc
      _ = (q j ^ 2 / 9) * ∑ i, (w i * q i - w i ^ 2) := by
        rw [mul_sum]; apply sum_congr rfl; intro i _
        by_cases h : i = j
        · subst i; rw [wj]; ring
        · rw [← wi i h]; ring
      _ = _ := by rw [sum_sub_distrib,wq,w2,sub_self,mul_zero]
  · calc
      _ = ∑ i, (q i ^ 2 - 2 * (w i * q i) + w i ^ 2) := by
        apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,wq,w2]; ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem small {q : Fin 10 → ℝ} (hq : Balanced q) (i : Fin 10) :
    2 * q i ^ 2 ≤ ∑ k, q k ^ 2 := by
  obtain ⟨w,_,_,_,_,h⟩ := pivot hq i
  apply sub_nonneg.mp
  rw [← h]
  exact sum_nonneg fun j _ => sq_nonneg (q j - w j)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem quartic (a b Q : ℝ) (ha : 2*a^2 ≤ Q) (hb : 2*b^2 ≤ Q) :
    a^4 ≤ b^4 + 4*(b^3*(a-b)) + 3*Q*(a-b)^2 := by
  have h : a^2+2*a*b+3*b^2 ≤ 3*Q := by nlinarith [sq_nonneg (a-b)]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (a-b))]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem fourth {q : Fin 10 → ℝ} (hq : Balanced q) (j : Fin 10) :
    ∑ i, (q i)^4 ≤ 5/18 * (∑ i, (q i)^2)^2 + 3*(∑ i, (q i)^2) *
         ((∑ i, (q i)^2) - 2 * (q j)^2) := by
  obtain ⟨w,hj,hi,h4,h3,h2⟩ := pivot hq j
  let Q := ∑ i, (q i)^2
  have x := small hq j
  have wle : ∀ i, 2 * (w i)^2 ≤ Q := by
    intro i
    by_cases h : i = j
    · rw [h,hj]; exact x
    · rw [hi i h]; dsimp [Q]; linarith [sq_nonneg (q j)]
  have h := sum_le_sum (s := (univ : Finset (Fin 10))) (fun i _ =>
    quartic (q i) (w i) Q (small hq i) (wle i))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,h4,h3,h2] at h
  have hs : 0 ≤ Q + 2 * (q j)^2 := by
    dsimp [Q]; linarith [sq_nonneg (q j)]
  dsimp [Q] at hs h
  nlinarith only [h, mul_le_mul_of_nonneg_right x hs]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem peak4 (p : Fin 10 → ℝ) :
    ∑ i, p i ^ 4 ≤ (∑ i, p i ^ 2)^2 := by
  rw [sq (∑ i, p i ^ 2),sum_mul]
  apply sum_le_sum
  intro i hi
  have a := single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg (p j)) hi
  nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (p i))]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pairBound (p q : Fin 10 → ℝ) (hq : Balanced q) :
    ∑ i, ((p i + q i)^4 + (p i - q i)^4) ≤
      (71/124 : ℝ) * (∑ i, ((p i + q i)^2 + (p i - q i)^2))^2 := by
  let P := ∑ i, (p i)^2
  let Q := ∑ i, (q i)^2
  let C := ∑ i, (p i)^2*(q i)^2
  let R := ∑ i, (p i)^4
  let S := ∑ i, (q i)^4
  have h2 : (∑ i, ((p i + q i)^2 + (p i - q i)^2)) = 2*(P+Q) := by
    unfold P Q
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have h4 : (∑ i, ((p i + q i)^4 + (p i - q i)^4)) = 2*(R+6*C+S) := by
    unfold R C S
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [h2,h4]
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin 10)) (fun i => (q i)^2) univ_nonempty
  have x : 2*(q j)^2 ≤ Q := small hq j
  have hp : 0 ≤ P := sum_nonneg fun i _ => sq_nonneg (p i)
  have hR : R ≤ P^2 := peak4 p
  have hC : C ≤ P*(q j)^2 := by
    unfold C P
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (sq_nonneg (p i))
  rcases le_total Q P with h | h
  · have hS : S ≤ 5/18*Q^2 + 3*Q*(Q - 2*(q j)^2) := fourth hq j
    nlinarith only [hR,hC,hS,mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr h),
      sq_nonneg (22*Q-9*P)]
  · have hS : 2*S ≤ Q^2 := by
      unfold S
      rw [mul_sum,sq Q]
      change _ ≤ (∑ i, (q i)^2) * Q
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      have xi : 2*(q i)^2 ≤ Q := small hq i
      nlinarith only [mul_le_mul_of_nonneg_left xi (sq_nonneg (q i))]
    have hlarge : 0 ≤ 5*Q-P := by linarith
    nlinarith only [hR,hC,hS,mul_le_mul_of_nonneg_left x hp,
      mul_nonneg (sub_nonneg.mpr h) hlarge,sq_nonneg (P+Q)]

end GnomonSix

namespace GnomonSix
abbrev V := Fin 6
abbrev Set6 := Finset V
def L : Fin 10 → Set6 := ![{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},
  {0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5}]
def R (i : Fin 10) : Set6 := univ \ L i
def both (a : Fin 10 × Bool) : Set6 := if a.2 then L a.1 else R a.1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem enumSix (g : Set6 → ℝ) : ∑ W ∈ (univ : Set6).powersetCard 3, g W =
    ∑ i, (g (L i) + g (R i)) := by
  have he : (univ : Set6).powersetCard 3 = univ.image both := by decide +kernel
  have hi : ∀ i j, both i = both j → i = j := by decide +kernel
  rw [he,sum_image (fun i _ j _ => hi i j), Fintype.sum_prod_type]
  simp [both]

def coeff (i : Fin 10) (e : Set6) : ℤ :=
  (if e ⊆ L i then 1 else 0) - (if e ⊆ R i then 1 else 0)
def frame (i j : Fin 10) : ℤ :=
  if i = j then 3 else if (L i ∩ L j).card = 2 then 1 else -1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem frameEq : ∀ j : Fin 10, ∀ e ∈ (univ : Set6).powersetCard 2,
    ∑ i, frame j i * coeff i e = 6 * coeff j e := by decide +kernel

noncomputable def val6 (θ : Set6 → ℝ) (A : Set6) : ℝ :=
  ∑ e ∈ A.powersetCard 2, θ e

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem val6Exp (θ : Set6 → ℝ) (A : Set6) :
    val6 θ A = ∑ e ∈ (univ : Set6).powersetCard 2, if e ⊆ A then θ e else 0 := by
  have h : A.powersetCard 2 = ((univ : Set6).powersetCard 2).filter (fun e => e ⊆ A) := by
    ext e
    simp [mem_powersetCard,and_comm]
  unfold val6
  rw [h,sum_filter]

noncomputable def q6 (θ : Set6 → ℝ) (i : Fin 10) : ℝ :=
  (val6 θ (L i) - val6 θ (R i)) / 2

noncomputable def p6 (θ : Set6 → ℝ) (i : Fin 10) : ℝ :=
  (val6 θ (L i) + val6 θ (R i)) / 2

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem q6Exp (θ : Set6 → ℝ) (i : Fin 10) :
    q6 θ i = ∑ e ∈ (univ : Set6).powersetCard 2, (coeff i e : ℝ) * (θ e / 2) := by
  unfold q6
  rw [val6Exp,val6Exp,← sum_sub_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro e _
  by_cases hl : e ⊆ L i <;> by_cases hr : e ⊆ R i <;> simp [coeff,hl,hr] <;> ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem q6Bal (θ : Set6 → ℝ) : Balanced (q6 θ) := by
  intro j
  refine ⟨fun i => (frame j i : ℝ),?_,?_,?_⟩
  · norm_num [frame]
  · intro i hi
    simp only [frame, if_neg (Ne.symm hi)]
    split <;> norm_num
  · simp only [q6Exp,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    have h : (∑ i, (frame j i : ℝ) * (coeff i e : ℝ)) = 6 * (coeff j e : ℝ) := by
      exact_mod_cast (frameEq j e he)
    simp_rw [← mul_assoc]
    rw [← sum_mul,h]

end GnomonSix

namespace Gnomon
open GnomonSix
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem gnomon_six_bound (θ : Finset (Fin 6) → ℝ) :
    moment 3 4 θ ≤ (71/124 : ℝ) * (moment 3 2 θ)^2 := by
  have h (r : ℕ) : moment 3 r θ =
      ∑ i, ((p6 θ i + q6 θ i)^r + (p6 θ i - q6 θ i)^r) := by
    change (∑ W ∈ (univ : Set6).powersetCard 3, (val6 θ W)^r) = _
    rw [enumSix]
    apply sum_congr rfl
    intro i _
    have ha : p6 θ i + q6 θ i = val6 θ (L i) := by unfold p6 q6; ring
    have hb : p6 θ i - q6 θ i = val6 θ (R i) := by unfold p6 q6; ring
    rw [ha,hb]
  rw [h 4,h 2]
  exact pairBound _ _ (q6Bal θ)
end Gnomon

open OMA.S_mo_506044

open Finset

namespace Gnomon

private abbrev V6 := Fin 6
private abbrev S6 := Finset V6


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem allThreeSum (g : S6 → ℝ) :
    ∑ T ∈ powersetCard 3 (univ : S6), g T =
      g {0, 1, 2} +
      g {0, 1, 3} +
      g {0, 1, 4} +
      g {0, 1, 5} +
      g {0, 2, 3} +
      g {0, 2, 4} +
      g {0, 2, 5} +
      g {0, 3, 4} +
      g {0, 3, 5} +
      g {0, 4, 5} +
      g {1, 2, 3} +
      g {1, 2, 4} +
      g {1, 2, 5} +
      g {1, 3, 4} +
      g {1, 3, 5} +
      g {1, 4, 5} +
      g {2, 3, 4} +
      g {2, 3, 5} +
      g {2, 4, 5} +
      g {3, 4, 5} := by
  have e : powersetCard 3 (univ : S6) =
      {{0, 1, 2},
       {0, 1, 3},
       {0, 1, 4},
       {0, 1, 5},
       {0, 2, 3},
       {0, 2, 4},
       {0, 2, 5},
       {0, 3, 4},
       {0, 3, 5},
       {0, 4, 5},
       {1, 2, 3},
       {1, 2, 4},
       {1, 2, 5},
       {1, 3, 4},
       {1, 3, 5},
       {1, 4, 5},
       {2, 3, 4},
       {2, 3, 5},
       {2, 4, 5},
       {3, 4, 5}} := by decide +kernel
  rw [e]
  simp (disch := decide +kernel) only [sum_insert, sum_singleton, add_assoc]

/- All normalized weights on the line where the mixed outputs cancel in pairs. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem h2_line_moment (p : ℕ) (t : ℝ) :
    moment 3 p (twoClass ({0,1,2} : Finset (Fin 6)) ((t-1)/2) (1-2*t)) =
    3^p + (3 * (1 - 2*t))^p + 9*t^p + 9*(-t)^p := by
  let w := twoClass ({0,1,2} : S6) ((t-1)/2) (1-2*t)
  have h01 : w {0, 1} = 1 := by
    unfold w twoClass
    rw [if_pos (by decide +kernel)]
  have h02 : w {0, 2} = 1 := by
    unfold w twoClass
    rw [if_pos (by decide +kernel)]
  have h03 : w {0, 3} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h04 : w {0, 4} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h05 : w {0, 5} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h12 : w {1, 2} = 1 := by
    unfold w twoClass
    rw [if_pos (by decide +kernel)]
  have h13 : w {1, 3} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h14 : w {1, 4} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h15 : w {1, 5} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h23 : w {2, 3} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h24 : w {2, 4} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h25 : w {2, 5} = (t-1)/2 := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel)]
  have h34 : w {3, 4} = 1 - 2*t := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_pos (by decide +kernel)]
  have h35 : w {3, 5} = 1 - 2*t := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_pos (by decide +kernel)]
  have h45 : w {4, 5} = 1 - 2*t := by
    unfold w twoClass
    rw [if_neg (by decide +kernel), if_pos (by decide +kernel)]
  change moment 3 p w = _
  unfold moment
  rw [allThreeSum]
  simp only [
    show ({0,1,2} : S6).powersetCard 2 = {{0,1}, {0,2}, {1,2}} by decide +kernel,
    show ({0,1,3} : S6).powersetCard 2 = {{0,1}, {0,3}, {1,3}} by decide +kernel,
    show ({0,1,4} : S6).powersetCard 2 = {{0,1}, {0,4}, {1,4}} by decide +kernel,
    show ({0,1,5} : S6).powersetCard 2 = {{0,1}, {0,5}, {1,5}} by decide +kernel,
    show ({0,2,3} : S6).powersetCard 2 = {{0,2}, {0,3}, {2,3}} by decide +kernel,
    show ({0,2,4} : S6).powersetCard 2 = {{0,2}, {0,4}, {2,4}} by decide +kernel,
    show ({0,2,5} : S6).powersetCard 2 = {{0,2}, {0,5}, {2,5}} by decide +kernel,
    show ({0,3,4} : S6).powersetCard 2 = {{0,3}, {0,4}, {3,4}} by decide +kernel,
    show ({0,3,5} : S6).powersetCard 2 = {{0,3}, {0,5}, {3,5}} by decide +kernel,
    show ({0,4,5} : S6).powersetCard 2 = {{0,4}, {0,5}, {4,5}} by decide +kernel,
    show ({1,2,3} : S6).powersetCard 2 = {{1,2}, {1,3}, {2,3}} by decide +kernel,
    show ({1,2,4} : S6).powersetCard 2 = {{1,2}, {1,4}, {2,4}} by decide +kernel,
    show ({1,2,5} : S6).powersetCard 2 = {{1,2}, {1,5}, {2,5}} by decide +kernel,
    show ({1,3,4} : S6).powersetCard 2 = {{1,3}, {1,4}, {3,4}} by decide +kernel,
    show ({1,3,5} : S6).powersetCard 2 = {{1,3}, {1,5}, {3,5}} by decide +kernel,
    show ({1,4,5} : S6).powersetCard 2 = {{1,4}, {1,5}, {4,5}} by decide +kernel,
    show ({2,3,4} : S6).powersetCard 2 = {{2,3}, {2,4}, {3,4}} by decide +kernel,
    show ({2,3,5} : S6).powersetCard 2 = {{2,3}, {2,5}, {3,5}} by decide +kernel,
    show ({2,4,5} : S6).powersetCard 2 = {{2,4}, {2,5}, {4,5}} by decide +kernel,
    show ({3,4,5} : S6).powersetCard 2 = {{3,4}, {3,5}, {4,5}} by decide +kernel]
  simp (disch := decide +kernel) only [sum_insert, sum_singleton, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem witnessGap (t : ℝ) :
    71 * (3^2 + (3 * (1 - 2*t))^2 + 9*t^2 + 9*(-t)^2)^2 =
    124 * (3^4 + (3 * (1 - 2*t))^4 + 9*t^4 + 9*(-t)^4) +
      36 * (35*t^2 + 18*t - 9)^2 := by ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem witnessRoot :
    let t : ℝ := (6 * Real.sqrt 11 - 9) / 35
    35*t^2 + 18*t - 9 = 0 := by
  dsimp
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)
  nlinarith

/- Exact equality for six vertices, three per class. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem h2_witness : ∃ (A : Finset (Fin 6)) (α β : ℝ),
    0 < moment 3 2 (twoClass A α β) ∧
    moment 3 4 (twoClass A α β) = (71/124 : ℝ) * (moment 3 2 (twoClass A α β)) ^ 2 := by
  let t : ℝ := (6 * Real.sqrt 11 - 9) / 35
  have ht : 35*t^2 + 18*t - 9 = 0 := witnessRoot
  refine ⟨{0,1,2}, (t-1)/2, 1-2*t, ?_, ?_⟩
  · rw [h2_line_moment]
    nlinarith [sq_nonneg t, sq_nonneg (3 * (1 - 2*t))]
  · rw [h2_line_moment, h2_line_moment]
    have h := witnessGap t
    rw [ht] at h
    linarith

end Gnomon

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4463979642ebcecc1862ce1051a1e6cfe5943de7/reductions/mo-506044.R1.lean#L13-L67
-- Credit: @holoiii. We use only compactness and homogeneity.
open OMA.S_mo_506044
open Finset Filter

namespace SliceSharp
theorem exists_optimizer {ι : Type*} [Fintype ι] (S : Submodule ℝ (ι → ℝ))
    (nonzero : ∃ u ∈ S, u ≠ 0) :
    ∃ y ∈ S, (∑ i, y i ^ 2) = 1 ∧
      (∀ z ∈ S, (∑ i, z i ^ 4) ≤ (∑ i, y i ^ 4) * (∑ i, z i ^ 2) ^ 2) := by
  classical
  let Q (x : ι → ℝ) := ∑ i, x i ^ 2
  let P (x : ι → ℝ) := ∑ i, x i ^ 4
  let A : Set (ι → ℝ) := (S : Set (ι → ℝ)) ∩ {x | Q x = 1}
  have single (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ Q x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have positive (x : ι → ℝ) (hx : x ≠ 0) : 0 < Q x := by
    by_contra! neg
    apply hx
    funext i
    have hi := single x i
    change x i = 0
    nlinarith [sq_nonneg (x i)]
  have scale (x : ι → ℝ) (c : ℝ) (p : ℕ) :
      (∑ i, (c • x) i ^ p) = c^p * (∑ i, x i ^ p) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have unit (x : ι → ℝ) (hx : x∈S) (hp : 0<Q x) : (Real.sqrt (Q x))⁻¹ • x ∈ A := by
    refine ⟨S.smul_mem _ hx, ?_⟩
    change (∑ i, ((Real.sqrt (Q x))⁻¹ • x) i ^ 2) = 1
    rw [scale, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  obtain ⟨u,hu,une⟩ := nonzero
  have ne : A.Nonempty := ⟨_, unit u hu (positive u une)⟩
  have compact : IsCompact A := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply S.closed_of_finiteDimensional.inter
      exact isClosed_eq (show Continuous Q by dsimp [Q]; fun_prop) continuous_const
    · apply isBounded_iff_forall_norm_le.mpr
      refine ⟨1, fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)⟩
      have hq : Q x = 1 := hx.2
      have hi := single x i
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (x i+1),sq_nonneg (x i-1)]
  obtain ⟨y,hy,extreme⟩ := compact.exists_isMaxOn ne
    (show Continuous P by dsimp [P]; fun_prop).continuousOn
  have normy : Q y = 1 := hy.2
  have upper (z : ι → ℝ) (hz : z ∈ S) : P z ≤ P y * (Q z)^2 := by
    by_cases zer : z=0
    · simp [zer, P, Q]
    have pos := positive z zer
    have atz := extreme (unit z hz pos)
    change (∑ i, ((Real.sqrt (Q z))⁻¹ • z) i ^ 4) ≤ P y at atz
    rw [scale, inv_pow, show Real.sqrt (Q z)^4=(Q z)^2 by
      rw [show 4=2*2 by decide, pow_mul, Real.sq_sqrt pos.le]] at atz
    apply (div_le_iff₀ (sq_pos_of_pos pos)).mp
    simpa [P, div_eq_inv_mul] using atz
  exact ⟨y,hy.1,normy,upper⟩

-- The incidence map and range argument are adapted from the same reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4463979642ebcecc1862ce1051a1e6cfe5943de7/reductions/mo-506044.R1.lean#L177-L201
theorem best_weight {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v) :
    ∃ w : Finset (Fin v) → ℝ, moment k 2 w = 1 ∧
      ∀ a : Finset (Fin v) → ℝ, moment k 4 a ≤ moment k 4 w * (moment k 2 a)^2 := by
  classical
  let S := ↥((univ : Finset (Finset (Fin v))).filter (fun W => W.card = k))
  let F (a : Finset (Fin v) → ℝ) (W : S) := ∑ e ∈ W.val.powersetCard 2, a e
  let I : (Finset (Fin v) → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := F
      map_add' := by intro a b; ext; simp [F, sum_add_distrib]
      map_smul' := by intro r a; ext; simp [F, Finset.mul_sum] }
  have sets : (univ : Finset (Finset (Fin v))).filter (fun W => W.card = k) =
      (univ : Finset (Fin v)).powersetCard k := by ext; simp
  have moment_eq (p : ℕ) (w : Finset (Fin v) → ℝ) :
      moment k p w = ∑ W : S, (F w W)^p := by
    unfold moment
    rw [← sets]
    exact (Finset.sum_attach _ _).symm
  have range_nonzero : ∃ y ∈ LinearMap.range I, y ≠ 0 := by
    obtain ⟨W, -, hW⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := k)
      (by simpa using hv)
    let X : S := ⟨W, by simp [hW]⟩
    refine ⟨I (fun _ => 1), ⟨_, rfl⟩, ?_⟩
    intro eq
    have he := congrFun eq X
    have hp : 0 < Nat.choose W.card 2 := Nat.choose_pos (hW ▸ hk)
    change (∑ e ∈ W.powersetCard 2, (1:ℝ)) = 0 at he
    simp [Nat.ne_of_gt hp] at he
  obtain ⟨y, ⟨w, rfl⟩, hy, hmax⟩ := exists_optimizer _ range_nonzero
  refine ⟨w, (moment_eq 2 w).trans hy, fun a => ?_⟩
  rw [moment_eq, moment_eq, moment_eq]
  exact hmax (I a) ⟨a,rfl⟩

theorem least {v k : ℕ} (w : Finset (Fin v) → ℝ) (hp : 0 < moment k 2 w)
    (ub : ∀ a : Finset (Fin v) → ℝ,
      moment k 4 a ≤ (moment k 4 w / (moment k 2 w)^2) * (moment k 2 a)^2) :
    IsLeast (admissible v k) (moment k 4 w / (moment k 2 w)^2) :=
  ⟨ub, fun _ hc => (div_le_iff₀ (sq_pos_of_pos hp)).mpr (hc w)⟩

end SliceSharp

open OMA.S_mo_506044

theorem OMA.solution : OMA.R_mo_506044_R4.H2 := by
  intro k hk
  by_cases hs : k = 3
  · subst k
    obtain ⟨A,α,β,hp,e⟩ := Gnomon.h2_witness
    refine ⟨A,1,α,β,hp,SliceSharp.least (twoClass A α β) hp ?_⟩
    intro a
    rw [e, mul_div_cancel_right₀ _ (sq_pos_of_pos hp).ne']
    exact Gnomon.gnomon_six_bound a
  obtain ⟨w,hw,best⟩ := SliceSharp.best_weight (v := 2*k) (k := k) (by omega) (by omega)
  obtain ⟨A,α,β,_,hp,hb⟩ := MOmid.MiddleFit.finish_middle
    (@MOmid.moment_eval) (@MOmid.fourth_le_canonical) (2*k) k (by omega) rfl w hw
  refine ⟨A,1,α,β,hp,SliceSharp.least (twoClass A α β) hp ?_⟩
  exact fun a => (best a).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
