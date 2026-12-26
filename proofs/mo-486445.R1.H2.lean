import OMAReductions.R_mo_486445_R1

/-!
# First-order recurrences and real roots
Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Source: Per Alexandersson, https://mathoverflow.net/questions/486445

A product has no nonreal zero iff each factor has no nonreal zero. This
reduces the order-one problem to testing one polynomial family at all
integer times. After clearing denominators, the computation uses integer
arithmetic and signs. Each operation carries an explicit time bound past
which its value agrees with a polynomial of controlled height and degree.

At one time, Newton's identities give the integral moments of the roots
scaled by the leading coefficient. A Hankel matrix of these moments is
positive semidefinite exactly when every root is real. We test this by
division-free symmetric elimination. The final predicate is primitive
recursive, including for padded inputs and specializations of lower degree.
-/

namespace RealRootedOrderOne
open Polynomial Finset

/-! Integer arithmetic with the standard input encoding. -/
namespace PR

theorem pos : Primrec Int.toNat := by
  have enc : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp enc (.const 2)) (.const 0))
    (Primrec.nat_div.comp enc (.const 2)) (.const 0)).of_eq ?_
  rintro (n | n)
  · change (if (2*n)%2 = 0 then (2*n)/2 else 0) = (n:ℤ).toNat
    split <;> omega
  · change (if (2*n+1)%2 = 0 then (2*n+1)/2 else 0) = (Int.negSucc n).toNat
    split <;> omega

theorem neg : Primrec (fun x : ℤ => (-x).toNat) := by
  have enc : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp enc (.const 2)) (.const 0))
    (.const 0) (Primrec.nat_add.comp (Primrec.nat_div.comp enc (.const 2)) (.const 1))).of_eq ?_
  rintro (n | n)
  · change (if (2*n)%2 = 0 then 0 else (2*n)/2+1) = (-(n:ℤ)).toNat
    split <;> omega
  · change (if (2*n+1)%2 = 0 then 0 else (2*n+1)/2+1) = (-(Int.negSucc n)).toNat
    split <;> omega

theorem ofDiff : Primrec₂ (fun a b : ℕ => (a:ℤ) - b) := by
  change Primrec (fun p : ℕ × ℕ => (p.1:ℤ) - p.2)
  apply Primrec.encode_iff.mp
  refine (Primrec.ite (Primrec.nat_le.comp .snd .fst)
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp .fst .snd))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp .snd .fst) (.const 1))) (.const 1))).of_eq ?_
  rintro ⟨a,b⟩
  dsimp
  split
  · rw [← Int.ofNat_sub (by omega)]
    rfl
  · rw [show (a:ℤ)-b = Int.negSucc (b-a-1) by omega]
    rfl

theorem cast : Primrec (fun n : ℕ => (n:ℤ)) :=
  (ofDiff.comp .id (.const 0)).of_eq (by simp)

theorem add : Primrec₂ ((·+·) : ℤ → ℤ → ℤ) := by
  refine (ofDiff.comp (Primrec.nat_add.comp (pos.comp .fst) (pos.comp .snd))
    (Primrec.nat_add.comp (neg.comp .fst) (neg.comp .snd))).to₂.of_eq ?_
  intro a b
  dsimp
  omega

theorem sub : Primrec₂ ((·-·) : ℤ → ℤ → ℤ) := by
  refine (ofDiff.comp (Primrec.nat_add.comp (pos.comp .fst) (neg.comp .snd))
    (Primrec.nat_add.comp (neg.comp .fst) (pos.comp .snd))).to₂.of_eq ?_
  intro a b
  dsimp
  omega

theorem mul : Primrec₂ ((·*·) : ℤ → ℤ → ℤ) := by
  refine (ofDiff.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (pos.comp .fst) (pos.comp .snd))
    (Primrec.nat_mul.comp (neg.comp .fst) (neg.comp .snd)))
    (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (neg.comp .fst) (pos.comp .snd))
    (Primrec.nat_mul.comp (pos.comp .fst) (neg.comp .snd)))).to₂.of_eq ?_
  intro a b
  dsimp
  calc
    _ = ((a.toNat:ℤ)-(-a).toNat) * ((b.toNat:ℤ)-(-b).toNat) := by ring
    _ = a*b := by rw [show (a.toNat:ℤ) - (-a).toNat = a by omega, show (b.toNat:ℤ) - (-b).toNat = b by omega]

theorem abs : Primrec Int.natAbs := by
  refine (Primrec.nat_add.comp pos neg).of_eq ?_
  intro n
  omega

theorem positive : PrimrecPred (fun z : ℤ => 0 < z) :=
  (Primrec.nat_le.comp (.const 1) pos).of_eq (by intro n; omega)

end PR
end RealRootedOrderOne

namespace RealRootedOrderOne
open Polynomial Finset

/-! An integer expression in the time parameter carries a bound on the
degrees and coefficient magnitudes of its eventual polynomial. -/
abbrev W := ℤ × ℕ

def lit (z : ℤ) : W := (z, z.natAbs)
def valN (n : ℕ) : W := lit n
def clock (t : ℕ) : W := (t,1)
def plus (x y : W) : W := (x.1+y.1, x.2+y.2)
def minus (x y : W) : W := (x.1-y.1, x.2+y.2)
def times (x y : W) : W := (x.1*y.1, x.2+y.2 + (x.2+y.2+1)*(x.2*y.2))
def select (x y z : W) : W :=
  (if 0 < x.1 then y.1 else z.1, x.2+y.2+z.2)

def Good (x : ℕ → W) : Prop :=
  ∃ (B : ℕ) (p : ℤ[X]), (∀ t, (x t).2 = B) ∧ p.natDegree ≤ B ∧
    (∀ j, |p.coeff j| ≤ (B:ℤ)) ∧ ∀ t : ℕ, B < t → (x t).1 = p.eval (t:ℤ)

lemma smallTail (p : ℤ[X]) (B : ℕ) (h : ∀ j, |p.coeff j| ≤ (B:ℤ))
    (t : ℕ) (ht : B < t) (k : ℕ) :
    |∑ i ∈ range k, p.coeff i * (t : ℤ)^i| < (t : ℤ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_pow, Nat.abs_cast, pow_succ]
    have htk : 0 ≤ (t:ℤ)^k := by positivity
    have hc : |p.coeff k| + 1 ≤ (t:ℤ) := by linarith [h k, show (B:ℤ) < (t:ℤ) by exact_mod_cast ht]
    nlinarith only [ih, mul_le_mul_of_nonneg_right hc htk]

lemma signTail (p : ℤ[X]) (B : ℕ) (h : ∀ j, |p.coeff j| ≤ (B:ℤ))
    (t : ℕ) (ht : B < t) : 0 < p.eval (t:ℤ) ↔ 0 < p.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  rw [Polynomial.eval_eq_sum_range, sum_range_succ, coeff_natDegree]
  have htail := abs_lt.mp (smallTail p B h t ht p.natDegree)
  have hc := leadingCoeff_ne_zero.mpr hp
  have htpos : 0 < (t:ℤ)^p.natDegree := by
    have : 0 < t := by omega
    positivity
  constructor
  · intro he
    by_contra! hneg
    have hle : p.leadingCoeff ≤ -1 := by omega
    nlinarith only [he, htail.2, mul_le_mul_of_nonneg_right hle htpos.le]
  · intro hpos
    have hle : 1 ≤ p.leadingCoeff := hpos
    nlinarith only [htail.1, mul_le_mul_of_nonneg_right hle htpos.le]

lemma good_lit (z : ℤ) : Good (fun _ => lit z) := by
  refine ⟨z.natAbs, C z, fun _ => rfl, by simp, ?_, by simp [lit]⟩
  intro j
  rw [coeff_C]
  split <;> simp

lemma good_clock : Good clock := by
  refine ⟨1, X, fun _ => rfl, by simp, ?_, by simp [clock]⟩
  intro j
  rw [coeff_X]
  split <;> simp

namespace Good
variable {x y z : ℕ → W}

lemma add (hx : Good x) (hy : Good y) : Good fun t => plus (x t) (y t) := by
  obtain ⟨B,p,b,d,h,e⟩ := hx
  obtain ⟨C,q,c,f,j,g⟩ := hy
  refine ⟨B+C,p+q,by simp [plus,b,c],(natDegree_add_le p q).trans (by omega),?_,?_⟩
  · intro i
    rw [coeff_add, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h i) (j i))
  · intro t ht
    simp [plus, e t (by omega), g t (by omega)]

lemma sub (hx : Good x) (hy : Good y) : Good fun t => minus (x t) (y t) := by
  obtain ⟨B,p,b,d,h,e⟩ := hx
  obtain ⟨C,q,c,f,j,g⟩ := hy
  refine ⟨B+C,p-q,by simp [minus,b,c],(natDegree_sub_le p q).trans (by omega),?_,?_⟩
  · intro i
    rw [coeff_sub, Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (h i) (j i))
  · intro t ht
    simp [minus, e t (by omega), g t (by omega)]

lemma mul (hx : Good x) (hy : Good y) : Good fun t => times (x t) (y t) := by
  obtain ⟨B,p,b,d,h,e⟩ := hx
  obtain ⟨C,q,c,f,j,g⟩ := hy
  refine ⟨B+C+(B+C+1)*(B*C),p*q,by simp [times,b,c],
    natDegree_mul_le.trans (by omega),?_,?_⟩
  · intro i
    by_cases hi : B+C < i
    · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]
      simp only [abs_zero]
      positivity
    rw [coeff_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ ((B:ℤ)*C) (by
      intro u _
      rw [abs_mul]
      exact mul_le_mul (h u.1) (j u.2) (abs_nonneg _) (by positivity))).trans
    rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    exact_mod_cast (show (i+1)*(B*C) ≤ B+C+(B+C+1)*(B*C) by
      exact (Nat.mul_le_mul_right _ (by omega : i+1 ≤ B+C+1)).trans (Nat.le_add_left _ _))
  · intro t ht
    simp [times, e t (by omega), g t (by omega)]

lemma branch (hx : Good x) (hy : Good y) (hz : Good z) :
    Good fun t => select (x t) (y t) (z t) := by
  obtain ⟨B,p,b,_,h,e⟩ := hx
  obtain ⟨C,q,c,f,j,g⟩ := hy
  obtain ⟨A,r,a,d,k,m⟩ := hz
  by_cases H : 0 < p.leadingCoeff
  · refine ⟨B+C+A,q,by simp [select,b,c,a],by omega,fun i => (j i).trans (by omega),?_⟩
    intro t ht
    simp [select,e t (by omega),signTail p B h t (by omega),H,g t (by omega)]
  · refine ⟨B+C+A,r,by simp [select,b,c,a],by omega,fun i => (k i).trans (by omega),?_⟩
    intro t ht
    simp [select,e t (by omega),signTail p B h t (by omega),H,m t (by omega)]

lemma large (hx : Good x) (t : ℕ) (ht : (x 0).2 < t) :
    (0 < (x t).1 ↔ 0 < (x ((x 0).2+1)).1) := by
  obtain ⟨B,p,b,_,h,e⟩ := hx
  rw [b] at ht ⊢
  rw [e t ht, e _ (by omega), signTail p B h t ht, signTail p B h _ (by omega)]
end Good
end RealRootedOrderOne

/-! ## Boolean tests, bounded iteration and finite tables -/

namespace RealRootedOrderOne
open Finset

def both (x y : W) : W := select x y (lit 0)
def bnot (x : W) : W := select x (lit 0) (lit 1)
def zeroTest (x : W) : W := both (bnot x) (bnot (minus (lit 0) x))

@[simp] lemma pos_both (x y : W) : 0 < (both x y).1 ↔ 0 < x.1 ∧ 0 < y.1 := by
  simp [both, select, lit]
  split <;> omega

@[simp] lemma pos_bnot (x : W) : 0 < (bnot x).1 ↔ ¬ 0 < x.1 := by
  simp [bnot, select, lit]
  split <;> omega

@[simp] lemma pos_zeroTest (x : W) : 0 < (zeroTest x).1 ↔ x.1 = 0 := by
  simp only [zeroTest, pos_both, pos_bnot, minus, lit]
  omega

variable {x y : ℕ → W}
lemma Good.both (hx : Good x) (hy : Good y) : Good fun t => both (x t) (y t) :=
  hx.branch hy (good_lit 0)

lemma Good.bnot (hx : Good x) : Good fun t => bnot (x t) :=
  hx.branch (good_lit 0) (good_lit 1)

lemma Good.zeroTest (hx : Good x) : Good fun t => zeroTest (x t) :=
  hx.bnot.both ((good_lit 0).sub hx).bnot

def powW (x : W) (k : ℕ) : W :=
  Nat.rec (lit 1) (fun _ v => times v x) k

def sumW (n : ℕ) (x : ℕ → W) : W :=
  Nat.rec (lit 0) (fun k v => plus v (x k)) n

def allW (n : ℕ) (x : ℕ → W) : W :=
  Nat.rec (lit 1) (fun k v => both v (x k)) n

def anyW (n : ℕ) (x : ℕ → W) : W :=
  bnot (allW n (fun k => bnot (x k)))

lemma powW_val (w : W) (k : ℕ) : (powW w k).1 = w.1^k := by
  induction k with
  | zero => simp [powW, lit]
  | succ k ih => rw [show powW w (k+1) = times (powW w k) w from rfl, pow_succ, times, ih]

lemma sumW_val (n : ℕ) (w : ℕ → W) : (sumW n w).1 = ∑ i ∈ range n, (w i).1 := by
  induction n with
  | zero => simp [sumW, lit]
  | succ n ih => rw [show sumW (n+1) w = plus (sumW n w) (w n) from rfl,
      sum_range_succ, plus, ih]

lemma pos_allW (n : ℕ) (w : ℕ → W) :
    0 < (allW n w).1 ↔ ∀ i < n, 0 < (w i).1 := by
  induction n with
  | zero => simp [allW, lit]
  | succ n ih => rw [show allW (n+1) w = both (allW n w) (w n) from rfl,
      pos_both, ih, Nat.forall_lt_succ_right]

lemma pos_anyW (n : ℕ) (w : ℕ → W) :
    0 < (anyW n w).1 ↔ ∃ i < n, 0 < (w i).1 := by
  simp [anyW, pos_allW]

lemma Good.pow (hx : Good x) (k : ℕ) : Good fun t => powW (x t) k := by
  induction k with
  | zero => exact good_lit _
  | succ k ih => exact ih.mul hx

lemma good_sum (n : ℕ) {w : ℕ → ℕ → W} (h : ∀ i, Good (fun t => w t i)) :
    Good fun t => sumW n (w t) := by
  induction n with
  | zero => exact good_lit _
  | succ k ih => exact ih.add (h k)

lemma good_all (n : ℕ) {w : ℕ → ℕ → W} (h : ∀ i, Good (fun t => w t i)) :
    Good fun t => allW n (w t) := by
  induction n with
  | zero => exact good_lit _
  | succ k ih => exact ih.both (h k)

lemma good_any (n : ℕ) {w : ℕ → ℕ → W} (h : ∀ i, Good (fun t => w t i)) :
    Good fun t => anyW n (w t) :=
  (good_all n (w := fun t i => RealRootedOrderOne.bnot (w t i)) (fun i => (h i).bnot)).bnot

def tab (n : ℕ) {α : Type} (f : ℕ → α) := (List.range n).map f
def atW (l : List W) (i : ℕ) := l.getD i (lit 0)
def GList (l : ℕ → List W) := ∀ i, Good (fun t => atW (l t) i)

@[simp] lemma tab_len {α : Type} (n : ℕ) (f : ℕ → α) : (tab n f).length = n := by
  simp [tab]

lemma tab_at {α : Type} (n : ℕ) (f : ℕ → α) (a : α) (i : ℕ) :
    (tab n f).getD i a = if i < n then f i else a := by
  by_cases hi : i < n
  · simp [tab, List.getD_eq_getElem?_getD, hi]
  · simp [tab, List.getD_eq_getElem?_getD, hi]

lemma atW_tab (n : ℕ) (f : ℕ → W) (i : ℕ) :
    atW (tab n f) i = if i < n then f i else lit 0 := tab_at _ _ _ _

lemma good_tab (n : ℕ) {w : ℕ → ℕ → W} (h : ∀ i, Good (fun t => w t i)) :
    GList fun t => tab n (w t) := by
  intro i
  simp only [atW_tab]
  by_cases hi : i < n
  · simpa [hi] using h i
  · simp only [hi, if_false]
    exact good_lit 0

namespace PR
theorem lit' : Primrec lit := Primrec.id.pair abs
theorem valN' : Primrec valN := lit'.comp cast
theorem clock' : Primrec clock := cast.pair (.const 1)
theorem plus' : Primrec₂ plus := by
  change Primrec (fun p : W × W => plus p.1 p.2)
  exact (add.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))
theorem minus' : Primrec₂ minus := by
  change Primrec (fun p : W × W => minus p.1 p.2)
  exact (sub.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))
theorem times' : Primrec₂ times := by
  change Primrec (fun p : W × W => times p.1 p.2)
  have h : Primrec (fun p : W × W => p.1.2+p.2.2) :=
    Primrec.nat_add.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd)
  exact (mul.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair (Primrec.nat_add.comp h
    (Primrec.nat_mul.comp (Primrec.nat_add.comp h (.const 1))
      (Primrec.nat_mul.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))))

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem select' {x y z : α → W} (hx : Primrec x) (hy : Primrec y) (hz : Primrec z) :
    Primrec (fun t => select (x t) (y t) (z t)) :=
  (Primrec.ite (positive.comp (Primrec.fst.comp hx)) (Primrec.fst.comp hy) (Primrec.fst.comp hz)).pair
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.snd.comp hx) (Primrec.snd.comp hy)) (Primrec.snd.comp hz))

theorem both' : Primrec₂ both := (select' .fst .snd (.const (lit 0))).to₂
theorem bnot' : Primrec bnot := select' .id (.const (lit 0)) (.const (lit 1))
theorem zeroTest' : Primrec zeroTest :=
  both'.comp bnot' (bnot'.comp (minus'.comp (.const (lit 0)) .id))

theorem pow' : Primrec₂ powW :=
  (Primrec.nat_rec' (h := fun p : W × ℕ => fun v : ℕ × W => times v.2 p.1)
    .snd (.const (lit 1)) (times'.comp (Primrec.snd.comp .snd) (Primrec.fst.comp .fst)).to₂).to₂

variable {n : α → ℕ} {w : α → ℕ → W}
theorem sum' (hn : Primrec n) (hw : Primrec₂ w) : Primrec (fun a => sumW (n a) (w a)) :=
  Primrec.nat_rec' (h := fun a v => plus v.2 (w a v.1))
    hn (.const (lit 0)) (plus'.comp (Primrec.snd.comp .snd) (hw.comp .fst (Primrec.fst.comp .snd))).to₂
theorem all' (hn : Primrec n) (hw : Primrec₂ w) : Primrec (fun a => allW (n a) (w a)) :=
  Primrec.nat_rec' (h := fun a v => both v.2 (w a v.1))
    hn (.const (lit 1)) (both'.comp (Primrec.snd.comp .snd) (hw.comp .fst (Primrec.fst.comp .snd))).to₂
theorem any' (hn : Primrec n) (hw : Primrec₂ w) : Primrec (fun a => anyW (n a) (w a)) :=
  bnot'.comp (all' hn (bnot'.comp₂ hw))

theorem tab' {f : α → ℕ → β} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => tab (n a) (f a)) :=
  Primrec.list_map (Primrec.list_range.comp hn) hf

theorem atW' : Primrec₂ atW := Primrec.list_getD (lit 0)
end PR
end RealRootedOrderOne

/-! ## Quadratic forms and one step of symmetric elimination -/

namespace RealRootedOrderOne
open Finset
abbrev Kernel := ℕ → ℕ → ℝ

def Sym (n : ℕ) (A : Kernel) := ∀ i < n, ∀ j < n, A i j = A j i
def form (n : ℕ) (A : Kernel) (v : ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, v i * A i j * v j
def PSD (n : ℕ) (A : Kernel) := ∀ v, 0 ≤ form n A v
def row (n : ℕ) (A : Kernel) (v : ℕ → ℝ) :=
  ∑ i ∈ range n, A 0 (i+1) * v i
def submatrix (A : Kernel) : Kernel := fun i j => A (i+1) (j+1)
def schur (A : Kernel) : Kernel := fun i j =>
  A 0 0 * A (i+1) (j+1) - A 0 (i+1) * A 0 (j+1)
def first (x : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ := Nat.casesOn i x v

lemma form_first {n : ℕ} {A : Kernel} (hs : Sym (n+1) A) (x : ℝ) (v : ℕ → ℝ) :
    form (n+1) A (first x v) =
      A 0 0 * x^2 + 2*x*row n A v + form n (submatrix A) v := by
  unfold form
  rw [sum_range_succ', sum_range_succ']
  simp only [sum_range_succ' (n := n), show first x v 0 = x from rfl,
    show ∀ i, first x v (i+1) = v i from fun _ => rfl, submatrix]
  rw [sum_add_distrib]
  have hl : ∑ i ∈ range n, v i * A (i+1) 0 * x = x * row n A v := by
    rw [row, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [hs (i+1) (by have := mem_range.mp hi; omega) 0 (by omega)]
    ring
  have hr : ∑ j ∈ range n, x * A 0 (j+1) * v j = x * row n A v := by
    simp [row, mul_sum, mul_assoc]
  rw [hl,hr]
  ring

lemma test_first (n : ℕ) (A : Kernel) :
    PSD (n+1) A ↔ ∀ x v, 0 ≤ form (n+1) A (first x v) := by
  refine ⟨fun h x v => h _, fun h v => ?_⟩
  have hv : first (v 0) (fun i => v (i+1)) = v := by
    funext i
    cases i <;> rfl
  exact hv ▸ h (v 0) (fun i => v (i+1))

lemma form_schur (n : ℕ) (A : Kernel) (v : ℕ → ℝ) :
    form n (schur A) v = A 0 0 * form n (submatrix A) v - (row n A v)^2 := by
  simp only [form, schur, row, submatrix, sq, sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma psd_pos {n : ℕ} {A : Kernel} (hs : Sym (n+1) A) (ha : 0 < A 0 0) :
    PSD (n+1) A ↔ PSD n (schur A) := by
  rw [test_first]
  have h (x : ℝ) (v : ℕ → ℝ) :
      A 0 0 * form (n+1) A (first x v) =
        (A 0 0*x+row n A v)^2 + form n (schur A) v := by
    rw [form_first hs, form_schur]
    ring
  constructor
  · intro hp v
    have hh := mul_nonneg ha.le (hp (-(row n A v)/A 0 0) v)
    rw [h, mul_div_cancel₀ _ ha.ne'] at hh
    simpa using hh
  · intro hp x v
    apply nonneg_of_mul_nonneg_right _ ha
    rw [h]
    exact add_nonneg (sq_nonneg _) (hp v)

lemma psd_zero {n : ℕ} {A : Kernel} (hs : Sym (n+1) A) (ha : A 0 0 = 0) :
    PSD (n+1) A ↔ (∀ i < n, A 0 (i+1) = 0) ∧ PSD n (submatrix A) := by
  rw [test_first]
  simp only [form_first hs, ha, zero_mul, zero_add]
  constructor
  · intro hp
    refine ⟨?_, fun v => by simpa using hp 0 v⟩
    intro i hi
    let v : ℕ → ℝ := fun j => if i = j then 1 else 0
    have hr : row n A v = A 0 (i+1) := by
      simp [row, v, hi]
    by_contra hn
    have hr' : row n A v ≠ 0 := by rwa [hr]
    have hh := hp (-(form n (submatrix A) v + 1)/(2*row n A v)) v
    rw [show 2 * (-(form n (submatrix A) v + 1)/(2*row n A v)) * row n A v =
        -(form n (submatrix A) v + 1) by field_simp] at hh
    linarith
  · rintro ⟨hr,hp⟩ x v
    have h : row n A v = 0 := sum_eq_zero fun i hi => by rw [hr i (mem_range.mp hi), zero_mul]
    simpa [h] using hp v

lemma psd_pivot {n : ℕ} {A : Kernel} (hs : Sym (n+1) A) (hp : PSD (n+1) A) :
    0 ≤ A 0 0 := by
  have h := hp (first 1 (fun _ => 0))
  rw [form_first hs] at h
  simpa [row, form] using h

end RealRootedOrderOne

/-! ## Division-free elimination on finite tables -/

namespace RealRootedOrderOne
open Finset

abbrev Grid := List (List W)
def entry (A : Grid) (i j : ℕ) := atW (A.getD i []) j
def reals (A : Grid) : Kernel := fun i j => ((entry A i j).1 : ℝ)
def GGrid (A : ℕ → Grid) := ∀ i j, Good (fun t => entry (A t) i j)
def square (n : ℕ) (f : ℕ → ℕ → W) : Grid := tab n fun i => tab n (f i)

lemma entry_sq {n i j : ℕ} (f : ℕ → ℕ → W) (hi : i < n) (hj : j < n) :
    entry (square n f) i j = f i j := by
  simp only [entry, square, tab_at, if_pos hi, atW_tab, if_pos hj]

lemma good_sq (n : ℕ) {f : ℕ → ℕ → ℕ → W}
    (hf : ∀ i j, Good (fun t => f t i j)) : GGrid fun t => square n (f t) := by
  intro i j
  by_cases hi : i < n
  · simp only [entry, square, tab_at, if_pos hi]
    exact good_tab n (w := fun t => f t i) (hf i) j
  · simp only [entry, square, tab_at, if_neg hi]
    exact good_lit 0

lemma psd_congr {A B : Kernel} {n : ℕ} (h : ∀ i < n, ∀ j < n, A i j = B i j) :
    PSD n A ↔ PSD n B := by
  have hf : form n A = form n B := by
    funext v
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [h i (mem_range.mp hi) j (mem_range.mp hj)]
  simp only [PSD, hf]

def nextGrid (n : ℕ) (A : Grid) : Grid :=
  square n fun i j =>
    select (entry A 0 0)
      (minus (times (entry A 0 0) (entry A (i+1) (j+1)))
        (times (entry A 0 (i+1)) (entry A 0 (j+1))))
      (entry A (i+1) (j+1))

def pivot (n : ℕ) (A : Grid) : W :=
  select (entry A 0 0) (lit 1) (both (zeroTest (entry A 0 0))
    (allW n fun i => zeroTest (entry A 0 (i+1))))

lemma grid_pos {n : ℕ} {A : Grid} (ha : 0 < reals A 0 0) :
    ∀ i < n, ∀ j < n, reals (nextGrid n A) i j = schur (reals A) i j := by
  have ha' : 0 < (entry A 0 0).1 := by unfold reals at ha; exact_mod_cast ha
  intro i hi j hj
  rw [reals, nextGrid, entry_sq _ hi hj]
  simp [select, ha', minus, times, schur, reals]

lemma grid_neg {n : ℕ} {A : Grid} (ha : ¬0 < reals A 0 0) :
    ∀ i < n, ∀ j < n, reals (nextGrid n A) i j = submatrix (reals A) i j := by
  have ha' : ¬0 < (entry A 0 0).1 := by unfold reals at ha; exact_mod_cast ha
  intro i hi j hj
  rw [reals, nextGrid, entry_sq _ hi hj]
  simp [select, ha', submatrix, reals]

lemma grid_sym {n : ℕ} {A : Grid} (h : Sym (n+1) (reals A)) :
    Sym n (reals (nextGrid n A)) := by
  intro i hi j hj
  have he := h (i+1) (by omega) (j+1) (by omega)
  by_cases ha : 0 < reals A 0 0
  · rw [grid_pos ha i hi j hj, grid_pos ha j hj i hi, schur, schur, he]
    ring
  · rw [grid_neg ha i hi j hj, grid_neg ha j hj i hi]
    exact he

lemma grid_psd {n : ℕ} {A : Grid} (h : Sym (n+1) (reals A)) :
    PSD (n+1) (reals A) ↔ 0 < (pivot n A).1 ∧ PSD n (reals (nextGrid n A)) := by
  by_cases ha : 0 < reals A 0 0
  · rw [psd_pos h ha, psd_congr (grid_pos ha)]
    have ha' : 0 < (entry A 0 0).1 := by unfold reals at ha; exact_mod_cast ha
    simp [pivot, select, ha', lit]
  · rw [psd_congr (grid_neg ha)]
    have ha' : ¬0 < (entry A 0 0).1 := by unfold reals at ha; exact_mod_cast ha
    simp only [pivot, select, if_neg ha', pos_both, pos_zeroTest, pos_allW]
    by_cases hz : reals A 0 0 = 0
    · rw [psd_zero h hz]
      simp [reals] at hz ⊢
      simp [hz]
    · have hn : ¬ PSD (n+1) (reals A) := fun hp =>
        hz (le_antisymm (le_of_not_gt ha) (psd_pivot h hp))
      simp [reals] at hz
      simp [hn,hz]

def stage (n : ℕ) (A : Grid) (k : ℕ) : Grid × W :=
  Nat.rec (A, lit 1)
    (fun i s => (nextGrid (n-(i+1)) s.1, both s.2 (pivot (n-(i+1)) s.1))) k

def psdTest (n : ℕ) (A : Grid) : W := (stage n A n).2

lemma stage_spec {n : ℕ} {A : Grid} (h : Sym n (reals A)) (k : ℕ) (hk : k ≤ n) :
    Sym (n-k) (reals (stage n A k).1) ∧
    (PSD n (reals A) ↔ 0 < (stage n A k).2.1 ∧ PSD (n-k) (reals (stage n A k).1)) := by
  induction k with
  | zero => simpa [stage, lit] using h
  | succ k ih =>
    obtain ⟨hs,hp⟩ := ih (by omega)
    rw [show n-k = (n-(k+1))+1 by omega] at hs hp
    rw [hp, grid_psd hs]
    refine ⟨grid_sym hs, ?_⟩
    rw [← and_assoc, ← pos_both]
    rfl

lemma psdTest_spec {n : ℕ} {A : Grid} (h : Sym n (reals A)) :
    0 < (psdTest n A).1 ↔ PSD n (reals A) := by
  have hh : ∀ B, PSD 0 B := by simp [PSD, form]
  simpa [psdTest, hh] using (stage_spec h n le_rfl).2.symm

lemma good_next {A : ℕ → Grid} (h : GGrid A) (n : ℕ) : GGrid fun t => nextGrid n (A t) := by
  apply good_sq
  intro i j
  exact (h 0 0).branch (((h 0 0).mul (h _ _)).sub ((h 0 _).mul (h 0 _))) (h _ _)

lemma good_pivot {A : ℕ → Grid} (h : GGrid A) (n : ℕ) : Good fun t => pivot n (A t) :=
  (h 0 0).branch (good_lit 1) ((h 0 0).zeroTest.both
    (good_all n (w := fun t i => zeroTest (entry (A t) 0 (i+1))) (fun i => (h 0 (i+1)).zeroTest)))

lemma good_psd {A : ℕ → Grid} (h : GGrid A) (n : ℕ) : Good fun t => psdTest n (A t) := by
  have hs (k : ℕ) : GGrid (fun t => (stage n (A t) k).1) ∧
      Good (fun t => (stage n (A t) k).2) := by
    induction k with
    | zero => exact ⟨h, good_lit 1⟩
    | succ k ih => exact ⟨good_next ih.1 (n-(k+1)), ih.2.both (good_pivot ih.1 (n-(k+1)))⟩
  exact (hs n).2
end RealRootedOrderOne

/-! ## Primitive recursiveness of symmetric elimination -/

namespace RealRootedOrderOne.PR
variable {α : Type} [Primcodable α]
variable {A : α → Grid} {i j n : α → ℕ}

theorem entry' (hA : Primrec A) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => entry (A a) (i a) (j a)) :=
  atW'.comp ((Primrec.list_getD []).comp hA hi) hj

theorem square' {f : α → ℕ → ℕ → W} (hn : Primrec n)
    (hf : Primrec (fun p : (α × ℕ) × ℕ => f p.1.1 p.1.2 p.2)) :
    Primrec (fun a => square (n a) (f a)) :=
  tab' hn (tab' (hn.comp .fst) hf.to₂).to₂

theorem next' : Primrec₂ nextGrid := by
  refine (square' (f := fun p : ℕ × Grid => fun i j =>
    select (entry p.2 0 0)
      (minus (times (entry p.2 0 0) (entry p.2 (i+1) (j+1)))
        (times (entry p.2 0 (i+1)) (entry p.2 0 (j+1))))
      (entry p.2 (i+1) (j+1))) .fst ?_).to₂
  have hA : Primrec (fun p : ((ℕ × Grid) × ℕ) × ℕ => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp .fst)
  have hi : Primrec (fun p : ((ℕ × Grid) × ℕ) × ℕ => p.1.2+1) :=
    Primrec.nat_add.comp (Primrec.snd.comp .fst) (.const 1)
  have hj : Primrec (fun p : ((ℕ × Grid) × ℕ) × ℕ => p.2+1) :=
    Primrec.nat_add.comp .snd (.const 1)
  have ha := entry' hA (.const 0) (.const 0)
  have hd := entry' hA hi hj
  exact select' ha (minus'.comp (times'.comp ha hd)
    (times'.comp (entry' hA (.const 0) hi) (entry' hA (.const 0) hj))) hd

theorem pivot' : Primrec₂ pivot := by
  have ha : Primrec (fun p : ℕ × Grid => entry p.2 0 0) :=
    entry' .snd (.const 0) (.const 0)
  have hr := all' (n := fun p : ℕ × Grid => p.1) (w := fun p i => zeroTest (entry p.2 0 (i+1))) .fst
    (zeroTest'.comp (entry' (Primrec.snd.comp .fst) (.const 0)
      (Primrec.nat_add.comp .snd (.const 1)))).to₂
  exact (select' ha (.const (lit 1)) (both'.comp (zeroTest'.comp ha) hr)).to₂

theorem psd' : Primrec₂ psdTest := by
  let f (p : ℕ × Grid) (q : ℕ × Grid × W) :=
    (nextGrid (p.1-(q.1+1)) q.2.1, both q.2.2 (pivot (p.1-(q.1+1)) q.2.1))
  have hk : Primrec (fun p : (ℕ × Grid) × ℕ × Grid × W => p.1.1-(p.2.1+1)) :=
    Primrec.nat_sub.comp (Primrec.fst.comp .fst)
      (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 1))
  have hA : Primrec (fun p : (ℕ × Grid) × ℕ × Grid × W => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have hf : Primrec₂ f :=
    ((next'.comp hk hA).pair (both'.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
      (pivot'.comp hk hA))).to₂
  exact (Primrec.snd.comp (Primrec.nat_rec' (h := f) .fst
    (Primrec.snd.pair (.const (lit 1))) hf)).to₂
end RealRootedOrderOne.PR

/-! ## Hermite's criterion via interpolation on the distinct scaled roots -/

namespace RealRootedOrderOne
open Polynomial Finset
open scoped ComplexConjugate
noncomputable section

def cform (n : ℕ) (A : Kernel) (v : ℕ → ℂ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, conj (v i) * (A i j : ℂ) * v j

def series (n : ℕ) (v : ℕ → ℂ) (z : ℂ) := ∑ i ∈ range n, v i * z^i

lemma real_cform (n : ℕ) (A : Kernel) (v : ℕ → ℂ) :
    (cform n A v).re = form n A (fun i => (v i).re) + form n A (fun i => (v i).im) := by
  simp only [cform, Complex.re_sum, form, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [Complex.mul_re, Complex.mul_im]

lemma psd_cform (n : ℕ) (A : Kernel) :
    PSD n A ↔ ∀ v, 0 ≤ (cform n A v).re := by
  constructor
  · intro h v
    rw [real_cform]
    exact add_nonneg (h _) (h _)
  · intro h v
    have hh := h (fun i => (v i : ℂ))
    rw [real_cform] at hh
    simpa [form] using hh

variable {ι : Type} [Fintype ι]
variable {n : ℕ} {A : Kernel} {g : ι → ℂ}

def Moments (n : ℕ) (A : Kernel) (g : ι → ℂ) :=
  ∀ i < n, ∀ j < n, (A i j : ℂ) = ∑ r, (g r)^(i+j)

lemma Moments.sym (h : Moments n A g) : Sym n A := by
  intro i hi j hj
  apply Complex.ofReal_injective
  rw [h i hi j hj, h j hj i hi, Nat.add_comm i j]

lemma Moments.form (h : Moments n A g) (v : ℕ → ℂ) :
    cform n A v = ∑ r, conj (series n v (conj (g r))) * series n v (g r) := by
  unfold cform
  rw [sum_comm]
  simp only [series, map_sum, map_mul, map_pow, starRingEnd_apply, star_star, sum_mul, mul_sum]
  rw [sum_comm (s := univ) (t := range n)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s := univ) (t := range n)]
  apply sum_congr rfl
  intro j hj
  rw [h j (mem_range.mp hj) i (mem_range.mp hi), mul_sum, sum_mul]
  apply sum_congr rfl
  intro r _
  rw [pow_add]
  ring

lemma interpolate_nonreal (hn : Fintype.card ι < n) (g : ι → ℂ) (r : ι)
    (hr : conj (g r) ≠ g r) :
    ∃ v : ℕ → ℂ, (∑ s, conj (series n v (conj (g s))) * series n v (g s)).re < 0 := by
  classical
  let S := insert (conj (g r)) (univ.image g)
  let u : ℂ → ℂ := fun z => if z = g r then 1 else if z = conj (g r) then -1 else 0
  let p := Lagrange.interpolate S id u
  have hs : ∀ s, g s ∈ S := fun s => mem_insert_of_mem (mem_image_of_mem g (mem_univ s))
  have hc : conj (g r) ∈ S := mem_insert_self _ _
  have hinj : Set.InjOn (id : ℂ → ℂ) S := Set.injOn_id _
  have hp : ∀ z ∈ S, p.eval z = u z :=
    fun z hz => Lagrange.eval_interpolate_at_node u hinj hz
  have hcard : S.card ≤ n :=
    (card_insert_le _ _).trans (Nat.succ_le_of_lt (lt_of_le_of_lt
      (card_image_le.trans (le_of_eq card_univ)) hn))
  have hp0 : p ≠ 0 := by
    intro h
    have hh := hp (g r) (hs r)
    simp [h,u] at hh
  have hd : p.natDegree < n := (natDegree_lt_iff_degree_lt hp0).mpr
    ((Lagrange.degree_interpolate_lt u hinj).trans_le (by exact_mod_cast hcard))
  refine ⟨p.coeff, ?_⟩
  have he : ∀ z, series n p.coeff z = p.eval z :=
    fun z => (Polynomial.eval_eq_sum_range' hd z).symm
  simp only [Complex.re_sum, he]
  have h1 : p.eval (g r) = 1 := by simp [hp _ (hs r), u]
  have h2 : p.eval (conj (g r)) = -1 := by simp [hp _ hc, u, hr]
  refine sum_neg' ?_ ⟨r, mem_univ _, by simp [h1,h2]⟩
  intro s _
  by_cases h : g s = g r
  · simp [h,h1,h2]
  by_cases h' : g s = conj (g r)
  · simp [h',h1,h2]
  have h0 : p.eval (g s) = 0 := by simp [hp _ (hs s), u, h, h']
  simp [h0]

theorem hermite (hn : Fintype.card ι < n) (h : Moments n A g) :
    PSD n A ↔ ∀ r, (g r).im = 0 := by
  rw [psd_cform]
  constructor
  · intro hp r
    apply Complex.conj_eq_iff_im.mp
    by_contra hr
    obtain ⟨v,hv⟩ := interpolate_nonreal hn g r hr
    rw [← h.form] at hv
    exact hv.not_ge (hp v)
  · intro hr v
    rw [h.form, Complex.re_sum]
    apply sum_nonneg
    intro r _
    rw [Complex.conj_eq_iff_im.mpr (hr r), Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact sq_nonneg _

end
end RealRootedOrderOne

/-! ## Newton's identities after scaling by the leading coefficient -/

namespace RealRootedOrderOne
open Polynomial Finset
noncomputable section

variable {ι : Type} [Fintype ι]
def mom (g : ι → ℂ) (k : ℕ) : ℂ := ∑ r, (g r)^k

lemma newton_unscaled (g : ι → ℂ) (k : ℕ) :
    mom g (k+1) = (-1)^(k+1+1) * ((k+1 : ℕ) : ℂ) * (univ.val.map g).esymm (k+1) -
      ∑ j ∈ range k, (-1)^(j+1) * (univ.val.map g).esymm (j+1) * mom g (k-j) := by
  have e := congrArg (MvPolynomial.aeval g)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum ι ℂ (k+1) (by omega))
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at e
  unfold mom
  rw [e]
  congr 1
  symm
  refine sum_bij (fun j _ => (j+1,k-j)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo]
    have := mem_range.mp hj
    omega
  · intro j _ l _ h
    exact Nat.succ.inj (congrArg Prod.fst h)
  · rintro ⟨i,j⟩ h
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at h
    exact ⟨i-1, mem_range.mpr (by omega), Prod.ext (by simp; omega) (by simp; omega)⟩
  · intro j _
    rfl

def backCoeff (p : ℂ[X]) (i : ℕ) :=
  if i ≤ p.natDegree then p.coeff (p.natDegree-i) else 0

lemma backCoeff_eq (p : ℂ[X]) (i : ℕ) :
    backCoeff p i = p.leadingCoeff * (-1)^i * p.roots.esymm i := by
  by_cases hi : i ≤ p.natDegree
  · rw [backCoeff, if_pos hi, Polynomial.coeff_eq_esymm_roots_of_splits
        (IsAlgClosed.splits p) (Nat.sub_le _ _), Nat.sub_sub_self hi]
  · have h : p.roots.card < i := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
      omega
    simp [backCoeff, hi, Multiset.esymm, Multiset.powersetCard_eq_empty i h]

def scale (p : ℂ[X]) (g : ι → ℂ) := fun r => p.leadingCoeff * g r

lemma scale_mom (p : ℂ[X]) (g : ι → ℂ) (k : ℕ) :
    mom (scale p g) k = p.leadingCoeff^k * mom g k := by
  simp [mom, scale, mul_pow, mul_sum]

lemma newton_scaled (p : ℂ[X]) (g : ι → ℂ) (hg : univ.val.map g = p.roots) (k : ℕ) :
    mom (scale p g) (k+1) =
      -(((k+1 : ℕ) : ℂ) * (backCoeff p (k+1) * p.leadingCoeff^k)) -
      ∑ j ∈ range k, (backCoeff p (j+1) * p.leadingCoeff^j) * mom (scale p g) (k-j) := by
  rw [scale_mom, newton_unscaled, hg, mul_sub, mul_sum]
  congr 1
  · rw [backCoeff_eq, pow_succ (-1:ℂ) (k+1), pow_succ p.leadingCoeff k]
    ring
  · apply sum_congr rfl
    intro j hj
    rw [backCoeff_eq, scale_mom, pow_succ p.leadingCoeff k]
    have he : p.leadingCoeff^k = p.leadingCoeff^j * p.leadingCoeff^(k-j) := by
      rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hj).le]
    rw [he]
    ring

end
end RealRootedOrderOne

/-! ## Coefficient lists, the actual degree, and the moment recurrence -/

namespace RealRootedOrderOne
open Polynomial Finset

noncomputable def pol (l : List W) : ℂ[X] :=
  ∑ i ∈ range l.length, C ((atW l i).1 : ℂ) * X^i

lemma coeff_pol (l : List W) (i : ℕ) : (pol l).coeff i = ((atW l i).1 : ℂ) := by
  rw [pol, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split
  · rfl
  · rename_i h
    rw [atW, List.getD_eq_default _ _ (le_of_not_gt h)]
    simp [lit]

def degreeOK (n d : ℕ) (l : List W) :=
  both (bnot (zeroTest (atW l d))) (allW n fun i =>
    if d < i then zeroTest (atW l i) else lit 1)

lemma degreeOK_spec (l : List W) (d : ℕ) :
    0 < (degreeOK l.length d l).1 ↔ pol l ≠ 0 ∧ (pol l).natDegree = d := by
  simp only [degreeOK, pos_both, pos_bnot, pos_zeroTest, pos_allW]
  constructor
  · rintro ⟨h1,h2⟩
    have h : (pol l).coeff d ≠ 0 := by simpa [coeff_pol] using h1
    refine ⟨fun hp => h (by simp [hp]), natDegree_eq_of_le_of_coeff_ne_zero ?_ h⟩
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_pol]
    by_cases hil : i < l.length
    · simpa [hi] using h2 i hil
    · rw [atW, List.getD_eq_default _ _ (le_of_not_gt hil)]
      simp [lit]
  · rintro ⟨hp,rfl⟩
    constructor
    · have hh := Polynomial.leadingCoeff_ne_zero.mpr hp
      rw [← Polynomial.coeff_natDegree, coeff_pol] at hh
      simpa using hh
    · intro i _
      split
      · rename_i hi
        have hh := Polynomial.coeff_eq_zero_of_natDegree_lt hi
        simpa [coeff_pol] using hh
      · simp [lit]

lemma degree_bound {l : List W} (h : pol l ≠ 0) : (pol l).natDegree < l.length := by
  by_contra! hn
  have hh := Polynomial.leadingCoeff_ne_zero.mpr h
  rw [← Polynomial.coeff_natDegree, coeff_pol, atW, List.getD_eq_default _ _ hn] at hh
  simp [lit] at hh

def wt (l : List W) (d j : ℕ) :=
  times (if j+1 ≤ d then atW l (d-(j+1)) else lit 0) (powW (atW l d) j)

def nextMom (l : List W) (d k : ℕ) (v : List W) : W :=
  minus (minus (lit 0) (times (valN (k+1)) (wt l d k)))
    (sumW k fun j => times (wt l d j) (atW v (k-j)))

def moments (l : List W) (d k : ℕ) : List W :=
  Nat.rec [valN d] (fun j v => v ++ [nextMom l d j v]) k

lemma moments_len (l : List W) (d k : ℕ) : (moments l d k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (moments l d k ++ [_]).length = _
    simp [ih]

lemma wt_val (l : List W) (d : ℕ) (hd : (pol l).natDegree = d) (j : ℕ) :
    ((wt l d j).1 : ℂ) = backCoeff (pol l) (j+1) * (pol l).leadingCoeff^j := by
  rw [wt, times, backCoeff, ← coeff_natDegree, hd]
  simp only [powW_val, Int.cast_mul, Int.cast_pow, coeff_pol]
  split <;> simp [lit]

variable {ι : Type} [Fintype ι]
lemma nextMom_val (l : List W) (g : ι → ℂ) (hg : univ.val.map g = (pol l).roots)
    (d : ℕ) (hd : (pol l).natDegree = d) (k : ℕ) (v : List W)
    (hv : ∀ i ≤ k, ((atW v i).1 : ℂ) = mom (scale (pol l) g) i) :
    ((nextMom l d k v).1 : ℂ) = mom (scale (pol l) g) (k+1) := by
  rw [newton_scaled (pol l) g hg k]
  simp only [nextMom, minus, times, valN, lit, sumW_val, Int.cast_sub, Int.cast_neg,
    Int.cast_mul, Int.cast_natCast, zero_sub, Int.cast_sum, wt_val l d hd]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [hv (k-j) (Nat.sub_le _ _)]

lemma moments_val (l : List W) (g : ι → ℂ) (hg : univ.val.map g = (pol l).roots)
    (d : ℕ) (hd : (pol l).natDegree = d) (k : ℕ) :
    ∀ i ≤ k, ((atW (moments l d k) i).1 : ℂ) = mom (scale (pol l) g) i := by
  induction k with
  | zero =>
    intro i hi
    have ht : Fintype.card ι = d := by
      have hc := congrArg Multiset.card hg
      rw [← (IsAlgClosed.splits (pol l)).natDegree_eq_card_roots, hd] at hc
      simpa using hc
    have : i = 0 := by omega
    subst i
    change ((valN d).1 : ℂ) = _
    simp [valN,lit,mom,ht]
  | succ k ih =>
    intro i hi
    change (((moments l d k ++ [nextMom l d k (moments l d k)]).getD i (lit 0)).1 : ℂ) = _
    by_cases h : i ≤ k
    · rw [List.getD_append _ _ _ _ (by rw [moments_len]; omega)]
      exact ih i h
    · have h' : i = k+1 := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by rw [moments_len]), moments_len, Nat.sub_self]
      exact nextMom_val l g hg d hd k _ ih

end RealRootedOrderOne

/-! ## Bounds and primitive recursion for the moment recurrence -/

namespace RealRootedOrderOne
variable {l : ℕ → List W}

lemma good_degree (hl : GList l) (n d : ℕ) : Good fun t => degreeOK n d (l t) := by
  apply Good.both (hl d).zeroTest.bnot
  apply good_all
  intro i
  by_cases h : d < i
  · simp only [if_pos h]
    exact (hl i).zeroTest
  · simp only [if_neg h]
    exact good_lit 1

lemma good_wt (hl : GList l) (d j : ℕ) : Good fun t => wt (l t) d j := by
  unfold wt
  apply Good.mul _ ((hl d).pow j)
  by_cases h : j+1 ≤ d
  · simp only [if_pos h]
    exact hl _
  · simp only [if_neg h]
    exact good_lit 0

lemma good_nextMom (hl : GList l) {v : ℕ → List W} (hv : GList v) (d k : ℕ) :
    Good fun t => nextMom (l t) d k (v t) := by
  unfold nextMom
  apply Good.sub ((good_lit 0).sub ((good_lit (k+1 : ℕ)).mul (good_wt hl d k)))
  apply good_sum
  intro j
  exact (good_wt hl d j).mul (hv (k-j))

lemma good_moments (hl : GList l) (d k : ℕ) : GList fun t => moments (l t) d k := by
  induction k with
  | zero =>
    intro i
    by_cases h : i = 0
    · subst i
      exact good_lit d
    · have he (t : ℕ) : atW (moments (l t) d 0) i = lit 0 :=
        List.getD_eq_default _ _ (by rw [moments_len]; omega)
      simp only [he]
      exact good_lit 0
  | succ k ih =>
    intro i
    by_cases h : i ≤ k
    · have he (t : ℕ) : atW (moments (l t) d (k+1)) i = atW (moments (l t) d k) i :=
        List.getD_append (moments (l t) d k) [_] _ _ (by rw [moments_len]; omega)
      simp only [he]
      exact ih i
    by_cases h' : i = k+1
    · subst i
      have he (t : ℕ) : atW (moments (l t) d (k+1)) (k+1) =
          nextMom (l t) d k (moments (l t) d k) := by
        change (moments (l t) d k ++ [_]).getD (k+1) _ = _
        rw [List.getD_append_right _ _ _ _ (by rw [moments_len]), moments_len, Nat.sub_self]
        rfl
      simp only [he]
      exact good_nextMom hl ih d k
    · have he (t : ℕ) : atW (moments (l t) d (k+1)) i = lit 0 :=
        List.getD_eq_default _ _ (by rw [moments_len]; omega)
      simp only [he]
      exact good_lit 0

namespace PR
variable {α : Type} [Primcodable α]
variable {n d j k : α → ℕ} {u v : α → List W}

theorem degree' (hn : Primrec n) (hd : Primrec d) (hu : Primrec u) :
    Primrec (fun a => degreeOK (n a) (d a) (u a)) := by
  have hh : Primrec₂ (fun a i => if d a < i then zeroTest (atW (u a) i) else lit 1) :=
    (Primrec.ite (Primrec.nat_lt.comp (hd.comp .fst) .snd)
      (zeroTest'.comp (atW'.comp (hu.comp .fst) .snd)) (.const (lit 1))).to₂
  exact both'.comp (bnot'.comp (zeroTest'.comp (atW'.comp hu hd))) (all' hn hh)

theorem wt' (hu : Primrec u) (hd : Primrec d) (hj : Primrec j) :
    Primrec (fun a => wt (u a) (d a) (j a)) := by
  have hs := Primrec.nat_add.comp hj (.const 1)
  exact times'.comp (Primrec.ite (Primrec.nat_le.comp hs hd)
    (atW'.comp hu (Primrec.nat_sub.comp hd hs)) (.const (lit 0))) (pow'.comp (atW'.comp hu hd) hj)

theorem nextMom' (hu : Primrec u) (hd : Primrec d) (hk : Primrec k) (hv : Primrec v) :
    Primrec (fun a => nextMom (u a) (d a) (k a) (v a)) := by
  have hh : Primrec₂ (fun a j => times (wt (u a) (d a) j) (atW (v a) (k a-j))) :=
    (times'.comp (wt' (hu.comp .fst) (hd.comp .fst) .snd)
      (atW'.comp (hv.comp .fst) (Primrec.nat_sub.comp (hk.comp .fst) .snd))).to₂
  exact minus'.comp (minus'.comp (.const (lit 0))
    (times'.comp (valN'.comp (Primrec.nat_add.comp hk (.const 1))) (wt' hu hd hk))) (sum' hk hh)

theorem moments' (hu : Primrec u) (hd : Primrec d) (hk : Primrec k) :
    Primrec (fun a => moments (u a) (d a) (k a)) := by
  let f (a : α) (p : ℕ × List W) := p.2 ++ [nextMom (u a) (d a) p.1 p.2]
  have hf : Primrec₂ f :=
    (Primrec.list_concat.comp (Primrec.snd.comp .snd)
      (nextMom' (hu.comp .fst) (hd.comp .fst) (Primrec.fst.comp .snd)
        (Primrec.snd.comp .snd))).to₂
  exact Primrec.nat_rec' hk (Primrec.list_cons.comp (valN'.comp hd) (.const [])) hf
end PR
end RealRootedOrderOne

/-! ## Testing one integer polynomial, including the zero polynomial -/

namespace RealRootedOrderOne
open Polynomial Finset

def hankel (l : List W) (d : ℕ) :=
  square (d+1) fun i j => atW (moments l d (d+d)) (i+j)

def rrTest (n : ℕ) (l : List W) :=
  anyW n fun d => both (degreeOK n d l) (psdTest (d+1) (hankel l d))

def RR (f : ℂ → ℂ) := ∀ z, f z = 0 → z.im = 0

lemma hankel_correct (l : List W) (d : ℕ) (hp : pol l ≠ 0) (hd : (pol l).natDegree = d) :
    0 < (psdTest (d+1) (hankel l d)).1 ↔ RR (fun z => (pol l).eval z) := by
  classical
  let g : (pol l).roots → ℂ := fun r => r.1
  have hg : univ.val.map g = (pol l).roots := Multiset.map_univ_coe _
  have hn : Fintype.card (pol l).roots < d+1 := by
    rw [Multiset.card_coe, ← (IsAlgClosed.splits (pol l)).natDegree_eq_card_roots, hd]
    omega
  have hm : Moments (d+1) (reals (hankel l d)) (scale (pol l) g) := by
    intro i hi j hj
    rw [reals, hankel, entry_sq _ hi hj, Complex.ofReal_intCast]
    exact moments_val l g hg d hd (d+d) (i+j) (by omega)
  rw [psdTest_spec hm.sym, hermite hn hm]
  have hc : (atW l d).1 ≠ 0 := by
    have hh := Polynomial.leadingCoeff_ne_zero.mpr hp
    rw [← Polynomial.coeff_natDegree, hd, coeff_pol] at hh
    simpa using hh
  have he (r : (pol l).roots) : (scale (pol l) g r).im = 0 ↔ (g r).im = 0 := by
    rw [scale, ← Polynomial.coeff_natDegree, hd, coeff_pol]
    simp [Complex.mul_im, hc]
  simp only [he]
  have hm' (z : ℂ) : (pol l).eval z = 0 ↔ ∃ r, g r = z := by
    rw [← Polynomial.IsRoot.def, ← Polynomial.mem_roots hp]
    exact (show z ∈ (pol l).roots ↔ ∃ r, g r = z by
      conv => lhs; rw [← hg]
      simp [Multiset.mem_map])
  constructor
  · intro h z hz
    obtain ⟨r,rfl⟩ := (hm' z).mp hz
    exact h r
  · intro h r
    exact h _ ((hm' _).mpr ⟨r,rfl⟩)

theorem rrTest_correct (l : List W) :
    0 < (rrTest l.length l).1 ↔ RR (fun z => (pol l).eval z) := by
  simp only [rrTest, pos_anyW, pos_both, degreeOK_spec]
  constructor
  · rintro ⟨d,_,⟨hp,hd⟩,h⟩
    exact (hankel_correct l d hp hd).mp h
  · intro hr
    have hp : pol l ≠ 0 := by
      intro hp
      simpa using hr Complex.I (by simp [hp])
    exact ⟨_,degree_bound hp, ⟨hp,rfl⟩, (hankel_correct l _ hp rfl).mpr hr⟩

lemma good_rr {l : ℕ → List W} (hl : GList l) (n : ℕ) :
    Good fun t => rrTest n (l t) := by
  unfold rrTest
  apply good_any
  intro d
  apply Good.both (good_degree hl _ _)
  apply good_psd
  unfold hankel
  apply good_sq
  intro i j
  exact good_moments hl d (d+d) (i+j)

namespace PR
variable {α : Type} [Primcodable α] {u : α → List W} {d n : α → ℕ}

theorem hankel' (hu : Primrec u) (hd : Primrec d) :
    Primrec (fun a => hankel (u a) (d a)) := by
  have hm := moments' hu hd (Primrec.nat_add.comp hd hd)
  exact square' (f := fun a i j => atW (moments (u a) (d a) (d a+d a)) (i+j))
    (Primrec.nat_add.comp hd (.const 1))
    (atW'.comp (hm.comp (Primrec.fst.comp .fst)) (Primrec.nat_add.comp (Primrec.snd.comp .fst) .snd))

theorem rr' : Primrec₂ rrTest := by
  have h : Primrec₂ (fun p : ℕ × List W => fun d =>
      both (degreeOK p.1 d p.2) (psdTest (d+1) (hankel p.2 d))) :=
    (both'.comp (degree' (Primrec.fst.comp .fst) .snd (Primrec.snd.comp .fst))
      (psd'.comp (Primrec.nat_add.comp .snd (.const 1))
        (hankel' (Primrec.snd.comp .fst) .snd))).to₂
  exact (any' .fst h).to₂

end PR
end RealRootedOrderOne

/-! ## Clearing the input denominators with a single positive integer -/

namespace RealRootedOrderOne
open OMA.S_mo_486445 Finset Polynomial

def width (a : CoeffCode) := a.foldr (fun p n => p.length + n) 0
def rowDen (p : PolyCode) := p.foldr (fun r d => (r.2+1)*d) 1
def den (a : CoeffCode) := a.foldr (fun p d => rowDen p * d) 1

def cleared (D : ℕ) (r : RatCode) := times (lit r.1) (valN (D/(r.2+1)))

def column (a : CoeffCode) (D t i : ℕ) :=
  a.foldr (fun p u => plus (cleared D (p.getD i (0,0))) (times (clock t) u)) (lit 0)

def coefficients (a : CoeffCode) (t : ℕ) :=
  tab (width a) (column a (den a) t)

lemma rowDen_pos (p : PolyCode) : 0 < rowDen p := by
  induction p with
  | nil => exact Nat.zero_lt_one
  | cons x p ih => exact Nat.mul_pos (Nat.succ_pos x.2) ih

lemma den_pos (a : CoeffCode) : 0 < den a := by
  induction a with
  | nil => exact Nat.zero_lt_one
  | cons p a ih => exact Nat.mul_pos (rowDen_pos p) ih

lemma rowDen_dvd (p : PolyCode) (i : ℕ) : (p.getD i (0,0)).2 + 1 ∣ rowDen p := by
  induction p generalizing i with
  | nil => simp
  | cons x p ih =>
    change _ ∣ (x.2+1) * rowDen p
    cases i with
    | zero => exact dvd_mul_right _ _
    | succ i => exact dvd_mul_of_dvd_right (ih i) _

lemma cleared_val (D : ℕ) (r : RatCode) (h : r.2+1 ∣ D) :
    ((cleared D r).1 : ℂ) = (D : ℂ) * rationalValue r := by
  have hn : (↑r.2 + 1 : ℂ) ≠ 0 := by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (by omega)
  have hd : (↑(D/(r.2+1)) : ℂ) * (↑r.2 + 1) = (D : ℂ) := by
    rw [← Nat.cast_succ, ← Nat.cast_mul, Nat.div_mul_cancel h]
  simp only [cleared, times, lit, valN, Int.cast_mul, Int.cast_natCast, rationalValue,
    ← mul_div_assoc]
  apply (eq_div_iff hn).mpr
  rw [mul_assoc, hd, mul_comm]

lemma poly_expansion (p : PolyCode) (z : ℂ) (n : ℕ) (hn : p.length ≤ n) :
    ∑ i ∈ range n, rationalValue (p.getD i (0,0)) * z^i = polyValue p z := by
  induction p generalizing n with
  | nil => simp [rationalValue, polyValue]
  | cons x p ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
      rw [sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ,
        ← mul_assoc, ← sum_mul, ih n hn]
      change polyValue p z * z + rationalValue x = rationalValue x + z * polyValue p z
      ring

lemma column_expansion (a : CoeffCode) (D t : ℕ) (z : ℂ) (n : ℕ)
    (hd : den a ∣ D) (hn : width a ≤ n) :
    ∑ i ∈ range n, ((column a D t i).1 : ℂ) * z^i = (D : ℂ) * coefficient a t z := by
  induction a with
  | nil => simp [column, lit, coefficient]
  | cons p a ih =>
    change rowDen p * den a ∣ D at hd
    change p.length + width a ≤ n at hn
    have hrow : rowDen p ∣ D := (dvd_mul_right _ _).trans hd
    have hrest : den a ∣ D := (dvd_mul_left _ _).trans hd
    have he (i : ℕ) : ((column (p::a) D t i).1 : ℂ) =
        (D : ℂ) * rationalValue (p.getD i (0,0)) + (t : ℂ) * ((column a D t i).1 : ℂ) := by
      change (↑((cleared D (p.getD i (0,0))).1 + (t : ℤ) * (column a D t i).1) : ℂ) = _
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast,
        cleared_val _ _ ((rowDen_dvd p i).trans hrow)]
    simp only [he, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    rw [poly_expansion p z n (by omega), ih hrest (by omega)]
    change _ = (D : ℂ) * (polyValue p z + (t : ℂ) * coefficient a t z)
    ring

lemma coefficients_eval (a : CoeffCode) (t : ℕ) (z : ℂ) :
    (pol (coefficients a t)).eval z = (den a : ℂ) * coefficient a t z := by
  rw [pol, Polynomial.eval_finsetSum, coefficients, tab_len,
    ← column_expansion a (den a) t z (width a) (dvd_refl _) le_rfl]
  apply sum_congr rfl
  intro i hi
  rw [atW_tab, if_pos (mem_range.mp hi)]
  simp

lemma good_column (a : CoeffCode) (D i : ℕ) : Good fun t => column a D t i := by
  induction a with
  | nil => exact good_lit 0
  | cons p a ih =>
    have h : Good (fun _ => cleared D (p.getD i (0,0))) :=
      (good_lit _).mul (good_lit _)
    exact h.add (good_clock.mul ih)

lemma good_coefficients (a : CoeffCode) : GList (coefficients a) :=
  good_tab (width a) (w := column a (den a)) (good_column a (den a))

end RealRootedOrderOne

/-! ## A finite test for all integer times starting at two -/

namespace RealRootedOrderOne
open OMA.S_mo_486445

def test (a : CoeffCode) (t : ℕ) := rrTest (width a) (coefficients a t)
def sweep (a : CoeffCode) := allW ((test a 0).2+1) fun i => test a (i+2)
def Safe (a : CoeffCode) := ∀ n : ℕ, RR (coefficient a (n+2))

lemma test_spec (a : CoeffCode) (t : ℕ) : 0 < (test a t).1 ↔ RR (coefficient a t) := by
  have hl : (coefficients a t).length = width a := tab_len _ _
  rw [test, ← hl, rrTest_correct]
  have hd : (den a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (den_pos a).ne'
  simp [RR, coefficients_eval, hd]

theorem sweep_spec (a : CoeffCode) : 0 < (sweep a).1 ↔ Safe a := by
  have h : Good (test a) := good_rr (good_coefficients a) (width a)
  rw [sweep, pos_allW]
  constructor
  · intro hp n
    rw [← test_spec]
    by_cases hn : n < (test a 0).2+1
    · exact hp n hn
    · exact (h.large (n+2) (by omega)).mpr
        ((h.large ((test a 0).2+2) (by omega)).mp (hp (test a 0).2 (by omega)))
  · intro hs n _
    exact (test_spec _ _).mpr (hs n)

namespace PR

theorem width' : Primrec width :=
  Primrec.list_foldr (h := fun _ : CoeffCode => fun v : PolyCode × ℕ => v.1.length + v.2)
    .id (.const 0) (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)).to₂

theorem rowDen' : Primrec rowDen :=
  Primrec.list_foldr (h := fun _ : PolyCode => fun v : RatCode × ℕ => (v.1.2+1)*v.2)
    .id (.const 1) (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp .snd)) (.const 1))
      (Primrec.snd.comp .snd)).to₂

theorem den' : Primrec den :=
  Primrec.list_foldr (h := fun _ : CoeffCode => fun v : PolyCode × ℕ => rowDen v.1 * v.2)
    .id (.const 1) (Primrec.nat_mul.comp (rowDen'.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)).to₂

theorem cleared' : Primrec₂ cleared :=
  (times'.comp (lit'.comp (Primrec.fst.comp .snd)) (valN'.comp
    (Primrec.nat_div.comp .fst (Primrec.nat_add.comp (Primrec.snd.comp .snd) (.const 1))))).to₂

theorem column' {α : Type} [Primcodable α] {u : α → CoeffCode} {d t i : α → ℕ}
    (hu : Primrec u) (hd : Primrec d) (ht : Primrec t) (hi : Primrec i) :
    Primrec (fun a => column (u a) (d a) (t a) (i a)) := by
  let f (a : α) (v : PolyCode × W) :=
    plus (cleared (d a) (v.1.getD (i a) (0,0))) (times (clock (t a)) v.2)
  have hf : Primrec₂ f :=
    (plus'.comp (cleared'.comp (hd.comp .fst)
      ((Primrec.list_getD (0,0)).comp (Primrec.fst.comp .snd) (hi.comp .fst)))
      (times'.comp (clock'.comp (ht.comp .fst)) (Primrec.snd.comp .snd))).to₂
  exact Primrec.list_foldr hu (.const (lit 0)) hf

theorem coefficients' : Primrec₂ coefficients := by
  have he : Primrec (fun p : (CoeffCode × ℕ) × ℕ => p.1.1) := Primrec.fst.comp .fst
  exact (tab' (width'.comp .fst)
    (column' he (den'.comp he) (Primrec.snd.comp .fst) .snd).to₂).to₂

theorem test' : Primrec₂ test :=
  (rr'.comp (width'.comp .fst) (coefficients'.comp .fst .snd)).to₂

theorem sweep' : Primrec sweep :=
  all' (Primrec.nat_add.comp (Primrec.snd.comp (test'.comp .id (.const 0))) (.const 1))
    (test'.comp .fst (Primrec.nat_add.comp .snd (.const 2))).to₂

theorem safe' : PrimrecPred Safe :=
  (positive.comp (Primrec.fst.comp sweep')).of_eq sweep_spec

end PR
end RealRootedOrderOne

/-! ## First-order sequences and the input syntax in the reduction -/

namespace RealRootedOrderOne
open OMA.S_mo_486445

def init (D : Input) := D.1.getD 0 []
def lag (D : Input) := D.2.getD 0 []

lemma follows_one {D : Input} (ho : D.2.length = 1) (P : ℕ → ℂ → ℂ) :
    follows D P ↔
      (∀ z, P 0 z = polyValue (init D) z) ∧
      ∀ n z, P (n+1) z = coefficient (lag D) (n+2) z * P n z := by
  obtain ⟨u,v⟩ := D
  change v.length = 1 at ho
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ho
  simp [follows, init, lag]

noncomputable def sequence (D : Input) (n : ℕ) (z : ℂ) : ℂ :=
  Nat.rec (polyValue (init D) z) (fun k x => coefficient (lag D) (k+2) z * x) n

lemma follows_sequence {D : Input} (ho : D.2.length = 1) : follows D (sequence D) :=
  (follows_one ho _).mpr ⟨fun _ => rfl, fun _ _ => rfl⟩

lemma input_iff {D : Input} (ho : D.2.length = 1) :
    (Safe [init D] ∧ Safe (lag D)) ↔
      ∀ P, follows D P → ∀ n z, P n z = 0 → z.im = 0 := by
  have he (n : ℕ) (z : ℂ) : coefficient [init D] n z = polyValue (init D) z := by
    simp [coefficient]
  constructor
  · rintro ⟨hi,hl⟩ P hp n z
    obtain ⟨h0,hs⟩ := (follows_one ho P).mp hp
    induction n with
    | zero =>
      rw [h0, ← he (0+2)]
      exact hi 0 z
    | succ n ih =>
      rw [hs, mul_eq_zero]
      exact fun h => h.elim (hl n z) ih
  · intro h
    have ht := h (sequence D) (follows_sequence ho)
    constructor
    · intro n z hz
      rw [he] at hz
      exact ht 0 z hz
    · intro n z hz
      apply ht (n+1) z
      change coefficient (lag D) (n+2) z * sequence D n z = 0
      rw [hz, zero_mul]

namespace PR
theorem init' : Primrec init :=
  (Primrec.list_getD []).comp .fst (.const 0)
theorem lag' : Primrec lag :=
  (Primrec.list_getD []).comp .snd (.const 0)

/- The excluded syntax is recognized by reconstruction as in the reduction by @bigdegenenergy. -/
theorem excluded : PrimrecPred fun D : Input =>
    ∃ a b c : RatCode, D = ([ [c, (1,0)] ], [ [ [b,(1,0)], [a] ] ]) := by
  let read (i : ℕ) (D : Input) := ((lag D).getD i []).getD 0 (0,0)
  let c (D : Input) := (init D).getD 0 (0,0)
  have hr (i : ℕ) : Primrec (read i) := (Primrec.list_getD (0,0)).comp
    ((Primrec.list_getD []).comp lag' (.const i)) (.const 0)
  have hc : Primrec c := (Primrec.list_getD (0,0)).comp init' (.const 0)
  have hs {α : Type} [Primcodable α] {f : Input → α} (hf : Primrec f) :
      Primrec (fun D => [f D]) := Primrec.list_cons.comp hf (.const [])
  have hm {f : Input → RatCode} (hf : Primrec f) :
      Primrec (fun D => [f D,(1,0)]) := Primrec.list_cons.comp hf (.const _)
  have hb := (hs (hm hc)).pair (hs (Primrec.list_cons.comp (hm (hr 0)) (hs (hs (hr 1)))))
  apply (Primrec.eq.comp .id hb).of_eq
  intro D
  constructor
  · exact fun h => ⟨read 1 D, read 0 D, c D, h⟩
  · rintro ⟨a,b,x,rfl⟩
    rfl

theorem complete : PrimrecPred fun D : Input =>
    D.2.length = 1 ∧ D.1.length = 1 ∧
    (¬ ∃ a b c : RatCode, D = ([ [c, (1,0)] ], [ [ [b,(1,0)], [a] ] ])) ∧
    ∀ P, follows D P → ∀ n z, P n z = 0 → z.im = 0 := by
  have ho : PrimrecPred (fun D : Input => D.2.length = 1) :=
    Primrec.eq.comp (Primrec.list_length.comp .snd) (.const 1)
  have hi : PrimrecPred (fun D : Input => D.1.length = 1) :=
    Primrec.eq.comp (Primrec.list_length.comp .fst) (.const 1)
  have hs : PrimrecPred (fun D => Safe [init D] ∧ Safe (lag D)) :=
    (safe'.comp (Primrec.list_cons.comp init' (.const []))).and (safe'.comp lag')
  apply (ho.and (hi.and (excluded.not.and hs))).of_eq
  intro D
  constructor
  · rintro ⟨o,i,e,h⟩
    exact ⟨o,i,e, (input_iff o).mp h⟩
  · rintro ⟨o,i,e,h⟩
    exact ⟨o,i,e, (input_iff o).mpr h⟩

end PR
end RealRootedOrderOne

theorem OMA.solution : OMA.R_mo_486445_R1.H2 := by
  obtain ⟨f,hf⟩ := RealRootedOrderOne.PR.complete
  exact ⟨f, hf.to_comp⟩
