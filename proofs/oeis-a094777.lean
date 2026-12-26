import OMAStatements.S_oeis_a094777
import Mathlib

/-!
# Counting legal Go positions

We prove the conjecture of Tromp and Farnebäck with p = 319/320.
The integer checks use kernel reduction. The following modules give the
interpolation, derivative estimates, exact recursion and limiting argument.
The proof of count_square identifies our finite count with the catalogue
definition, including the path-of-length-zero case.

The statement is credited to @max-otc and the source sequence is OEIS A094777.
-/

/- OeisA094777.Grid -/
/-!
Integer verification of the finite part of the contraction lemma.
The two scales are multiples of all denominators of a,b and u,v,
respectively. All operations in the check are on natural numbers.
-/

namespace OeisA094777.Grid

def abScale : Nat := 144 * 8^16
def uvScale : Nat := 27 * 8^4

def incL : List Nat := [226, 111, 56, 0]
def incP : List Nat := [363, 229, 114, 114]

def increments (k m : Nat) : List Nat :=
  List.replicate m 363 ++ List.replicate m 229 ++ List.replicate k 226 ++
  List.replicate (2*m) 114 ++ List.replicate k 111 ++
  List.replicate k 56 ++ List.replicate k 0

/-- Given a knot q and a value x in the same scale, the result is the
piecewise-linear interpolant in that scale. -/
def interp (x : Nat) : Nat → Nat → List Nat → Nat
  | _, w, [] => x*w
  | q, w, d :: ds =>
    let p := q*7/8
    if Nat.ble p x then x*w + 7*(q-x)*d
    else interp x p (w+d) ds

def J (e : Bool) (x b : Nat) : Nat :=
  if e then interp x b 180 incP else interp x b 186 incL

def knots : Nat → Nat → List Nat
  | q, 0 => [q]
  | q, n+1 => q :: knots (q*7/8) n

def squares : List Nat := (List.range 13).map fun i => i*i*(abScale/144)

def axis (k m lo : Nat) : List (Nat × Nat) :=
  let xs := (lo :: squares ++ knots abScale (4*(k+m))).eraseDups
  (xs.filter (Nat.ble lo)).map fun x =>
    (x, interp x abScale (186*k+180*m) (increments k m))

def contacts (lo : Nat) : List (Nat × Nat) :=
  let xs := (lo :: knots uvScale 4).eraseDups
  (xs.filter (Nat.ble lo)).map fun x => (x, J true x uvScale)

def gap (x y : Nat) := (x-y)+(y-x)

def vertex (e : Bool) (a ca b cb u cu v cv : Nat) : Bool :=
  let d := abScale + a + b
  let s := abScale*uvScale + a*u + b*v
  let lhs := (a*cu+b*cv)*d + ca*gap (u*d) s + cb*gap (v*d) s
  Nat.ble (100*lhs) (99*d*J e s (d*uvScale))

def row (e : Bool) (k m : Nat) : Bool :=
  let n := 3 - k + e.toNat - m
  let A := axis k m 0
  let B := axis k n (if n == 0 then abScale / 2^k else 0)
  let U := contacts (uvScale - (uvScale/3^k) * 2^k)
  let V := if e then contacts 0 else [(uvScale, 0)]
  A.all fun (a, ca) => B.all fun (b, cb) =>
    U.all fun (u, cu) => V.all fun (v, cv) =>
      vertex e a ca b cb u cu v cv

set_option maxHeartbeats 150000000 in
/-- Every allowed parameter triple satisfies the integer vertex test. -/
theorem allRows (e : Bool) (k m : Nat) (h : k + m ≤ 3)
    (hp : e = true → 0 < k + m) : row e k m = true := by
  have l00 : row false 0 0 = true := by decide +kernel
  have l01 : row false 0 1 = true := by decide +kernel
  have l02 : row false 0 2 = true := by decide +kernel
  have l03 : row false 0 3 = true := by decide +kernel
  have l10 : row false 1 0 = true := by decide +kernel
  have l11 : row false 1 1 = true := by decide +kernel
  have l12 : row false 1 2 = true := by decide +kernel
  have l20 : row false 2 0 = true := by decide +kernel
  have l21 : row false 2 1 = true := by decide +kernel
  have l30 : row false 3 0 = true := by decide +kernel
  have p01 : row true 0 1 = true := by decide +kernel
  have p02 : row true 0 2 = true := by decide +kernel
  have p03 : row true 0 3 = true := by decide +kernel
  have p10 : row true 1 0 = true := by decide +kernel
  have p11 : row true 1 1 = true := by decide +kernel
  have p12 : row true 1 2 = true := by decide +kernel
  have p20 : row true 2 0 = true := by decide +kernel
  have p21 : row true 2 1 = true := by decide +kernel
  have p30 : row true 3 0 = true := by decide +kernel
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  cases e <;> simp at hp <;> rcases hk with rfl | rfl | rfl | rfl <;>
    rcases hm with rfl | rfl | rfl | rfl
  all_goals first
    | solve | simp only [l00, l01, l02, l03, l10, l11, l12, l20, l21, l30,
                         p01, p02, p03, p10, p11, p12, p20, p21, p30]
    | omega

end OeisA094777.Grid

/- OeisA094777.Curves -/
/-!
Real interpolation of the two tables. The successive slopes increase as the
argument moves left. A supporting line at each point will let us interpolate
upper bounds, including at the knots. J_real checks the change of scale.
-/

noncomputable section
namespace Go94
open OeisA094777.Grid

def curve (q : ℝ) (w : ℕ) : List ℕ → ℝ → ℝ
  | [], x => x*w
  | d::ds, x => if q*7/8 ≤ x then x*w + 7*(q-x)*d
                 else curve (q*7/8) (w+d) ds x

def Shape (ds : List ℕ) : Prop := ds.Pairwise (· ≥ ·)

theorem curve_end (q : ℝ) (hq : 0 ≤ q) (w : ℕ) (ds : List ℕ) :
    curve q w ds q = q*w := by
  cases ds with
  | nil => rfl
  | cons d ds => simp [curve, show q*7/8 ≤ q by linarith]

theorem curve_low {q x : ℝ} (hx : 0 ≤ x) (h : x ≤ q) (w : ℕ) (ds : List ℕ) :
    x*w ≤ curve q w ds x := by
  induction ds generalizing q w with
  | nil => exact le_rfl
  | cons d ds ih =>
    rw [curve]
    split
    · exact le_add_of_nonneg_right (by have := sub_nonneg.mpr h; positivity)
    · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right w d) hx)
        (ih (by linarith) (w+d))

theorem curve_support (w cap : ℕ) (ds : List ℕ) (hs : Shape ds)
    (hb : ∀ d ∈ ds, d ≤ cap) {q x : ℝ} (hx : 0 ≤ x) (h : x ≤ q) :
    ∃ b : ℝ, (w : ℝ) - 7*cap ≤ b ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ q → curve q w ds y ≤ curve q w ds x + b*(y-x) := by
  induction ds generalizing w cap q x with
  | nil =>
    refine ⟨w, by simp, ?_⟩
    intro y _ _
    simp only [curve]
    exact le_of_eq (by ring)
  | cons d ds ih =>
    obtain ⟨hds,hp⟩ := List.pairwise_cons.mp hs
    have hd : (d : ℝ) ≤ cap := by exact_mod_cast hb d (by simp)
    have ht : 0 ≤ q*7/8 := by linarith
    have he := curve_end _ ht (w+d) ds
    push_cast at he
    by_cases htop : q*7/8 ≤ x
    · refine ⟨w - 7*(d : ℝ), by linarith, ?_⟩
      intro y hy hq
      rw [curve,curve,if_pos htop]
      split
      · exact le_of_eq (by ring)
      · rename_i hl
        obtain ⟨b,hb',hs'⟩ := ih (w+d) d hp hds ht le_rfl
        have ha := hs' y hy (le_of_not_ge hl)
        rw [he] at ha
        push_cast at hb'
        nlinarith [mul_nonneg (show 0 ≤ b - (w - 7*(d : ℝ)) by linarith) (show 0 ≤ q*7/8-y by linarith)]
    · obtain ⟨b,hb',hs'⟩ := ih (w+d) d hp hds hx (le_of_not_ge htop)
      push_cast at hb'
      refine ⟨b, by linarith, ?_⟩
      intro y hy hq
      rw [curve,curve,if_neg htop]
      split
      · rename_i ht'
        have ha := hs' _ ht le_rfl
        rw [he] at ha
        nlinarith [mul_nonneg (show 0 ≤ b - (w - 7*(d : ℝ)) by linarith) (sub_nonneg.mpr ht')]
      · exact hs' y hy (by linarith)

theorem curve_cont {q : ℝ} (hq : 0 ≤ q) (w : ℕ) (ds : List ℕ) :
    Continuous (curve q w ds) := by
  induction ds generalizing q w with
  | nil => change Continuous (fun x : ℝ => x*w); fun_prop
  | cons d ds ih =>
    change Continuous (fun x : ℝ => if q*7/8 ≤ x then x*w + 7*(q-x)*d
                        else curve (q*7/8) (w+d) ds x)
    apply Continuous.if_le (by fun_prop) (ih (by positivity) _) continuous_const continuous_id
    intro x h
    change q*7/8 = x at h
    subst x
    rw [curve_end _ (by positivity)]
    push_cast
    ring

def rate (e : Bool) : ℝ → ℝ :=
  if e then curve 1 180 incP else curve 1 186 incL

def charge (k m : ℕ) := curve 1 (186*k+180*m) (increments k m)

theorem rate_cont (e) : Continuous (rate e) := by
  unfold rate
  split <;> apply curve_cont <;> norm_num

theorem rate_low (e) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : x ≤ rate e x := by
  unfold rate
  split <;> refine le_trans ?_ (curve_low hx h _ _) <;> norm_num <;> linarith

theorem charge_nn {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) (k m : ℕ) : 0 ≤ charge k m x :=
  le_trans (by positivity) (curve_low hx h _ _)

def HasLine (f : ℝ → ℝ) : Prop :=
  ∀ x, 0 ≤ x → x ≤ 1 → ∃ a b : ℝ, f x = a+b*x ∧ ∀ y, 0 ≤ y → y ≤ 1 → f y ≤ a+b*y

theorem curve_line (w : ℕ) (ds : List ℕ) (hs : Shape ds) :
    HasLine (curve 1 w ds) := by
  intro x hx h
  obtain ⟨b,_,g⟩ := curve_support w ds.sum ds hs
    (fun _ hd => List.single_le_sum (fun a _ => Nat.zero_le a) _ hd) hx h
  refine ⟨curve 1 w ds x - b*x,b,by ring,?_⟩
  intro y hy hq
  exact (g y hy hq).trans_eq (by ring)

theorem rate_line (e) : HasLine (rate e) := by
  unfold rate
  split <;> apply curve_line <;> unfold Shape <;> decide

theorem charge_line (k m : ℕ) (h : k+m ≤ 4) : HasLine (charge k m) := by
  apply curve_line
  have good : ∀ i j : Fin 5, i.val+j.val ≤ 4 →
      (increments i.val j.val).Pairwise (· ≥ ·) := by decide
  exact good ⟨k,by omega⟩ ⟨m,by omega⟩ h

theorem next_knot {q n : ℕ} (hv : 8^(n+1) ∣ q) :
    8^n ∣ q*7/8 ∧ ((q*7/8 : ℕ) : ℝ) = (q : ℝ)*7/8 := by
  have h : 8*8^n ∣ q*7 := dvd_mul_of_dvd_left (by rwa [mul_comm, ← pow_succ]) _
  have hd : 8 ∣ q*7 := dvd_trans (dvd_mul_right _ _) h
  exact ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr h, by rw [Nat.cast_div hd (by norm_num)]; norm_num⟩

theorem interp_real {s q x : ℕ} {r t : ℝ} (hs : 0 < (s:ℝ)) (hr : (q:ℝ) = s*r)
    (ht : (x:ℝ) = s*t) (hx : x ≤ q) (w : ℕ) (ds : List ℕ)
    (hv : 8^ds.length ∣ q) :
    (interp x q w ds : ℝ) = s * curve r w ds t := by
  induction ds generalizing q r w with
  | nil => simp [interp,curve,ht,mul_assoc]
  | cons d ds ih =>
    have ⟨hd,hq⟩ := next_knot hv
    have hh : ((q*7/8:ℕ):ℝ) = s*(r*7/8) := by rw [hq,hr]; ring
    have he : (q*7/8 ≤ x) ↔ r*7/8 ≤ t := by
      rw [← Nat.cast_le (α := ℝ),hh,ht,mul_le_mul_iff_right₀ hs]
    rw [curve,interp]
    simp only [Nat.ble_eq,he]
    split
    · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hx,hr,ht]
      push_cast
      ring
    · exact ih hh (le_of_not_ge (mt he.mp (by assumption))) (w+d) hd

theorem J_real {s x : ℕ} {t : ℝ} (hs : 0 < (s:ℝ)) (ht : (x:ℝ) = s*t)
    (hx : x ≤ s) (hv : 8^4 ∣ s) (e : Bool) :
    (J e x s : ℝ) = s * rate e t := by
  unfold J rate
  split <;> exact interp_real hs (mul_one _).symm ht hx _ _ hv

theorem inc_len (k m : ℕ) : (increments k m).length = 4*(k+m) := by
  simp only [increments,List.length_append,List.length_replicate]
  omega

def mix (t a b : ℝ) := (1-t)*a+t*b

theorem mix_mem {t a b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    mix t a b ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨u,v⟩ := ht
  obtain ⟨w,x⟩ := ha
  obtain ⟨y,z⟩ := hb
  unfold mix
  constructor <;> nlinarith

theorem mix_mono {t a b c d : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hac : a ≤ c) (hbd : b ≤ d) : mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hbd ht.1)

theorem mix_bound {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a ≤ mix t a b ∧ mix t a b ≤ b := by
  unfold mix
  constructor <;> nlinarith [ht.1,ht.2]

theorem chord_le {f : ℝ → ℝ} (hf : HasLine f) {a b t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    mix t (f a) (f b) ≤ f (mix t a b) := by
  have hh := mix_mem ht ha hb
  obtain ⟨p,q,h,g⟩ := hf _ hh.1 hh.2
  exact (mix_mono ht (g a ha.1 ha.2) (g b hb.1 hb.2)).trans_eq
    (by rw [h]; unfold mix; ring)

theorem curve_tail (q : ℝ) (hq : 0 ≤ q) (w d : ℕ) (ds : List ℕ) (x : ℝ)
    (h : x ≤ q*7/8) :
    curve q w (d::ds) x = curve (q*7/8) (w+d) ds x := by
  rw [curve]
  split
  · have he : x = q*7/8 := by linarith
    rw [he,curve_end _ (by positivity)]
    push_cast
    ring
  · rfl

theorem curve_mix {s q : ℕ} {r a b t : ℝ} (hs : 0 < (s:ℝ))
    (hr : (q:ℝ) = s*r) (w : ℕ) (ds : List ℕ) (hv : 8^ds.length ∣ q)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (sep : ∀ z ∈ knots q ds.length, (z:ℝ) ≤ s*a ∨ s*b ≤ (z:ℝ)) :
    curve r w ds (mix t a b) = mix t (curve r w ds a) (curve r w ds b) := by
  induction ds generalizing w q r with
  | nil => simp only [curve,mix]; ring
  | cons d ds ih =>
    obtain ⟨hd,hq⟩ := next_knot hv
    have hh : ((q*7/8:ℕ):ℝ) = s*(r*7/8) := by rw [hq,hr]; ring
    have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right (hr ▸ (Nat.cast_nonneg q : (0:ℝ) ≤ q)) hs
    have hm := mix_bound hab ht
    have hm' : q*7/8 ∈ knots q (d::ds).length := by
      simp only [List.length_cons,knots,List.mem_cons]
      right
      cases ds.length <;> simp [knots]
    rcases sep _ hm' with ha | hb
    · rw [hh,mul_le_mul_iff_right₀ hs] at ha
      rw [curve,curve,curve,if_pos ha,if_pos (ha.trans hab),if_pos (ha.trans hm.1)]
      unfold mix
      ring
    · rw [hh,mul_le_mul_iff_right₀ hs] at hb
      rw [curve_tail r hr0 _ _ _ _ (hm.2.trans hb),curve_tail r hr0 _ _ _ _ (hab.trans hb),
          curve_tail r hr0 _ _ _ _ hb]
      refine ih hh (w+d) hd ?_
      intro z hz
      exact sep _ (by simp only [List.length_cons,knots,List.mem_cons]; exact Or.inr hz)

end Go94
end

/- OeisA094777.Segments -/
/-!
A cell records the exact chord through a point of a piecewise linear graph.
On the product axes the additional square grid controls the variance of the
two endpoints. The last lemma handles one further factor in a product.
-/

noncomputable section
namespace Go94
open OeisA094777.Grid

def Point (f : ℝ → ℝ) (s : ℕ) (L : List (ℕ × ℕ)) (x : ℝ) : Prop :=
  x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ i j : ℕ, (i,j) ∈ L ∧ (i:ℝ) = s*x ∧ (j:ℝ) = s*f x

def Cell (f : ℝ → ℝ) (G : ℝ → Prop) (var : Bool) (x : ℝ) : Prop :=
  ∃ a b t : ℝ, G a ∧ G b ∧ t ∈ Set.Icc (0:ℝ) 1 ∧ x = mix t a b ∧
    f x = mix t (f a) (f b) ∧ (var = true → (b-x)*(x-a) ≤ x/144)

theorem knot_max (q n : ℕ) : q ∈ knots q n ∧ ∀ x ∈ knots q n, x ≤ q := by
  induction n generalizing q with
  | zero => simp [knots]
  | succ n ih =>
    simp only [knots,List.mem_cons,forall_eq_or_imp,true_or,true_and]
    refine ⟨le_rfl, ?_⟩
    intro x hx
    exact (ih _).2 x hx |>.trans (by omega)

theorem squared_point (i : ℕ) (hi : i ≤ 12) :
    ∃ z ∈ squares, (z:ℝ) = abScale * ((i:ℝ)/12)^2 := by
  refine ⟨i*i*(abScale/144), List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,?_⟩
  norm_num [abScale]
  ring

theorem squares_all : ∀ z ∈ squares, z ≤ abScale := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have hh : i*i ≤ 144 := Nat.mul_le_mul (by simpa using (Nat.le_of_lt_succ (List.mem_range.mp hi)))
      (by simpa using (Nat.le_of_lt_succ (List.mem_range.mp hi)))
  exact le_trans (Nat.mul_le_mul_right _ hh) (Nat.mul_div_le _ _)

theorem sq_variance {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hal : a ≤ x) (hxb : x ≤ b)
    (h : ∀ i : ℕ, i ≤ 12 → ((i:ℝ)/12)^2 ≤ a ∨ b ≤ ((i:ℝ)/12)^2) :
    (b-x)*(x-a) ≤ x/144 := by
  by_cases hab : b ≤ a
  · have he := le_antisymm hal (hxb.trans hab)
    rw [he.symm]
    simpa using (div_nonneg ha (show (0:ℝ) ≤ 144 by norm_num))
  let S := Finset.filter (fun i : ℕ => ((i:ℝ)/12)^2 ≤ a) (Finset.range 13)
  have hn : S.Nonempty := ⟨0,by simp [S,ha]⟩
  let i := S.max' hn
  obtain ⟨hm,hi⟩ := Finset.mem_filter.mp (show i ∈ S from S.max'_mem hn)
  have hlt : i < 12 := by
    have : i < 13 := Finset.mem_range.mp hm
    by_contra h'
    have he : i = 12 := by omega
    rw [he] at hi
    norm_num at hi
    linarith
  have hj := (h (i+1) hlt).resolve_left (fun h' =>
    Nat.not_succ_le_self i (Finset.le_max' S (i+1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),h'⟩)))
  push_cast at hj
  refine le_trans (mul_le_mul (sub_le_sub_right hj x) (sub_le_sub_left hi x)
    (sub_nonneg.mpr hal) (sub_nonneg.mpr (hxb.trans hj))) ?_
  nlinarith only [sq_nonneg (x - (i:ℝ)/12 * ((i:ℝ)+1)/12)]

theorem make_cell {s lo : ℕ} {E : List ℕ} {x : ℝ} {v : Bool}
    (hs : 0 < (s:ℝ)) (hlo : (lo:ℝ) ≤ s*x) (hx : x ≤ 1)
    (htop : s ∈ E)
    (hv : v = true → ∀ i : ℕ, i ≤ 12 → ∃ z ∈ E, (z:ℝ) = s*((i:ℝ)/12)^2)
    (f : ℝ → ℝ) (P : ℝ → Prop)
    (hP : ∀ z ∈ lo :: E, lo ≤ z → z ≤ s → P (z / (s:ℝ)))
    (hcurve : ∀ a b t : ℝ, a ≤ b → t ∈ Set.Icc (0:ℝ) 1 →
      (∀ z ∈ E, (z:ℝ) ≤ s*a ∨ s*b ≤ z) →
      f (mix t a b) = mix t (f a) (f b)) :
    Cell f P v x := by
  let T := (lo::E).toFinset
  let A := T.filter fun i : ℕ => (i:ℝ) ≤ s*x
  let B := T.filter fun i : ℕ => s*x ≤ (i:ℝ)
  have hsx : s*x ≤ (s:ℝ) := by nlinarith
  have ha : A.Nonempty := ⟨lo, by simp [A,T,hlo]⟩
  have hb : B.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨by simp [T,htop],hsx⟩⟩
  let i := A.max' ha
  let j := B.min' hb
  obtain ⟨mi,li⟩ := Finset.mem_filter.mp (show i ∈ A from A.max'_mem ha)
  obtain ⟨mj,lj⟩ := Finset.mem_filter.mp (show j ∈ B from B.min'_mem hb)
  have hi : lo ≤ i := Finset.le_max' _ _ (by simp [A,T,hlo])
  have ij : i ≤ j := by exact_mod_cast li.trans lj
  have hj : j ≤ s := Finset.min'_le B s (Finset.mem_filter.mpr ⟨by simp [T,htop],hsx⟩)
  let a := i/(s:ℝ)
  let b := j/(s:ℝ)
  have ha' : s*a = (i:ℝ) := mul_div_cancel₀ _ hs.ne'
  have hb' : s*b = (j:ℝ) := mul_div_cancel₀ _ hs.ne'
  have ax : a ≤ x := (mul_le_mul_iff_right₀ hs).mp (ha' ▸ li)
  have xb : x ≤ b := (mul_le_mul_iff_right₀ hs).mp (hb' ▸ lj)
  have sep : ∀ z ∈ E, (z:ℝ) ≤ s*a ∨ s*b ≤ z := by
    intro z hz
    have hm : z ∈ T := by simp [T,hz]
    rw [ha',hb']
    rcases le_total (z:ℝ) (s*x) with h | h
    · exact Or.inl (Nat.cast_le.mpr (Finset.le_max' A z (Finset.mem_filter.mpr ⟨hm,h⟩)))
    · exact Or.inr (Nat.cast_le.mpr (Finset.min'_le B z (Finset.mem_filter.mpr ⟨hm,h⟩)))
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ x = mix t a b := by
    rcases (ax.trans xb).eq_or_lt with h|h
    · exact ⟨0,by norm_num,by simp [mix,le_antisymm ax (xb.trans h.ge)]⟩
    · refine ⟨(x-a)/(b-a),⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith : 0 < b-a)).mpr (by linarith)⟩,?_⟩
      unfold mix
      field_simp
      ring
  refine ⟨a,b,t,hP i (List.mem_toFinset.mp mi) hi (ij.trans hj),
    hP j (List.mem_toFinset.mp mj) (hi.trans ij) hj,ht,he,he ▸ ?_,?_⟩
  · exact hcurve a b t (ax.trans xb) ht sep
  · intro hv'
    refine sq_variance (by unfold a; positivity) ((div_le_one hs).mpr (by exact_mod_cast hj)) ax xb ?_
    intro n hn
    obtain ⟨z,hz,h⟩ := hv hv' n hn
    simpa only [h,mul_le_mul_iff_right₀ hs] using sep z hz

theorem ab_pos : 0 < (abScale:ℝ) := by exact_mod_cast (show 0 < abScale by decide)
theorem uv_pos : 0 < (uvScale:ℝ) := by exact_mod_cast (show 0 < uvScale by decide)

theorem scale_div {s : ℕ} (h : 8^16 ∣ s) {k m : ℕ} (hkm : k + m ≤ 4) :
    8^(increments k m).length ∣ s := by
  rw [inc_len]
  exact dvd_trans (pow_dvd_pow 8 (by omega)) h

theorem ab_div : 8^16 ∣ abScale := by decide
theorem uv_div : 8^4 ∣ uvScale := by decide

theorem axis_cell {k m lo : ℕ} (hkm : k+m ≤ 4) {x : ℝ} (hx : x ≤ 1)
    (hlo : (lo:ℝ) ≤ abScale*x) :
    Cell (charge k m) (Point (charge k m) abScale (axis k m lo)) true x := by
  have hd := scale_div ab_div hkm
  refine make_cell (E := squares ++ knots abScale (4*(k+m))) ab_pos hlo hx
    (List.mem_append_right _ (knot_max _ _).1) ?_ _ _ ?_ ?_
  · intro _ i hi
    obtain ⟨z,hz,g⟩ := squared_point i hi
    exact ⟨z,List.mem_append_left _ hz,g⟩
  · intro z hz hl hu
    have eq : (z:ℝ) = abScale*(z/(abScale:ℝ)) := (mul_div_cancel₀ _ ab_pos.ne').symm
    refine ⟨⟨by have := ab_pos; positivity, (div_le_one ab_pos).mpr (by exact_mod_cast hu)⟩,z,
      interp z abScale (186*k+180*m) (increments k m), ?_,eq,
      interp_real ab_pos (mul_one _).symm eq hu _ _ hd⟩
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hz,
      Nat.ble_eq_true_of_le hl⟩,rfl⟩
  · intro a b t hab ht sep
    refine curve_mix ab_pos (mul_one _).symm _ _ hd hab ht ?_
    intro z hz
    rw [inc_len] at hz
    exact sep z (List.mem_append_right _ hz)

def alone (e : Bool) (lo : ℕ) : List (ℕ × ℕ) :=
  if e then contacts lo
  else ((lo :: knots uvScale 4).eraseDups.filter (Nat.ble lo)).map
    fun x => (x,J false x uvScale)

theorem single_cell (e : Bool) {lo : ℕ} {x : ℝ} (hx : x ≤ 1)
    (hlo : (lo:ℝ) ≤ uvScale*x) :
    Cell (rate e) (Point (rate e) uvScale (alone e lo)) false x := by
  refine make_cell (E := knots uvScale 4) uv_pos hlo hx
    (knot_max _ _).1 (by simp) _ _ ?_ ?_
  · intro z hz hl hu
    have eq : (z:ℝ) = uvScale*(z/(uvScale:ℝ)) := (mul_div_cancel₀ _ uv_pos.ne').symm
    refine ⟨⟨by have := uv_pos; positivity,(div_le_one uv_pos).mpr (by exact_mod_cast hu)⟩,z,
      J e z uvScale,?_,eq,J_real uv_pos eq hu uv_div e⟩
    have hm := List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hz,Nat.ble_eq_true_of_le hl⟩
    cases e <;> exact List.mem_map.mpr ⟨z,hm,rfl⟩
  · intro a b t hab ht sep
    unfold rate
    split <;> exact curve_mix uv_pos (mul_one _).symm _ _ uv_div hab ht sep

def pushK (e : Bool) (k : ℕ) : ℕ := if e then k else k+1
def pushM (e : Bool) (m : ℕ) : ℕ := if e then m+1 else m

def productTest (e : Bool) (k m : ℕ) : Bool :=
  (axis k m 0).all fun (x,X) => (alone e 0).all fun (y,Y) =>
    Nat.ble (x*Y + y*X)
      (interp (x*y) (abScale*uvScale) (186*pushK e k + 180*pushM e m)
        (increments (pushK e k) (pushM e m)))

set_option maxHeartbeats 5000000 in
theorem productChecked : ∀ e : Bool, ∀ k m : Fin 4, k.val+m.val ≤ 3 →
    productTest e k.val m.val = true := by decide +kernel

theorem product_vertex {e : Bool} {k m : ℕ} (h : k+m ≤ 3) {x y : ℝ}
    (hx : Point (charge k m) abScale (axis k m 0) x)
    (hy : Point (rate e) uvScale (alone e 0) y) :
    x*rate e y + y*charge k m x ≤ charge (pushK e k) (pushM e m) (x*y) := by
  obtain ⟨⟨_,ux⟩,i,I,hi,xi,xI⟩ := hx
  obtain ⟨⟨_,uy⟩,j,J',hj,yj,yJ⟩ := hy
  have hh : productTest e k m = true := productChecked e ⟨k,by omega⟩ ⟨m,by omega⟩ h
  have hh' := Nat.le_of_ble_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hh _ hi) _ hj)
  have hsum : pushK e k + pushM e m ≤ 4 := by cases e <;> simp [pushK,pushM] <;> omega
  have hpos : 0 < ((abScale*uvScale:ℕ):ℝ) := by
    rw [Nat.cast_mul]; exact mul_pos ab_pos uv_pos
  have hu : i*j ≤ abScale*uvScale := by
    have ha : i ≤ abScale := Nat.cast_le (α := ℝ) |>.mp (by rw [xi]; nlinarith [ab_pos])
    have hb : j ≤ uvScale := Nat.cast_le (α := ℝ) |>.mp (by rw [yj]; nlinarith [uv_pos])
    exact Nat.mul_le_mul ha hb
  have heq : ((i*j:ℕ):ℝ) = ((abScale*uvScale:ℕ):ℝ)*(x*y) := by
    push_cast
    rw [xi,yj]; ring
  have ht := interp_real hpos (mul_one _).symm heq hu
    (186*pushK e k + 180*pushM e m) _ (scale_div (dvd_mul_of_dvd_left ab_div _) hsum)
  have hn := (Nat.cast_le (α := ℝ)).mpr hh'
  rw [ht] at hn
  apply (mul_le_mul_iff_right₀ hpos).mp
  convert hn using 1
  push_cast
  rw [xi,xI,yj,yJ]
  ring
  rfl

theorem prod_mem {x y : ℝ} (a : x ∈ Set.Icc (0:ℝ) 1) (b : y ∈ Set.Icc (0:ℝ) 1) :
    x*y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg a.1 b.1, (mul_le_mul a.2 b.2 b.1 (by norm_num)).trans_eq (by norm_num)⟩

theorem charge_step {e : Bool} {k m : ℕ} (h : k+m ≤ 3) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x*rate e y + y*charge k m x ≤ charge (pushK e k) (pushM e m) (x*y) := by
  have hs : pushK e k + pushM e m ≤ 4 := by cases e <;> simp [pushK,pushM] <;> omega
  have H := charge_line _ _ hs
  have one : ∀ a, Point (charge k m) abScale (axis k m 0) a →
      a*rate e y + y*charge k m a ≤ charge (pushK e k) (pushM e m) (a*y) := by
    intro a ha
    obtain ⟨u,v,t,hu,hv,ht,hx',hf,_⟩ := single_cell e (lo := 0) hy.2
      (by rw [Nat.cast_zero]; exact mul_nonneg uv_pos.le hy.1)
    have g := (mix_mono ht (product_vertex h ha hu) (product_vertex h ha hv)).trans
      (chord_le H ht (prod_mem ha.1 hu.1) (prod_mem ha.1 hv.1))
    rw [hf,hx',show a*mix t u v = mix t (a*u) (a*v) by unfold mix; ring]
    exact le_trans (le_of_eq (by unfold mix; ring)) g
  obtain ⟨a,b,t,ha,hb,ht,hx',hf,_⟩ := axis_cell (k:=k) (m:=m) (lo:=0) (by omega) hx.2
    (by rw [Nat.cast_zero]; exact mul_nonneg ab_pos.le hx.1)
  have g := (mix_mono ht (one a ha) (one b hb)).trans
    (chord_le H ht (prod_mem ha.1 hy) (prod_mem hb.1 hy))
  rw [hf,hx',show mix t a b * y = mix t (a*y) (b*y) by unfold mix; ring]
  exact le_trans (le_of_eq (by unfold mix; ring)) g

end Go94
end

/- OeisA094777.Vertex -/
/-!
Translate the integer test to real variables. The Boolean parameter is true
for a fixed group and false for removing a single mark. The numerator measures
how the four inputs to the weighted average can change.
-/

noncomputable section
namespace Go94
open OeisA094777.Grid

def den (a b : ℝ) := 1+a+b
def avg (a b u v : ℝ) := (1+a*u+b*v) / den a b
def alt (e : Bool) (v : ℝ) := if e then rate true v else 0
def numb (e : Bool) (k m n : ℕ) (a b u v : ℝ) :=
  a*rate true u + b*alt e v + charge k m a * |u-avg a b u v| +
    charge k n b * |v-avg a b u v|
def dec : ℝ := 319/320
def small : ℝ := 99/100

theorem den_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ den a b := by
  unfold den
  linarith

theorem den_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < den a b :=
  lt_of_lt_of_le zero_lt_one (den_one ha hb)

theorem avg_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v) :
    den a b * avg a b u v = 1+a*u+b*v := mul_div_cancel₀ _ (den_pos ha hb).ne'

theorem avg_mem {a b u v : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    avg a b u v ∈ Set.Icc (1/3:ℝ) 1 := by
  have he := den_pos ha.1 hb.1
  unfold avg
  rw [Set.mem_Icc,le_div_iff₀ he,div_le_iff₀ he]
  unfold den
  constructor <;> nlinarith [ha.1,ha.2,hb.1,hb.2,hu.1,hu.2,hv.1,hv.2]

def Range (e : Bool) (k m n : ℕ) : Prop :=
  k+m ≤ 3 ∧ (e = true → 0 < k+m) ∧ n = 3-k+e.toNat-m

def lowB (k n : ℕ) := if n == 0 then abScale / 2^k else 0
def lowU (k : ℕ) := uvScale - (uvScale/3^k) * 2^k
def optV (e : Bool) := if e then contacts 0 else [(uvScale,0)]

theorem vertex_int {e : Bool} {k m n : ℕ} (hr : Range e k m n)
    {a ca b cb u cu v cv : ℕ}
    (ha : (a,ca) ∈ axis k m 0) (hb : (b,cb) ∈ axis k n (lowB k n))
    (hu : (u,cu) ∈ contacts (lowU k)) (hv : (v,cv) ∈ optV e) :
    100*((a*cu+b*cv)*(abScale+a+b)+ca*gap (u*(abScale+a+b)) (abScale*uvScale+a*u+b*v)+
      cb*gap (v*(abScale+a+b)) (abScale*uvScale+a*u+b*v)) ≤
        99*(abScale+a+b)*J e (abScale*uvScale+a*u+b*v) ((abScale+a+b)*uvScale) := by
  rcases hr with ⟨hk,hp,rfl⟩
  have h := allRows e k m hk hp
  have h1 := List.all_eq_true.mp h _ ha
  have h2 := List.all_eq_true.mp h1 _ hb
  have h3 := List.all_eq_true.mp h2 _ hu
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h3 _ hv)

theorem gap_real (a b : ℕ) : (gap a b : ℝ) = |(a : ℝ) - b| := by
  unfold gap
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (by exact sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem vertex_bound {e : Bool} {k m n : ℕ} (hr : Range e k m n)
    {a b u v : ℝ}
    (ha : Point (charge k m) abScale (axis k m 0) a)
    (hb : Point (charge k n) abScale (axis k n (lowB k n)) b)
    (hu : Point (rate true) uvScale (contacts (lowU k)) u)
    (hv : Point (alt e) uvScale (optV e) v) :
    numb e k m n a b u v ≤ small * den a b * rate e (avg a b u v) := by
  obtain ⟨a0,A,X,ia,eqA,eqX⟩ := ha
  obtain ⟨b0,B,Y,ib,eqB,eqY⟩ := hb
  obtain ⟨u0,U,Z,iu,eqU,eqZ⟩ := hu
  obtain ⟨v0,V,W,iv,eqV,eqW⟩ := hv
  have hh := (Nat.cast_le (α:=ℝ)).mpr (vertex_int hr ia ib iu iv)
  let d := abScale+A+B
  let z := abScale*uvScale+A*U+B*V
  have hp := ab_pos
  have hq := uv_pos
  have hd : (d:ℝ) = abScale * den a b := by
    unfold d den
    push_cast
    rw [eqA,eqB]
    ring
  have hdp : 0 < (d:ℝ) := by rw [hd]; exact mul_pos hp (den_pos a0.1 b0.1)
  have hz : (z:ℝ) = ((d*uvScale:ℕ):ℝ) * avg a b u v := by
    unfold z
    push_cast
    rw [hd,eqA,eqU,eqB,eqV]
    linear_combination - (abScale:ℝ)*uvScale*(avg_eq a0.1 b0.1 u v)
  have hl : z ≤ d*uvScale := by
    rw [← Nat.cast_le (α:=ℝ),hz]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (avg_mem a0 b0 u0 v0).2
  have hj := J_real (by rw [Nat.cast_mul]; exact mul_pos hdp hq) hz hl (dvd_mul_of_dvd_right uv_div _) e
  change ((100*((A*Z+B*W)*d+X*gap (U*d) z+Y*gap (V*d) z) : ℕ) : ℝ) ≤
    ((99*d*J e z (d*uvScale) : ℕ) : ℝ) at hh
  simp only [Nat.cast_mul,Nat.cast_add,gap_real,hj] at hh
  rw [eqA,eqB,eqU,eqV,eqX,eqY,eqZ,eqW,hz,Nat.cast_mul] at hh
  have absid (y s : ℝ) : |(uvScale:ℝ)*y*d - d*uvScale*s| = d*uvScale*|y-s| := by
    rw [show (uvScale:ℝ)*y*d-d*uvScale*s = d*uvScale*(y-s) by ring,
        abs_mul,abs_of_pos (mul_pos hdp hq)]
  rw [absid,absid] at hh
  apply (mul_le_mul_iff_right₀ (show 0 < 100*(abScale:ℝ)*d*uvScale from mul_pos (mul_pos (mul_pos (by norm_num) hp) hdp) hq)).mp
  unfold small numb
  rw [hd] at hh ⊢
  convert hh using 1 <;> try push_cast
  all_goals first | rfl | ring

theorem lowU_eq (k : ℕ) (hk : k ≤ 3) :
    (lowU k : ℝ) = uvScale*(1-(2/3:ℝ)^k) := by
  have g (k : ℕ) (e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) :
      (lowU k : ℝ) = uvScale*(1-(2/3:ℝ)^k) := by
    rcases e with rfl|rfl|rfl|rfl <;> norm_num [lowU,uvScale]
  exact g k (by omega)

theorem lowB_le {k n : ℕ} (hk : k ≤ 3) {b : ℝ} (hb : 0 ≤ b)
    (g : n = 0 → (1/2:ℝ)^k ≤ b) : (lowB k n:ℝ) ≤ abScale*b := by
  by_cases hn : n = 0
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (g hn) ab_pos.le)
    have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> norm_num [lowB,hn,abScale]
  · simpa [lowB,hn] using mul_nonneg ab_pos.le hb

theorem vcell {e : Bool} {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h : e = false → v = 1) :
    Cell (alt e) (Point (alt e) uvScale (optV e)) false v := by
  cases e
  · specialize h rfl
    subst v
    have hh : Point (alt false) uvScale (optV false) 1 :=
      ⟨hv,uvScale,0,by simp [optV],by simp,by simp [alt]⟩
    exact ⟨1,1,0,hh,hh,by norm_num,by simp [mix],by simp [mix],by simp⟩
  · exact single_cell true hv.2 (by rw [Nat.cast_zero]; exact mul_nonneg uv_pos.le hv.1)

end Go94
end

/- OeisA094777.Scalar -/
/-!
Pass from grid points to the entire domain. Multiplication by the denominator
makes the left side separately convex in the product variables. On the right
we pay a quadratic interpolation error on each axis. The contact variables
can then be interpolated without a further loss.
-/

noncomputable section
namespace Go94
open OeisA094777.Grid

def stepValue (k m n : ℕ) (x y u v z w : ℝ) :=
  den x y * (x*z + y*w) + charge k m x * |u-1+y*(u-v)| + charge k n y * |v-1+x*(v-u)|

theorem step_swap (k m n : ℕ) (a b u v z w : ℝ) :
    stepValue k m n a b u v z w = stepValue k n m b a v u w z := by
  unfold stepValue den
  ring

theorem step_eq (e k m n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    den a b * numb e k m n a b u v =
      stepValue k m n a b u v (rate true u) (alt e v) := by
  have H (x y : ℝ) (h : den a b*(x-avg a b u v) = y) :
      den a b * |x-avg a b u v| = |y| := by
    rw [← h,abs_mul,abs_of_pos (den_pos ha hb)]
  have A := H u (u-1+b*(u-v)) (by rw [mul_sub,avg_eq ha hb]; unfold den; ring)
  have B := H v (v-1+a*(v-u)) (by rw [mul_sub,avg_eq ha hb]; unfold den; ring)
  unfold numb stepValue
  rw [← A,← B]
  ring

theorem abs_mix {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (a b : ℝ) :
    |mix t a b| ≤ mix t |a| |b| := by
  unfold mix
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]

theorem step_conv {k m n : ℕ} {l h y u v z w t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : 0 ≤ z)
    (hh : charge k m (mix t l h) = mix t (charge k m l) (charge k m h)) :
    stepValue k m n (mix t l h) y u v z w ≤
      mix t (stepValue k m n l y u v z w) (stepValue k m n h y u v z w) := by
  unfold stepValue
  rw [hh,show v-1+mix t l h*(v-u) = mix t (v-1+l*(v-u)) (v-1+h*(v-u)) by unfold mix; ring]
  have ht' := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (mul_nonneg hz (sq_nonneg (h-l)))
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_mix ht _ _)
    (charge_nn hy.1 hy.2 _ _)))
  unfold mix den
  linear_combination ht'

theorem axis_lift {k m n : ℕ} {G : ℝ → Prop} {x y u v z w A B C T : ℝ}
    (hx : Cell (charge k m) G true x) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (hB : 0 ≤ B)
    (hg : ∀ a, G a → stepValue k m n a y u v z w ≤
      small * (den a y * (A+a*B+y*C) + T)) :
    stepValue k m n x y u v z w ≤ small * (den x y * (A+x*B+y*C) + T + x*B/144) := by
  obtain ⟨l,h,t,hl,hh,ht,rfl,he,hv⟩ := hx
  apply le_trans (step_conv ht hy hz he)
  apply le_trans (mix_mono ht (hg l hl) (hg h hh))
  have hh' := mul_le_mul_of_nonneg_right (hv rfl) (mul_nonneg (show 0 ≤ small by norm_num [small]) hB)
  unfold mix den at *
  linear_combination hh'

theorem line_avg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q u v : ℝ) :
    den a b * (p+q*avg a b u v) = (p+q*1)+a*(p+q*u)+b*(p+q*v) := by
  rw [mul_add,← mul_assoc,mul_comm (den a b) q, mul_assoc q,avg_eq ha hb]
  unfold den
  ring

theorem alt_nn (e : Bool) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) : 0 ≤ alt e v := by
  cases e
  · exact le_rfl
  · exact hv.1.trans (rate_low true hv.1 hv.2)

theorem relax {D A X Y : ℝ} (h : 1 ≤ D) (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    small * (D * (A+X+Y) + 0 + Y/144 + X/144) ≤ D * (dec * (A+X+Y)) := by
  unfold small dec
  have hh := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (add_nonneg hA hX) hY)
  linarith

set_option maxHeartbeats 600000 in
theorem ab_lift {e : Bool} {k m n : ℕ} (hr : Range e k m n) {a b u v : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hB : n = 0 → (1/2:ℝ)^k ≤ b)
    (hu : Point (rate true) uvScale (contacts (lowU k)) u)
    (hv : Point (alt e) uvScale (optV e) v) :
    numb e k m n a b u v ≤ dec * den a b * rate e (avg a b u v) := by
  have H := avg_mem ha hb hu.1 hv.1
  obtain ⟨p,q,hp,hq⟩ := rate_line e _ (le_trans (by norm_num) H.1) H.2
  have nn {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ p+q*t :=
    h.1.trans ((rate_low e h.1 h.2).trans (hq t h.1 h.2))
  have hc : k+n ≤ 4 := by rcases hr with ⟨h,_,rfl⟩; cases e <;> simp <;> omega
  have hk := hr.1
  have cA := axis_cell (lo := 0) (show k+m ≤ 4 by omega) ha.2
    (by rw [Nat.cast_zero]; exact mul_nonneg ab_pos.le ha.1)
  have cB := axis_cell hc hb.2 (lowB_le (by omega) hb.1 hB)
  apply le_of_mul_le_mul_left _ (den_pos ha.1 hb.1)
  rw [step_eq _ _ _ _ ha.1 hb.1,hp,mul_assoc dec,line_avg ha.1 hb.1]
  refine le_trans ?_ (relax (den_one ha.1 hb.1) (nn ⟨zero_le_one,le_rfl⟩)
    (mul_nonneg ha.1 (nn hu.1)) (mul_nonneg hb.1 (nn hv.1)))
  rw [add_assoc _ (0:ℝ)]
  apply axis_lift cA hb (hu.1.1.trans (rate_low _ hu.1.1 hu.1.2)) (nn hu.1)
  intro x hx
  rw [step_swap,show den x b = den b x by unfold den; ring,
    add_right_comm (p+q*1),← add_assoc]
  apply axis_lift cB hx.1 (alt_nn _ hv.1) (nn hv.1)
  intro y hy
  rw [step_swap,show den y x = den x y by unfold den; ring,add_right_comm (p+q*1),
    add_zero,← line_avg hx.1.1 hy.1.1,← step_eq e k m n hx.1.1 hy.1.1]
  have H' := avg_mem hx.1 hy.1 hu.1 hv.1
  rw [mul_left_comm small,← mul_assoc small]
  exact mul_le_mul_of_nonneg_left ((vertex_bound hr hx hy hu hv).trans
    (mul_le_mul_of_nonneg_left (hq _ (le_trans (by norm_num) H'.1) H'.2)
      (mul_nonneg (by norm_num [small]) (den_pos hx.1.1 hy.1.1).le))) (den_pos hx.1.1 hy.1.1).le

theorem uv_lift {e : Bool} {k m n : ℕ} {a b u v U V t : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hU : U ∈ Set.Icc (0:ℝ) 1) (hV : V ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eu : rate true (mix t u U) = mix t (rate true u) (rate true U))
    (ev : alt e (mix t v V) = mix t (alt e v) (alt e V))
    (h : numb e k m n a b u v ≤ dec * den a b * rate e (avg a b u v))
    (H : numb e k m n a b U V ≤ dec * den a b * rate e (avg a b U V)) :
    numb e k m n a b (mix t u U) (mix t v V) ≤
    dec * den a b * rate e (avg a b (mix t u U) (mix t v V)) := by
  have hm := avg_mem ha hb hu hv
  have hM := avg_mem ha hb hU hV
  have hi := chord_le (rate_line e) ht ⟨le_trans (by norm_num) hm.1,hm.2⟩
    ⟨le_trans (by norm_num) hM.1,hM.2⟩
  unfold numb at h H ⊢
  rw [show avg a b (mix t u U) (mix t v V) = mix t (avg a b u v) (avg a b U V) by
    unfold avg mix; ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi
    (mul_nonneg (show 0 ≤ dec by norm_num [dec]) (den_pos ha.1 hb.1).le))
  have hh : ∀ x y r s : ℝ, |mix t x y-mix t r s| ≤ mix t |x-r| |y-s| := by
    intro x y r s
    rw [show mix t x y-mix t r s = mix t (x-r) (y-s) by unfold mix; ring]
    exact abs_mix ht _ _
  have he := mix_mono ht h H
  rw [eu,ev]
  apply le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hh _ _ _ _) (charge_nn ha.1 ha.2 _ _)))
    (mul_le_mul_of_nonneg_left (hh _ _ _ _) (charge_nn hb.1 hb.2 _ _)))
  unfold mix at he ⊢
  linear_combination he

theorem mix_same (t x : ℝ) : mix t x x = x := by unfold mix; ring

theorem scalar {e : Bool} {k m n : ℕ} (hr : Range e k m n) {a b u v : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hB : n = 0 → (1/2:ℝ)^k ≤ b)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hU : 1-(2/3:ℝ)^k ≤ u) (hV : e = false → v = 1) :
    numb e k m n a b u v ≤ dec * den a b * rate e (avg a b u v) := by
  have hk := hr.1
  have hu' : (lowU k : ℝ) ≤ uvScale*u := by
    rw [lowU_eq k (by omega)]
    exact mul_le_mul_of_nonneg_left hU uv_pos.le
  have H (x) (hx : Point (rate true) uvScale (contacts (lowU k)) x) :
      numb e k m n a b x v ≤ dec * den a b * rate e (avg a b x v) := by
    obtain ⟨l,r,t,hl,hr',ht,rfl,he,_⟩ := vcell hv hV
    have hh := uv_lift ha hb hx.1 hl.1 hx.1 hr'.1 ht (by rw [mix_same,mix_same]) he
      (ab_lift hr ha hb hB hx hl) (ab_lift hr ha hb hB hx hr')
    rwa [mix_same] at hh
  obtain ⟨l,r,t,hl,hr',ht,rfl,he,_⟩ := single_cell true hu.2 hu'
  have hh := uv_lift ha hb hl.1 hv hr'.1 hv ht he (by rw [mix_same,mix_same]) (H l hl) (H r hr')
  rwa [mix_same] at hh

end Go94
end

/- OeisA094777.Paths -/
/-!
Two values are close if a differentiable path joins them with a specified
speed bound. A subinterval from the last visit to the start before the first
visit to the end keeps the path between its endpoints. Rescaling this interval
to unit time can only reduce speed. This avoids choosing an inverse coordinate.
-/

noncomputable section
namespace Go94

abbrev I := Set.Icc (0:ℝ) 1
theorem zeroI : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
theorem oneI : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩

theorem portion {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    ∃ a b, a ∈ I ∧ b ∈ I ∧ a ≤ b ∧ f a = f 0 ∧ f b = f 1 ∧
      ∀ t ∈ Set.Icc a b, f t ∈ Set.uIcc (f 0) (f 1) := by
  have K (t : ℝ) (ht : t ∈ I) (x : ℝ) : IsCompact (Set.Icc 0 t ∩ f ⁻¹' {x}) :=
    isCompact_Icc.of_isClosed_subset
      ((hf.mono (Set.Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) Set.inter_subset_left
  obtain ⟨b,⟨hb,hb'⟩,gb⟩ := (K 1 oneI (f 1)).exists_isLeast ⟨1,oneI,rfl⟩
  obtain ⟨a,⟨ha,ha'⟩,ga⟩ := (K b hb (f 0)).exists_isGreatest ⟨0,⟨le_rfl,hb.1⟩,rfl⟩
  change f b = f 1 at hb'
  change f a = f 0 at ha'
  refine ⟨a,b,⟨ha.1,ha.2.trans hb.2⟩,hb,ha.2,ha',hb',?_⟩
  intro t ht
  have ha0 := ha.1.trans ht.1
  have ht1 := ht.2.trans hb.2
  have L (hh : f 0 ∈ Set.uIcc (f t) (f 1)) : f t = f 0 := by
    rw [← hb'] at hh
    obtain ⟨s,hs,hs'⟩ := intermediate_value_uIcc
      (hf.mono (Set.uIcc_subset_Icc ⟨ha0,ht1⟩ hb)) hh
    rw [Set.uIcc_of_le ht.2] at hs
    have H := ga (show s ∈ Set.Icc 0 b ∩ f ⁻¹' {f 0} from ⟨⟨ha0.trans hs.1,hs.2⟩,hs'⟩)
    rw [le_antisymm (H.trans ht.1) hs.1] at hs'
    exact hs'
  have R (hh : f 1 ∈ Set.uIcc (f 0) (f t)) : f t = f 1 := by
    obtain ⟨s,hs,hs'⟩ := intermediate_value_uIcc
      (hf.mono (Set.uIcc_subset_Icc zeroI ⟨ha0,ht1⟩)) hh
    rw [Set.uIcc_of_le ha0] at hs
    have H := gb (show s ∈ I ∩ f ⁻¹' {f 1} from ⟨⟨hs.1,hs.2.trans ht1⟩,hs'⟩)
    rw [le_antisymm hs.2 (ht.2.trans H)] at hs'
    exact hs'
  simp only [Set.mem_uIcc] at L R ⊢
  rcases le_total (f 0) (f 1) with h|h <;>
    rcases le_total (f t) (f 0) with j|j <;> rcases le_total (f t) (f 1) with i|i <;>
    grind

structure Move (w : ℝ → ℝ) (ε x y : ℝ) : Prop where
  left : x ∈ I
  right : y ∈ I
  trip : ∃ f : ℝ → ℝ, f 0 = x ∧ f 1 = y ∧
    ∀ t ∈ I, f t ∈ Set.uIcc x y ∧ ∃ d, HasDerivAt f d t ∧ |d| ≤ ε * w (f t)

theorem mix_diff (a b t : ℝ) :
    HasDerivAt (fun s => mix s a b) (b-a) t := by
  have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul_const a).add
    ((hasDerivAt_id' t).mul_const b)
  rw [show b-a = (0-1)*a+1*b by ring]
  exact h

theorem Move.create {w : ℝ → ℝ} {ε : ℝ} {f : ℝ → ℝ} (m : ∀ t ∈ I, f t ∈ I)
    (h : ∀ t ∈ I, ∃ d, HasDerivAt f d t ∧ |d| ≤ ε * w (f t)) :
    Move w ε (f 0) (f 1) := by
  have hc : ContinuousOn f I := fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨a,b,ha,hb,hab,he,hf,hg⟩ := portion hc
  refine ⟨m 0 zeroI,m 1 oneI,f ∘ (fun t => mix t a b), ?_,?_,?_⟩
  · simpa [mix] using he
  · simpa [mix] using hf
  intro t ht
  obtain ⟨d,hd,hd'⟩ := h _ (mix_mem ht ha hb)
  refine ⟨hg _ (mix_bound hab ht),_,hd.comp t (mix_diff a b t),?_⟩
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)]
  exact le_trans (mul_le_of_le_one_right (abs_nonneg d) (sub_le_iff_le_add.mpr
    (hb.2.trans (le_add_of_nonneg_right ha.1)))) hd'

theorem Move.fixed {w : ℝ → ℝ} {ε x : ℝ} (hx : x ∈ I) (hε : 0 ≤ ε) (hw : 0 ≤ w x) :
    Move w ε x x :=
  ⟨hx,hx,fun _ => x,rfl,rfl,fun t _ => ⟨Set.left_mem_uIcc,0,hasDerivAt_const t _,
    by rw [abs_zero]; exact mul_nonneg hε hw⟩⟩

abbrev Near (e : Bool) := Move (rate e)

theorem fixedNear (e) {ε x : ℝ} (hx : x ∈ I) (hε : 0 ≤ ε) : Near e ε x x :=
  Move.fixed hx hε (hx.1.trans (rate_low _ hx.1 hx.2))

theorem initial (e) {x y : ℝ} (hx : x ∈ Set.Icc (1/3:ℝ) 1) (hy : y ∈ Set.Icc (1/3:ℝ) 1) :
    Near e 3 x y := by
  have h {z : ℝ} (hz : z ∈ Set.Icc (1/3:ℝ) 1) : z ∈ I := ⟨le_trans (by norm_num) hz.1,hz.2⟩
  have hh : Near e 3 (mix 0 x y) (mix 1 x y) := by
    refine Move.create (f := fun t => mix t x y) (fun t ht => mix_mem ht (h hx) (h hy)) ?_
    intro t ht
    have H := mix_mem ht (h hx) (h hy)
    have L : 1/3 ≤ mix t x y := by
      simpa only [mix_same] using mix_mono ht hx.1 hy.1
    refine ⟨_,mix_diff x y t,?_⟩
    have := rate_low e H.1 H.2
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  simpa [mix] using hh

theorem Move.dist {w : ℝ → ℝ} {ε x y M : ℝ} (h : Move w ε x y)
    (hε : 0 ≤ ε) (hw : ∀ z ∈ I, w z ≤ M) : |x-y| ≤ ε*M := by
  obtain ⟨f,hx,hy,hf⟩ := h.trip
  have hd (t) (ht : t ∈ I) := (hf t ht).2.choose_spec
  have hc : ContinuousOn f I := fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) zero_lt_one hc
    (fun t ht => (hd t (Set.Ioo_subset_Icc_self ht)).1.differentiableAt.hasDerivAt)
  have hti := Set.Ioo_subset_Icc_self ht
  obtain ⟨d,hd,hd'⟩ := (hf t hti).2
  rw [hd.deriv,hx,hy,sub_zero,div_one] at he
  rw [abs_sub_comm,← he]
  exact hd'.trans (mul_le_mul_of_nonneg_left
    (hw _ (Set.uIcc_subset_Icc h.left h.right (hf _ hti).1)) hε)

theorem rateBound : ∃ M : ℝ, 1 ≤ M ∧ ∀ e z, z ∈ I → rate e z ≤ M := by
  have hb (e) := isCompact_Icc.bddAbove_image ((rate_cont e).continuousOn (s := I))
  obtain ⟨x,hx⟩ := hb true
  obtain ⟨y,hy⟩ := hb false
  refine ⟨max 1 (max x y),le_max_left _ _,?_⟩
  intro e z hz
  apply le_trans _ (le_max_right _ _)
  cases e
  · exact le_max_of_le_right (hy (Set.mem_image_of_mem _ hz))
  · exact le_max_of_le_left (hx (Set.mem_image_of_mem _ hz))

theorem Move.mul {k m : ℕ} (h : k+m ≤ 3) {e : Bool} {ε x y X Y : ℝ} (hε : 0 ≤ ε)
    (a : Move (charge k m) ε x X) (b : Near e ε y Y) :
    Move (charge (pushK e k) (pushM e m)) ε (x*y) (X*Y) := by
  obtain ⟨f,hf,hF,df⟩ := a.trip
  obtain ⟨g,hg,hG,dg⟩ := b.trip
  rw [← hf,← hg,← hF,← hG]
  have fm (t) (ht : t ∈ I) := Set.uIcc_subset_Icc a.left a.right (df t ht).1
  have gm (t) (ht : t ∈ I) := Set.uIcc_subset_Icc b.left b.right (dg t ht).1
  apply Move.create (f := fun t => f t*g t) (fun t ht => prod_mem (fm t ht) (gm t ht))
  intro t ht
  obtain ⟨d,hd,hd'⟩ := (df t ht).2
  obtain ⟨r,hr,hr'⟩ := (dg t ht).2
  refine ⟨_,hd.mul hr,?_⟩
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (fm _ ht).1,abs_of_nonneg (gm _ ht).1]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right hd' (gm _ ht).1)
    (mul_le_mul_of_nonneg_left hr' (fm _ ht).1))
  apply le_trans _ (mul_le_mul_of_nonneg_left (charge_step h (fm _ ht) (gm _ ht)) hε)
  exact le_of_eq (by ring)

end Go94
end

/- OeisA094777.Contract -/
/-!
Differentiate the average of the three branches. The speed bound for the
output is 319/320 of the input bound. The fourth path is constant when the
designated change only removes a mark.
-/

noncomputable section
namespace Go94

theorem avg_deriv {a b u v : ℝ → ℝ} {d r s w t : ℝ}
    (ha : HasDerivAt a d t) (hb : HasDerivAt b r t)
    (hu : HasDerivAt u s t) (hv : HasDerivAt v w t)
    (h : 0 ≤ a t) (j : 0 ≤ b t) :
    HasDerivAt (fun z => avg (a z) (b z) (u z) (v z))
      ((a t*s + b t*w + d*(u t-avg (a t) (b t) (u t) (v t)) +
        r*(v t-avg (a t) (b t) (u t) (v t))) / den (a t) (b t)) t := by
  have hD := (den_pos h j).ne'
  have H := (((hasDerivAt_const t (1:ℝ)).add (ha.mul hu)).add (hb.mul hv)).div
    (((hasDerivAt_const t (1:ℝ)).add ha).add hb) hD
  unfold avg den at *
  convert H using 1
  all_goals first | rfl | (simp only [Pi.add_apply,Pi.mul_apply]; field_simp; ring)

theorem avg_speed {e : Bool} {k m n : ℕ} (hr : Range e k m n)
    {ε a b u v d r s w : ℝ} (hε : 0 ≤ ε)
    (ha : a ∈ I) (hb : b ∈ I) (hB : n = 0 → (1/2:ℝ)^k ≤ b)
    (hu : u ∈ I) (hv : v ∈ I)
    (hU : 1-(2/3:ℝ)^k ≤ u) (hV : e = false → v = 1)
    (hd : |d| ≤ ε*charge k m a) (hj : |r| ≤ ε*charge k n b)
    (hs : |s| ≤ ε*rate true u) (hw : |w| ≤ ε*alt e v) :
    |(a*s+b*w+d*(u-avg a b u v)+r*(v-avg a b u v))/den a b| ≤
      (dec*ε)*rate e (avg a b u v) := by
  have hD := den_pos ha.1 hb.1
  rw [abs_div,abs_of_pos hD,div_le_iff₀ hD]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  apply le_trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl)
  simp only [abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hb.1]
  apply le_trans (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hs ha.1) (mul_le_mul_of_nonneg_left hw hb.1))
    (mul_le_mul_of_nonneg_right hd (abs_nonneg _))) (mul_le_mul_of_nonneg_right hj (abs_nonneg _)))
  have hh := mul_le_mul_of_nonneg_left (scalar hr ha hb hB hu hv hU hV) hε
  unfold numb at hh
  linear_combination hh

theorem Move.compact {w : ℝ → ℝ} {ε x y : ℝ} (a : Move w ε x y) :
    ∃ f : ℝ → ℝ, f 0 = x ∧ f 1 = y ∧
      ∀ t ∈ I, f t ∈ I ∧ (∀ r, r ≤ x → r ≤ y → r ≤ f t) ∧
        ∃ d, HasDerivAt f d t ∧ |d| ≤ ε * w (f t) := by
  obtain ⟨f,hf,hF,df⟩ := a.trip
  refine ⟨f,hf,hF,fun t ht =>
    ⟨Set.uIcc_subset_Icc a.left a.right (df _ ht).1,?_,(df _ ht).2⟩⟩
  intro r hr hs
  exact (Set.uIcc_subset_Icc ⟨hr,a.left.2⟩ ⟨hs,a.right.2⟩ (df t ht).1).1

theorem alt_move {e : Bool} {ε v V : ℝ} (hε : 0 ≤ ε) (hv : Near true ε v V)
    (h : e = false → v = 1 ∧ V = 1) : Move (alt e) ε v V := by
  cases e
  · rw [(h rfl).1,(h rfl).2]
    exact Move.fixed oneI hε le_rfl
  · exact hv

theorem contract {e : Bool} {k m n : ℕ} (hr : Range e k m n)
    {ε a A b B u U v V : ℝ} (hε : 0 ≤ ε)
    (ha : Move (charge k m) ε a A) (hb : Move (charge k n) ε b B)
    (hu : Near true ε u U) (hv : Near true ε v V)
    (hB : n = 0 → (1/2:ℝ)^k ≤ b ∧ (1/2:ℝ)^k ≤ B)
    (hU : 1-(2/3:ℝ)^k ≤ u ∧ 1-(2/3:ℝ)^k ≤ U)
    (hV : e = false → v = 1 ∧ V = 1) :
    Near e (dec*ε) (avg a b u v) (avg A B U V) := by
  obtain ⟨f,hf,hF,df⟩ := ha.compact
  obtain ⟨g,hg,hG,dg⟩ := hb.compact
  obtain ⟨l,hl,hL,dl⟩ := hu.compact
  obtain ⟨j,hj,hJ,dj⟩ := (alt_move hε hv hV).compact
  rw [← hf,← hF,← hg,← hG,← hl,← hL,← hj,← hJ]
  refine Move.create (f := fun t => avg (f t) (g t) (l t) (j t)) ?_ ?_
  · intro t ht
    have H := avg_mem (df t ht).1 (dg t ht).1 (dl t ht).1 (dj t ht).1
    exact ⟨le_trans (by norm_num) H.1,H.2⟩
  intro t ht
  obtain ⟨fa,_,d,hd,hd'⟩ := df t ht
  obtain ⟨gb,gb',r,hr',hj'⟩ := dg t ht
  obtain ⟨lu,lu',s,hs,hs'⟩ := dl t ht
  obtain ⟨jv,jv',w,hw,hw'⟩ := dj t ht
  refine ⟨_,avg_deriv hd hr' hs hw fa.1 gb.1,avg_speed hr hε fa gb ?_ lu jv
    (lu' _ hU.1 hU.2) ?_ hd' hj' hs' hw'⟩
  · exact fun hn => gb' _ (hB hn).1 (hB hn).2
  · intro he
    exact le_antisymm jv.2 (jv' _ (hV he).1.ge (hV he).2.ge)

end Go94
end

/- OeisA094777.Pack -/
/-!
Control a product built from k single changes and m fixed groups.
The derivative estimate is needed only up to four factors. The separate
distance estimate also covers the five factors possible at the root.
-/

noncomputable section
namespace Go94

def Major (M : ℝ) := 1 ≤ M ∧ ∀ e z, z ∈ I → rate e z ≤ M

theorem Major.nn {M : ℝ} (h : Major M) : 0 ≤ M := zero_le_one.trans h.1

theorem diff_mul {a b c d x y : ℝ} (ha : a ∈ I) (hd : d ∈ I)
    (h : |a-b| ≤ x) (g : |c-d| ≤ y) : |a*c-b*d| ≤ x+y := by
  rw [show a*c-b*d = d*(a-b)+a*(c-d) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg hd.1,abs_of_nonneg ha.1]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hd.2).trans h)
    ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans g)

structure Pack (ε : ℝ) (k m : ℕ) (x y : ℝ) : Prop where
  left : x ∈ I
  right : y ∈ I
  low : m = 0 → (1/2:ℝ)^k ≤ x ∧ (1/2:ℝ)^k ≤ y
  travel : k+m ≤ 4 → Move (charge k m) ε x y
  dist : ∀ M, Major M → |x-y| ≤ (↑k+↑m)*(ε*M)

theorem Pack.fix {ε x : ℝ} (hε : 0 ≤ ε) (hx : x ∈ I) (k m : ℕ)
    (h : m = 0 → (1/2:ℝ)^k ≤ x) : Pack ε k m x x := by
  refine ⟨hx,hx,fun t => ⟨h t,h t⟩,fun _ => Move.fixed hx hε (charge_nn hx.1 hx.2 _ _),?_⟩
  intro M hM
  rw [sub_self,abs_zero]
  exact mul_nonneg (by positivity) (mul_nonneg hε hM.nn)

theorem Pack.empty {ε : ℝ} (hε : 0 ≤ ε) : Pack ε 0 0 1 1 :=
  Pack.fix hε oneI _ _ (by simp)

theorem Pack.zero {ε : ℝ} (hε : 0 ≤ ε) {k m : ℕ} (h : 0 < m) : Pack ε k m 0 0 :=
  Pack.fix hε zeroI _ _ (by intro hm; omega)

theorem Pack.extend {ε a b x y : ℝ} {k m : ℕ} {e : Bool}
    (p : Pack ε k m a b) (hε : 0 ≤ ε) (h : Near e ε x y)
    (hl : e = false → 1/2 ≤ x ∧ 1/2 ≤ y) :
    Pack ε (pushK e k) (pushM e m) (a*x) (b*y) := by
  refine ⟨prod_mem p.left h.left,prod_mem p.right h.right,?_,?_,?_⟩
  · cases e
    · intro hm
      have g := p.low hm
      change (1/2:ℝ)^(k+1) ≤ a*x ∧ (1/2:ℝ)^(k+1) ≤ b*y
      rw [pow_succ]
      exact ⟨mul_le_mul g.1 (hl rfl).1 (by norm_num) p.left.1,
        mul_le_mul g.2 (hl rfl).2 (by norm_num) p.right.1⟩
    · simp [pushM]
  · intro H
    have hs : k+m ≤ 3 := by cases e <;> simp [pushK,pushM] at H <;> omega
    exact (p.travel (by omega)).mul hs hε h
  · intro M hM
    apply le_trans (diff_mul p.left h.right (p.dist _ hM) (h.dist hε (hM.2 e)))
    cases e <;> simp [pushK,pushM] <;> exact le_of_eq (by ring)

theorem Pack.pad {ε a b : ℝ} {k m n : ℕ}
    (p : Pack ε k m a b) (hε : 0 ≤ ε) (h : m ≤ n) : Pack ε k n a b := by
  induction n,h using Nat.le_induction with
  | base => exact p
  | succ n _ ih =>
    have H := ih.extend hε (fixedNear true oneI hε) (by simp)
    simpa [pushK,pushM] using H

end Go94
end

/- OeisA094777.Board -/
/-!
A free vertex carries a vacancy or one of two colors. Each side records
guaranteed liberties and a list of unresolved groups by their contact sets.
The list preserves multiplicities, even when two groups have identical contacts.

A trap is an occupied set closed under neighbors and group contacts at
stones of the tested color, with no mark of that color at such stones.
Safety excludes both a trapped stone and a fully trapped fixed group.
-/

noncomputable section
namespace Go94

abbrev Vtx := ℕ × ℕ
abbrev Board := Finset Vtx
abbrev Spin := Option Bool
abbrev Posn := Vtx → Spin

def Edge (x y : Vtx) : Prop :=
  (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)) ∨
  (x.2 = y.2 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1))

theorem Edge.rev {x y : Vtx} (h : Edge x y) : Edge y x := by unfold Edge at *; tauto

theorem Edge.ne {x y : Vtx} (h : Edge x y) : x ≠ y := by
  rintro rfl
  unfold Edge at h
  omega

def nbr (F : Board) (x : Vtx) : Board := by
  classical
  exact F.filter (Edge x)

theorem mem_nbr {F : Board} {x y : Vtx} : x ∈ nbr F y ↔ x ∈ F ∧ Edge y x := by
  classical
  simp [nbr]

theorem nbr_sub (F : Board) (y : Vtx) : nbr F y ⊆ F.erase y :=
  fun _ hx => Finset.mem_erase.mpr ⟨(mem_nbr.mp hx).2.ne.symm,(mem_nbr.mp hx).1⟩

theorem nbr_card (F : Board) (x : Vtx) : (nbr F x).card ≤ 4 := by
  let S : Board := {(x.1,x.2+1),(x.1,x.2-1),(x.1+1,x.2),(x.1-1,x.2)}
  have h : nbr F x ⊆ S := by
    intro y hy
    have he := (mem_nbr.mp hy).2
    simp only [S, Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff]
    unfold Edge at he
    omega
  refine (Finset.card_le_card h).trans ?_
  unfold S
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  simp

def cover (L : List Board) : Board := L.foldr (· ∪ ·) ∅

theorem mem_cover {x : Vtx} {L : List Board} : x ∈ cover L ↔ ∃ S ∈ L, x ∈ S := by
  induction L with
  | nil => simp [cover]
  | cons a L ih =>
    change x ∈ a ∪ cover L ↔ _
    simp [ih]

structure Side where
  marks : Board
  groups : List Board

def bare : Side := ⟨∅,[]⟩
def Side.mark (A : Side) (T : Board) : Side := ⟨A.marks ∪ T,A.groups⟩
def Side.push (A : Side) (T : Board) : Side := ⟨A.marks,T :: A.groups⟩
def Side.load (A : Side) (L : List Board) : Side := ⟨A.marks,L ++ A.groups⟩
def Side.base (A : Side) (y : Vtx) : Side :=
  ⟨A.marks.erase y,A.groups.filter fun S => decide (y ∉ S)⟩
def Side.rest (A : Side) (y : Vtx) : List Board :=
  (A.groups.filter fun S => decide (y ∈ S)).map fun S => S.erase y
def Side.join (A : Side) (y : Vtx) (N : Board) := N ∪ cover (A.rest y)
def Side.openAt (A : Side) (y : Vtx) (N : Board) := (A.base y).mark (A.join y N)
def Side.opp (A : Side) (y : Vtx) := (A.base y).load (A.rest y)
def Side.own (A : Side) (y : Vtx) (N : Board) :=
  if y ∈ A.marks then A.openAt y N else (A.base y).push (A.join y N)

theorem mem_base {A : Side} {y : Vtx} {S : Board} :
    S ∈ (A.base y).groups ↔ S ∈ A.groups ∧ y ∉ S := by simp [Side.base]

theorem mem_rest {A : Side} {y : Vtx} {S : Board} :
    S ∈ A.rest y ↔ ∃ T ∈ A.groups, y ∈ T ∧ T.erase y = S := by
  simp [Side.rest,and_assoc]

theorem mem_opp {A : Side} {y : Vtx} {S : Board} :
    S ∈ (A.opp y).groups ↔ S ∈ A.rest y ∨ S ∈ (A.base y).groups := List.mem_append

theorem mark_mark (A : Side) (S T : Board) : (A.mark S).mark T = A.mark (S ∪ T) := by
  simp [Side.mark,Finset.union_assoc]

theorem mark_empty (A : Side) : A.mark ∅ = A := by simp [Side.mark]

theorem base_mark (A : Side) (S : Board) (y : Vtx) :
    (A.mark S).base y = (A.base y).mark (S.erase y) := by
  simp [Side.mark,Side.base,Finset.erase_union_distrib]

theorem opp_mark (A : Side) (S : Board) (y : Vtx) :
    (A.mark S).opp y = (A.opp y).mark (S.erase y) := by
  unfold Side.opp
  rw [base_mark]
  rfl

theorem openAt_mark (A : Side) (S : Board) (y : Vtx) (N : Board) :
    (A.mark S).openAt y N = (A.base y).mark (A.join y N ∪ S.erase y) := by
  unfold Side.openAt
  rw [base_mark,mark_mark,Finset.union_comm]
  rfl

theorem base_push (A : Side) {S : Board} {y : Vtx} (h : y ∈ S) :
    (A.push S).base y = A.base y := by
  simp [Side.base,Side.push,h]

theorem rest_push (A : Side) {S : Board} {y : Vtx} (h : y ∈ S) :
    (A.push S).rest y = S.erase y :: A.rest y := by
  simp [Side.rest,Side.push,h]

theorem join_push (A : Side) {S : Board} {y : Vtx} (h : y ∈ S) (N : Board) :
    (A.push S).join y N = A.join y N ∪ S.erase y := by
  unfold Side.join
  rw [rest_push _ h]
  change N ∪ (S.erase y ∪ cover (A.rest y)) = _
  rw [Finset.union_comm (S.erase y),Finset.union_assoc]

theorem openAt_push (A : Side) {S : Board} {y : Vtx} (h : y ∈ S) (N : Board) :
    (A.push S).openAt y N = (A.mark S).openAt y N := by
  rw [openAt_mark,Side.openAt,base_push _ h,join_push _ h]

theorem opp_push (A : Side) {S : Board} {y : Vtx} (h : y ∈ S) :
    (A.push S).opp y = (A.opp y).push (S.erase y) := by
  unfold Side.opp
  rw [base_push _ h,rest_push _ h]
  rfl

structure Trap (F : Board) (c : Bool) (A : Side) (σ : Posn) (X : Board) : Prop where
  full : ∀ x ∈ F, x ∈ X → σ x ≠ none
  unmarked : ∀ x ∈ F, x ∈ X → σ x = some c → x ∉ A.marks
  step : ∀ x ∈ F, x ∈ X → σ x = some c → nbr F x ⊆ X
  joined : ∀ x ∈ F, x ∈ X → σ x = some c → ∀ T ∈ A.groups, x ∈ T → T ⊆ X

def Safe (F : Board) (c : Bool) (A : Side) (σ : Posn) :=
  ∀ X, Trap F c A σ X →
    (∀ x ∈ F, x ∈ X → σ x ≠ some c) ∧ (∀ T ∈ A.groups, ¬ T ⊆ X)

def Legal (F : Board) (c : Bool) (A B : Side) (σ : Posn) :=
  Safe F c A σ ∧ Safe F (!c) B σ

theorem legal_rev (F : Board) (c : Bool) (A B : Side) (σ : Posn) :
    Legal F c A B σ ↔ Legal F (!c) B A σ := by simp only [Legal,Bool.not_not,and_comm]

variable {F X S : Board} {σ τ : Posn} {A B : Side} {c : Bool} {y : Vtx}

theorem Safe.erase (h : Safe F c A σ) (d : ∀ x ∈ F, τ x ≠ none → σ x = τ x) :
    Safe F c A τ := by
  intro X g
  have e (x) (hx : x ∈ F) (hX : x ∈ X) := d x hx (g.full x hx hX)
  have k : Trap F c A σ X := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx hX
      rw [e x hx hX]
      exact g.full x hx hX
    · intro x hx hX hh
      exact g.unmarked x hx hX ((e x hx hX).symm.trans hh)
    · intro x hx hX hh
      exact g.step x hx hX ((e x hx hX).symm.trans hh)
    · intro x hx hX hh
      exact g.joined x hx hX ((e x hx hX).symm.trans hh)
  exact ⟨fun x hx hX hσ => (h X k).1 x hx hX ((e x hx hX).trans hσ),(h X k).2⟩

theorem Safe.mark (h : Safe F c A σ) (S : Board) : Safe F c (A.mark S) σ := by
  intro X g
  exact h X ⟨g.full, fun x hx hX hh hM =>
    g.unmarked x hx hX hh (Finset.mem_union_left _ hM), g.step, g.joined⟩

theorem Safe.unmark (h : Safe F c (A.mark S) σ)
    (hs : ∀ x ∈ S, σ x ≠ some c) : Safe F c A σ := by
  intro X g
  refine h X ⟨g.full,?_,g.step,g.joined⟩
  intro x hx hX hh hM
  exact (Finset.mem_union.mp hM).elim (g.unmarked x hx hX hh) (fun t => hs x t hh)

theorem Safe.mark_of_push (h : Safe F c (A.push S) σ) : Safe F c (A.mark S) σ := by
  intro X g
  have k : Trap F c (A.push S) σ X := by
    refine ⟨g.full, fun x hx hX hh hM =>
      g.unmarked x hx hX hh (Finset.mem_union_left _ hM),g.step,?_⟩
    intro x hx hX hh T hT H
    rcases List.mem_cons.mp hT with rfl|hT'
    · exact (g.unmarked x hx hX hh (Finset.mem_union_right _ H)).elim
    exact g.joined x hx hX hh T hT' H
  exact ⟨(h X k).1,fun T hT => (h X k).2 T (List.mem_cons_of_mem S hT)⟩

theorem Safe.push_of_vac (h : Safe F c (A.mark S) σ) (hx : y ∈ F)
    (hy : y ∈ S) (hσ : σ y = none) : Safe F c (A.push S) σ := by
  intro X g
  have ng : ¬ S ⊆ X := fun hs => g.full y hx (hs hy) hσ
  have k : Trap F c (A.mark S) σ X := by
    refine ⟨g.full,?_,g.step,fun x hx' hX hh T hT =>
      g.joined x hx' hX hh T (List.mem_cons_of_mem _ hT)⟩
    intro x hx' hX hh hM
    exact (Finset.mem_union.mp hM).elim (g.unmarked x hx' hX hh)
      (fun t => ng (g.joined x hx' hX hh S List.mem_cons_self t))
  refine ⟨(h X k).1,?_⟩
  intro T hT
  rcases List.mem_cons.mp hT with rfl|hT'
  · exact ng
  exact (h X k).2 T hT'

def Side.Fits (A : Side) (F : Board) := ∀ S ∈ A.groups, S ⊆ F
def Side.Live (A : Side) := ∀ S ∈ A.groups, S.Nonempty

theorem Safe.live (h : Safe F c A σ) : A.Live := by
  have H : Trap F c A σ ∅ := by constructor <;> simp
  intro S hS
  by_contra h'
  exact (h ∅ H).2 S hS (by rw [Finset.not_nonempty_iff_eq_empty.mp h'])

theorem safe_empty (h : A.Fits F) (g : A.Live) : Safe F c A (fun _ => none) := by
  intro X H
  refine ⟨by simp,?_⟩
  intro S hS hs
  obtain ⟨x,hx⟩ := g S hS
  exact H.full x (h S hS hx) (hs hx) rfl

end Go94
end

/- OeisA094777.Cut -/
/-!
Eliminate a point y. Project traps to the surviving vertices, then lift
them with the appropriate decision about membership of y. The three safety
equivalences below work with exactly the same assignment on the survivors.
-/

noncomputable section
namespace Go94

variable {F N X Y S : Board} {σ : Posn} {A : Side} {c : Bool} {y : Vtx}

theorem nbr_erase (F : Board) (x y : Vtx) : nbr (F.erase y) x = (nbr F x).erase y := by
  ext z
  simp only [mem_nbr,Finset.mem_erase,and_assoc]

theorem Trap.down (g : Trap F c A σ X) (y : Vtx) : Trap (F.erase y) c (A.base y) σ X := by
  refine ⟨fun x hx => g.full x (Finset.mem_of_mem_erase hx),?_,?_,?_⟩
  · intro x hx hX hh h
    exact g.unmarked x (Finset.mem_of_mem_erase hx) hX hh (Finset.mem_of_mem_erase h)
  · intro x hx hX hh
    rw [nbr_erase]
    exact (Finset.erase_subset _ _).trans (g.step x (Finset.mem_of_mem_erase hx) hX hh)
  · intro x hx hX hh T hT
    exact g.joined x (Finset.mem_of_mem_erase hx) hX hh T (mem_base.mp hT).1

theorem Trap.rest (g : Trap F c A σ X) (y : Vtx) {x : Vtx}
    (hx : x ∈ F) (hX : x ∈ X) (hh : σ x = some c) {T : Board}
    (hT : T ∈ A.rest y) (h : x ∈ T) : y ∈ X ∧ T ⊆ X := by
  obtain ⟨S,hS,hy,rfl⟩ := mem_rest.mp hT
  have H := g.joined x hx hX hh S hS (Finset.mem_of_mem_erase h)
  exact ⟨H hy,(Finset.erase_subset _ _).trans H⟩

theorem Trap.touch (g : Trap F c A σ X) (hy : y ∈ F) {x : Vtx}
    (hx : x ∈ F) (hX : x ∈ X) (hh : σ x = some c) (h : x ∈ A.join y (nbr F y)) : y ∈ X := by
  rcases Finset.mem_union.mp h with hn|hl
  · exact g.step x hx hX hh (mem_nbr.mpr ⟨hy,(mem_nbr.mp hn).2.rev⟩)
  · obtain ⟨T,hT,ht⟩ := mem_cover.mp hl
    exact (g.rest y hx hX hh hT ht).1

theorem Trap.allJoin (g : Trap F c A σ X) (hy : y ∈ F) (hY : y ∈ X)
    (hs : σ y = some c) : A.join y (nbr F y) ⊆ X := by
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · exact g.step y hy hY hs h
  obtain ⟨T,hT,ht⟩ := mem_cover.mp h
  obtain ⟨S,hS,hy',rfl⟩ := mem_rest.mp hT
  exact g.joined y hy hY hs S hS hy' (Finset.mem_of_mem_erase ht)

theorem join_avoids (A : Side) (F : Board) (y : Vtx) : y ∉ A.join y (nbr F y) := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · exact (Finset.notMem_erase y F) (nbr_sub _ _ h)
  obtain ⟨T,hT,ht⟩ := mem_cover.mp h
  obtain ⟨S,_,_,rfl⟩ := mem_rest.mp hT
  exact Finset.notMem_erase _ _ ht

theorem Trap.of_mark (g : Trap F c (A.mark S) σ X) : Trap F c A σ X :=
  ⟨g.full,fun x hx hX hh h => g.unmarked x hx hX hh (Finset.mem_union_left _ h),g.step,g.joined⟩

theorem Trap.of_push (g : Trap F c (A.push S) σ X) : Trap F c A σ X :=
  ⟨g.full,g.unmarked,g.step,fun x hx hX hh T hT => g.joined x hx hX hh T
    (List.mem_cons_of_mem _ hT)⟩

theorem Trap.of_load {L : List Board} (g : Trap F c (A.load L) σ X) : Trap F c A σ X :=
  ⟨g.full,g.unmarked,g.step,fun x hx hX hh T hT => g.joined x hx hX hh T
    (List.mem_append.mpr (Or.inr hT))⟩

def SameOff (y : Vtx) (X Y : Board) := ∀ x, x ≠ y → (x ∈ X ↔ x ∈ Y)

theorem same_erase (y : Vtx) (X : Board) : SameOff y X (X.erase y) := by
  intro x hx
  simp [hx]

theorem same_insert (y : Vtx) (X : Board) : SameOff y X (insert y X) := by
  intro x hx
  simp [hx]

theorem SameOff.lift (h : SameOff y X Y) (hS : S ⊆ X) (hy : y ∉ S) : S ⊆ Y := by
  intro z hz
  exact (h z (by rintro rfl; contradiction)).mp (hS hz)

theorem Trap.up (g : Trap (F.erase y) c (A.base y) σ X) (h : SameOff y X Y)
    (hy : y ∈ Y → σ y ≠ none)
    (hown : y ∈ Y → σ y = some c → y ∉ A.marks ∧ A.join y (nbr F y) ⊆ X)
    (hk : ∀ x ∈ F.erase y, x ∈ X → σ x = some c → x ∈ A.join y (nbr F y) → y ∈ Y)
    (hr : ∀ x ∈ F.erase y, x ∈ X → σ x = some c → ∀ T ∈ A.rest y, x ∈ T → T ⊆ X) :
    Trap F c A σ Y := by
  have kn (hy' : y ∈ Y) (hh : σ y = some c) : A.join y (nbr F y) ⊆ Y :=
    h.lift (hown hy' hh).2 (join_avoids A F y)
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx hY
    by_cases he : x = y
    · exact he.symm ▸ hy (he ▸ hY)
    exact g.full x (Finset.mem_erase.mpr ⟨he,hx⟩) ((h x he).mpr hY)
  · intro x hx hY hh hm
    by_cases he : x = y
    · subst x
      exact (hown hY hh).1 hm
    exact g.unmarked x (Finset.mem_erase.mpr ⟨he,hx⟩) ((h x he).mpr hY) hh
      (Finset.mem_erase.mpr ⟨he,hm⟩)
  · intro x hx hY hh z hz
    by_cases he : x = y
    · subst x
      exact kn hY hh (Finset.mem_union_left _ hz)
    have hx' := Finset.mem_erase.mpr ⟨he,hx⟩
    have hX := (h x he).mpr hY
    by_cases hz' : z = y
    · subst z
      exact hk x hx' hX hh (Finset.mem_union_left _ (mem_nbr.mpr ⟨hx,(mem_nbr.mp hz).2.rev⟩))
    exact (h _ hz').mp (g.step x hx' hX hh (by rw [nbr_erase]; exact Finset.mem_erase.mpr ⟨hz',hz⟩))
  intro x hx hY hh T hT htx z hz
  by_cases ht : y ∈ T
  · have ht' : T.erase y ∈ A.rest y := mem_rest.mpr ⟨T,hT,ht,rfl⟩
    have mem {v} (hv : v ≠ y) (htv : v ∈ T) : v ∈ A.join y (nbr F y) :=
      Finset.mem_union_right _ (mem_cover.mpr ⟨T.erase y,ht',Finset.mem_erase.mpr ⟨hv,htv⟩⟩)
    by_cases he : x = y
    · subst x
      by_cases hz' : z = y
      · exact hz'.symm ▸ hY
      exact kn hY hh (mem hz' hz)
    have hx' := Finset.mem_erase.mpr ⟨he,hx⟩
    have hX := (h x he).mpr hY
    by_cases hz' : z = y
    · subst z
      exact hk x hx' hX hh (mem he htx)
    exact (h _ hz').mp (hr x hx' hX hh _ ht' (Finset.mem_erase.mpr ⟨he,htx⟩)
      (Finset.mem_erase.mpr ⟨hz',hz⟩))
  have he : x ≠ y := by rintro rfl; contradiction
  exact h.lift (g.joined x (Finset.mem_erase.mpr ⟨he,hx⟩) ((h x he).mpr hY) hh T
    (mem_base.mpr ⟨hT,ht⟩) htx) ht hz

theorem Safe.lower (s : Safe F c A σ) (h : SameOff y X Y) (g : Trap F c A σ Y) :
    (∀ x ∈ F.erase y, x ∈ X → σ x ≠ some c) ∧ (∀ T ∈ (A.base y).groups, ¬ T ⊆ X) := by
  refine ⟨fun x hx hX => (s Y g).1 x (Finset.mem_of_mem_erase hx)
    ((h x (Finset.mem_erase.mp hx).1).mp hX),?_⟩
  intro T hT ht
  exact (s Y g).2 T (mem_base.mp hT).1 (h.lift ht (mem_base.mp hT).2)

theorem Safe.raise (s : Safe (F.erase y) c A σ) {D : Side}
    (h : ∀ X, Trap F c D σ X → Trap (F.erase y) c A σ X)
    (hg : ∀ T ∈ (D.base y).groups, T ∈ A.groups)
    (he : ∀ X, Trap F c D σ X → y ∈ X → σ y ≠ some c ∧ ∀ T ∈ D.rest y, ¬ T ⊆ X) :
    Safe F c D σ := by
  intro X g
  have H := s X (h X g)
  constructor
  · intro x hx hX
    by_cases hc : x = y
    · subst x
      exact (he X g hX).1
    exact H.1 x (Finset.mem_erase.mpr ⟨hc,hx⟩) hX
  intro T hT ht
  by_cases hty : y ∈ T
  · exact (he X g (ht hty)).2 _ (mem_rest.mpr ⟨T,hT,hty,rfl⟩) ((Finset.erase_subset _ _).trans ht)
  exact H.2 T (hg T (mem_base.mpr ⟨hT,hty⟩)) ht

theorem safe_open (hy : y ∈ F) (hn : σ y = none ∨ (σ y = some c ∧ y ∈ A.marks)) :
    Safe F c A σ ↔ Safe (F.erase y) c (A.openAt y (nbr F y)) σ := by
  have h0 (X) (g : Trap F c A σ X) : y ∉ X := by
    intro h
    rcases hn with hs|⟨hs,hM⟩
    · exact g.full y hy h hs
    exact g.unmarked y hy h hs hM
  constructor
  · intro s X g
    have ng (x) (hx : x ∈ F.erase y) (hX : x ∈ X) (hh : σ x = some c)
        (hk : x ∈ A.join y (nbr F y)) : False :=
      g.unmarked x hx hX hh (Finset.mem_union_right _ hk)
    apply s.lower (same_erase y X)
    apply (Trap.of_mark g).up (same_erase _ _)
    · exact fun h => (Finset.notMem_erase _ _ h).elim
    · exact fun h => (Finset.notMem_erase _ _ h).elim
    · exact fun x hx hX hh hk => (ng x hx hX hh hk).elim
    exact fun x hx hX hh T hT ht =>
      (ng x hx hX hh (Finset.mem_union_right _ (mem_cover.mpr ⟨T,hT,ht⟩))).elim
  intro s
  apply s.raise _ (fun _ h => h) (fun X g h => (h0 X g h).elim)
  intro X g
  have d := g.down y
  refine ⟨d.full,?_,d.step,d.joined⟩
  intro x hx hX hh h
  exact (Finset.mem_union.mp h).elim (d.unmarked x hx hX hh)
    (fun hk => h0 X g (g.touch hy (Finset.mem_of_mem_erase hx) hX hh hk))

theorem safe_opp (hσ : σ y = some (!c)) :
    Safe F c A σ ↔ Safe (F.erase y) c (A.opp y) σ := by
  have hn : σ y ≠ some c := by simp [hσ]
  constructor
  · intro s X g
    have H : Trap F c A σ (insert y X) := by
      apply (Trap.of_load g).up (same_insert _ _)
      · simp [hσ]
      · exact fun _ h => (hn h).elim
      · exact fun _ _ _ _ _ => Finset.mem_insert_self _ _
      exact fun x hx hX hh T hT => g.joined x hx hX hh T (mem_opp.mpr (Or.inl hT))
    have l := s.lower (same_insert _ _) H
    refine ⟨l.1,?_⟩
    intro T hT ht
    rcases mem_opp.mp hT with hl|hb
    · obtain ⟨S,hS,_,rfl⟩ := mem_rest.mp hl
      apply (s _ H).2 _ hS
      intro x hx
      by_cases he : x = y
      · simp [he]
      exact Finset.mem_insert_of_mem (ht (Finset.mem_erase.mpr ⟨he,hx⟩))
    exact l.2 _ hb ht
  intro s
  have H (X) (g : Trap F c A σ X) : Trap (F.erase y) c (A.opp y) σ X := by
    have d := g.down y
    refine ⟨d.full,d.unmarked,d.step,?_⟩
    intro x hx hX hh T hT ht
    rcases mem_opp.mp hT with hl|hb
    · exact (g.rest y (Finset.mem_of_mem_erase hx) hX hh hl ht).2
    exact d.joined x hx hX hh T hb ht
  exact s.raise H (fun _ h => mem_opp.mpr (Or.inr h))
    (fun X g _ => ⟨hn,fun T hT => (s _ (H X g)).2 T (mem_opp.mpr (Or.inl hT))⟩)

theorem safe_own (hy : y ∈ F) (hσ : σ y = some c) :
    Safe F c A σ ↔ Safe (F.erase y) c (A.own y (nbr F y)) σ := by
  unfold Side.own
  split
  · exact safe_open hy (Or.inr ⟨hσ,by assumption⟩)
  next hm =>
    let K := A.join y (nbr F y)
    constructor
    · intro s X g
      let Y := if K ⊆ X then insert y X else X.erase y
      have o : SameOff y X Y := by
        unfold Y
        split
        · exact same_insert _ _
        exact same_erase _ _
      have e : y ∈ Y ↔ K ⊆ X := by unfold Y; split <;> simp_all only [Finset.mem_insert,eq_self,
        true_or,Finset.notMem_erase]
      have kn (x) (hx : x ∈ F.erase y) (hX : x ∈ X) (hh : σ x = some c)
          (hk : x ∈ K) : K ⊆ X := g.joined x hx hX hh K List.mem_cons_self hk
      have H : Trap F c A σ Y := by
        apply (Trap.of_push g).up o
        · simp [hσ]
        · exact fun h _ => ⟨hm,e.mp h⟩
        · exact fun x hx hX hh hk => e.mpr (kn x hx hX hh hk)
        intro x hx hX hh T hT ht z hz
        have inc : T ⊆ K := fun _ h => Finset.mem_union_right _ (mem_cover.mpr ⟨T,hT,h⟩)
        exact kn x hx hX hh (inc ht) (inc hz)
      have L := s.lower o H
      refine ⟨L.1,?_⟩
      intro T hT ht
      rcases List.mem_cons.mp hT with rfl|h
      · exact (s Y H).1 y hy (e.mpr ht) hσ
      exact L.2 T h ht
    intro s
    have H (X) (g : Trap F c A σ X) : Trap (F.erase y) c ((A.base y).push K) σ X := by
      have d := g.down y
      refine ⟨d.full,d.unmarked,d.step,?_⟩
      intro x hx hX hh T hT ht
      rcases List.mem_cons.mp hT with rfl|h
      · exact g.allJoin hy (g.touch hy (Finset.mem_of_mem_erase hx) hX hh ht) hσ
      exact d.joined x hx hX hh T h ht
    exact s.raise H (fun _ h => List.mem_cons_of_mem _ h)
      (fun X g h => ((s _ (H X g)).2 _ List.mem_cons_self (g.allJoin hy h hσ)).elim)

theorem legal_vac (hy : y ∈ F) (hσ : σ y = none) {B : Side} :
    Legal F c A B σ ↔ Legal (F.erase y) c (A.openAt y (nbr F y)) (B.openAt y (nbr F y)) σ :=
  and_congr (safe_open hy (.inl hσ)) (safe_open hy (.inl hσ))

theorem legal_own (hy : y ∈ F) (hσ : σ y = some c) {B : Side} :
    Legal F c A B σ ↔ Legal (F.erase y) c (A.own y (nbr F y)) (B.opp y) σ :=
  and_congr (safe_own hy hσ) (safe_opp (by simpa using hσ))

end Go94
end

/- OeisA094777.Counts -/
/-!
Count assignments with the unique vacant extension off the board. Restricting
to a given value and erasing that site gives a bijection onto the corresponding
reduced problem. The count splits over the three possible values.
-/

noncomputable section
namespace Go94

def games (F : Board) (c : Bool) (A B : Side) : Set Posn :=
  {σ | (∀ x, x ∉ F → σ x = none) ∧ Legal F c A B σ}

def wt (D : Set Posn) : ℝ := D.ncard
def Z (F : Board) (c : Bool) (A B : Side) := wt (games F c A B)
def part (D : Set Posn) (y : Vtx) (v : Spin) : Set Posn := {σ | σ ∈ D ∧ σ y = v}

variable {F T : Board} {c : Bool} {A B A' B' : Side} {σ τ : Posn} {y : Vtx}
  {D E : Set Posn} {v : Spin}

theorem games_fin (F c A B) : (games F c A B).Finite := by
  let r : Posn → (↥F → Spin) := fun s x => s x
  apply Set.Finite.of_injOn (f := r) (t := Set.univ) (fun _ _ => Set.mem_univ _) _ Set.finite_univ
  intro σ hσ τ hτ he
  funext x
  by_cases hx : x ∈ F
  · exact congrFun he ⟨x,hx⟩
  exact (hσ.1 x hx).trans (hτ.1 x hx).symm

theorem wt_nn (D) : 0 ≤ wt D := Nat.cast_nonneg _
theorem Z_nn (F c A B) : 0 ≤ Z F c A B := wt_nn _

theorem Z_pos (a : A.Fits F) (b : B.Fits F) (ha : A.Live) (hb : B.Live) :
    0 < Z F c A B := by
  unfold Z wt
  exact_mod_cast (Set.ncard_pos (games_fin F c A B)).mpr
    ⟨fun _ => none,fun _ _ => rfl,safe_empty a ha,safe_empty b hb⟩

theorem Z_zero (h : ¬ (A.Live ∧ B.Live)) (F c) : Z F c A B = 0 := by
  have e : games F c A B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hσ =>
    h ⟨hσ.2.1.live,hσ.2.2.live⟩
  simp [Z,e,wt]

theorem Z_rev (F c A B) : Z F c A B = Z F (!c) B A := by
  have e : games F c A B = games F (!c) B A := Set.ext fun σ => and_congr_right' (legal_rev F c A B σ)
  rw [Z,Z,e]

theorem part_fin (h : D.Finite) (y v) : (part D y v).Finite := h.subset (fun _ h => h.1)

theorem wt_mono (h : D ⊆ E) (he : E.Finite) : wt D ≤ wt E := by
  unfold wt
  exact_mod_cast Set.ncard_le_ncard h he

theorem wt_union (h : Disjoint D E) (hd : D.Finite) (he : E.Finite) :
    wt (D ∪ E) = wt D + wt E := by simp [wt,Set.ncard_union_eq h hd he]

theorem wt_cover {S : Set Posn} (h : S ⊆ D ∪ E) (hd : D.Finite) (he : E.Finite) :
    wt S ≤ wt D + wt E := by
  apply le_trans (wt_mono h (hd.union he))
  unfold wt
  exact_mod_cast Set.ncard_union_le D E

theorem wt_split (h : D.Finite) (y : Vtx) (c : Bool) :
    wt D = wt (part D y none) + wt (part D y (some c)) + wt (part D y (some (!c))) := by
  have p : D = (part D y none ∪ part D y (some c)) ∪ part D y (some (!c)) := by
    ext σ
    simp only [part,Set.mem_union,Set.mem_ofPred_eq]
    cases c <;> cases σ y with
    | none => simp
    | some d => cases d <;> simp
  have h1 : Disjoint (part D y none) (part D y (some c)) := by
    rw [Set.disjoint_left]
    intro σ a b
    cases a.2.symm.trans b.2
  have h2 : Disjoint (part D y none ∪ part D y (some c)) (part D y (some (!c))) := by
    rw [Set.disjoint_left]
    rintro σ (a|a) b <;> simpa [a.2] using b.2
  exact (congrArg wt p).trans ((wt_union h2 ((part_fin h _ _).union (part_fin h _ _))
    (part_fin h _ _)).trans (by rw [wt_union h1 (part_fin h _ _) (part_fin h _ _)]))

theorem update_inj : Set.InjOn (fun σ => Function.update σ y (none : Spin)) (part D y v) := by
  intro σ hσ τ hτ he
  funext x
  by_cases hx : x = y
  · rw [hx,hσ.2,hτ.2]
  simpa only [Function.update_of_ne hx] using congrFun he x

theorem Legal.smaller (h : Legal F c A B σ) (d : ∀ x ∈ F, τ x ≠ none → σ x = τ x) :
    Legal F c A B τ := ⟨h.1.erase d,h.2.erase d⟩

theorem games_erase (h : σ ∈ games F c A B) (y : Vtx) :
    Function.update σ y none ∈ games F c A B := by
  constructor
  · intro x hx
    by_cases he : x = y
    · simp [he]
    rw [Function.update_of_ne he,h.1 x hx]
  apply h.2.smaller
  intro x hx hh
  by_cases he : x = y
  · simp [he] at hh
  rw [Function.update_of_ne he]

theorem wt_reduce (hy : y ∈ F) (v : Spin)
    (h : ∀ σ, σ y = v → (Legal F c A B σ ↔ Legal (F.erase y) c A' B' σ)) :
    wt (part (games F c A B) y v) = Z (F.erase y) c A' B' := by
  unfold Z wt
  apply congrArg (Nat.cast : ℕ → ℝ)
  refine Set.ncard_congr (fun σ _ => Function.update σ y none) ?_
    (fun _ _ hσ hτ he => update_inj hσ hτ he) ?_
  · intro σ hσ
    constructor
    · intro x hx
      by_cases he : x = y
      · simp [he]
      rw [Function.update_of_ne he,hσ.1.1 x (fun h => hx (Finset.mem_erase.mpr ⟨he,h⟩))]
    apply ((h σ hσ.2).mp hσ.1.2).smaller
    intro x hx _
    rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  intro τ hτ
  refine ⟨Function.update τ y v,⟨⟨?_,?_⟩,Function.update_self _ _ _⟩,?_⟩
  · intro x hx
    have he : x ≠ y := by rintro rfl; contradiction
    rw [Function.update_of_ne he,hτ.1 x (fun h => hx (Finset.mem_of_mem_erase h))]
  · apply (h _ (Function.update_self _ _ _)).mpr
    apply hτ.2.smaller
    intro x hx _
    rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  rw [Function.update_idem,← hτ.1 y (Finset.notMem_erase _ _),Function.update_eq_self]

theorem wt_vac (hy : y ∈ F) (c A B) :
    wt (part (games F c A B) y none) =
      Z (F.erase y) c (A.openAt y (nbr F y)) (B.openAt y (nbr F y)) :=
  wt_reduce hy _ fun _ h => legal_vac hy h

theorem wt_own (hy : y ∈ F) (c A B) :
    wt (part (games F c A B) y (some c)) =
      Z (F.erase y) c (A.own y (nbr F y)) (B.opp y) :=
  wt_reduce hy _ fun _ h => legal_own hy h

theorem wt_opp (hy : y ∈ F) (c A B) :
    wt (part (games F c A B) y (some (!c))) =
      Z (F.erase y) c (A.opp y) (B.own y (nbr F y)) := by
  refine wt_reduce hy _ fun σ h => ?_
  rw [legal_rev F,legal_own hy h,legal_rev (F.erase y) c]

theorem Z_split (hy : y ∈ F) (c A B) :
    Z F c A B = Z (F.erase y) c (A.openAt y (nbr F y)) (B.openAt y (nbr F y)) +
      Z (F.erase y) c (A.own y (nbr F y)) (B.opp y) +
      Z (F.erase y) c (A.opp y) (B.own y (nbr F y)) := by
  rw [Z,wt_split (games_fin _ _ _ _) y c,wt_vac hy,wt_own hy,wt_opp hy]

end Go94
end

/- OeisA094777.Erase -/
/-!
Erasure is injective with the erased color fixed, even when occupancy of
other vertices has been prescribed. Apply it successively to bound the cost
of replacing marks by a fixed group.
-/

noncomputable section
namespace Go94

def occupied (D : Set Posn) (T : Board) : Set Posn := {σ | σ ∈ D ∧ ∀ x ∈ T, σ x ≠ none}

variable {F T S : Board} {c : Bool} {A B : Side} {y : Vtx} {D : Set Posn}

theorem occ_fin (h : D.Finite) (S) : (occupied D S).Finite := h.subset fun _ h => h.1

theorem branch_le (h : D.Finite) (g : ∀ σ ∈ D, Function.update σ y none ∈ D) (c) :
    wt (part D y (some c)) ≤ wt (part D y none) := by
  unfold wt
  exact_mod_cast Set.ncard_le_ncard_of_injOn (s := part D y (some c)) (t := part D y none) (fun σ => Function.update σ y none)
    (fun σ hσ => ⟨g σ hσ.1,Function.update_self _ _ _⟩) update_inj (part_fin h y none)

theorem color_bound (F c A B y) :
    wt (part (games F c A B) y (some c)) ≤ (1/2:ℝ) * Z F c A B := by
  have f := games_fin F c A B
  have h := branch_le f (fun σ hσ => games_erase hσ y) c
  have g := wt_nn (part (games F c A B) y (some (!c)))
  unfold Z
  linarith [wt_split f y c]

theorem occ_bound (F c A B T) :
    wt (occupied (games F c A B) T) ≤ (2/3:ℝ)^T.card * Z F c A B := by
  induction T using Finset.induction_on with
  | empty =>
    have e : occupied (games F c A B) ∅ = games F c A B := by ext; simp [occupied]
    simp [e,Z]
  | @insert y T hy ih =>
    let D := occupied (games F c A B) T
    have f := occ_fin (games_fin F c A B) T
    have d (σ) (hσ : σ ∈ D) : Function.update σ y none ∈ D := by
      refine ⟨games_erase hσ.1 y,?_⟩
      intro x hx
      have he : x ≠ y := by rintro rfl; contradiction
      rw [Function.update_of_ne he]
      exact hσ.2 x hx
    have hc : occupied (games F c A B) (insert y T) ⊆
        part D y (some true) ∪ part D y (some false) := by
      intro σ hσ
      have h : σ ∈ D := ⟨hσ.1,fun x hx => hσ.2 x (Finset.mem_insert_of_mem hx)⟩
      have he := hσ.2 y (Finset.mem_insert_self _ _)
      cases hv : σ y with
      | none => contradiction
      | some b => cases b; exact Or.inr ⟨h,hv⟩; exact Or.inl ⟨h,hv⟩
    apply le_trans (wt_cover hc (part_fin f _ _) (part_fin f _ _))
    rw [Finset.card_insert_of_notMem hy,pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by norm_num))
    have s := wt_split f y true
    change wt D = wt (part D y none) + wt (part D y (some true)) +
      wt (part D y (some false)) at s
    have g (b) : wt (part D y (some b)) ≤ wt (part D y none) := branch_le f d b
    change _ ≤ 2/3 * wt D
    linarith [g true,g false]

theorem L_bound (F c) (A B : Side) (y) :
    1/2 * Z F c (A.mark {y}) B ≤ Z F c A B ∧ Z F c A B ≤ Z F c (A.mark {y}) B := by
  have h : games F c (A.mark {y}) B ⊆ games F c A B ∪
      part (games F c (A.mark {y}) B) y (some c) := by
    intro σ hσ
    by_cases he : σ y = some c
    · exact Or.inr ⟨hσ,he⟩
    refine Or.inl ⟨hσ.1,hσ.2.1.unmark ?_,hσ.2.2⟩
    simpa using he
  constructor
  · have H : Z F c (A.mark {y}) B ≤ Z F c A B + wt (part (games F c (A.mark {y}) B) y (some c)) :=
      wt_cover h (games_fin _ _ _ _) (part_fin (games_fin _ _ _ _) _ _)
    linarith [color_bound F c (A.mark {y}) B y]
  exact wt_mono (fun σ hσ => ⟨hσ.1,hσ.2.1.mark _,hσ.2.2⟩) (games_fin _ _ _ _)

theorem P_bound (hs : S ⊆ F) (c) (A B : Side) :
    (1-(2/3:ℝ)^S.card) * Z F c (A.mark S) B ≤ Z F c (A.push S) B ∧
      Z F c (A.push S) B ≤ Z F c (A.mark S) B := by
  have h : games F c (A.mark S) B ⊆ games F c (A.push S) B ∪
      occupied (games F c (A.mark S) B) S := by
    intro σ hσ
    by_cases he : ∀ x ∈ S, σ x ≠ none
    · exact Or.inr ⟨hσ,he⟩
    push Not at he
    obtain ⟨x,hx,hx'⟩ := he
    exact Or.inl ⟨hσ.1,hσ.2.1.push_of_vac (hs hx) hx hx',hσ.2.2⟩
  constructor
  · have H : Z F c (A.mark S) B ≤ Z F c (A.push S) B + wt (occupied (games F c (A.mark S) B) S) :=
      wt_cover h (games_fin _ _ _ _) (occ_fin (games_fin _ _ _ _) _)
    linarith [occ_bound F c (A.mark S) B S]
  exact wt_mono (fun σ hσ => ⟨hσ.1,hσ.2.1.mark_of_push,hσ.2.2⟩) (games_fin _ _ _ _)

end Go94
end

/- OeisA094777.Weights -/
/-!
Carry counts for two boards as a pair. A factor is a simultaneous multiplier
for the two counts. In a branch with zero denominator on both boards we can
use a constant multiplier. No conditional probability at zero is needed.
-/

noncomputable section
namespace Go94

abbrev Twin := ℝ × ℝ

def lower (e : Bool) (S : Board) : ℝ := if e then 1-(2/3:ℝ)^S.card else 1/2

def Factor (ε : ℝ) (e : Bool) (S : Board) (U V : Twin) :=
  ∃ q : Twin, Near e ε q.1 q.2 ∧ lower e S ≤ q.1 ∧ lower e S ≤ q.2 ∧ V = U*q

def Chain (ε : ℝ) (k m : ℕ) (U V : Twin) :=
  ∃ q : Twin, Pack ε k m q.1 q.2 ∧ V = U*q

variable {ε : ℝ} {e c : Bool} {k m n : ℕ} {S T : Board} {U V W : Twin}

theorem lower_le (e S) : lower e S ≤ 1 := by
  cases e <;> simp only [lower,Bool.false_eq_true,↓reduceIte]
  · norm_num
  · exact sub_le_self _ (by positivity)

theorem Factor.same (hε : 0 ≤ ε) (U : Twin) (e S) : Factor ε e S U U :=
  ⟨1,fixedNear _ oneI hε,lower_le _ _,lower_le _ _,(mul_one _).symm⟩

theorem Factor.zero (hε : 0 ≤ ε) (U : Twin) : Factor ε true ∅ U 0 :=
  ⟨0,fixedNear _ zeroI hε,by simp [lower],by simp [lower],(mul_zero _).symm⟩

theorem Chain.start (hε : 0 ≤ ε) (U) : Chain ε 0 0 U U :=
  ⟨1,Pack.empty hε,(mul_one _).symm⟩

theorem Chain.extend (h : Chain ε k m U V) (hε : 0 ≤ ε) (g : Factor ε e S V W) :
    Chain ε (pushK e k) (pushM e m) U W := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,h1,h2,rfl⟩ := g
  exact ⟨p*q,hp.extend hε hq (by rintro rfl; exact ⟨h1,h2⟩),mul_assoc _ _ _⟩

theorem Chain.pad (h : Chain ε k m U V) (hε : 0 ≤ ε) (g : m ≤ n) : Chain ε k n U V := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p,hp.pad hε g,rfl⟩

theorem Chain.dead (hε : 0 ≤ ε) (k) (h : 0 < n) (U) : Chain ε k n U 0 :=
  ⟨0,Pack.zero hε h,(mul_zero _).symm⟩

structure Duo where
  west : Board
  east : Board
  zone : Board

def Duo.cost (D : Duo) (c : Bool) (A B : Side) : Twin :=
  (Z D.west c A B,Z D.east c A B)

def Duo.Good (D : Duo) := D.zone ⊆ D.west ∧ D.zone ⊆ D.east

def Duo.cut (D : Duo) (y : Vtx) : Duo :=
  ⟨D.west.erase y,D.east.erase y,D.zone.erase y ∪ nbr D.west y⟩

def Side.change (A : Side) (e : Bool) (S : Board) := if e then A.push S else A

def Kind (e : Bool) (S : Board) (B : Side) := e = false → ∃ y ∈ B.marks, S = {y}

variable {D : Duo} {A B : Side} {F : Board} {y : Vtx}

theorem cost_rev (D : Duo) (c A B) : D.cost c A B = D.cost (!c) B A :=
  Prod.ext (Z_rev _ _ _ _) (Z_rev _ _ _ _)

theorem cost_zero (h : ¬ (A.Live ∧ B.Live)) (D : Duo) (c) : D.cost c A B = 0 :=
  Prod.ext (Z_zero h _ _) (Z_zero h _ _)

theorem cost_void (D : Duo) (c) (A B : Side) : D.cost c (A.push ∅) B = 0 := by
  apply cost_zero
  intro h
  exact Finset.not_nonempty_empty (h.1 _ List.mem_cons_self)

theorem after_dead (h : ¬ (A.Live ∧ B.Live)) (e S) : ¬ ((A.change e S).Live ∧ B.Live) := by
  intro g
  apply h
  cases e
  · exact g
  · exact ⟨fun T ht => g.1 _ (List.mem_cons_of_mem _ ht),g.2⟩

theorem cost_dead (h : ¬ (A.Live ∧ B.Live)) (D : Duo) (c e S) (hε : 0 ≤ ε) :
    Factor ε e S (D.cost c (A.mark S) B) (D.cost c (A.change e S) B) := by
  rw [cost_zero (A := A.mark S) (B := B) h,cost_zero (after_dead h e S)]
  exact Factor.same hε _ _ _

theorem change_bound (hs : S ⊆ F) (hk : Kind e S B) (A : Side) (c) :
    lower e S * Z F c (A.mark S) B ≤ Z F c (A.change e S) B ∧
      Z F c (A.change e S) B ≤ Z F c (A.mark S) B := by
  cases e
  · obtain ⟨y,_,rfl⟩ := hk rfl
    exact L_bound _ _ _ _ _
  exact P_bound hs _ _ _

theorem Side.Fits.mono {X Y : Board} (h : A.Fits X) (hs : X ⊆ Y) : A.Fits Y :=
  fun T ht => (h T ht).trans hs

theorem cost_pos (hD : D.Good) (ha : A.Fits D.zone) (hb : B.Fits D.zone)
    (h : A.Live ∧ B.Live) (c) :
    0 < (D.cost c A B).1 ∧ 0 < (D.cost c A B).2 :=
  ⟨Z_pos (ha.mono hD.1) (hb.mono hD.1) h.1 h.2,Z_pos (ha.mono hD.2) (hb.mono hD.2) h.1 h.2⟩

theorem lower_third (e : Bool) (h : S.Nonempty) : 1/3 ≤ lower e S := by
  cases e
  · norm_num [lower]
  have ht := pow_le_pow_of_le_one (show (0:ℝ) ≤ 2/3 by norm_num)
    (show (2:ℝ)/3 ≤ 1 by norm_num) (show 1 ≤ S.card from Finset.card_pos.mpr h)
  simp only [lower,↓reduceIte]
  linarith

theorem factor_init {U V : Twin} (hU : 0 < U.1 ∧ 0 < U.2)
    (hs : S.Nonempty)
    (h1 : lower e S * U.1 ≤ V.1 ∧ V.1 ≤ U.1)
    (h2 : lower e S * U.2 ≤ V.2 ∧ V.2 ≤ U.2) :
    Factor 3 e S U V := by
  have hl := lower_third e hs
  have a := (le_div_iff₀ hU.1).mpr h1.1
  have b := (le_div_iff₀ hU.2).mpr h2.1
  refine ⟨(V.1/U.1,V.2/U.2),initial _ ⟨hl.trans a,(div_le_one hU.1).mpr h1.2⟩
    ⟨hl.trans b,(div_le_one hU.2).mpr h2.2⟩,a,b,?_⟩
  exact Prod.ext (mul_div_cancel₀ _ hU.1.ne').symm (mul_div_cancel₀ _ hU.2.ne').symm

theorem factor_build (hD : D.Good) (ha : A.Fits D.zone) (hb : B.Fits D.zone)
    (h : A.Live ∧ B.Live) (hs : S ⊆ D.zone) (hk : Kind e S B) (c)
    {q : Twin} (hq : Near e ε q.1 q.2)
    (he : D.cost c (A.change e S) B = D.cost c (A.mark S) B * q) :
    Factor ε e S (D.cost c (A.mark S) B) (D.cost c (A.change e S) B) := by
  have H := cost_pos (A := A.mark S) hD ha hb h c
  refine ⟨q,hq,?_,?_,he⟩
  · apply le_of_mul_le_mul_right _ H.1
    rw [mul_comm q.1,← Prod.fst_mul,← he]
    exact (change_bound (hs.trans hD.1) hk A c).1
  · apply le_of_mul_le_mul_right _ H.2
    rw [mul_comm q.2,← Prod.snd_mul,← he]
    exact (change_bound (hs.trans hD.2) hk A c).1

theorem Kind.empty (hk : Kind e ∅ B) (hε : 0 ≤ ε) (D : Duo) (A : Side) (c) :
    Factor ε e ∅ (D.cost c (A.mark ∅) B) (D.cost c (A.change e ∅) B) := by
  cases e
  · obtain ⟨y,_,h⟩ := hk rfl
    simp at h
  · rw [show A.change true ∅ = A.push ∅ from rfl,cost_void]
    exact Factor.zero hε _

end Go94
end

/- OeisA094777.Capacity -/
/-!
Account for each free edge and each incident unresolved group. A requested
change uses one extra incidence at each designated vertex. Elimination releases
exactly the incidences needed for new groups and recursive requests.
-/

noncomputable section
namespace Go94

def bit (x : Vtx) (S : Board) : ℕ := if x ∈ S then 1 else 0
def hits (x : Vtx) (L : List Board) : ℕ := (L.filter fun S => decide (x ∈ S)).length
def spent (F : Board) (A B : Side) (x : Vtx) :=
  (nbr F x).card + hits x A.groups + hits x B.groups

def Room (F : Board) (A B : Side) (S : Board) :=
  ∀ x ∈ F, spent F A B x + bit x S ≤ 4

def Supply (F : Board) (A B : Side) (L : List Board) :=
  ∀ x ∈ F, spent F A B x + hits x L ≤ 4

def Stable (D : Duo) (ε : ℝ) :=
  ∀ (c e : Bool) (A B : Side) (S : Board),
    A.Fits D.zone → B.Fits D.zone → S ⊆ D.zone → Kind e S B → Room D.west A B S →
    Factor ε e S (D.cost c (A.mark S) B) (D.cost c (A.change e S) B)

variable {x y : Vtx} {F S T N : Board} {A B : Side} {D : Duo} {ε : ℝ} {L : List Board}

theorem bit_mono (h : S ⊆ T) (x) : bit x S ≤ bit x T := by
  unfold bit
  split <;> split <;> first | omega | exact absurd (h (by assumption)) (by assumption)

theorem bit_join (x : Vtx) (S T : Board) : bit x (S ∪ T) ≤ bit x S + bit x T := by
  simp only [bit,Finset.mem_union]
  split_ifs <;> first | omega | tauto

theorem hits_cons (x T L) : hits x (T :: L) = bit x T + hits x L := by
  by_cases h : x ∈ T <;> simp [hits,bit,h,add_comm]

theorem hits_append (x L M) : hits x (L ++ M) = hits x L + hits x M := by
  simp [hits]

theorem bit_cover (x : Vtx) (L : List Board) : bit x (cover L) ≤ hits x L := by
  induction L with
  | nil => simp [bit,hits,cover]
  | cons T L ih =>
    rw [hits_cons]
    exact (bit_join x T (cover L)).trans (Nat.add_le_add_left ih _)

theorem card_rest (A : Side) (x) : (A.rest x).length = hits x A.groups := by
  simp [Side.rest,hits]

theorem hits_delete (A : Side) (h : x ≠ y) :
    hits x (A.base y).groups + hits x (A.rest y) = hits x A.groups := by
  unfold Side.base Side.rest
  simp only
  induction A.groups with
  | nil => rfl
  | cons T L ih =>
    by_cases hy : y ∈ T <;> by_cases hx : x ∈ T <;>
      simp [hy,hx,h,hits_cons,bit] at * <;> omega

theorem edge_delete (hx : x ∈ F) (hy : y ∈ F) :
    (nbr (F.erase y) x).card + bit x (nbr F y) = (nbr F x).card := by
  rw [nbr_erase]
  by_cases h : Edge x y
  · have hm := mem_nbr.mpr ⟨hy,h⟩
    have hn := mem_nbr.mpr ⟨hx,h.rev⟩
    rw [bit,if_pos hn,Finset.card_erase_add_one hm]
  have hm : y ∉ nbr F x := fun he => h (mem_nbr.mp he).2
  have hn : x ∉ nbr F y := fun he => h (mem_nbr.mp he).2.rev
  rw [bit,if_neg hn,Finset.erase_eq_of_notMem hm,add_zero]

theorem Room.rev (h : Room F A B S) : Room F B A S := by
  intro x hx
  unfold spent
  rw [add_right_comm (nbr F x).card]
  exact h x hx

theorem Room.restrict (h : Room F A B S) (g : T ⊆ S) : Room F A B T :=
  fun x hx => le_trans (Nat.add_le_add_left (bit_mono g _) _) (h x hx)

theorem Room.budget (h : Room F A B S) (hy : y ∈ F) (hs : y ∈ S) :
    (nbr F y).card + (A.rest y).length + (B.rest y).length ≤ 3 := by
  have k := h y hy
  rw [bit,if_pos hs,spent] at k
  rw [card_rest,card_rest]
  omega

theorem Room.cut (h : Room F A B S) (hy : y ∈ F) (hx : x ∈ F.erase y) :
    spent (F.erase y) (A.base y) (B.base y) x + bit x (nbr F y) +
      hits x (A.rest y) + hits x (B.rest y) + bit x (S.erase y) ≤ 4 := by
  have hx' := Finset.mem_erase.mp hx
  have H := h x hx'.2
  unfold spent at *
  have := edge_delete hx'.2 hy
  have := hits_delete A hx'.1
  have := hits_delete B hx'.1
  have := bit_mono (Finset.erase_subset y S) x
  omega

theorem stable_base (h : D.Good) : Stable D 3 := by
  intro c e A B S ha hb hs hk _
  by_cases g : A.Live ∧ B.Live
  · rcases S.eq_empty_or_nonempty with rfl|hne
    · exact hk.empty (by norm_num) D A c
    exact factor_init (cost_pos (A := A.mark S) h ha hb g c) hne
      (change_bound (hs.trans h.1) hk A c) (change_bound (hs.trans h.2) hk A c)
  exact cost_dead g D c e S (by norm_num)

theorem Side.Fits.mark (h : A.Fits F) (T) : (A.mark T).Fits F := h

theorem Side.Fits.load (h : A.Fits F) (g : cover L ⊆ F) : (A.load L).Fits F := by
  intro T ht
  rcases List.mem_append.mp ht with ht|ht
  · exact fun x hx => g (mem_cover.mpr ⟨T,ht,hx⟩)
  exact h T ht

theorem Side.Fits.push (h : A.Fits F) (g : T ⊆ F) : (A.push T).Fits F := by
  intro S hs
  rcases List.mem_cons.mp hs with rfl|ht
  · exact g
  exact h S ht

theorem Side.Fits.base (h : A.Fits D.zone) (y : Vtx) : (A.base y).Fits (D.cut y).zone := by
  intro S hs z hz
  obtain ⟨ht,hy⟩ := mem_base.mp hs
  exact Finset.mem_union_left _ (Finset.mem_erase.mpr
    ⟨by rintro rfl; contradiction,h S ht hz⟩)

theorem zone_erase (h : S ⊆ D.zone) (y : Vtx) : S.erase y ⊆ (D.cut y).zone := by
  intro z hz
  obtain ⟨he,hz'⟩ := Finset.mem_erase.mp hz
  exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he,h hz'⟩)

theorem zone_nbr (D : Duo) (y : Vtx) : nbr D.west y ⊆ (D.cut y).zone :=
  fun _ h => Finset.mem_union_right _ h

theorem Side.Fits.rest (h : A.Fits D.zone) (y : Vtx) : cover (A.rest y) ⊆ (D.cut y).zone := by
  intro z hz
  obtain ⟨T,hT,ht⟩ := mem_cover.mp hz
  obtain ⟨S,hS,_,rfl⟩ := mem_rest.mp hT
  exact zone_erase (h S hS) y ht

theorem Side.Fits.join (h : A.Fits D.zone) (y : Vtx) : A.join y (nbr D.west y) ⊆ (D.cut y).zone :=
  Finset.union_subset (zone_nbr D y) (h.rest y)

theorem Side.Fits.opp (h : A.Fits D.zone) (y : Vtx) : (A.opp y).Fits (D.cut y).zone :=
  (h.base y).load (h.rest y)

theorem Side.Fits.own (h : A.Fits D.zone) (y : Vtx) :
    (A.own y (nbr D.west y)).Fits (D.cut y).zone := by
  unfold Side.own
  split
  · exact h.base y
  exact (h.base y).push (h.join y)

theorem Side.Live.base (h : A.Live) (y : Vtx) : (A.base y).Live :=
  fun T ht => h T (mem_base.mp ht).1

theorem Room.drop (h : Room F A B S) (hy : y ∈ F) :
    Room (F.erase y) (A.base y) (B.base y) (nbr F y) := by
  intro x hx
  have := h.cut hy hx
  omega

theorem Room.supply (h : Room F A B S) (hy : y ∈ F) :
    Supply (F.erase y) (A.base y) (B.base y) (B.rest y) := by
  intro x hx
  have := h.cut hy hx
  omega

theorem Room.join (h : Room F A B S) (hy : y ∈ F) :
    Room (F.erase y) (A.base y) (B.opp y) (A.join y (nbr F y) ∪ S.erase y) := by
  intro x hx
  have H := h.cut hy hx
  have H1 := bit_join x (A.join y (nbr F y)) (S.erase y)
  have H2 : bit x (A.join y (nbr F y)) ≤ bit x (nbr F y) + hits x (A.rest y) :=
    (bit_join _ _ _).trans (Nat.add_le_add_left (bit_cover _ _) _)
  unfold spent at *
  change _ + hits x (B.rest y ++ (B.base y).groups) + _ ≤ _
  rw [hits_append]
  omega

theorem Room.own (h : Room F A B S) (hy : y ∈ F) :
    Room (F.erase y) (A.opp y) (B.own y (nbr F y)) (S.erase y) := by
  have H := (h.rev.join hy).rev
  intro x hx
  specialize H x hx
  unfold spent at *
  have := bit_mono (Finset.subset_union_right (s₁ := B.join y (nbr F y)) (s₂ := S.erase y)) x
  unfold Side.own
  split
  · exact (Nat.add_le_add_left this _).trans H
  · change _ + hits x (B.join y (nbr F y) :: (B.base y).groups) + _ ≤ _
    rw [hits_cons]
    have g := h.cut hy hx
    unfold spent at g
    have j : bit x (B.join y (nbr F y)) ≤ bit x (nbr F y) + hits x (B.rest y) :=
      (bit_join _ _ _).trans (Nat.add_le_add_left (bit_cover _ _) _)
    unfold Side.opp Side.load
    simp only [hits_append]
    omega

end Go94
end

/- OeisA094777.Products -/
/-!
Build a stone branch from the vacancy branch. Remove the opposite marks
one neighbor at a time, restore the opposite groups and, when necessary,
replace the marks of the joined group. Multipliers telescope in this order.
-/

noncomputable section
namespace Go94

variable {D : Duo} {ε : ℝ} {c e : Bool} {A B : Side} {N S T : Board} {U : Twin}
  {L : List Board} {y : Vtx} {k m n : ℕ}

theorem Stable.strip (st : Stable D ε) (hε : 0 ≤ ε) (c : Bool)
    (ha : A.Fits D.zone) (hb : B.Fits D.zone) (hs : S ⊆ D.zone) (hm : S ⊆ A.marks)
    (hr : Room D.west A B S) :
    Chain ε S.card 0 (D.cost c A (B.mark S)) (D.cost c A B) := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    rw [mark_empty,Finset.card_empty]
    exact Chain.start hε _
  | @insert x S hx ih =>
    have hsub := Finset.subset_insert x S
    have hi := Finset.mem_insert_self x S
    have hsingle : ({x} : Board) ⊆ insert x S := Finset.singleton_subset_iff.mpr hi
    have H := ih (hb.mark {x}) (hsub.trans hs) (hsub.trans hm)
      (show Room D.west A (B.mark {x}) S from hr.restrict hsub)
    have E : ({x} : Board) ∪ S = insert x S := by ext; simp
    rw [mark_mark,E] at H
    have g : Factor ε false {x} (D.cost c A (B.mark {x})) (D.cost c A B) := by
      rw [cost_rev _ c A (B.mark _),cost_rev _ c A B]
      exact st (!c) false B A _ hb ha (hsingle.trans hs)
        (fun _ => ⟨x,hm hi,rfl⟩) (hr.rev.restrict hsingle)
    rw [Finset.card_insert_of_notMem hx]
    exact H.extend hε g

theorem Stable.restore (st : Stable D ε) (hε : 0 ≤ ε)
    (ha : A.Fits D.zone) (hb : B.Fits D.zone) (hl : cover L ⊆ D.zone)
    (hr : Supply D.west A B L)
    (p : Chain ε k m U (D.cost c A (B.mark (cover L)))) :
    Chain ε k (m+L.length) U (D.cost c A (B.load L)) := by
  induction L generalizing B with
  | nil =>
    rw [show cover [] = ∅ from rfl,mark_empty] at p
    exact p
  | cons T L ih =>
    change T ∪ cover L ⊆ D.zone at hl
    have hT : T ⊆ D.zone := Finset.subset_union_left.trans hl
    have hL : cover L ⊆ D.zone := Finset.subset_union_right.trans hl
    have H : Supply D.west A (B.mark T) L := by
      intro x hx
      have g := hr x hx
      rw [hits_cons] at g
      change spent D.west A B x + hits x L ≤ 4
      omega
    have p' : Chain ε k m U (D.cost c A ((B.mark T).mark (cover L))) := by
      rw [mark_mark]
      exact p
    have h := ih (hb.mark T) hL H p'
    have g : Room D.west A (B.load L) T := by
      intro x hx
      have g := hr x hx
      unfold spent at *
      rw [hits_cons] at g
      simp only [Side.load,hits_append]
      omega
    have hq : Factor ε true T (D.cost c A ((B.mark T).load L)) (D.cost c A (B.load (T :: L))) := by
      rw [cost_rev _ c A ((B.mark T).load L),cost_rev _ c A (B.load (T :: L))]
      exact st (!c) true (B.load L) A _ (hb.load hL) ha hT (by simp [Kind]) g.rev
    rw [List.length_cons,← add_assoc]
    exact h.extend hε hq

theorem Stable.branch0 (st : Stable (D.cut y) ε) (hε : 0 ≤ ε) (c : Bool)
    (ha : A.Fits D.zone) (hb : B.Fits D.zone) (hy : y ∈ D.west) (hr : Room D.west A B S) :
    Chain ε (nbr D.west y).card (B.rest y).length
      ((D.cut y).cost c (A.openAt y (nbr D.west y)) (B.openAt y (nbr D.west y)))
      ((D.cut y).cost c (A.openAt y (nbr D.west y)) (B.opp y)) := by
  let N := nbr D.west y
  have H : (A.openAt y N).Fits (D.cut y).zone := ha.base y
  have h1 : N ⊆ (A.openAt y N).marks :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have h2 : Room (D.cut y).west (A.openAt y N) ((B.base y).mark (cover (B.rest y))) N := hr.drop hy
  have p := st.strip hε c H ((hb.base y).mark _) (zone_nbr D y) h1 h2
  rw [mark_mark,Finset.union_comm _ (nbr D.west y)] at p
  have h3 : Supply (D.cut y).west (A.openAt y N) (B.base y) (B.rest y) := hr.supply hy
  have g := st.restore hε H (hb.base y) (hb.rest y) h3 p
  rw [zero_add] at g
  exact g

def Covers (F : Board) (A B : Side) (y : Vtx) (n : ℕ) :=
  (B.rest y).length ≤ n ∧
    (y ∉ A.marks → 0 < n ∧ (0 < (nbr F y).card + (A.rest y).length → (B.rest y).length < n))

theorem Stable.branch (st : Stable (D.cut y) ε) (hε : 0 ≤ ε) (c : Bool)
    (ha : A.Fits D.zone) (hb : B.Fits D.zone) (hy : y ∈ D.west)
    (hr : Room D.west A B S) (hc : Covers D.west A B y m) :
    Chain ε (nbr D.west y).card m
      ((D.cut y).cost c (A.openAt y (nbr D.west y)) (B.openAt y (nbr D.west y)))
      ((D.cut y).cost c (A.own y (nbr D.west y)) (B.opp y)) := by
  have p := st.branch0 hε c ha hb hy hr
  unfold Side.own
  split
  · exact p.pad hε hc.1
  next hm =>
    obtain ⟨hpos,hfee⟩ := hc.2 hm
    by_cases h : 0 < (nbr D.west y).card + (A.rest y).length
    · have g := st c true (A.base y) (B.opp y) _ (ha.base y) (hb.opp y) (ha.join y)
        (by simp [Kind]) ((hr.join hy).restrict Finset.subset_union_left)
      exact (p.extend hε g).pad hε (hfee h)
    have e : A.join y (nbr D.west y) = ∅ := by
      have hN : (nbr D.west y).card = 0 := by omega
      have hL : (A.rest y).length = 0 := by omega
      rw [Side.join, Finset.card_eq_zero.mp hN, List.length_eq_zero_iff.mp hL]
      simp [cover]
    rw [e,cost_void]
    exact Chain.dead hε _ hpos _

theorem Stable.opposite (st : Stable (D.cut y) ε) (hε : 0 ≤ ε) (c : Bool)
    (ha : A.Fits D.zone) (hb : B.Fits D.zone) (hy : y ∈ D.west)
    (hr : Room D.west A B S) (hc : Covers D.west B A y m) :
    Chain ε (nbr D.west y).card m
      ((D.cut y).cost c (A.openAt y (nbr D.west y)) (B.openAt y (nbr D.west y)))
      ((D.cut y).cost c (A.opp y) (B.own y (nbr D.west y))) := by
  rw [cost_rev _ c _ (B.openAt _ _),cost_rev _ c _ (B.own _ _)]
  exact st.branch hε (!c) hb ha hy hr.rev hc

theorem Kind.fees (hk : Kind e S B) (hr : Room D.west A B S)
    (hy : y ∈ D.west) (hs : y ∈ S) :
    ∃ m n, Range e (nbr D.west y).card m n ∧
      Covers D.west (A.mark S) B y m ∧ Covers D.west B (A.mark S) y n := by
  have h := hr.budget hy hs
  have hm : y ∈ (A.mark S).marks := Finset.mem_union_right _ hs
  have h1 (m) (h' : (B.rest y).length ≤ m) : Covers D.west (A.mark S) B y m :=
    ⟨h',fun f => (f hm).elim⟩
  have eq : (A.mark S).rest y = A.rest y := rfl
  cases e
  · obtain ⟨z,hz,rfl⟩ := hk rfl
    obtain rfl := Finset.mem_singleton.mp hs
    refine ⟨(B.rest y).length,_,⟨by omega,by simp,rfl⟩,h1 _ le_rfl,?_⟩
    exact ⟨by rw [eq]; simp; omega,fun f => (f hz).elim⟩
  · by_cases h0 : 0 < (nbr D.west y).card + (B.rest y).length
    · refine ⟨(B.rest y).length,_,⟨by omega,fun _ => h0,rfl⟩,h1 _ le_rfl,?_⟩
      simp only [Covers,eq,Bool.toNat_true]
      omega
    refine ⟨1,3,?_,h1 _ (by omega),?_⟩
    · simp only [Range,Bool.toNat_true]; omega
    · simp only [Covers,eq]; omega

end Go94
end

/- OeisA094777.Recurrence -/
/-!
A single recursion step expresses each comparison as a weighted average.
The zone contains every possible next contact. Sync requires that each
elimination sees the same neighborhood on both boards down to a given depth.
-/

noncomputable section
namespace Go94

variable {D : Duo} {ε : ℝ} {c e : Bool} {A B : Side} {S : Board} {y : Vtx}

theorem cost_split (hy : y ∈ D.west) (hy' : y ∈ D.east)
    (he : nbr D.west y = nbr D.east y) (c) (A B : Side) :
    D.cost c A B =
      (D.cut y).cost c (A.openAt y (nbr D.west y)) (B.openAt y (nbr D.west y)) +
      (D.cut y).cost c (A.own y (nbr D.west y)) (B.opp y) +
      (D.cut y).cost c (A.opp y) (B.own y (nbr D.west y)) := by
  refine Prod.ext (Z_split hy c A B) ?_
  rw [he]
  exact Z_split hy' c A B

theorem erase_kind (hk : Kind e S B) (hy : y ∈ S) (he : e = false) : S.erase y = ∅ := by
  obtain ⟨z,_,rfl⟩ := hk he
  obtain rfl := Finset.mem_singleton.mp hy
  simp

theorem open_change (hk : Kind e S B) (hy : y ∈ S) (A : Side) (N) :
    (A.change e S).openAt y N = (A.mark S).openAt y N := by
  cases e
  · rw [openAt_mark,erase_kind hk hy rfl,Finset.union_empty]
    rfl
  exact openAt_push _ hy _

theorem Stable.own_change (st : Stable (D.cut y) ε) (hε : 0 ≤ ε) (c : Bool)
    (ha : A.Fits D.zone) (hb : B.Fits D.zone) (hs : S ⊆ D.zone) (hy : y ∈ D.west)
    (hk : Kind e S B) (hyS : y ∈ S) (hr : Room D.west A B S) :
    Factor ε true (A.join y (nbr D.west y) ∪ S.erase y)
      ((D.cut y).cost c ((A.mark S).own y (nbr D.west y)) (B.opp y))
      ((D.cut y).cost c ((A.change e S).own y (nbr D.west y)) (B.opp y)) := by
  have hm : y ∈ (A.mark S).marks := Finset.mem_union_right _ hyS
  have eq : (A.change e S).marks = A.marks := by cases e <;> rfl
  rw [Side.own,if_pos hm,Side.own,eq]
  split
  · rw [open_change hk hyS]
    exact Factor.same hε _ _ _
  have g := st c true _ _ _ (ha.base y) (hb.opp y)
    (Finset.union_subset (ha.join y) (zone_erase hs y)) (by simp [Kind]) (hr.join hy)
  rw [openAt_mark]
  cases e
  · rw [erase_kind hk hyS rfl,Finset.union_empty] at g ⊢
    exact g
  change Factor _ _ _ _ ((D.cut y).cost c (((A.push S).base y).push
    ((A.push S).join y (nbr D.west y))) _)
  rw [base_push _ hyS,join_push _ hyS]
  exact g

theorem Stable.opp_change (st : Stable (D.cut y) ε) (hε : 0 ≤ ε) (c : Bool)
    (ha : A.Fits D.zone) (hb : B.Fits D.zone) (hs : S ⊆ D.zone) (hy : y ∈ D.west)
    (hk : Kind e S B) (hyS : y ∈ S) (hr : Room D.west A B S) :
    ∃ v : Twin, Near true ε v.1 v.2 ∧ (e = false → v.1 = 1 ∧ v.2 = 1) ∧
      (D.cut y).cost c ((A.change e S).opp y) (B.own y (nbr D.west y)) =
      (D.cut y).cost c ((A.mark S).opp y) (B.own y (nbr D.west y)) * v := by
  rw [opp_mark]
  cases e
  · rw [erase_kind hk hyS rfl,mark_empty]
    exact ⟨1,fixedNear _ oneI hε,fun _ => ⟨rfl,rfl⟩,(mul_one _).symm⟩
  rw [show A.change true S = A.push S from rfl,opp_push _ hyS]
  obtain ⟨v,hv,_,_,h⟩ := st c true _ _ _ (ha.opp y) (hb.own y) (zone_erase hs y)
    (by simp [Kind]) (hr.own hy)
  exact ⟨v,hv,by simp,h⟩

def together (a b u v : Twin) : Twin :=
  (avg a.1 b.1 u.1 v.1,avg a.2 b.2 u.2 v.2)

theorem combine_cost (Z₀ a b u v : Twin) (ha : a.1 ∈ I) (hA : a.2 ∈ I)
    (hb : b.1 ∈ I) (hB : b.2 ∈ I) :
    Z₀ + Z₀*a*u + Z₀*b*v = (Z₀ + Z₀*a + Z₀*b) * together a b u v := by
  have H {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (w z t : ℝ) :
      w+w*x*z+w*y*t = (w+w*x+w*y)*avg x y z t := by
    rw [show w+w*x+w*y = w*den x y by unfold den; ring,mul_assoc w (den x y),avg_eq hx.1 hy.1]
    ring
  exact Prod.ext (H ha hb _ _ _) (H hA hB _ _ _)

theorem Stable.step (st : Stable (D.cut y) ε) (hε : 0 ≤ ε) (c : Bool)
    (ha : A.Fits D.zone) (hb : B.Fits D.zone) (hs : S ⊆ D.zone) (hy : y ∈ D.west)
    (hy' : y ∈ D.east) (he : nbr D.west y = nbr D.east y)
    (hk : Kind e S B) (hyS : y ∈ S) (hr : Room D.west A B S) :
    ∃ q : Twin, Near e (dec*ε) q.1 q.2 ∧ D.cost c (A.change e S) B = D.cost c (A.mark S) B * q := by
  obtain ⟨m,n,hR,h1,h2⟩ := hk.fees hr hy hyS
  obtain ⟨a,pa,ea⟩ := st.branch hε c (ha.mark S) hb hy hr h1
  obtain ⟨b,pb,eb⟩ := st.opposite hε c (ha.mark S) hb hy hr h2
  obtain ⟨u,hu,lu,lu',eu⟩ := st.own_change hε c ha hb hs hy hk hyS hr
  obtain ⟨v,hv,lv,ev⟩ := st.opp_change hε c ha hb hs hy hk hyS hr
  have hsub : nbr D.west y ⊆ A.join y (nbr D.west y) ∪ S.erase y :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have H : 1-(2/3:ℝ)^(nbr D.west y).card ≤ lower true (A.join y (nbr D.west y) ∪ S.erase y) :=
    sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_card hsub)) _
  have hk' := hR.1
  have hn : (nbr D.west y).card + n ≤ 4 := by
    rcases hR with ⟨_,_,rfl⟩
    cases e <;> simp <;> omega
  refine ⟨together a b u v,contract hR hε (pa.travel (by omega)) (pb.travel hn) hu hv pb.low
    ⟨H.trans lu,H.trans lu'⟩ lv,?_⟩
  rw [cost_split hy hy' he c (A.change e S),cost_split hy hy' he c (A.mark S),open_change hk hyS,
    eu,ev,ea,eb]
  exact combine_cost _ _ _ _ _ pa.left pa.right pb.left pb.right

def Sync : ℕ → Duo → Prop
  | 0, D => D.Good
  | n+1, D => D.Good ∧ ∀ y ∈ D.zone, nbr D.west y = nbr D.east y ∧ Sync n (D.cut y)

def tol (d : ℕ) := dec^d * 3

theorem dec_pos : 0 < dec := by norm_num [dec]
theorem dec_lt : dec < 1 := by norm_num [dec]
theorem tol_nn (d) : 0 ≤ tol d := mul_nonneg (pow_nonneg dec_pos.le _) (by norm_num)

theorem stable_sync {d : ℕ} (h : Sync d D) : Stable D (tol d) := by
  induction d generalizing D with
  | zero =>
    rw [tol,pow_zero,one_mul]
    exact stable_base h
  | succ d ih =>
    intro c e A B S ha hb hs hk hr
    by_cases g : A.Live ∧ B.Live
    · rcases S.eq_empty_or_nonempty with rfl|hne
      · exact hk.empty (tol_nn _) D A c
      obtain ⟨y,hy⟩ := hne
      rw [Sync] at h
      obtain ⟨he,h'⟩ := h.2 y (hs hy)
      obtain ⟨q,hq,eq⟩ := (ih h').step (tol_nn d) c ha hb hs (h.1.1 (hs hy)) (h.1.2 (hs hy))
        he hk hy hr
      rw [show tol (d+1) = dec*tol d by rw [tol,tol,pow_succ',mul_assoc]]
      exact factor_build h.1 ha hb g hs hk c hq eq
    exact cost_dead g D c e S (tol_nn _)

end Go94
end

/- OeisA094777.Local -/
/-!
Agreement through the first w columns implies synchronization. Control the
log cost of prescribing a vacancy, then eliminate the neighbors of x one at
a time. When x is isolated its extension factor agrees on both boards.
-/

noncomputable section
namespace Go94

def Match (w : ℕ) (F G : Board) := ∀ x : Vtx, x.1 < w → (x ∈ F ↔ x ∈ G)

variable {F G M : Board} {w r d : ℕ} {x y : Vtx} {D : Duo}

theorem Match.erase (h : Match w F G) (y) : Match w (F.erase y) (G.erase y) := by
  intro x hx
  simp only [Finset.mem_erase,h x hx]

theorem Edge.left (h : Edge x y) : y.1 ≤ x.1 + 1 := by unfold Edge at h; omega

theorem Match.nbr_eq (h : Match w F G) (hx : x.1+1 < w) : nbr F x = nbr G x := by
  ext z
  rw [mem_nbr,mem_nbr]
  by_cases he : Edge x z
  · rw [h z (he.left.trans_lt hx)]
  simp [he]

theorem match_sync (m : Match w D.west D.east) (h : D.Good)
    (hz : ∀ x ∈ D.zone, x.1 < r) (hw : r+d ≤ w) : Sync d D := by
  induction d generalizing D r with
  | zero => exact h
  | succ d ih =>
    rw [Sync]
    refine ⟨h,?_⟩
    intro y hy
    have hy' := hz y hy
    have e := m.nbr_eq (x := y) (by omega)
    refine ⟨e,ih (D := D.cut y) (r := r+1) (m.erase y) ?_ ?_ (by omega)⟩
    · have hn : nbr D.west y ⊆ D.east.erase y := by rw [e]; exact nbr_sub _ _
      exact ⟨Finset.union_subset (Finset.erase_subset_erase y h.1) (nbr_sub _ _),
        Finset.union_subset (Finset.erase_subset_erase y h.2) hn⟩
    intro z ht
    rcases Finset.mem_union.mp ht with h1|h2
    · exact Nat.lt_succ_of_lt (hz z (Finset.mem_of_mem_erase h1))
    have := (mem_nbr.mp h2).2.left
    omega

def plain (M : Board) : Side := ⟨M,[]⟩
def count (F M : Board) := Z F true (plain M) (plain M)
def energy (F M : Board) := Real.log (count F M)
def drop (F M : Board) (y : Vtx) := energy F M - energy (F.erase y) (M.erase y ∪ nbr F y)
def loss (F M : Board) (y : Vtx) := energy F M - energy (F.erase y) (M.erase y)

theorem plain_fit (M F) : (plain M).Fits F := by simp [Side.Fits,plain]
theorem plain_live (M) : (plain M).Live := by simp [Side.Live,plain]
theorem count_pos (F M) : 0 < count F M :=
  Z_pos (plain_fit _ _) (plain_fit _ _) (plain_live _) (plain_live _)

theorem plain_room (F M) : Room F (plain M) (plain M) ∅ := by
  intro x _
  simpa [spent,plain,hits,bit] using nbr_card F x

theorem plain_covers (F M y) : Covers F (plain M) (plain M) y 1 := by
  simp [Covers,Side.rest,plain]

theorem plain_open (M y N) : (plain M).openAt y N = plain (M.erase y ∪ N) := by
  simp [Side.openAt,Side.base,Side.join,Side.rest,cover,Side.mark,plain]

theorem log_dist {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a-b| := by
  have g (u v : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) : Real.log u - Real.log v ≤ |u-v| := by
    have h := zero_lt_one.trans_le hu
    have j := zero_lt_one.trans_le hv
    rw [← Real.log_div h.ne' j.ne']
    apply le_trans (Real.log_le_sub_one_of_pos (div_pos h j))
    rw [div_sub_one j.ne']
    exact (div_le_iff₀ j).mpr ((le_abs_self _).trans
      (le_mul_of_one_le_right (abs_nonneg _) hv))
  exact abs_sub_le_iff.mpr ⟨g _ _ ha hb,by rw [abs_sub_comm]; exact g _ _ hb ha⟩

theorem drop_den (y : Vtx) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (h : count F M = count (F.erase y) (M.erase y ∪ nbr F y) +
      count (F.erase y) (M.erase y ∪ nbr F y) * a + count (F.erase y) (M.erase y ∪ nbr F y) * b) :
    drop F M y = Real.log (den a b) := by
  unfold drop energy
  have e : count F M = count (F.erase y) (M.erase y ∪ nbr F y) * den a b := by
    rw [h]
    unfold den
    ring
  rw [e,Real.log_mul (count_pos _ _).ne' (den_pos ha.1 hb.1).ne']
  ring

theorem local_drop {R : ℝ} (hR : Major R) (h : Match w F G) (hy : y ∈ F)
    (hw : y.1+d+1 < w) (M : Board) :
    |drop F M y - drop G M y| ≤ 10*(tol d*R) := by
  have hy' := (h y (by omega)).mp hy
  let P : Duo := ⟨F,G,{y}⟩
  have g : P.Good := ⟨Finset.singleton_subset_iff.mpr hy,Finset.singleton_subset_iff.mpr hy'⟩
  have hz : ∀ x ∈ P.zone, x.1 < y.1+1 := by simp [P]
  have H := match_sync (D := P) (d := d+1) h g hz (by omega)
  rw [Sync] at H
  obtain ⟨he,hs⟩ := H.2 y (Finset.mem_singleton_self _)
  have st := stable_sync hs
  obtain ⟨a,pa,ea⟩ := st.branch (tol_nn _) true (plain_fit M _) (plain_fit M _) hy
    (plain_room _ _) (plain_covers _ _ _)
  obtain ⟨b,pb,eb⟩ := st.opposite (tol_nn _) true (plain_fit M _) (plain_fit M _) hy
    (plain_room _ _) (plain_covers _ _ _)
  have E := cost_split (D := P) hy hy' he true (plain M) (plain M)
  rw [ea,eb,plain_open] at E
  have e1 := congrArg Prod.fst E
  have e2 := congrArg Prod.snd E
  simp only [Prod.fst_add,Prod.fst_mul,Duo.cost,Duo.cut,P] at e1
  simp only [Prod.snd_add,Prod.snd_mul,Duo.cost,Duo.cut,P] at e2
  rw [show nbr F y = nbr G y from he] at e2
  rw [drop_den y pa.left pb.left e1, drop_den y pa.right pb.right e2]
  apply le_trans (log_dist (den_one pa.left.1 pb.left.1) (den_one pa.right.1 pb.right.1))
  rw [show den a.1 b.1-den a.2 b.2 = (a.1-a.2)+(b.1-b.2) by unfold den; ring]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add (pa.dist R hR) (pb.dist R hR))
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (tol_nn _) hR.nn)
  have h4 : ((nbr P.west y).card:ℝ) ≤ 4 := by exact_mod_cast nbr_card P.west y
  simp only [Nat.cast_one]
  linarith

theorem isolated (hy : y ∈ F) (hn : nbr F y = ∅) (M) :
    loss F M y = if y ∈ M then Real.log 3 else 0 := by
  have h := Z_split hy true (plain M) (plain M)
  rw [hn,plain_open,Finset.union_empty] at h
  have ho : (plain M).opp y = plain (M.erase y) := by
    simp [plain,Side.opp,Side.base,Side.load,Side.rest]
  rw [ho] at h
  unfold loss energy
  split
  next hm =>
    have ht : (plain M).own y ∅ = plain (M.erase y) := by
      rw [Side.own,if_pos (show y ∈ (plain M).marks from hm),plain_open,Finset.union_empty]
    rw [ht] at h
    have e : count F M = count (F.erase y) (M.erase y) * 3 := by
      unfold count
      rw [h]
      ring
    rw [e,Real.log_mul (count_pos _ _).ne' (by norm_num)]
    ring
  next hm =>
    have ht : ¬ ((plain M).own y ∅).Live := by
      rw [Side.own,if_neg (show y ∉ (plain M).marks from hm)]
      intro g
      exact Finset.not_nonempty_empty (g _ List.mem_cons_self)
    rw [Z_zero (fun z => ht z.1) (F.erase y) true,
      Z_zero (fun z => ht z.2) (F.erase y) true,add_zero,add_zero] at h
    rw [show count F M = count (F.erase y) (M.erase y) from h,sub_self]

theorem erase_swap (F : Board) (x y) : (F.erase x).erase y = (F.erase y).erase x := by
  ext
  simp only [Finset.mem_erase]
  tauto

theorem loss_step (F M : Board) (x y) :
    loss F M x = loss (F.erase y) (M.erase y ∪ nbr F y) x + drop F M y -
      drop (F.erase x) (M.erase x) y := by
  unfold loss drop
  rw [nbr_erase,Finset.erase_union_distrib,erase_swap F x y,erase_swap M x y]
  ring

theorem loss_bound {R : ℝ} (hR : Major R) (h : Match w F G) (hx : x ∈ F)
    (hw : x.1+d+2 < w) (M : Board) :
    |loss F M x - loss G M x| ≤ (nbr F x).card * (20*(tol d*R)) := by
  generalize hk : (nbr F x).card = k
  induction k generalizing F G M with
  | zero =>
    have hn := Finset.card_eq_zero.mp hk
    have hn' := (h.nbr_eq (x := x) (by omega)).symm.trans hn
    rw [isolated hx hn,isolated ((h _ (by omega)).mp hx) hn']
    simp
  | succ k ih =>
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (nbr F x).card by omega)
    obtain ⟨hy',he⟩ := mem_nbr.mp hy
    have ht := he.left
    have heq := h.nbr_eq (x := y) (by omega)
    have hc : (nbr (F.erase y) x).card = k := by
      rw [nbr_erase,Finset.card_erase_of_mem hy,hk]
      omega
    have H := ih (h.erase y) (Finset.mem_erase.mpr ⟨he.ne,hx⟩) (M.erase y ∪ nbr F y) hc
    have J := local_drop (d := d) hR h hy' (by omega) M
    have K := local_drop (d := d) hR (h.erase x) (Finset.mem_erase.mpr ⟨he.ne.symm,hy'⟩)
      (by omega) (M.erase x)
    rw [loss_step F M x y,loss_step G M x y,← heq]
    rw [abs_sub_le_iff] at H J K ⊢
    push_cast
    constructor <;> linarith

theorem loss_uniform {R : ℝ} (hR : Major R) (h : Match w F G) (hx : x ∈ F)
    (hw : x.1+d+2 < w) (M : Board) :
    |loss F M x - loss G M x| ≤ 80*(tol d*R) := by
  apply le_trans (loss_bound hR h hx hw M)
  have hk : ((nbr F x).card:ℝ) ≤ 4 := by exact_mod_cast nbr_card F x
  apply le_trans (mul_le_mul_of_nonneg_right hk (mul_nonneg (by norm_num)
    (mul_nonneg (tol_nn _) hR.nn)))
  exact le_of_eq (by ring)

end Go94
end

/- OeisA094777.Identify -/
/-!
Relate traps to the catalogue definition. A monochromatic path propagates
membership in any trap. Conversely a stone without a path to a liberty gives
a trap consisting of its reachable stones and all occupied opposite stones.
A chart transports this equivalence and the count across board coordinates.
-/

noncomputable section
namespace Go94

open Relation
open OMA.S_oeis_a094777

def dye (s : Fin 3) : Spin := if s = 0 then none else some (s == 1)

def code : Spin → Fin 3
  | none => 0
  | some true => 1
  | some false => 2

theorem code_dye (s) : code (dye s) = s := by fin_cases s <;> rfl
theorem dye_code (s) : dye (code s) = s := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

theorem dye_inj : Function.Injective dye := Function.LeftInverse.injective code_dye

theorem dye_zero {z} : dye z = none ↔ z = 0 := show dye z = dye 0 ↔ z = 0 from dye_inj.eq_iff

variable {α : Type} {E : α → α → Prop} {φ : α → Vtx} {F : Board} {s : α → Fin 3}
  {σ : Posn} {c : Bool}

def proper (E : α → α → Prop) (s : α → Fin 3) :=
  ∀ x, s x ≠ 0 → ∃ y z,
    ReflTransGen (fun u v => E u v ∧ s u = s x ∧ s v = s x) x y ∧ E y z ∧ s z = 0

structure Chart (E : α → α → Prop) (F : Board) (φ : α → Vtx) : Prop where
  inj : Function.Injective φ
  into : ∀ x, φ x ∈ F
  onto : ∀ x ∈ F, ∃ z, φ z = x
  adj : ∀ x y, Edge (φ x) (φ y) ↔ E x y

theorem Chart.safe (h : Chart E F φ) (e : ∀ a, σ (φ a) = dye (s a)) (g : proper E s) :
    Safe F c (plain ∅) σ := by
  intro X H
  refine ⟨?_,by simp [plain]⟩
  intro v hv hX hc
  obtain ⟨x,rfl⟩ := h.onto v hv
  have hx : s x ≠ 0 := by
    intro he
    rw [e,he] at hc
    contradiction
  obtain ⟨y,z,p,hy,hz⟩ := g x hx
  have R (u : α)
      (r : ReflTransGen (fun i j => E i j ∧ s i = s x ∧ s j = s x) x u) :
      φ u ∈ X ∧ σ (φ u) = some c := by
    induction r with
    | refl => exact ⟨hX,hc⟩
    | @tail i j _ ht ih =>
      refine ⟨H.step _ (h.into i) ih.1 ih.2 (mem_nbr.mpr ⟨h.into j,(h.adj i j).mpr ht.1⟩),?_⟩
      rw [e,ht.2.2,← e,hc]
  have w := R y p
  have k := H.step _ (h.into y) w.1 w.2 (mem_nbr.mpr ⟨h.into z,(h.adj _ _).mpr hy⟩)
  exact H.full _ (h.into z) k ((e z).trans (dye_zero.mpr hz))

theorem legal_color (h : Legal F true (plain ∅) (plain ∅) σ) (c : Bool) :
    Safe F c (plain ∅) σ := by cases c; exact h.2; exact h.1

theorem Chart.proper (h : Chart E F φ) (e : ∀ a, σ (φ a) = dye (s a))
    (g : Legal F true (plain ∅) (plain ∅) σ) : proper E s := by
  classical
  intro x hx
  have hs : ∃ c, dye (s x) = some c := ⟨s x == 1,by simp [dye,hx]⟩
  obtain ⟨c,hc⟩ := hs
  let R := ReflTransGen (fun i j => E i j ∧ s i = s x ∧ s j = s x) x
  by_contra hg
  let X := F.filter fun z => ∃ a, φ a = z ∧ s a ≠ 0 ∧ (s a = s x → R a)
  have H : Trap F c (plain ∅) σ X := by
    refine ⟨?_,by simp [plain],?_,by simp [plain]⟩
    · intro z _ hz
      obtain ⟨a,rfl,ha,_⟩ := (Finset.mem_filter.mp hz).2
      rw [e]
      exact mt dye_zero.mp ha
    intro z _ hz hσ w hw
    obtain ⟨a,rfl,_,ha⟩ := (Finset.mem_filter.mp hz).2
    have he := dye_inj (((e a).symm.trans hσ).trans hc.symm)
    have r := ha he
    obtain ⟨hw',hE⟩ := mem_nbr.mp hw
    obtain ⟨b,rfl⟩ := h.onto w hw'
    have hE' := (h.adj _ _).mp hE
    exact Finset.mem_filter.mpr ⟨hw',b,rfl,fun hb => hg ⟨a,b,r,hE',hb⟩,
      fun hb => r.tail ⟨hE',he,hb⟩⟩
  have Hx : φ x ∈ X := Finset.mem_filter.mpr ⟨h.into _,x,rfl,hx,fun _ => .refl⟩
  exact (legal_color g c X H).1 _ (h.into _) Hx ((e x).trans hc)

theorem Chart.count_eq (h : Chart E F φ) :
    count F ∅ = (Set.ncard {s | Go94.proper E s} : ℝ) := by
  unfold count Z wt
  apply congrArg (Nat.cast : ℕ → ℝ)
  refine Set.ncard_congr (fun σ _ a => code (σ (φ a))) ?_ ?_ ?_
  · intro σ hσ
    exact h.proper (fun a => (dye_code _).symm) hσ.2
  · intro σ τ hσ hτ he
    funext z
    by_cases hz : z ∈ F
    · obtain ⟨x,rfl⟩ := h.onto z hz
      exact (Function.LeftInverse.injective dye_code) (congrFun he x)
    rw [hσ.1 z hz,hτ.1 z hz]
  intro s hs
  let σ := Function.extend φ (dye ∘ s) (fun _ => none)
  have H (a) : σ (φ a) = dye (s a) := h.inj.extend_apply _ _ _
  refine ⟨σ,⟨?_,h.safe H hs,h.safe H hs⟩,?_⟩
  · intro z hz
    apply Function.extend_apply'
    rintro ⟨a,rfl⟩
    exact hz (h.into a)
  funext a
  rw [H,code_dye]

def box (n m : ℕ) : Board := Finset.range n ×ˢ Finset.range m

def rect (n m : ℕ) := energy (box n m) ∅

def embed {n m : ℕ} (x : Fin n × Fin m) : Vtx := (x.1.val,x.2.val)

def edges {n m : ℕ} (x y : Fin n × Fin m) := Edge (embed x) (embed y)

theorem mem_box {n m : ℕ} {x : Vtx} : x ∈ box n m ↔ x.1 < n ∧ x.2 < m := by
  simp [box]

theorem box_chart (n m : ℕ) : Chart (@edges n m) (box n m) embed := by
  constructor
  · intro x y h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  · exact fun x => mem_box.mpr ⟨x.1.isLt,x.2.isLt⟩
  · intro z hz
    obtain ⟨hn,hm⟩ := mem_box.mp hz
    exact ⟨(⟨z.1,hn⟩,⟨z.2,hm⟩),rfl⟩
  · exact fun _ _ => Iff.rfl

theorem count_square (n : ℕ) : count (box n n) ∅ = (a n : ℝ) := by
  rw [(box_chart n n).count_eq,← Nat.card_coe_set_eq]
  rfl

theorem flip_chart (n m : ℕ) :
    Chart (@edges n m) (box m n) (fun x => (x.2.val,x.1.val)) := by
  constructor
  · intro x y h
    exact Prod.ext (Fin.ext (congrArg Prod.snd h)) (Fin.ext (congrArg Prod.fst h))
  · exact fun x => mem_box.mpr ⟨x.2.isLt,x.1.isLt⟩
  · intro z hz
    obtain ⟨hm,hn⟩ := mem_box.mp hz
    exact ⟨(⟨z.2,hn⟩,⟨z.1,hm⟩),rfl⟩
  · intro x y
    simp only [edges,Edge,embed,or_comm]

theorem rect_swap (n m : ℕ) : rect n m = rect m n := by
  unfold rect energy
  rw [(box_chart n m).count_eq,(flip_chart n m).count_eq]

end Go94
end

/- OeisA094777.Strips -/
/-!
Add column zero to two rectangles differing only in their farthest column.
Summing the comparison for one deleted site down this column bounds the
second difference of the logarithmic rectangular count.
-/

noncomputable section
namespace Go94

def layer (n m i : ℕ) : Board :=
  (box (n+1) m).filter fun x => x.1 ≠ 0 ∨ x.2 < i

theorem layer_mem {n m i : ℕ} {x : Vtx} :
    x ∈ layer n m i ↔ (x.1 < n+1 ∧ x.2 < m) ∧ (x.1 ≠ 0 ∨ x.2 < i) := by
  simp only [layer,Finset.mem_filter,mem_box]

theorem layer_full (n m : ℕ) : layer n m m = box (n+1) m := by
  ext x
  rw [layer_mem,mem_box]
  tauto

theorem layer_chart (n m : ℕ) :
    Chart (@edges n m) (layer n m 0) (fun x => (x.1.val+1,x.2.val)) := by
  constructor
  · intro x y h
    simp only [Prod.mk.injEq, Nat.succ.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · intro x
    rw [layer_mem]
    exact ⟨⟨Nat.succ_lt_succ x.1.isLt,x.2.isLt⟩,Or.inl (Nat.succ_ne_zero _)⟩
  · intro z hz
    rw [layer_mem] at hz
    exact ⟨(⟨z.1-1,by omega⟩,⟨z.2,hz.1.2⟩),Prod.ext (by dsimp; omega) rfl⟩
  · intro x y
    simp only [edges,Edge,embed]
    omega

theorem layer_empty (n m : ℕ) : energy (layer n m 0) ∅ = rect n m := by
  unfold rect energy
  rw [(box_chart _ _).count_eq,(layer_chart _ _).count_eq]

theorem layer_erase (n m i : ℕ) : (layer n m (i+1)).erase (0,i) = layer n m i := by
  ext x
  simp only [Finset.mem_erase,layer_mem,ne_eq,Prod.ext_iff]
  omega

theorem layer_match (n m i : ℕ) : Match (n+1) (layer n m i) (layer (n+1) m i) := by
  intro x hx
  simp only [layer_mem]
  omega

theorem layer_loss (n m i : ℕ) : loss (layer n m (i+1)) ∅ (0,i) =
    energy (layer n m (i+1)) ∅ - energy (layer n m i) ∅ := by simp [loss,layer_erase]

def stripErr (n m i : ℕ) :=
  (energy (layer (n+1) m i) ∅ - rect (n+1) m) - (energy (layer n m i) ∅ - rect n m)

theorem strip_bound {R : ℝ} (hR : Major R) (d m i : ℕ) (hi : i ≤ m) :
    |stripErr (d+2) m i| ≤ i * (80*(tol d*R)) := by
  induction i with
  | zero => simp [stripErr,layer_empty]
  | succ i ih =>
    have h : (0,i) ∈ layer (d+2) m (i+1) :=
      layer_mem.mpr ⟨⟨by simp,hi⟩,Or.inr (Nat.lt_succ_self _)⟩
    have H := loss_uniform (d := d) hR (layer_match _ _ _) h (by simp) ∅
    rw [layer_loss,layer_loss,abs_sub_comm] at H
    rw [Nat.cast_succ,add_mul,one_mul]
    apply le_trans _ (add_le_add (ih (by omega)) H)
    apply le_trans _ (abs_add_le _ _)
    exact le_of_eq (congrArg abs (by unfold stripErr; ring))

def second (n m : ℕ) := rect (n+2) m - 2*rect (n+1) m + rect n m

theorem second_bound {R : ℝ} (hR : Major R) (d m : ℕ) :
    |second (d+2) m| ≤ m * (80*(tol d*R)) := by
  have h := strip_bound hR d m m le_rfl
  rw [stripErr,layer_full,layer_full] at h
  unfold second rect
  unfold rect at h
  apply le_trans _ h
  exact le_of_eq (congrArg abs (by ring))

end Go94
end

/- OeisA094777.Diagonal -/
/-!
On the diagonal, symmetry expresses a third difference as six rectangular
second differences. A geometric tail bound with a linear prefactor survives
three summations. It gives a quadratic polynomial with an exponentially small
remainder, without taking a limit in the aspect ratio.
-/

noncomputable section
namespace Go94

def delta (f : ℕ → ℝ) (n : ℕ) := f (n+1)-f n
def diag (n : ℕ) := rect (n+2) (n+2)
def envelope (n : ℕ) := ((n:ℝ)+320)*dec^n

theorem diagonal_identity (d : ℕ) :
    delta (delta (delta diag)) d =
      -second (d+2) (d+2) - 2*second (d+2) (d+3) - second (d+3) (d+3)
      +second (d+2) (d+4) + 2*second (d+3) (d+4) + second (d+3) (d+5) := by
  unfold delta diag second
  have e1 := rect_swap (d+3) (d+2)
  have e2 := rect_swap (d+4) (d+2)
  have e4 := rect_swap (d+5) (d+3)
  have e5 := rect_swap (d+5) (d+4)
  linear_combination e2 + e4 - 2*e1 - 2*e5

theorem small_second {R : ℝ} (h : Major R) (d i m : ℕ)
    (hm : m ≤ d+320) :
    |second (d+i+2) m| ≤ (240*R) * envelope d := by
  apply le_trans (second_bound h _ _)
  have h1 : (m:ℝ) ≤ d + (320:ℝ) := by exact_mod_cast hm
  have h2 : dec^(d+i) ≤ dec^d :=
    pow_le_pow_of_le_one dec_pos.le dec_lt.le (Nat.le_add_right _ _)
  have h3 := mul_le_mul h1 h2 (pow_nonneg dec_pos.le _) (by positivity)
  unfold envelope tol
  linear_combination 240 * (mul_le_mul_of_nonneg_right h3 h.nn)

theorem delta_three : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |delta (delta (delta diag)) n| ≤ C * envelope n := by
  obtain ⟨R,hR⟩ := rateBound
  refine ⟨8*(240*R),by have := hR.1; positivity,?_⟩
  intro n
  have h1 := small_second hR n 0 (n+2) (by omega)
  have h2 := small_second hR n 0 (n+3) (by omega)
  have h3 := small_second hR n 1 (n+3) (by omega)
  have h4 := small_second hR n 0 (n+4) (by omega)
  have h5 := small_second hR n 1 (n+4) (by omega)
  have h6 := small_second hR n 1 (n+5) (by omega)
  rw [diagonal_identity]
  rw [abs_le] at h1 h2 h3 h4 h5 h6 ⊢
  constructor <;> linarith

open Filter Topology

def tailBound (C : ℝ) (n : ℕ) := 320*C*((n:ℝ)+640)*dec^n

theorem tail_limiter (C : ℝ) : Tendsto (tailBound C) atTop (𝓝 0) := by
  have h := tendsto_self_mul_const_pow_of_lt_one dec_pos.le dec_lt
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one dec_pos.le dec_lt
  have r := (h.add (g.const_mul 640)).const_mul (320*C)
  simp only [mul_zero,add_zero] at r
  exact r.congr (by intro n; unfold tailBound; ring)

theorem tail_step {C : ℝ} (h : 0 ≤ C) (n) :
    C*envelope n ≤ tailBound C n-tailBound C (n+1) := by
  unfold envelope tailBound
  rw [pow_succ,Nat.cast_succ]
  have hh := mul_nonneg h (pow_nonneg dec_pos.le n)
  unfold dec at *
  linear_combination hh

theorem summation {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ n, |delta f n| ≤ C * envelope n) :
    ∃ a : ℝ, ∀ n, |f n - a| ≤ 640*C*envelope n := by
  have h (n m : ℕ) (hn : n ≤ m) :
      |f m - f n| ≤ tailBound C n - tailBound C m := by
    induction m,hn using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have e := (hf m).trans (tail_step hc m)
      unfold delta at e
      exact (abs_sub_le _ (f m) _).trans ((add_le_add e ih).trans (by linarith))
  have h' (n m) (hn : n ≤ m) : |f m-f n| ≤ tailBound C n := by
    have h₀ : 0 ≤ tailBound C m := by unfold tailBound; have := dec_pos; positivity
    exact (h n m hn).trans (sub_le_self _ h₀)
  have cs : CauchySeq f := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n,hn⟩ := ((tail_limiter C).eventually_lt_const hε).exists
    exact ⟨n,fun m hm => by rw [Real.dist_eq]; exact (h' _ _ hm).trans_lt hn⟩
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨a,?_⟩
  intro n
  have H : |a-f n| ≤ tailBound C n := le_of_tendsto ((ha.sub_const (f n)).abs)
    (by filter_upwards [eventually_ge_atTop n] with m hm using h' n m hm)
  rw [abs_sub_comm]
  apply le_trans H
  unfold tailBound envelope
  have hnn := mul_nonneg (mul_nonneg hc (Nat.cast_nonneg (α := ℝ) n)) (pow_nonneg dec_pos.le n)
  linear_combination 320 * hnn

theorem polynomial :
    ∃ b c e C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |diag n - (b*(n:ℝ)^2+c*n+e)| ≤ C*envelope n := by
  obtain ⟨K,hK,h⟩ := delta_three
  obtain ⟨r,hr⟩ := summation hK h
  let q (n : ℕ) := delta diag n - n*r
  have q' (n) : |delta q n| ≤ 640*K*envelope n := by
    rw [show delta q n = delta (delta diag) n - r by unfold q delta; push_cast; ring]
    exact hr _
  obtain ⟨s,hs⟩ := summation (by positivity) q'
  let f (n : ℕ) := diag n - (r/2*(n:ℝ)^2+(s-r/2)*n)
  have f' (n) : |delta f n| ≤ 640*(640*K)*envelope n := by
    rw [show delta f n = q n - s by unfold f q delta; push_cast; ring]
    exact hs _
  obtain ⟨t,ht⟩ := summation (by positivity) f'
  refine ⟨r/2,s-r/2,t,640*(640*(640*K)),by positivity,?_⟩
  intro n
  rw [← sub_sub]
  exact ht n

end Go94
end

/- OeisA094777.Result -/
/-!
Undo the shift by two in the diagonal estimate and exponentiate. The three
coefficients become the logarithms of the area, edge and corner constants.
The exponential error retains the explicit base 319/320.
-/

noncomputable section
namespace Go94

open Filter Topology Asymptotics OMA.S_oeis_a094777

theorem log_bound :
    ∃ l b c H : ℝ, 0 ≤ H ∧ ∀ n : ℕ, 2 ≤ n →
      |rect n n - (c+(2:ℝ)*n*b+(n:ℝ)^2*l)| ≤ H*((n:ℝ)*dec^n) := by
  obtain ⟨r,s,t,C,hC,h⟩ := polynomial
  have hp := dec_pos
  refine ⟨r,(s-4*r)/2,4*r-2*s+t,161*C/dec^2,by positivity,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 4*r-2*s+t+2*(↑(m+2) : ℝ)*((s-4*r)/2)+(↑(m+2) : ℝ)^2*r =
    r*(m:ℝ)^2+s*m+t by push_cast; ring]
  apply le_trans (h m)
  unfold envelope
  rw [pow_add, Nat.cast_add, Nat.cast_ofNat]
  have h1 : (m:ℝ)+320 ≤ 161*((m:ℝ)+2) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 (pow_nonneg hp.le m)) hC)
  exact le_of_eq (by field_simp)

theorem normalized (l b c : ℝ) (n : ℕ) :
    (a n : ℝ) / (Real.exp c * (Real.exp b)^(2*n) * (Real.exp l)^(n^2)) =
      Real.exp (rect n n - (c+2*n*b+(n:ℝ)^2*l)) := by
  rw [Real.exp_sub,Real.exp_add,Real.exp_add,← Real.exp_nat_mul,← Real.exp_nat_mul]
  unfold rect energy
  rw [Real.exp_log (count_pos _ _),count_square]
  push_cast
  rfl

theorem asymptotic :
    ∃ A B L : ℝ, 0 < A ∧ 0 < B ∧ 0 < L ∧
    (fun n : ℕ => (a n : ℝ) / (A * B ^ (2 * n) * L ^ (n ^ 2)) - 1) =O[atTop]
      (fun n : ℕ => (n : ℝ) * dec ^ n) := by
  obtain ⟨l,b,c,H,_,h⟩ := log_bound
  refine ⟨Real.exp c,Real.exp b,Real.exp l,Real.exp_pos _,Real.exp_pos _,Real.exp_pos _,
    IsBigO.of_bound (2*H) ?_⟩
  have hz := (tendsto_self_mul_const_pow_of_lt_one dec_pos.le dec_lt).const_mul H
  rw [mul_zero] at hz
  filter_upwards [eventually_ge_atTop (2:ℕ),hz.eventually_lt_const zero_lt_one] with n hn he
  simp only [Real.norm_eq_abs,normalized]
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg dec_pos.le n)),mul_assoc 2 H]
  exact (Real.abs_exp_sub_one_le ((h n hn).trans he.le)).trans
    (mul_le_mul_of_nonneg_left (h n hn) (by norm_num))

theorem result : ∃ A B L p : ℝ, 0 < A ∧ 0 < B ∧ 0 < L ∧ 0 < p ∧ p < 1 ∧
    (fun n : ℕ => (a n : ℝ) / (A * B ^ (2 * n) * L ^ (n ^ 2)) - 1) =O[atTop]
      (fun n : ℕ => (n : ℝ) * p ^ n) := by
  obtain ⟨A,B,L,hA,hB,hL,h⟩ := asymptotic
  exact ⟨A,B,L,dec,hA,hB,hL,dec_pos,dec_lt,h⟩

end Go94
end

theorem OMA.solution : type_of% @OMA.S_oeis_a094777.main := Go94.result
