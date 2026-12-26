import OMAReductions.R_oeis_a094087_R1_H1_R1_H1_R1

-- Step oeis-a094087.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a094087.R1.H1.R1.H1.R1
-- Credit: @billylubanski
-- H1 := ∀ r : ℕ, let m := 5*r+1; ∀ [NeZero m], 4 ≤ r → 3 ∣ m →     ∀ D : Finset (ZMod m × ZMod m), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →     5*m + 13*(m*r) ≤ 13*D.card →     (∀ E ∈ [D,D.image Prod.swap],       let b (i : ZMod m) := (E.filter fun d => d.1 = i).card       ∀ i, b i = r ∨ (b i = r+1 ∧ b (i+1) = r)) →     5*r^2+4*r-1 ≤ D.card

/-!
# Excluding isolated binary row and column profiles for a square torus

Credit: @billylubanski with Codex (GPT-6).
Source: OEIS A094087, stated by Sudharsan Rajendiran. This proof uses the
row-count approach of @Hiphex and our earlier reductions on this branch.

In fact neither the divisibility condition nor the lower bound on |D| is
needed to exclude these profiles. A high line has r+1 centers, a low line r.
Waste is the covering multiplicity minus one. High rows have waste 2, low
rows at most 1, and adjacent lows have zero. The proof proceeds as follows.

* MOGrid.noAdjacent and iso_local_law exclude adjacent centers. The former
  is a finite propositional certificate on a translated patch. Each step
  uses the local cover, isolation and line-waste inequalities. The latter
  supplies those hypotheses from the torus, including injectivity on each
  finite interval that is charged to a line.
* low_sep propagates a short pair until it contradicts periodicity. For
  a high row, counting excess in length-five windows gives 3a+2b+c = 4
  for the counts of gaps 2,3,4. If a were zero, charging the three cells
  after each center gives 2b+c ≤ 2. Thus a=c=1 and b=0. Denote the two
  special midpoints by P and Q.
* local_steps proves that the next high in either direction moves P by
  1, 3 or 5, with opposite directions on the two sides. Both finite
  implication proofs are given as Lean terms, with no solver required
  to check them. An increment of 3 or 5 exchanges the roles of the two
  ends of the phase interval.
* all_directions propagates a common sign. The truncated phase counts
  centers at steps 6,11,16 (and 21 when r ≥ 5) from P in that direction.
  It can fall by at most one on a unit move, and increases by 3 or 4
  on a longer move. With t = min(r,5) we get
      t · (total displacement) ≤ (t+4) · (number of high rows).
  Thus the displacement is positive and less than the circumference,
  including r=4 since m=21 is odd. Periodicity forces the opposite.
* isoBridge converts the problem's two fiber bounds into these profiles.
-/


namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m]

abbrev Grid (m : ℕ) := ZMod m → ZMod m → ℤ

def high (r : ℕ) (f : Grid m) (i : ZMod m) : ℤ := (∑ j, f i j) - (r:ℤ)

def wt (f : Grid m) (i j : ZMod m) : ℤ :=
  f i j + f i (j-1) + f i (j+1) + f (i-1) j + f (i+1) j - 1

structure Rows (r : ℕ) (f : Grid m) : Prop where
  size : m = 5*r+1
  large : 4 ≤ r
  bit : ∀ i j, f i j = 0 ∨ f i j = 1
  cover : ∀ i j, 0 ≤ wt f i j
  binary : ∀ i, high r f i = 0 ∨ high r f i = 1
  isolated : ∀ i, high r f i + high r f (i+1) ≤ 1

def Indep (f : Grid m) : Prop := ∀ i j, f i j + f i (j+1) ≤ 1

def LowSep (r : ℕ) (f : Grid m) : Prop := ∀ i, high r f i = 0 → ∀ j,
    f i j + f i (j+1) + f i (j+2) + f i (j+3) ≤ 1

def Pmid (f : Grid m) (i p : ZMod m) : Prop :=
  f i (p-1) = 1 ∧ f i (p+1) = 1

end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m]

theorem sum_shift (φ : ZMod m → ℤ) (a : ZMod m) :
    ∑ j, φ (j+a) = ∑ j, φ j := by
  exact Equiv.sum_comp (Equiv.addRight a) φ

theorem Rows.wsum {f : Grid m} (R : Rows r f) (i : ZMod m) :
    ∑ j, wt f i j = 3 * high r f i + high r f (i-1) + high r f (i+1) - 1 := by
  have h : (m:ℤ) = 5*(r:ℤ)+1 := by exact_mod_cast R.size
  have hn : ∑ j, f i (j-1) = ∑ j, f i j := by
    simpa only [sub_eq_add_neg] using sum_shift (f i) (-1)
  simp only [wt, sum_sub_distrib, sum_add_distrib, high, hn, sum_shift, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul]
  linarith

end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m]

def Qmid (f : Grid m) (i q : ZMod m) : Prop :=
  f i (q-2) = 1 ∧ f i q = 0 ∧ f i (q+2) = 1

structure Marked (r : ℕ) (f : Grid m) : Prop where
  existsP : ∀ i, high r f i = 1 → ∃! p, Pmid f i p
  existsQ : ∀ i, high r f i = 1 → ∃! q, Qmid f i q
  no3 : ∀ i j, f i j + f i (j+3) ≤ 1
  hit5 : ∀ i, high r f i = 1 → ∀ j,
    1 ≤ f i j + f i (j+1) + f i (j+2) + f i (j+3) + f i (j+4)

end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m] {f : Grid m}

theorem Rows.hneighbors (R : Rows r f) {i : ZMod m} (h : high r f i = 1) :
    high r f (i-1) = 0 ∧ high r f (i+1) = 0 := by
  have a := R.isolated (i-1)
  rw [sub_add_cancel] at a
  have b := R.isolated i
  have c := R.binary (i-1)
  have d := R.binary (i+1)
  omega

theorem Rows.high_wsum (R : Rows r f) {i : ZMod m} (h : high r f i = 1) :
    ∑ j, wt f i j = 2 := by
  rw [R.wsum, h, (R.hneighbors h).1, (R.hneighbors h).2]
  norm_num

theorem Rows.low_wsum (R : Rows r f) {i : ZMod m} (h : high r f i = 0) :
    ∑ j, wt f i j ≤ 1 := by
  rw [R.wsum, h]
  have a := R.binary (i-1)
  have b := R.binary (i+1)
  omega

theorem Rows.run (R : Rows r f) (i : ZMod m) :
    1 ≤ high r f i + high r f (i+1) + high r f (i+2) := by
  have w := R.wsum (i+1)
  rw [add_sub_cancel_right, show i+1+1=i+2 by ring] at w
  have e := Finset.sum_nonneg (s := Finset.univ) (fun j _ => R.cover (i+1) j)
  have a := R.binary (i+1)
  have b := R.binary i
  have c := R.binary (i+2)
  omega

end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m]

def Step (r : ℕ) (f : Grid m) (i p e s : ZMod m) : Prop :=
  (high r f (i+2*e) = 1 ∧ Pmid f (i+2*e) (p+s)) ∨
  (Qmid f i (p+3*s) ∧
    ((high r f (i+2*e) = 1 ∧ Pmid f (i+2*e) (p+5*s) ∧ Qmid f (i+2*e) (p+2*s)) ∨
     (high r f (i+3*e) = 1 ∧ Pmid f (i+3*e) (p+3*s) ∧ Qmid f (i+3*e) p)))

def LocalSteps (r : ℕ) (f : Grid m) : Prop :=
  ∀ i p, high r f i = 1 → Pmid f i p →
    (Step r f i p 1 1 ∧ Step r f i p (-1) (-1)) ∨
    (Step r f i p 1 (-1) ∧ Step r f i p (-1) 1)

end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m] {f : Grid m}

private def gp (x : ZMod m → ℤ) (j : ZMod m) := max 0 (x (j-1) + x (j+1) - 1)
private def gc (x : ZMod m → ℤ) (j : ZMod m) := max 0 (x j + x (j+3) - 1)
private def gq (x : ZMod m → ℤ) (j : ZMod m) := max 0 (x (j-2) + x (j+2) - x j - 1)

private theorem mk_nn (R : Rows r f) (i j : ZMod m) : 0 ≤ f i j := by
  have := R.bit i j
  omega

private theorem mk_hit (R : Rows r f) (L : LowSep r f) {i : ZMod m}
    (h : high r f i = 1) (j : ZMod m) :
    1 ≤ f i j + f i (j+1) + f i (j+2) + f i (j+3) + f i (j+4) := by
  obtain ⟨hl,hr⟩ := R.hneighbors h
  have a := L _ hl (j+1)
  have b := L _ hr (j+1)
  have c := R.cover i (j+1)
  have d := R.cover i (j+2)
  have e := R.cover i (j+3)
  unfold wt at c d e
  rw [add_sub_cancel_right, show j+1+1=j+2 by ring] at c
  rw [show j+2-1=j+1 by ring, show j+2+1=j+3 by ring] at d
  rw [show j+3-1=j+2 by ring, show j+3+1=j+4 by ring] at e
  rw [show j+1+1=j+2 by ring, show j+1+2=j+3 by ring, show j+1+3=j+4 by ring] at a b
  have u := mk_nn R (i-1) (j+4)
  have v := mk_nn R (i+1) (j+4)
  have w := mk_nn R i j
  have x := mk_nn R i (j+1)
  have y := mk_nn R i (j+2)
  have z := mk_nn R i (j+3)
  have t := mk_nn R i (j+4)
  omega

private theorem win_ident {a b c d e : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (u : a+b ≤ 1) (v : b+c ≤ 1)
    (w : c+d ≤ 1) (x : d+e ≤ 1) (h : 1 ≤ a+b+c+d+e) :
    a+b+c+d+e-1 =
      max 0 (a+c-1) + max 0 (b+d-1) + max 0 (c+e-1) +
      max 0 (a+d-1) + max 0 (b+e-1) + max 0 (a+e-c-1) := by
  by_cases h1 : c = 0
  · by_cases h2 : a = 0 <;> by_cases h3 : b = 0 <;> omega
  · omega

private theorem mk_ident (R : Rows r f) (I : Indep f) (L : LowSep r f)
    {i : ZMod m} (h : high r f i = 1) :
    3 * (∑ j, gp (f i) j) + 2 * (∑ j, gc (f i) j) + (∑ j, gq (f i) j) = 4 := by
  have point (j : ZMod m) :
      f i j + f i (j+1) + f i (j+2) + f i (j+3) + f i (j+4) - 1 =
      gp (f i) (j+1) + gp (f i) (j+2) + gp (f i) (j+3) +
      gc (f i) j + gc (f i) (j+1) + gq (f i) (j+2) := by
    have u := I i (j+1)
    have v := I i (j+2)
    have w := I i (j+3)
    unfold gp gc gq
    simp only [add_sub_cancel_right, show j+1+1=j+2 by ring, show j+1+3=j+4 by ring,
      show j+2-1=j+1 by ring, show j+2+1=j+3 by ring, show j+2+2=j+4 by ring,
      show j+3-1=j+2 by ring, show j+3+1=j+4 by ring] at u v w ⊢
    exact win_ident (mk_nn R i _) (mk_nn R i _) (mk_nn R i _) (mk_nn R i _) (mk_nn R i _)
      (I i j) u v w (mk_hit R L h j)
  have a := Finset.sum_congr (s₁ := univ) rfl (fun j _ => point j)
  simp only [sum_sub_distrib, sum_add_distrib, sum_shift, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul] at a
  have b : (m:ℤ) = 5*(r:ℤ)+1 := by exact_mod_cast R.size
  unfold high at h
  linarith only [a,b,h]

end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m] {f : Grid m}

private theorem mk_side (R : Rows r f) (I : Indep f)
    (i j a b : ZMod m) (e : (a-1 = i ∧ a+1 = b) ∨ (a-1 = b ∧ a+1 = i))
    (z : f a j = 0) (u : f i (j+1) = 0) (v : f i (j+2) = 0) :
    1 ≤ f a (j+1) + f a (j+2) + f a (j+3) := by
  have c := R.cover a (j+1)
  have d := R.cover a (j+2)
  have k := I b (j+1)
  have x := mk_nn R a (j+1)
  have y := mk_nn R a (j+2)
  have t := mk_nn R a (j+3)
  unfold wt at c d
  rw [add_sub_cancel_right, show j+1+1=j+2 by ring] at c
  rw [show j+2-1=j+1 by ring, show j+2+1=j+3 by ring] at d
  rw [show j+1+1=j+2 by ring] at k
  rcases e with ⟨el,er⟩|⟨el,er⟩ <;> rw [el,er] at c d <;> omega

private theorem mk_pay (R : Rows r f) (I : Indep f) (J : Indep (Function.swap f))
    {i : ZMod m} (hp : ∀ t, f i t + f i (t+2) ≤ 1) (j : ZMod m) :
    2 * gc (f i) j + gq (f i) (j+2) ≤
    f i j * (wt f i (j+1) + wt f i (j+2) + wt f i (j+3)) := by
  unfold gc gq
  rw [add_sub_cancel_right, show j+2+2=j+4 by ring]
  have a := R.bit i (j+3)
  have b := R.bit i (j+4)
  have c := mk_nn R i (j+2)
  rcases R.bit i j with h|h
  · rw [h,zero_mul]
    omega
  rw [h,one_mul]
  have u := I i j
  have t := hp j
  have w := mk_nn R i (j+1)
  have v := J j i
  have x := J j (i-1)
  simp only [Function.swap,sub_add_cancel] at v x
  have n := mk_nn R (i-1) j
  have p := mk_nn R (i+1) j
  have left := mk_side R I i j (i-1) (i-2) (Or.inr ⟨by ring, by ring⟩)
    (by omega) (by omega) (by omega)
  have right := mk_side R I i j (i+1) (i+2) (Or.inl ⟨by ring, by ring⟩)
    (by omega) (by omega) (by omega)
  have ie := I i (j+3)
  rw [show j+3+1=j+4 by ring] at ie
  unfold wt
  rw [add_sub_cancel_right, show j+1+1=j+2 by ring, show j+2-1=j+1 by ring,
    show j+2+1=j+3 by ring, show j+3-1=j+2 by ring, show j+3+1=j+4 by ring]
  omega

private theorem mk_change (x w : ZMod m → ℤ) (a : ZMod m) :
    ∑ j, x j * w (j+a) = ∑ j, x (j-a) * w j := by
  simpa only [add_sub_cancel_right] using sum_shift (fun t => x (t-a) * w t) a

private theorem mk_gp_pos (R : Rows r f) (I : Indep f) (J : Indep (Function.swap f))
    (L : LowSep r f) {i : ZMod m} (h : high r f i = 1) :
    0 < ∑ t, gp (f i) t := by
  by_contra! hn
  have hp (t : ZMod m) : f i t + f i (t+2) ≤ 1 := by
    have he := single_le_sum (f := gp (f i)) (fun k _ => le_max_left _ _)
      (mem_univ (t+1))
    have ha : gp (f i) (t+1) ≤ 0 := he.trans hn
    unfold gp at ha
    rw [add_sub_cancel_right, show t+1+1=t+2 by ring] at ha
    omega
  have hpay := sum_le_sum (s := univ) (fun j _ => mk_pay R I J hp j)
  simp only [sum_add_distrib, ← mul_sum, sum_shift] at hpay
  have bw : ∑ j, f i j * (wt f i (j+1) + wt f i (j+2) + wt f i (j+3)) ≤
      ∑ j, wt f i j := by
    simp only [mul_add, sum_add_distrib, mk_change]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← add_mul, ← add_mul]
    have a := I i (j-2)
    have b := I i (j-3)
    have c := hp (j-3)
    have d := R.bit i (j-2)
    rw [show j-2+1=j-1 by ring] at a
    rw [show j-3+1=j-2 by ring] at b
    rw [show j-3+2=j-1 by ring] at c
    exact mul_le_of_le_one_left (R.cover i j) (by omega)
  have hv := mk_ident R I L h
  have ht := R.high_wsum h
  linarith only [hpay,bw,hv,ht,hn]

end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m] {f : Grid m}

private theorem mk_unique (x : ZMod m → ℤ) (a : ∀ j, 0 ≤ x j) (b : ∑ j, x j = 1)
    (P : ZMod m → Prop) (e : ∀ j, P j ↔ 0 < x j) : ∃! j, P j := by
  have ex : ∃ j, 0 < x j := by
    by_contra! hh
    have ha : ∑ j, x j = 0 := sum_eq_zero fun j _ => le_antisymm (hh j) (a j)
    omega
  obtain ⟨j,hj⟩ := ex
  refine ⟨j,(e j).mpr hj,?_⟩
  intro k hk
  by_contra ne
  have pk := (e k).mp hk
  have le : ∑ z ∈ ({k,j} : Finset (ZMod m)), x z ≤ ∑ z, x z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => a z)
  rw [sum_insert (by simpa using ne), sum_singleton] at le
  omega

private theorem mk_counts (R : Rows r f) (I : Indep f) (J : Indep (Function.swap f))
    (L : LowSep r f) {i : ZMod m} (h : high r f i = 1) :
    (∑ t, gp (f i) t) = 1 ∧ (∑ t, gc (f i) t) = 0 ∧ (∑ t, gq (f i) t) = 1 := by
  have a := mk_gp_pos R I J L h
  have b := mk_ident R I L h
  have c : 0 ≤ ∑ t, gc (f i) t := sum_nonneg fun _ _ => le_max_left _ _
  have d : 0 ≤ ∑ t, gq (f i) t := sum_nonneg fun _ _ => le_max_left _ _
  omega

theorem marked_of (R : Rows r f) (I : Indep f) (J : Indep (Function.swap f))
    (L : LowSep r f) : Marked r f where
  existsP := by
    intro i h
    refine mk_unique (gp (f i)) (fun _ => le_max_left _ _)
      (mk_counts R I J L h).1 (Pmid f i) ?_
    intro j
    unfold gp Pmid
    have a := R.bit i (j-1)
    have b := R.bit i (j+1)
    omega
  existsQ := by
    intro i h
    refine mk_unique (gq (f i)) (fun _ => le_max_left _ _)
      (mk_counts R I J L h).2.2 (Qmid f i) ?_
    intro j
    unfold gq Qmid
    have a := R.bit i (j-2)
    have b := R.bit i (j+2)
    have c := R.bit i j
    omega
  no3 := by
    intro i j
    rcases R.binary i with h|h
    · have a := L i h j
      have b := mk_nn R i (j+1)
      have c := mk_nn R i (j+2)
      omega
    have le := single_le_sum (f := gc (f i)) (fun k _ => le_max_left _ _)
      (mem_univ j)
    have he := (mk_counts R I J L h).2.1
    rw [he] at le
    unfold gc at le
    omega
  hit5 := fun _ h => mk_hit R L h

end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m] {f : Grid m}

private def upcoming (r : ℕ) (f : Grid m) (i : ZMod m) : ZMod m :=
  if high r f i = 1 then i else if high r f (i+1) = 1 then i+1 else i+2

private theorem up_hi (R : Rows r f) (i : ZMod m) :
    high r f (upcoming r f i) = 1 := by
  have a := R.run i
  have b := R.binary i
  have c := R.binary (i+1)
  have d := R.binary (i+2)
  unfold upcoming
  split <;> [assumption; split <;> omega]

private theorem up_eq {i : ZMod m} (hi : high r f i = 1) : upcoming r f i = i := by
  simp only [upcoming,if_pos hi]

private theorem up_stay (R : Rows r f) {i : ZMod m} (hi : high r f i = 0) :
    upcoming r f (i+1) = upcoming r f i := by
  have a := R.run i
  have b := R.binary (i+1)
  have c := R.binary (i+2)
  unfold upcoming
  rw [if_neg (by omega : high r f i ≠ 1),show i+1+1=i+2 by ring]
  split
  · rfl
  · rw [if_pos (by omega : high r f (i+2) = 1)]

private theorem up_move (R : Rows r f) {i : ZMod m} (hi : high r f i = 1) :
    upcoming r f (i+1) = if high r f (i+2) = 1 then i+2 else i+3 := by
  have a := (R.hneighbors hi).2
  simp only [upcoming, a, zero_ne_one, if_false, show i+1+1=i+2 by ring,
    show i+1+2=i+3 by ring]

private def oriented (r : ℕ) (f : Grid m) (p : ZMod m → ZMod m) (i s : ZMod m) : Prop :=
  Step r f i (p i) 1 s ∧ Step r f i (p i) (-1) (-s)

private theorem signed_step {p : ZMod m → ZMod m}
    (mark : ∀ i, high r f i = 1 → Pmid f i (p i))
    (M : Marked r f) {i e s : ZMod m}
    (hs : Step r f i (p i) e s)
    (j : ZMod m) (hj : (j = i+2*e ∧ high r f (i+3*e) = 0) ∨
      (j = i+3*e ∧ high r f (i+2*e) = 0)) :
    ∃ d : ℤ, 1 ≤ d ∧ d ≤ 5 ∧ p j = p i + (d:ZMod m)*s := by
  rcases hs with ⟨h,a⟩|⟨_,⟨h,a,_⟩|⟨h,a,_⟩⟩
  · rcases hj with ⟨rfl,_⟩|⟨_,b⟩
    · refine ⟨1,by decide,by decide,?_⟩
      simpa only [Int.cast_one,one_mul] using (M.existsP _ h).unique (mark _ h) a
    · omega
  · rcases hj with ⟨rfl,_⟩|⟨_,b⟩
    · refine ⟨5,by decide,by decide,?_⟩
      simpa only [Int.cast_ofNat] using (M.existsP _ h).unique (mark _ h) a
    · omega
  · rcases hj with ⟨_,b⟩|⟨rfl,_⟩
    · omega
    · refine ⟨3,by decide,by decide,?_⟩
      simpa only [Int.cast_ofNat] using (M.existsP _ h).unique (mark _ h) a

private theorem carry_sign (R : Rows r f) (M : Marked r f) (L : LocalSteps r f)
    {p : ZMod m → ZMod m} (mark : ∀ i, high r f i = 1 → Pmid f i (p i))
    {s : ZMod m} (hs : s = 1 ∨ s = -1) (i : ZMod m)
    (ho : oriented r f p (upcoming r f i) s) :
    oriented r f p (upcoming r f (i+1)) s := by
  rcases R.binary i with hi|hi
  · rwa [up_stay R hi]
  rw [up_eq hi] at ho
  let j := upcoming r f (i+1)
  have hj : high r f j = 1 := up_hi R _
  have cases_j : j = i+2 ∨ j = i+3 := by
    unfold j
    rw [up_move R hi]
    split <;> simp
  have hg := L j (p j) hj (mark _ hj)
  have og : oriented r f p j s ∨ oriented r f p j (-s) := by
    rcases hs with rfl|rfl
    · simpa only [oriented, neg_neg] using hg
    · simpa only [oriented, neg_neg] using hg.symm
  rcases og with h|h
  · exact h
  have hb := h.2
  rw [neg_neg] at hb
  have a := R.hneighbors hi
  have b := R.hneighbors hj
  obtain ⟨d,dp,du,ed⟩ := signed_step mark M ho.1 j (by
    rcases cases_j with k|k
    · exact Or.inl ⟨by rw [k]; ring, by rw [show i+3*1=j+1 by rw [k]; ring]; exact b.2⟩
    · exact Or.inr ⟨by rw [k]; ring, by rw [show i+2*1=j-1 by rw [k]; ring]; exact b.1⟩)
  obtain ⟨c,cp,cu,ec⟩ := signed_step mark M hb i (by
    rcases cases_j with k|k
    · exact Or.inl ⟨by rw [k]; ring, by rw [show j+3*(-1)=i-1 by rw [k]; ring]; exact a.1⟩
    · exact Or.inr ⟨by rw [k]; ring, by rw [show j+2*(-1)=i+1 by rw [k]; ring]; exact a.2⟩)
  have z : ((d+c : ℤ) : ZMod m)*s = 0 := by
    rw [Int.cast_add,add_mul]
    apply add_left_cancel (a := p i)
    rw [← add_assoc, ← ed, ← ec, add_zero]
  have zz : ((d+c : ℤ) : ZMod m) = 0 := by
    rcases hs with rfl|rfl <;> simpa only [mul_one,mul_neg_one,neg_eq_zero] using z
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zz
  have le := Int.le_of_dvd (by omega : 0 < d+c) dv
  have t := R.size
  have u := R.large
  omega

private theorem all_directions (R : Rows r f) (M : Marked r f) (L : LocalSteps r f)
    {p : ZMod m → ZMod m} (mark : ∀ i, high r f i = 1 → Pmid f i (p i)) :
    ∃ s : ZMod m, (s = 1 ∨ s = -1) ∧ ∀ i, oriented r f p (upcoming r f i) s := by
  have z := up_hi R 0
  have init : ∃ s : ZMod m, (s = 1 ∨ s = -1) ∧ oriented r f p (upcoming r f 0) s := by
    rcases L _ _ z (mark _ z) with h|h
    · exact ⟨1,Or.inl rfl,h⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [oriented,neg_neg] using h⟩
  obtain ⟨s,hs,ho⟩ := init
  refine ⟨s,hs,?_⟩
  have step (n : ℕ) : oriented r f p (upcoming r f (n:ZMod m)) s := by
    induction n with
    | zero => simpa using ho
    | succ n ih =>
      rw [Nat.cast_succ]
      exact carry_sign R M L mark hs _ ih
  intro i
  simpa using step i.val

end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m] {f : Grid m}

def phase (r : ℕ) (f : Grid m) (i p s : ZMod m) : ℤ :=
  f i (p+6*s) + f i (p+11*s) + f i (p+16*s) + (if 5 ≤ r then f i (p+21*s) else 0)

theorem phase_bounds (R : Rows r f) (i p s : ZMod m) :
    0 ≤ phase r f i p s ∧ phase r f i p s ≤ 4 := by
  have a := R.bit i (p+6*s)
  have b := R.bit i (p+11*s)
  have c := R.bit i (p+16*s)
  have d := R.bit i (p+21*s)
  unfold phase
  split <;> omega

private def ph_pos (p s : ZMod m) (n : ℕ) : ZMod m := p + n*s

omit [NeZero m] in
private theorem ph_inj {p s : ZMod m} (hs : s = 1 ∨ s = -1) {a b : ℕ}
    (ha : a < m) (hb : b < m) (h : ph_pos p s a = ph_pos p s b) : a = b := by
  unfold ph_pos at h
  have hc : (a : ZMod m) = b := by
    rcases hs with rfl | rfl <;> simpa using h
  have hv := congrArg ZMod.val hc
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

omit [NeZero m] in
private theorem ph_adj (I : Indep f) (i p : ZMod m) {s : ZMod m}
    (hs : s = 1 ∨ s = -1) (n : ℕ) :
    f i (ph_pos p s n) + f i (ph_pos p s (n+1)) ≤ 1 := by
  rcases hs with rfl | rfl
  · simpa only [ph_pos, Nat.cast_add, Nat.cast_one, mul_one, ← add_assoc] using
      I i (p+n)
  · rw [show ph_pos p (-1) n = ph_pos p (-1) (n+1) + 1 by
          unfold ph_pos; push_cast; ring,add_comm]
    exact I i _

private theorem ph_no3 (M : Marked r f) (i p : ZMod m) {s : ZMod m}
    (hs : s = 1 ∨ s = -1) (n : ℕ) :
    f i (ph_pos p s n) + f i (ph_pos p s (n+3)) ≤ 1 := by
  rcases hs with rfl | rfl
  · rw [show ph_pos p 1 (n+3) = ph_pos p 1 n + 3 by unfold ph_pos; push_cast; ring]
    exact M.no3 i _
  · rw [show ph_pos p (-1) n = ph_pos p (-1) (n+3) + 3 by
          unfold ph_pos; push_cast; ring,add_comm]
    exact M.no3 i _

private theorem ph_hit (M : Marked r f) {i p s : ZMod m} (hs : s = 1 ∨ s = -1)
    (hi : high r f i = 1) (n : ℕ) :
    1 ≤ f i (ph_pos p s (n+1)) + f i (ph_pos p s (n+2)) +
      f i (ph_pos p s (n+3)) + f i (ph_pos p s (n+4)) + f i (ph_pos p s (n+5)) := by
  rcases hs with rfl | rfl
  · have h := M.hit5 i hi (ph_pos p 1 (n+1))
    unfold ph_pos at h ⊢
    push_cast at h ⊢
    ring_nf at h ⊢
    exact h
  · have h := M.hit5 i hi (ph_pos p (-1) (n+5))
    unfold ph_pos at h ⊢
    push_cast at h ⊢
    ring_nf at h ⊢
    linarith only [h]

private theorem ph_next (R : Rows r f) (I : Indep f) (M : Marked r f)
    {i p s : ZMod m} (hs : s = 1 ∨ s = -1) (hi : high r f i = 1) (hp : Pmid f i p)
    {n : ℕ} (hn : n+1 < m) (h : f i (ph_pos p s n) = 1) :
    f i (ph_pos p s (n+5)) = 1 ∨
    (f i (ph_pos p s (n+4)) = 1 ∧ Qmid f i (ph_pos p s (n+2))) := by
  have h2 : f i (ph_pos p s (n+2)) = 0 := by
    rcases R.bit i (ph_pos p s (n+2)) with hx | hx
    · exact hx
    have pp : Pmid f i (ph_pos p s (n+1)) := by
      unfold Pmid
      rcases hs with rfl | rfl <;> unfold ph_pos at h hx ⊢ <;>
        push_cast at h hx ⊢ <;> ring_nf at h hx ⊢ <;> exact ⟨by assumption,by assumption⟩
    have he := (M.existsP i hi).unique pp hp
    have hz : ph_pos p s (n+1) = ph_pos p s 0 := by simpa [ph_pos] using he
    have := ph_inj hs hn (by omega) hz
    omega
  have ha := ph_adj I i p hs n
  have hb := ph_no3 M i p hs n
  have hc := ph_hit (p := p) M hs hi n
  have hd := R.bit i (ph_pos p s (n+4))
  have he := R.bit i (ph_pos p s (n+5))
  have alt : f i (ph_pos p s (n+5)) = 1 ∨ f i (ph_pos p s (n+4)) = 1 := by omega
  rcases alt with h5 | h4
  · exact Or.inl h5
  refine Or.inr ⟨h4, ?_⟩
  unfold Qmid
  rcases hs with rfl | rfl <;> unfold ph_pos at h h2 h4 ⊢ <;>
    push_cast at h h2 h4 ⊢ <;> ring_nf at h h2 h4 ⊢ <;> exact ⟨by assumption,by assumption,by assumption⟩

omit [NeZero m] in
private theorem ph_first {i p s : ZMod m} (hs : s = 1 ∨ s = -1) (hp : Pmid f i p) :
    f i (ph_pos p s 1) = 1 := by
  rcases hs with rfl | rfl
  · simpa [ph_pos] using hp.2
  · simpa [ph_pos,sub_eq_add_neg] using hp.1

private def ph_ready (f : Grid m) (i p s : ZMod m) (t : ℕ) : Prop :=
  f i (ph_pos p s (t+1)) = 1 ∨
  (f i (ph_pos p s t) = 1 ∧ ∃ q : ℕ, q < t ∧ Qmid f i (ph_pos p s q))

private theorem ph_advance (R : Rows r f) (I : Indep f) (M : Marked r f)
    {i p s : ZMod m} (hs : s = 1 ∨ s = -1) (hi : high r f i = 1) (hp : Pmid f i p)
    {t : ℕ} (ht : t+3 < m) (h : ph_ready f i p s t) :
    ph_ready f i p s (t+5) ∧ f i (ph_pos p s (t+6)) ≤ f i (ph_pos p s (t+1)) := by
  rcases h with h | ⟨h,q,hq,hmark⟩
  · refine ⟨?_, ?_⟩
    · rcases ph_next R I M hs hi hp (by omega) h with h5 | ⟨h4,hg⟩
      · exact Or.inl h5
      · exact Or.inr ⟨h4,t+3,by omega,hg⟩
    · have := R.bit i (ph_pos p s (t+6))
      omega
  · rcases ph_next R I M hs hi hp (by omega) h with h5 | ⟨_,hg⟩
    · refine ⟨Or.inr ⟨h5,q,by omega,hmark⟩, ?_⟩
      have ha : f i (ph_pos p s (t+5)) + f i (ph_pos p s (t+6)) ≤ 1 :=
        ph_adj I i p hs (t+5)
      have hb := R.bit i (ph_pos p s (t+1))
      omega
    · have he := (M.existsQ i hi).unique hmark hg
      have := ph_inj hs (by omega : q < m) (by omega : t+2 < m) he
      omega

private theorem ph_prefix (R : Rows r f) (I : Indep f) (M : Marked r f)
    {i p s : ZMod m} (hs : s = 1 ∨ s = -1) (hi : high r f i = 1) (hp : Pmid f i p) :
    f i (ph_pos p s 11) ≤ f i (ph_pos p s 6) ∧
    f i (ph_pos p s 16) ≤ f i (ph_pos p s 11) ∧
    f i (ph_pos p s 21) ≤ f i (ph_pos p s 16) := by
  have h0 : ph_ready f i p s 0 := Or.inl (ph_first hs hp)
  have hl := R.large
  have hm := R.size
  have h1 := ph_advance R I M hs hi hp (t := 0) (by omega) h0
  have h2 := ph_advance R I M hs hi hp (t := 5) (by omega) h1.1
  have h3 := ph_advance R I M hs hi hp (t := 10) (by omega) h2.1
  have h4 := ph_advance R I M hs hi hp (t := 15) (by omega) h3.1
  exact ⟨h2.2,h3.2,h4.2⟩

theorem phase_start (R : Rows r f) (I : Indep f) (M : Marked r f)
    {i p s : ZMod m} (hs : s = 1 ∨ s = -1) (hi : high r f i = 1) (hp : Pmid f i p)
    (hq : Qmid f i (p+3*s)) : phase r f i p s = 0 := by
  have h5 : f i (ph_pos p s 5) = 1 := by
    rcases hs with rfl | rfl
    · have := hq.2.2
      unfold ph_pos
      push_cast
      ring_nf at this ⊢
      exact this
    · have := hq.1
      unfold ph_pos
      push_cast
      ring_nf at this ⊢
      exact this
  have ha : f i (ph_pos p s 5) + f i (ph_pos p s 6) ≤ 1 := ph_adj I i p hs 5
  obtain ⟨hu,hv,hw⟩ := ph_prefix R I M hs hi hp
  have hb := R.bit i (ph_pos p s 21)
  unfold phase
  simp only [ph_pos,Nat.cast_ofNat] at h5 ha hu hv hw hb
  split <;> omega

private theorem ph_end_next (R : Rows r f) (I : Indep f) (M : Marked r f)
    {i p s : ZMod m} (hs : s = 1 ∨ s = -1) (hi : high r f i = 1) (hp : Pmid f i p)
    (hq : Qmid f i (p-3*s)) {t : ℕ} (ht : t+5 < m) (h : f i (ph_pos p s t) = 1) :
    f i (ph_pos p s (t+5)) = 1 := by
  rcases ph_next R I M hs hi hp (by omega) h with h5 | ⟨_,hg⟩
  · exact h5
  have he := (M.existsQ i hi).unique hg hq
  have hz : ph_pos p s (t+5) = ph_pos p s 0 := by
    calc
      _ = ph_pos p s (t+2) + 3*s := by unfold ph_pos; push_cast; ring
      _ = _ := by rw [he,sub_add_cancel]; simp [ph_pos]
  have := ph_inj hs ht (by omega) hz
  omega

theorem phase_end (R : Rows r f) (I : Indep f) (M : Marked r f)
    {i p s : ZMod m} (hs : s = 1 ∨ s = -1) (hi : high r f i = 1) (hp : Pmid f i p)
    (hq : Qmid f i (p-3*s)) :
    phase r f i p s = if 5 ≤ r then 4 else 3 := by
  have hl := R.large
  have hm := R.size
  have h6 : f i (ph_pos p s 6) = 1 :=
    ph_end_next R I M hs hi hp hq (t := 1) (by omega) (ph_first hs hp)
  have h11 : f i (ph_pos p s 11) = 1 := ph_end_next R I M hs hi hp hq (t := 6) (by omega) h6
  have h16 : f i (ph_pos p s 16) = 1 := ph_end_next R I M hs hi hp hq (t := 11) (by omega) h11
  by_cases hr : 5 ≤ r
  · have h21 : f i (ph_pos p s 21) = 1 :=
      ph_end_next R I M hs hi hp hq (t := 16) (by omega) h16
    simp only [ph_pos,Nat.cast_ofNat] at h6 h11 h16 h21
    rw [phase, if_pos hr, if_pos hr, h6, h11, h16, h21]
    norm_num
  · simp only [ph_pos,Nat.cast_ofNat] at h6 h11 h16
    rw [phase, if_neg hr, if_neg hr, h6, h11, h16]
    norm_num

private theorem ph_duplicates (R : Rows r f) {i x y : ZMod m} (hi : high r f i = 1)
    (hj : high r f (i+2) = 1) (hx : x ≠ y)
    (a : f i x = 1) (b : f (i+2) x = 1) (c : f i y = 1) (d : f (i+2) y = 1) :
    False := by
  have hl : high r f (i+1) = 0 := by
    have h := R.isolated i
    have hw := R.binary (i+1)
    omega
  have ub : ∑ z ∈ ({x,y} : Finset (ZMod m)), wt f (i+1) z ≤ ∑ z, wt f (i+1) z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => R.cover (i+1) z)
  rw [R.wsum, hl, add_sub_cancel_right, show i+1+1 = i+2 by ring, hi,hj] at ub
  simp only [sum_insert (show x ∉ ({y} : Finset (ZMod m)) by simp [hx]), sum_singleton] at ub
  have lower (z : ZMod m) (h : f i z = 1) (h' : f (i+2) z = 1) : 1 ≤ wt f (i+1) z := by
    unfold wt
    rw [add_sub_cancel_right,show i+1+1 = i+2 by ring,h,h']
    have hu := R.bit (i+1) z
    have hv := R.bit (i+1) (z-1)
    have hw := R.bit (i+1) (z+1)
    omega
  linarith only [ub,lower x a b,lower y c d]

private theorem ph_follow (R : Rows r f) (I : Indep f) (M : Marked r f)
    {i p s : ZMod m} (hs : s = 1 ∨ s = -1) (hi : high r f i = 1)
    (hj : high r f (i+2) = 1) (hp' : Pmid f (i+2) (p+s))
    {t : ℕ} (ht : t+10 < m)
    (h5 : f i (ph_pos p s (t+5)) = 1) (h10 : f i (ph_pos p s (t+10)) = 1)
    (h : f (i+2) (ph_pos (p+s) s t) = 1) :
    f (i+2) (ph_pos (p+s) s (t+5)) = 1 := by
  rcases ph_next R I M hs hj hp' (by omega) h with hnext | ⟨ha,qa⟩
  · exact hnext
  rcases ph_next R I M hs hj hp' (by omega) ha with hb | ⟨_,qb⟩
  · have ne : ph_pos p s (t+5) ≠ ph_pos p s (t+10) := by
      intro he
      have := ph_inj hs (by omega : t+5 < m) ht he
      omega
    rw [show ph_pos (p+s) s (t+4) = ph_pos p s (t+5) by unfold ph_pos; push_cast; ring] at ha
    rw [show ph_pos (p+s) s (t+4+5) = ph_pos p s (t+10) by unfold ph_pos; push_cast; ring] at hb
    exact (ph_duplicates R hi hj ne h5 ha h10 hb).elim
  · have he := (M.existsQ (i+2) hj).unique qa qb
    have := ph_inj hs (by omega : t+2 < m) (by omega : t+4+2 < m) he
    omega

theorem phase_step (R : Rows r f) (I : Indep f) (M : Marked r f)
    {i p s : ZMod m} (hs : s = 1 ∨ s = -1) (hi : high r f i = 1) (hp : Pmid f i p)
    (hj : high r f (i+2) = 1) (hp' : Pmid f (i+2) (p+s)) :
    phase r f i p s ≤ phase r f (i+2) (p+s) s + 1 := by
  have hl := R.large
  have hm := R.size
  obtain ⟨a, b, c⟩ := ph_prefix R I M hs hi hp
  have x6 := R.bit i (ph_pos p s 6)
  have x11 := R.bit i (ph_pos p s 11)
  have x16 := R.bit i (ph_pos p s 16)
  have x21 := R.bit i (ph_pos p s 21)
  have z6 := R.bit (i+2) (ph_pos (p+s) s 6)
  have z11 := R.bit (i+2) (ph_pos (p+s) s 11)
  have z16 := R.bit (i+2) (ph_pos (p+s) s 16)
  have z21 := R.bit (i+2) (ph_pos (p+s) s 21)
  have h6 : f i (ph_pos p s 11) = 1 → f (i+2) (ph_pos (p+s) s 6) = 1 := by
    intro h
    exact ph_follow R I M hs hi hj hp' (t := 1) (by omega)
      (by change f i (ph_pos p s 6) = 1; omega) h (ph_first hs hp')
  have h11 : f i (ph_pos p s 16) = 1 → f (i+2) (ph_pos (p+s) s 11) = 1 := by
    intro h
    have u : f i (ph_pos p s 11) = 1 := by omega
    exact ph_follow R I M hs hi hj hp' (t := 6) (by omega) u h (h6 u)
  have h16 : 5 ≤ r → f i (ph_pos p s 21) = 1 → f (i+2) (ph_pos (p+s) s 16) = 1 := by
    intro hr h
    have u : f i (ph_pos p s 16) = 1 := by omega
    exact ph_follow R I M hs hi hj hp' (t := 11) (by omega) u h (h11 u)
  simp only [ph_pos,Nat.cast_ofNat] at x6 x11 x16 x21 z6 z11 z16 z21 h6 h11 h16
  unfold phase
  split <;> omega


end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m] {f : Grid m}

private def weight (r : ℕ) : ℤ := if 5 ≤ r then 5 else 4

private theorem increment (R : Rows r f) (I : Indep f) (M : Marked r f)
    {p : ZMod m → ZMod m} (mark : ∀ i, high r f i = 1 → Pmid f i (p i))
    {s : ZMod m} (hs : s = 1 ∨ s = -1) (i : ZMod m)
    (ho : oriented r f p (upcoming r f i) s) :
    ∃ d : ℤ, high r f i ≤ d ∧
      p (upcoming r f (i+1)) = p (upcoming r f i) + (d:ZMod m)*s ∧
      weight r * d ≤ (weight r+4) * high r f i +
        4 * (phase r f (upcoming r f (i+1)) (p (upcoming r f (i+1))) s -
             phase r f (upcoming r f i) (p (upcoming r f i)) s) := by
  rcases R.binary i with hi|hi
  · refine ⟨0,?_⟩
    simp [up_stay R hi,hi]
  rw [up_eq hi] at ho
  rw [up_eq hi, hi, up_move R hi]
  have hp := mark i hi
  have hstep := ho.1
  simp only [Step, mul_one] at hstep
  rcases hstep with ⟨hj,hq⟩|⟨hstart,⟨hj,hq,hend⟩|⟨hj,hq,hend⟩⟩
  · rw [if_pos hj,(M.existsP _ hj).unique (mark _ hj) hq]
    refine ⟨1,le_rfl,by simp,?_⟩
    have eq := phase_step R I M hs hi hp hj hq
    rw [mul_one,mul_one]
    omega
  · rw [if_pos hj,(M.existsP _ hj).unique (mark _ hj) hq]
    refine ⟨5,by decide,by simp,?_⟩
    have hh : Qmid f (i+2) (p i+5*s-3*s) := by
      rw [show p i+5*s-3*s=p i+2*s by ring]
      exact hend
    rw [phase_start R I M hs hi hp hstart, phase_end R I M hs hj hq hh]
    unfold weight
    split <;> decide
  · have h0 := (R.hneighbors hj).1
    rw [show i+3-1=i+2 by ring] at h0
    rw [if_neg (by omega : high r f (i+2) ≠ 1),(M.existsP _ hj).unique (mark _ hj) hq]
    refine ⟨3,by decide,by simp,?_⟩
    have hh : Qmid f (i+3) (p i+3*s-3*s) := by simpa only [add_sub_cancel_right] using hend
    rw [phase_start R I M hs hi hp hstart, phase_end R I M hs hj hq hh]
    unfold weight
    split <;> decide

private theorem iso_bound (R : Rows r f) :
    0 < ∑ i, high r f i ∧ 2*(∑ i, high r f i) ≤ (m:ℤ) := by
  constructor
  · apply sum_pos'
    · intro i _
      have := R.binary i
      omega
    · exact ⟨_,mem_univ _,by rw [up_hi R 0]; decide⟩
  have b := sum_le_sum (s := univ) (fun i _ => R.isolated i)
  rw [sum_add_distrib,sum_shift,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at b
  omega

private theorem wind_short (R : Rows r f) (a : ℤ)
    (ha : (∑ i, high r f i) ≤ a)
    (hb : weight r * a ≤ (weight r+4) * ∑ i, high r f i) :
    0 < a ∧ a < (m:ℤ) := by
  obtain ⟨hp,hu⟩ := iso_bound R
  have g := R.large
  have t := R.size
  unfold weight at hb
  split at hb <;> omega

theorem wind (R : Rows r f) (I : Indep f) (M : Marked r f)
    (L : LocalSteps r f) : False := by
  classical
  have ex (i : ZMod m) : ∃ z, high r f i = 1 → Pmid f i z := by
    by_cases hi : high r f i = 1
    · obtain ⟨p,hp,_⟩ := M.existsP i hi
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  let p (i : ZMod m) := Classical.choose (ex i)
  have mark : ∀ i, high r f i = 1 → Pmid f i (p i) := fun i => Classical.choose_spec (ex i)
  obtain ⟨s,hs,hall⟩ := all_directions R M L mark
  let w (i : ZMod m) := p (upcoming r f i)
  let u (i : ZMod m) := phase r f (upcoming r f i) (w i) s
  have inc (i : ZMod m) := increment R I M mark hs i (hall i)
  let d (i : ZMod m) := Classical.choose (inc i)
  have spec (i : ZMod m) : high r f i ≤ d i ∧ w (i+1) = w i + (d i : ZMod m)*s ∧
      weight r * d i ≤ (weight r+4) * high r f i + 4*(u (i+1) - u i) :=
    Classical.choose_spec (inc i)
  have ha := sum_le_sum (s := univ) (fun i _ => (spec i).1)
  have hb := sum_le_sum (s := univ) (fun i _ => (spec i).2.2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib,
    sum_shift, sub_self, mul_zero, add_zero] at hb
  obtain ⟨dpos,dsmall⟩ := wind_short R _ ha hb
  have hc := sum_congr (s₁ := univ) rfl (fun i _ => (spec i).2.1)
  have he : ∑ i, w (i+1) = ∑ i, w i := Equiv.sum_comp (Equiv.addRight 1) w
  rw [he,sum_add_distrib, ← sum_mul, ← Int.cast_sum] at hc
  have z : ((∑ i, d i : ℤ) : ZMod m)*s = 0 := by
    apply add_left_cancel (a := ∑ i, w i)
    exact hc.symm.trans (add_zero _).symm
  have zz : ((∑ i, d i : ℤ) : ZMod m) = 0 := by
    rcases hs with rfl|rfl <;> simpa only [mul_one,mul_neg_one,neg_eq_zero] using z
  exact (not_le.mpr dsmall) (Int.le_of_dvd dpos ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zz))

end TorusIso

namespace MOGrid

def cross (D : ℤ → ℤ → Prop) (i j : ℤ) (k : ℕ) : Prop :=
  match k with
  | 0 => D i j
  | 1 => D i (j-1)
  | 2 => D i (j+1)
  | 3 => D (i-1) j
  | _ => D (i+1) j

def event (W : ℤ → ℤ → Bool → Prop) (o : Bool) (i : ℤ) (k : ℕ) : Prop :=
  let j : ℤ := ((k/2 : ℕ) : ℤ) - 6
  if o then W j i (k % 2 == 1) else W i j (k % 2 == 1)

structure LocalLaw (D : ℤ → ℤ → Prop) (H : Bool → ℤ → Prop)
    (W : ℤ → ℤ → Bool → Prop) : Prop where
  cover (i j : ℤ) : (¬ D i j) → (¬ D i (j-1)) → (¬ D i (j+1)) →
    (¬ D (i-1) j) → (¬ D (i+1) j) → False
  separate (o : Bool) (i : ℤ) : H o i → H o (i+1) → False
  pair (i j : ℤ) (a b : ℕ) : a < b → b < 5 →
    cross D i j a → cross D i j b → W i j false
  triple (i j : ℤ) (a b c : ℕ) : a < b → b < c → c < 5 →
    cross D i j a → cross D i j b → cross D i j c → W i j true
  left (o : Bool) (i : ℤ) (a : ℕ) : a < 26 →
    event W o i a → (¬ H o i) → (¬ H o (i-1)) → False
  right (o : Bool) (i : ℤ) (a : ℕ) : a < 26 →
    event W o i a → (¬ H o i) → (¬ H o (i+1)) → False
  two (o : Bool) (i : ℤ) (a b : ℕ) : a < b → b < 26 →
    event W o i a → event W o i b → H o i
  three (o : Bool) (i : ℤ) (a b c : ℕ) : a < b → b < c → c < 26 →
    event W o i a → event W o i b → event W o i c → False

section
variable {D : ℤ → ℤ → Prop} {H : Bool → ℤ → Prop} {W : ℤ → ℤ → Bool → Prop}
variable (g : LocalLaw D H W) (d0 : D 0 0) (d1 : D 0 1)
include g

private theorem c01 (i j : ℤ) : D i j → D i (j-1) → W i j false :=
  g.pair i j 0 1 (by decide) (by decide)

private theorem c02 (i j : ℤ) : D i j → D i (j+1) → W i j false :=
  g.pair i j 0 2 (by decide) (by decide)

private theorem c03 (i j : ℤ) : D i j → D (i-1) j → W i j false :=
  g.pair i j 0 3 (by decide) (by decide)

private theorem c04 (i j : ℤ) : D i j → D (i+1) j → W i j false :=
  g.pair i j 0 4 (by decide) (by decide)

private theorem c12 (i j : ℤ) : D i (j-1) → D i (j+1) → W i j false :=
  g.pair i j 1 2 (by decide) (by decide)

private theorem c13 (i j : ℤ) : D i (j-1) → D (i-1) j → W i j false :=
  g.pair i j 1 3 (by decide) (by decide)

private theorem c14 (i j : ℤ) : D i (j-1) → D (i+1) j → W i j false :=
  g.pair i j 1 4 (by decide) (by decide)

private theorem c23 (i j : ℤ) : D i (j+1) → D (i-1) j → W i j false :=
  g.pair i j 2 3 (by decide) (by decide)

private theorem c24 (i j : ℤ) : D i (j+1) → D (i+1) j → W i j false :=
  g.pair i j 2 4 (by decide) (by decide)

private theorem c34 (i j : ℤ) : D (i-1) j → D (i+1) j → W i j false :=
  g.pair i j 3 4 (by decide) (by decide)

private theorem c012 (i j : ℤ) : D i j → D i (j-1) → D i (j+1) → W i j true :=
  g.triple i j 0 1 2 (by decide) (by decide) (by decide)

private theorem c013 (i j : ℤ) : D i j → D i (j-1) → D (i-1) j → W i j true :=
  g.triple i j 0 1 3 (by decide) (by decide) (by decide)

private theorem c014 (i j : ℤ) : D i j → D i (j-1) → D (i+1) j → W i j true :=
  g.triple i j 0 1 4 (by decide) (by decide) (by decide)

private theorem c023 (i j : ℤ) : D i j → D i (j+1) → D (i-1) j → W i j true :=
  g.triple i j 0 2 3 (by decide) (by decide) (by decide)

private theorem c024 (i j : ℤ) : D i j → D i (j+1) → D (i+1) j → W i j true :=
  g.triple i j 0 2 4 (by decide) (by decide) (by decide)

private theorem c034 (i j : ℤ) : D i j → D (i-1) j → D (i+1) j → W i j true :=
  g.triple i j 0 3 4 (by decide) (by decide) (by decide)

private theorem c123 (i j : ℤ) : D i (j-1) → D i (j+1) → D (i-1) j → W i j true :=
  g.triple i j 1 2 3 (by decide) (by decide) (by decide)

private theorem c124 (i j : ℤ) : D i (j-1) → D i (j+1) → D (i+1) j → W i j true :=
  g.triple i j 1 2 4 (by decide) (by decide) (by decide)

private theorem c134 (i j : ℤ) : D i (j-1) → D (i-1) j → D (i+1) j → W i j true :=
  g.triple i j 1 3 4 (by decide) (by decide) (by decide)

private theorem c234 (i j : ℤ) : D i (j+1) → D (i-1) j → D (i+1) j → W i j true :=
  g.triple i j 2 3 4 (by decide) (by decide) (by decide)

include d0 d1

private theorem cert0 : ¬ W 0 0 false → False :=
  fun h0 =>
  h0 (c02 g 0 0 d0 d1)

private theorem cert1 : ¬ W 0 1 false → False :=
  fun h0 =>
  h0 (c01 g 0 1 d1 d0)

private theorem cert2 : W 0 (Int.negSucc 4) false → False :=
  fun h0 =>
  g.three false 0 2 12 14 (by decide) (by decide) (by decide) h0 (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1))

private theorem cert3 : W 0 (Int.negSucc 3) false → False :=
  fun h0 =>
  g.three false 0 4 12 14 (by decide) (by decide) (by decide) h0 (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1))

private theorem cert4 : W 0 (Int.negSucc 2) false → False :=
  fun h0 =>
  g.three false 0 6 12 14 (by decide) (by decide) (by decide) h0 (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1))

private theorem cert5 : W 0 (Int.negSucc 1) false → False :=
  fun h0 =>
  g.three false 0 8 12 14 (by decide) (by decide) (by decide) h0 (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1))

private theorem cert6 : W 0 (Int.negSucc 0) false → False :=
  fun h0 =>
  g.three false 0 10 12 14 (by decide) (by decide) (by decide) h0 (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1))

private theorem cert7 : W 0 0 true → False :=
  fun h0 =>
  g.three false 0 12 13 14 (by decide) (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) h0 (Classical.byContradiction (cert1 g d0 d1))

private theorem cert8 : ¬ H false 0 → False :=
  fun h0 =>
  h0 (g.two false 0 12 14 (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1)))

private theorem cert9 : W 0 1 true → False :=
  fun h0 =>
  g.three false 0 12 14 15 (by decide) (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1)) h0

private theorem cert10 : W 0 2 false → False :=
  fun h0 =>
  g.three false 0 12 14 16 (by decide) (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1)) h0

private theorem cert11 : W 0 3 false → False :=
  fun h0 =>
  g.three false 0 12 14 18 (by decide) (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1)) h0

private theorem cert12 : W 0 4 false → False :=
  fun h0 =>
  g.three false 0 12 14 20 (by decide) (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1)) h0

private theorem cert13 : W 0 5 false → False :=
  fun h0 =>
  g.three false 0 12 14 22 (by decide) (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1)) h0

private theorem cert14 : W 0 6 false → False :=
  fun h0 =>
  g.three false 0 12 14 24 (by decide) (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (Classical.byContradiction (cert1 g d0 d1)) h0

private theorem cert15 : D 0 (Int.negSucc 0) → False :=
  fun h0 =>
  (cert6 g d0 d1) (c02 g 0 (Int.negSucc 0) h0 d0)

private theorem cert16 : D 0 (Int.negSucc 1) → False :=
  fun h0 =>
  (cert6 g d0 d1) (c12 g 0 (Int.negSucc 0) h0 d0)

private theorem cert17 : D (Int.negSucc 0) (Int.negSucc 0) → False :=
  fun h0 =>
  (cert6 g d0 d1) (c23 g 0 (Int.negSucc 0) d0 h0)

private theorem cert18 : D 1 (Int.negSucc 0) → False :=
  fun h0 =>
  (cert6 g d0 d1) (c24 g 0 (Int.negSucc 0) d0 h0)

private theorem cert19 : D (Int.negSucc 0) 0 → False :=
  fun h0 =>
  (cert7 g d0 d1) (c023 g 0 0 d0 d1 h0)

private theorem cert20 : D 1 0 → False :=
  fun h0 =>
  (cert7 g d0 d1) (c024 g 0 0 d0 d1 h0)

private theorem cert21 : H false (Int.negSucc 0) → False :=
  fun h0 =>
  g.separate false (Int.negSucc 0) h0 (Classical.byContradiction (cert8 g d0 d1))

private theorem cert22 : H false 1 → False :=
  fun h0 =>
  g.separate false 0 (Classical.byContradiction (cert8 g d0 d1)) h0

private theorem cert23 : D 0 2 → False :=
  fun h0 =>
  (cert9 g d0 d1) (c012 g 0 1 d1 d0 h0)

private theorem cert24 : D (Int.negSucc 0) 1 → False :=
  fun h0 =>
  (cert9 g d0 d1) (c013 g 0 1 d1 d0 h0)

private theorem cert25 : D 1 1 → False :=
  fun h0 =>
  (cert9 g d0 d1) (c014 g 0 1 d1 d0 h0)

private theorem cert26 : D 0 3 → False :=
  fun h0 =>
  (cert10 g d0 d1) (c12 g 0 2 d1 h0)

private theorem cert27 : D (Int.negSucc 0) 2 → False :=
  fun h0 =>
  (cert10 g d0 d1) (c13 g 0 2 d1 h0)

private theorem cert28 : D 1 2 → False :=
  fun h0 =>
  (cert10 g d0 d1) (c14 g 0 2 d1 h0)

private theorem cert29 : D 2 2 → ¬ D 4 3 → ¬ W 1 2 false → ¬ D 3 3 → ¬ W 2 3 false → ¬ W 3 2 false → ¬ W 2 4 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  have t4 : ¬ D 2 3 := fun z => h4 (c01 g 2 3 z h0)
  h6 (c34 g 2 4 (Classical.byContradiction (fun z => g.cover 1 3 (fun z => h2 (c24 g 1 2 z h0)) (cert28 g d0 d1) z (cert26 g d0 d1) t4)) (Classical.byContradiction (fun z => g.cover 3 3 h3 (fun z => h5 (c03 g 3 2 z h0)) z t4 h1)))

private theorem cert30 : ¬ D 2 2 → ¬ D 2 0 → ¬ D 2 1 → ¬ W 1 3 false → ¬ W 3 1 false → False :=
  fun h0 h1 h2 h3 h4 =>
  g.cover 2 2 h0 h2 (fun z => h3 (c04 g 1 3 (Classical.byContradiction (fun z => g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) z (cert23 g d0 d1) h0)) z)) (cert28 g d0 d1) (fun z => h4 (c02 g 3 1 (Classical.byContradiction (g.cover 2 1 h2 h1 h0 (cert25 g d0 d1))) z))

private theorem cert31 : ¬ D 3 (Int.negSucc 0) → ¬ D 5 (Int.negSucc 0) → ¬ D 4 (Int.negSucc 0) → ¬ D 4 0 → ¬ D 2 (Int.negSucc 0) → ¬ D 2 0 → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t3 : D 1 (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) z (cert20 g d0 d1) (cert15 g d0 d1) h4)
  have t4 : D 2 (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover 2 (Int.negSucc 0) h4 z h5 (cert18 g d0 d1) h0)
  g.three true (Int.negSucc 1) 14 16 18 (by decide) (by decide) (by decide) (c04 g 1 (Int.negSucc 1) t3 t4) (c03 g 2 (Int.negSucc 1) t4 t3) (c34 g 3 (Int.negSucc 1) t4 (Classical.byContradiction (fun z => g.cover 4 (Int.negSucc 0) h2 z h3 h0 h1)))

omit d0 d1 in
private theorem cert32 : D 3 (Int.negSucc 0) → D 3 0 → ¬ H false 3 → False :=
  fun h0 h1 h2 =>
  h2 (g.two false 3 10 12 (by decide) (by decide) (c02 g 3 (Int.negSucc 0) h0 h1) (c01 g 3 0 h1 h0))

private theorem cert33 : ¬ D 2 3 → ¬ D 3 3 → ¬ D 3 2 → ¬ D 4 3 → ¬ D 1 3 → ¬ W 2 4 false → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  h5 (c34 g 2 4 (Classical.byContradiction (fun z => g.cover 1 3 h4 (cert28 g d0 d1) z (cert26 g d0 d1) h0)) (Classical.byContradiction (fun z => g.cover 3 3 h1 h2 z h0 h3)))

omit d0 d1 in
private theorem cert34 : D 2 3 → ¬ D 3 2 → D 2 (Int.negSucc 0) → ¬ D 3 1 → D 2 2 → ¬ D 2 0 → ¬ D 2 1 → ¬ W 4 0 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 =>
  have t0 : W 2 2 false := c02 g 2 2 h4 h0
  have t1 : W 2 3 false := c01 g 2 3 h0 h4
  have t5 : ¬ D 3 0 := fun z => (fun z => g.three false 2 12 16 18 (by decide) (by decide) (by decide) z t0 t1) (c14 g 2 0 h2 z)
  h7 (c02 g 4 0 (Classical.byContradiction (g.cover 3 0 t5 (fun z => (fun z => g.three false 2 10 16 18 (by decide) (by decide) (by decide) z t0 t1) (c04 g 2 (Int.negSucc 0) h2 z)) h3 h5)) (Classical.byContradiction (g.cover 3 1 h3 t5 h1 h6)))

private theorem cert35 : D 1 3 → D 2 2 → ¬ W 2 4 false → ¬ W 1 4 false → ¬ W (Int.negSucc 0) 4 false → ¬ W 4 3 false → ¬ H true 3 → ¬ W 2 5 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 =>
  have t8 : W 1 2 false := c24 g 1 2 h0 h1
  have t10 : ¬ D (Int.negSucc 0) 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 z h0)
  have t11 : W 2 3 false := c13 g 2 3 h1 h0
  have t13 : ¬ D 1 5 := fun z => h3 (c12 g 1 4 h0 z)
  have t21 : ¬ D 3 3 := fun z => (fun z => h6 (g.two true 3 16 17 (by decide) (by decide) t11 z)) (c134 g 2 3 h1 h0 z)
  have t22 : D (Int.negSucc 0) 4 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 t10 (cert27 g d0 d1) z (fun z => (fun z => h6 (g.two true 3 8 16 (by decide) (by decide) z t11)) (c01 g (Int.negSucc 1) 3 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) t10 z (cert23 g d0 d1))))) (cert26 g d0 d1))
  have t24 : ¬ D 0 5 := fun z => (cert12 g d0 d1) (c23 g 0 4 z t22)
  have t27 : D 2 5 := Classical.byContradiction (g.cover 1 5 t13 (fun z => h3 (c01 g 1 4 z h0)) (fun z => (cert14 g d0 d1) (c04 g 0 6 (Classical.byContradiction (fun z => g.cover 0 5 t24 (fun z => (cert11 g d0 d1) (c24 g 0 3 z h0)) z (fun z => h4 (c02 g (Int.negSucc 0) 4 t22 z)) t13)) z)) t24)
  have t28 : ¬ D 3 4 := fun z => h2 (c24 g 2 4 t27 z)
  have t32 : D 3 2 := Classical.byContradiction (fun z => g.cover 3 3 t21 z t28 (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 16 18 (by decide) (by decide) t8 z)) (c04 g 1 3 h0 z)) (fun z => h5 (c02 g 4 3 z (Classical.byContradiction (g.cover 3 4 t28 t21 (fun z => h7 (c04 g 2 5 t27 z)) (fun z => h3 (c14 g 1 4 h0 z)))))))
  g.three true 2 14 16 18 (by decide) (by decide) (by decide) t8 (c04 g 2 2 h1 t32) (c03 g 3 2 t32 h1)

private theorem cert36 : ¬ W 3 1 false → ¬ D 2 2 → ¬ D 2 0 → ¬ D 2 1 → ¬ H true 3 → False :=
  fun h0 h1 h2 h3 h4 =>
  (fun z => h4 (g.two true 3 14 16 (by decide) (by decide) (Classical.byContradiction (fun z => (cert30 g d0 d1) h1 h2 h3 z h0)) z)) (c03 g 2 3 (Classical.byContradiction (fun z => g.cover 2 2 h1 h3 z (cert28 g d0 d1) (fun z => h0 (c02 g 3 1 (Classical.byContradiction (g.cover 2 1 h3 h2 h1 (cert25 g d0 d1))) z)))) (Classical.byContradiction (fun z => g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) z (cert23 g d0 d1) h1)))

private theorem cert37 : ¬ D (Int.negSucc 0) (Int.negSucc 2) → ¬ W (Int.negSucc 1) (Int.negSucc 2) false → D 2 0 → False :=
  fun h0 h1 h2 =>
  have t10 : W 1 0 false := c34 g 1 0 d0 h2
  have t14 : D 1 (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) z (cert20 g d0 d1) (cert15 g d0 d1) (fun z => (g.three true 0 12 14 16 (by decide) (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) t10) (c01 g 2 0 h2 z)))
  have t16 : ¬ D (Int.negSucc 0) (Int.negSucc 1) := fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) z t14)
  have t17 : ¬ D 0 (Int.negSucc 2) := fun z => (cert5 g d0 d1) (c14 g 0 (Int.negSucc 1) z t14)
  g.cover (Int.negSucc 0) (Int.negSucc 2) h0 (fun z => (cert3 g d0 d1) (c03 g 0 (Int.negSucc 3) (Classical.byContradiction (fun z => g.cover 0 (Int.negSucc 2) t17 z (cert16 g d0 d1) h0 (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 6 12 (by decide) (by decide) z t10)) (c02 g 1 (Int.negSucc 2) z t14)))) z)) t16 (fun z => h1 (c02 g (Int.negSucc 1) (Int.negSucc 2) z (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 1) t16 h0 (cert17 g d0 d1) z (cert16 g d0 d1))))) t17

private theorem cert38 : D 0 (Int.negSucc 3) → D 2 0 → False :=
  fun h0 h1 =>
  have t14 : D 1 (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) z (cert20 g d0 d1) (cert15 g d0 d1) (fun z => (g.three true 0 12 14 16 (by decide) (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (c34 g 1 0 d0 h1)) (c01 g 2 0 h1 z)))
  have t15 : ¬ D (Int.negSucc 0) (Int.negSucc 1) := fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) z t14)
  have t16 : D (Int.negSucc 1) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) t15 (cert19 g d0 d1) z (cert15 g d0 d1))
  have t19 : ¬ D (Int.negSucc 0) (Int.negSucc 2) := fun z => (cert4 g d0 d1) (c13 g 0 (Int.negSucc 2) h0 z)
  have t20 : D (Int.negSucc 1) (Int.negSucc 2) := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 2) t19 (fun z => (cert3 g d0 d1) (c03 g 0 (Int.negSucc 3) h0 z)) t15 z (fun z => (cert5 g d0 d1) (c14 g 0 (Int.negSucc 1) z t14)))
  g.three false (Int.negSucc 1) 6 8 9 (by decide) (by decide) (by decide) (Classical.byContradiction (fun z => (cert37 g d0 d1) t19 z h1)) (c12 g (Int.negSucc 1) (Int.negSucc 1) t20 t16) (c012 g (Int.negSucc 1) (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 1) t15 t19 (cert17 g d0 d1) z (cert16 g d0 d1))) t20 t16)

private theorem cert39 : D 2 1 → ¬ H true 3 → ¬ W 3 5 false → ¬ W 1 6 false → False :=
  fun h0 h1 h2 h3 =>
  have t2 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t11 : W 1 1 false := c34 g 1 1 d1 h0
  have t12 : ¬ W 1 4 false := fun z => (cert22 g d0 d1) (g.two false 1 14 20 (by decide) (by decide) t11 z)
  have t14 : ¬ W 2 1 false := g.three true 1 12 14 16 (by decide) (by decide) (by decide) t2 t11
  have t16 : ¬ H true 2 := g.separate true 1 (g.two true 1 12 14 (by decide) (by decide) t2 t11)
  have t17 : ¬ D 2 2 := fun z => t14 (c02 g 2 1 h0 z)
  have t19 : ¬ D 3 2 := fun z => (g.three true 1 12 14 18 (by decide) (by decide) (by decide) t2 t11) (c23 g 3 1 z h0)
  have t23 : ¬ W 2 3 false := fun z => g.left true 3 16 (by decide) z h1 t16
  have t24 : D 1 3 := Classical.byContradiction (fun z => g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) z (cert23 g d0 d1) t17)
  have t27 : ¬ D 3 3 := fun z => t23 (c34 g 2 3 t24 z)
  have t28 : ¬ D (Int.negSucc 0) 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 z t24)
  have t30 : ¬ D 1 5 := fun z => t12 (c12 g 1 4 t24 z)
  have t35 : D 3 4 := Classical.byContradiction (fun z => g.cover 3 3 t27 t19 z (fun z => (fun z => g.right true 2 16 (by decide) z t16 h1) (c12 g 2 2 h0 z)) (fun z => (fun z => g.right true 2 20 (by decide) z t16 h1) (c02 g 4 2 (Classical.byContradiction (g.cover 3 2 t19 (fun z => t14 (c04 g 2 1 h0 z)) t27 t17)) z)))
  have t38 : ¬ D 2 5 := fun z => h2 (c13 g 3 5 t35 z)
  h3 (c04 g 1 6 (Classical.byContradiction (fun z => g.cover 1 5 t30 (fun z => t12 (c01 g 1 4 z t24)) z (fun z => (cert12 g d0 d1) (c23 g 0 4 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 t28 (cert27 g d0 d1) z (fun z => (fun z => g.right true 2 8 (by decide) z t16 h1) (c02 g (Int.negSucc 1) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) t28 z (cert23 g d0 d1))) z)) (cert26 g d0 d1))))) t38)) (Classical.byContradiction (fun z => g.cover 2 5 t38 (fun z => t23 (c23 g 2 3 z t24)) z t30 (fun z => h2 (c01 g 3 5 z t35)))))

private theorem cert40 : H true 1 → ¬ D 2 2 → ¬ D 2 1 → ¬ H true 3 → False :=
  fun h0 h1 h2 h3 =>
  have t7 : ¬ H true 2 := g.separate true 1 h0
  (fun z => g.right true 2 18 (by decide) z t7 h3) (c01 g 3 2 (Classical.byContradiction (g.cover 2 2 h1 h2 (fun z => (fun z => g.left true 3 14 (by decide) z h3 t7) (c04 g 1 3 (Classical.byContradiction (fun z => g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) z (cert23 g d0 d1) h1)) z)) (cert28 g d0 d1))) (Classical.byContradiction (g.cover 2 1 h2 (fun z => (fun z => (fun z => g.separate true 0 z h0) (g.two true 0 12 14 (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) z)) (c34 g 1 0 d0 z)) h1 (cert25 g d0 d1))))

omit d0 d1 in
private theorem cert41 : D (Int.negSucc 2) (Int.negSucc 0) → D (Int.negSucc 1) (Int.negSucc 0) → ¬ H true (Int.negSucc 0) → False :=
  fun h0 h1 h2 =>
  h2 (g.two true (Int.negSucc 0) 6 8 (by decide) (by decide) (c04 g (Int.negSucc 2) (Int.negSucc 0) h0 h1) (c03 g (Int.negSucc 1) (Int.negSucc 0) h1 h0))

omit d0 d1 in
private theorem cert42 : W (Int.negSucc 1) (Int.negSucc 0) false → ¬ D (Int.negSucc 2) (Int.negSucc 1) → W (Int.negSucc 1) 2 false → D (Int.negSucc 3) 0 → ¬ D (Int.negSucc 2) (Int.negSucc 0) → D (Int.negSucc 0) (Int.negSucc 2) → ¬ H true (Int.negSucc 0) → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  have t0 : ¬ W (Int.negSucc 1) (Int.negSucc 2) false := fun z => g.three false (Int.negSucc 1) 6 10 16 (by decide) (by decide) (by decide) z h0 h2
  g.cover (Int.negSucc 2) (Int.negSucc 1) h1 (fun z => t0 (c34 g (Int.negSucc 1) (Int.negSucc 2) z h5)) h4 (fun z => (fun z => h6 (g.two true (Int.negSucc 0) 4 8 (by decide) (by decide) z h0)) (c12 g (Int.negSucc 3) (Int.negSucc 0) z h3)) (fun z => t0 (c24 g (Int.negSucc 1) (Int.negSucc 2) z h5))

omit d0 d1 in
private theorem cert43 : D (Int.negSucc 1) 4 → D (Int.negSucc 0) 4 → W (Int.negSucc 1) 2 false → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 =>
  g.three false (Int.negSucc 1) 16 18 20 (by decide) (by decide) (by decide) h2 (c12 g (Int.negSucc 1) 3 h3 h0) (c04 g (Int.negSucc 1) 4 h0 h1)

omit d0 d1 in
private theorem cert44 : D (Int.negSucc 4) 4 → D (Int.negSucc 4) 3 → ¬ H false (Int.negSucc 4) → False :=
  fun h0 h1 h2 =>
  h2 (g.two false (Int.negSucc 4) 18 20 (by decide) (by decide) (c02 g (Int.negSucc 4) 3 h1 h0) (c01 g (Int.negSucc 4) 4 h0 h1))

private theorem cert45 : ¬ D (Int.negSucc 1) 2 → D (Int.negSucc 2) 3 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  have t6 : W (Int.negSucc 1) 3 false := c34 g (Int.negSucc 1) 3 h1 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z h0 (cert23 g d0 d1)))
  have t8 : ¬ W (Int.negSucc 2) 3 false := fun z => h2 (g.two true 3 6 8 (by decide) (by decide) z t6)
  (fun z => (fun z => g.separate true 1 z (Classical.byContradiction (g.left true 3 8 (by decide) t6 h2))) (g.two true 1 10 12 (by decide) (by decide) z (Classical.byContradiction (cert1 g d0 d1)))) (c34 g (Int.negSucc 0) 1 (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 2 h0 z (fun z => t8 (c04 g (Int.negSucc 2) 3 h1 z)) (fun z => t8 (c01 g (Int.negSucc 2) 3 h1 z)) (cert27 g d0 d1))) d1)

omit d0 d1 in
private theorem cert46 : D 3 (Int.negSucc 0) → D 2 (Int.negSucc 0) → ¬ H true (Int.negSucc 0) → False :=
  fun h0 h1 h2 =>
  h2 (g.two true (Int.negSucc 0) 16 18 (by decide) (by decide) (c04 g 2 (Int.negSucc 0) h1 h0) (c03 g 3 (Int.negSucc 0) h0 h1))

private theorem cert47 : W (Int.negSucc 2) 2 false → D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 1) 2 → ¬ H false (Int.negSucc 2) → ¬ W 2 1 false → D 2 2 → ¬ D 2 1 → ¬ H true 3 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 =>
  have t3 : W 0 0 false := Classical.byContradiction (cert0 g d0 d1)
  have t10 : ¬ D 3 1 := fun z => h4 (c24 g 2 1 h5 z)
  have t12 : ¬ W (Int.negSucc 2) 1 false := fun z => h3 (g.two false (Int.negSucc 2) 14 16 (by decide) (by decide) z h0)
  have t17 : D (Int.negSucc 1) 0 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 1 (fun z => t12 (c24 g (Int.negSucc 2) 1 h1 z)) z h2 (fun z => t12 (c02 g (Int.negSucc 2) 1 z h1)) (cert24 g d0 d1))
  have t19 : W (Int.negSucc 0) 0 false := c34 g (Int.negSucc 0) 0 t17 d0
  have t27 : D 2 (Int.negSucc 0) := Classical.byContradiction (g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) (fun z => (fun z => g.three true 0 8 10 12 (by decide) (by decide) (by decide) z t19 t3) (c01 g (Int.negSucc 1) 0 t17 z)) (cert15 g d0 d1))) z)) (cert20 g d0 d1) (cert15 g d0 d1))
  have t28 : ¬ D 3 0 := fun z => (g.three true 0 10 12 16 (by decide) (by decide) (by decide) t19 t3) (c14 g 2 0 t27 z)
  have t32 : D 3 2 := Classical.byContradiction (fun z => g.cover 3 1 t10 t28 z h6 (fun z => (g.three true 0 10 12 20 (by decide) (by decide) (by decide) t19 t3) (c02 g 4 0 (Classical.byContradiction (g.cover 3 0 t28 (fun z => (cert46 g) z t27 (fun z => g.separate true (Int.negSucc 0) z (Classical.byContradiction (g.left true 1 12 (by decide) (Classical.byContradiction (cert1 g d0 d1)) (fun z => g.separate true 1 z (Classical.byContradiction (fun z => g.right true 2 6 (by decide) h0 z h7))))))) t10 (fun z => h4 (c12 g 2 1 z h5)))) z)))
  g.three true 2 6 16 18 (by decide) (by decide) (by decide) h0 (c04 g 2 2 h5 t32) (c03 g 3 2 t32 h5)

private theorem cert48 : H true 0 → ¬ D 3 0 → D 2 (Int.negSucc 0) → ¬ D 4 4 → ¬ D 4 5 → ¬ D 3 4 → ¬ W 2 1 false → D 2 2 → ¬ W 4 2 false → ¬ D 2 1 → ¬ H false 3 → ¬ W 5 3 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
  have t1 : ¬ D 3 1 := fun z => h6 (c24 g 2 1 h7 z)
  have t6 : ¬ W 4 1 false := fun z => (g.separate true 0 h0) (g.two true 1 12 20 (by decide) (by decide) (Classical.byContradiction (cert1 g d0 d1)) z)
  have t7 : D 4 0 := Classical.byContradiction (g.cover 3 0 h1 (fun z => (cert46 g) z h2 (fun z => g.separate true (Int.negSucc 0) z h0)) t1 (fun z => h6 (c12 g 2 1 z h7)))
  have t10 : D 3 2 := Classical.byContradiction (fun z => g.cover 3 1 t1 h1 z h9 (fun z => t6 (c01 g 4 1 z t7)))
  have t12 : ¬ D 4 3 := fun z => h8 (c23 g 4 2 z t10)
  g.cover 4 3 t12 (fun z => t6 (c12 g 4 1 t7 z)) h3 (fun z => (fun z => h10 (g.two false 3 16 17 (by decide) (by decide) (c03 g 3 2 t10 h7) z)) (c023 g 3 2 t10 z h7)) (fun z => h11 (c02 g 5 3 z (Classical.byContradiction (g.cover 4 4 h3 t12 h4 h5))))

private theorem cert49 : ¬ H true 0 → ¬ D (Int.negSucc 2) 1 → D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 1) 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 h3 h4 =>
  have t0 : W 0 0 false := Classical.byContradiction (cert0 g d0 d1)
  (fun z => g.right true 2 8 (by decide) z (g.separate true 1 (Classical.byContradiction (g.right true 0 12 (by decide) t0 h0))) h4) (c13 g (Int.negSucc 1) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 1 z (fun z => (fun z => h0 (g.two true 0 10 12 (by decide) (by decide) z t0)) (c34 g (Int.negSucc 0) 0 z d0)) h3 h1 (cert24 g d0 d1))) h2)

omit d0 d1 in
private theorem cert50 : ¬ W (Int.negSucc 1) 2 false → D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 2) 3 → ¬ D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 =>
  g.cover (Int.negSucc 2) 3 h2 (fun z => h0 (c03 g (Int.negSucc 1) 2 h1 z)) h4 h3 (fun z => h0 (c02 g (Int.negSucc 1) 2 h1 z))

private theorem cert51 : ¬ D (Int.negSucc 1) 3 → D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 2) 3 → ¬ D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 2) 4 → D 2 2 → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t4 : W (Int.negSucc 1) 2 false := Classical.byContradiction (fun z => (cert50 g) z h1 h2 h3 h4)
  have t6 : W (Int.negSucc 2) 2 false := c04 g (Int.negSucc 2) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 3 h2 z h4 h3 h0)) h1
  have t9 : ¬ D (Int.negSucc 0) 3 := fun z => (g.three true 2 6 8 10 (by decide) (by decide) (by decide) t6 t4) (c23 g (Int.negSucc 0) 2 z h1)
  (cert12 g d0 d1) (c03 g 0 4 (Classical.byContradiction (fun z => g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) z t9 (fun z => (g.three true 2 6 8 14 (by decide) (by decide) (by decide) t6 t4) (c24 g 1 2 z h5)))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 t9 (cert27 g d0 d1) z h0 (cert26 g d0 d1))))

omit d0 d1 in
private theorem cert52 : D (Int.negSucc 1) 2 → ¬ W (Int.negSucc 1) 3 false → ¬ W (Int.negSucc 1) 2 false → ¬ D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 =>
  (cert50 g) h2 h0 (fun z => h1 (c13 g (Int.negSucc 1) 3 h0 z)) h3 h4

private theorem cert53 : W (Int.negSucc 2) 3 false → ¬ W (Int.negSucc 1) 3 false → ¬ D (Int.negSucc 1) 2 → D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 2) 4 → ¬ H true 3 → ¬ W (Int.negSucc 2) 5 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  have t3 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z h2 (cert23 g d0 d1))
  have t4 : ¬ D (Int.negSucc 1) 4 := fun z => h1 (c24 g (Int.negSucc 1) 3 z t3)
  h6 (c04 g (Int.negSucc 2) 5 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 4 h4 (fun z => (cert45 g d0 d1) h2 z h5) z (fun z => (fun z => h5 (g.two true 3 4 6 (by decide) (by decide) z h0)) (c02 g (Int.negSucc 3) 3 h3 z)) t4)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 4 t4 (fun z => h1 (c04 g (Int.negSucc 1) 3 z t3)) z h4 (fun z => (fun z => h5 (g.two true 3 6 10 (by decide) (by decide) h0 z)) (c02 g (Int.negSucc 0) 3 t3 z)))))

private theorem cert54 : ¬ W (Int.negSucc 1) 3 false → ¬ D (Int.negSucc 1) 2 → D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 2) 4 → ¬ H true 3 → ¬ W (Int.negSucc 2) 5 false → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t4 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t9 : ¬ D (Int.negSucc 2) 2 := fun z => (fun z => (cert53 g d0 d1) z h0 h1 h2 h3 h4 h5) (c13 g (Int.negSucc 2) 3 z h2)
  have t10 : D (Int.negSucc 1) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 2 h1 z (fun z => h0 (c04 g (Int.negSucc 1) 3 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z h1 (cert23 g d0 d1))))) t9 (cert27 g d0 d1))
  have t11 : W (Int.negSucc 0) 1 false := c34 g (Int.negSucc 0) 1 t10 d1
  (fun z => g.right true 2 4 (by decide) z (g.separate true 1 (g.two true 1 10 12 (by decide) (by decide) t11 t4)) h4) (c02 g (Int.negSucc 3) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 2 t9 (fun z => (fun z => g.three true 1 6 10 12 (by decide) (by decide) (by decide) z t11 t4) (c04 g (Int.negSucc 2) 1 z t10)) (fun z => (cert45 g d0 d1) h1 z h4) z h1)) h2)

private theorem cert55 : ¬ D (Int.negSucc 1) 2 → D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 2) 4 → ¬ H true 3 → ¬ W (Int.negSucc 2) 5 false → False :=
  fun h0 h1 h2 h3 h4 =>
  have t3 : W (Int.negSucc 1) 3 false := Classical.byContradiction (fun z => (cert54 g d0 d1) z h0 h1 h2 h3 h4)
  have t6 : ¬ W (Int.negSucc 2) 3 false := fun z => h3 (g.two true 3 6 8 (by decide) (by decide) z t3)
  have t9 : ¬ D (Int.negSucc 2) 2 := fun z => t6 (c13 g (Int.negSucc 2) 3 z h1)
  (fun z => (fun z => g.separate true 1 z (Classical.byContradiction (g.left true 3 8 (by decide) t3 h3))) (g.two true 1 6 12 (by decide) (by decide) z (Classical.byContradiction (cert1 g d0 d1)))) (c04 g (Int.negSucc 2) 1 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 2 t9 z (fun z => (cert45 g d0 d1) h0 z h3) (fun z => (fun z => h3 (g.two true 3 4 8 (by decide) (by decide) z t3)) (c01 g (Int.negSucc 3) 3 h1 z)) h0)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 2 h0 z (fun z => t6 (c34 g (Int.negSucc 2) 3 h1 z)) t9 (cert27 g d0 d1))))

private theorem cert56 : W (Int.negSucc 1) 3 false → D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 2) 4 → D 2 2 → ¬ H true 3 → ¬ W (Int.negSucc 2) 5 false → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t5 : ¬ W (Int.negSucc 3) 3 false := fun z => h4 (g.two true 3 4 8 (by decide) (by decide) z h0)
  have t8 : ¬ W 2 3 false := fun z => h4 (g.two true 3 8 16 (by decide) (by decide) h0 z)
  have t13 : ¬ D 1 3 := fun z => t8 (c13 g 2 3 h3 z)
  have t14 : D 1 4 := Classical.byContradiction (fun z => g.cover 1 3 t13 (cert28 g d0 d1) z (cert26 g d0 d1) (fun z => t8 (c01 g 2 3 z h3)))
  have t18 : ¬ D (Int.negSucc 1) 4 := fun z => (fun z => h4 (g.two true 3 8 9 (by decide) (by decide) h0 z)) (c124 g (Int.negSucc 1) 3 (Classical.byContradiction (fun z => (cert55 g d0 d1) z h1 h2 h4 h5)) z (Classical.byContradiction (fun z => g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) (fun z => (cert12 g d0 d1) (c04 g 0 4 z t14)) z t13)))
  h5 (c04 g (Int.negSucc 2) 5 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 4 h2 (fun z => t5 (c04 g (Int.negSucc 3) 3 h1 z)) z (fun z => t5 (c02 g (Int.negSucc 3) 3 h1 z)) t18)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 4 t18 (fun z => (fun z => h4 (g.two true 3 6 8 (by decide) (by decide) z h0)) (c34 g (Int.negSucc 2) 3 h1 z)) z h2 (fun z => (cert12 g d0 d1) (c34 g 0 4 z t14)))))

private theorem cert57 : D (Int.negSucc 0) 4 → D (Int.negSucc 0) 3 → False :=
  fun h0 h1 =>
  (cert21 g d0 d1) (g.two false (Int.negSucc 0) 18 20 (by decide) (by decide) (c02 g (Int.negSucc 0) 3 h1 h0) (c01 g (Int.negSucc 0) 4 h0 h1))

omit d0 d1 in
private theorem cert58 : D (Int.negSucc 1) 3 → D (Int.negSucc 1) 2 → D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 =>
  g.three false (Int.negSucc 1) 16 18 20 (by decide) (by decide) (by decide) (c02 g (Int.negSucc 1) 2 h1 h0) (c01 g (Int.negSucc 1) 3 h0 h1) (c13 g (Int.negSucc 1) 4 h0 h2)

private theorem cert59 : W 2 1 false → D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 1) 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 h3 =>
  have t0 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  (cert49 g d0 d1) (fun z => g.separate true 0 z (g.two true 1 12 16 (by decide) (by decide) t0 h0)) (fun z => (fun z => g.three true 1 6 12 16 (by decide) (by decide) (by decide) z t0 h0) (c02 g (Int.negSucc 2) 1 z h1)) h1 h2 h3

private theorem cert60 : H true 1 → D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 1) 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 h3 =>
  (fun z => g.right true 2 6 (by decide) z (g.separate true 1 h0) h3) (c01 g (Int.negSucc 2) 2 h1 (Classical.byContradiction (fun z => (cert49 g d0 d1) (fun z => g.separate true 0 z h0) z h1 h2 h3)))

private theorem cert61 : D (Int.negSucc 1) 3 → D (Int.negSucc 1) 2 → ¬ D 1 3 → D 2 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 h3 h4 =>
  have t4 : W (Int.negSucc 1) 3 false := c01 g (Int.negSucc 1) 3 h0 h1
  (cert12 g d0 d1) (c04 g 0 4 (Classical.byContradiction (fun z => g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) z (fun z => (fun z => h4 (g.two true 3 8 9 (by decide) (by decide) t4 z)) (c014 g (Int.negSucc 1) 3 h0 h1 z)) h2)) (Classical.byContradiction (fun z => g.cover 1 3 h2 (cert28 g d0 d1) z (cert26 g d0 d1) (fun z => (fun z => h4 (g.two true 3 8 16 (by decide) (by decide) t4 z)) (c01 g 2 3 z h3)))))

private theorem cert62 : ¬ D (Int.negSucc 0) 3 → ¬ D (Int.negSucc 1) 3 → ¬ D 1 3 → False :=
  fun h0 h1 h2 =>
  (cert12 g d0 d1) (c03 g 0 4 (Classical.byContradiction (fun z => g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) z h0 h2)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 h0 (cert27 g d0 d1) z h1 (cert26 g d0 d1))))

private theorem cert63 : D (Int.negSucc 1) 2 → ¬ D 1 3 → ¬ D (Int.negSucc 2) 4 → D 2 2 → ¬ H true 3 → ¬ W (Int.negSucc 2) 5 false → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t0 : ¬ D (Int.negSucc 1) 3 := fun z => (cert61 g d0 d1) z h0 h1 h3 h4
  have t1 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => (cert62 g d0 d1) z t0 h1)
  have t2 : W (Int.negSucc 1) 3 false := c14 g (Int.negSucc 1) 3 h0 t1
  (cert51 g d0 d1) t0 h0 (fun z => (fun z => h4 (g.two true 3 8 9 (by decide) (by decide) t2 z)) (c134 g (Int.negSucc 1) 3 h0 z t1)) (fun z => (cert56 g d0 d1) t2 z h2 h3 h4 h5) h2 h3

omit d0 d1 in
private theorem cert64 : D 3 2 → D 2 2 → W 4 2 false → False :=
  fun h0 h1 h2 =>
  g.three true 2 16 18 20 (by decide) (by decide) (by decide) (c04 g 2 2 h1 h0) (c03 g 3 2 h0 h1) h2

private theorem cert65 : ¬ D 3 0 → ¬ D 3 2 → ¬ D 3 1 → ¬ D 2 0 → ¬ H true (Int.negSucc 0) → ¬ W 4 0 false → ¬ D 2 1 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  g.cover 3 0 h0 (fun z => (cert46 g) z (Classical.byContradiction (fun z => g.cover 2 0 h3 z h6 (cert20 g d0 d1) h0)) h4) h2 h3 (fun z => h5 (c02 g 4 0 z (Classical.byContradiction (g.cover 3 1 h2 h0 h1 h6))))

private theorem cert66 : ¬ D 3 0 → ¬ D 4 0 → ¬ D 3 1 → ¬ D 2 0 → ¬ H true (Int.negSucc 0) → ¬ D 2 1 → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  (cert46 g) (Classical.byContradiction (fun z => g.cover 3 0 h0 z h2 h3 h1)) (Classical.byContradiction (fun z => g.cover 2 0 h3 z h5 (cert20 g d0 d1) h0)) h4

private theorem cert67 : D (Int.negSucc 0) (Int.negSucc 3) → D (Int.negSucc 0) (Int.negSucc 2) → False :=
  fun h0 h1 =>
  (cert21 g d0 d1) (g.two false (Int.negSucc 0) 4 6 (by decide) (by decide) (c02 g (Int.negSucc 0) (Int.negSucc 3) h0 h1) (c01 g (Int.negSucc 0) (Int.negSucc 2) h1 h0))

private theorem cert68 : D 3 2 → ¬ D 4 1 → ¬ D 5 1 → ¬ D 5 0 → ¬ W 4 2 false → D 2 2 → ¬ H false 3 → ¬ W 3 5 false → ¬ W 5 4 false → ¬ W 5 3 false → ¬ W 6 1 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
  have t2 : W 2 2 false := c04 g 2 2 h5 h0
  have t3 : W 3 2 false := c03 g 3 2 h0 h5
  have t6 : ¬ D 5 2 := fun z => h4 (c34 g 4 2 h0 z)
  have t14 : ¬ D 3 4 := fun z => (fun z => h6 (g.two false 3 16 18 (by decide) (by decide) t3 z)) (c12 g 3 3 h0 z)
  have t18 : D 5 3 := Classical.byContradiction (fun z => g.cover 5 2 t6 h2 z (fun z => h4 (c03 g 4 2 z h0)) (fun z => h10 (c02 g 6 1 (Classical.byContradiction (g.cover 5 1 h2 h3 t6 h1)) z)))
  have t20 : ¬ D 4 4 := fun z => h8 (c13 g 5 4 t18 z)
  have t23 : D 2 4 := Classical.byContradiction (fun z => g.cover 3 4 t14 (fun z => (fun z => h6 (g.two false 3 16 17 (by decide) (by decide) t3 z)) (c023 g 3 2 h0 z h5)) (fun z => h7 (c04 g 3 5 z (Classical.byContradiction (fun z => g.cover 4 4 t20 (fun z => h4 (c23 g 4 2 z h0)) z t14 (fun z => h9 (c02 g 5 3 t18 z)))))) z t20)
  g.three false 2 16 18 20 (by decide) (by decide) (by decide) t2 (c12 g 2 3 h5 t23) (c03 g 2 4 t23 (Classical.byContradiction (fun z => g.cover 1 3 (fun z => (fun z => g.three true 2 14 16 18 (by decide) (by decide) (by decide) z t2 t3) (c24 g 1 2 z h5)) (cert28 g d0 d1) z (cert26 g d0 d1) (fun z => (fun z => g.three true 2 16 17 18 (by decide) (by decide) (by decide) t2 z t3) (c024 g 2 2 h5 z h0)))))

private theorem cert69 : D 3 0 → D 4 0 → False :=
  fun h0 h1 =>
  g.three true 0 12 18 20 (by decide) (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (c04 g 3 0 h0 h1) (c03 g 4 0 h1 h0)

private theorem cert70 : ¬ D 4 1 → ¬ D 3 0 → ¬ D 5 1 → ¬ D 5 0 → ¬ D 3 1 → ¬ W 4 2 false → D 2 2 → ¬ D 2 1 → ¬ H false 3 → ¬ W 3 5 false → ¬ W 5 4 false → ¬ W 5 3 false → ¬ W 6 1 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
  g.cover 3 1 h4 h1 (fun z => (cert68 g d0 d1) z h0 h2 h3 h5 h6 h8 h9 h10 h11 h12) h7 h0

private theorem cert71 : D 4 1 → D 4 0 → False :=
  fun h0 h1 =>
  g.separate true 0 (g.two true 0 12 20 (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (c02 g 4 0 h1 h0)) (g.two true 1 12 20 (by decide) (by decide) (Classical.byContradiction (cert1 g d0 d1)) (c01 g 4 1 h0 h1))

private theorem cert72 : D 4 0 → ¬ D 3 1 → ¬ W 4 2 false → D 2 2 → ¬ D 2 1 → ¬ H false 3 → ¬ W 3 5 false → ¬ W 5 4 false → ¬ W 5 3 false → ¬ W 5 0 false → ¬ W 6 1 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
  (cert71 g d0 d1) (Classical.byContradiction (fun z => (cert70 g d0 d1) z (fun z => (cert69 g d0 d1) z h0) (fun z => h9 (c23 g 5 0 z h0)) (fun z => h9 (c03 g 5 0 z h0)) h1 h2 h3 h4 h5 h6 h7 h8 h10)) h0

private theorem cert73 : W 4 1 false → D 2 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  have t0 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t7 : H true 1 := g.two true 1 12 20 (by decide) (by decide) t0 h0
  have t9 : ¬ H true 2 := g.separate true 1 t7
  have t15 : ¬ D 1 3 := fun z => (fun z => g.right true 2 14 (by decide) z t9 h2) (c24 g 1 2 z h1)
  have t19 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) (fun z => (cert12 g d0 d1) (c04 g 0 4 z (Classical.byContradiction (fun z => g.cover 1 3 t15 (cert28 g d0 d1) z (cert26 g d0 d1) (fun z => (fun z => g.right true 2 16 (by decide) z t9 h2) (c02 g 2 2 h1 z)))))) z t15)
  have t20 : ¬ D (Int.negSucc 1) 2 := fun z => (fun z => g.right true 2 10 (by decide) z t9 h2) (c23 g (Int.negSucc 0) 2 t19 z)
  g.cover (Int.negSucc 1) 2 t20 (fun z => (fun z => g.three true 1 10 12 20 (by decide) (by decide) (by decide) z t0 h0) (c34 g (Int.negSucc 0) 1 z d1)) (fun z => (fun z => g.left true 3 8 (by decide) z h2 t9) (c04 g (Int.negSucc 1) 3 z t19)) (fun z => (cert60 g d0 d1) t7 z t20 h2) (cert27 g d0 d1)

private theorem cert74 : H true 1 → ¬ D 3 0 → ¬ D 3 2 → ¬ D 4 3 → ¬ D 4 2 → ¬ D 4 0 → ¬ D 3 1 → D 2 2 → ¬ D 2 1 → ¬ H true 3 → ¬ H false 3 → ¬ W 3 5 false → ¬ W 1 5 false → ¬ W 5 4 false → ¬ W 3 6 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
  have t6 : ¬ H true 2 := g.separate true 1 h0
  have t12 : ¬ D 2 0 := fun z => (fun z => (fun z => g.separate true 0 z h0) (g.two true 0 12 14 (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) z)) (c34 g 1 0 d0 z)
  have t14 : ¬ D 2 3 := fun z => (fun z => g.right true 2 16 (by decide) z t6 h9) (c02 g 2 2 h7 z)
  have t15 : ¬ D 3 3 := fun z => (fun z => g.right true 2 18 (by decide) z t6 h9) (c23 g 3 2 z h7)
  have t19 : D 1 4 := Classical.byContradiction (fun z => g.cover 1 3 (fun z => (fun z => g.right true 2 14 (by decide) z t6 h9) (c24 g 1 2 z h7)) (cert28 g d0 d1) z (cert26 g d0 d1) t14)
  have t20 : D 3 4 := Classical.byContradiction (fun z => g.cover 3 3 t15 h2 z t14 h3)
  have t24 : ¬ D 3 5 := fun z => h11 (c01 g 3 5 z t20)
  have t28 : ¬ D 4 4 := fun z => (fun z => h10 (g.two false 3 10 20 (by decide) (by decide) (c03 g 3 (Int.negSucc 0) (Classical.byContradiction (fun z => g.cover 3 0 h1 z h6 t12 h5)) (Classical.byContradiction (fun z => g.cover 2 0 t12 z h8 (cert20 g d0 d1) h1))) z)) (c04 g 3 4 t20 z)
  h13 (c12 g 5 4 (Classical.byContradiction (g.cover 4 3 h3 h4 t28 t15)) (Classical.byContradiction (g.cover 4 5 (fun z => h11 (c14 g 3 5 t20 z)) t28 (fun z => h14 (c34 g 3 6 (Classical.byContradiction (fun z => g.cover 2 5 (fun z => h12 (c14 g 1 5 t19 z)) (fun z => (fun z => g.left true 3 16 (by decide) z h9 t6) (c12 g 2 3 h7 z)) z (fun z => h12 (c01 g 1 5 z t19)) t24)) z)) t24)))

private theorem cert75 : ¬ D 3 0 → ¬ D 3 2 → ¬ W 3 6 false → ¬ D 4 3 → ¬ D 4 2 → ¬ D 4 0 → ¬ D 3 1 → D 2 2 → ¬ D 2 1 → ¬ H true 3 → ¬ H false 3 → ¬ W 3 5 false → ¬ W 1 5 false → ¬ W 5 4 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
  have t0 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t1 : ¬ H true 1 := fun z => (cert74 g d0 d1) z h0 h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h2
  (cert66 g d0 d1) h0 h5 h6 (fun z => (fun z => t1 (g.two true 1 12 16 (by decide) (by decide) t0 z)) (c12 g 2 1 z h7)) (fun z => g.separate true (Int.negSucc 0) z (Classical.byContradiction (g.left true 1 12 (by decide) t0 t1))) h8

private theorem cert76 : D 3 0 → D 4 1 → False :=
  fun h0 h1 =>
  g.separate true 0 (g.two true 0 12 20 (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) (c23 g 4 0 h1 h0)) (g.two true 1 12 18 (by decide) (by decide) (Classical.byContradiction (cert1 g d0 d1)) (c14 g 3 1 h0 h1))

private theorem cert77 : D 4 1 → ¬ D 4 0 → ¬ D 3 1 → ¬ W 4 2 false → D 2 2 → ¬ D 2 1 → ¬ H true 3 → ¬ H false 3 → ¬ W 3 5 false → ¬ W 1 5 false → ¬ W 5 4 false → ¬ W 3 6 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
  (cert76 g d0 d1) (Classical.byContradiction (fun z => (cert75 g d0 d1) z (fun z => h3 (c13 g 4 2 h0 z)) h11 (fun z => h3 (c12 g 4 2 h0 z)) (fun z => h3 (c01 g 4 2 z h0)) h1 h2 h4 h5 h6 h7 h8 h9 h10)) h0

private theorem cert78 : ¬ H true 0 → ¬ D 5 (Int.negSucc 0) → ¬ D 3 (Int.negSucc 0) → D 3 0 → ¬ D 4 0 → False :=
  fun h0 h1 h2 h3 h4 =>
  have t0 : W 0 0 false := Classical.byContradiction (cert0 g d0 d1)
  (cert31 g d0 d1) h2 h1 (fun z => (fun z => h0 (g.two true 0 12 20 (by decide) (by decide) t0 z)) (c13 g 4 0 z h3)) h4 (fun z => (fun z => h0 (g.two true 0 12 16 (by decide) (by decide) t0 z)) (c14 g 2 0 z h3)) (fun z => (fun z => h0 (g.two true 0 12 14 (by decide) (by decide) t0 z)) (c34 g 1 0 d0 z))

private theorem cert79 : W 1 2 false → D 1 (Int.negSucc 1) → ¬ D 3 (Int.negSucc 0) → ¬ D 2 0 → False :=
  fun h0 h1 h2 h3 =>
  g.cover 2 (Int.negSucc 0) (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 10 16 (by decide) (by decide) z h0)) (c14 g 1 (Int.negSucc 0) h1 z)) (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 8 16 (by decide) (by decide) z h0)) (c04 g 1 (Int.negSucc 1) h1 z)) h3 (cert18 g d0 d1) h2

private theorem cert80 : ¬ D 2 (Int.negSucc 0) → D 1 (Int.negSucc 1) → ¬ D 4 1 → ¬ D 3 2 → ¬ D 3 (Int.negSucc 0) → ¬ D 4 0 → ¬ W 5 0 false → ¬ W 4 2 false → ¬ W 2 1 false → D 2 2 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
  have t9 : ¬ D 2 0 := fun z => h8 (c12 g 2 1 z h9)
  have t12 : ¬ D (Int.negSucc 0) (Int.negSucc 1) := fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) z h1)
  have t16 : D 2 (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover 2 (Int.negSucc 0) h0 z t9 (cert18 g d0 d1) h4)
  have t17 : W 2 (Int.negSucc 1) false := c03 g 2 (Int.negSucc 1) t16 h1
  have t18 : W 1 (Int.negSucc 1) false := c04 g 1 (Int.negSucc 1) h1 t16
  have t19 : ¬ W 1 (Int.negSucc 2) false := fun z => (cert22 g d0 d1) (g.two false 1 6 8 (by decide) (by decide) z t18)
  have t24 : ¬ D 1 (Int.negSucc 3) := fun z => t19 (c12 g 1 (Int.negSucc 2) z h1)
  have t30 : D (Int.negSucc 0) (Int.negSucc 2) := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 1) t12 z (cert17 g d0 d1) (fun z => (fun z => g.three true (Int.negSucc 1) 8 14 16 (by decide) (by decide) (by decide) z t18 t17) (c02 g (Int.negSucc 1) (Int.negSucc 1) z (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) t12 (cert19 g d0 d1) z (cert15 g d0 d1))))) (cert16 g d0 d1))
  have t31 : ¬ D 0 (Int.negSucc 3) := fun z => (cert4 g d0 d1) (c13 g 0 (Int.negSucc 2) z t30)
  have t35 : D 2 (Int.negSucc 3) := Classical.byContradiction (g.cover 1 (Int.negSucc 3) t24 (fun z => (cert2 g d0 d1) (c04 g 0 (Int.negSucc 4) (Classical.byContradiction (fun z => g.cover 0 (Int.negSucc 3) t31 z (fun z => (cert5 g d0 d1) (c14 g 0 (Int.negSucc 1) z h1)) (fun z => (cert67 g d0 d1) z t30) t24)) z)) (fun z => t19 (c02 g 1 (Int.negSucc 2) z h1)) t31)
  have t36 : W 2 (Int.negSucc 2) false := c12 g 2 (Int.negSucc 2) t35 t16
  h6 (c12 g 5 0 (Classical.byContradiction (fun z => (cert31 g d0 d1) h4 z (fun z => (g.three true (Int.negSucc 1) 14 16 20 (by decide) (by decide) (by decide) t18 t17) (c12 g 4 (Int.negSucc 1) (Classical.byContradiction (g.cover 3 (Int.negSucc 2) (fun z => (g.three true (Int.negSucc 1) 14 16 18 (by decide) (by decide) (by decide) t18 t17) (c13 g 3 (Int.negSucc 1) z t16)) (fun z => (fun z => g.three false 2 4 6 8 (by decide) (by decide) (by decide) z t36 t17) (c04 g 2 (Int.negSucc 3) t35 z)) (fun z => (g.three true (Int.negSucc 1) 14 16 17 (by decide) (by decide) (by decide) t18 t17) (c034 g 2 (Int.negSucc 1) t16 h1 z)) (fun z => t19 (c24 g 1 (Int.negSucc 2) h1 z)))) z)) h5 h0 t9)) (Classical.byContradiction (g.cover 4 1 h2 h5 (fun z => h7 (c02 g 4 2 z (Classical.byContradiction (fun z => (cert33 g d0 d1) (fun z => (g.three false 2 6 8 16 (by decide) (by decide) (by decide) t36 t17) (c02 g 2 2 h9 z)) (fun z => (g.three false 2 6 8 18 (by decide) (by decide) (by decide) t36 t17) (c14 g 2 3 h9 z)) h3 z (fun z => (fun z => (cert79 g d0 d1) z h1 h4 t9) (c24 g 1 2 z h9)) (g.three false 2 6 8 20 (by decide) (by decide) (by decide) t36 t17))))) (fun z => h8 (c24 g 2 1 h9 z)))))

private theorem cert81 : ¬ W 5 4 false → D 4 0 → ¬ W 5 0 false → ¬ H false 3 → ¬ W 4 2 false → ¬ D 2 1 → ¬ W 3 5 false → ¬ D 3 1 → ¬ H true 3 → D 2 2 → ¬ W 6 1 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
  have t1 : ¬ D 4 1 := fun z => (cert71 g d0 d1) z h1
  have t2 : D 3 2 := Classical.byContradiction (fun z => g.cover 3 1 h7 (fun z => (cert69 g d0 d1) z h1) z h5 t1)
  have t3 : ¬ D 5 2 := fun z => h4 (c34 g 4 2 t2 z)
  have t6 : ¬ D 5 1 := fun z => h2 (c23 g 5 0 z h1)
  have t10 : D 5 3 := Classical.byContradiction (fun z => g.cover 5 2 t3 t6 z (fun z => (fun z => (cert73 g d0 d1) z h9 h8) (c12 g 4 1 h1 z)) (fun z => h10 (c02 g 6 1 (Classical.byContradiction (g.cover 5 1 t6 (fun z => h2 (c03 g 5 0 z h1)) t3 t1)) z)))
  have t12 : W 5 3 false := Classical.byContradiction (fun z => (cert72 g d0 d1) h1 h7 h4 h9 h5 h3 h6 h0 z h2 h10)
  have t13 : ¬ W 2 3 false := fun z => h8 (g.two true 3 16 22 (by decide) (by decide) z t12)
  have t17 : ¬ D 3 4 := fun z => (fun z => h8 (g.two true 3 18 22 (by decide) (by decide) z t12)) (c12 g 3 3 t2 z)
  have t19 : ¬ D 4 4 := fun z => h0 (c13 g 5 4 t10 z)
  h6 (c04 g 3 5 (Classical.byContradiction (fun z => g.cover 3 4 t17 (fun z => t13 (c14 g 2 3 h9 z)) z (fun z => t13 (c12 g 2 3 h9 z)) t19)) (Classical.byContradiction (fun z => g.cover 4 4 t19 (fun z => h4 (c23 g 4 2 z t2)) z t17 (fun z => h0 (c01 g 5 4 z t10)))))

private theorem cert82 : ¬ D 4 4 → ¬ D 2 4 → ¬ D 3 4 → ¬ W 5 3 false → ¬ D 3 3 → ¬ D 3 0 → ¬ H false 3 → ¬ W 4 2 false → ¬ D 2 1 → ¬ W 3 5 false → ¬ H true 1 → D 2 2 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
  have t1 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t2 : ¬ W 2 1 false := fun z => h10 (g.two true 1 12 16 (by decide) (by decide) t1 z)
  h9 (c04 g 3 5 (Classical.byContradiction (fun z => g.cover 3 4 h2 h4 z h1 h0)) (Classical.byContradiction (fun z => (cert48 g d0 d1) (Classical.byContradiction (g.left true 1 12 (by decide) t1 h10)) h5 (Classical.byContradiction (fun z => g.cover 2 0 (fun z => t2 (c12 g 2 1 z h11)) z h8 (cert20 g d0 d1) h5)) h0 z h2 t2 h11 h7 h8 h6 h3)))

omit d0 d1 in
private theorem cert83 : D 4 5 → W 4 3 false → D 4 4 → False :=
  fun h0 h1 h2 =>
  g.three false 4 18 20 22 (by decide) (by decide) (by decide) h1 (c02 g 4 4 h2 h0) (c01 g 4 5 h0 h2)

private theorem cert84 : ¬ W 1 5 false → ¬ D (Int.negSucc 0) 5 → ¬ D 3 5 → ¬ D 2 4 → D 1 4 → ¬ W 1 6 false → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t3 : ¬ D 1 5 := fun z => h0 (c01 g 1 5 z h4)
  h5 (c34 g 1 6 (Classical.byContradiction (fun z => g.cover 0 5 (fun z => (cert12 g d0 d1) (c24 g 0 4 z h4)) (fun z => (cert12 g d0 d1) (c04 g 0 4 z h4)) z h1 t3)) (Classical.byContradiction (fun z => g.cover 2 5 (fun z => h0 (c14 g 1 5 h4 z)) h3 z t3 h2)))

private theorem cert85 : ¬ D 2 4 → ¬ D (Int.negSucc 2) 4 → ¬ D 4 (Int.negSucc 1) → ¬ D (Int.negSucc 1) 2 → D 1 4 → ¬ D 3 4 → ¬ W 5 3 false → ¬ D 3 3 → D 5 3 → ¬ D 3 (Int.negSucc 1) → ¬ W 3 4 false → W 2 2 false → ¬ D 3 0 → ¬ H false 3 → ¬ W 4 2 false → ¬ W 3 5 false → ¬ H true 1 → ¬ W (Int.negSucc 0) 5 false → ¬ H true 3 → D 2 2 → ¬ W 1 6 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
  have t2 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t16 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z h3 (cert23 g d0 d1))
  have t24 : ¬ D 2 1 := fun z => (cert39 g d0 d1) z h18 h15 h20
  have t25 : D 2 (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover 2 0 (fun z => (fun z => h16 (g.two true 1 12 16 (by decide) (by decide) t2 z)) (c12 g 2 1 z h19)) z t24 (cert20 g d0 d1) h12)
  have t28 : ¬ D (Int.negSucc 1) 1 := fun z => (fun z => h16 (g.two true 1 10 12 (by decide) (by decide) z t2)) (c34 g (Int.negSucc 0) 1 z d1)
  have t30 : D 4 4 := Classical.byContradiction (fun z => (cert82 g d0 d1) z h0 h5 h6 h7 h12 h13 h14 t24 h15 h16 h19)
  have t32 : ¬ D 3 5 := fun z => h10 (c24 g 3 4 z t30)
  have t33 : ¬ W (Int.negSucc 1) 3 false := fun z => h18 (g.two true 3 8 20 (by decide) (by decide) z (c24 g 4 3 t30 h8))
  have t35 : ¬ D (Int.negSucc 1) 3 := fun z => t33 (c04 g (Int.negSucc 1) 3 z t16)
  have t39 : ¬ D (Int.negSucc 0) 5 := fun z => h17 (c03 g (Int.negSucc 0) 5 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 4 (fun z => t33 (c24 g (Int.negSucc 1) 3 z t16)) t35 z h1 (fun z => (cert12 g d0 d1) (c34 g 0 4 z h4)))))
  have t40 : D (Int.negSucc 1) 0 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 1 t28 z h3 (fun z => (fun z => h16 (g.two true 1 6 12 (by decide) (by decide) z t2)) (c02 g (Int.negSucc 2) 1 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 2 h3 t28 t35 z (cert27 g d0 d1))))) (cert24 g d0 d1))
  have t48 : ¬ D 1 5 := fun z => (fun z => (cert22 g d0 d1) (g.two false 1 20 22 (by decide) (by decide) z (Classical.byContradiction (fun z => (cert84 g d0 d1) z t39 t32 h0 h4 h20)))) (c02 g 1 4 h4 z)
  have t52 : W 2 4 false := c23 g 2 4 (Classical.byContradiction (fun z => g.cover 2 5 z h0 (fun z => h20 (c34 g 1 6 (Classical.byContradiction (fun z => g.cover 0 5 (fun z => (cert12 g d0 d1) (c24 g 0 4 z h4)) (fun z => (cert12 g d0 d1) (c04 g 0 4 z h4)) z t39 t48)) z)) t48 t32)) h4
  have t55 : ¬ D 2 (Int.negSucc 1) := fun z => (fun z => g.three false 2 8 16 20 (by decide) (by decide) (by decide) z h11 t52) (c02 g 2 (Int.negSucc 1) z t25)
  (fun z => g.three false 2 6 16 20 (by decide) (by decide) (by decide) z h11 t52) (c34 g 2 (Int.negSucc 2) (Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) (fun z => (fun z => g.three true 0 8 10 12 (by decide) (by decide) (by decide) z (c34 g (Int.negSucc 0) 0 t40 d0) (Classical.byContradiction (cert0 g d0 d1))) (c01 g (Int.negSucc 1) 0 t40 z)) (cert15 g d0 d1))) z)) z (cert18 g d0 d1) (cert16 g d0 d1) t55)) (Classical.byContradiction (fun z => g.cover 3 (Int.negSucc 1) h9 z (fun z => (cert46 g) z t25 (fun z => g.separate true (Int.negSucc 0) z (Classical.byContradiction (g.left true 1 12 (by decide) t2 h16)))) t55 h2)))

private theorem cert86 : ¬ D (Int.negSucc 2) 4 → ¬ D 4 (Int.negSucc 1) → ¬ W 1 6 false → ¬ D (Int.negSucc 1) 2 → D 1 4 → ¬ D 3 4 → ¬ W 5 3 false → ¬ D 3 3 → D 5 3 → ¬ D 3 (Int.negSucc 1) → ¬ W 3 4 false → W 2 2 false → ¬ D 3 0 → ¬ H false 3 → ¬ W 4 2 false → ¬ W 3 5 false → ¬ H true 1 → ¬ W (Int.negSucc 0) 5 false → ¬ H true 3 → D 2 2 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 =>
  have t0 : D 2 4 := Classical.byContradiction (fun z => (cert85 g d0 d1) z h0 h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h2)
  g.three false 2 16 18 20 (by decide) (by decide) (by decide) h11 (c12 g 2 3 h19 t0) (c03 g 2 4 t0 h4)

omit d0 d1 in
private theorem cert87 : D (Int.negSucc 0) 3 → D (Int.negSucc 1) 3 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  h2 (g.two true 3 8 10 (by decide) (by decide) (c04 g (Int.negSucc 1) 3 h1 h0) (c03 g (Int.negSucc 0) 3 h0 h1))

omit d0 d1 in
private theorem cert88 : D (Int.negSucc 2) 4 → D (Int.negSucc 3) 4 → ¬ H false (Int.negSucc 2) → D (Int.negSucc 2) 2 → False :=
  fun h0 h1 h2 h3 =>
  h2 (g.two false (Int.negSucc 2) 18 20 (by decide) (by decide) (c12 g (Int.negSucc 2) 3 h3 h0) (c03 g (Int.negSucc 2) 4 h0 h1))

private theorem cert89 : ¬ D (Int.negSucc 1) 1 → ¬ D (Int.negSucc 1) 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  have t4 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t8 : W 0 0 false := Classical.byContradiction (cert0 g d0 d1)
  have t18 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z h1 (cert23 g d0 d1))
  have t19 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 t18 z)
  have t20 : D 2 2 := Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t19 (cert23 g d0 d1))
  have t24 : D (Int.negSucc 2) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 2 h1 h0 (fun z => (cert87 g) t18 z h2) z (cert27 g d0 d1))
  have t25 : ¬ W 2 1 false := fun z => (cert59 g d0 d1) z t24 h1 h2
  have t26 : ¬ H true 1 := fun z => (cert60 g d0 d1) z t24 h1 h2
  have t27 : ¬ D 2 1 := fun z => t25 (c02 g 2 1 z t20)
  have t28 : ¬ D 2 0 := fun z => t25 (c12 g 2 1 z t20)
  have t29 : ¬ D 3 1 := fun z => t25 (c24 g 2 1 t20 z)
  have t31 : ¬ W (Int.negSucc 2) 1 false := fun z => t26 (g.two true 1 6 12 (by decide) (by decide) z t4)
  have t32 : ¬ W 6 1 false := fun z => t26 (g.two true 1 12 24 (by decide) (by decide) t4 z)
  have t33 : ¬ H true (Int.negSucc 0) := fun z => g.separate true (Int.negSucc 0) z (Classical.byContradiction (g.left true 1 12 (by decide) t4 t26))
  have t34 : ¬ D (Int.negSucc 2) 1 := fun z => t31 (c02 g (Int.negSucc 2) 1 z t24)
  have t36 : D (Int.negSucc 1) 0 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 1 h0 z h1 t34 (cert24 g d0 d1))
  have t37 : W (Int.negSucc 0) 0 false := c34 g (Int.negSucc 0) 0 t36 d0
  have t43 : ¬ W 4 0 false := g.three true 0 10 12 20 (by decide) (by decide) (by decide) t37 t8
  have t44 : ¬ W 5 0 false := g.three true 0 10 12 22 (by decide) (by decide) (by decide) t37 t8
  have t46 : ¬ H false (Int.negSucc 2) := fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (g.left false (Int.negSucc 0) 12 (by decide) t37 (cert21 g d0 d1)))
  have t51 : ¬ D (Int.negSucc 3) 2 := fun z => (fun z => (cert47 g d0 d1) z t24 h1 t46 t25 t20 t27 h2) (c03 g (Int.negSucc 2) 2 t24 z)
  have t54 : D 2 (Int.negSucc 0) := Classical.byContradiction (g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) (fun z => (fun z => g.three true 0 8 10 12 (by decide) (by decide) (by decide) z t37 t8) (c01 g (Int.negSucc 1) 0 t36 z)) (cert15 g d0 d1))) z)) (cert20 g d0 d1) (cert15 g d0 d1))
  have t56 : ¬ D 3 0 := fun z => (g.three true 0 10 12 16 (by decide) (by decide) (by decide) t37 t8) (c14 g 2 0 t54 z)
  have t57 : D 4 0 := Classical.byContradiction (g.cover 3 0 t56 (fun z => (cert46 g) z t54 t33) t29 t28)
  have t58 : D 3 2 := Classical.byContradiction (fun z => (cert65 g d0 d1) t56 z t29 t28 t33 t43 t27)
  have t59 : ¬ D 5 0 := fun z => t44 (c03 g 5 0 z t57)
  have t61 : ¬ D 5 1 := fun z => t44 (c23 g 5 0 z t57)
  have t65 : W 2 2 false := c04 g 2 2 t20 t58
  have t66 : W 3 2 false := c03 g 3 2 t58 t20
  have t67 : ¬ W 4 2 false := (cert64 g) t58 t20
  have t73 : ¬ D 5 2 := fun z => t67 (c34 g 4 2 t58 z)
  have t74 : ¬ H false 3 := g.separate false 2 (Classical.byContradiction (fun z => g.left false 2 16 (by decide) t65 z (cert22 g d0 d1)))
  have t78 : ¬ D 3 3 := fun z => (g.three true 2 16 18 19 (by decide) (by decide) (by decide) t65 t66) (c023 g 3 2 t58 z t20)
  have t79 : D 6 1 := Classical.byContradiction (g.cover 5 1 t61 t59 t73 (fun z => (cert71 g d0 d1) z t57))
  have t83 : ¬ W 3 4 false := fun z => t74 (g.two false 3 16 20 (by decide) (by decide) t66 z)
  have t84 : ¬ W 3 5 false := fun z => t74 (g.two false 3 16 22 (by decide) (by decide) t66 z)
  have t86 : D 1 4 := Classical.byContradiction (fun z => g.cover 1 3 t19 (cert28 g d0 d1) z (cert26 g d0 d1) (fun z => (fun z => g.three true 2 16 17 18 (by decide) (by decide) (by decide) t65 z t66) (c024 g 2 2 t20 z t58)))
  have t90 : ¬ H false 5 := g.separate false 4 (Classical.byContradiction (g.right false 3 16 (by decide) t66 t74))
  have t92 : ¬ D 3 4 := fun z => (fun z => t74 (g.two false 3 16 18 (by decide) (by decide) t66 z)) (c12 g 3 3 t58 z)
  have t93 : W 5 4 false := Classical.byContradiction (fun z => (cert81 g d0 d1) z t57 t44 t74 t67 t27 t84 t29 h2 t20 t32)
  have t95 : D 5 3 := Classical.byContradiction (fun z => g.cover 5 2 t73 t61 z (fun z => (fun z => (cert73 g d0 d1) z t20 h2) (c12 g 4 1 t57 z)) (fun z => t32 (c02 g 6 1 t79 z)))
  have t97 : ¬ W 5 3 false := fun z => t90 (g.two false 5 18 20 (by decide) (by decide) z t93)
  have t100 : W 1 6 false := Classical.byContradiction (fun z => (cert86 g d0 d1) (fun z => (cert88 g) z (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 3 (fun z => (fun z => g.three true 2 4 16 18 (by decide) (by decide) (by decide) z t65 t66) (c24 g (Int.negSucc 3) 2 z t24)) t51 z (fun z => (fun z => g.three true 2 2 16 18 (by decide) (by decide) (by decide) z t65 t66) (c12 g (Int.negSucc 4) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 1 (fun z => t31 (c23 g (Int.negSucc 2) 1 t24 z)) (fun z => (fun z => g.three true 0 6 10 12 (by decide) (by decide) (by decide) z t37 t8) (c34 g (Int.negSucc 2) 0 z t36)) t51 z t34)) z)) (fun z => (cert45 g d0 d1) h1 z h2))) t46 t24) (fun z => (fun z => t90 (g.two false 5 8 20 (by decide) (by decide) z t93)) (c03 g 5 (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover 5 (Int.negSucc 0) (fun z => t44 (c13 g 5 0 z t57)) z t59 (fun z => t43 (c01 g 4 0 t57 z)) (fun z => (g.three true 0 10 12 24 (by decide) (by decide) (by decide) t37 t8) (c12 g 6 0 z t79)))) z)) z h1 t86 t92 t97 t78 t95 (fun z => (fun z => t74 (g.two false 3 10 16 (by decide) (by decide) z t66)) (c13 g 3 (Int.negSucc 0) z t54)) t83 t65 t56 t74 t67 t84 t26 (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 12 22 (by decide) (by decide) t37 z)) h2 t20)
  have t101 : ¬ W 1 4 false := fun z => (cert22 g d0 d1) (g.two false 1 20 24 (by decide) (by decide) z t100)
  have t103 : ¬ D 2 4 := fun z => t101 (c04 g 1 4 t86 z)
  have t105 : ¬ D 2 5 := fun z => (fun z => (cert22 g d0 d1) (g.two false 1 22 24 (by decide) (by decide) z t100)) (c14 g 1 5 t86 z)
  have t106 : D 4 4 := Classical.byContradiction (fun z => (cert82 g d0 d1) z t103 t92 t97 t78 t56 t74 t67 t27 t84 t26 t20)
  have t108 : ¬ D 3 5 := fun z => t83 (c24 g 3 4 z t106)
  (fun z => t74 (g.two false 3 16 24 (by decide) (by decide) t66 z)) (c03 g 3 6 (Classical.byContradiction (fun z => g.cover 3 5 t108 t92 z t105 (fun z => (cert83 g) z (c24 g 4 3 t106 t95) t106))) (Classical.byContradiction (fun z => g.cover 2 5 t105 t103 z (fun z => t101 (c02 g 1 4 t86 z)) t108)))

private theorem cert90 : W 1 6 false → ¬ D (Int.negSucc 1) 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  have t10 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t11 : W 0 0 false := Classical.byContradiction (cert0 g d0 d1)
  have t19 : D (Int.negSucc 1) 1 := Classical.byContradiction (fun z => (cert89 g d0 d1) z h1 h2)
  have t20 : W (Int.negSucc 0) 1 false := c34 g (Int.negSucc 0) 1 t19 d1
  have t21 : H true 1 := g.two true 1 10 12 (by decide) (by decide) t20 t10
  have t22 : ¬ H true 0 := fun z => g.separate true 0 z t21
  have t27 : D 2 (Int.negSucc 0) := Classical.byContradiction (g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) (fun z => (fun z => t22 (g.two true 0 8 12 (by decide) (by decide) z t11)) (c12 g (Int.negSucc 1) 0 z t19)) (cert15 g d0 d1))) z)) (cert20 g d0 d1) (cert15 g d0 d1))
  have t29 : ¬ D 3 0 := fun z => (fun z => t22 (g.two true 0 12 16 (by decide) (by decide) t11 z)) (c14 g 2 0 t27 z)
  have t30 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z h1 (cert23 g d0 d1))
  have t31 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 t30 z)
  have t32 : D 2 2 := Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t31 (cert23 g d0 d1))
  have t33 : ¬ W 2 1 false := g.three true 1 10 12 16 (by decide) (by decide) (by decide) t20 t10
  have t35 : ¬ D 3 1 := fun z => t33 (c24 g 2 1 t32 z)
  have t36 : ¬ H true 2 := g.separate true 1 t21
  have t37 : ¬ W 2 2 false := fun z => g.right true 2 16 (by decide) z t36 h2
  have t40 : ¬ D 2 1 := fun z => (g.three true 1 10 12 14 (by decide) (by decide) (by decide) t20 t10) (c34 g 1 1 d1 z)
  have t41 : D 4 1 := Classical.byContradiction (g.cover 3 1 t35 t29 (fun z => t37 (c04 g 2 2 t32 z)) t40)
  have t42 : ¬ D 4 0 := (cert71 g d0 d1) t41
  have t44 : W 3 (Int.negSucc 0) false := c03 g 3 (Int.negSucc 0) (Classical.byContradiction (fun z => g.cover 3 0 t29 z t35 (fun z => t33 (c12 g 2 1 z t32)) t42)) t27
  have t45 : ¬ W 3 2 false := fun z => g.right true 2 18 (by decide) z t36 h2
  have t49 : ¬ W 4 2 false := fun z => g.right true 2 20 (by decide) z t36 h2
  have t51 : W 2 4 false := Classical.byContradiction ((cert29 g d0 d1) t32 (fun z => t49 (c12 g 4 2 t41 z)) (fun z => g.right true 2 14 (by decide) z t36 h2) (fun z => t45 (c23 g 3 2 z t32)) (fun z => g.left true 3 16 (by decide) z h2 t36) t45)
  have t53 : ¬ H false 3 := g.separate false 2 (Classical.byContradiction (fun z => g.left false 2 20 (by decide) t51 z (cert22 g d0 d1)))
  have t57 : D 1 4 := Classical.byContradiction (fun z => g.cover 1 3 t31 (cert28 g d0 d1) z (cert26 g d0 d1) (fun z => t37 (c02 g 2 2 t32 z)))
  have t58 : ¬ D 0 5 := fun z => (cert12 g d0 d1) (c24 g 0 4 z t57)
  have t59 : ¬ D (Int.negSucc 2) 3 := fun z => (cert45 g d0 d1) h1 z h2
  have t61 : ¬ D (Int.negSucc 2) 2 := fun z => (cert60 g d0 d1) t21 z h1 h2
  have t69 : ¬ D (Int.negSucc 0) 5 := fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 14 20 (by decide) (by decide) t20 z)) (c12 g (Int.negSucc 0) 4 t30 z)
  g.cover (Int.negSucc 0) 5 t69 (fun z => (cert57 g d0 d1) z t30) (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 14 24 (by decide) (by decide) t20 z)) (c04 g (Int.negSucc 0) 6 z (Classical.byContradiction (fun z => g.cover 0 5 t58 (fun z => (cert11 g d0 d1) (c23 g 0 3 z t30)) z t69 (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 20 24 (by decide) (by decide) z h0)) (c02 g 1 4 t57 z)))))) (fun z => (fun z => g.three true 4 8 16 22 (by decide) (by decide) (by decide) z t51 (Classical.byContradiction (fun z => (cert77 g d0 d1) t41 t42 t35 t49 t32 t40 h2 t53 (fun z => t53 (g.two false 3 10 22 (by decide) (by decide) t44 z)) (fun z => (cert22 g d0 d1) (g.two false 1 22 24 (by decide) (by decide) z h0)) z (fun z => t53 (g.two false 3 10 24 (by decide) (by decide) t44 z))))) (c23 g (Int.negSucc 1) 4 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 3 t59 t61 z (fun z => (fun z => g.left true 3 4 (by decide) z h2 t36) (c01 g (Int.negSucc 3) 3 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 2 t61 (fun z => (fun z => g.three true 1 6 10 12 (by decide) (by decide) (by decide) z t20 t10) (c04 g (Int.negSucc 2) 1 z t19)) t59 z h1)))) (fun z => (cert87 g) t30 z h2))))) t58

private theorem cert91 : ¬ D (Int.negSucc 1) 2 → ¬ H true 3 → False :=
  fun h0 h1 =>
  have t6 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t8 : W 0 0 false := Classical.byContradiction (cert0 g d0 d1)
  have t19 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z h0 (cert23 g d0 d1))
  have t20 : ¬ D (Int.negSucc 2) 3 := fun z => (cert45 g d0 d1) h0 z h1
  have t22 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 t19 z)
  have t25 : D 2 2 := Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t22 (cert23 g d0 d1))
  have t26 : D (Int.negSucc 1) 1 := Classical.byContradiction (fun z => (cert89 g d0 d1) z h0 h1)
  have t27 : W (Int.negSucc 0) 1 false := c34 g (Int.negSucc 0) 1 t26 d1
  have t30 : H true 1 := g.two true 1 10 12 (by decide) (by decide) t27 t6
  have t33 : ¬ W 2 1 false := g.three true 1 10 12 16 (by decide) (by decide) (by decide) t27 t6
  have t34 : ¬ D (Int.negSucc 0) 5 := fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 14 20 (by decide) (by decide) t27 z)) (c12 g (Int.negSucc 0) 4 t19 z)
  have t35 : ¬ H true 0 := fun z => g.separate true 0 z t30
  have t36 : ¬ H true 2 := g.separate true 1 t30
  have t37 : ¬ D (Int.negSucc 2) 2 := fun z => (cert60 g d0 d1) t30 z h0 h1
  have t41 : ¬ D 3 1 := fun z => t33 (c24 g 2 1 t25 z)
  have t45 : ¬ W 2 2 false := fun z => g.right true 2 16 (by decide) z t36 h1
  have t46 : ¬ W 3 2 false := fun z => g.right true 2 18 (by decide) z t36 h1
  have t49 : ¬ W 2 3 false := fun z => g.left true 3 16 (by decide) z h1 t36
  have t52 : ¬ D 2 3 := fun z => t45 (c02 g 2 2 t25 z)
  have t53 : ¬ D 3 2 := fun z => t45 (c04 g 2 2 t25 z)
  have t54 : ¬ D 3 3 := fun z => t46 (c23 g 3 2 z t25)
  have t58 : D 1 4 := Classical.byContradiction (fun z => g.cover 1 3 t22 (cert28 g d0 d1) z (cert26 g d0 d1) t52)
  have t61 : ¬ D 0 5 := fun z => (cert12 g d0 d1) (c24 g 0 4 z t58)
  have t62 : D 2 (Int.negSucc 0) := Classical.byContradiction (g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) (fun z => (fun z => t35 (g.two true 0 8 12 (by decide) (by decide) z t8)) (c12 g (Int.negSucc 1) 0 z t26)) (cert15 g d0 d1))) z)) (cert20 g d0 d1) (cert15 g d0 d1))
  have t63 : ¬ D 3 0 := fun z => (fun z => t35 (g.two true 0 12 16 (by decide) (by decide) t8 z)) (c14 g 2 0 t62 z)
  have t64 : D 4 1 := Classical.byContradiction (g.cover 3 1 t41 t63 t53 (fun z => (g.three true 1 10 12 14 (by decide) (by decide) (by decide) t27 t6) (c34 g 1 1 d1 z)))
  have t66 : ¬ D 4 3 := fun z => (fun z => g.right true 2 20 (by decide) z t36 h1) (c12 g 4 2 t64 z)
  have t68 : W 2 4 false := Classical.byContradiction ((cert29 g d0 d1) t25 t66 (fun z => g.right true 2 14 (by decide) z t36 h1) t54 t49 t46)
  have t78 : W 1 5 false := Classical.byContradiction (fun z => (cert84 g d0 d1) z t34 (fun z => (fun z => (g.separate false 2 (Classical.byContradiction (fun z => g.left false 2 20 (by decide) t68 z (cert22 g d0 d1)))) (g.two false 3 10 20 (by decide) (by decide) (c03 g 3 (Int.negSucc 0) (Classical.byContradiction (fun z => g.cover 3 0 t63 z t41 (fun z => t33 (c12 g 2 1 z t25)) ((cert71 g d0 d1) t64))) t62) z)) (c02 g 3 4 (Classical.byContradiction (fun z => g.cover 3 3 t54 t53 z t52 t66)) z)) (fun z => t49 (c12 g 2 3 t25 z)) t58 (fun z => (cert90 g d0 d1) z h0 h1))
  (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 14 24 (by decide) (by decide) t27 z)) (c04 g (Int.negSucc 0) 6 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 5 t34 (fun z => (cert57 g d0 d1) z t19) z (fun z => (fun z => (g.separate true 4 (Classical.byContradiction (fun z => g.left true 4 16 (by decide) t68 z h1))) (g.two true 5 6 14 (by decide) (by decide) z t78)) (c14 g (Int.negSucc 2) 5 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 3 t20 t37 z (fun z => (fun z => g.left true 3 4 (by decide) z h1 t36) (c01 g (Int.negSucc 3) 3 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 2 t37 (fun z => (fun z => g.three true 1 6 10 12 (by decide) (by decide) (by decide) z t27 t6) (c04 g (Int.negSucc 2) 1 z t26)) t20 z h0)))) (fun z => (cert87 g) t19 z h1))) z)) t61)) (Classical.byContradiction (fun z => g.cover 0 5 t61 (fun z => (cert11 g d0 d1) (c23 g 0 3 z t19)) z t34 (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 20 22 (by decide) (by decide) z t78)) (c02 g 1 4 t58 z)))))

private theorem cert92 : W 1 5 false → ¬ H true 5 → ¬ D (Int.negSucc 0) 5 → ¬ W (Int.negSucc 0) 6 false → D (Int.negSucc 2) 4 → D 1 4 → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t3 : ¬ D 0 5 := fun z => (cert12 g d0 d1) (c24 g 0 4 z h5)
  h3 (c04 g (Int.negSucc 0) 6 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 5 h2 (fun z => (cert12 g d0 d1) (c34 g 0 4 z h5)) z (fun z => (fun z => h1 (g.two true 5 6 14 (by decide) (by decide) z h0)) (c14 g (Int.negSucc 2) 5 h4 z)) t3)) (Classical.byContradiction (fun z => g.cover 0 5 t3 (fun z => (cert12 g d0 d1) (c04 g 0 4 z h5)) z h2 (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 20 22 (by decide) (by decide) z h0)) (c02 g 1 4 h5 z)))))

private theorem cert93 : D (Int.negSucc 2) 4 → D 1 4 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  have t6 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t8 : ¬ D (Int.negSucc 0) 4 := fun z => (cert12 g d0 d1) (c34 g 0 4 z h1)
  have t9 : ¬ D 0 5 := fun z => (cert12 g d0 d1) (c24 g 0 4 z h1)
  have t11 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => (cert91 g d0 d1) z h2)
  have t13 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 z (cert27 g d0 d1) t8 (fun z => (cert58 g) z t11 h0) (cert26 g d0 d1))
  have t14 : W (Int.negSucc 0) 2 false := c23 g (Int.negSucc 0) 2 t13 t11
  have t15 : W (Int.negSucc 1) 3 false := c14 g (Int.negSucc 1) 3 t11 t13
  have t20 : ¬ W (Int.negSucc 0) 6 false := fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 16 24 (by decide) (by decide) t14 z)
  have t24 : ¬ W (Int.negSucc 2) 3 false := fun z => h2 (g.two true 3 6 8 (by decide) (by decide) z t15)
  have t25 : ¬ H false (Int.negSucc 2) := fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (g.left false (Int.negSucc 0) 16 (by decide) t14 (cert21 g d0 d1)))
  have t26 : ¬ D (Int.negSucc 1) 0 := fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 12 16 (by decide) (by decide) z t14)) (c34 g (Int.negSucc 0) 0 z d0)
  have t28 : ¬ D (Int.negSucc 0) 5 := fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 16 20 (by decide) (by decide) t14 z)) (c12 g (Int.negSucc 0) 4 t13 z)
  have t29 : ¬ H true 1 := fun z => g.separate true 1 z (Classical.byContradiction (fun z => g.right true 2 10 (by decide) t14 z h2))
  have t32 : ¬ D (Int.negSucc 3) 3 := fun z => t24 (c23 g (Int.negSucc 2) 3 h0 z)
  have t43 : W (Int.negSucc 2) 5 false := c14 g (Int.negSucc 2) 5 h0 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 5 t28 t8 (fun z => t20 (c04 g (Int.negSucc 0) 6 z (Classical.byContradiction (fun z => g.cover 0 5 t9 (fun z => (cert12 g d0 d1) (c04 g 0 4 z h1)) z t28 (fun z => (fun z => (cert92 g d0 d1) z (g.separate true 4 (Classical.byContradiction (g.right true 3 8 (by decide) t15 h2))) t28 t20 h0 h1) (c01 g 1 5 z h1)))))) z t9))
  have t47 : ¬ D (Int.negSucc 3) 2 := fun z => (fun z => t25 (g.two false (Int.negSucc 2) 16 22 (by decide) (by decide) z t43)) (c34 g (Int.negSucc 2) 2 z t11)
  have t51 : D (Int.negSucc 3) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 2 t47 z t32 (fun z => (fun z => h2 (g.two true 3 2 8 (by decide) (by decide) z t15)) (c01 g (Int.negSucc 4) 3 (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 3 t32 t47 (fun z => (fun z => t25 (g.two false (Int.negSucc 2) 20 22 (by decide) (by decide) z t43)) (c03 g (Int.negSucc 2) 4 h0 z)) z (fun z => t24 (c02 g (Int.negSucc 2) 3 z h0)))) z)) (fun z => t24 (c12 g (Int.negSucc 2) 3 z h0)))
  have t53 : ¬ D (Int.negSucc 2) 0 := fun z => (fun z => t29 (g.two true 1 6 12 (by decide) (by decide) z t6)) (c13 g (Int.negSucc 2) 1 z t51)
  (fun z => t25 (g.two false (Int.negSucc 2) 10 22 (by decide) (by decide) z t43)) (c04 g (Int.negSucc 2) (Int.negSucc 0) (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 0 t53 z (fun z => (fun z => t29 (g.two true 1 8 12 (by decide) (by decide) z t6)) (c23 g (Int.negSucc 1) 1 t11 z)) (fun z => (fun z => t29 (g.two true 1 4 12 (by decide) (by decide) z t6)) (c01 g (Int.negSucc 3) 1 t51 z)) t26)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 0 t26 z (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 14 16 (by decide) (by decide) z t14)) (c34 g (Int.negSucc 0) 1 z d1)) t53 (cert19 g d0 d1))))

private theorem cert94 : D (Int.negSucc 0) 3 → D (Int.negSucc 1) 5 → ¬ D (Int.negSucc 2) 4 → D 2 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 h3 h4 =>
  have t2 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => (cert91 g d0 d1) z h4)
  have t5 : W (Int.negSucc 1) 3 false := c14 g (Int.negSucc 1) 3 t2 h0
  have t14 : ¬ D (Int.negSucc 2) 3 := fun z => (fun z => h4 (g.two true 3 8 9 (by decide) (by decide) t5 z)) (c134 g (Int.negSucc 1) 3 t2 z h0)
  g.cover (Int.negSucc 2) 4 h2 t14 (fun z => (fun z => (g.separate true 4 (Classical.byContradiction (g.right true 3 8 (by decide) t5 h4))) (g.two true 5 6 8 (by decide) (by decide) (Classical.byContradiction ((cert63 g d0 d1) t2 (fun z => (cert11 g d0 d1) (c34 g 0 3 h0 z)) h2 h3 h4)) z)) (c03 g (Int.negSucc 1) 5 h1 z)) (fun z => (fun z => h4 (g.two true 3 4 8 (by decide) (by decide) z t5)) (c02 g (Int.negSucc 3) 3 (Classical.byContradiction (fun z => (cert51 g d0 d1) (fun z => (cert87 g) h0 z h4) t2 t14 z h2 h3)) z)) (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 16 20 (by decide) (by decide) (c23 g (Int.negSucc 0) 2 h0 t2) z)) (c13 g (Int.negSucc 0) 4 h0 z))

private theorem cert95 : D 1 3 → D 1 4 → D 2 2 → False :=
  fun h0 h1 h2 =>
  (cert22 g d0 d1) (g.two false 1 16 18 (by decide) (by decide) (c24 g 1 2 h0 h2) (c02 g 1 3 h0 h1))

private theorem cert96 : D 1 4 → D 2 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  have t4 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => (cert91 g d0 d1) z h2)
  have t7 : ¬ D (Int.negSucc 2) 4 := fun z => (cert93 g d0 d1) z h0 h2
  have t8 : ¬ D 1 3 := fun z => (cert95 g d0 d1) z h0 h1
  have t10 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) (fun z => (cert12 g d0 d1) (c04 g 0 4 z h0)) z t8)
  (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 16 20 (by decide) (by decide) (c23 g (Int.negSucc 0) 2 t10 t4) z)) (c13 g (Int.negSucc 0) 4 t10 (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 4 z (fun z => (cert61 g d0 d1) z t4 t8 h1 h2) (fun z => (cert94 g d0 d1) t10 z t7 h1 h2) t7 (fun z => (cert12 g d0 d1) (c34 g 0 4 z h0)))))

private theorem cert97 : D (Int.negSucc 0) 3 → D 2 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  (fun z => h2 (g.two true 3 8 16 (by decide) (by decide) (c14 g (Int.negSucc 1) 3 (Classical.byContradiction (fun z => (cert91 g d0 d1) z h2)) h0) z)) (c01 g 2 3 (Classical.byContradiction (g.cover 1 3 (fun z => (cert11 g d0 d1) (c34 g 0 3 h0 z)) (cert28 g d0 d1) (fun z => (cert96 g d0 d1) z h1 h2) (cert26 g d0 d1))) h1)

private theorem cert98 : ¬ D 1 3 → D 2 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  (cert62 g d0 d1) (fun z => (cert97 g d0 d1) z h1 h2) (fun z => (cert61 g d0 d1) z (Classical.byContradiction (fun z => (cert91 g d0 d1) z h2)) h0 h1 h2) h0

private theorem cert99 : D 4 1 → ¬ D 3 1 → ¬ H true (Int.negSucc 0) → ¬ D 2 1 → ¬ D 2 0 → False :=
  fun h0 h1 h2 h3 h4 =>
  (cert66 g d0 d1) (fun z => (cert76 g d0 d1) z h0) ((cert71 g d0 d1) h0) h1 h4 h2 h3

omit d0 d1 in
private theorem cert100 : D 3 2 → W 1 2 false → D 2 2 → False :=
  fun h0 h1 h2 =>
  g.three true 2 14 16 18 (by decide) (by decide) (by decide) h1 (c04 g 2 2 h2 h0) (c03 g 3 2 h0 h2)

private theorem cert101 : ¬ D 1 (Int.negSucc 1) → D 2 2 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  have t0 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t13 : D 1 3 := Classical.byContradiction (fun z => (cert98 g d0 d1) z h1 h2)
  have t14 : W 1 2 false := c24 g 1 2 t13 h1
  have t18 : ¬ D 2 1 := fun z => (fun z => (cert22 g d0 d1) (g.two false 1 14 16 (by decide) (by decide) z t14)) (c34 g 1 1 d1 z)
  have t20 : ¬ H true 1 := fun z => g.separate true 1 z (Classical.byContradiction (fun z => g.right true 2 14 (by decide) t14 z h2))
  have t22 : ¬ H true (Int.negSucc 0) := fun z => g.separate true (Int.negSucc 0) z (Classical.byContradiction (g.left true 1 12 (by decide) t0 t20))
  have t24 : ¬ D 3 1 := fun z => (fun z => t20 (g.two true 1 12 16 (by decide) (by decide) t0 z)) (c24 g 2 1 h1 z)
  have t27 : D 3 0 := Classical.byContradiction (fun z => g.cover 3 1 t24 z (fun z => (cert100 g) z t14 h1) t18 (fun z => (cert99 g d0 d1) z t24 t22 t18 (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 12 16 (by decide) (by decide) z t14)) (c34 g 1 0 d0 z))))
  have t28 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => (cert91 g d0 d1) z h2)
  have t29 : ¬ W (Int.negSucc 1) 1 false := fun z => t20 (g.two true 1 8 12 (by decide) (by decide) z t0)
  have t30 : ¬ D (Int.negSucc 1) 0 := fun z => t29 (c12 g (Int.negSucc 1) 1 z t28)
  have t32 : W 2 3 false := c13 g 2 3 h1 t13
  have t35 : D 2 (Int.negSucc 0) := Classical.byContradiction (g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) h0 (cert20 g d0 d1) (cert15 g d0 d1))
  have t36 : W 2 0 false := c14 g 2 0 t35 t27
  have t48 : D (Int.negSucc 0) (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover 0 (Int.negSucc 1) (cert16 g d0 d1) (fun z => (cert4 g d0 d1) (c04 g 0 (Int.negSucc 2) z (Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 1) h0 z (cert18 g d0 d1) (cert16 g d0 d1) (fun z => (fun z => g.three false 2 8 12 18 (by decide) (by decide) (by decide) z t36 t32) (c02 g 2 (Int.negSucc 1) z t35)))))) (cert15 g d0 d1) z h0)
  have t49 : ¬ D (Int.negSucc 1) (Int.negSucc 0) := fun z => (fun z => t22 (g.two true (Int.negSucc 0) 10 18 (by decide) (by decide) z (c23 g 3 (Int.negSucc 0) t27 t35))) (c13 g (Int.negSucc 0) (Int.negSucc 0) t48 z)
  (fun z => g.three true 0 6 12 16 (by decide) (by decide) (by decide) z (Classical.byContradiction (cert0 g d0 d1)) t36) (c01 g (Int.negSucc 2) 0 (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 0 t30 t49 (fun z => t29 (c02 g (Int.negSucc 1) 1 z t28)) z (cert19 g d0 d1))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) (Int.negSucc 0) t49 (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 8 20 (by decide) (by decide) z (Classical.byContradiction (fun z => (cert35 g d0 d1) t13 h1 (g.three false 2 12 18 20 (by decide) (by decide) (by decide) t36 t32) (fun z => (cert22 g d0 d1) (g.two false 1 16 20 (by decide) (by decide) t14 z)) z (fun z => h2 (g.two true 3 16 20 (by decide) (by decide) t32 z)) h2 (g.three false 2 12 18 22 (by decide) (by decide) (by decide) t36 t32))))) (c03 g (Int.negSucc 0) (Int.negSucc 1) t48 z)) t30 z (cert17 g d0 d1))))

private theorem cert102 : D 2 2 → ¬ H true 3 → False :=
  fun h0 h1 =>
  have t0 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t5 : W 1 2 false := c24 g 1 2 (Classical.byContradiction (fun z => (cert98 g d0 d1) z h0 h1)) h0
  have t10 : ¬ D 2 0 := fun z => (fun z => (cert22 g d0 d1) (g.two false 1 12 16 (by decide) (by decide) z t5)) (c34 g 1 0 d0 z)
  have t11 : ¬ D 2 1 := fun z => (fun z => (cert22 g d0 d1) (g.two false 1 14 16 (by decide) (by decide) z t5)) (c34 g 1 1 d1 z)
  have t12 : ¬ H true 1 := fun z => g.separate true 1 z (Classical.byContradiction (fun z => g.right true 2 14 (by decide) t5 z h1))
  have t16 : ¬ D 3 1 := fun z => (fun z => t12 (g.two true 1 12 16 (by decide) (by decide) t0 z)) (c24 g 2 1 h0 z)
  (cert79 g d0 d1) t5 (Classical.byContradiction (fun z => (cert101 g d0 d1) z h0 h1)) (fun z => (cert32 g) z (Classical.byContradiction (fun z => g.cover 3 1 t16 z (fun z => (cert100 g) z t5 h0) t11 (fun z => (cert99 g d0 d1) z t16 (fun z => g.separate true (Int.negSucc 0) z (Classical.byContradiction (g.left true 1 12 (by decide) t0 t12))) t11 t10))) (g.separate false 2 (Classical.byContradiction (g.right false 1 16 (by decide) t5 (cert22 g d0 d1))))) t10

private theorem cert103 : ¬ D 2 1 → ¬ D 2 0 → ¬ H true 3 → False :=
  fun h0 h1 h2 =>
  have t1 : ¬ D 2 2 := fun z => (cert102 g d0 d1) z h2
  (fun z => (cert40 g d0 d1) z t1 h0 h2) (g.two true 1 12 18 (by decide) (by decide) (Classical.byContradiction (cert1 g d0 d1)) (Classical.byContradiction (fun z => (cert36 g d0 d1) z t1 h1 h0 h2)))

private theorem cert104 : D 2 1 → ¬ H true 3 → False :=
  fun h0 h1 =>
  have t6 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t7 : W 0 0 false := Classical.byContradiction (cert0 g d0 d1)
  have t19 : ¬ D 2 2 := fun z => (cert102 g d0 d1) z h1
  have t20 : D 1 3 := Classical.byContradiction (fun z => g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) z (cert23 g d0 d1) t19)
  have t23 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => (cert91 g d0 d1) z h1)
  have t24 : W 1 1 false := c34 g 1 1 d1 h0
  have t25 : ¬ W 1 3 false := fun z => (cert22 g d0 d1) (g.two false 1 14 18 (by decide) (by decide) t24 z)
  have t28 : H true 1 := g.two true 1 12 14 (by decide) (by decide) t6 t24
  have t32 : ¬ W (Int.negSucc 4) 1 false := fun z => g.three true 1 2 12 14 (by decide) (by decide) (by decide) z t6 t24
  have t34 : ¬ W (Int.negSucc 1) 1 false := fun z => g.three true 1 8 12 14 (by decide) (by decide) (by decide) z t6 t24
  have t37 : ¬ D 1 5 := fun z => (fun z => (cert22 g d0 d1) (g.two false 1 14 20 (by decide) (by decide) t24 z)) (c12 g 1 4 t20 z)
  have t39 : ¬ H true 0 := fun z => g.separate true 0 z t28
  have t40 : ¬ H true 2 := g.separate true 1 t28
  have t42 : ¬ D 3 2 := fun z => (g.three true 1 12 14 18 (by decide) (by decide) (by decide) t6 t24) (c23 g 3 1 z h0)
  have t44 : ¬ D (Int.negSucc 2) 1 := fun z => t34 (c23 g (Int.negSucc 1) 1 t23 z)
  have t49 : ¬ W (Int.negSucc 2) 2 false := fun z => g.right true 2 6 (by decide) z t40 h1
  have t50 : ¬ W (Int.negSucc 1) 2 false := fun z => g.right true 2 8 (by decide) z t40 h1
  have t60 : ¬ D 3 3 := fun z => (fun z => g.left true 3 16 (by decide) z h1 t40) (c34 g 2 3 t20 z)
  have t62 : D (Int.negSucc 0) 4 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 (fun z => (cert11 g d0 d1) (c34 g 0 3 z t20)) (cert27 g d0 d1) z (fun z => t50 (c02 g (Int.negSucc 1) 2 t23 z)) (cert26 g d0 d1))
  have t65 : ¬ D 0 5 := fun z => (cert12 g d0 d1) (c23 g 0 4 z t62)
  have t67 : D (Int.negSucc 1) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) z (Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) z (cert20 g d0 d1) (cert15 g d0 d1) (fun z => (fun z => t39 (g.two true 0 12 16 (by decide) (by decide) t7 z)) (c12 g 2 0 z h0)))))) (cert19 g d0 d1) z (cert15 g d0 d1))
  have t69 : ¬ D (Int.negSucc 2) 0 := fun z => (fun z => t39 (g.two true 0 8 12 (by decide) (by decide) z t7)) (c13 g (Int.negSucc 1) 0 t67 z)
  have t70 : D (Int.negSucc 3) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 t44 t69 (fun z => t49 (c04 g (Int.negSucc 2) 2 z t23)) z (fun z => t34 (c02 g (Int.negSucc 1) 1 z t23)))
  have t71 : ¬ D (Int.negSucc 4) 1 := fun z => t32 (c04 g (Int.negSucc 4) 1 z t70)
  have t74 : ¬ D (Int.negSucc 3) 0 := fun z => (fun z => g.three true 1 4 12 14 (by decide) (by decide) (by decide) z t6 t24) (c01 g (Int.negSucc 3) 1 t70 z)
  have t76 : D (Int.negSucc 2) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 0 t69 z t44 t74 (fun z => t34 (c12 g (Int.negSucc 1) 1 z t23)))
  have t77 : D (Int.negSucc 2) 4 := Classical.byContradiction ((cert50 g) t50 t23 (fun z => t49 (c24 g (Int.negSucc 2) 2 z t23)) (fun z => (fun z => g.right true 2 4 (by decide) z t40 h1) (c12 g (Int.negSucc 3) 2 t70 z)))
  have t78 : W (Int.negSucc 2) (Int.negSucc 0) false := c04 g (Int.negSucc 2) (Int.negSucc 0) t76 t67
  have t79 : W (Int.negSucc 1) (Int.negSucc 0) false := c03 g (Int.negSucc 1) (Int.negSucc 0) t67 t76
  have t80 : W (Int.negSucc 1) 4 false := c34 g (Int.negSucc 1) 4 t77 t62
  have t86 : ¬ H false (Int.negSucc 2) := fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 10 (by decide) t79 z (cert21 g d0 d1)))
  have t90 : ¬ W (Int.negSucc 2) 5 false := fun z => t86 (g.two false (Int.negSucc 2) 10 22 (by decide) (by decide) t78 z)
  have t95 : ¬ D (Int.negSucc 2) 5 := fun z => t90 (c01 g (Int.negSucc 2) 5 z t77)
  have t98 : ¬ D (Int.negSucc 0) 5 := fun z => (fun z => (g.separate true 4 (Classical.byContradiction (fun z => g.left true 4 8 (by decide) t80 z h1))) (g.two true 5 10 18 (by decide) (by decide) z (Classical.byContradiction (fun z => (cert39 g d0 d1) h0 h1 z (fun z => (cert22 g d0 d1) (g.two false 1 14 24 (by decide) (by decide) t24 z)))))) (c01 g (Int.negSucc 0) 5 z t62)
  g.three true 4 2 8 16 (by decide) (by decide) (by decide) (c12 g (Int.negSucc 4) 4 (Classical.byContradiction (fun z => g.cover (Int.negSucc 4) 2 (fun z => t32 (c24 g (Int.negSucc 4) 1 z t70)) t71 z (fun z => (fun z => g.three true 1 0 12 14 (by decide) (by decide) (by decide) z t6 t24) (c12 g (Int.negSucc 5) 1 (Classical.byContradiction (fun z => g.cover (Int.negSucc 4) 0 (fun z => t32 (c14 g (Int.negSucc 4) 1 z t70)) (fun z => (fun z => g.three true (Int.negSucc 0) 4 6 8 (by decide) (by decide) (by decide) z t78 t79) (c34 g (Int.negSucc 3) (Int.negSucc 0) z t76)) t71 z t74)) z)) (fun z => t49 (c34 g (Int.negSucc 2) 2 z t23)))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 5 (fun z => t90 (c13 g (Int.negSucc 2) 5 t77 z)) (fun z => (fun z => t86 (g.two false (Int.negSucc 2) 10 20 (by decide) (by decide) t78 z)) (c03 g (Int.negSucc 2) 4 t77 z)) (fun z => (fun z => t86 (g.two false (Int.negSucc 2) 10 24 (by decide) (by decide) t78 z)) (c34 g (Int.negSucc 2) 6 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 5 (fun z => (g.three false (Int.negSucc 1) 10 20 21 (by decide) (by decide) (by decide) t79 t80) (c234 g (Int.negSucc 1) 4 z t77 t62)) (fun z => (fun z => g.left true 3 8 (by decide) z h1 t40) (c12 g (Int.negSucc 1) 3 t23 z)) z t95 t98)))) z t95))) t80 (c24 g 2 4 (Classical.byContradiction (g.cover 1 5 t37 (fun z => t25 (c02 g 1 3 t20 z)) (fun z => (cert14 g d0 d1) (c04 g 0 6 (Classical.byContradiction (fun z => g.cover 0 5 t65 (fun z => (cert11 g d0 d1) (c24 g 0 3 z t20)) z t98 t37)) z)) t65)) (Classical.byContradiction (fun z => g.cover 3 3 t60 t42 z (fun z => t25 (c04 g 1 3 t20 z)) (fun z => (fun z => g.right true 2 20 (by decide) z t40 h1) (c02 g 4 2 (Classical.byContradiction (g.cover 3 2 t42 (fun z => (g.three true 1 12 14 16 (by decide) (by decide) (by decide) t6 t24) (c04 g 2 1 h0 z)) t60 t19)) z)))))

private theorem cert105 : ¬ D (Int.negSucc 3) 4 → ¬ H true 3 → False :=
  fun h0 h1 =>
  have t14 : W 0 0 false := Classical.byContradiction (cert0 g d0 d1)
  have t15 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t16 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => (cert91 g d0 d1) z h1)
  have t17 : ¬ D 2 2 := fun z => (cert102 g d0 d1) z h1
  have t18 : ¬ D 2 1 := fun z => (cert104 g d0 d1) z h1
  have t19 : ¬ H true 1 := fun z => (cert40 g d0 d1) z t17 t18 h1
  have t20 : ¬ W (Int.negSucc 1) 1 false := fun z => t19 (g.two true 1 8 12 (by decide) (by decide) z t15)
  have t22 : ¬ D (Int.negSucc 2) 1 := fun z => t20 (c23 g (Int.negSucc 1) 1 t16 z)
  have t23 : D 2 0 := Classical.byContradiction (fun z => (cert103 g d0 d1) t18 z h1)
  have t24 : W 1 0 false := c34 g 1 0 d0 t23
  have t30 : D (Int.negSucc 1) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) z (Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) z (cert20 g d0 d1) (cert15 g d0 d1) (fun z => (g.three true 0 12 14 16 (by decide) (by decide) (by decide) t14 t24) (c01 g 2 0 t23 z)))))) (cert19 g d0 d1) z (cert15 g d0 d1))
  have t31 : ¬ D (Int.negSucc 2) 0 := fun z => (fun z => g.three true 0 8 12 14 (by decide) (by decide) (by decide) z t14 t24) (c13 g (Int.negSucc 1) 0 t30 z)
  have t37 : D (Int.negSucc 3) 0 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 0 t31 (fun z => (cert41 g) z t30 (fun z => g.separate true (Int.negSucc 0) z (Classical.byContradiction (g.left true 1 12 (by decide) t15 t19)))) t22 z (fun z => t20 (c12 g (Int.negSucc 1) 1 z t16)))
  have t38 : ¬ D (Int.negSucc 3) 1 := fun z => (fun z => g.three true 0 4 12 14 (by decide) (by decide) (by decide) z t14 t24) (c02 g (Int.negSucc 3) 0 t37 z)
  have t39 : D (Int.negSucc 2) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 t22 t31 z t38 (fun z => t20 (c02 g (Int.negSucc 1) 1 z t16)))
  have t40 : W (Int.negSucc 2) 2 false := c04 g (Int.negSucc 2) 2 t39 t16
  have t41 : W (Int.negSucc 1) 2 false := c03 g (Int.negSucc 1) 2 t16 t39
  have t43 : ¬ H false (Int.negSucc 2) := fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 16 (by decide) t41 z (cert21 g d0 d1)))
  have t48 : ¬ W (Int.negSucc 4) 0 false := fun z => g.three true 0 2 12 14 (by decide) (by decide) (by decide) z t14 t24
  have t49 : ¬ D (Int.negSucc 4) 1 := fun z => t48 (c24 g (Int.negSucc 4) 0 z t37)
  have t50 : ¬ W (Int.negSucc 3) 2 false := fun z => g.three true 2 4 6 8 (by decide) (by decide) (by decide) z t40 t41
  have t51 : ¬ D (Int.negSucc 4) 2 := fun z => t50 (c34 g (Int.negSucc 3) 2 z t39)
  have t65 : ¬ D (Int.negSucc 2) 4 := fun z => (fun z => t43 (g.two false (Int.negSucc 2) 16 18 (by decide) (by decide) t40 z)) (c12 g (Int.negSucc 2) 3 t39 z)
  (fun z => t43 (g.two false (Int.negSucc 2) 16 22 (by decide) (by decide) t40 z)) (c03 g (Int.negSucc 2) 5 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 4 t65 (fun z => (fun z => g.three true 2 6 7 8 (by decide) (by decide) (by decide) t40 z t41) (c024 g (Int.negSucc 2) 2 t39 z t16)) z h0 (fun z => (cert43 g) z (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 (fun z => (cert11 g d0 d1) (c34 g 0 3 z (Classical.byContradiction (fun z => g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) z (cert23 g d0 d1) t17)))) (cert27 g d0 d1) z (fun z => (g.three true 2 6 8 9 (by decide) (by decide) (by decide) t40 t41) (c023 g (Int.negSucc 1) 2 t16 z t39)) (cert26 g d0 d1))) t41 t16))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 4 h0 (fun z => t50 (c24 g (Int.negSucc 3) 2 z t39)) z (fun z => (cert44 g) z (Classical.byContradiction (fun z => g.cover (Int.negSucc 4) 2 t51 t49 z (fun z => (fun z => t19 (g.two true 1 0 12 (by decide) (by decide) z t15)) (c02 g (Int.negSucc 5) 1 (Classical.byContradiction (fun z => g.cover (Int.negSucc 4) 1 t49 (fun z => t48 (c04 g (Int.negSucc 4) 0 z t37)) t51 z t38)) z)) (fun z => (fun z => t19 (g.two true 1 4 12 (by decide) (by decide) z t15)) (c12 g (Int.negSucc 3) 1 t37 z)))) (fun z => g.separate false (Int.negSucc 4) z (Classical.byContradiction (g.left false (Int.negSucc 2) 16 (by decide) t40 t43)))) t65)))

private theorem cert106 : ¬ H true 3 → False :=
  fun h0 =>
  have t0 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t3 : W 0 0 false := Classical.byContradiction (cert0 g d0 d1)
  have t12 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => (cert91 g d0 d1) z h0)
  have t14 : ¬ D 2 1 := fun z => (cert104 g d0 d1) z h0
  have t15 : ¬ H true 1 := fun z => (cert40 g d0 d1) z (fun z => (cert102 g d0 d1) z h0) t14 h0
  have t16 : D 2 0 := Classical.byContradiction (fun z => (cert103 g d0 d1) t14 z h0)
  have t20 : ¬ W (Int.negSucc 1) 1 false := fun z => t15 (g.two true 1 8 12 (by decide) (by decide) z t0)
  have t21 : W 1 0 false := c34 g 1 0 d0 t16
  have t23 : ¬ H true (Int.negSucc 0) := fun z => g.separate true (Int.negSucc 0) z (Classical.byContradiction (g.left true 1 12 (by decide) t0 t15))
  have t25 : ¬ D (Int.negSucc 2) 1 := fun z => t20 (c23 g (Int.negSucc 1) 1 t12 z)
  have t30 : ¬ W (Int.negSucc 4) 0 false := fun z => g.three true 0 2 12 14 (by decide) (by decide) (by decide) z t3 t21
  have t31 : ¬ W (Int.negSucc 3) 0 false := fun z => g.three true 0 4 12 14 (by decide) (by decide) (by decide) z t3 t21
  have t34 : D 1 (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) z (cert20 g d0 d1) (cert15 g d0 d1) (fun z => (g.three true 0 12 14 16 (by decide) (by decide) (by decide) t3 t21) (c01 g 2 0 t16 z)))
  have t38 : D (Int.negSucc 1) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) z t34)) (cert19 g d0 d1) z (cert15 g d0 d1))
  have t39 : D (Int.negSucc 0) (Int.negSucc 2) := Classical.byContradiction (fun z => g.cover 0 (Int.negSucc 2) (fun z => (cert5 g d0 d1) (c14 g 0 (Int.negSucc 1) z t34)) (fun z => (cert38 g d0 d1) z t16) (cert16 g d0 d1) z (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 6 12 (by decide) (by decide) z t21)) (c02 g 1 (Int.negSucc 2) z t34)))
  have t40 : ¬ D (Int.negSucc 2) (Int.negSucc 0) := fun z => (cert41 g) z t38 t23
  have t41 : ¬ D (Int.negSucc 2) 0 := fun z => (fun z => g.three true 0 8 12 14 (by decide) (by decide) (by decide) z t3 t21) (c13 g (Int.negSucc 1) 0 t38 z)
  have t43 : D (Int.negSucc 3) 0 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 0 t41 t40 t25 z (fun z => t20 (c12 g (Int.negSucc 1) 1 z t12)))
  have t44 : ¬ D (Int.negSucc 4) 0 := fun z => t30 (c04 g (Int.negSucc 4) 0 z t43)
  have t46 : ¬ D (Int.negSucc 4) 1 := fun z => t30 (c24 g (Int.negSucc 4) 0 z t43)
  have t48 : ¬ D (Int.negSucc 3) 1 := fun z => t31 (c02 g (Int.negSucc 3) 0 t43 z)
  have t50 : D (Int.negSucc 2) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 t25 t41 z t48 (fun z => t20 (c02 g (Int.negSucc 1) 1 z t12)))
  have t51 : W (Int.negSucc 2) 2 false := c04 g (Int.negSucc 2) 2 t50 t12
  have t52 : W (Int.negSucc 1) 2 false := c03 g (Int.negSucc 1) 2 t12 t50
  have t55 : ¬ H false (Int.negSucc 2) := fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 16 (by decide) t52 z (cert21 g d0 d1)))
  have t56 : ¬ D (Int.negSucc 4) 2 := fun z => (fun z => g.three true 2 4 6 8 (by decide) (by decide) (by decide) z t51 t52) (c34 g (Int.negSucc 3) 2 z t50)
  have t60 : ¬ W (Int.negSucc 2) (Int.negSucc 3) false := fun z => t55 (g.two false (Int.negSucc 2) 4 16 (by decide) (by decide) z t51)
  have t62 : D (Int.negSucc 5) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 4) 1 t46 t44 t56 z t48)
  have t63 : ¬ D (Int.negSucc 2) (Int.negSucc 1) := fun z => (fun z => t55 (g.two false (Int.negSucc 2) 10 16 (by decide) (by decide) z t51)) (c14 g (Int.negSucc 2) (Int.negSucc 0) z t38)
  have t64 : ¬ H false (Int.negSucc 4) := fun z => g.separate false (Int.negSucc 4) z (Classical.byContradiction (g.left false (Int.negSucc 2) 16 (by decide) t51 t55))
  have t68 : D (Int.negSucc 4) (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover (Int.negSucc 4) (Int.negSucc 0) (fun z => t30 (c14 g (Int.negSucc 4) 0 z t43)) z t44 (fun z => (fun z => g.three true 0 0 12 14 (by decide) (by decide) (by decide) z t3 t21) (c12 g (Int.negSucc 5) 0 z t62)) (fun z => t31 (c01 g (Int.negSucc 3) 0 t43 z)))
  have t72 : W (Int.negSucc 4) 4 false := c14 g (Int.negSucc 4) 4 (Classical.byContradiction (fun z => g.cover (Int.negSucc 4) 2 t56 t46 z (fun z => (fun z => t15 (g.two true 1 0 12 (by decide) (by decide) z t0)) (c02 g (Int.negSucc 5) 1 t62 z)) (fun z => (fun z => t15 (g.two true 1 4 12 (by decide) (by decide) z t0)) (c12 g (Int.negSucc 3) 1 t43 z)))) (Classical.byContradiction (fun z => (cert105 g d0 d1) z h0))
  have t73 : ¬ W (Int.negSucc 4) (Int.negSucc 2) false := fun z => t64 (g.two false (Int.negSucc 4) 6 20 (by decide) (by decide) z t72)
  have t78 : D (Int.negSucc 2) (Int.negSucc 2) := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) (Int.negSucc 1) t63 z t40 (fun z => (fun z => t64 (g.two false (Int.negSucc 4) 8 20 (by decide) (by decide) z t72)) (c04 g (Int.negSucc 4) (Int.negSucc 1) t68 z)) (fun z => (fun z => (cert42 g) z t63 t52 t43 t40 t39 t23) (c01 g (Int.negSucc 1) (Int.negSucc 0) t38 z)))
  have t79 : ¬ D (Int.negSucc 2) (Int.negSucc 3) := fun z => t60 (c02 g (Int.negSucc 2) (Int.negSucc 3) z t78)
  (fun z => t55 (g.two false (Int.negSucc 2) 2 16 (by decide) (by decide) z t51)) (c34 g (Int.negSucc 2) (Int.negSucc 4) (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) (Int.negSucc 3) (fun z => t60 (c23 g (Int.negSucc 2) (Int.negSucc 3) t78 z)) z (fun z => t73 (c24 g (Int.negSucc 4) (Int.negSucc 2) t68 z)) (fun z => t73 (c12 g (Int.negSucc 4) (Int.negSucc 2) z t68)) t79)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) (Int.negSucc 3) (fun z => t60 (c24 g (Int.negSucc 2) (Int.negSucc 3) t78 z)) z (fun z => (fun z => t55 (g.two false (Int.negSucc 2) 6 16 (by decide) (by decide) z t51)) (c04 g (Int.negSucc 2) (Int.negSucc 2) t78 z)) t79 (fun z => (cert67 g d0 d1) z t39))))

private theorem cert107 : H true 2 → False :=
  fun h0 =>
  g.separate true 2 h0 (Classical.byContradiction (cert106 g d0 d1))

private theorem cert108 : H true 4 → False :=
  fun h0 =>
  g.separate true 3 (Classical.byContradiction (cert106 g d0 d1)) h0

private theorem cert109 : ¬ H true 1 → False :=
  fun h0 =>
  g.right true 1 12 (by decide) (Classical.byContradiction (cert1 g d0 d1)) h0 (cert107 g d0 d1)

private theorem cert110 : H true 0 → False :=
  fun h0 =>
  g.separate true 0 h0 (Classical.byContradiction (cert109 g d0 d1))

private theorem cert111 : ¬ H true (Int.negSucc 0) → False :=
  fun h0 =>
  g.left true 0 12 (by decide) (Classical.byContradiction (cert0 g d0 d1)) (cert110 g d0 d1) h0

private theorem cert112 : W (Int.negSucc 4) 0 false → False :=
  fun h0 =>
  (cert110 g d0 d1) (g.two true 0 2 12 (by decide) (by decide) h0 (Classical.byContradiction (cert0 g d0 d1)))

private theorem cert113 : W (Int.negSucc 3) 0 false → False :=
  fun h0 =>
  (cert110 g d0 d1) (g.two true 0 4 12 (by decide) (by decide) h0 (Classical.byContradiction (cert0 g d0 d1)))

private theorem cert114 : W (Int.negSucc 2) 0 false → False :=
  fun h0 =>
  (cert110 g d0 d1) (g.two true 0 6 12 (by decide) (by decide) h0 (Classical.byContradiction (cert0 g d0 d1)))

private theorem cert115 : W (Int.negSucc 1) 0 false → False :=
  fun h0 =>
  (cert110 g d0 d1) (g.two true 0 8 12 (by decide) (by decide) h0 (Classical.byContradiction (cert0 g d0 d1)))

private theorem cert116 : W (Int.negSucc 0) 0 false → False :=
  fun h0 =>
  (cert110 g d0 d1) (g.two true 0 10 12 (by decide) (by decide) h0 (Classical.byContradiction (cert0 g d0 d1)))

private theorem cert117 : W 1 0 false → False :=
  fun h0 =>
  (cert110 g d0 d1) (g.two true 0 12 14 (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) h0)

private theorem cert118 : W 2 0 false → False :=
  fun h0 =>
  (cert110 g d0 d1) (g.two true 0 12 16 (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) h0)

private theorem cert119 : W 3 0 false → False :=
  fun h0 =>
  (cert110 g d0 d1) (g.two true 0 12 18 (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) h0)

private theorem cert120 : W 4 0 false → False :=
  fun h0 =>
  (cert110 g d0 d1) (g.two true 0 12 20 (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) h0)

private theorem cert121 : W 5 0 false → False :=
  fun h0 =>
  (cert110 g d0 d1) (g.two true 0 12 22 (by decide) (by decide) (Classical.byContradiction (cert0 g d0 d1)) h0)

private theorem cert122 : H true (Int.negSucc 1) → False :=
  fun h0 =>
  g.separate true (Int.negSucc 1) h0 (Classical.byContradiction (cert111 g d0 d1))

private theorem cert123 : D (Int.negSucc 1) 0 → False :=
  fun h0 =>
  (cert116 g d0 d1) (c34 g (Int.negSucc 0) 0 h0 d0)

private theorem cert124 : D 2 0 → False :=
  fun h0 =>
  (cert117 g d0 d1) (c34 g 1 0 d0 h0)

private theorem cert125 : D (Int.negSucc 0) 4 → ¬ D (Int.negSucc 2) 3 → ¬ D (Int.negSucc 3) 3 → ¬ W (Int.negSucc 1) 4 false → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 =>
  have t6 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) ((cert57 g d0 d1) h0) z (cert23 g d0 d1))
  (cert107 g d0 d1) (g.two true 2 6 8 (by decide) (by decide) (c04 g (Int.negSucc 2) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 3 h1 z h4 h2 (fun z => h3 (c14 g (Int.negSucc 1) 4 z h0)))) t6) (Classical.byContradiction (fun z => (cert50 g) z t6 h1 h2 h4)))

private theorem cert126 : ¬ D (Int.negSucc 0) 3 → D (Int.negSucc 2) 6 → ¬ D (Int.negSucc 1) 5 → ¬ D (Int.negSucc 0) 4 → ¬ D (Int.negSucc 2) 3 → ¬ D (Int.negSucc 3) 3 → ¬ W 1 4 false → ¬ W (Int.negSucc 0) 4 false → ¬ D (Int.negSucc 2) 5 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
  have t6 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) h0 z (cert23 g d0 d1))
  have t11 : D (Int.negSucc 0) 5 := Classical.byContradiction (g.cover (Int.negSucc 1) 5 h2 h9 (fun z => (g.three false (Int.negSucc 1) 16 18 24 (by decide) (by decide) (by decide) (Classical.byContradiction (fun z => (cert50 g) z t6 h4 h5 h10)) (c01 g (Int.negSucc 1) 3 (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 4 h9 z h2 h10 h3)) t6)) (c03 g (Int.negSucc 1) 6 z h1)) h8)
  have t12 : ¬ D 0 4 := fun z => h7 (c24 g (Int.negSucc 0) 4 t11 z)
  h6 (c01 g 1 4 (Classical.byContradiction (g.cover 0 4 t12 (cert26 g d0 d1) (fun z => (cert13 g d0 d1) (c03 g 0 5 z t11)) h3)) (Classical.byContradiction (g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) t12 h0)))

private theorem cert127 : ¬ D (Int.negSucc 1) 5 → ¬ D (Int.negSucc 0) 4 → ¬ D (Int.negSucc 2) 3 → ¬ D (Int.negSucc 3) 3 → ¬ H true 6 → ¬ W 1 4 false → ¬ W (Int.negSucc 0) 4 false → ¬ D (Int.negSucc 3) 5 → ¬ D (Int.negSucc 2) 5 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
  have t0 : D (Int.negSucc 2) 6 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 5 h8 h10 z h7 h0)
  have t3 : D (Int.negSucc 1) 6 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 5 h0 h9 z h8 (fun z => h6 (c12 g (Int.negSucc 0) 4 (Classical.byContradiction (fun z => (cert126 g d0 d1) z t0 h0 h1 h2 h3 h5 h6 h8 h9 h10)) z)))
  h4 (g.two true 6 6 8 (by decide) (by decide) (c04 g (Int.negSucc 2) 6 t0 t3) (c03 g (Int.negSucc 1) 6 t3 t0))

omit d0 d1 in
private theorem cert128 : D (Int.negSucc 2) 1 → ¬ H false (Int.negSucc 2) → D (Int.negSucc 2) 2 → False :=
  fun h0 h1 h2 =>
  h1 (g.two false (Int.negSucc 2) 14 16 (by decide) (by decide) (c02 g (Int.negSucc 2) 1 h0 h2) (c01 g (Int.negSucc 2) 2 h2 h0))

private theorem cert129 : D (Int.negSucc 1) 1 → D (Int.negSucc 2) 2 → False :=
  fun h0 h1 =>
  g.three true 1 6 10 12 (by decide) (by decide) (by decide) (c24 g (Int.negSucc 2) 1 h1 h0) (c34 g (Int.negSucc 0) 1 h0 d1) (Classical.byContradiction (cert1 g d0 d1))

private theorem cert130 : W (Int.negSucc 4) 4 false → ¬ D (Int.negSucc 3) 5 → ¬ D (Int.negSucc 2) 5 → D (Int.negSucc 3) 4 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t9 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t24 : ¬ W (Int.negSucc 1) 4 false := fun z => (cert108 g d0 d1) (g.two true 4 2 8 (by decide) (by decide) h0 z)
  have t29 : ¬ D (Int.negSucc 3) 3 := fun z => (fun z => (cert108 g d0 d1) (g.two true 4 2 4 (by decide) (by decide) h0 z)) (c01 g (Int.negSucc 3) 4 h3 z)
  have t30 : ¬ D (Int.negSucc 2) 3 := fun z => (fun z => (cert108 g d0 d1) (g.two true 4 2 6 (by decide) (by decide) h0 z)) (c13 g (Int.negSucc 2) 4 z h3)
  have t31 : ¬ D (Int.negSucc 0) 4 := fun z => (cert125 g d0 d1) z t30 t29 t24 h5
  have t33 : ¬ D (Int.negSucc 1) 3 := fun z => t24 (c12 g (Int.negSucc 1) 4 z (Classical.byContradiction (fun z => (cert127 g d0 d1) z t31 t30 t29 (g.separate true 5 (Classical.byContradiction (g.right true 4 2 (by decide) h0 (cert108 g d0 d1)))) (fun z => (cert108 g d0 d1) (g.two true 4 2 14 (by decide) (by decide) h0 z)) (fun z => (cert108 g d0 d1) (g.two true 4 2 10 (by decide) (by decide) h0 z)) h1 h2 h4 h5)))
  have t35 : D (Int.negSucc 2) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 3 t30 z h5 t29 t33)
  have t36 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 z (cert27 g d0 d1) t31 t33 (cert26 g d0 d1))) z)
  have t37 : D 2 2 := Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t36 (cert23 g d0 d1))
  have t39 : ¬ D (Int.negSucc 1) 1 := fun z => (cert129 g d0 d1) z t35
  have t40 : D (Int.negSucc 2) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 1 t39 (cert123 g d0 d1) (fun z => (cert51 g d0 d1) t33 z t30 t29 h5 t37) z (cert24 g d0 d1))
  have t41 : W (Int.negSucc 2) 1 false := c02 g (Int.negSucc 2) 1 t40 t35
  have t42 : W (Int.negSucc 2) 2 false := c01 g (Int.negSucc 2) 2 t35 t40
  have t46 : ¬ W 2 1 false := g.three true 1 6 12 16 (by decide) (by decide) (by decide) t41 t9
  have t47 : ¬ W 2 2 false := fun z => (cert107 g d0 d1) (g.two true 2 6 16 (by decide) (by decide) t42 z)
  have t49 : ¬ W 4 2 false := fun z => (cert107 g d0 d1) (g.two true 2 6 20 (by decide) (by decide) t42 z)
  have t50 : D (Int.negSucc 1) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 0 (cert123 g d0 d1) z t39 (fun z => (cert114 g d0 d1) (c02 g (Int.negSucc 2) 0 z t40)) (cert19 g d0 d1))
  have t51 : ¬ H false (Int.negSucc 1) := g.separate false (Int.negSucc 2) (Classical.byContradiction (fun z => (cert128 g) t40 z t35))
  have t55 : ¬ D 3 2 := fun z => t47 (c04 g 2 2 t37 z)
  have t57 : ¬ W (Int.negSucc 1) (Int.negSucc 1) false := fun z => g.right false (Int.negSucc 1) 8 (by decide) z t51 (cert21 g d0 d1)
  have t60 : ¬ D (Int.negSucc 0) (Int.negSucc 1) := fun z => t57 (c24 g (Int.negSucc 1) (Int.negSucc 1) t50 z)
  have t62 : ¬ D 4 1 := fun z => t49 (c12 g 4 2 z (Classical.byContradiction (fun z => (cert33 g d0 d1) (fun z => t47 (c02 g 2 2 t37 z)) (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 6 18 (by decide) (by decide) t42 z)) (c23 g 3 2 z t37)) t55 z t36 (fun z => (cert108 g d0 d1) (g.two true 4 2 16 (by decide) (by decide) h0 z)))))
  have t64 : D 3 0 := Classical.byContradiction (fun z => g.cover 3 1 (fun z => t46 (c24 g 2 1 t37 z)) z t55 (fun z => (g.three true 1 6 12 14 (by decide) (by decide) (by decide) t41 t9) (c34 g 1 1 d1 z)) t62)
  (cert80 g d0 d1) (fun z => (cert118 g d0 d1) (c14 g 2 0 z t64)) (Classical.byContradiction (g.cover 0 (Int.negSucc 1) (cert16 g d0 d1) (fun z => (fun z => g.left false (Int.negSucc 0) 6 (by decide) z (cert21 g d0 d1) t51) (c04 g (Int.negSucc 0) (Int.negSucc 2) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 1) t60 z (cert17 g d0 d1) (fun z => t57 (c02 g (Int.negSucc 1) (Int.negSucc 1) z t50)) (cert16 g d0 d1))) z)) (cert15 g d0 d1) t60)) t62 t55 (fun z => (cert119 g d0 d1) (c01 g 3 0 t64 z)) ((cert69 g d0 d1) t64) (cert121 g d0 d1) t49 t46 t37

private theorem cert131 : D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 4) 4 → ¬ D (Int.negSucc 4) 3 → False :=
  fun h0 h1 h2 h3 h4 =>
  have t5 : D (Int.negSucc 2) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 1 (fun z => (cert129 g d0 d1) z h0) (cert123 g d0 d1) h1 z (cert24 g d0 d1))
  have t7 : W (Int.negSucc 2) 2 false := c01 g (Int.negSucc 2) 2 h0 t5
  have t8 : ¬ W (Int.negSucc 3) 1 false := fun z => g.three true 1 4 6 12 (by decide) (by decide) (by decide) z (c02 g (Int.negSucc 2) 1 t5 h0) (Classical.byContradiction (cert1 g d0 d1))
  have t13 : ¬ D (Int.negSucc 4) 2 := fun z => (fun z => (cert107 g d0 d1) (g.two true 2 4 6 (by decide) (by decide) z t7)) (c34 g (Int.negSucc 3) 2 z h0)
  (fun z => (cert107 g d0 d1) (g.two true 2 0 6 (by decide) (by decide) z t7)) (c02 g (Int.negSucc 5) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 4) 2 t13 (fun z => t8 (c34 g (Int.negSucc 3) 1 z t5)) h4 z (fun z => t8 (c24 g (Int.negSucc 3) 1 z t5)))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 4) 3 h4 t13 h3 z h2)))

private theorem cert132 : W (Int.negSucc 2) 1 false → D (Int.negSucc 1) (Int.negSucc 0) → D (Int.negSucc 2) 1 → ¬ D (Int.negSucc 3) 2 → ¬ H false (Int.negSucc 2) → ¬ D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 3) 3 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  have t1 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t8 : ¬ D (Int.negSucc 3) 1 := fun z => (fun z => g.three true 1 4 6 12 (by decide) (by decide) (by decide) z h0 t1) (c04 g (Int.negSucc 3) 1 z h2)
  (fun z => g.three true 1 2 6 12 (by decide) (by decide) (by decide) z h0 t1) (c12 g (Int.negSucc 4) 1 (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 0 (fun z => (cert114 g d0 d1) (c23 g (Int.negSucc 2) 0 h2 z)) (fun z => (fun z => h4 (g.two false (Int.negSucc 2) 10 14 (by decide) (by decide) z h0)) (c34 g (Int.negSucc 2) (Int.negSucc 0) z h1)) t8 z (fun z => (cert114 g d0 d1) (c02 g (Int.negSucc 2) 0 z h2)))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 2 h3 t8 h6 z h5)))

omit d0 d1 in
private theorem cert133 : ¬ D (Int.negSucc 1) 5 → ¬ D 0 5 → ¬ D (Int.negSucc 0) 5 → ¬ W (Int.negSucc 0) 6 false → ¬ D (Int.negSucc 0) 4 → ¬ D (Int.negSucc 2) 5 → ¬ D (Int.negSucc 1) 4 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  h3 (c03 g (Int.negSucc 0) 6 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 5 h2 h4 z h0 h1)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 5 h0 h6 z h5 h2)))

private theorem cert134 : D 3 0 → ¬ D 4 2 → ¬ D 3 1 → False :=
  fun h0 h1 h2 =>
  have t4 : ¬ D 4 0 := (cert69 g d0 d1) h0
  (cert121 g d0 d1) (c12 g 5 0 (Classical.byContradiction (fun z => (cert78 g d0 d1) (cert110 g d0 d1) z (fun z => (cert119 g d0 d1) (c01 g 3 0 h0 z)) h0 t4)) (Classical.byContradiction (g.cover 4 1 ((cert76 g d0 d1) h0) t4 h1 h2)))

private theorem cert135 : ¬ D 3 2 → W (Int.negSucc 4) 1 false → D 1 (Int.negSucc 1) → ¬ W 2 4 false → ¬ D 3 3 → ¬ D 2 3 → ¬ W 4 3 false → ¬ D 1 3 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 =>
  have t1 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t9 : ¬ D 3 1 := fun z => (g.three true 1 2 12 16 (by decide) (by decide) (by decide) h1 t1) (c24 g 2 1 (Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) h7 (cert23 g d0 d1))) z)
  have t11 : ¬ D 2 1 := fun z => (g.three true 1 2 12 14 (by decide) (by decide) (by decide) h1 t1) (c34 g 1 1 d1 z)
  have t14 : ¬ D 3 0 := fun z => (cert134 g d0 d1) z (fun z => h6 (c01 g 4 3 (Classical.byContradiction (fun z => (cert33 g d0 d1) h5 h4 h0 z h7 h3)) z)) t9
  have t15 : D 2 (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover 2 0 (cert124 g d0 d1) z t11 (cert20 g d0 d1) t14)
  have t19 : D 3 (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover 3 0 t14 z t9 (cert124 g d0 d1) ((cert71 g d0 d1) (Classical.byContradiction (g.cover 3 1 t9 t14 h0 t11))))
  g.three true (Int.negSucc 0) 14 16 18 (by decide) (by decide) (by decide) (c14 g 1 (Int.negSucc 0) h2 t15) (c04 g 2 (Int.negSucc 0) t15 t19) (c03 g 3 (Int.negSucc 0) t19 t15)

private theorem cert136 : D 3 2 → D 2 2 → False :=
  fun h0 h1 =>
  (cert107 g d0 d1) (g.two true 2 16 18 (by decide) (by decide) (c04 g 2 2 h1 h0) (c03 g 3 2 h0 h1))

private theorem cert137 : ¬ D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 2) 3 → ¬ D (Int.negSucc 3) 3 → ¬ W (Int.negSucc 4) 4 false → ¬ D (Int.negSucc 2) 5 → D (Int.negSucc 3) 4 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 =>
  have t24 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z h0 (cert23 g d0 d1))
  have t25 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 t24 z)
  have t27 : D 2 2 := Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t25 (cert23 g d0 d1))
  have t28 : ¬ D (Int.negSucc 2) 2 := fun z => (cert131 g d0 d1) z h0 h2 (fun z => h3 (c04 g (Int.negSucc 4) 4 z h5)) (fun z => h3 (c14 g (Int.negSucc 4) 4 z h5))
  have t29 : D (Int.negSucc 1) 3 := Classical.byContradiction (g.cover (Int.negSucc 2) 3 h1 t28 h7 h2)
  have t30 : W (Int.negSucc 1) 3 false := c04 g (Int.negSucc 1) 3 t29 t24
  have t31 : W (Int.negSucc 0) 3 false := c03 g (Int.negSucc 0) 3 t24 t29
  have t38 : ¬ W 2 3 false := g.three true 3 8 10 16 (by decide) (by decide) (by decide) t30 t31
  have t42 : ¬ D (Int.negSucc 1) 1 := fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 14 18 (by decide) (by decide) z t31)) (c34 g (Int.negSucc 0) 1 z d1)
  have t44 : ¬ D 2 3 := fun z => t38 (c01 g 2 3 z t27)
  have t46 : ¬ D (Int.negSucc 3) 2 := fun z => (fun z => g.three true 3 4 8 10 (by decide) (by decide) (by decide) z t30 t31) (c12 g (Int.negSucc 3) 3 z h5)
  have t47 : D (Int.negSucc 2) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 1 t42 (cert123 g d0 d1) h0 z (cert24 g d0 d1))
  have t49 : ¬ D (Int.negSucc 2) 0 := fun z => (cert114 g d0 d1) (c02 g (Int.negSucc 2) 0 z t47)
  have t53 : D (Int.negSucc 1) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 0 (cert123 g d0 d1) z t42 t49 (cert19 g d0 d1))
  have t54 : ¬ D (Int.negSucc 0) (Int.negSucc 1) := fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 10 18 (by decide) (by decide) z t31)) (c13 g (Int.negSucc 0) (Int.negSucc 0) z t53)
  have t56 : ¬ D (Int.negSucc 3) 1 := fun z => (fun z => (cert132 g d0 d1) z t53 t47 t46 (fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 18 (by decide) t30 z (cert21 g d0 d1)))) t28 h2) (c03 g (Int.negSucc 2) 1 t47 z)
  have t59 : W (Int.negSucc 1) 4 false := c12 g (Int.negSucc 1) 4 t29 (Classical.byContradiction (fun z => (cert133 g) z (fun z => (cert12 g d0 d1) (c24 g 0 4 z (Classical.byContradiction (fun z => g.cover 1 3 t25 (cert28 g d0 d1) z (cert26 g d0 d1) t44)))) (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 18 20 (by decide) (by decide) t31 z)) (c12 g (Int.negSucc 0) 4 t24 z)) (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 18 24 (by decide) (by decide) t31 z)) (fun z => (cert57 g d0 d1) z t24) h4 h6))
  have t61 : ¬ W (Int.negSucc 1) (Int.negSucc 1) false := fun z => g.three false (Int.negSucc 1) 8 18 20 (by decide) (by decide) (by decide) z t30 t59
  have t63 : ¬ D (Int.negSucc 1) (Int.negSucc 1) := fun z => t61 (c02 g (Int.negSucc 1) (Int.negSucc 1) z t53)
  have t64 : D (Int.negSucc 0) (Int.negSucc 2) := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 1) t54 z (cert17 g d0 d1) t63 (cert16 g d0 d1))
  have t67 : D 1 (Int.negSucc 1) := Classical.byContradiction (g.cover 0 (Int.negSucc 1) (cert16 g d0 d1) (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 6 18 (by decide) (by decide) z t31)) (c04 g (Int.negSucc 0) (Int.negSucc 2) t64 z)) (cert15 g d0 d1) t54)
  have t70 : D (Int.negSucc 3) (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) (Int.negSucc 1) (fun z => t61 (c23 g (Int.negSucc 1) (Int.negSucc 1) t53 z)) (fun z => (fun z => g.three false (Int.negSucc 1) 6 18 20 (by decide) (by decide) (by decide) z t30 t59) (c34 g (Int.negSucc 1) (Int.negSucc 2) z t64)) (fun z => (cert114 g d0 d1) (c12 g (Int.negSucc 2) 0 z t47)) z t63)
  have t73 : D (Int.negSucc 3) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 0 (fun z => (cert114 g d0 d1) (c23 g (Int.negSucc 2) 0 t47 z)) z t56 (fun z => (fun z => (cert135 g d0 d1) (fun z => (cert136 g d0 d1) z t27) z t67 (fun z => (cert108 g d0 d1) (g.two true 4 8 16 (by decide) (by decide) t59 z)) (fun z => t38 (c14 g 2 3 t27 z)) t44 (g.three true 3 8 10 20 (by decide) (by decide) (by decide) t30 t31) t25) (c12 g (Int.negSucc 4) 1 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 2 t46 t56 h2 z t28)))) t49)
  have t74 : W (Int.negSucc 2) (Int.negSucc 0) false := c34 g (Int.negSucc 2) (Int.negSucc 0) t73 t53
  have t75 : W (Int.negSucc 3) (Int.negSucc 0) false := c01 g (Int.negSucc 3) (Int.negSucc 0) t73 t70
  have t80 : ¬ D 2 (Int.negSucc 0) := fun z => (g.three true (Int.negSucc 0) 4 6 14 (by decide) (by decide) (by decide) t75 t74) (c14 g 1 (Int.negSucc 0) t67 z)
  have t84 : D 2 1 := Classical.byContradiction (fun z => g.cover 2 0 (cert124 g d0 d1) t80 z (cert20 g d0 d1) (fun z => (g.three true (Int.negSucc 0) 4 6 18 (by decide) (by decide) (by decide) t75 t74) (c02 g 3 (Int.negSucc 0) (Classical.byContradiction (g.cover 2 (Int.negSucc 0) t80 (fun z => (fun z => (cert122 g d0 d1) (g.two true (Int.negSucc 1) 4 14 (by decide) (by decide) (c02 g (Int.negSucc 3) (Int.negSucc 1) t70 t73) z)) (c04 g 1 (Int.negSucc 1) t67 z)) (cert124 g d0 d1) (cert18 g d0 d1))) z)))
  g.three true 1 12 14 16 (by decide) (by decide) (by decide) (Classical.byContradiction (cert1 g d0 d1)) (c34 g 1 1 d1 t84) (c02 g 2 1 t84 t27)

private theorem cert138 : D 1 4 → D 1 3 → False :=
  fun h0 h1 =>
  (cert22 g d0 d1) (g.two false 1 18 20 (by decide) (by decide) (c02 g 1 3 h1 h0) (c01 g 1 4 h0 h1))

private theorem cert139 : ¬ D (Int.negSucc 2) 3 → ¬ D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 3) 5 → ¬ D (Int.negSucc 2) 5 → D (Int.negSucc 3) 4 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  have t5 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => (cert137 g d0 d1) z h0 h1 (fun z => (cert130 g d0 d1) z h2 h3 h4 h5 h6) h3 h4 h5 h6)
  have t6 : W (Int.negSucc 1) 2 false := Classical.byContradiction (fun z => (cert50 g) z t5 h0 h1 h6)
  have t11 : D (Int.negSucc 1) 3 := Classical.byContradiction (g.cover (Int.negSucc 2) 3 h0 (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 6 8 (by decide) (by decide) z t6)) (c04 g (Int.negSucc 2) 2 z t5)) h6 h1)
  have t12 : W (Int.negSucc 1) 3 false := c01 g (Int.negSucc 1) 3 t11 t5
  have t14 : ¬ W (Int.negSucc 1) 4 false := g.three false (Int.negSucc 1) 16 18 20 (by decide) (by decide) (by decide) t6 t12
  have t16 : ¬ D (Int.negSucc 1) 5 := fun z => t14 (c12 g (Int.negSucc 1) 4 t11 z)
  have t19 : D (Int.negSucc 0) 5 := Classical.byContradiction (g.cover (Int.negSucc 1) 5 t16 h5 (fun z => (g.three false (Int.negSucc 1) 16 18 24 (by decide) (by decide) (by decide) t6 t12) (c03 g (Int.negSucc 1) 6 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 5 h3 h6 z h2 t16)))) h3)
  have t21 : ¬ D 0 4 := fun z => (cert13 g d0 d1) (c13 g 0 5 z t19)
  (cert138 g d0 d1) (Classical.byContradiction (g.cover 0 4 t21 (cert26 g d0 d1) (fun z => (cert13 g d0 d1) (c03 g 0 5 z t19)) (fun z => (cert125 g d0 d1) z h0 h1 t14 h6))) (Classical.byContradiction (g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) t21 (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 8 10 (by decide) (by decide) t6 z)) (c23 g (Int.negSucc 0) 2 z t5))))

private theorem cert140 : D (Int.negSucc 1) 2 → W (Int.negSucc 2) 4 false → D (Int.negSucc 2) 3 → False :=
  fun h0 h1 h2 =>
  g.separate false (Int.negSucc 2) (g.two false (Int.negSucc 2) 16 20 (by decide) (by decide) (c24 g (Int.negSucc 2) 2 h2 h0) h1) (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 18 (by decide) (c13 g (Int.negSucc 1) 3 h0 h2) z (cert21 g d0 d1)))

private theorem cert141 : ¬ D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 3) 5 → ¬ D (Int.negSucc 2) 5 → D (Int.negSucc 3) 4 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t12 : ¬ W (Int.negSucc 4) 4 false := fun z => (cert130 g d0 d1) z h1 h2 h3 h4 h5
  have t15 : D (Int.negSucc 2) 3 := Classical.byContradiction (fun z => (cert139 g d0 d1) z h0 h1 h2 h3 h4 h5)
  have t16 : W (Int.negSucc 3) 3 false := c24 g (Int.negSucc 3) 3 h3 t15
  have t17 : W (Int.negSucc 2) 4 false := c13 g (Int.negSucc 2) 4 t15 h3
  have t18 : ¬ D (Int.negSucc 1) 2 := fun z => (cert140 g d0 d1) z t17 t15
  have t20 : ¬ D (Int.negSucc 2) 2 := fun z => (cert131 g d0 d1) z t18 h0 (fun z => t12 (c04 g (Int.negSucc 4) 4 z h3)) (fun z => t12 (c14 g (Int.negSucc 4) 4 z h3))
  have t21 : W (Int.negSucc 1) 3 false := c34 g (Int.negSucc 1) 3 t15 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z t18 (cert23 g d0 d1)))
  have t25 : ¬ H false (Int.negSucc 2) := fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 18 (by decide) t21 z (cert21 g d0 d1)))
  have t26 : ¬ D (Int.negSucc 3) 2 := fun z => (fun z => g.three true 3 4 5 8 (by decide) (by decide) (by decide) t16 z t21) (c124 g (Int.negSucc 3) 3 z h3 t15)
  have t30 : D (Int.negSucc 1) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 2 t18 z (fun z => (fun z => g.three true 3 4 6 8 (by decide) (by decide) (by decide) t16 z t21) (c04 g (Int.negSucc 2) 3 t15 z)) t20 (cert27 g d0 d1))
  have t32 : W (Int.negSucc 0) 1 false := c34 g (Int.negSucc 0) 1 t30 d1
  have t33 : ¬ D (Int.negSucc 3) 1 := fun z => (fun z => t25 (g.two false (Int.negSucc 2) 14 20 (by decide) (by decide) z t17)) (c34 g (Int.negSucc 2) 1 z t30)
  have t34 : ¬ D (Int.negSucc 1) (Int.negSucc 0) := fun z => (cert115 g d0 d1) (c12 g (Int.negSucc 1) 0 z t30)
  (cert114 g d0 d1) (c13 g (Int.negSucc 2) 0 (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) (Int.negSucc 0) t34 (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 8 14 (by decide) (by decide) z t32)) (c03 g (Int.negSucc 0) (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) t34 (cert15 g d0 d1))) z)) (cert123 g d0 d1) z (cert17 g d0 d1))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 1 t33 z t26 (fun z => (fun z => g.three true 1 2 10 12 (by decide) (by decide) (by decide) z t32 (Classical.byContradiction (cert1 g d0 d1))) (c02 g (Int.negSucc 4) 1 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 2 t26 t33 h0 z t20)))) (fun z => (fun z => t25 (g.two false (Int.negSucc 2) 16 20 (by decide) (by decide) z t17)) (c12 g (Int.negSucc 2) 2 z t15)))))

private theorem cert142 : ¬ D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 1) 3 → ¬ D (Int.negSucc 3) 2 → ¬ D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 2) 3 → False :=
  fun h0 h1 h2 h3 h4 =>
  have t4 : D (Int.negSucc 1) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 2 h0 z h1 h3 (cert27 g d0 d1))
  g.three true 1 6 10 12 (by decide) (by decide) (by decide) (c04 g (Int.negSucc 2) 1 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 2 h3 z h4 h2 h0)) t4) (c34 g (Int.negSucc 0) 1 t4 d1) (Classical.byContradiction (cert1 g d0 d1))

private theorem cert143 : W (Int.negSucc 1) 3 false → D (Int.negSucc 0) 3 → ¬ D (Int.negSucc 3) 2 → ¬ D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 2) 3 → ¬ W 2 4 false → W (Int.negSucc 3) 3 false → D (Int.negSucc 3) 3 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 =>
  have t5 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 h1 z)
  have t6 : D 2 2 := Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t5 (cert23 g d0 d1))
  have t7 : ¬ D 3 2 := fun z => (cert136 g d0 d1) z t6
  have t9 : ¬ W 2 3 false := g.three true 3 4 8 16 (by decide) (by decide) (by decide) h6 h0
  have t14 : D 4 3 := Classical.byContradiction (fun z => (cert33 g d0 d1) (fun z => t9 (c01 g 2 3 z t6)) (fun z => t9 (c14 g 2 3 t6 z)) t7 z t5 h5)
  have t17 : W (Int.negSucc 0) 2 false := c23 g (Int.negSucc 0) 2 h1 (Classical.byContradiction (fun z => (cert142 g d0 d1) z (fun z => (fun z => g.three true 3 4 6 8 (by decide) (by decide) (by decide) h6 z h0) (c34 g (Int.negSucc 2) 3 h7 z)) h2 h3 h4))
  have t22 : ¬ D 3 1 := fun z => (fun z => (cert107 g d0 d1) (g.two true 2 10 18 (by decide) (by decide) t17 z)) (c13 g 3 2 z t6)
  g.cover 3 1 t22 (fun z => (cert134 g d0 d1) z (fun z => (g.three true 3 4 8 20 (by decide) (by decide) (by decide) h6 h0) (c01 g 4 3 t14 z)) t22) t7 (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 10 16 (by decide) (by decide) t17 z)) (c01 g 2 2 t6 z)) (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 10 20 (by decide) (by decide) t17 z)) (c12 g 4 2 z t14))

private theorem cert144 : D (Int.negSucc 0) 3 → D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 3) 2 → ¬ D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 2) 3 → ¬ W 2 4 false → W (Int.negSucc 3) 3 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  have t0 : ¬ W (Int.negSucc 1) 3 false := fun z => (cert143 g d0 d1) z h0 h2 h3 h4 h5 h6 h1
  (cert142 g d0 d1) (fun z => t0 (c14 g (Int.negSucc 1) 3 z h0)) (fun z => t0 (c04 g (Int.negSucc 1) 3 z h0)) h2 h3 h4

omit d0 d1 in
private theorem cert145 : D (Int.negSucc 0) 4 → ¬ H true 6 → ¬ W (Int.negSucc 0) 4 false → ¬ W (Int.negSucc 1) 4 false → ¬ D (Int.negSucc 3) 5 → ¬ D (Int.negSucc 2) 5 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 =>
  have t0 : ¬ D (Int.negSucc 1) 5 := fun z => h3 (c24 g (Int.negSucc 1) 4 z h0)
  have t2 : D (Int.negSucc 2) 6 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 5 h5 h7 z h4 t0)
  have t3 : D (Int.negSucc 1) 6 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 5 t0 h6 z h5 (fun z => h2 (c02 g (Int.negSucc 0) 4 h0 z)))
  h1 (g.two true 6 6 8 (by decide) (by decide) (c04 g (Int.negSucc 2) 6 t2 t3) (c03 g (Int.negSucc 1) 6 t3 t2))

private theorem cert146 : ¬ D (Int.negSucc 3) 5 → ¬ D (Int.negSucc 2) 5 → ¬ D (Int.negSucc 2) 4 → D (Int.negSucc 3) 4 → ¬ D (Int.negSucc 1) 4 → False :=
  fun h0 h1 h2 h3 h4 =>
  have t5 : D (Int.negSucc 3) 3 := Classical.byContradiction (fun z => (cert141 g d0 d1) z h0 h1 h3 h4 h2)
  have t6 : W (Int.negSucc 3) 3 false := c02 g (Int.negSucc 3) 3 t5 h3
  have t7 : W (Int.negSucc 3) 4 false := c01 g (Int.negSucc 3) 4 h3 t5
  have t13 : ¬ W (Int.negSucc 3) 2 false := fun z => g.three false (Int.negSucc 3) 16 18 20 (by decide) (by decide) (by decide) z t6 t7
  have t18 : ¬ D (Int.negSucc 0) 3 := fun z => (cert144 g d0 d1) z t5 (fun z => t13 (c02 g (Int.negSucc 3) 2 z t5)) (fun z => t13 (c24 g (Int.negSucc 3) 2 t5 z)) (fun z => (fun z => (cert108 g d0 d1) (g.two true 4 4 6 (by decide) (by decide) t7 z)) (c13 g (Int.negSucc 2) 4 z h3)) (fun z => (cert108 g d0 d1) (g.two true 4 4 16 (by decide) (by decide) t7 z)) t6
  have t21 : D (Int.negSucc 1) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 t18 (cert27 g d0 d1) (fun z => (cert145 g) z (g.separate true 5 (Classical.byContradiction (g.right true 4 4 (by decide) t7 (cert108 g d0 d1)))) (fun z => (cert108 g d0 d1) (g.two true 4 4 10 (by decide) (by decide) t7 z)) (fun z => (cert108 g d0 d1) (g.two true 4 4 8 (by decide) (by decide) t7 z)) h0 h1 h4 h2) z (cert26 g d0 d1))
  g.three true 3 4 6 8 (by decide) (by decide) (by decide) t6 (c34 g (Int.negSucc 2) 3 t5 t21) (c01 g (Int.negSucc 1) 3 t21 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) t18 z (cert23 g d0 d1))))

private theorem cert147 : ¬ D (Int.negSucc 0) 5 → ¬ W (Int.negSucc 1) 6 false → ¬ D (Int.negSucc 1) 5 → ¬ D (Int.negSucc 0) 3 → ¬ D (Int.negSucc 0) 4 → ¬ D (Int.negSucc 2) 5 → ¬ D (Int.negSucc 1) 4 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  g.cover (Int.negSucc 0) 5 h0 h4 (fun z => h1 (c04 g (Int.negSucc 1) 6 (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 5 h2 h6 z h5 h0)) z)) h2 (fun z => (cert12 g d0 d1) (c02 g 0 4 (Classical.byContradiction (g.cover (Int.negSucc 0) 4 h4 h3 h0 h6)) z))

private theorem cert148 : ¬ W (Int.negSucc 1) 6 false → ¬ D (Int.negSucc 1) 5 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 0) 3 → ¬ D (Int.negSucc 0) 4 → ¬ D (Int.negSucc 2) 5 → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t3 : D (Int.negSucc 0) 5 := Classical.byContradiction (fun z => (cert147 g d0 d1) z h0 h1 h3 h4 h5 h2)
  have t5 : ¬ D 0 4 := fun z => (cert13 g d0 d1) (c13 g 0 5 z t3)
  (cert138 g d0 d1) (Classical.byContradiction (g.cover 0 4 t5 (cert26 g d0 d1) (fun z => (cert13 g d0 d1) (c03 g 0 5 z t3)) h4)) (Classical.byContradiction (g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) t5 h3))

private theorem cert149 : ¬ D (Int.negSucc 2) 5 → D (Int.negSucc 3) 4 → ¬ D (Int.negSucc 2) 4 → ¬ D (Int.negSucc 1) 4 → False :=
  fun h0 h1 h2 h3 =>
  have t2 : D (Int.negSucc 3) 5 := Classical.byContradiction (fun z => (cert146 g d0 d1) z h0 h2 h1 h3)
  have t3 : W (Int.negSucc 3) 4 false := c02 g (Int.negSucc 3) 4 h1 t2
  have t8 : ¬ W (Int.negSucc 1) 4 false := fun z => (cert108 g d0 d1) (g.two true 4 4 8 (by decide) (by decide) t3 z)
  have t9 : ¬ D (Int.negSucc 3) 3 := fun z => (fun z => g.three false (Int.negSucc 3) 20 21 22 (by decide) (by decide) (by decide) t3 z (c01 g (Int.negSucc 3) 5 t2 h1)) (c012 g (Int.negSucc 3) 4 h1 z t2)
  have t10 : ¬ D (Int.negSucc 2) 3 := fun z => (fun z => (cert108 g d0 d1) (g.two true 4 4 6 (by decide) (by decide) t3 z)) (c13 g (Int.negSucc 2) 4 z h1)
  have t12 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => (cert137 g d0 d1) z t10 t9 (fun z => (cert108 g d0 d1) (g.two true 4 2 4 (by decide) (by decide) z t3)) h0 h1 h3 h2)
  have t13 : W (Int.negSucc 1) 2 false := Classical.byContradiction (fun z => (cert50 g) z t12 t10 t9 h2)
  have t18 : D (Int.negSucc 1) 3 := Classical.byContradiction (g.cover (Int.negSucc 2) 3 t10 (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 6 8 (by decide) (by decide) z t13)) (c04 g (Int.negSucc 2) 2 z t12)) h2 t9)
  (cert148 g d0 d1) (g.three false (Int.negSucc 1) 16 18 24 (by decide) (by decide) (by decide) t13 (c01 g (Int.negSucc 1) 3 t18 t12)) (fun z => t8 (c12 g (Int.negSucc 1) 4 t18 z)) h3 (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 8 10 (by decide) (by decide) t13 z)) (c23 g (Int.negSucc 0) 2 z t12)) (fun z => (cert125 g d0 d1) z t10 t9 t8 h2) h0

private theorem cert150 : ¬ D (Int.negSucc 0) 3 → D (Int.negSucc 3) 4 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 =>
  have t10 : D (Int.negSucc 2) 5 := Classical.byContradiction (fun z => (cert149 g d0 d1) z h1 h3 h2)
  have t11 : W (Int.negSucc 2) 4 false := c23 g (Int.negSucc 2) 4 t10 h1
  have t13 : ¬ D (Int.negSucc 2) 3 := fun z => (fun z => (cert108 g d0 d1) (g.two true 4 6 7 (by decide) (by decide) t11 z)) (c123 g (Int.negSucc 2) 4 z t10 h1)
  have t15 : ¬ D (Int.negSucc 3) 3 := fun z => (fun z => (cert108 g d0 d1) (g.two true 4 4 6 (by decide) (by decide) z t11)) (c01 g (Int.negSucc 3) 4 h1 z)
  have t17 : ¬ D (Int.negSucc 0) 4 := fun z => (cert125 g d0 d1) z t13 t15 (fun z => (cert108 g d0 d1) (g.two true 4 6 8 (by decide) (by decide) t11 z)) h3
  have t18 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) h0 z (cert23 g d0 d1))
  have t20 : W (Int.negSucc 1) 2 false := Classical.byContradiction (fun z => (cert50 g) z t18 t13 t15 h3)
  have t25 : D 0 4 := Classical.byContradiction (g.cover (Int.negSucc 0) 4 t17 h0 (fun z => (g.three false (Int.negSucc 1) 16 18 22 (by decide) (by decide) (by decide) t20 (c01 g (Int.negSucc 1) 3 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 h0 (cert27 g d0 d1) t17 z (cert26 g d0 d1))) t18)) (c34 g (Int.negSucc 1) 5 t10 z)) h2)
  have t26 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c24 g 0 3 t25 z)
  (fun z => (cert107 g d0 d1) (g.two true 2 8 16 (by decide) (by decide) t20 z)) (c02 g 2 2 (Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t26 (cert23 g d0 d1))) (Classical.byContradiction (g.cover 1 3 t26 (cert28 g d0 d1) (fun z => (cert12 g d0 d1) (c04 g 0 4 t25 z)) (cert26 g d0 d1))))

private theorem cert151 : D (Int.negSucc 1) 3 → ¬ D (Int.negSucc 0) 5 → D (Int.negSucc 0) 3 → ¬ D (Int.negSucc 0) 4 → ¬ W 1 4 false → ¬ W (Int.negSucc 1) 4 false → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t7 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 h2 z)
  have t11 : W (Int.negSucc 0) 3 false := c03 g (Int.negSucc 0) 3 h2 h0
  have t16 : D 1 4 := Classical.byContradiction (fun z => g.cover 1 3 t7 (cert28 g d0 d1) z (cert26 g d0 d1) (fun z => (g.three true 3 8 10 16 (by decide) (by decide) (by decide) (c04 g (Int.negSucc 1) 3 h0 h2) t11) (c01 g 2 3 z (Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t7 (cert23 g d0 d1))))))
  have t17 : ¬ D 0 5 := fun z => (cert12 g d0 d1) (c24 g 0 4 z t16)
  (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 18 24 (by decide) (by decide) t11 z)) (c04 g (Int.negSucc 0) 6 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 5 h1 h3 z (fun z => h5 (c12 g (Int.negSucc 1) 4 h0 z)) t17)) (Classical.byContradiction (fun z => g.cover 0 5 t17 (fun z => (cert11 g d0 d1) (c23 g 0 3 z h2)) z h1 (fun z => h4 (c02 g 1 4 t16 z)))))

private theorem cert152 : D (Int.negSucc 3) 4 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 =>
  have t5 : D (Int.negSucc 2) 5 := Classical.byContradiction (fun z => (cert149 g d0 d1) z h0 h2 h1)
  have t6 : W (Int.negSucc 2) 4 false := c23 g (Int.negSucc 2) 4 t5 h0
  have t7 : ¬ W (Int.negSucc 4) 4 false := fun z => (cert108 g d0 d1) (g.two true 4 2 6 (by decide) (by decide) z t6)
  have t10 : ¬ W (Int.negSucc 1) 4 false := fun z => (cert108 g d0 d1) (g.two true 4 6 8 (by decide) (by decide) t6 z)
  have t15 : ¬ D (Int.negSucc 3) 3 := fun z => (fun z => (cert108 g d0 d1) (g.two true 4 4 6 (by decide) (by decide) z t6)) (c01 g (Int.negSucc 3) 4 h0 z)
  have t16 : ¬ D (Int.negSucc 2) 3 := fun z => (fun z => (cert108 g d0 d1) (g.two true 4 6 7 (by decide) (by decide) t6 z)) (c123 g (Int.negSucc 2) 4 z t5 h0)
  have t18 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => (cert150 g d0 d1) z h0 h1 h2)
  have t22 : ¬ D (Int.negSucc 1) 3 := fun z => (cert151 g d0 d1) z (fun z => (fun z => (cert108 g d0 d1) (g.two true 4 6 10 (by decide) (by decide) t6 z)) (c12 g (Int.negSucc 0) 4 t18 z)) t18 (fun z => (cert125 g d0 d1) z t16 t15 t10 h2) (fun z => (cert108 g d0 d1) (g.two true 4 6 14 (by decide) (by decide) t6 z)) t10
  (cert131 g d0 d1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 3 t16 z h2 t15 t22)) (fun z => (cert51 g d0 d1) t22 z t16 t15 h2 (Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) (fun z => (cert11 g d0 d1) (c34 g 0 3 t18 z)) (cert23 g d0 d1)))) t15 (fun z => t7 (c04 g (Int.negSucc 4) 4 z h0)) (fun z => t7 (c14 g (Int.negSucc 4) 4 z h0))

private theorem cert153 : ¬ D (Int.negSucc 2) 3 → ¬ D (Int.negSucc 3) 3 → D (Int.negSucc 1) 5 → ¬ D (Int.negSucc 1) 3 → D 2 2 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  have t5 : D (Int.negSucc 2) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 3 h0 z h6 h1 h3)
  (cert128 g) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 1 (fun z => (cert129 g d0 d1) z t5) (cert123 g d0 d1) (fun z => (cert51 g d0 d1) h3 z h0 h1 h6 h4) z (cert24 g d0 d1))) (fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 22 (by decide) (c03 g (Int.negSucc 1) 5 h2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 4 h6 h0 z (fun z => (cert152 g d0 d1) z h5 h6) h5))) z (cert21 g d0 d1)))) t5

private theorem cert154 : D (Int.negSucc 1) 1 → D (Int.negSucc 2) 3 → D (Int.negSucc 1) 5 → D (Int.negSucc 0) 3 → False :=
  fun h0 h1 h2 h3 =>
  have t6 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t24 : W (Int.negSucc 1) 3 false := c34 g (Int.negSucc 1) 3 h1 h3
  have t26 : D 2 2 := Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) (fun z => (cert11 g d0 d1) (c34 g 0 3 h3 z)) (cert23 g d0 d1))
  have t27 : ¬ D 3 2 := fun z => (cert136 g d0 d1) z t26
  have t30 : W (Int.negSucc 0) 1 false := c34 g (Int.negSucc 0) 1 h0 d1
  have t31 : ¬ D (Int.negSucc 1) (Int.negSucc 0) := fun z => (cert115 g d0 d1) (c12 g (Int.negSucc 1) 0 z h0)
  have t35 : ¬ W (Int.negSucc 2) 1 false := fun z => g.three true 1 6 10 12 (by decide) (by decide) (by decide) z t30 t6
  have t39 : ¬ W 5 1 false := g.three true 1 10 12 22 (by decide) (by decide) (by decide) t30 t6
  have t41 : D (Int.negSucc 0) (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) t31 (cert15 g d0 d1))
  have t44 : ¬ D (Int.negSucc 3) 1 := fun z => t35 (c34 g (Int.negSucc 2) 1 z h0)
  have t45 : ¬ D 2 1 := fun z => (g.three true 1 10 12 14 (by decide) (by decide) (by decide) t30 t6) (c34 g 1 1 d1 z)
  have t46 : ¬ D 3 1 := fun z => (g.three true 1 10 12 16 (by decide) (by decide) (by decide) t30 t6) (c24 g 2 1 t26 z)
  have t50 : D 2 (Int.negSucc 0) := Classical.byContradiction (g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) t41 z)) (cert20 g d0 d1) (cert15 g d0 d1))
  have t51 : D (Int.negSucc 2) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) (Int.negSucc 0) t31 (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 8 14 (by decide) (by decide) z t30)) (c03 g (Int.negSucc 0) (Int.negSucc 1) t41 z)) (cert123 g d0 d1) z (cert17 g d0 d1))
  have t52 : ¬ D 3 0 := fun z => (cert118 g d0 d1) (c14 g 2 0 t50 z)
  have t54 : ¬ D (Int.negSucc 3) 0 := fun z => (cert114 g d0 d1) (c13 g (Int.negSucc 2) 0 t51 z)
  have t55 : D 4 1 := Classical.byContradiction (g.cover 3 1 t46 t52 t27 t45)
  have t56 : ¬ D 4 0 := (cert71 g d0 d1) t55
  have t57 : ¬ D 5 1 := fun z => t39 (c03 g 5 1 z t55)
  have t61 : D 3 (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover 3 0 t52 z t46 (cert124 g d0 d1) t56)
  have t62 : W 2 (Int.negSucc 0) false := c04 g 2 (Int.negSucc 0) t50 t61
  have t63 : W 3 (Int.negSucc 0) false := c03 g 3 (Int.negSucc 0) t61 t50
  have t67 : ¬ H false 3 := g.separate false 2 (Classical.byContradiction (fun z => g.left false 2 10 (by decide) t62 z (cert22 g d0 d1)))
  have t70 : ¬ W 3 2 false := fun z => t67 (g.two false 3 10 16 (by decide) (by decide) t63 z)
  have t71 : ¬ W 3 5 false := fun z => t67 (g.two false 3 10 22 (by decide) (by decide) t63 z)
  have t75 : ¬ D 3 3 := fun z => t70 (c23 g 3 2 z t26)
  have t78 : D (Int.negSucc 3) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 1 t44 t54 z (fun z => (cert112 g d0 d1) (c02 g (Int.negSucc 4) 0 (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 0 t54 (fun z => (fun z => g.three true (Int.negSucc 0) 4 16 18 (by decide) (by decide) (by decide) z t62 t63) (c04 g (Int.negSucc 3) (Int.negSucc 0) z t51)) t44 z (fun z => (cert115 g d0 d1) (c23 g (Int.negSucc 1) 0 h0 z)))) z)) (fun z => t35 (c04 g (Int.negSucc 2) 1 z h0)))
  have t79 : D 5 3 := Classical.byContradiction (fun z => g.cover 5 2 (fun z => t39 (c23 g 5 1 z t55)) t57 z (fun z => (g.three true 1 10 12 20 (by decide) (by decide) (by decide) t30 t6) (c02 g 4 1 t55 z)) (fun z => (g.three true 1 10 12 24 (by decide) (by decide) (by decide) t30 t6) (c12 g 6 1 (Classical.byContradiction (g.cover 5 0 (fun z => t39 (c13 g 5 1 z t55)) (fun z => (g.three true (Int.negSucc 0) 16 18 20 (by decide) (by decide) (by decide) t62 t63) (c34 g 4 (Int.negSucc 0) t61 z)) t57 t56)) z)))
  have t80 : W (Int.negSucc 2) 2 false := c23 g (Int.negSucc 2) 2 h1 t78
  have t81 : W (Int.negSucc 3) 3 false := c14 g (Int.negSucc 3) 3 t78 h1
  have t84 : ¬ W 2 3 false := g.three true 3 4 8 16 (by decide) (by decide) (by decide) t81 t24
  have t86 : ¬ D 4 3 := fun z => (fun z => (cert107 g d0 d1) (g.two true 2 6 20 (by decide) (by decide) t80 z)) (c12 g 4 2 t55 z)
  have t89 : W 2 4 false := Classical.byContradiction ((cert29 g d0 d1) t26 t86 (fun z => (cert107 g d0 d1) (g.two true 2 6 14 (by decide) (by decide) t80 z)) t75 t84 t70)
  have t90 : D 3 4 := Classical.byContradiction (fun z => g.cover 3 3 t75 t27 z (fun z => (cert34 g) z t27 t50 t46 t26 (cert124 g d0 d1) t45 (cert120 g d0 d1)) t86)
  have t93 : ¬ D 3 5 := fun z => t71 (c01 g 3 5 z t90)
  (fun z => t67 (g.two false 3 10 24 (by decide) (by decide) t63 z)) (c34 g 3 6 (Classical.byContradiction (fun z => g.cover 2 5 (fun z => t71 (c13 g 3 5 t90 z)) (fun z => t84 (c12 g 2 3 t26 z)) z (fun z => (fun z => (cert108 g d0 d1) (g.two true 4 14 16 (by decide) (by decide) z t89)) (c02 g 1 4 (Classical.byContradiction (g.cover 0 4 (fun z => (cert11 g d0 d1) (c23 g 0 3 z h3)) (cert26 g d0 d1) (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 14 22 (by decide) (by decide) t30 z)) (c34 g (Int.negSucc 0) 5 h2 z)) (fun z => (cert57 g d0 d1) z h3))) z)) t93)) (Classical.byContradiction (fun z => g.cover 4 5 (fun z => t71 (c14 g 3 5 t90 z)) (fun z => (g.three true 3 4 8 20 (by decide) (by decide) (by decide) t81 t24) (c24 g 4 3 z t79)) z t93 (fun z => (fun z => (cert108 g d0 d1) (g.two true 4 16 22 (by decide) (by decide) t89 z)) (c12 g 5 4 t79 z)))))

private theorem cert155 : ¬ D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 1) 1 → ¬ H false (Int.negSucc 2) → ¬ D (Int.negSucc 1) 3 → False :=
  fun h0 h1 h2 h3 =>
  (cert128 g) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 1 h1 (cert123 g d0 d1) h0 z (cert24 g d0 d1))) h2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 2 h0 h1 h3 z (cert27 g d0 d1)))

private theorem cert156 : D (Int.negSucc 2) 3 → D (Int.negSucc 1) 5 → ¬ D (Int.negSucc 1) 3 → D (Int.negSucc 0) 3 → False :=
  fun h0 h1 h2 h3 =>
  have t6 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => (cert155 g d0 d1) z (fun z => (cert154 g d0 d1) z h0 h1 h3) (fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 18 (by decide) (c34 g (Int.negSucc 1) 3 h0 h3) z (cert21 g d0 d1)))) h2)
  (cert107 g d0 d1) (g.two true 2 6 10 (by decide) (by decide) (c24 g (Int.negSucc 2) 2 h0 t6) (c23 g (Int.negSucc 0) 2 h3 t6))

private theorem cert157 : D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 2) 2 → ¬ W (Int.negSucc 2) 2 false → W (Int.negSucc 1) 5 false → D (Int.negSucc 3) 3 → D (Int.negSucc 0) 3 → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t9 : W (Int.negSucc 0) 2 false := c23 g (Int.negSucc 0) 2 h5 h0
  have t17 : D (Int.negSucc 2) 0 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 (fun z => h2 (c14 g (Int.negSucc 2) 2 z h0)) z h1 (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 4 10 (by decide) (by decide) z t9)) (c12 g (Int.negSucc 3) 2 z h4)) (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 14 16 (by decide) (by decide) z t9)) (c34 g (Int.negSucc 0) 1 z d1)))
  have t19 : ¬ D (Int.negSucc 1) (Int.negSucc 0) := fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 z t17)
  (fun z => g.three false (Int.negSucc 1) 8 18 22 (by decide) (by decide) (by decide) z (c14 g (Int.negSucc 1) 3 h0 h5) h3) (c04 g (Int.negSucc 1) (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) (Int.negSucc 0) t19 z (cert123 g d0 d1) (fun z => (cert114 g d0 d1) (c01 g (Int.negSucc 2) 0 t17 z)) (cert17 g d0 d1))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) t19 (cert15 g d0 d1))))

private theorem cert158 : ¬ D (Int.negSucc 1) 3 → D (Int.negSucc 0) 3 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 =>
  have t7 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t19 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 h1 z)
  have t20 : D 2 2 := Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t19 (cert23 g d0 d1))
  have t21 : ¬ D 3 2 := fun z => (cert136 g d0 d1) z t20
  have t22 : ¬ D (Int.negSucc 0) 4 := fun z => (cert57 g d0 d1) z h1
  have t25 : D (Int.negSucc 1) 5 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 4 h2 h0 z h3 t22)
  have t26 : ¬ D (Int.negSucc 2) 3 := fun z => (cert156 g d0 d1) z t25 h0 h1
  have t27 : D (Int.negSucc 2) 5 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 4 h3 t26 z (fun z => (cert152 g d0 d1) z h2 h3) h2)
  have t28 : D (Int.negSucc 3) 3 := Classical.byContradiction (fun z => (cert153 g d0 d1) t26 z t25 h0 t20 h2 h3)
  have t29 : W (Int.negSucc 2) 5 false := c04 g (Int.negSucc 2) 5 t27 t25
  have t30 : W (Int.negSucc 1) 5 false := c03 g (Int.negSucc 1) 5 t25 t27
  have t31 : ¬ W 1 5 false := g.three true 5 6 8 14 (by decide) (by decide) (by decide) t29 t30
  have t32 : ¬ W 3 5 false := g.three true 5 6 8 18 (by decide) (by decide) (by decide) t29 t30
  have t36 : ¬ H false (Int.negSucc 2) := fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 22 (by decide) t30 z (cert21 g d0 d1)))
  have t37 : D 1 4 := Classical.byContradiction (g.cover 0 4 (fun z => (cert11 g d0 d1) (c23 g 0 3 z h1)) (cert26 g d0 d1) (fun z => (g.three true 5 6 8 10 (by decide) (by decide) (by decide) t29 t30) (c34 g (Int.negSucc 0) 5 t25 z)) t22)
  have t42 : ¬ D (Int.negSucc 2) 2 := fun z => (fun z => t36 (g.two false (Int.negSucc 2) 18 22 (by decide) (by decide) z t29)) (c13 g (Int.negSucc 2) 3 z t28)
  have t43 : ¬ D (Int.negSucc 1) 2 := fun z => (cert157 g d0 d1) z t42 (fun z => t36 (g.two false (Int.negSucc 2) 16 22 (by decide) (by decide) z t29)) t30 t28 h1
  have t44 : D (Int.negSucc 1) 1 := Classical.byContradiction (fun z => (cert155 g d0 d1) t43 z t36 h0)
  have t46 : W (Int.negSucc 0) 1 false := c34 g (Int.negSucc 0) 1 t44 d1
  have t48 : W (Int.negSucc 3) 2 false := c02 g (Int.negSucc 3) 2 (Classical.byContradiction (fun z => (cert142 g d0 d1) t43 h0 z t42 t26)) t28
  have t53 : ¬ W 3 2 false := fun z => (cert107 g d0 d1) (g.two true 2 4 18 (by decide) (by decide) t48 z)
  have t56 : ¬ D 3 1 := fun z => (g.three true 1 10 12 16 (by decide) (by decide) (by decide) t46 t7) (c24 g 2 1 t20 z)
  have t58 : ¬ D 2 3 := fun z => (fun z => (cert107 g d0 d1) (g.two true 2 4 16 (by decide) (by decide) t48 z)) (c02 g 2 2 t20 z)
  have t59 : ¬ D 3 3 := fun z => t53 (c23 g 3 2 z t20)
  have t60 : ¬ D 4 2 := fun z => t53 (c34 g 3 2 t20 z)
  have t62 : ¬ D 3 0 := fun z => (cert134 g d0 d1) z t60 t56
  have t63 : D 4 1 := Classical.byContradiction (g.cover 3 1 t56 t62 t21 (fun z => (g.three true 1 10 12 14 (by decide) (by decide) (by decide) t46 t7) (c34 g 1 1 d1 z)))
  have t65 : ¬ D 4 3 := fun z => (fun z => (cert107 g d0 d1) (g.two true 2 4 20 (by decide) (by decide) t48 z)) (c12 g 4 2 t63 z)
  have t67 : D 3 4 := Classical.byContradiction (fun z => g.cover 3 3 t59 t21 z t58 t65)
  have t68 : W 2 4 false := Classical.byContradiction ((cert33 g d0 d1) t58 t59 t21 t65 t19)
  have t70 : ¬ D 3 5 := fun z => t32 (c01 g 3 5 z t67)
  have t78 : ¬ D 4 4 := fun z => (fun z => (cert108 g d0 d1) (g.two true 4 16 18 (by decide) (by decide) t68 z)) (c04 g 3 4 t67 z)
  g.cover 4 5 (fun z => t32 (c14 g 3 5 t67 z)) t78 (fun z => (fun z => (g.separate false 2 (Classical.byContradiction (fun z => g.left false 2 20 (by decide) t68 z (cert22 g d0 d1)))) (g.two false 3 10 24 (by decide) (by decide) (c03 g 3 (Int.negSucc 0) (Classical.byContradiction (fun z => g.cover 3 0 t62 z t56 (cert124 g d0 d1) ((cert71 g d0 d1) t63))) (Classical.byContradiction (g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) (fun z => (cert115 g d0 d1) (c12 g (Int.negSucc 1) 0 z t44)) (cert15 g d0 d1))) z)) (cert20 g d0 d1) (cert15 g d0 d1)))) z)) (c34 g 3 6 (Classical.byContradiction (fun z => g.cover 2 5 (fun z => t31 (c14 g 1 5 t37 z)) (fun z => (fun z => (cert108 g d0 d1) (g.two true 4 14 16 (by decide) (by decide) z t68)) (c04 g 1 4 t37 z)) z (fun z => t31 (c01 g 1 5 z t37)) t70)) z)) t70 (fun z => (fun z => (cert108 g d0 d1) (g.two true 4 16 22 (by decide) (by decide) t68 z)) (c12 g 5 4 (Classical.byContradiction (g.cover 4 3 t65 t60 t78 t59)) z))

omit d0 d1 in
private theorem cert159 : D (Int.negSucc 1) 5 → D (Int.negSucc 2) 5 → W (Int.negSucc 1) 3 false → D (Int.negSucc 1) 3 → False :=
  fun h0 h1 h2 h3 =>
  g.three false (Int.negSucc 1) 18 20 22 (by decide) (by decide) (by decide) h2 (c12 g (Int.negSucc 1) 4 h3 h0) (c03 g (Int.negSucc 1) 5 h0 h1)

private theorem cert160 : D 1 5 → D 1 4 → False :=
  fun h0 h1 =>
  (cert22 g d0 d1) (g.two false 1 20 22 (by decide) (by decide) (c02 g 1 4 h1 h0) (c01 g 1 5 h0 h1))

private theorem cert161 : D (Int.negSucc 0) 3 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 =>
  have t9 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 h0 z)
  have t12 : D (Int.negSucc 1) 3 := Classical.byContradiction (fun z => (cert158 g d0 d1) z h0 h1 h2)
  have t13 : W (Int.negSucc 1) 3 false := c04 g (Int.negSucc 1) 3 t12 h0
  have t14 : W (Int.negSucc 0) 3 false := c03 g (Int.negSucc 0) 3 h0 t12
  have t19 : ¬ D (Int.negSucc 0) 5 := fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 18 20 (by decide) (by decide) t14 z)) (c12 g (Int.negSucc 0) 4 h0 z)
  have t22 : D 1 4 := Classical.byContradiction (fun z => g.cover 1 3 t9 (cert28 g d0 d1) z (cert26 g d0 d1) (fun z => (g.three true 3 8 10 16 (by decide) (by decide) (by decide) t13 t14) (c01 g 2 3 z (Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t9 (cert23 g d0 d1))))))
  have t24 : ¬ D 0 5 := fun z => (cert12 g d0 d1) (c24 g 0 4 z t22)
  (cert160 g d0 d1) (Classical.byContradiction (g.cover 0 5 t24 (fun z => (cert11 g d0 d1) (c23 g 0 3 z h0)) (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 18 24 (by decide) (by decide) t14 z)) (c04 g (Int.negSucc 0) 6 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 5 t19 (fun z => (cert57 g d0 d1) z h0) z (fun z => (cert159 g) z (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 4 h2 (fun z => (fun z => g.three true 3 6 8 10 (by decide) (by decide) (by decide) z t13 t14) (c04 g (Int.negSucc 2) 3 z t12)) z (fun z => (cert152 g d0 d1) z h1 h2) h1)) t13 t12) t24)) z)) t19)) t22

private theorem cert162 : D 1 4 → ¬ D (Int.negSucc 0) 3 → False :=
  fun h0 h1 =>
  g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) (fun z => (cert12 g d0 d1) (c04 g 0 4 z h0)) h1 ((cert138 g d0 d1) h0)

private theorem cert163 : D (Int.negSucc 1) 3 → ¬ D 0 4 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 =>
  have t4 : ¬ D (Int.negSucc 0) 3 := fun z => (cert161 g d0 d1) z h2 h3
  have t5 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) t4 z (cert23 g d0 d1))
  have t7 : W (Int.negSucc 1) 3 false := c01 g (Int.negSucc 1) 3 h0 t5
  have t8 : W (Int.negSucc 1) 2 false := c02 g (Int.negSucc 1) 2 t5 h0
  (g.three false (Int.negSucc 1) 16 18 22 (by decide) (by decide) (by decide) t8 t7) (c34 g (Int.negSucc 1) 5 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 4 h3 (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 6 8 (by decide) (by decide) z t8)) (c24 g (Int.negSucc 2) 2 z t5)) z (fun z => (cert152 g d0 d1) z h2 h3) h2)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 4 (fun z => (g.three false (Int.negSucc 1) 16 18 20 (by decide) (by decide) (by decide) t8 t7) (c14 g (Int.negSucc 1) 4 h0 z)) t4 z h2 h1)))

private theorem cert164 : D (Int.negSucc 0) 5 → D (Int.negSucc 0) 4 → False :=
  fun h0 h1 =>
  (cert21 g d0 d1) (g.two false (Int.negSucc 0) 20 22 (by decide) (by decide) (c02 g (Int.negSucc 0) 4 h1 h0) (c01 g (Int.negSucc 0) 5 h0 h1))

private theorem cert165 : D (Int.negSucc 2) 0 → ¬ W (Int.negSucc 1) (Int.negSucc 1) false → False :=
  fun h0 h1 =>
  have t7 : ¬ D (Int.negSucc 1) (Int.negSucc 0) := fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 z h0)
  h1 (c04 g (Int.negSucc 1) (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) (Int.negSucc 0) t7 z (cert123 g d0 d1) (fun z => (cert114 g d0 d1) (c01 g (Int.negSucc 2) 0 h0 z)) (cert17 g d0 d1))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) t7 (cert15 g d0 d1))))

private theorem cert166 : D 3 2 → ¬ D 2 2 → ¬ W 3 2 false → ¬ W 2 2 false → False :=
  fun h0 h1 h2 h3 =>
  g.cover 2 1 (fun z => h3 (c14 g 2 2 z h0)) (cert124 g d0 d1) h1 (cert25 g d0 d1) (fun z => h2 (c01 g 3 2 h0 z))

private theorem cert167 : W 3 2 false → ¬ D (Int.negSucc 2) 0 → ¬ D (Int.negSucc 2) 2 → D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 1) 1 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  g.cover (Int.negSucc 2) 1 (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 6 18 (by decide) (by decide) z h0)) (c14 g (Int.negSucc 2) 2 z h5)) h1 h2 (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 4 18 (by decide) (by decide) z h0)) (c12 g (Int.negSucc 3) 2 z h3)) h4

private theorem cert168 : D (Int.negSucc 2) 1 → ¬ D 2 2 → ¬ W 3 2 false → ¬ D 2 3 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 h4 =>
  g.cover 2 2 h1 (fun z => (g.three true 1 8 12 14 (by decide) (by decide) (by decide) (c23 g (Int.negSucc 1) 1 h4 h0) (Classical.byContradiction (cert1 g d0 d1))) (c34 g 1 1 d1 z)) h3 (cert28 g d0 d1) (fun z => (cert166 g d0 d1) z h1 h2 (fun z => (cert107 g d0 d1) (g.two true 2 6 16 (by decide) (by decide) (c14 g (Int.negSucc 2) 2 h0 h4) z)))

private theorem cert169 : ¬ D 2 2 → D (Int.negSucc 5) 2 → ¬ D (Int.negSucc 4) 1 → D (Int.negSucc 1) (Int.negSucc 0) → ¬ D (Int.negSucc 2) 2 → D (Int.negSucc 3) 3 → ¬ D 2 3 → ¬ D (Int.negSucc 1) 1 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
  have t7 : ¬ D (Int.negSucc 2) 0 := fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 h3 z)
  have t8 : ¬ W 3 2 false := fun z => (cert167 g d0 d1) z t7 h4 h5 h7 h8
  have t9 : ¬ D (Int.negSucc 2) 1 := fun z => (cert168 g d0 d1) z h0 t8 h6 h8
  have t10 : D (Int.negSucc 3) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 t9 t7 h4 z h7)
  have t11 : ¬ D (Int.negSucc 3) 0 := fun z => (cert113 g d0 d1) (c02 g (Int.negSucc 3) 0 z t10)
  have t14 : D (Int.negSucc 2) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 0 t7 z t9 t11 (cert123 g d0 d1))
  (fun z => g.three true 1 0 12 14 (by decide) (by decide) (by decide) z (Classical.byContradiction (cert1 g d0 d1)) (c34 g 1 1 d1 (Classical.byContradiction (fun z => g.cover 2 2 h0 z h6 (cert28 g d0 d1) (fun z => (cert166 g d0 d1) z h0 t8 (fun z => (cert107 g d0 d1) (g.two true 2 4 16 (by decide) (by decide) (c12 g (Int.negSucc 3) 2 t10 h5) z))))))) (c12 g (Int.negSucc 5) 1 (Classical.byContradiction (fun z => g.cover (Int.negSucc 4) 0 (fun z => (cert113 g d0 d1) (c23 g (Int.negSucc 3) 0 t10 z)) (fun z => (fun z => g.three true (Int.negSucc 0) 4 6 8 (by decide) (by decide) (by decide) z (c04 g (Int.negSucc 2) (Int.negSucc 0) t14 h3) (c03 g (Int.negSucc 1) (Int.negSucc 0) h3 t14)) (c34 g (Int.negSucc 3) (Int.negSucc 0) z t14)) h2 z t11)) h1)

private theorem cert170 : D 2 2 → ¬ W 3 2 false → ¬ D 3 4 → ¬ D 2 3 → D 1 3 → False :=
  fun h0 h1 h2 h3 h4 =>
  have t3 : ¬ D 3 1 := fun z => h1 (c13 g 3 2 z h0)
  have t6 : W 1 2 false := c24 g 1 2 h4 h0
  have t7 : ¬ D 3 2 := fun z => (cert136 g d0 d1) z h0
  g.cover 3 1 t3 (fun z => (cert134 g d0 d1) z (fun z => h1 (c34 g 3 2 h0 z)) t3) t7 (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 14 16 (by decide) (by decide) z t6)) (c34 g 1 1 d1 z)) (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 14 20 (by decide) (by decide) t6 z)) (c12 g 4 2 z (Classical.byContradiction (g.cover 3 3 (fun z => h1 (c23 g 3 2 z h0)) t7 h2 h3))))

private theorem cert171 : D (Int.negSucc 1) (Int.negSucc 0) → ¬ D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 4) 3 → D (Int.negSucc 3) 3 → ¬ D 3 4 → ¬ D 2 3 → ¬ D (Int.negSucc 1) 1 → D 1 3 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
  have t5 : ¬ D (Int.negSucc 2) 0 := fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 h0 z)
  have t6 : ¬ W 3 2 false := fun z => (cert167 g d0 d1) z t5 h1 h3 h6 h8
  have t7 : ¬ D 2 2 := fun z => (cert170 g d0 d1) z t6 h4 h5 h7
  have t9 : D (Int.negSucc 3) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 (fun z => (cert168 g d0 d1) z t7 t6 h5 h8) t5 h1 z h6)
  have t10 : W (Int.negSucc 3) 2 false := c12 g (Int.negSucc 3) 2 t9 h3
  have t11 : ¬ W (Int.negSucc 3) 2 true := fun z => (cert107 g d0 d1) (g.two true 2 4 5 (by decide) (by decide) t10 z)
  have t18 : ¬ D (Int.negSucc 4) 1 := fun z => (fun z => g.three true 1 2 12 14 (by decide) (by decide) (by decide) z (Classical.byContradiction (cert1 g d0 d1)) (c34 g 1 1 d1 (Classical.byContradiction (fun z => g.cover 2 2 t7 z h5 (cert28 g d0 d1) (fun z => (cert166 g d0 d1) z t7 t6 (fun z => (cert107 g d0 d1) (g.two true 2 4 16 (by decide) (by decide) t10 z))))))) (c04 g (Int.negSucc 4) 1 z t9)
  t11 (c012 g (Int.negSucc 3) 2 (Classical.byContradiction (g.cover (Int.negSucc 4) 2 (fun z => t11 (c123 g (Int.negSucc 3) 2 t9 h3 z)) t18 h2 (fun z => (cert169 g d0 d1) t7 z t18 h0 h1 h3 h5 h6 h8))) t9 h3)

private theorem cert172 : D (Int.negSucc 2) 2 → D (Int.negSucc 3) 3 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 =>
  (cert107 g d0 d1) (g.two true 2 4 6 (by decide) (by decide) (c24 g (Int.negSucc 3) 2 h1 h0) (c04 g (Int.negSucc 2) 2 h0 h2))

private theorem cert173 : ¬ D 3 4 → D (Int.negSucc 1) (Int.negSucc 0) → ¬ D 2 3 → ¬ D (Int.negSucc 1) 1 → D (Int.negSucc 3) 3 → D 1 3 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  have t5 : ¬ D (Int.negSucc 2) 2 := fun z => (cert172 g d0 d1) z h4 h6
  have t6 : ¬ D (Int.negSucc 2) 0 := fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 h1 z)
  have t7 : ¬ W 3 2 false := fun z => (cert167 g d0 d1) z t6 t5 h4 h3 h6
  have t8 : D (Int.negSucc 4) 3 := Classical.byContradiction (fun z => (cert171 g d0 d1) h1 t5 z h4 h0 h2 h3 h5 h6)
  have t9 : ¬ D 2 2 := fun z => (cert170 g d0 d1) z t7 h0 h2 h5
  have t10 : W (Int.negSucc 4) 3 false := c04 g (Int.negSucc 4) 3 t8 h4
  have t11 : W (Int.negSucc 3) 3 false := c03 g (Int.negSucc 3) 3 h4 t8
  have t16 : ¬ D 3 3 := fun z => (g.three true 3 2 4 16 (by decide) (by decide) (by decide) t10 t11) (c34 g 2 3 h5 z)
  have t19 : ¬ D 3 2 := fun z => (cert166 g d0 d1) z t9 t7 (fun z => (cert107 g d0 d1) (g.two true 2 4 16 (by decide) (by decide) (c12 g (Int.negSucc 3) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 (fun z => (cert168 g d0 d1) z t9 t7 h2 h6) t6 t5 z h3)) h4) z))
  have t20 : D 2 1 := Classical.byContradiction (fun z => g.cover 2 2 t9 z h2 (cert28 g d0 d1) t19)
  (g.three true 1 12 14 16 (by decide) (by decide) (by decide) (Classical.byContradiction (cert1 g d0 d1)) (c34 g 1 1 d1 t20)) (c04 g 2 1 t20 (Classical.byContradiction (fun z => g.cover 3 2 t19 z t16 t9 (fun z => (g.three true 3 2 4 20 (by decide) (by decide) (by decide) t10 t11) (c01 g 4 3 (Classical.byContradiction (g.cover 3 3 t16 t19 h0 h2)) z)))))

private theorem cert174 : D (Int.negSucc 4) 3 → ¬ D 3 2 → D (Int.negSucc 1) (Int.negSucc 0) → ¬ D 2 3 → ¬ D (Int.negSucc 1) 1 → D (Int.negSucc 3) 3 → D 1 3 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 =>
  have t13 : ¬ D (Int.negSucc 2) 2 := fun z => (cert172 g d0 d1) z h5 h7
  have t14 : ¬ D (Int.negSucc 2) 0 := fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 h2 z)
  have t16 : W (Int.negSucc 4) 3 false := c04 g (Int.negSucc 4) 3 h0 h5
  have t17 : W (Int.negSucc 3) 3 false := c03 g (Int.negSucc 3) 3 h5 h0
  have t19 : ¬ D 2 2 := fun z => (g.three true 3 2 4 16 (by decide) (by decide) (by decide) t16 t17) (c13 g 2 3 z h6)
  have t20 : ¬ D (Int.negSucc 2) 1 := fun z => (cert168 g d0 d1) z t19 (fun z => (cert167 g d0 d1) z t14 t13 h5 h4 h7) h3 h7
  have t21 : D 2 1 := Classical.byContradiction (fun z => g.cover 2 2 t19 z h3 (cert28 g d0 d1) h1)
  have t22 : D (Int.negSucc 3) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 t20 t14 t13 z h4)
  have t25 : ¬ D (Int.negSucc 3) 0 := fun z => (cert113 g d0 d1) (c02 g (Int.negSucc 3) 0 z t22)
  have t26 : ¬ D (Int.negSucc 4) 0 := fun z => (cert113 g d0 d1) (c23 g (Int.negSucc 3) 0 t22 z)
  have t27 : W (Int.negSucc 3) 2 false := c12 g (Int.negSucc 3) 2 t22 h5
  have t31 : D (Int.negSucc 2) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 0 t14 z t20 t25 (cert123 g d0 d1))
  have t32 : H false (Int.negSucc 3) := g.two false (Int.negSucc 3) 16 18 (by decide) (by decide) t27 t17
  have t35 : ¬ W (Int.negSucc 3) (Int.negSucc 0) false := fun z => g.three false (Int.negSucc 3) 10 16 18 (by decide) (by decide) (by decide) z t27 t17
  have t38 : W (Int.negSucc 2) (Int.negSucc 0) false := c04 g (Int.negSucc 2) (Int.negSucc 0) t31 h2
  have t39 : W (Int.negSucc 1) (Int.negSucc 0) false := c03 g (Int.negSucc 1) (Int.negSucc 0) h2 t31
  have t43 : ¬ D (Int.negSucc 4) (Int.negSucc 0) := fun z => t35 (c34 g (Int.negSucc 3) (Int.negSucc 0) z t31)
  have t47 : ¬ W (Int.negSucc 2) (Int.negSucc 1) false := fun z => (g.separate false (Int.negSucc 3) t32) (g.two false (Int.negSucc 2) 8 10 (by decide) (by decide) z t38)
  have t52 : ¬ D (Int.negSucc 2) (Int.negSucc 2) := fun z => t47 (c12 g (Int.negSucc 2) (Int.negSucc 1) z t31)
  have t53 : D (Int.negSucc 4) (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover (Int.negSucc 4) (Int.negSucc 0) t43 z t26 (fun z => (fun z => g.three true (Int.negSucc 0) 0 6 8 (by decide) (by decide) (by decide) z t38 t39) (c02 g (Int.negSucc 5) (Int.negSucc 0) z (Classical.byContradiction (fun z => g.cover (Int.negSucc 4) 0 t26 t43 (fun z => (fun z => g.three true 1 2 12 14 (by decide) (by decide) (by decide) z (Classical.byContradiction (cert1 g d0 d1)) (c34 g 1 1 d1 t21)) (c04 g (Int.negSucc 4) 1 z t22)) z t25)))) (fun z => (cert113 g d0 d1) (c12 g (Int.negSucc 3) 0 z t22)))
  have t55 : ¬ D (Int.negSucc 3) (Int.negSucc 2) := fun z => (fun z => g.three false (Int.negSucc 3) 8 16 18 (by decide) (by decide) (by decide) z t27 t17) (c13 g (Int.negSucc 3) (Int.negSucc 1) z t53)
  have t59 : D (Int.negSucc 1) (Int.negSucc 2) := Classical.byContradiction (g.cover (Int.negSucc 2) (Int.negSucc 2) t52 (fun z => (fun z => g.three false (Int.negSucc 3) 4 16 18 (by decide) (by decide) (by decide) z t27 t17) (c04 g (Int.negSucc 3) (Int.negSucc 3) (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) (Int.negSucc 2) t55 z (fun z => t35 (c14 g (Int.negSucc 3) (Int.negSucc 0) z t31)) (fun z => (fun z => (fun z => g.separate false (Int.negSucc 4) z t32) (g.two false (Int.negSucc 4) 6 18 (by decide) (by decide) z t16)) (c02 g (Int.negSucc 4) (Int.negSucc 2) z t53)) t52)) z)) (fun z => (fun z => g.three true (Int.negSucc 0) 6 7 8 (by decide) (by decide) (by decide) t38 z t39) (c014 g (Int.negSucc 2) (Int.negSucc 0) t31 z h2)) t55)
  g.three false (Int.negSucc 1) 6 8 10 (by decide) (by decide) (by decide) (c04 g (Int.negSucc 1) (Int.negSucc 2) t59 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 1) (fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) z (Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) z (cert20 g d0 d1) (cert15 g d0 d1) (fun z => (cert118 g d0 d1) (c12 g 2 0 z t21)))))) z (cert17 g d0 d1) (fun z => t47 (c24 g (Int.negSucc 2) (Int.negSucc 1) t31 z)) (cert16 g d0 d1)))) (c12 g (Int.negSucc 1) (Int.negSucc 1) t59 h2) t39

private theorem cert175 : W (Int.negSucc 3) 2 false → ¬ D 3 2 → D (Int.negSucc 1) (Int.negSucc 0) → ¬ D 2 3 → ¬ D (Int.negSucc 1) 1 → D (Int.negSucc 3) 3 → D 1 3 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 =>
  have t7 : ¬ D (Int.negSucc 2) 2 := fun z => (cert172 g d0 d1) z h5 h7
  have t9 : ¬ W (Int.negSucc 2) 2 false := fun z => (cert107 g d0 d1) (g.two true 2 4 6 (by decide) (by decide) h0 z)
  have t13 : ¬ D 2 2 := fun z => (fun z => (cert107 g d0 d1) (g.two true 2 4 14 (by decide) (by decide) h0 z)) (c24 g 1 2 h6 z)
  have t14 : D (Int.negSucc 3) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 (fun z => t9 (c14 g (Int.negSucc 2) 2 z h7)) (fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 h2 z)) t7 z h4)
  have t19 : ¬ D (Int.negSucc 4) 1 := fun z => (fun z => g.three true 1 2 12 14 (by decide) (by decide) (by decide) z (Classical.byContradiction (cert1 g d0 d1)) (c34 g 1 1 d1 (Classical.byContradiction (fun z => g.cover 2 2 t13 z h3 (cert28 g d0 d1) h1)))) (c04 g (Int.negSucc 4) 1 z t14)
  g.cover (Int.negSucc 4) 2 (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 4 5 (by decide) (by decide) h0 z)) (c123 g (Int.negSucc 3) 2 t14 h5 z)) t19 (fun z => (cert174 g d0 d1) z h1 h2 h3 h4 h5 h6 h7) (fun z => (cert169 g d0 d1) t13 z t19 h2 t7 h5 h3 h4 h7) (fun z => t9 (c34 g (Int.negSucc 2) 2 z h7))

private theorem cert176 : D (Int.negSucc 1) (Int.negSucc 0) → ¬ D 2 3 → ¬ D (Int.negSucc 1) 1 → D (Int.negSucc 3) 3 → D 2 5 → D 1 3 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  have t3 : ¬ D (Int.negSucc 2) 2 := fun z => (cert172 g d0 d1) z h3 h6
  have t4 : ¬ D (Int.negSucc 2) 0 := fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 h0 z)
  have t6 : D 3 4 := Classical.byContradiction (fun z => (cert173 g d0 d1) z h0 h1 h2 h3 h5 h6)
  have t15 : D (Int.negSucc 2) 1 := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 z t4 t3 (fun z => (fun z => (cert175 g d0 d1) z (fun z => (fun z => (g.separate false 2 (Classical.byContradiction (fun z => g.left false 2 20 (by decide) (c24 g 2 4 h4 t6) z (cert22 g d0 d1)))) (g.two false 3 18 22 (by decide) (by decide) z (c13 g 3 5 t6 h4))) (c12 g 3 3 z t6)) h0 h1 h2 h3 h5 h6) (c12 g (Int.negSucc 3) 2 z h3)) h2)
  (fun z => (cert107 g d0 d1) (g.two true 2 6 14 (by decide) (by decide) (c14 g (Int.negSucc 2) 2 t15 h6) z)) (c24 g 1 2 h5 (Classical.byContradiction (fun z => (cert168 g d0 d1) t15 z (fun z => (cert167 g d0 d1) z t4 t3 h3 h2 h6) h1 h6)))

private theorem cert177 : ¬ D (Int.negSucc 1) (Int.negSucc 0) → ¬ D (Int.negSucc 1) 1 → False :=
  fun h0 h1 =>
  have t6 : D (Int.negSucc 2) 0 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 0 (cert123 g d0 d1) h0 h1 z (cert19 g d0 d1))
  (fun z => (cert122 g d0 d1) (g.two true (Int.negSucc 1) 8 10 (by decide) (by decide) (Classical.byContradiction ((cert165 g d0 d1) t6)) z)) (c03 g (Int.negSucc 0) (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) h0 (cert15 g d0 d1))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) (Int.negSucc 0) h0 z (cert123 g d0 d1) (fun z => (cert114 g d0 d1) (c01 g (Int.negSucc 2) 0 t6 z)) (cert17 g d0 d1))))

private theorem cert178 : W (Int.negSucc 1) 1 false → ¬ D 4 (Int.negSucc 0) → ¬ D 4 2 → D 3 1 → ¬ D 4 3 → ¬ D 3 2 → False :=
  fun h0 h1 h2 h3 h4 h5 =>
  have t1 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t6 : ¬ D 4 1 := fun z => (g.three true 1 8 12 18 (by decide) (by decide) (by decide) h0 t1) (c04 g 3 1 h3 z)
  (g.three true 1 8 12 22 (by decide) (by decide) (by decide) h0 t1) (c12 g 5 1 (Classical.byContradiction (g.cover 4 0 (fun z => (cert119 g d0 d1) (c24 g 3 0 h3 z)) h1 t6 (fun z => (cert119 g d0 d1) (c02 g 3 0 z h3)))) (Classical.byContradiction (g.cover 4 2 h2 t6 h4 h5)))

private theorem cert179 : ¬ D (Int.negSucc 1) 1 → D (Int.negSucc 3) 3 → D 2 5 → D 1 3 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 h4 =>
  have t14 : ¬ D (Int.negSucc 2) 2 := fun z => (cert172 g d0 d1) z h1 h4
  have t15 : D (Int.negSucc 1) (Int.negSucc 0) := Classical.byContradiction (fun z => (cert177 g d0 d1) z h0)
  have t16 : ¬ D (Int.negSucc 2) 0 := fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 t15 z)
  have t17 : D 2 3 := Classical.byContradiction (fun z => (cert176 g d0 d1) t15 z h0 h1 h2 h3 h4)
  have t19 : W 1 3 false := c04 g 1 3 h3 t17
  have t20 : W 2 3 false := c03 g 2 3 t17 h3
  have t21 : W 2 4 false := c12 g 2 4 t17 h2
  have t25 : ¬ W 3 3 false := g.three true 3 14 16 18 (by decide) (by decide) (by decide) t19 t20
  have t29 : ¬ D 2 1 := fun z => (fun z => (cert22 g d0 d1) (g.two false 1 14 18 (by decide) (by decide) z t19)) (c34 g 1 1 d1 z)
  have t33 : D 3 1 := Classical.byContradiction (g.cover 2 1 t29 (cert124 g d0 d1) (fun z => (fun z => (cert22 g d0 d1) (g.two false 1 16 18 (by decide) (by decide) z t19)) (c24 g 1 2 h3 z)) (cert25 g d0 d1))
  have t37 : D 2 (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover 2 0 (cert124 g d0 d1) z t29 (cert20 g d0 d1) (fun z => (cert119 g d0 d1) (c02 g 3 0 z t33)))
  have t38 : ¬ D 1 (Int.negSucc 1) := fun z => (fun z => (cert22 g d0 d1) (g.two false 1 10 18 (by decide) (by decide) z t19)) (c14 g 1 (Int.negSucc 0) z t37)
  have t39 : ¬ D 2 (Int.negSucc 1) := fun z => (fun z => g.three false 2 10 18 20 (by decide) (by decide) (by decide) z t20 t21) (c01 g 2 (Int.negSucc 0) t37 z)
  have t41 : D 1 (Int.negSucc 2) := Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 1) t38 z (cert18 g d0 d1) (cert16 g d0 d1) t39)
  have t44 : D (Int.negSucc 0) (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover 0 (Int.negSucc 1) (cert16 g d0 d1) (fun z => (cert4 g d0 d1) (c04 g 0 (Int.negSucc 2) z t41)) (cert15 g d0 d1) z t38)
  have t51 : ¬ D (Int.negSucc 2) 1 := fun z => (fun z => (cert178 g d0 d1) z (fun z => (fun z => (cert122 g d0 d1) (g.two true (Int.negSucc 1) 8 20 (by decide) (by decide) (c24 g (Int.negSucc 1) (Int.negSucc 1) t15 t44) z)) (c02 g 4 (Int.negSucc 1) (Classical.byContradiction (g.cover 3 (Int.negSucc 1) (fun z => (fun z => g.three false 2 8 18 20 (by decide) (by decide) (by decide) z t20 t21) (c24 g 2 (Int.negSucc 1) t37 z)) (fun z => (fun z => g.three false 2 6 18 20 (by decide) (by decide) (by decide) z t20 t21) (c34 g 2 (Int.negSucc 2) t41 z)) (fun z => (cert119 g d0 d1) (c12 g 3 0 z t33)) t39)) z)) (fun z => (fun z => (cert167 g d0 d1) z t16 t14 h1 h0 h4) (c14 g 3 2 t33 z)) t33 (fun z => t25 (c34 g 3 3 t17 z)) (fun z => t25 (c13 g 3 3 z t17))) (c23 g (Int.negSucc 1) 1 h4 z)
  have t54 : D (Int.negSucc 2) (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 0 t16 z t51 (fun z => (cert113 g d0 d1) (c02 g (Int.negSucc 3) 0 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 t51 t16 t14 z h0)))) (cert123 g d0 d1))
  g.three true (Int.negSucc 0) 6 8 10 (by decide) (by decide) (by decide) (c04 g (Int.negSucc 2) (Int.negSucc 0) t54 t15) (c03 g (Int.negSucc 1) (Int.negSucc 0) t15 t54) (c13 g (Int.negSucc 0) (Int.negSucc 0) t44 t15)

private theorem cert180 : D (Int.negSucc 1) 1 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 =>
  g.three true 1 8 10 12 (by decide) (by decide) (by decide) (c02 g (Int.negSucc 1) 1 h0 h1) (c34 g (Int.negSucc 0) 1 h0 d1) (Classical.byContradiction (cert1 g d0 d1))

omit d0 d1 in
private theorem cert181 : ¬ W (Int.negSucc 2) 2 false → ¬ D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 1) 3 → D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 h4 =>
  g.cover (Int.negSucc 2) 3 (fun z => h0 (c24 g (Int.negSucc 2) 2 z h3)) (fun z => h0 (c04 g (Int.negSucc 2) 2 z h3)) h4 h1 h2

private theorem cert182 : ¬ D (Int.negSucc 3) 3 → ¬ D (Int.negSucc 1) 3 → D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 h3 =>
  have t5 : ¬ D (Int.negSucc 1) 1 := fun z => (cert180 g d0 d1) z h2
  have t6 : D (Int.negSucc 1) (Int.negSucc 0) := Classical.byContradiction (fun z => (cert177 g d0 d1) z t5)
  have t7 : ¬ D (Int.negSucc 2) 0 := fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 t6 z)
  have t8 : W (Int.negSucc 2) 2 false := Classical.byContradiction (fun z => (cert181 g) z h0 h1 h2 h3)
  have t10 : ¬ W (Int.negSucc 1) 2 false := fun z => (cert107 g d0 d1) (g.two true 2 6 8 (by decide) (by decide) t8 z)
  have t14 : ¬ D (Int.negSucc 2) 1 := fun z => (fun z => (cert107 g d0 d1) (g.two true 2 6 7 (by decide) (by decide) t8 z)) (c124 g (Int.negSucc 2) 2 z (Classical.byContradiction (fun z => (cert50 g) t10 h2 z h0 h3)) h2)
  (fun z => (fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 18 (by decide) (Classical.byContradiction (fun z => (cert52 g) h2 z t10 h0 h3)) z (cert21 g d0 d1)))) (g.two false (Int.negSucc 2) 10 16 (by decide) (by decide) z t8)) (c04 g (Int.negSucc 2) (Int.negSucc 0) (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 0 t7 z t14 (fun z => (cert113 g d0 d1) (c02 g (Int.negSucc 3) 0 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 t14 t7 (fun z => t10 (c03 g (Int.negSucc 1) 2 h2 z)) z t5)))) (cert123 g d0 d1))) t6)

omit d0 d1 in
private theorem cert183 : D 2 3 → W (Int.negSucc 1) 3 false → D 1 3 → False :=
  fun h0 h1 h2 =>
  g.three true 3 8 14 16 (by decide) (by decide) (by decide) h1 (c04 g 1 3 h2 h0) (c03 g 2 3 h0 h2)

private theorem cert184 : D (Int.negSucc 2) 1 → ¬ D 2 3 → ¬ W 3 2 false → D 1 3 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 h4 =>
  (fun z => (cert107 g d0 d1) (g.two true 2 6 14 (by decide) (by decide) (c14 g (Int.negSucc 2) 2 h0 h4) z)) (c24 g 1 2 h3 (Classical.byContradiction (fun z => (cert168 g d0 d1) h0 z h2 h1 h4)))

private theorem cert185 : ¬ D 2 3 → D (Int.negSucc 3) 3 → D 1 3 → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 =>
  have t2 : ¬ D (Int.negSucc 1) 1 := fun z => (cert180 g d0 d1) z h3
  have t3 : D (Int.negSucc 1) (Int.negSucc 0) := Classical.byContradiction (fun z => (cert177 g d0 d1) z t2)
  have t4 : ¬ D (Int.negSucc 2) 0 := fun z => (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 t3 z)
  have t5 : ¬ D (Int.negSucc 2) 2 := fun z => (cert172 g d0 d1) z h1 h3
  have t6 : ¬ W 3 2 false := fun z => (cert167 g d0 d1) z t4 t5 h1 t2 h3
  have t9 : W (Int.negSucc 3) 2 false := c12 g (Int.negSucc 3) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 (fun z => (cert184 g d0 d1) z h0 t6 h2 h3) t4 t5 z t2)) h1
  (cert166 g d0 d1) (Classical.byContradiction (fun z => (cert175 g d0 d1) t9 z t3 h0 t2 h1 h2 h3)) (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 4 14 (by decide) (by decide) t9 z)) (c24 g 1 2 h2 z)) t6 (fun z => (cert107 g d0 d1) (g.two true 2 4 16 (by decide) (by decide) t9 z))

private theorem cert186 : ¬ D 0 4 → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 h2 =>
  have t7 : ¬ D (Int.negSucc 0) 3 := fun z => (cert161 g d0 d1) z h1 h2
  have t8 : D (Int.negSucc 1) 2 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) t7 z (cert23 g d0 d1))
  have t11 : D 1 3 := Classical.byContradiction (g.cover 0 3 (cert26 g d0 d1) (cert23 g d0 d1) h0 t7)
  have t12 : ¬ D (Int.negSucc 1) 3 := fun z => (cert163 g d0 d1) z h0 h1 h2
  have t13 : D (Int.negSucc 0) 4 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 t7 (cert27 g d0 d1) z t12 (cert26 g d0 d1))
  have t14 : ¬ D 0 5 := fun z => (cert12 g d0 d1) (c23 g 0 4 z t13)
  have t16 : D (Int.negSucc 3) 3 := Classical.byContradiction (fun z => (cert182 g d0 d1) z t12 t8 h2)
  have t21 : ¬ D 1 5 := fun z => (fun z => (cert22 g d0 d1) (g.two false 1 18 20 (by decide) (by decide) (c04 g 1 3 t11 (Classical.byContradiction (fun z => (cert185 g d0 d1) z t16 t11 t8))) z)) (c12 g 1 4 t11 z)
  (cert14 g d0 d1) (c04 g 0 6 (Classical.byContradiction (fun z => g.cover 0 5 t14 h0 z (fun z => (cert164 g d0 d1) z t13) t21)) (Classical.byContradiction (fun z => g.cover 1 5 t21 (fun z => (cert162 g d0 d1) z t7) z t14 (fun z => (cert179 g d0 d1) (fun z => (cert180 g d0 d1) z t8) t16 z t11 t8))))

private theorem cert187 : ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 =>
  have t8 : ¬ D (Int.negSucc 0) 3 := fun z => (cert161 g d0 d1) z h0 h1
  have t12 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c24 g 0 3 (Classical.byContradiction (fun z => (cert186 g d0 d1) z h0 h1)) z)
  (cert107 g d0 d1) (g.two true 2 8 16 (by decide) (by decide) (c02 g (Int.negSucc 1) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) t8 z (cert23 g d0 d1))) (Classical.byContradiction (fun z => (cert62 g d0 d1) t8 z t12))) (c02 g 2 2 (Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t12 (cert23 g d0 d1))) (Classical.byContradiction (g.cover 1 3 t12 (cert28 g d0 d1) (fun z => (cert162 g d0 d1) z t8) (cert26 g d0 d1)))))

omit d0 d1 in
private theorem cert188 : D (Int.negSucc 1) 3 → D (Int.negSucc 1) 2 → D (Int.negSucc 1) 4 → False :=
  fun h0 h1 h2 =>
  g.three false (Int.negSucc 1) 16 18 19 (by decide) (by decide) (by decide) (c02 g (Int.negSucc 1) 2 h1 h0) (c12 g (Int.negSucc 1) 3 h1 h2) (c012 g (Int.negSucc 1) 3 h0 h1 h2)

private theorem cert189 : D 1 3 → D (Int.negSucc 3) 3 → W (Int.negSucc 1) 3 false → D (Int.negSucc 1) 2 → False :=
  fun h0 h1 h2 h3 =>
  (cert185 g d0 d1) (fun z => (cert183 g) z h2 h0) h1 h0 h3

private theorem cert190 : D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 h1 =>
  have t1 : D (Int.negSucc 1) 4 := Classical.byContradiction (fun z => (cert187 g d0 d1) z h1)
  have t3 : ¬ D (Int.negSucc 1) 3 := fun z => (cert188 g) z h0 t1
  have t6 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => (cert62 g d0 d1) z t3 (fun z => (cert189 g d0 d1) z (Classical.byContradiction (fun z => (cert182 g d0 d1) z t3 h0 h1)) (c12 g (Int.negSucc 1) 3 h0 t1) h0))
  (cert21 g d0 d1) (g.two false (Int.negSucc 0) 16 20 (by decide) (by decide) (c23 g (Int.negSucc 0) 2 t6 h0) (c13 g (Int.negSucc 0) 4 t6 t1))

private theorem cert191 : ¬ D (Int.negSucc 2) 4 → False :=
  fun h0 =>
  have t5 : D (Int.negSucc 1) 4 := Classical.byContradiction (fun z => (cert187 g d0 d1) z h0)
  have t6 : ¬ D (Int.negSucc 1) 2 := fun z => (cert190 g d0 d1) z h0
  have t7 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z t6 (cert23 g d0 d1))
  have t9 : W (Int.negSucc 0) 4 false := c13 g (Int.negSucc 0) 4 t7 t5
  (cert155 g d0 d1) t6 (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 14 20 (by decide) (by decide) z t9)) (c34 g (Int.negSucc 0) 1 z d1)) (fun z => g.separate false (Int.negSucc 2) z (Classical.byContradiction (fun z => g.right false (Int.negSucc 1) 18 (by decide) (c24 g (Int.negSucc 1) 3 t5 t7) z (cert21 g d0 d1)))) (fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 18 20 (by decide) (by decide) z t9)) (c03 g (Int.negSucc 0) 3 t7 z))

private theorem cert192 : D (Int.negSucc 1) 4 → False :=
  fun h0 =>
  have t0 : D (Int.negSucc 2) 4 := Classical.byContradiction (cert191 g d0 d1)
  (cert108 g d0 d1) (g.two true 4 6 8 (by decide) (by decide) (c04 g (Int.negSucc 2) 4 t0 h0) (c03 g (Int.negSucc 1) 4 h0 t0))

private theorem cert193 : D (Int.negSucc 1) 1 → D (Int.negSucc 0) 3 → False :=
  fun h0 h1 =>
  have t5 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t24 : ¬ D 1 3 := fun z => (cert11 g d0 d1) (c34 g 0 3 h1 z)
  have t25 : D 2 2 := Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) t24 (cert23 g d0 d1))
  have t26 : ¬ D 3 2 := fun z => (cert136 g d0 d1) z t25
  have t29 : W (Int.negSucc 0) 1 false := c34 g (Int.negSucc 0) 1 h0 d1
  have t34 : ¬ W 4 1 false := g.three true 1 10 12 20 (by decide) (by decide) (by decide) t29 t5
  have t38 : ¬ D (Int.negSucc 0) 5 := fun z => (fun z => (cert21 g d0 d1) (g.two false (Int.negSucc 0) 14 20 (by decide) (by decide) t29 z)) (c12 g (Int.negSucc 0) 4 h1 z)
  have t39 : ¬ D 2 1 := fun z => (g.three true 1 10 12 14 (by decide) (by decide) (by decide) t29 t5) (c34 g 1 1 d1 z)
  have t40 : ¬ D 3 1 := fun z => (g.three true 1 10 12 16 (by decide) (by decide) (by decide) t29 t5) (c24 g 2 1 t25 z)
  have t41 : ¬ D 1 (Int.negSucc 1) := fun z => (cert5 g d0 d1) (c34 g 0 (Int.negSucc 1) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 0) (cert17 g d0 d1) z (cert19 g d0 d1) (fun z => (cert115 g d0 d1) (c12 g (Int.negSucc 1) 0 z h0)) (cert15 g d0 d1))) z)
  have t42 : D 2 (Int.negSucc 0) := Classical.byContradiction (g.cover 1 (Int.negSucc 0) (cert18 g d0 d1) t41 (cert20 g d0 d1) (cert15 g d0 d1))
  have t43 : ¬ D 3 0 := fun z => (cert118 g d0 d1) (c14 g 2 0 t42 z)
  have t44 : ¬ D 2 3 := fun z => (cert34 g) z t26 t42 t40 t25 (cert124 g d0 d1) t39 (cert120 g d0 d1)
  have t45 : D 4 1 := Classical.byContradiction (g.cover 3 1 t40 t43 t26 t39)
  have t46 : D 1 4 := Classical.byContradiction (fun z => g.cover 1 3 t24 (cert28 g d0 d1) z (cert26 g d0 d1) t44)
  have t47 : ¬ D 4 0 := (cert71 g d0 d1) t45
  have t49 : ¬ D 5 0 := fun z => (cert120 g d0 d1) (c24 g 4 0 t45 z)
  have t51 : ¬ D 5 1 := fun z => t34 (c04 g 4 1 t45 z)
  have t53 : ¬ D 0 5 := fun z => (cert12 g d0 d1) (c24 g 0 4 z t46)
  have t55 : D 3 (Int.negSucc 0) := Classical.byContradiction (fun z => g.cover 3 0 t43 z t40 (cert124 g d0 d1) t47)
  have t57 : W 2 (Int.negSucc 0) false := c04 g 2 (Int.negSucc 0) t42 t55
  have t58 : W 3 (Int.negSucc 0) false := c03 g 3 (Int.negSucc 0) t55 t42
  have t62 : ¬ W 4 (Int.negSucc 0) false := g.three true (Int.negSucc 0) 16 18 20 (by decide) (by decide) (by decide) t57 t58
  have t66 : ¬ H false 3 := g.separate false 2 (Classical.byContradiction (fun z => g.left false 2 10 (by decide) t57 z (cert22 g d0 d1)))
  have t69 : ¬ D 5 (Int.negSucc 0) := fun z => t62 (c34 g 4 (Int.negSucc 0) t55 z)
  have t77 : D 6 0 := Classical.byContradiction (g.cover 5 0 t49 t69 t51 t47)
  have t81 : ¬ D 3 (Int.negSucc 2) := fun z => (fun z => t66 (g.two false 3 8 10 (by decide) (by decide) z t58)) (c12 g 3 (Int.negSucc 1) z t55)
  have t84 : D 4 3 := Classical.byContradiction (fun z => (cert33 g d0 d1) t44 (fun z => (fun z => t66 (g.two false 3 10 16 (by decide) (by decide) t58 z)) (c23 g 3 2 z t25)) t26 z t24 (fun z => (cert108 g d0 d1) (g.two true 4 8 16 (by decide) (by decide) (c23 g (Int.negSucc 1) 4 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 5 t38 (fun z => (cert57 g d0 d1) z h1) (fun z => (cert14 g d0 d1) (c03 g 0 6 (Classical.byContradiction (fun z => g.cover 0 5 t53 (fun z => (cert11 g d0 d1) (c23 g 0 3 z h1)) z t38 (fun z => (cert160 g d0 d1) z t46))) z)) z t53)) (Classical.byContradiction (cert191 g d0 d1))) z)))
  have t85 : D 5 (Int.negSucc 1) := Classical.byContradiction (fun z => g.cover 5 (Int.negSucc 0) t69 z t49 (fun z => (cert120 g d0 d1) (c12 g 4 0 z t45)) (fun z => (g.three true (Int.negSucc 0) 16 18 24 (by decide) (by decide) (by decide) t57 t58) (c02 g 6 (Int.negSucc 0) z t77)))
  have t86 : D 5 3 := Classical.byContradiction (fun z => g.cover 5 2 (fun z => (g.three true 1 10 12 22 (by decide) (by decide) (by decide) t29 t5) (c23 g 5 1 z t45)) t51 z (fun z => t34 (c02 g 4 1 t45 z)) (fun z => (g.three true 1 10 12 24 (by decide) (by decide) (by decide) t29 t5) (c12 g 6 1 t77 z)))
  have t92 : ¬ D 4 (Int.negSucc 2) := fun z => (fun z => g.three false 4 8 16 18 (by decide) (by decide) (by decide) z (c12 g 4 2 t45 t84) (c04 g 4 3 t84 t86)) (c14 g 4 (Int.negSucc 1) z t85)
  have t96 : D 2 (Int.negSucc 2) := Classical.byContradiction (fun z => g.cover 3 (Int.negSucc 2) t81 (fun z => (fun z => t66 (g.two false 3 4 10 (by decide) (by decide) z t58)) (c04 g 3 (Int.negSucc 3) z (Classical.byContradiction (fun z => g.cover 4 (Int.negSucc 2) t92 z (fun z => t62 (c13 g 4 (Int.negSucc 0) z t55)) t81 (fun z => (fun z => (g.separate false 4 (Classical.byContradiction (g.right false 3 10 (by decide) t58 t66))) (g.two false 5 6 18 (by decide) (by decide) z (c03 g 5 3 t86 t84))) (c02 g 5 (Int.negSucc 2) z t85)))))) (fun z => (g.three true (Int.negSucc 0) 16 18 19 (by decide) (by decide) (by decide) t57 t58) (c013 g 3 (Int.negSucc 0) t55 z t42)) z t92)
  g.three false 2 6 8 10 (by decide) (by decide) (by decide) (c03 g 2 (Int.negSucc 2) t96 (Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 1) t41 z (cert18 g d0 d1) (cert16 g d0 d1) (fun z => (fun z => g.three true (Int.negSucc 0) 16 17 18 (by decide) (by decide) (by decide) t57 z t58) (c014 g 2 (Int.negSucc 0) t42 z t55))))) (c12 g 2 (Int.negSucc 1) t96 t42) t57

private theorem cert194 : D (Int.negSucc 2) 2 → D (Int.negSucc 2) 1 → False :=
  fun h0 h1 =>
  g.three false (Int.negSucc 2) 14 16 18 (by decide) (by decide) (by decide) (c02 g (Int.negSucc 2) 1 h1 h0) (c01 g (Int.negSucc 2) 2 h0 h1) (c12 g (Int.negSucc 2) 3 h0 (Classical.byContradiction (cert191 g d0 d1)))

private theorem cert195 : ¬ D (Int.negSucc 1) 2 → False :=
  fun h0 =>
  have t5 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 (cert27 g d0 d1) (cert24 g d0 d1) z h0 (cert23 g d0 d1))
  have t6 : ¬ D (Int.negSucc 1) 1 := fun z => (cert193 g d0 d1) z t5
  have t9 : D (Int.negSucc 1) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 2 h0 t6 z (fun z => (cert194 g d0 d1) z (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 1 t6 (cert123 g d0 d1) h0 z (cert24 g d0 d1)))) (cert27 g d0 d1))
  g.three true 3 6 8 10 (by decide) (by decide) (by decide) (c24 g (Int.negSucc 2) 3 (Classical.byContradiction (cert191 g d0 d1)) t9) (c04 g (Int.negSucc 1) 3 t9 t5) (c03 g (Int.negSucc 0) 3 t5 t9)

private theorem cert196 : D (Int.negSucc 1) 1 → False :=
  fun h0 =>
  (cert180 g d0 d1) h0 (Classical.byContradiction (cert195 g d0 d1))

private theorem cert197 : D (Int.negSucc 1) 3 → False :=
  fun h0 =>
  (cert58 g) h0 (Classical.byContradiction (cert195 g d0 d1)) (Classical.byContradiction (cert191 g d0 d1))

private theorem cert198 : ¬ D (Int.negSucc 1) (Int.negSucc 0) → False :=
  fun h0 =>
  (cert177 g d0 d1) h0 (cert196 g d0 d1)

private theorem cert199 : D (Int.negSucc 2) 0 → False :=
  fun h0 =>
  (cert115 g d0 d1) (c13 g (Int.negSucc 1) 0 (Classical.byContradiction (cert198 g d0 d1)) h0)

private theorem cert200 : ¬ H false (Int.negSucc 2) → W (Int.negSucc 2) 3 false → ¬ D (Int.negSucc 2) 2 → False :=
  fun h0 h1 h2 =>
  have t9 : ¬ D (Int.negSucc 2) 1 := fun z => (fun z => h0 (g.two false (Int.negSucc 2) 16 18 (by decide) (by decide) z h1)) (c14 g (Int.negSucc 2) 2 z (Classical.byContradiction (cert195 g d0 d1)))
  (cert113 g d0 d1) (c02 g (Int.negSucc 3) 0 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 0 (cert199 g d0 d1) (fun z => (fun z => h0 (g.two false (Int.negSucc 2) 10 18 (by decide) (by decide) z h1)) (c04 g (Int.negSucc 2) (Int.negSucc 0) z (Classical.byContradiction (cert198 g d0 d1)))) t9 z (cert123 g d0 d1))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 t9 (cert199 g d0 d1) h2 z (cert196 g d0 d1))))

private theorem cert201 : ¬ H false (Int.negSucc 1) → False :=
  fun h0 =>
  g.cover (Int.negSucc 0) 3 (fun z => (fun z => g.right false (Int.negSucc 1) 18 (by decide) z h0 (cert21 g d0 d1)) (c14 g (Int.negSucc 1) 3 (Classical.byContradiction (cert195 g d0 d1)) z)) (cert27 g d0 d1) (fun z => (fun z => g.right false (Int.negSucc 1) 20 (by decide) z h0 (cert21 g d0 d1)) (c34 g (Int.negSucc 1) 4 (Classical.byContradiction (cert191 g d0 d1)) z)) (cert197 g d0 d1) (cert26 g d0 d1)

private theorem cert202 : H false (Int.negSucc 2) → False :=
  fun h0 =>
  g.separate false (Int.negSucc 2) h0 (Classical.byContradiction (cert201 g d0 d1))

private theorem cert203 : D (Int.negSucc 0) 4 → D (Int.negSucc 4) 3 → ¬ D (Int.negSucc 1) 5 → ¬ D (Int.negSucc 3) 5 → ¬ D (Int.negSucc 2) 5 → ¬ D (Int.negSucc 3) 4 → ¬ W (Int.negSucc 2) 6 false → False :=
  fun h0 h1 h2 h3 h4 h5 h6 =>
  g.cover (Int.negSucc 3) 5 h3 h5 (fun z => h6 (c34 g (Int.negSucc 2) 6 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 5 h2 (cert192 g d0 d1) z h4 (fun z => (cert164 g d0 d1) z h0))))) (fun z => (fun z => (cert108 g d0 d1) (g.two true 4 2 8 (by decide) (by decide) z (c34 g (Int.negSucc 1) 4 (Classical.byContradiction (cert191 g d0 d1)) h0))) (c12 g (Int.negSucc 4) 4 h1 z)) h4

private theorem cert204 : D (Int.negSucc 2) (Int.negSucc 0) → ¬ W (Int.negSucc 2) 3 false → False :=
  fun h0 h1 =>
  have t1 : D (Int.negSucc 2) 4 := Classical.byContradiction (cert191 g d0 d1)
  have t2 : D (Int.negSucc 1) (Int.negSucc 0) := Classical.byContradiction (cert198 g d0 d1)
  have t11 : D (Int.negSucc 1) 2 := Classical.byContradiction (cert195 g d0 d1)
  have t20 : W (Int.negSucc 2) (Int.negSucc 0) false := c04 g (Int.negSucc 2) (Int.negSucc 0) h0 t2
  have t21 : W (Int.negSucc 1) (Int.negSucc 0) false := c03 g (Int.negSucc 1) (Int.negSucc 0) t2 h0
  have t23 : ¬ W (Int.negSucc 2) 4 false := fun z => (cert202 g d0 d1) (g.two false (Int.negSucc 2) 10 20 (by decide) (by decide) t20 z)
  have t24 : ¬ W (Int.negSucc 2) 5 false := fun z => (cert202 g d0 d1) (g.two false (Int.negSucc 2) 10 22 (by decide) (by decide) t20 z)
  have t30 : ¬ D (Int.negSucc 3) 4 := fun z => t23 (c03 g (Int.negSucc 2) 4 t1 z)
  have t35 : ¬ D (Int.negSucc 0) (Int.negSucc 1) := fun z => (g.three true (Int.negSucc 0) 6 8 10 (by decide) (by decide) (by decide) t20 t21) (c13 g (Int.negSucc 0) (Int.negSucc 0) z t2)
  have t42 : D (Int.negSucc 0) 3 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 3 z (cert27 g d0 d1) (fun z => (cert203 g d0 d1) z (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 3 (fun z => h1 (c23 g (Int.negSucc 2) 3 t1 z)) (fun z => (fun z => (cert202 g d0 d1) (g.two false (Int.negSucc 2) 10 16 (by decide) (by decide) t20 z)) (c34 g (Int.negSucc 2) 2 z t11)) t30 z (fun z => h1 (c02 g (Int.negSucc 2) 3 z t1)))) (fun z => t24 (c14 g (Int.negSucc 2) 5 t1 z)) (fun z => t24 (c13 g (Int.negSucc 2) 5 t1 z)) (fun z => t23 (c02 g (Int.negSucc 2) 4 t1 z)) t30 (fun z => (cert202 g d0 d1) (g.two false (Int.negSucc 2) 10 24 (by decide) (by decide) t20 z))) (cert197 g d0 d1) (cert26 g d0 d1))
  have t44 : W (Int.negSucc 0) 2 false := c23 g (Int.negSucc 0) 2 t42 t11
  have t45 : D 2 2 := Classical.byContradiction (g.cover 1 2 (cert28 g d0 d1) (cert25 g d0 d1) (fun z => (cert11 g d0 d1) (c34 g 0 3 t42 z)) (cert23 g d0 d1))
  have t47 : ¬ W 3 2 false := fun z => (cert107 g d0 d1) (g.two true 2 10 18 (by decide) (by decide) t44 z)
  (cert134 g d0 d1) (Classical.byContradiction (g.cover 2 0 (cert124 g d0 d1) (fun z => (g.three true (Int.negSucc 0) 6 8 14 (by decide) (by decide) (by decide) t20 t21) (c14 g 1 (Int.negSucc 0) (Classical.byContradiction (g.cover 0 (Int.negSucc 1) (cert16 g d0 d1) (fun z => (cert4 g d0 d1) (c03 g 0 (Int.negSucc 2) z (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 1) t35 z (cert17 g d0 d1) (fun z => (fun z => (cert202 g d0 d1) (g.two false (Int.negSucc 2) 8 10 (by decide) (by decide) z t20)) (c24 g (Int.negSucc 2) (Int.negSucc 1) h0 z)) (cert16 g d0 d1))))) (cert15 g d0 d1) t35)) z)) (fun z => (fun z => (cert107 g d0 d1) (g.two true 2 10 16 (by decide) (by decide) t44 z)) (c01 g 2 2 t45 z)) (cert20 g d0 d1))) (fun z => t47 (c34 g 3 2 t45 z)) (fun z => t47 (c13 g 3 2 z t45))

private theorem cert205 : ¬ D (Int.negSucc 2) 1 → ¬ D (Int.negSucc 2) 2 → False :=
  fun h0 h1 =>
  (cert113 g d0 d1) (c02 g (Int.negSucc 3) 0 (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 0 (cert199 g d0 d1) (fun z => (cert204 g d0 d1) z (fun z => (cert200 g d0 d1) (cert202 g d0 d1) z h1)) h0 z (cert123 g d0 d1))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 2) 1 h0 (cert199 g d0 d1) h1 z (cert196 g d0 d1))))

private theorem cert206 : ¬ D (Int.negSucc 2) 2 → False :=
  fun h0 =>
  have t1 : D (Int.negSucc 1) 2 := Classical.byContradiction (cert195 g d0 d1)
  have t3 : W 0 1 false := Classical.byContradiction (cert1 g d0 d1)
  have t9 : D (Int.negSucc 2) 1 := Classical.byContradiction (fun z => (cert205 g d0 d1) z h0)
  have t10 : W (Int.negSucc 1) 1 false := c23 g (Int.negSucc 1) 1 t1 t9
  have t14 : ¬ W (Int.negSucc 3) 1 false := fun z => g.three true 1 4 8 12 (by decide) (by decide) (by decide) z t10 t3
  have t16 : ¬ D (Int.negSucc 3) 1 := fun z => t14 (c04 g (Int.negSucc 3) 1 z t9)
  (fun z => g.three true 1 2 8 12 (by decide) (by decide) (by decide) z t10 t3) (c12 g (Int.negSucc 4) 1 (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 0 (fun z => (cert114 g d0 d1) (c23 g (Int.negSucc 2) 0 t9 z)) (fun z => (fun z => (cert202 g d0 d1) (g.two false (Int.negSucc 2) 10 16 (by decide) (by decide) z (c14 g (Int.negSucc 2) 2 t9 t1))) (c34 g (Int.negSucc 2) (Int.negSucc 0) z (Classical.byContradiction (cert198 g d0 d1)))) t16 z (cert199 g d0 d1))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 3) 2 (fun z => t14 (c24 g (Int.negSucc 3) 1 z t9)) t16 (fun z => (fun z => (cert200 g d0 d1) (cert202 g d0 d1) z h0) (c23 g (Int.negSucc 2) 3 (Classical.byContradiction (cert191 g d0 d1)) z)) z h0)))

private theorem cert207 : ¬ W (Int.negSucc 2) 2 false → False :=
  fun h0 =>
  h0 (c04 g (Int.negSucc 2) 2 (Classical.byContradiction (cert206 g d0 d1)) (Classical.byContradiction (cert195 g d0 d1)))

private theorem cert208 : ¬ W (Int.negSucc 1) 2 false → False :=
  fun h0 =>
  h0 (c03 g (Int.negSucc 1) 2 (Classical.byContradiction (cert195 g d0 d1)) (Classical.byContradiction (cert206 g d0 d1)))

theorem noAdjacent : False :=
  (cert107 g d0 d1) (g.two true 2 6 8 (by decide) (by decide) (Classical.byContradiction (cert207 g d0 d1)) (Classical.byContradiction (cert208 g d0 d1)))

end

end MOGrid

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m]

private def isoIndex (y : ZMod m) (a : ℕ) := y + ((a/2 : ℕ) : ZMod m) - 6

omit [NeZero m] in
private lemma isoIndex_eq {y : ZMod m} (hm : 21 ≤ m)
    {a b : ℕ} (ha : a < 26) (hb : b < 26)
    (h : isoIndex y a = isoIndex y b) : a/2 = b/2 := by
  unfold isoIndex at h
  have h1 : ((a/2 : ℕ) : ZMod m) = ((b/2 : ℕ) : ZMod m) :=
    add_left_cancel (sub_left_inj.mp h)
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
  exact h2

private lemma isoSum2 {g : ZMod m → ℤ} (h : ∀ x, 0 ≤ g x)
    {x y : ZMod m} (hxy : x ≠ y) : g x + g y ≤ ∑ j, g j := by
  have e : ∑ j ∈ ({x,y} : Finset (ZMod m)), g j ≤ ∑ j, g j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => h j)
  simpa [hxy] using e

private lemma isoSum3 {g : ZMod m → ℤ} (h : ∀ x, 0 ≤ g x)
    {x y z : ZMod m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    g x + (g y + g z) ≤ ∑ j, g j := by
  have e : ∑ j ∈ ({x,y,z} : Finset (ZMod m)), g j ≤ ∑ j, g j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => h j)
  simpa [hxy,hxz,hyz] using e

private lemma isoTwo {g : ZMod m → ℤ} {y : ZMod m} (hm : 21 ≤ m)
    (h : ∀ j, 0 ≤ g j) {a b : ℕ} (hab : a < b) (hb : b < 26)
    (ha' : 1 + ((a%2 : ℕ) : ℤ) ≤ g (isoIndex y a))
    (hb' : 1 + ((b%2 : ℕ) : ℤ) ≤ g (isoIndex y b)) : 2 ≤ ∑ j, g j := by
  by_cases e : isoIndex y a = isoIndex y b
  · have ed := isoIndex_eq hm (by omega) hb e
    have es : g (isoIndex y b) ≤ ∑ j, g j :=
      single_le_sum (fun i _ => h i) (mem_univ _)
    omega
  · have es := isoSum2 h e
    omega

private lemma isoThree {g : ZMod m → ℤ} {y : ZMod m} (hm : 21 ≤ m)
    (h : ∀ j, 0 ≤ g j) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < 26)
    (ha' : 1 + ((a%2 : ℕ) : ℤ) ≤ g (isoIndex y a))
    (hb' : 1 + ((b%2 : ℕ) : ℤ) ≤ g (isoIndex y b))
    (hc' : 1 + ((c%2 : ℕ) : ℤ) ≤ g (isoIndex y c)) : 3 ≤ ∑ j, g j := by
  have eac : isoIndex y a ≠ isoIndex y c := by
    intro e
    have := isoIndex_eq hm (by omega) hc e
    omega
  by_cases eab : isoIndex y a = isoIndex y b
  · have := isoIndex_eq hm (by omega) (by omega) eab
    have es := isoSum2 h eac
    rw [eab] at es
    omega
  by_cases ebc : isoIndex y b = isoIndex y c
  · have := isoIndex_eq hm (by omega) hc ebc
    have es := isoSum2 h eac
    omega
  have es := isoSum3 h eab eac ebc
  omega

private def isoAxis (f : Grid m) (o : Bool) : Grid m := if o then Function.swap f else f
private def isoRow (x y : ZMod m) (o : Bool) (i : ℤ) : ZMod m :=
  (if o then y else x) + (i : ZMod m)
private def isoD (f : Grid m) (x y : ZMod m) (i j : ℤ) :=
  f (x+i) (y+j) = 1
private def isoH (r : ℕ) (f : Grid m) (x y : ZMod m) (o : Bool) (i : ℤ) :=
  high r (isoAxis f o) (isoRow x y o i) = 1
private def isoW (f : Grid m) (x y : ZMod m) (i j : ℤ) (t : Bool) :=
  (if t then (2:ℤ) else 1) ≤ wt f (x+i) (y+j)

omit [NeZero m] in
private lemma isoSwap (f : Grid m) (i j : ZMod m) :
    wt (Function.swap f) i j = wt f j i := by
  simp only [wt, Function.swap]
  ring

omit [NeZero m] in
private lemma isoEvent {f : Grid m} {x y : ZMod m} {o : Bool} {i : ℤ} {a : ℕ}
    (h : MOGrid.event (isoW f x y) o i a) :
    1 + ((a%2 : ℕ) : ℤ) ≤
      wt (isoAxis f o) (isoRow x y o i) (isoIndex (if o then x else y) a) := by
  have hd : a%2=0 ∨ a%2=1 := by omega
  cases o <;> rcases hd with hd | hd <;>
    simpa [MOGrid.event,isoW,isoAxis,isoRow,isoIndex,isoSwap,hd,-Int.natCast_ediv,← add_sub_assoc] using h

omit [NeZero m] in
private lemma isoRow_succ (x y : ZMod m) (o : Bool) (i : ℤ) :
    isoRow x y o (i+1) = isoRow x y o i + 1 := by
  simp [isoRow, add_assoc]

omit [NeZero m] in
private lemma isoRow_pred (x y : ZMod m) (o : Bool) (i : ℤ) :
    isoRow x y o (i-1) = isoRow x y o i - 1 := by
  simp [isoRow, add_sub_assoc]

private def isoAt (f : Grid m) (i j : ZMod m) : ℕ → ℤ
  | 0 => f i j
  | 1 => f i (j-1)
  | 2 => f i (j+1)
  | 3 => f (i-1) j
  | _ => f (i+1) j

omit [NeZero m] in
private lemma isoRead {f : Grid m} {x y : ZMod m} {i j : ℤ} {k : ℕ} (hk : k < 5)
    (h : MOGrid.cross (isoD f x y) i j k) : isoAt f (x+i) (y+j) k = 1 := by
  interval_cases k <;>
    simpa [MOGrid.cross, isoD, isoAt, add_sub_assoc, add_assoc] using h

omit [NeZero m] in
private lemma isoCost {f : Grid m} (hb : ∀ i j, 0 ≤ f i j)
    (i j : ZMod m) {s : Finset ℕ} (hs : s ⊆ range 5) :
    (∑ k ∈ s, isoAt f i j k) ≤ wt f i j + 1 := by
  have eq : wt f i j + 1 = ∑ k ∈ range 5, isoAt f i j k := by
    simp [sum_range_succ,isoAt,wt]
  rw [eq]
  apply sum_le_sum_of_subset_of_nonneg hs
  intro k _ _
  unfold isoAt
  split <;> exact hb _ _

theorem iso_local_law {f : Grid m} (R : Rows r f) (C : Rows r (Function.swap f))
    (x y : ZMod m) : MOGrid.LocalLaw (isoD f x y) (isoH r f x y) (isoW f x y) := by
  have hm : 21 ≤ m := by have := R.size; have := R.large; omega
  have hn : ∀ i j, 0 ≤ f i j := by intro i j; rcases R.bit i j with h|h <;> omega
  have hrows (o : Bool) : Rows r (isoAxis f o) := by
    cases o
    · exact R
    · exact C
  have pos (o : Bool) (i : ℤ) (a : ℕ) (ha : MOGrid.event (isoW f x y) o i a) :
      1 ≤ ∑ j, wt (isoAxis f o) (isoRow x y o i) j := by
    have hs := isoEvent ha
    let p := isoIndex (if o then x else y) a
    have he : wt (isoAxis f o) (isoRow x y o i) p ≤
        ∑ j, wt (isoAxis f o) (isoRow x y o i) j :=
      single_le_sum (fun j _ => (hrows o).cover _ j) (mem_univ _)
    dsimp [p] at he
    omega
  constructor
  · intro i j h0 h1 h2 h3 h4
    have hz : ∀ a b, f a b ≠ 1 → f a b = 0 := fun a b h => (R.bit a b).resolve_right h
    simp only [isoD, Int.cast_add, Int.cast_sub, Int.cast_one, ← add_sub_assoc,
      ← add_assoc] at h0 h1 h2 h3 h4
    have h := R.cover (x+i) (y+j)
    unfold wt at h
    rw [hz _ _ h0, hz _ _ h1, hz _ _ h2, hz _ _ h3, hz _ _ h4] at h
    omega
  · intro o i h0 h1
    unfold isoH at h0 h1
    rw [isoRow_succ] at h1
    have := (hrows o).isolated (isoRow x y o i)
    omega
  · intro i j a b hab hb ha' hb'
    have h := isoCost hn (x+i) (y+j) (s:={a,b}) (by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rw [mem_range]
      omega)
    simp [hab.ne, isoRead (hab.trans hb) ha', isoRead hb hb'] at h
    change 1 ≤ wt f (x+i) (y+j)
    omega
  · intro i j a b c hab hbc hc ha' hb' hc'
    have h := isoCost hn (x+i) (y+j) (s:={a,b,c}) (by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rw [mem_range]
      omega)
    simp [hab.ne, hbc.ne, (hab.trans hbc).ne, isoRead (hab.trans (hbc.trans hc)) ha',
      isoRead (hbc.trans hc) hb', isoRead hc hc'] at h
    change 2 ≤ wt f (x+i) (y+j)
    omega
  · intro o i a _ ha h0 h1
    unfold isoH at h0 h1
    rw [isoRow_pred] at h1
    have he := pos o i a ha
    rw [(hrows o).wsum] at he
    have := (hrows o).binary (isoRow x y o i)
    have := (hrows o).binary (isoRow x y o i - 1)
    have := (hrows o).binary (isoRow x y o i + 1)
    omega
  · intro o i a _ ha h0 h1
    unfold isoH at h0 h1
    rw [isoRow_succ] at h1
    have he := pos o i a ha
    rw [(hrows o).wsum] at he
    have := (hrows o).binary (isoRow x y o i)
    have := (hrows o).binary (isoRow x y o i - 1)
    have := (hrows o).binary (isoRow x y o i + 1)
    omega
  · intro o i a b hab hb ha' hb'
    have he := isoTwo hm ((hrows o).cover (isoRow x y o i)) hab hb
      (isoEvent ha') (isoEvent hb')
    rw [(hrows o).wsum] at he
    unfold isoH
    have := (hrows o).binary (isoRow x y o i)
    have := (hrows o).binary (isoRow x y o i - 1)
    have := (hrows o).binary (isoRow x y o i + 1)
    omega
  · intro o i a b c hab hbc hc ha' hb' hc'
    have he := isoThree hm ((hrows o).cover (isoRow x y o i)) hab hbc hc
      (isoEvent ha') (isoEvent hb') (isoEvent hc')
    rw [(hrows o).wsum] at he
    have := (hrows o).binary (isoRow x y o i)
    have := (hrows o).isolated (isoRow x y o i)
    have hprev := (hrows o).isolated (isoRow x y o i-1)
    rw [sub_add_cancel] at hprev
    omega

theorem indep_of_law_aux
    (noAdjacent : ∀ {D : ℤ → ℤ → Prop} {H : Bool → ℤ → Prop} {W : ℤ → ℤ → Bool → Prop},
      MOGrid.LocalLaw D H W → D 0 0 → D 0 1 → False)
    {f : Grid m} (R : Rows r f) (C : Rows r (Function.swap f)) : Indep f := by
  intro x y
  by_contra! h
  have hb0 := R.bit x y
  have hb1 := R.bit x (y+1)
  apply noAdjacent (iso_local_law R C x y)
  · simp [isoD]
    omega
  · simp [isoD]
    omega

end TorusIso

namespace TorusIso
open Finset
variable {m r : ℕ} [NeZero m] {f : Grid m}

private theorem ls_nn (R : Rows r f) (i j : ZMod m) : 0 ≤ f i j := by
  rcases R.bit i j with h | h <;> omega

private theorem ls_hbound (R : Rows r f) (i : ZMod m) : high r f i ≤ 1 := by
  rcases R.binary i with h | h <;> omega

private theorem ls_wpair (R : Rows r f) {i : ZMod m} (hl : high r f i = 0)
    {j k : ZMod m} (hne : j ≠ k) : wt f i j + wt f i k ≤ 1 := by
  have h : ∑ x ∈ ({j, k} : Finset (ZMod m)), wt f i x ≤ ∑ x, wt f i x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => R.cover i x)
  rw [R.wsum, hl] at h
  simp only [sum_insert (show j ∉ ({k} : Finset (ZMod m)) by simp [hne]), sum_singleton] at h
  have := ls_hbound R (i-1)
  have := ls_hbound R (i+1)
  linarith

private theorem ls_off (R : Rows r f) {n : ℕ} (hn : 0 < n) (h : n ≤ 3) :
    (n : ZMod m) ≠ 0 := by
  have hs := R.size
  have hl := R.large
  exact fun he => Nat.not_dvd_of_pos_of_lt hn (by omega : n < m)
    ((ZMod.natCast_eq_zero_iff n m).mp he)

private theorem ls_off1 (R : Rows r f) : (1 : ZMod m) ≠ 0 := by
  simpa using ls_off R (n := 1) (by decide) (by decide)

private theorem ls_off2 (R : Rows r f) : (2 : ZMod m) ≠ 0 := by
  simpa using ls_off R (n := 2) (by decide) (by decide)

private theorem ls_midwt (R : Rows r f) {i j : ZMod m} (hp : Pmid f i j) :
    1 ≤ wt f i j := by
  unfold wt
  rw [hp.1, hp.2]
  linarith [ls_nn R i j, ls_nn R (i-1) j, ls_nn R (i+1) j]

private theorem ls_unique (R : Rows r f) {i j k : ZMod m} (hl : high r f i = 0)
    (hp : Pmid f i j) (hq : Pmid f i k) : j = k := by
  by_contra hn
  linarith only [ls_midwt R hp, ls_midwt R hq, ls_wpair R hl hn]

private theorem ls_forced (R : Rows r f) {i j : ZMod m} (hl : high r f i = 0)
    (hp : Pmid f i j) :
    high r f (i-1) = 1 ∧ high r f (i+1) = 1 ∧ wt f i j = 1 ∧
    ∀ k : ZMod m, k ≠ j → wt f i k = 0 := by
  have h : wt f i j ≤ ∑ x, wt f i x :=
    single_le_sum (f := fun x => wt f i x) (fun x _ => R.cover i x) (mem_univ j)
  rw [R.wsum, hl] at h
  have hm := ls_midwt R hp
  have hu := ls_hbound R (i-1)
  have hv := ls_hbound R (i+1)
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k hk
  linarith only [R.cover i k, ls_wpair R hl hk, hm]

private theorem ls_cover (R : Rows r f) (i j : ZMod m) :
    2 ≤ (f (i-1) (j-1) + f (i+1) (j-1)) + (f (i-1) j + f (i+1) j) +
      (f (i-1) (j+1) + f (i+1) (j+1)) + 2*f i j + f (i-2) j + f (i+2) j := by
  have a := R.cover (i-1) j
  have b := R.cover (i+1) j
  unfold wt at a b
  rw [show i-1-1 = i-2 by ring, sub_add_cancel] at a
  rw [show i+1+1 = i+2 by ring, add_sub_cancel_right] at b
  linarith only [a,b]

omit [NeZero m] in
private theorem ls_sub {x a : ZMod m} (h : a ≠ 0) : x-a ≠ x := by
  intro e
  apply h
  calc
    a = x - (x-a) := by ring
    _ = 0 := by rw [e, sub_self]

omit [NeZero m] in
private theorem ls_add {x a : ZMod m} (h : a ≠ 0) : x+a ≠ x := by
  intro e
  apply h
  calc
    a = (x+a) - x := by ring
    _ = 0 := by rw [e, sub_self]

private theorem ls_sides (R : Rows r f) {i j : ZMod m} (hl : high r f i = 0)
    (hp : Pmid f i j) :
    high r f (i-2) = 0 ∧ high r f (i+2) = 0 ∧
    f (i-2) j = 1 ∧ f (i+2) j = 1 ∧
    1 ≤ f (i-2) (j-2) + f (i+2) (j-2) ∧
    1 ≤ f (i-2) (j+2) + f (i+2) (j+2) := by
  obtain ⟨hm,hp1,hw,h0⟩ := ls_forced R hl hp
  have hd : high r f (i-2) = 0 := by
    have z := R.isolated (i-2)
    rw [show i-2+1 = i-1 by ring] at z
    rcases R.binary (i-2) with h|h <;> omega
  have hu : high r f (i+2) = 0 := by
    have z := R.isolated (i+1)
    rw [show i+1+1 = i+2 by ring] at z
    rcases R.binary (i+2) with h|h <;> omega
  have core : f i j = 0 ∧ f (i-1) j + f (i+1) j = 0 := by
    unfold wt at hw
    rw [hp.1,hp.2] at hw
    have a := ls_nn R i j
    have b := ls_nn R (i-1) j
    have c := ls_nn R (i+1) j
    omega
  have bare (k : ZMod m) (h : k ≠ j)
      (ha : 1 ≤ f i k + f i (k-1) + f i (k+1)) :
      f (i-1) k + f (i+1) k = 0 := by
    have hb := h0 k h
    unfold wt at hb
    linarith only [ha,hb,ls_nn R (i-1) k,ls_nn R (i+1) k]
  have off (k : ZMod m) (h : k ≠ j) :
      f (i-1) k + f (i+1) k ≤ 1 := by
    have hb := h0 k h
    unfold wt at hb
    linarith only [hb,ls_nn R i k,ls_nn R i (k-1),ls_nn R i (k+1)]
  have b1 := bare (j-1) (ls_sub (ls_off1 R))
    (by linarith only [hp.1,ls_nn R i (j-1-1),ls_nn R i (j-1+1)])
  have c1 := bare (j+1) (ls_add (ls_off1 R))
    (by linarith only [hp.2,ls_nn R i (j+1-1),ls_nn R i (j+1+1)])
  have b2 := bare (j-2) (ls_sub (ls_off2 R))
    (by rw [show j-2+1 = j-1 by ring]; linarith only [hp.1,ls_nn R i (j-2),ls_nn R i (j-2-1)])
  have c2 := bare (j+2) (ls_add (ls_off2 R))
    (by rw [show j+2-1 = j+1 by ring]; linarith only [hp.2,ls_nn R i (j+2),ls_nn R i (j+2+1)])
  have h3 : (3 : ZMod m) ≠ 0 := by
    simpa using ls_off R (n := 3) (by decide) (by decide)
  have both : 2 ≤ f (i-2) j + f (i+2) j := by
    linarith only [ls_cover R i j, core.1, core.2, b1, c1]
  have u := R.bit (i-2) j
  have v := R.bit (i+2) j
  refine ⟨hd,hu,by omega, by omega, ?_, ?_⟩
  · have w := h0 (j-2) (ls_sub (ls_off2 R))
    unfold wt at w
    rw [show j-2+1 = j-1 by ring] at w
    have cov := ls_cover R i (j-2)
    rw [show j-2+1 = j-1 by ring, show j-2-1 = j-3 by ring] at cov
    linarith only [w,hp.1,ls_nn R i (j-2-1),cov,off (j-3) (ls_sub h3),b2,b1]
  · have w := h0 (j+2) (ls_add (ls_off2 R))
    unfold wt at w
    rw [show j+2-1 = j+1 by ring] at w
    have cov := ls_cover R i (j+2)
    rw [show j+2-1 = j+1 by ring, show j+2+1 = j+3 by ring] at cov
    linarith only [w,hp.2,ls_nn R i (j+2+1),cov,off (j+3) (ls_add h3),c2,c1]

private def ls_pair (r : ℕ) (f : Grid m) (i j : ZMod m) : Prop :=
  high r f i = 0 ∧ Pmid f i j

private theorem ls_move (R : Rows r f) {i j : ZMod m} (h : ls_pair r f i j) :
    (ls_pair r f (i-2) (j-1) ∧ ls_pair r f (i+2) (j+1)) ∨
    (ls_pair r f (i+2) (j-1) ∧ ls_pair r f (i-2) (j+1)) := by
  obtain ⟨hd,hu,h1,h2,hl,hr⟩ := ls_sides R h.1 h.2
  have hl' : ls_pair r f (i-2) (j-1) ∨ ls_pair r f (i+2) (j-1) := by
    unfold ls_pair Pmid
    rw [show j-1-1 = j-2 by ring, sub_add_cancel]
    have a := R.bit (i-2) (j-2)
    have b := R.bit (i+2) (j-2)
    omega
  have hr' : ls_pair r f (i-2) (j+1) ∨ ls_pair r f (i+2) (j+1) := by
    unfold ls_pair Pmid
    rw [show j+1+1 = j+2 by ring, add_sub_cancel_right]
    have a := R.bit (i-2) (j+2)
    have b := R.bit (i+2) (j+2)
    omega
  have ne : j-1 ≠ j+1 := by
    intro he
    apply ls_off2 R
    calc
      (2 : ZMod m) = (j+1) - (j-1) := by ring
      _ = 0 := by rw [he, sub_self]
  rcases hl' with a | a <;> rcases hr' with b | b
  · exact (ne (ls_unique R hd a.2 b.2)).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · exact (ne (ls_unique R hu a.2 b.2)).elim

private theorem ls_step (R : Rows r f) {i j d : ZMod m} (hd : d = 2 ∨ d = -2)
    (h : ls_pair r f i j) (h' : ls_pair r f (i+d) (j+1)) :
    ls_pair r f (i+d+d) (j+1+1) := by
  have bad : ¬ ls_pair r f i (j+1+1) := by
    intro hx
    have he := ls_unique R h.1 hx.2 h.2
    rw [show j+1+1 = j+2 by ring] at he
    exact ls_add (ls_off2 R) he
  have move := ls_move R h'
  rcases hd with rfl | rfl
  · rw [add_sub_cancel_right,add_sub_cancel_right] at move
    exact move.elim (fun a => a.2) (fun b => (bad b.2).elim)
  · rw [show i + -2 + 2 = i by ring, show i + -2 - 2 = i + -2 + -2 by ring,
      add_sub_cancel_right] at move
    exact move.elim (fun a => (bad a.2).elim) (fun b => b.2)

private theorem ls_no_mid (R : Rows r f) {i : ZMod m} (hl : high r f i = 0)
    (j : ZMod m) : ¬ Pmid f i j := by
  intro hm
  have h : ls_pair r f i j := ⟨hl,hm⟩
  obtain ⟨d,hd,h1⟩ : ∃ d : ZMod m, (d = 2 ∨ d = -2) ∧ ls_pair r f (i+d) (j+1) := by
    rcases ls_move R h with a | b
    · exact ⟨2, Or.inl rfl, a.2⟩
    · exact ⟨-2, Or.inr rfl, by simpa only [sub_eq_add_neg] using b.2⟩
  have trace (n : ℕ) : ls_pair r f (i+n*d) (j+n) ∧
      ls_pair r f (i+n*d+d) (j+n+1) := by
    induction n with
    | zero => simpa using And.intro h h1
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc i,← add_assoc j]
      exact ⟨ih.2,ls_step R hd ih.1 ih.2⟩
  let n := m / 2
  have hn : 0 < n ∧ n < m := by
    have hs := R.size
    have hr := R.large
    dsimp [n]
    omega
  have hnz : (n : ZMod m) ≠ 0 := by
    intro he
    exact Nat.not_dvd_of_pos_of_lt hn.1 hn.2 ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have last := (trace n).1
  have cases : n*2=m ∨ n*2+1=m := by dsimp [n]; omega
  rcases cases with ev | od
  · have he : (n : ZMod m)*2 = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self] using
        congrArg (Nat.cast : ℕ → ZMod m) ev
    have d0 : (n : ZMod m)*d = 0 := by
      rcases hd with rfl | rfl
      · exact he
      · rw [mul_neg,he,neg_zero]
    rw [d0,add_zero] at last
    exact ls_add hnz (ls_unique R hl last.2 hm)
  · have he : (n : ZMod m)*2 + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod m) od
    obtain ⟨ha,hb,_⟩ := ls_forced R hl hm
    have z := last.1
    rcases hd with rfl | rfl
    · have t : i + (n : ZMod m)*2 = i-1 := by
        calc
          _ = i - 1 + (n*2+1) := by ring
          _ = _ := by rw [he,add_zero]
      rw [t,ha] at z
      contradiction
    · have t : i + (n : ZMod m)*(-2) = i+1 := by
        calc
          _ = i + 1 - (n*2+1) := by ring
          _ = _ := by rw [he,sub_zero]
      rw [t,hb] at z
      contradiction

private theorem ls_gap3 (R : Rows r f) (I : Indep f) (J : Indep (Function.swap f))
    {i : ZMod m} (hl : high r f i = 0) (j : ZMod m) :
    f i j + f i (j+3) ≤ 1 := by
  by_contra bad
  have h0 : f i j = 1 := by
    rcases R.bit i (j+3) with h|h <;> rcases R.bit i j with h'|h' <;> omega
  have h3 : f i (j+3) = 1 := by
    rcases R.bit i (j+3) with h|h <;> omega
  have s1 : j+1+1 = j+2 := by ring
  have s2 : j+2-1 = j+1 := by ring
  have s3 : j+2+1 = j+3 := by ring
  have zero1 : f i (j+1) = 0 := by
    linarith only [I i j,h0,ls_nn R i (j+1)]
  have zero2 : f i (j+2) = 0 := by
    have := I i (j+2)
    rw [s3] at this
    linarith only [this,h3,ls_nn R i (j+2)]
  have ne : j+1 ≠ j+2 := by
    rw [← s1]
    exact (ls_add (ls_off1 R)).symm
  have small := ls_wpair R hl ne
  unfold wt at small
  rw [s1,s2,s3,add_sub_cancel_right] at small
  have a := R.cover (i-1) (j+1)
  have b := R.cover (i-1) (j+2)
  have c := R.cover (i+1) (j+1)
  have d := R.cover (i+1) (j+2)
  have u := I (i-2) (j+1)
  have v := I (i+2) (j+1)
  have u0 := J j (i-1)
  have u3 := J (j+3) (i-1)
  have v0 := J j i
  have v3 := J (j+3) i
  simp only [Function.swap, sub_add_cancel] at u0 u3 v0 v3
  simp only [wt, s1,s2,s3, add_sub_cancel_right,sub_add_cancel,
    show i-1-1 = i-2 by ring, show i+1+1 = i+2 by ring] at a b c d
  rw [s1] at u v
  have lower : 1 ≤ 2*(f (i-1) (j+1) + f (i-1) (j+2)) := by
    linarith only [a,b,u,u0,u3,zero1,zero2,h0,h3]
  have upper : 1 ≤ 2*(f (i+1) (j+1) + f (i+1) (j+2)) := by
    linarith only [c,d,v,v0,v3,zero1,zero2,h0,h3]
  omega

theorem low_sep (R : Rows r f) (I : Indep f) (J : Indep (Function.swap f)) : LowSep r f := by
  intro i hl j
  have gap (k : ZMod m) : f i k + f i (k+2) ≤ 1 := by
    have hn := ls_no_mid R hl (k+1)
    unfold Pmid at hn
    rw [add_sub_cancel_right, show k+1+1 = k+2 by ring] at hn
    have a := R.bit i k
    have b := R.bit i (k+2)
    omega
  have g1 := I i (j+1)
  have g2 := I i (j+2)
  have g3 := gap (j+1)
  rw [show j+1+1 = j+2 by ring] at g1
  rw [show j+2+1 = j+3 by ring] at g2
  rw [show j+1+2 = j+3 by ring] at g3
  have g0 := I i j
  have g4 := gap j
  have g5 := ls_gap3 R I J hl j
  omega


end TorusIso

namespace TorusIso

private structure IsoNear (D : ℤ → ℤ → Prop) (H : ℤ → Prop) : Prop where
  cover (i j : ℤ) : (¬ D i j) → (¬ D i (j-1)) → (¬ D i (j+1)) →
    (¬ D (i-1) j) → (¬ D (i+1) j) → False
  separate (i : ℤ) : H i → H (i+1) → False
  horiz (i j : ℤ) : D i j → D i (j+1) → False
  vert (i j : ℤ) : D i j → D (i+1) j → False
  no3 (i j : ℤ) : D i j → D i (j+3) → False
  pHigh (i j : ℤ) : D i j → D i (j+2) → (¬ H i) → False
  uniqueP (i a b : ℤ) : -8 ≤ a → a < b → b ≤ 8 →
    D i (a-1) → D i (a+1) → D i (b-1) → D i (b+1) → False
  uniqueQ (i a b : ℤ) : -8 ≤ a → a < b → b ≤ 8 →
    D i (a-2) → (¬ D i a) → D i (a+2) →
    D i (b-2) → (¬ D i b) → D i (b+2) → H i → False

private def IsoDir (D : ℤ → ℤ → Prop) (e s : ℤ) : Prop :=
  (D (2*e) 0 ∧ D (2*e) (2*s)) ∨
    (¬ D 0 (3*s)) ∧ D 0 (5*s) ∧
       ((D (2*e) (4*s) ∧ D (2*e) (6*s) ∧ D (2*e) 0 ∧ ¬ D (2*e) (2*s)) ∨
        (D (3*e) (2*s) ∧ D (3*e) (4*s) ∧ D (3*e) (-2*s) ∧ ¬ D (3*e) 0))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem isoTransitionCore {D : ℤ → ℤ → Prop} {H : ℤ → Prop}
    (g : IsoNear D H) (h0 : H 0) (dm : D 0 (-1)) (dp : D 0 1)
    (nc0 : ¬ D 1 0) (nc1 : ¬ D (-1) 0) :
    (IsoDir D 1 1 ∧ IsoDir D (-1) (-1)) ∨
    (IsoDir D 1 (-1) ∧ IsoDir D (-1) 1) :=
  Classical.byContradiction fun bad =>

  have b0 : D 2 0 → D 2 2 → D (Int.negSucc 1) 0 → D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun x0 x1 x2 x3 => bad (.inl ⟨.inl ⟨x0, x1⟩, .inl ⟨x2, x3⟩⟩)
  have b1 : D 2 0 → D 2 2 → ¬ D 0 (Int.negSucc 2) → D 0 (Int.negSucc 4) → D (Int.negSucc 1) (Int.negSucc 3) → D (Int.negSucc 1) (Int.negSucc 5) → D (Int.negSucc 1) 0 → ¬ D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 => bad (.inl ⟨.inl ⟨x0, x1⟩, .inr ⟨x2, x3, .inl ⟨x4, x5, x6, x7⟩⟩⟩)
  have b2 : D 2 0 → D 2 2 → ¬ D 0 (Int.negSucc 2) → D 0 (Int.negSucc 4) → D (Int.negSucc 2) (Int.negSucc 1) → D (Int.negSucc 2) (Int.negSucc 3) → D (Int.negSucc 2) 2 → ¬ D (Int.negSucc 2) 0 → False :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 => bad (.inl ⟨.inl ⟨x0, x1⟩, .inr ⟨x2, x3, .inr ⟨x4, x5, x6, x7⟩⟩⟩)
  have b3 : ¬ D 0 3 → D 0 5 → D 2 4 → D 2 6 → D 2 0 → ¬ D 2 2 → D (Int.negSucc 1) 0 → D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 => bad (.inl ⟨.inr ⟨x0, x1, .inl ⟨x2, x3, x4, x5⟩⟩, .inl ⟨x6, x7⟩⟩)
  have b4 : ¬ D 0 3 → D 0 5 → D 3 2 → D 3 4 → D 3 (Int.negSucc 1) → ¬ D 3 0 → D (Int.negSucc 1) 0 → D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 => bad (.inl ⟨.inr ⟨x0, x1, .inr ⟨x2, x3, x4, x5⟩⟩, .inl ⟨x6, x7⟩⟩)
  have b5 : D 2 0 → D 2 (Int.negSucc 1) → D (Int.negSucc 1) 0 → D (Int.negSucc 1) 2 → False :=
    fun x0 x1 x2 x3 => bad (.inr ⟨.inl ⟨x0, x1⟩, .inl ⟨x2, x3⟩⟩)
  have b6 : D 2 0 → D 2 (Int.negSucc 1) → ¬ D 0 3 → D 0 5 → D (Int.negSucc 1) 4 → D (Int.negSucc 1) 6 → D (Int.negSucc 1) 0 → ¬ D (Int.negSucc 1) 2 → False :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 => bad (.inr ⟨.inl ⟨x0, x1⟩, .inr ⟨x2, x3, .inl ⟨x4, x5, x6, x7⟩⟩⟩)
  have b7 : D 2 0 → D 2 (Int.negSucc 1) → ¬ D 0 3 → D 0 5 → D (Int.negSucc 2) 2 → D (Int.negSucc 2) 4 → D (Int.negSucc 2) (Int.negSucc 1) → ¬ D (Int.negSucc 2) 0 → False :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 => bad (.inr ⟨.inl ⟨x0, x1⟩, .inr ⟨x2, x3, .inr ⟨x4, x5, x6, x7⟩⟩⟩)
  have b8 : ¬ D 0 (Int.negSucc 2) → D 0 (Int.negSucc 4) → D 2 (Int.negSucc 3) → D 2 (Int.negSucc 5) → D 2 0 → ¬ D 2 (Int.negSucc 1) → D (Int.negSucc 1) 0 → D (Int.negSucc 1) 2 → False :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 => bad (.inr ⟨.inr ⟨x0, x1, .inl ⟨x2, x3, x4, x5⟩⟩, .inl ⟨x6, x7⟩⟩)
  have b9 : ¬ D 0 (Int.negSucc 2) → D 0 (Int.negSucc 4) → D 3 (Int.negSucc 1) → D 3 (Int.negSucc 3) → D 3 2 → ¬ D 3 0 → D (Int.negSucc 1) 0 → D (Int.negSucc 1) 2 → False :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 => bad (.inr ⟨.inr ⟨x0, x1, .inr ⟨x2, x3, x4, x5⟩⟩, .inl ⟨x6, x7⟩⟩)
  have q0 : D (Int.negSucc 1) (Int.negSucc 1) → D (Int.negSucc 1) 0 → D (Int.negSucc 1) 2 → False :=
    fun hh0 hh1 hh2 =>
    g.uniqueP (Int.negSucc 1) (Int.negSucc 0) 1 (by decide) (by decide) (by decide) hh0 hh1 hh1 hh2
  have q1 : D 0 (Int.negSucc 2) → D 0 (Int.negSucc 0) → D 0 1 → False :=
    fun hh0 hh1 hh2 =>
    g.uniqueP 0 (Int.negSucc 1) 0 (by decide) (by decide) (by decide) hh0 hh1 hh1 hh2
  have q2 : D 0 (Int.negSucc 0) → D 0 1 → D 0 3 → False :=
    fun hh0 hh1 hh2 =>
    g.uniqueP 0 0 2 (by decide) (by decide) (by decide) hh0 hh1 hh1 hh2
  have q3 : D 0 (Int.negSucc 8) → ¬ D 0 (Int.negSucc 6) → D 0 (Int.negSucc 4) → ¬ D 0 (Int.negSucc 2) → D 0 (Int.negSucc 0) → H 0 → False :=
    fun hh0 hh1 hh2 hh3 hh4 hh5 =>
    g.uniqueQ 0 (Int.negSucc 6) (Int.negSucc 2) (by decide) (by decide) (by decide) hh0 hh1 hh2 hh2 hh3 hh4 hh5
  have q4 : D 0 1 → ¬ D 0 3 → D 0 5 → ¬ D 0 7 → D 0 9 → H 0 → False :=
    fun hh0 hh1 hh2 hh3 hh4 hh5 =>
    g.uniqueQ 0 3 7 (by decide) (by decide) (by decide) hh0 hh1 hh2 hh2 hh3 hh4 hh5
  have q5 : D 2 (Int.negSucc 1) → D 2 0 → D 2 2 → False :=
    fun hh0 hh1 hh2 =>
    g.uniqueP 2 (Int.negSucc 0) 1 (by decide) (by decide) (by decide) hh0 hh1 hh1 hh2
  have q6 : H (Int.negSucc 0) → False :=
    fun hh0 =>
    g.separate (Int.negSucc 0) hh0 h0
  have q7 : H 1 → False :=
    fun hh0 =>
    g.separate 0 h0 hh0
  have q8 : D (Int.negSucc 0) (Int.negSucc 0) → False :=
    fun hh0 =>
    g.vert (Int.negSucc 0) (Int.negSucc 0) hh0 dm
  have q9 : D 0 (Int.negSucc 3) → False :=
    fun hh0 =>
    g.no3 0 (Int.negSucc 3) hh0 dm
  have q10 : D 0 (Int.negSucc 1) → False :=
    fun hh0 =>
    g.horiz 0 (Int.negSucc 1) hh0 dm
  have q11 : D 1 (Int.negSucc 0) → False :=
    fun hh0 =>
    g.vert 0 (Int.negSucc 0) dm hh0
  have q12 : D 0 0 → False :=
    fun hh0 =>
    g.horiz 0 (Int.negSucc 0) dm hh0
  have q13 : D 0 2 → False :=
    fun hh0 =>
    g.no3 0 (Int.negSucc 0) dm hh0
  have q14 : D (Int.negSucc 0) 1 → False :=
    fun hh0 =>
    g.vert (Int.negSucc 0) 1 hh0 dp
  have q15 : D 1 1 → False :=
    fun hh0 =>
    g.vert 0 1 dp hh0
  have q16 : D 0 4 → False :=
    fun hh0 =>
    g.no3 0 1 dp hh0
  have q17 : D 0 3 → False :=
    fun hh0 =>
    q2 dm dp hh0
  have q18 : D 0 (Int.negSucc 2) → False :=
    fun hh0 =>
    q1 hh0 dm dp
  have q19 : ¬ D 2 0 → False :=
    fun hh0 =>
    g.cover 1 0 nc0 q11 q15 q12 hh0
  have q20 : D 2 (Int.negSucc 2) → False :=
    fun hh0 =>
    g.no3 2 (Int.negSucc 2) hh0 (Classical.byContradiction q19)
  have q21 : D 2 (Int.negSucc 0) → False :=
    fun hh0 =>
    g.horiz 2 (Int.negSucc 0) hh0 (Classical.byContradiction q19)
  have q22 : D 3 0 → False :=
    fun hh0 =>
    g.vert 2 0 (Classical.byContradiction q19) hh0
  have q23 : D 2 1 → False :=
    fun hh0 =>
    g.horiz 2 0 (Classical.byContradiction q19) hh0
  have q24 : D 2 3 → False :=
    fun hh0 =>
    g.no3 2 0 (Classical.byContradiction q19) hh0
  have q25 : ¬ D (Int.negSucc 1) 0 → False :=
    fun hh0 =>
    g.cover (Int.negSucc 0) 0 nc1 q8 q14 hh0 q12
  have q26 : D (Int.negSucc 2) 0 → False :=
    fun hh0 =>
    g.vert (Int.negSucc 2) 0 hh0 (Classical.byContradiction q25)
  have q27 : D (Int.negSucc 1) (Int.negSucc 2) → False :=
    fun hh0 =>
    g.no3 (Int.negSucc 1) (Int.negSucc 2) hh0 (Classical.byContradiction q25)
  have q28 : D (Int.negSucc 1) (Int.negSucc 0) → False :=
    fun hh0 =>
    g.horiz (Int.negSucc 1) (Int.negSucc 0) hh0 (Classical.byContradiction q25)
  have q29 : D (Int.negSucc 1) 1 → False :=
    fun hh0 =>
    g.horiz (Int.negSucc 1) 0 (Classical.byContradiction q25) hh0
  have q30 : D (Int.negSucc 1) 3 → False :=
    fun hh0 =>
    g.no3 (Int.negSucc 1) 0 (Classical.byContradiction q25) hh0
  have q31 : D 2 2 → D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun hh0 hh1 =>
    b0 (Classical.byContradiction q19) hh0 (Classical.byContradiction q25) hh1
  have q32 : D 2 2 → D 0 (Int.negSucc 4) → D (Int.negSucc 1) (Int.negSucc 3) → D (Int.negSucc 1) (Int.negSucc 5) → ¬ D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun hh0 hh1 hh2 hh3 hh4 =>
    b1 (Classical.byContradiction q19) hh0 q18 hh1 hh2 hh3 (Classical.byContradiction q25) hh4
  have q33 : D 2 2 → D 0 (Int.negSucc 4) → D (Int.negSucc 2) (Int.negSucc 1) → D (Int.negSucc 2) (Int.negSucc 3) → D (Int.negSucc 2) 2 → False :=
    fun hh0 hh1 hh2 hh3 hh4 =>
    b2 (Classical.byContradiction q19) hh0 q18 hh1 hh2 hh3 hh4 q26
  have q34 : D 0 5 → D 2 4 → D 2 6 → ¬ D 2 2 → D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun hh0 hh1 hh2 hh3 hh4 =>
    b3 q17 hh0 hh1 hh2 (Classical.byContradiction q19) hh3 (Classical.byContradiction q25) hh4
  have q35 : D 0 5 → D 3 2 → D 3 4 → D 3 (Int.negSucc 1) → D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun hh0 hh1 hh2 hh3 hh4 =>
    b4 q17 hh0 hh1 hh2 hh3 q22 (Classical.byContradiction q25) hh4
  have q36 : D 2 (Int.negSucc 1) → D (Int.negSucc 1) 2 → False :=
    fun hh0 hh1 =>
    b5 (Classical.byContradiction q19) hh0 (Classical.byContradiction q25) hh1
  have q37 : D 2 (Int.negSucc 1) → D 0 5 → D (Int.negSucc 1) 4 → D (Int.negSucc 1) 6 → ¬ D (Int.negSucc 1) 2 → False :=
    fun hh0 hh1 hh2 hh3 hh4 =>
    b6 (Classical.byContradiction q19) hh0 q17 hh1 hh2 hh3 (Classical.byContradiction q25) hh4
  have q38 : D 2 (Int.negSucc 1) → D 0 5 → D (Int.negSucc 2) 2 → D (Int.negSucc 2) 4 → D (Int.negSucc 2) (Int.negSucc 1) → False :=
    fun hh0 hh1 hh2 hh3 hh4 =>
    b7 (Classical.byContradiction q19) hh0 q17 hh1 hh2 hh3 hh4 q26
  have q39 : D 0 (Int.negSucc 4) → D 2 (Int.negSucc 3) → D 2 (Int.negSucc 5) → ¬ D 2 (Int.negSucc 1) → D (Int.negSucc 1) 2 → False :=
    fun hh0 hh1 hh2 hh3 hh4 =>
    b8 q18 hh0 hh1 hh2 (Classical.byContradiction q19) hh3 (Classical.byContradiction q25) hh4
  have q40 : D 0 (Int.negSucc 4) → D 3 (Int.negSucc 1) → D 3 (Int.negSucc 3) → D 3 2 → D (Int.negSucc 1) 2 → False :=
    fun hh0 hh1 hh2 hh3 hh4 =>
    b9 q18 hh0 hh1 hh2 hh3 q22 (Classical.byContradiction q25) hh4
  have q41 : D 1 5 → ¬ D 2 2 → False :=
    fun hh0 hh1 =>
    g.cover 1 2 (fun z => g.no3 1 2 z hh0) q15 (fun z => g.pHigh 1 3 z hh0 q7) q13 hh1
  have q42 : ¬ D 1 6 → ¬ D 1 7 → ¬ D 1 5 → ¬ D 1 8 → ¬ D 2 6 → ¬ D 2 7 → False :=
    fun hh0 hh1 hh2 hh3 hh4 hh5 =>
    g.horiz 0 6 (Classical.byContradiction (fun z => g.cover 1 6 hh0 hh2 hh1 z hh4)) (Classical.byContradiction (fun z => g.cover 1 7 hh1 hh0 hh3 z hh5))
  have q43 : ¬ D 1 7 → ¬ D 1 5 → ¬ D 1 8 → ¬ D 2 6 → ¬ D 2 7 → ¬ D 1 4 → False :=
    fun hh0 hh1 hh2 hh3 hh4 hh5 =>
    have t6 : D 1 6 := Classical.byContradiction (fun z => q42 z hh0 hh1 hh2 hh3 hh4)
    have t11 : D 0 5 := Classical.byContradiction (fun z => g.cover 0 4 q16 q17 z (g.horiz (Int.negSucc 0) 3 (Classical.byContradiction (fun z => g.cover 0 3 q17 q13 q16 z (fun z => g.no3 1 3 z t6)))) hh5)
    have t12 : ¬ D 0 8 := g.no3 0 5 t11
    have t13 : ¬ D 0 7 := g.uniqueP 0 0 6 (by decide) (by decide) (by decide) dm dp t11
    g.cover 0 8 t12 t13 (fun z => q4 dp q17 t11 t13 z h0) (g.horiz (Int.negSucc 0) 7 (Classical.byContradiction (fun z => g.cover 0 7 t13 (fun z => g.vert 0 6 z t6) t12 z hh0))) hh2
  have q44 : D (Int.negSucc 0) 3 → ¬ H (Int.negSucc 2) → ¬ D (Int.negSucc 1) 4 → ¬ D (Int.negSucc 1) 2 → ¬ D (Int.negSucc 1) 5 → False :=
    fun hh0 hh1 hh2 hh3 hh4 =>
    g.pHigh (Int.negSucc 2) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 2 hh3 q29 q30 z (fun z => g.horiz (Int.negSucc 0) 2 z hh0))) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 4 hh2 q30 hh4 z (g.horiz (Int.negSucc 0) 3 hh0))) hh1
  have q45 : D (Int.negSucc 0) (Int.negSucc 3) → ¬ D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun hh0 hh1 =>
    g.cover (Int.negSucc 0) (Int.negSucc 1) (fun z => g.pHigh (Int.negSucc 0) (Int.negSucc 3) hh0 z q6) (g.horiz (Int.negSucc 0) (Int.negSucc 3) hh0) q8 hh1 q10
  have q46 : D 1 (Int.negSucc 3) → ¬ D 2 (Int.negSucc 1) → False :=
    fun hh0 hh1 =>
    g.cover 1 (Int.negSucc 1) (fun z => g.pHigh 1 (Int.negSucc 3) hh0 z q7) (g.horiz 1 (Int.negSucc 3) hh0) q11 q10 hh1
  have q47 : ¬ D 1 8 → D 2 4 → ¬ D 2 6 → D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun hh0 hh1 hh2 hh3 =>
    have t3 : D (Int.negSucc 1) 0 := Classical.byContradiction q25
    have t10 : ¬ D 1 4 := fun z => g.vert 1 4 z hh1
    have t12 : ¬ D 1 5 := fun z => q41 z (fun z => q31 z hh3)
    have t15 : ¬ D (Int.negSucc 1) 2 := q0 hh3 t3
    have t16 : D 1 7 := Classical.byContradiction (fun z => q43 z t12 hh0 hh2 (g.no3 2 4 hh1) t10)
    have t17 : ¬ D 0 7 := fun z => g.vert 0 7 z t16
    have t19 : D 0 5 := Classical.byContradiction (fun z => g.cover 1 5 t12 t10 (fun z => g.horiz 1 6 z t16) z (g.horiz 2 4 hh1))
    have t20 : ¬ D (Int.negSucc 0) 5 := fun z => g.vert (Int.negSucc 0) 5 z t19
    have t24 : D (Int.negSucc 0) 8 := Classical.byContradiction (fun z => g.cover 0 8 (g.no3 0 5 t19) t17 (fun z => q4 dp q17 t19 t17 z h0) z hh0)
    have t27 : D (Int.negSucc 1) 6 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 6 (fun z => g.pHigh (Int.negSucc 0) 6 z t24 q6) t20 (fun z => g.horiz (Int.negSucc 0) 7 z t24) z (g.horiz 0 5 t19))
    have t29 : ¬ D (Int.negSucc 1) 4 := fun z => g.uniqueP (Int.negSucc 1) (Int.negSucc 0) 5 (by decide) (by decide) (by decide) hh3 t3 z t27
    have t30 : ¬ D (Int.negSucc 0) 3 := fun z => q44 z (fun z => g.separate (Int.negSucc 2) z (Classical.byContradiction (g.pHigh (Int.negSucc 1) (Int.negSucc 1) hh3 t3))) t29 t15 (fun z => g.horiz (Int.negSucc 1) 5 z t27)
    g.pHigh (Int.negSucc 0) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 z q14 t30 t15 q13)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 4 z t30 t20 t29 q16)) q6
  have q48 : D 2 4 → ¬ D 2 6 → D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun hh0 hh1 hh2 =>
    have t2 : ¬ D 1 5 := fun z => q41 z (fun z => q31 z hh2)
    have t5 : D 1 8 := Classical.byContradiction (fun z => q47 z hh0 hh1 hh2)
    have t6 : ¬ D 1 6 := fun z => g.pHigh 1 6 z t5 q7
    g.horiz 0 5 (Classical.byContradiction (fun z => g.cover 1 5 t2 (fun z => g.vert 1 4 z hh0) t6 z (g.horiz 2 4 hh0))) (Classical.byContradiction (fun z => g.cover 1 6 t6 t2 (fun z => g.horiz 1 7 z t5) z hh1))
  have q49 : D 1 2 → ¬ D 2 4 → ¬ D 1 5 → False :=
    fun hh0 hh1 hh2 =>
    g.cover 1 4 (fun z => g.pHigh 1 2 hh0 z q7) (g.horiz 1 2 hh0) hh2 q16 hh1
  have q50 : D 0 5 → ¬ D 2 6 → D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun hh0 hh1 hh2 =>
    have t5 : D (Int.negSucc 1) 0 := Classical.byContradiction q25
    have t10 : ¬ D 2 2 := fun z => q31 z hh2
    have t11 : ¬ D 1 5 := fun z => q41 z t10
    have t18 : ¬ D (Int.negSucc 1) 2 := q0 hh2 t5
    have t19 : ¬ D (Int.negSucc 0) 5 := fun z => g.vert (Int.negSucc 0) 5 z hh0
    have t20 : ¬ D 0 6 := g.horiz 0 5 hh0
    have t22 : ¬ D 0 7 := g.uniqueP 0 0 6 (by decide) (by decide) (by decide) dm dp hh0
    have t26 : D (Int.negSucc 0) 8 := Classical.byContradiction (fun z => g.cover 0 8 (g.no3 0 5 hh0) t22 (fun z => q4 dp q17 hh0 t22 z h0) z (g.horiz 1 7 (Classical.byContradiction (fun z => g.cover 1 6 (g.no3 1 3 (Classical.byContradiction (fun z => g.cover 1 2 (fun z => q49 z (fun z => q48 z hh1 hh2) t11) q15 z q13 t10))) t11 z t20 hh1))))
    have t29 : D (Int.negSucc 1) 6 := Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 6 (fun z => g.pHigh (Int.negSucc 0) 6 z t26 q6) t19 (fun z => g.horiz (Int.negSucc 0) 7 z t26) z t20)
    have t31 : ¬ D (Int.negSucc 1) 4 := fun z => g.uniqueP (Int.negSucc 1) (Int.negSucc 0) 5 (by decide) (by decide) (by decide) hh2 t5 z t29
    have t32 : ¬ D (Int.negSucc 0) 3 := fun z => q44 z (fun z => g.separate (Int.negSucc 2) z (Classical.byContradiction (g.pHigh (Int.negSucc 1) (Int.negSucc 1) hh2 t5))) t31 t18 (fun z => g.horiz (Int.negSucc 1) 5 z t29)
    g.pHigh (Int.negSucc 0) 2 (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 2 z q14 t32 t18 q13)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 4 z t32 t19 t31 q16)) q6
  have q51 : D (Int.negSucc 0) 4 → ¬ D (Int.negSucc 1) 2 → False :=
    fun hh0 hh1 =>
    g.cover (Int.negSucc 0) 2 (fun z => g.pHigh (Int.negSucc 0) 2 z hh0 q6) q14 (fun z => g.horiz (Int.negSucc 0) 3 z hh0) hh1 q13
  have q52 : D 1 4 → ¬ D 2 2 → False :=
    fun hh0 hh1 =>
    g.cover 1 2 (fun z => g.pHigh 1 2 z hh0 q7) q15 (fun z => g.horiz 1 3 z hh0) q13 hh1
  have q53 : ¬ D 2 4 → D 3 (Int.negSucc 1) → D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun hh0 hh1 hh2 =>
    have t7 : ¬ D 2 2 := fun z => q31 z hh2
    have t8 : ¬ D 1 4 := fun z => q52 z t7
    have t9 : D 0 5 := Classical.byContradiction (fun z => g.cover 0 4 q16 q17 z (fun z => q51 z (q0 hh2 (Classical.byContradiction q25))) t8)
    q35 t9 (Classical.byContradiction (g.cover 2 2 t7 q23 q24 (fun z => q49 z hh0 (fun z => q41 z t7)))) (Classical.byContradiction (g.cover 2 4 hh0 q24 (fun z => g.horiz 2 5 z (Classical.byContradiction (fun z => q50 t9 z hh2))) t8)) hh1 hh2
  have q54 : ¬ D 1 (Int.negSucc 3) → ¬ D 0 (Int.negSucc 4) → False :=
    fun hh0 hh1 =>
    have t9 : D (Int.negSucc 0) (Int.negSucc 3) := Classical.byContradiction (fun z => g.cover 0 (Int.negSucc 3) q9 hh1 q18 z hh0)
    have t11 : D (Int.negSucc 1) (Int.negSucc 1) := Classical.byContradiction (q45 t9)
    have t12 : D 1 (Int.negSucc 2) := Classical.byContradiction (g.cover 0 (Int.negSucc 2) q18 q9 q10 (g.horiz (Int.negSucc 0) (Int.negSucc 3) t9))
    have t14 : ¬ D 2 2 := fun z => q31 z t11
    have t23 : D 0 5 := Classical.byContradiction (fun z => g.cover 0 4 q16 q17 z (fun z => q51 z (q0 t11 (Classical.byContradiction q25))) (fun z => q52 z t14))
    q34 t23 (Classical.byContradiction (fun z => q53 z (Classical.byContradiction (g.cover 2 (Int.negSucc 1) (g.no3 2 (Int.negSucc 4) (Classical.byContradiction (g.cover 1 (Int.negSucc 4) (fun z => g.pHigh 1 (Int.negSucc 4) z t12 q7) (fun z => g.no3 1 (Int.negSucc 5) z t12) hh0 hh1))) q20 q21 (g.horiz 1 (Int.negSucc 2) t12))) t11)) (Classical.byContradiction (fun z => q50 t23 z t11)) t14 t11
  have q55 : D 2 6 → D 2 (Int.negSucc 1) → False :=
    fun hh0 hh1 =>
    have t0 : D 2 0 := Classical.byContradiction q19
    have t3 : ¬ D 2 2 := q5 hh1 t0
    have t9 : ¬ D 2 4 := fun z => g.uniqueP 2 (Int.negSucc 0) 5 (by decide) (by decide) (by decide) hh1 t0 z hh0
    g.cover 2 2 t3 q23 q24 (fun z => q49 z t9 (fun z => q41 z t3)) (fun z => g.pHigh 3 2 z (Classical.byContradiction (g.cover 2 4 t9 q24 (fun z => g.horiz 2 5 z hh0) (fun z => q52 z t3))) (g.separate 2 (Classical.byContradiction (g.pHigh 2 (Int.negSucc 1) hh1 t0))))
  have q56 : D (Int.negSucc 1) 6 → ¬ D 0 (Int.negSucc 4) → False :=
    fun hh0 hh1 =>
    have t11 : D 1 (Int.negSucc 3) := Classical.byContradiction (fun z => q54 z hh1)
    have t13 : D (Int.negSucc 0) (Int.negSucc 2) := Classical.byContradiction (fun z => g.cover 0 (Int.negSucc 2) q18 q9 q10 z (g.horiz 1 (Int.negSucc 3) t11))
    have t21 : D 2 (Int.negSucc 1) := Classical.byContradiction (q46 t11)
    have t22 : ¬ D (Int.negSucc 1) 2 := q36 t21
    have t23 : ¬ D (Int.negSucc 0) 4 := fun z => q51 z t22
    have t26 : D 0 5 := Classical.byContradiction (fun z => g.cover 0 4 q16 q17 z t23 (fun z => q52 z (q5 t21 (Classical.byContradiction q19))))
    have t29 : ¬ D (Int.negSucc 1) 4 := fun z => q37 t21 t26 z hh0 t22
    g.cover (Int.negSucc 1) 2 t22 q29 q30 (fun z => q38 t21 t26 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) 4 t29 q30 (fun z => g.horiz (Int.negSucc 1) 5 z hh0) z t23)) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) (Int.negSucc 1) (g.no3 (Int.negSucc 1) (Int.negSucc 4) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 4) (fun z => g.pHigh (Int.negSucc 0) (Int.negSucc 4) z t13 q6) (fun z => g.no3 (Int.negSucc 0) (Int.negSucc 5) z t13) (fun z => g.horiz (Int.negSucc 0) (Int.negSucc 3) z t13) z hh1))) q27 q28 z (g.horiz (Int.negSucc 0) (Int.negSucc 2) t13)))) (fun z => g.horiz (Int.negSucc 0) 2 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) 4 t23 z (fun z => g.vert (Int.negSucc 0) 5 z t26) t29 q16)))
  have q57 : D 1 8 → D 2 (Int.negSucc 1) → False :=
    fun hh0 hh1 =>
    have t7 : ¬ D 2 2 := q5 hh1 (Classical.byContradiction q19)
    g.cover 1 6 (fun z => g.pHigh 1 6 z hh0 q7) (fun z => q41 z t7) (fun z => g.horiz 1 7 z hh0) (g.horiz 0 5 (Classical.byContradiction (fun z => g.cover 0 4 q16 q17 z (fun z => q51 z (q36 hh1)) (fun z => q52 z t7)))) (fun z => q55 z hh1)
  have q58 : ¬ D 0 (Int.negSucc 4) → False :=
    fun hh0 =>
    have t8 : D 2 (Int.negSucc 1) := Classical.byContradiction (q46 (Classical.byContradiction (fun z => q54 z hh0)))
    have t13 : D 0 5 := Classical.byContradiction (fun z => g.cover 0 4 q16 q17 z (fun z => q51 z (q36 t8)) (fun z => q52 z (q5 t8 (Classical.byContradiction q19))))
    have t17 : ¬ D 0 7 := g.uniqueP 0 0 6 (by decide) (by decide) (by decide) dm dp t13
    have t21 : D (Int.negSucc 0) 8 := Classical.byContradiction (fun z => g.cover 0 8 (g.no3 0 5 t13) t17 (fun z => q4 dp q17 t13 t17 z h0) z (fun z => q57 z t8))
    g.cover (Int.negSucc 0) 6 (fun z => g.pHigh (Int.negSucc 0) 6 z t21 q6) (fun z => g.vert (Int.negSucc 0) 5 z t13) (fun z => g.horiz (Int.negSucc 0) 7 z t21) (fun z => q56 z hh0) (g.horiz 0 5 t13)
  have q59 : D (Int.negSucc 0) (Int.negSucc 4) → False :=
    fun hh0 =>
    g.vert (Int.negSucc 0) (Int.negSucc 4) hh0 (Classical.byContradiction q58)
  have q60 : D 0 (Int.negSucc 7) → False :=
    fun hh0 =>
    g.no3 0 (Int.negSucc 7) hh0 (Classical.byContradiction q58)
  have q61 : D 0 (Int.negSucc 5) → False :=
    fun hh0 =>
    g.horiz 0 (Int.negSucc 5) hh0 (Classical.byContradiction q58)
  have q62 : D 1 (Int.negSucc 4) → False :=
    fun hh0 =>
    g.vert 0 (Int.negSucc 4) (Classical.byContradiction q58) hh0
  have q63 : D 0 (Int.negSucc 6) → False :=
    fun hh0 =>
    g.uniqueP 0 (Int.negSucc 5) 0 (by decide) (by decide) (by decide) hh0 (Classical.byContradiction q58) dm dp
  have q64 : D 0 5 → False :=
    fun hh0 =>
    g.uniqueQ 0 (Int.negSucc 2) 3 (by decide) (by decide) (by decide) (Classical.byContradiction q58) q18 dm dp q17 hh0 h0
  have q65 : D 0 (Int.negSucc 8) → False :=
    fun hh0 =>
    q3 hh0 q63 (Classical.byContradiction q58) q18 dm h0
  have q66 : D 2 (Int.negSucc 1) → False :=
    fun hh0 =>
    g.cover 0 4 q16 q17 q64 (fun z => q51 z (q36 hh0)) (fun z => q52 z (q5 hh0 (Classical.byContradiction q19)))
  have q67 : D 1 (Int.negSucc 3) → False :=
    fun hh0 =>
    q46 hh0 q66
  have q68 : D (Int.negSucc 0) 5 → False :=
    fun hh0 =>
    g.cover (Int.negSucc 0) 3 (fun z => g.pHigh (Int.negSucc 0) 3 z hh0 q6) (fun z => g.no3 (Int.negSucc 0) 2 z hh0) (fun z => g.horiz (Int.negSucc 0) 4 z hh0) q30 q17
  have q69 : D 1 5 → False :=
    fun hh0 =>
    g.cover 1 3 (fun z => g.pHigh 1 3 z hh0 q7) (fun z => g.no3 1 2 z hh0) (fun z => g.horiz 1 4 z hh0) q17 q24
  have q70 : ¬ D 0 6 → False :=
    fun hh0 =>
    g.cover 0 5 q64 q16 hh0 q68 q69
  have q71 : D (Int.negSucc 0) 6 → False :=
    fun hh0 =>
    g.vert (Int.negSucc 0) 6 hh0 (Classical.byContradiction q70)
  have q72 : D 1 6 → False :=
    fun hh0 =>
    g.vert 0 6 (Classical.byContradiction q70) hh0
  have q73 : D 1 (Int.negSucc 5) → False :=
    fun hh0 =>
    g.horiz (Int.negSucc 0) (Int.negSucc 7) (Classical.byContradiction (fun z => g.cover 0 (Int.negSucc 7) q60 q65 q63 z (fun z => g.pHigh 1 (Int.negSucc 7) z hh0 q7))) (Classical.byContradiction (fun z => g.cover 0 (Int.negSucc 6) q63 q60 q61 z (fun z => g.horiz 1 (Int.negSucc 6) z hh0)))
  have q74 : D (Int.negSucc 1) (Int.negSucc 5) → D (Int.negSucc 1) 2 → False :=
    fun hh0 hh1 =>
    have t0 : D (Int.negSucc 1) 0 := Classical.byContradiction q25
    have t5 : ¬ D (Int.negSucc 1) (Int.negSucc 1) := fun z => q0 z t0 hh1
    have t6 : ¬ D (Int.negSucc 0) (Int.negSucc 3) := fun z => q45 z t5
    have t10 : ¬ D (Int.negSucc 1) (Int.negSucc 3) := fun z => g.uniqueP (Int.negSucc 1) (Int.negSucc 4) 1 (by decide) (by decide) (by decide) hh0 z t0 hh1
    g.cover (Int.negSucc 1) (Int.negSucc 1) t5 q27 q28 (fun z => g.pHigh (Int.negSucc 2) (Int.negSucc 3) (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) (Int.negSucc 3) t10 (g.horiz (Int.negSucc 1) (Int.negSucc 5) hh0) q27 z t6)) z (fun z => g.separate (Int.negSucc 2) z (Classical.byContradiction (g.pHigh (Int.negSucc 1) 0 t0 hh1)))) (g.horiz (Int.negSucc 0) (Int.negSucc 2) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 3) t6 q59 z t10 q9)))
  have q75 : D 2 (Int.negSucc 5) → ¬ D 3 (Int.negSucc 3) → D (Int.negSucc 1) 2 → False :=
    fun hh0 hh1 hh2 =>
    g.cover 2 (Int.negSucc 3) (fun z => q39 (Classical.byContradiction q58) z hh0 q66 hh2) (g.horiz 2 (Int.negSucc 5) hh0) q20 q67 hh1
  have q76 : D (Int.negSucc 0) (Int.negSucc 7) → ¬ D (Int.negSucc 1) (Int.negSucc 5) → False :=
    fun hh0 hh1 =>
    g.cover (Int.negSucc 0) (Int.negSucc 5) (fun z => g.pHigh (Int.negSucc 0) (Int.negSucc 7) hh0 z q6) (g.horiz (Int.negSucc 0) (Int.negSucc 7) hh0) q59 hh1 q61
  have q77 : D 2 5 → False :=
    fun hh0 =>
    have t14 : D 0 (Int.negSucc 4) := Classical.byContradiction q58
    have t18 : ¬ D 2 2 := fun z => g.no3 2 2 z hh0
    have t24 : D (Int.negSucc 1) 2 := Classical.byContradiction (q51 (Classical.byContradiction (fun z => g.cover 0 4 q16 q17 q64 z (fun z => q52 z t18))))
    have t29 : D 2 (Int.negSucc 5) := Classical.byContradiction (g.cover 1 (Int.negSucc 5) q73 (g.horiz 1 (Int.negSucc 7) (Classical.byContradiction (g.cover 0 (Int.negSucc 7) q60 q65 q63 (fun z => q76 z (fun z => q74 z t24))))) q62 q61)
    g.cover 2 (Int.negSucc 1) q66 q20 q21 (g.horiz 1 (Int.negSucc 2) (Classical.byContradiction (fun z => g.cover 1 (Int.negSucc 3) q67 q62 z q9 (fun z => q39 t14 z t29 q66 t24)))) (fun z => q40 t14 z (Classical.byContradiction (fun z => q75 t29 z t24)) (Classical.byContradiction (g.cover 2 2 t18 q23 q24 (fun z => q49 z (fun z => g.horiz 2 4 z hh0) q69))) t24)
  have q78 : ¬ D 1 4 → False :=
    fun hh0 =>
    g.cover 1 5 q69 hh0 q72 q64 q77
  have q79 : D 1 3 → False :=
    fun hh0 =>
    g.horiz 1 3 hh0 (Classical.byContradiction q78)
  have q80 : ¬ D 2 2 → False :=
    fun hh0 =>
    q52 (Classical.byContradiction q78) hh0
  have q81 : ¬ D (Int.negSucc 0) 3 → False :=
    fun hh0 =>
    g.cover 0 3 q17 q13 q16 hh0 q79
  have q82 : ¬ H 2 → False :=
    fun hh0 =>
    g.pHigh 2 0 (Classical.byContradiction q19) (Classical.byContradiction q80) hh0
  have q83 : D (Int.negSucc 1) (Int.negSucc 1) → False :=
    fun hh0 =>
    q31 (Classical.byContradiction q80) hh0
  have q84 : D (Int.negSucc 0) 2 → False :=
    fun hh0 =>
    g.horiz (Int.negSucc 0) 2 hh0 (Classical.byContradiction q81)
  have q85 : D (Int.negSucc 0) 4 → False :=
    fun hh0 =>
    g.horiz (Int.negSucc 0) 3 (Classical.byContradiction q81) hh0
  have q86 : H 3 → False :=
    fun hh0 =>
    g.separate 2 (Classical.byContradiction q82) hh0
  have q87 : D (Int.negSucc 0) (Int.negSucc 3) → False :=
    fun hh0 =>
    q45 hh0 q83
  have q88 : ¬ D (Int.negSucc 1) 5 → False :=
    fun hh0 =>
    g.cover (Int.negSucc 0) 5 q68 q85 q71 hh0 q64
  have q89 : D (Int.negSucc 1) 2 → False :=
    fun hh0 =>
    g.no3 (Int.negSucc 1) 2 hh0 (Classical.byContradiction q88)
  have q90 : ¬ D (Int.negSucc 2) 2 → False :=
    fun hh0 =>
    g.cover (Int.negSucc 1) 2 q89 q29 q30 hh0 q84
  have q91 : D (Int.negSucc 1) (Int.negSucc 5) → False :=
    fun hh0 =>
    have t4 : D 0 (Int.negSucc 4) := Classical.byContradiction q58
    have t5 : D 2 2 := Classical.byContradiction q80
    have t10 : ¬ D (Int.negSucc 1) (Int.negSucc 3) := fun z => q32 t5 t4 z hh0 q83
    g.cover (Int.negSucc 1) (Int.negSucc 1) q83 q27 q28 (fun z => q33 t5 t4 z (Classical.byContradiction (fun z => g.cover (Int.negSucc 1) (Int.negSucc 3) t10 (g.horiz (Int.negSucc 1) (Int.negSucc 5) hh0) q27 z q87)) (Classical.byContradiction q90)) (g.horiz (Int.negSucc 0) (Int.negSucc 2) (Classical.byContradiction (fun z => g.cover (Int.negSucc 0) (Int.negSucc 3) q87 q59 z t10 q9)))
  have q92 : D (Int.negSucc 0) (Int.negSucc 7) → False :=
    fun hh0 =>
    q76 hh0 q91
  have q93 : ¬ D 1 (Int.negSucc 7) → False :=
    fun hh0 =>
    g.cover 0 (Int.negSucc 7) q60 q65 q63 q92 hh0
  have q94 : D 1 (Int.negSucc 6) → False :=
    fun hh0 =>
    g.horiz 1 (Int.negSucc 7) (Classical.byContradiction q93) hh0
  have q95 : ¬ D 2 (Int.negSucc 5) → False :=
    fun hh0 =>
    g.cover 1 (Int.negSucc 5) q73 q94 q62 q61 hh0
  have q96 : D 2 (Int.negSucc 4) → False :=
    fun hh0 =>
    g.horiz 2 (Int.negSucc 5) (Classical.byContradiction q95) hh0
  have q97 : D 2 (Int.negSucc 3) → False :=
    fun hh0 =>
    g.uniqueP 2 (Int.negSucc 4) 1 (by decide) (by decide) (by decide) (Classical.byContradiction q95) hh0 (Classical.byContradiction q19) (Classical.byContradiction q80)
  have q98 : ¬ D 3 (Int.negSucc 3) → False :=
    fun hh0 =>
    g.cover 2 (Int.negSucc 3) q97 q96 q20 q67 hh0
  have q99 : ¬ D 1 (Int.negSucc 2) → False :=
    fun hh0 =>
    g.cover 1 (Int.negSucc 3) q67 q62 hh0 q9 q97
  have q100 : D 3 (Int.negSucc 1) → False :=
    fun hh0 =>
    g.pHigh 3 (Int.negSucc 3) (Classical.byContradiction q98) hh0 q86
  have q101 : D 1 (Int.negSucc 1) → False :=
    fun hh0 =>
    g.horiz 1 (Int.negSucc 2) (Classical.byContradiction q99) hh0
  g.cover 2 (Int.negSucc 1) q66 q20 q21 q101 q100


open Finset
variable {m r : ℕ} [NeZero m] {f : Grid m}

private def trD (f : Grid m) (x y : ZMod m) (i j : ℤ) := f (x+i) (y+j) = 1
private def trH (r : ℕ) (f : Grid m) (x : ZMod m) (i : ℤ) := high r f (x+i) = 1

private lemma trDifferent (R : Rows r f) {y : ZMod m} {a b : ℤ}
    (ha : -8 ≤ a) (hab : a < b) (hb : b ≤ 8) : y+a ≠ y+b := by
  intro eq
  have hm : 21 ≤ m := by have := R.size; have := R.large; omega
  have e : (a:ZMod m) = (b:ZMod m) := add_left_cancel eq
  have e' : ((a+8).toNat : ZMod m) = ((b+8).toNat : ZMod m) := by
    have h1 : ((a+8).toNat : ℤ) = a+8 := Int.toNat_of_nonneg (by omega)
    have h2 : ((b+8).toNat : ℤ) = b+8 := Int.toNat_of_nonneg (by omega)
    have t := congrArg (fun n : ℤ => (n:ZMod m)) h1
    have u := congrArg (fun n : ℤ => (n:ZMod m)) h2
    simp only [Int.cast_natCast, Int.cast_add] at t u
    rw [t,u,e]
  have v := congrArg ZMod.val e'
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at v
  omega

private lemma trHigh (R : Rows r f) (L : LowSep r f) {i p : ZMod m}
    (h : Pmid f i p) : high r f i = 1 := by
  rcases R.binary i with l|l
  · have a := L i l (p-1)
    have b := R.bit i (p-1+1)
    have c := R.bit i (p-1+3)
    rw [show p-1+2 = p+1 by ring] at a
    obtain ⟨u,v⟩ := h
    omega
  · exact l

private lemma trNoCentre (R : Rows r f) {i x p : ZMod m}
    (h : high r f i = 0) (hx : x = i-1 ∨ x = i+1)
    (hp : Pmid f x p) (d : f i p = 1) : False := by
  have hn : ∀ a b, 0 ≤ f a b := by intro a b; rcases R.bit a b with v|v <;> omega
  obtain ⟨hm, hp⟩ := hp
  have ha : 1 ≤ wt f i (p-1) := by
    unfold wt
    rw [sub_add_cancel, d]
    rcases hx with rfl|rfl <;>
      linarith only [hm,hn i (p-1),hn i (p-1-1),hn (i-1) (p-1),hn (i+1) (p-1)]
  have hb : 1 ≤ wt f i (p+1) := by
    unfold wt
    rw [add_sub_cancel_right, d]
    rcases hx with rfl|rfl <;>
      linarith only [hp,hn i (p+1),hn i (p+1+1),hn (i-1) (p+1),hn (i+1) (p+1)]
  have ne : p-1 ≠ p+1 := by
    simpa [sub_eq_add_neg] using trDifferent R (y:=p) (a:=-1) (b:=1)
      (by decide) (by decide) (by decide)
  have le : ∑ j ∈ ({p-1,p+1} : Finset (ZMod m)), wt f i j ≤ ∑ j, wt f i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => R.cover i j)
  simp [ne] at le
  linarith only [R.low_wsum h, ha,hb,le]

private lemma trNear (R : Rows r f) (I : Indep f) (J : Indep (Function.swap f))
    (L : LowSep r f) (M : Marked r f) (x y : ZMod m) :
    IsoNear (trD f x y) (trH r f x) := by
  constructor
  · intro i j h0 h1 h2 h3 h4
    have hz : ∀ a b, f a b ≠ 1 → f a b = 0 := fun a b h => (R.bit a b).resolve_right h
    simp only [trD, Int.cast_add, Int.cast_sub, Int.cast_one, ← add_sub_assoc,
      ← add_assoc] at h0 h1 h2 h3 h4
    have h := R.cover (x+i) (y+j)
    unfold wt at h
    rw [hz _ _ h0, hz _ _ h1, hz _ _ h2, hz _ _ h3, hz _ _ h4] at h
    omega
  · intro i a b
    simp only [trH,Int.cast_add,Int.cast_one,← add_assoc] at a b
    have := R.isolated (x+i)
    omega
  · intro i j a b
    simp only [trD,Int.cast_add,Int.cast_one,← add_assoc] at a b
    have := I (x+i) (y+j)
    omega
  · intro i j a b
    simp only [trD,Int.cast_add,Int.cast_one,← add_assoc] at a b
    have jv := J (y+j) (x+i)
    simp only [Function.swap] at jv
    omega
  · intro i j a b
    simp only [trD,Int.cast_add,Int.cast_ofNat,← add_assoc] at a b
    have := M.no3 (x+i) (y+j)
    omega
  · intro i j a b h
    apply h
    apply trHigh R L (p:=y+j+1)
    simp only [trD,Int.cast_add,Int.cast_ofNat,← add_assoc] at a b
    exact ⟨by rwa [add_sub_cancel_right], by rwa [show y+j+1+1=y+j+2 by ring]⟩
  · intro i a b ha hab hb h1 h2 h3 h4
    have u : Pmid f (x+i) (y+a) := by
      simpa [trD, Pmid, add_assoc, add_sub_assoc] using And.intro h1 h2
    have v : Pmid f (x+i) (y+b) := by
      simpa [trD, Pmid, add_assoc, add_sub_assoc] using And.intro h3 h4
    exact trDifferent R ha hab hb ((M.existsP _ (trHigh R L u)).unique u v)
  · intro i a b ha hab hb h1 h2 h3 h4 h5 h6 h
    have hz : ∀ i j, ¬ trD f x y i j → f (x+i) (y+j) = 0 :=
      fun i j h => (R.bit _ _).resolve_right h
    have u : Qmid f (x+i) (y+a) := by
      simpa [trD, Qmid, add_assoc, add_sub_assoc] using And.intro h1 (And.intro (hz _ _ h2) h3)
    have v : Qmid f (x+i) (y+b) := by
      simpa [trD, Qmid, add_assoc, add_sub_assoc] using And.intro h4 (And.intro (hz _ _ h5) h6)
    exact trDifferent R ha hab hb ((M.existsQ (x+i) h).unique u v)

omit [NeZero m] in
private lemma trPair {i j s : ZMod m} (hs : s = 1 ∨ s = -1)
    (a : f i (j-s) = 1) (b : f i (j+s) = 1) : Pmid f i j := by
  rcases hs with rfl|rfl
  · exact ⟨a,b⟩
  · rw [sub_neg_eq_add] at a
    rw [← sub_eq_add_neg] at b
    exact ⟨b,a⟩

private lemma trGap (R : Rows r f) {i j s : ZMod m} (hs : s = 1 ∨ s = -1)
    (a : f i (j-2*s) = 1) (b : f i j ≠ 1) (c : f i (j+2*s) = 1) :
    Qmid f i j := by
  have hb := (R.bit i j).resolve_right b
  rcases hs with rfl|rfl
  · simpa [Qmid] using And.intro a (And.intro hb c)
  · simpa [Qmid,sub_eq_add_neg] using And.intro c (And.intro hb a)

private lemma trStep (R : Rows r f) (L : LowSep r f) {x y : ZMod m}
    (hp : Pmid f x y) {e s : ℤ} (hs : s = 1 ∨ s = -1)
    (hd : IsoDir (trD f x y) e s) : Step r f x y e s := by
  have hs' : (s:ZMod m) = 1 ∨ (s:ZMod m) = -1 := by
    rcases hs with rfl|rfl <;> simp
  have edge : f x (y+(s:ZMod m)) = 1 := by
    rcases hs' with a|a
    · rw [a]; exact hp.2
    · rw [a, ← sub_eq_add_neg]; exact hp.1
  simp only [IsoDir,trD,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,
    Int.cast_zero, add_zero] at hd
  rcases hd with ⟨a,b⟩ | ⟨h3,h5,h⟩
  · have pm : Pmid f (x+2*(e:ZMod m)) (y+s) := by
      apply trPair hs'
      · rwa [add_sub_cancel_right]
      · rwa [show y+(s:ZMod m)+s = y+2*s by ring]
    exact .inl ⟨trHigh R L pm, pm⟩
  right
  refine ⟨?_,?_⟩
  · apply trGap R hs'
    · rwa [show y+3*(s:ZMod m)-2*s = y+s by ring]
    · exact h3
    · rwa [show y+3*(s:ZMod m)+2*s = y+5*s by ring]
  rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · have pm : Pmid f (x+2*(e:ZMod m)) (y+5*(s:ZMod m)) := by
      apply trPair hs'
      · rwa [show y+5*(s:ZMod m)-s = y+4*s by ring]
      · rwa [show y+5*(s:ZMod m)+s = y+6*s by ring]
    left
    refine ⟨trHigh R L pm, pm, ?_⟩
    apply trGap R hs'
    · rwa [add_sub_cancel_right]
    · exact d
    · rwa [show y+2*(s:ZMod m)+2*s = y+4*s by ring]
  · have pm : Pmid f (x+3*(e:ZMod m)) (y+3*(s:ZMod m)) := by
      apply trPair hs'
      · rwa [show y+3*(s:ZMod m)-s = y+2*s by ring]
      · rwa [show y+3*(s:ZMod m)+s = y+4*s by ring]
    right
    refine ⟨trHigh R L pm, pm, ?_⟩
    apply trGap R hs'
    · rwa [show y-2*(s:ZMod m) = y+ -2*s by ring]
    · exact d
    · exact a

theorem local_steps (R : Rows r f) (I : Indep f) (J : Indep (Function.swap f))
    (L : LowSep r f) (M : Marked r f) : LocalSteps r f := by
  intro x y h hp
  obtain ⟨l,r'⟩ := R.hneighbors h
  have nc0 : ¬ trD f x y 1 0 := by
    simpa [trD] using trNoCentre R r' (Or.inl (add_sub_cancel_right x 1).symm) hp
  have nc1 : ¬ trD f x y (-1) 0 := by
    simpa [trD, sub_eq_add_neg] using trNoCentre R l (Or.inr (sub_add_cancel x 1).symm) hp
  have hh : trH r f x 0 := by simpa [trH] using h
  have dm : trD f x y 0 (-1) := by simpa [trD, sub_eq_add_neg] using hp.1
  have dp : trD f x y 0 1 := by simpa [trD] using hp.2
  rcases isoTransitionCore (trNear R I J L M x y) hh dm dp nc0 nc1 with
    ⟨u,v⟩|⟨u,v⟩
  · left
    constructor
    · simpa using trStep R L hp (Or.inl rfl) u
    · simpa using trStep R L hp (Or.inr rfl) v
  · right
    constructor
    · simpa using trStep R L hp (Or.inr rfl) u
    · simpa using trStep R L hp (Or.inl rfl) v

end TorusIso

namespace TorusIso
open Finset OMA.S_oeis_a094087
variable {m r : ℕ} [NeZero m]

private def occ (E : Finset (ZMod m × ZMod m)) : Grid m :=
  fun i j => if (i,j) ∈ E then 1 else 0

private theorem occ_count (E : Finset (ZMod m × ZMod m)) (i : ZMod m) :
    (∑ j, occ E i j) = ((E.filter fun d => d.1 = i).card : ℤ) := by
  have eq : (univ.filter fun j => (i,j) ∈ E).card =
      (E.filter fun d => d.1 = i).card := by
    apply card_bij (fun j _ => (i,j))
    · intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2, rfl⟩
    · intro j _ k _ h
      exact (Prod.mk.inj h).2
    · rintro ⟨x,y⟩ h
      obtain ⟨he, hx⟩ := mem_filter.mp h
      change x = i at hx
      subst x
      exact ⟨y,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  unfold occ
  rw [← sum_filter]
  simp [eq]

omit [NeZero m] in
private theorem occ_transpose (D : Finset (ZMod m × ZMod m)) :
    occ (D.image Prod.swap) = Function.swap (occ D) := by
  funext i j
  have eq : (i,j) ∈ D.image Prod.swap ↔ (j,i) ∈ D := by
    constructor
    · intro h
      obtain ⟨d,hd,he⟩ := mem_image.mp h
      rw [← show (i,j).swap = (j,i) from rfl, ← he, Prod.swap_swap]
      exact hd
    · intro h
      exact mem_image.mpr ⟨(j,i),h,rfl⟩
  simp only [occ, Function.swap, eq]

omit [NeZero m] in
private theorem occ_cover (D : Finset (ZMod m × ZMod m))
    (hd : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) :
    ∀ i j, 0 ≤ wt (occ D) i j := by
  have p (i j : ZMod m) : 0 ≤ occ D i j := by unfold occ; split <;> omega
  intro i j
  obtain ⟨⟨x,y⟩,he,h⟩ := hd (i,j)
  simp only [Adj, Prod.mk.injEq] at h
  have hit : occ D i j = 1 ∨ occ D i (j-1) = 1 ∨ occ D i (j+1) = 1 ∨
      occ D (i-1) j = 1 ∨ occ D (i+1) j = 1 := by
    rcases h with ⟨rfl,rfl⟩ | (⟨rfl,h|h⟩ | ⟨rfl,h|h⟩)
    · exact Or.inl (if_pos he)
    · exact Or.inr (Or.inr (Or.inl (if_pos (h ▸ he))))
    · exact Or.inr (Or.inl (if_pos (h ▸ he)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (if_pos (h ▸ he)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (if_pos (h ▸ he)))))
  have p0 := p i j
  have p1 := p i (j-1)
  have p2 := p i (j+1)
  have p3 := p (i-1) j
  have p4 := p (i+1) j
  unfold wt
  omega

private theorem occ_rows (E : Finset (ZMod m × ZMod m))
    (hm : m = 5*r+1) (hr : 4 ≤ r)
    (hcov : ∀ i j, 0 ≤ wt (occ E) i j)
    (prof : ∀ i : ZMod m, (E.filter fun d => d.1 = i).card = r ∨
      ((E.filter fun d => d.1 = i).card = r+1 ∧
        (E.filter fun d => d.1 = i+1).card = r)) :
    Rows r (occ E) where
  size := hm
  large := hr
  bit := by intro i j; unfold occ; split <;> simp
  cover := hcov
  binary := by
    intro i
    rw [high, occ_count]
    have h := prof i
    omega
  isolated := by
    intro i
    rw [high, high, occ_count, occ_count]
    have h := prof i
    have k := prof (i+1)
    omega

theorem isoBridge
    (impossible : ∀ {m r : ℕ} [NeZero m] {f : Grid m},
      Rows r f → Rows r (Function.swap f) → False) :
    OMA.R_oeis_a094087_R1_H1_R1_H1_R1.H1 := by
  intro r m inst hr _ D hd _ prof
  have hc := occ_cover D hd
  have ht : ∀ i j, 0 ≤ wt (occ (D.image Prod.swap)) i j := by
    rw [occ_transpose]
    intro i j
    have h := hc j i
    simp only [wt, Function.swap] at h ⊢
    omega
  have h1 := occ_rows D rfl hr hc (prof D (by simp))
  have h2 := occ_rows (D.image Prod.swap) rfl hr ht (prof (D.image Prod.swap) (by simp))
  rw [occ_transpose] at h2
  exact (impossible h1 h2).elim

end TorusIso
namespace TorusIso

theorem impossible {m r : ℕ} [NeZero m] {f : Grid m}
    (R : Rows r f) (C : Rows r (Function.swap f)) : False := by
  have I := indep_of_law_aux MOGrid.noAdjacent R C
  have J := indep_of_law_aux MOGrid.noAdjacent C R
  have B := low_sep R I J
  have M := marked_of R I J B
  exact wind R I M (local_steps R I J B M)

end TorusIso

theorem OMA.solution : OMA.R_oeis_a094087_R1_H1_R1_H1_R1.H1 :=
  TorusIso.isoBridge TorusIso.impossible
