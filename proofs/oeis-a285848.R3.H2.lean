import OMAReductions.R_oeis_a285848_R3

-- Credit: @Cameron-Lyons
/-!
A finite two-interval incidence bound for Sigrist's sequence.

The even rows are treated by conditioning on successive primes. The odd
rows require a different argument using their individual prime bounds.
The distribution used throughout is finite. The last part transfers both
bounds to intervals with an error uniform in the selected subfamilies.
-/

namespace Incidence
open Finset Filter
open scoped Classical
noncomputable section

abbrev Bits := Finset ℕ

def Good (P : Bits) : Prop := ∀ p ∈ P, Nat.Prime p

def wt (P s : Bits) : ℝ :=
  ∏ p ∈ P, if p ∈ s then 1 / (p:ℝ) else 1 - 1 / (p:ℝ)

def av (P : Bits) (f : Bits → ℝ) : ℝ := ∑ s ∈ P.powerset, wt P s * f s

def prob (P : Bits) (E : Bits → Prop) : ℝ := av P (fun s => if E s then 1 else 0)

variable {P s : Bits} {p : ℕ}

lemma wt_pos (h : Good P) (s : Bits) : 0 < wt P s := by
  apply prod_pos
  intro p hp
  have ho : (1:ℝ) < p := by exact_mod_cast (h p hp).one_lt
  have hp' : (0:ℝ) < p := by linarith
  split
  · positivity
  exact sub_pos.mpr ((div_lt_one hp').mpr ho)

lemma wt_no (hn : p ∉ P) (hs : s ⊆ P) :
    wt (insert p P) s = (1 - 1/(p:ℝ))*wt P s := by
  have hp : p ∉ s := fun h => hn (hs h)
  rw [wt, prod_insert hn, if_neg hp]
  rfl

lemma wt_yes (hn : p ∉ P) (s : Bits) :
    wt (insert p P) (insert p s) = 1/(p:ℝ)*wt P s := by
  rw [wt, prod_insert hn, if_pos (mem_insert_self _ _)]
  congr 1
  apply prod_congr rfl
  intro i hi
  have ne : i ≠ p := by rintro rfl; contradiction
  simp [ne]

lemma av_insert (hn : p ∉ P) (f : Bits → ℝ) :
    av (insert p P) f = (1 - 1/(p:ℝ))*av P f +
      (1/(p:ℝ))*av P (fun s => f (insert p s)) := by
  unfold av
  rw [sum_powerset_insert hn, mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro s hs
    rw [wt_no hn (mem_powerset.mp hs), mul_assoc]
  · apply sum_congr rfl
    intro s _
    rw [wt_yes hn, mul_assoc]

@[simp] lemma av_empty (f : Bits → ℝ) : av ∅ f = f ∅ := by
  simp [av,wt]

@[simp] lemma av_const (P : Bits) (c : ℝ) : av P (fun _ => c) = c := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hn ih =>
    rw [av_insert hn]
    simp only [ih]
    ring

lemma av_mono (hp : Good P) {f g : Bits → ℝ}
    (le : ∀ s ⊆ P, f s ≤ g s) : av P f ≤ av P g := by
  apply sum_le_sum
  intro s hs
  exact mul_le_mul_of_nonneg_left (le s (mem_powerset.mp hs)) (wt_pos hp s).le

lemma av_congr {f g : Bits → ℝ} (eq : ∀ s ⊆ P, f s = g s) :
    av P f = av P g := by
  apply sum_congr rfl
  intro s hs
  rw [eq s (mem_powerset.mp hs)]

lemma av_add (P : Bits) (f g : Bits → ℝ) :
    av P (fun s => f s + g s) = av P f + av P g := by
  simp only [av, mul_add, sum_add_distrib]

lemma av_mul (P : Bits) (c : ℝ) (f : Bits → ℝ) :
    av P (fun s => c * f s) = c * av P f := by
  simp only [av, mul_sum]
  apply sum_congr rfl
  intros
  ring

lemma av_sub (P : Bits) (f g : Bits → ℝ) :
    av P (fun s => f s - g s) = av P f - av P g := by
  simp only [av, mul_sub, sum_sub_distrib]

lemma prob_eq (P : Bits) (E : Bits → Prop) :
    prob P E = ∑ s ∈ P.powerset with E s, wt P s := by
  simp only [prob, av, mul_ite, mul_one, mul_zero, sum_filter]

lemma prob_mono (hp : Good P) {E F : Bits → Prop}
    (imp : ∀ s ⊆ P, E s → F s) : prob P E ≤ prob P F := by
  apply av_mono hp
  intro s hs
  have := imp s hs
  split_ifs <;> norm_num
  tauto

lemma prob_range (hp : Good P) (E : Bits → Prop) :
    0 ≤ prob P E ∧ prob P E ≤ 1 := by
  constructor
  · rw [← av_const P 0]
    apply av_mono hp
    intro s _
    split <;> norm_num
  · conv_rhs => rw [← av_const P 1]
    apply av_mono hp
    intro s _
    split <;> norm_num

lemma prob_not (P : Bits) (E : Bits → Prop) :
    prob P (fun s => ¬ E s) = 1 - prob P E := by
  unfold prob
  conv_rhs => lhs; rw [← av_const P 1]
  rw [← av_sub]
  apply av_congr
  intro s _
  by_cases h : E s <;> simp [h]

lemma prob_insert (hn : p ∉ P) (E : Bits → Prop) :
    prob (insert p P) E = (1 - 1/(p:ℝ))*prob P E +
      (1/(p:ℝ))*prob P (fun s => E (insert p s)) := by
  unfold prob
  rw [av_insert hn]

/-- Compare the gains over the lower endpoint. If y is close to x, d can
be much larger than the coefficient a in the convex combination. -/
lemma power_gain {x y a d q : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : d ≤ 1) (hxq : d*x ≤ q)
    (hq : a*x + (1-a)*y ≤ q) (n : ℕ) :
    a*d^n * (x^(n+1)-y^(n+1)) ≤ q^(n+1)-y^(n+1) := by
  have hx := hy.trans hxy
  have hyq : d*y ≤ y := by nlinarith
  have hem : 0 ≤ q := (mul_nonneg hd hx).trans hxq
  rw [← geom_sum₂_mul x y, ← geom_sum₂_mul q y, mul_comm a, mul_mul_mul_comm, mul_sum]
  refine mul_le_mul (sum_le_sum ?_) (by linarith) (mul_nonneg ha (sub_nonneg.mpr hxy))
    (by positivity)
  intro i hi
  have r : i + (n+1-1-i) = n := by simp only [mem_range] at hi; omega
  calc
    _ = (d*x)^i*(d*y)^(n+1-1-i) := by
      rw [mul_pow, mul_pow, mul_mul_mul_comm (d^i), ← pow_add, r]
    _ ≤ _ := by gcongr

lemma gain_large {p x y q : ℝ} (hp : 13 ≤ p)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hq : (1-1/p)*x + (1/p)*y ≤ q) :
    (1/p)*x^32 + (1-1/p)*y^32 ≤ q^32 := by
  have h₀ : 0 < p := by linarith
  have h : 1/p ≤ 1/13 := by gcongr
  have h' : 1/p ≤ (1-1/p)*(1-1/p)^31 := by
    rw [mul_comm, ← pow_succ]
    exact le_trans (h.trans (by norm_num) : 1/p ≤ (12/13:ℝ)^32)
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have ht : 0 < 1/p := by positivity
  have b := power_gain (a:=1-1/p) (d:=1-1/p) (q:=q) hy hxy
    (by linarith) (by linarith) (by linarith)
    (by linarith [mul_nonneg ht.le hy]) (by linarith) 31
  have d := (mul_le_mul_of_nonneg_right h'
    (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy 32))).trans b
  linarith only [d]

def AtEleven (q e : ℝ) : Prop := e ≤ q^25 ∧ e ≤ max (92/1000) (q^32)

lemma eleven_bounds {x y q e : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1)
    (hq : 10*x+y ≤ 11*q) (he : 11*e ≤ x^32+10*y^32) : AtEleven q e := by
  have hx0 := hy.trans hxy
  constructor
  · have g := power_gain (a:=10/11) (d:=10/11) (q:=q) hy hxy
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) 24
    have d : x^25-y^25 ≤ 11*(q^25-y^25) := by
      linarith only [g,pow_le_pow_left₀ hy hxy 25]
    have a : x^32 ≤ x^25 := pow_le_pow_of_le_one hx0 hx (by decide)
    have b : y^32 ≤ y^25 := pow_le_pow_of_le_one hy (hxy.trans hx) (by decide)
    linarith only [a,b,he,d]
  rcases le_total y (3/4) with h | h
  · exact le_max_of_le_left (by
      linarith only [he,pow_le_one₀ (n:=32) hx0 hx,pow_le_pow_left₀ hy h 32])
  have g := power_gain (a:=10/11) (d:=97/100) (q:=q) hy hxy
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) 31
  exact le_max_of_le_right (by linarith only [g,he,pow_le_pow_left₀ hy hxy 32])

def major (q : ℝ) : ℝ := max (q/4) (16*q-15)

lemma major_power {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) : q^32 ≤ major q := by
  let t : ℝ := 20/21
  have ht : 0 ≤ t := by norm_num [t]
  rcases le_total q t with h | h
  · refine le_max_of_le_left ?_
    calc
      q^32 = q^31 * q := pow_succ _ _
      _ ≤ (1/4)*q := by
        apply mul_le_mul_of_nonneg_right _ hq
        exact (pow_le_pow_left₀ hq h 31).trans (by norm_num [t])
      _ = _ := by ring
  · refine le_max_of_le_right ?_
    have b : 16 ≤ ∑ i ∈ range 32, (1:ℝ)^i*q^(32-1-i) := by
      calc
        (16:ℝ) ≤ ∑ i ∈ range 32, (1:ℝ)^i*t^(32-1-i) := by
          have hu := geom_sum₂_mul (1:ℝ) t 32
          apply le_of_mul_le_mul_right _ (show 0 < 1-t by norm_num [t])
          rw [hu]
          norm_num [t]
        _ ≤ _ := by apply sum_le_sum; intro i _; gcongr
    have d := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h1)
    rw [geom_sum₂_mul, one_pow] at d
    linarith

def AtSeven (q e : ℝ) : Prop :=
  (q ≤ 763/1000 → e ≤ q/64) ∧ (q ≤ 4/5 → e ≤ q/16) ∧ e ≤ major q

lemma seven_bounds {x y q e a b : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1)
    (hq : 6*x+y ≤ 7*q) (h1 : q ≤ 1) (he : 7*e ≤ a+6*b)
    (ha : AtEleven x a) (hb : AtEleven y b) : AtSeven q e := by
  have h0 : 0 ≤ q := by linarith
  have g := power_gain (a:=6/7) (d:=6/7) (q:=q) hy hxy
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) 24
  have f : 7*(6/7:ℝ)^25*e ≤ q^24*q := by
    rw [← pow_succ]
    linarith only [he,ha.1,hb.1,g,pow_nonneg hy 25]
  have b₁ : q ≤ 763/1000 → e ≤ q/64 := by
    intro h
    have d := f.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 24) h0)
    linarith only [d,h0]
  have b₂ : q ≤ 4/5 → e ≤ q/16 := by
    intro h
    have d := f.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 24) h0)
    linarith only [d,h0]
  refine ⟨b₁,b₂,?_⟩
  have a1 := ha.1.trans (pow_le_one₀ (hy.trans hxy) hx)
  rcases le_total q (4/5) with h | h
  · exact le_max_of_le_left (by linarith [b₂ h])
  rcases le_total y (89/100) with l | l
  · exact le_max_of_le_left (by linarith only [he,a1,h,hb.1,pow_le_pow_left₀ hy l 25])
  rcases le_total y (92/100) with l' | l'
  · have bb := hb.2.trans (max_le le_rfl ((pow_le_pow_left₀ hy l' 32).trans (by norm_num)))
    exact le_max_of_le_left (by linarith)
  rcases le_total y (93/100) with v | v
  · have bb : b ≤ 1/10 :=
      hb.2.trans (max_le (by norm_num) ((pow_le_pow_left₀ hy v 32).trans (by norm_num)))
    exact le_max_of_le_left (by linarith)
  have d : 92/1000 ≤ y^32 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) v 32)
  have xy := pow_le_pow_left₀ hy hxy 32
  have bb := hb.2.trans (max_le d le_rfl)
  have aa := ha.2.trans (max_le (d.trans xy) le_rfl)
  have g' := power_gain (a:=6/7) (d:=97/100) (q:=q) hy hxy
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) 31
  exact le_trans (by linarith only [he,aa,bb,g',xy] : e ≤ q^32) (major_power h0 h1)

def AtFive (q e : ℝ) : Prop :=
  (q ≤ 3/5 → e ≤ q/64) ∧ e ≤ max (q/16) (4*q-3)

lemma seven_le {x a : ℝ} (h : AtSeven x a) (h0 : 0 ≤ x) (h1 : x ≤ 1) : a ≤ x := by
  exact h.2.2.trans (max_le (by linarith) (by linarith))

lemma five_bounds {x y q a b e : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1)
    (hq : 4*x+y ≤ 5*q) (he : 5*e ≤ a+4*b) (ha : AtSeven x a) (hb : AtSeven y b) :
    AtFive q e := by
  constructor
  · intro h
    linarith [ha.1 (by linarith), hb.1 (by linarith)]
  have ax := seven_le ha (hy.trans hxy) hx
  have by' := seven_le hb hy (hxy.trans hx)
  rcases le_max_iff.mp ha.2.2 with ax' | ax'
  · rcases le_total y (763/1000) with u | u
    · exact le_max_of_le_left (by linarith [hb.1 u])
    rcases le_total x (4/5) with v | v
    · exact le_max_of_le_left (by linarith [ha.2.1 v, hb.2.1 (hxy.trans v)])
    refine le_max_of_le_right ?_
    rcases le_total y (4/5) with t | t
    · linarith [hb.2.1 t]
    rcases le_max_iff.mp hb.2.2 with h | h <;> linarith
  · exact le_max_of_le_right (by linarith)

lemma three_bounds {x y q a b e : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1)
    (hq : 2*x+y ≤ 3*q) (he : 3*e ≤ a+2*b) (ha : AtFive x a) (hb : AtFive y b) :
    e ≤ max (q/32) (2*q-1) := by
  have by' : b ≤ y := hb.2.trans (max_le (by linarith) (by linarith))
  rcases le_max_iff.mp ha.2 with h | h
  · rcases le_total y (3/5) with l | l
    · exact le_max_of_le_left (by linarith [hb.1 l])
    refine le_max_of_le_right ?_
    rcases le_max_iff.mp hb.2 with v | v <;> linarith
  exact le_max_of_le_right (by linarith)

/-- In a cross-intersecting pair of families, q is the mass of the
complement of the right family, e the mass of the left family. -/
def Bound (P : Bits) (F : ℝ → ℝ → Prop) : Prop :=
  ∀ E B : Bits → Prop,
    (∀ s ⊆ P, E s → ∀ t ⊆ P, B t → ∃ r ∈ s, r ∈ t) →
    F (1-prob P B) (prob P E)

lemma condition {P : Bits} {p : ℕ} {F G : ℝ → ℝ → Prop} (hP : Good P)
    (hn : p ∉ P) (hp : p.Prime) (ih : Bound P F)
    (step : ∀ x y a b q e : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 → q ≤ 1 →
      (1-1/(p:ℝ))*x + (1/(p:ℝ))*y ≤ q →
      e ≤ (1/(p:ℝ))*a + (1-1/(p:ℝ))*b → F x a → F y b → G q e) :
    Bound (insert p P) G := by
  intro E B cross
  let U := fun t => B t ∨ B (insert p t)
  have e₁ := ih (fun s => E (insert p s)) B (by
    intro s hs he t ht hb
    obtain ⟨r,hr,hr'⟩ := cross _ (insert_subset_insert p hs) he t
      (ht.trans (subset_insert _ _)) hb
    rcases mem_insert.mp hr with rfl | hr
    · exact False.elim (hn (ht hr'))
    exact ⟨r,hr,hr'⟩)
  have e₀ := ih E U (by
    intro s hs he t ht hu
    have d := cross s (hs.trans (subset_insert _ _)) he
    rcases hu with h | h
    · exact d t (ht.trans (subset_insert _ _)) h
    obtain ⟨r,hr,hr'⟩ := d _ (insert_subset_insert p ht) h
    rcases mem_insert.mp hr' with rfl | hr'
    · exact False.elim (hn (hs hr))
    exact ⟨r,hr,hr'⟩)
  have z := prob_mono hP (E:=B) (F:=U) (fun _ _ h => Or.inl h)
  have z' := prob_mono hP (E:=fun t => B (insert p t)) (F:=U) (fun _ _ h => Or.inr h)
  have hi : Good (insert p P) := by unfold Good; rw [forall_mem_insert]; exact ⟨hp,hP⟩
  refine step _ _ _ _ _ _ (sub_nonneg.mpr (prob_range hP U).2)
    (sub_le_sub_left z 1) (sub_le_self _ (prob_range hP B).1)
    (sub_le_self _ (prob_range hi B).1) ?_ ?_ e₁ e₀
  · rw [prob_insert hn]
    linarith only [mul_le_mul_of_nonneg_left z' (show (0:ℝ) ≤ 1/p by positivity)]
  · rw [prob_insert hn]
    exact le_of_eq (add_comm _ _)

lemma big_bound (P : Bits) (hP : Good P) (h : ∀ p ∈ P, 13 ≤ p) :
    Bound P (fun q e => e ≤ q^32) := by
  induction P using Finset.induction_on with
  | empty =>
    intro E B cross
    by_cases he : E ∅
    · have hb : ¬ B ∅ := by
        intro hb
        obtain ⟨p,hp,_⟩ := cross ∅ (by simp) he ∅ (by simp) hb
        simp at hp
      simp [prob,he,hb]
    by_cases hb : B ∅ <;> simp [prob,he,hb]
  | @insert p P hn ih =>
    unfold Good at hP
    rw [forall_mem_insert] at hP h
    refine condition hP.2 hn hP.1 (ih hP.2 h.2) ?_
    intro x y a b q e hy hxy _ _ hq he ha hb
    have hp : (13:ℝ) ≤ p := by exact_mod_cast h.1
    have hl : (0:ℝ) ≤ 1-1/p := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    exact he.trans ((add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
      (mul_le_mul_of_nonneg_left hb hl)).trans (gain_large hp hy hxy hq))

def large (P : Bits) : Bits := insert 7 (insert 11 P)
def tail (P : Bits) : Bits := insert 5 (large P)
def allBits (P : Bits) : Bits := insert 3 (tail P)

lemma prime_aux {P : Bits} (hP : Good P) (h : ∀ p ∈ P, 13 ≤ p) :
    Good (allBits P) ∧ (3 ∉ tail P) ∧ (5 ∉ large P) ∧ (7 ∉ insert 11 P) ∧ (11 ∉ P) := by
  have hh : ∀ i < 13, i ∉ P := fun i hi hmem => (h i hmem).not_gt hi
  simp only [Good,allBits,tail,large,forall_mem_insert]
  exact ⟨⟨by decide, by decide, by decide, by decide, hP⟩, by simp [hh 3 (by decide)],
    by simp [hh 5 (by decide)], by simp [hh 7 (by decide)],hh _ (by decide)⟩

lemma even_bound (P : Bits) (hP : Good P) (h : ∀ p ∈ P, 13 ≤ p) :
    Bound (allBits P) (fun q e => e ≤ max (q/32) (2*q-1)) := by
  obtain ⟨g,h₃,h₅,h₇,h₁₁⟩ := prime_aux hP h
  have g' : Good (tail P) := fun p hp => g p (mem_insert_of_mem hp)
  have g'' : Good (large P) := fun p hp => g' p (mem_insert_of_mem hp)
  have gb : Good (insert 11 P) := fun p hp => g'' p (mem_insert_of_mem hp)
  have b₁₁ : Bound (insert 11 P) AtEleven := by
    refine condition hP h₁₁ (by decide) (big_bound P hP h) ?_
    intro x y a b q e hy hxy hx _ hq he ha hb
    norm_num at hq he
    exact eleven_bounds hy hxy hx (by linarith) (by linarith)
  have b₇ : Bound (large P) AtSeven := by
    refine condition gb h₇ (by decide) b₁₁ ?_
    intro x y a b q e hy hxy hx h1 hq he ha hb
    norm_num at hq he
    exact seven_bounds hy hxy hx (by linarith) h1 (by linarith) ha hb
  have b₅ : Bound (tail P) AtFive := by
    refine condition g'' h₅ (by decide) b₇ ?_
    intro x y a b q e hy hxy hx _ hq he ha hb
    norm_num at hq he
    exact five_bounds hy hxy hx (by linarith) (by linarith) ha hb
  refine condition g' h₃ (by decide) b₅ ?_
  intro x y a b q e hy hxy hx _ hq he ha hb
  norm_num at hq he
  exact three_bounds hy hxy hx (by linarith) (by linarith) ha hb

/-- Round each reciprocal up on a common grid. -/
def price (p : ℕ) := 362 / p + 1
def score (s : Bits) := ∑ p ∈ s, price p
def den (P : Bits) := ∏ p ∈ P, p
def mass (P s : Bits) := ∏ p ∈ P \ s, (p-1)

lemma mass_wt {P : Bits} (hP : Good P) (s : Bits) :
    (mass P s : ℝ) = (den P : ℝ) * wt P s := by
  have f : (P.filter (fun p => p ∉ s)) = P \ s := by ext; simp
  have r : ∏ p ∈ P, (if p ∈ s then (1:ℝ) else (↑(p-1:ℕ):ℝ)) = (mass P s : ℝ) := by
    rw [prod_ite, prod_const_one, one_mul, f, mass, Nat.cast_prod]
  rw [← r,den,Nat.cast_prod,wt,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : (0:ℝ) < p := by exact_mod_cast (hP p hp).pos
  split
  · field_simp
  rw [Nat.cast_sub (hP p hp).pos, Nat.cast_one]
  field_simp

lemma cum_mass {P : Bits} (hP : Good P) (E : Bits → Prop) [DecidablePred E] :
    ((∑ s ∈ P.powerset with E s, mass P s : ℕ):ℝ) = (den P:ℝ) * prob P E := by
  rw [Nat.cast_sum,prob_eq,mul_sum]
  apply sum_congr (by congr)
  exact fun s _ => mass_wt hP s

lemma mass_le {P : Bits} (hP : Good P) (E : Bits → Prop) [DecidablePred E] :
    ∑ s ∈ P.powerset with E s, mass P s ≤ den P := by
  have h := (cum_mass hP E).le.trans (mul_le_of_le_one_right (by positivity) (prob_range hP E).2)
  exact_mod_cast h

def code (P : Bits) (B : ℕ) := ∏ p ∈ P, (B^price p + (p-1))

lemma code_eq (P : Bits) (B : ℕ) :
    code P B = ∑ s ∈ P.powerset, B^score s * mass P s := by
  unfold code
  rw [prod_add (fun p => B^price p) (fun p => p-1)]
  apply sum_congr rfl
  intro s _
  rw [prod_pow_eq_pow_sum]
  rfl

/-- Two ordinary remainders recover a cumulative coefficient sum. The
entire distribution has weight below B-1, so neither step loses a carry. -/
lemma decode {P : Bits} (hP : Good P) {B : ℕ} (hb : den P < B-1) (c : ℕ) :
    code P B % B^c % (B-1) = ∑ s ∈ P.powerset with score s < c, mass P s := by
  let V := P.powerset.filter (fun s => score s < c)
  have hm : ∑ s ∈ V, mass P s < B-1 := (mass_le hP (fun s => score s < c)).trans_lt hb
  have hB : 0 < B := by omega
  have l : (∑ s ∈ V, B^score s * mass P s) < B^c := by
    cases c with
    | zero => simp [V]
    | succ n =>
      calc
        _ ≤ ∑ s ∈ V, B^n * mass P s := by
          apply sum_le_sum
          intro s hs
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB
            (Nat.le_of_lt_succ (mem_filter.mp hs).2))
        _ = B^n * ∑ s ∈ V, mass P s := (mul_sum _ _ _).symm
        _ < B^n*B := Nat.mul_lt_mul_of_pos_left (hm.trans_le (Nat.sub_le _ _)) (by positivity)
        _ = _ := (pow_succ _ _).symm
  have div : B^c ∣ ∑ s ∈ P.powerset with ¬ score s < c, B^score s * mass P s := by
    apply dvd_sum
    intro s hs
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow B (le_of_not_gt (mem_filter.mp hs).2)) _
  rw [code_eq, ← sum_filter_add_sum_filter_not _ (fun s => score s < c),
    Nat.add_mod, Nat.mod_eq_zero_of_dvd div, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt l]
  have r : (∑ s ∈ V, B^score s * mass P s) ≡ ∑ s ∈ V, mass P s [MOD B-1] := by
    have e : B ≡ 1 [MOD B-1] := ((Nat.modEq_iff_dvd' hB).mpr (dvd_refl _)).symm
    apply Nat.ModEq.sum
    intro s _
    simpa only [one_pow,one_mul] using (e.pow (score s)).mul (Nat.ModEq.refl (mass P s))
  exact Eq.trans r (Nat.mod_eq_of_lt hm)

def shortList : List ℕ := (List.range 501).filter fun n => decide (7 ≤ n ∧ Nat.Prime n)
def core : Bits := shortList.toFinset

lemma mem_core {p : ℕ} : p ∈ core ↔ 7 ≤ p ∧ p.Prime ∧ p ≤ 500 := by
  simp only [core,shortList,List.mem_toFinset,List.mem_filter,List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h,h₁,h₂⟩; exact ⟨h₁,h₂,by omega⟩
  rintro ⟨h₁,h₂,h⟩; exact ⟨by omega,h₁,h₂⟩

lemma core_good : Good core := fun _ h => (mem_core.mp h).2.1

def radix : ℕ := 2^700
def cert (z d c v : ℕ) : Prop := v*d ≤ (z % radix^c % (radix-1))*100000

lemma cert_correct {c v : ℕ} (h : den core < radix - 1)
    (hc : cert (code core radix) (den core) c v) :
    (v:ℝ)/100000 ≤ prob core (fun s => score s < c) := by
  have hp : 0 < den core := prod_pos fun p he => (core_good p he).pos
  unfold cert at hc
  rw [decode core_good h] at hc
  have e := cum_mass core_good (fun s => score s < c)
  have r : (v:ℝ) * den core ≤
      ((∑ s ∈ core.powerset with score s < c, mass core s : ℕ):ℝ)*100000 := by
    exact_mod_cast hc
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < den core by exact_mod_cast hp)
  rw [e] at r
  linarith only [r]

/-- The only numerical table used below. The entries name a grid cutoff
and an integral lower bound for the mass, in units of 1/100000. -/
def tableOK (z d : ℕ) : Prop :=
  d < radix-1 ∧
  (cert z d 5 44499 ∧ cert z d 0 0 ∧ cert z d 0 0) ∧
  (cert z d 28 69500 ∧ cert z d 22 64967 ∧ cert z d 2 35411) ∧
  (cert z d 50 83404 ∧ cert z d 44 82172 ∧ cert z d 24 67945) ∧
  (cert z d 61 93340 ∧ cert z d 55 90714 ∧ cert z d 35 78521) ∧
  (cert z d 68 95303 ∧ cert z d 62 94011 ∧ cert z d 42 81572) ∧
  (cert z d 70 95733 ∧ cert z d 64 94448 ∧ cert z d 44 82172)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
lemma certificate : tableOK (code core radix) (den core) := by
  have hn : shortList.Nodup := List.nodup_range.filter _
  unfold code den core
  rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn]
  unfold tableOK cert
  decide +kernel

def cdf (j : ℕ) : ℝ := prob core fun s => score s < j

def below (x h : ℝ) (c : ℕ) : Prop :=
  c = 0 ∨ ((c:ℝ)-1)/363 + h < 21*x/100

lemma score_table {x : ℝ} (hl : 1/10 ≤ x) (hu : x ≤ 20/21) :
    ∃ c d e : ℕ, below x (9/1000) c ∧ below x (25/1000) d ∧ below x (80/1000) e ∧
      x < 9000/10000*cdf c + 872/10000*cdf d + 115/10000*cdf e := by
  obtain ⟨h, r₁,r₂,r₃,r₄,r₅,r₆⟩ := certificate
  have cr (c v : ℕ) (hc : cert (code core radix) (den core) c v) :
      (v:ℝ)/100000 ≤ cdf c := cert_correct h hc
  by_cases u₁ : x ≤ 2/5
  · refine ⟨5,0,0, ?_, ?_, ?_, ?_⟩
    · norm_num [below]; linarith
    · norm_num [below]
    · norm_num [below]
    · linarith only [u₁,cr 5 44499 r₁.1, cr 0 0 r₁.2.1, cr 0 0 r₁.2.2]
  by_cases u₂ : x ≤ 686/1000
  · refine ⟨28,22,2, ?_, ?_, ?_, ?_⟩
    · norm_num [below]; linarith
    · norm_num [below]; linarith
    · norm_num [below]; linarith
    · linarith only [u₂,cr 28 69500 r₂.1, cr 22 64967 r₂.2.1, cr 2 35411 r₂.2.2]
  by_cases u₃ : x ≤ 83/100
  · refine ⟨50,44,24, ?_, ?_, ?_, ?_⟩
    · norm_num [below]; linarith
    · norm_num [below]; linarith
    · norm_num [below]; linarith
    · linarith only [u₃,cr 50 83404 r₃.1, cr 44 82172 r₃.2.1, cr 24 67945 r₃.2.2]
  by_cases u₄ : x ≤ 928/1000
  · refine ⟨61,55,35, ?_, ?_, ?_, ?_⟩
    · norm_num [below]; linarith
    · norm_num [below]; linarith
    · norm_num [below]; linarith
    · linarith only [u₄,cr 61 93340 r₄.1, cr 55 90714 r₄.2.1, cr 35 78521 r₄.2.2]
  by_cases u₅ : x ≤ 9485/10000
  · refine ⟨68,62,42, ?_, ?_, ?_, ?_⟩
    · norm_num [below]; linarith
    · norm_num [below]; linarith
    · norm_num [below]; linarith
    · linarith only [u₅,cr 68 95303 r₅.1, cr 62 94011 r₅.2.1, cr 42 81572 r₅.2.2]
  refine ⟨70,64,44, ?_, ?_, ?_, ?_⟩
  · norm_num [below]; linarith
  · norm_num [below]; linarith
  · norm_num [below]; linarith
  · linarith only [hu,cr 70 95733 r₆.1, cr 64 94448 r₆.2.1, cr 44 82172 r₆.2.2]

lemma av_union {P Q : Bits} (hd : Disjoint P Q) (f : Bits → ℝ) :
    av (P ∪ Q) f = av P (fun s => av Q (fun t => f (s ∪ t))) := by
  induction P using Finset.induction_on generalizing f with
  | empty => simp
  | @insert p P hn ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union, av_insert (by simp [hn,hd.1] : p ∉ P ∪ Q), av_insert hn]
    rw [ih hd.2, ih hd.2]
    simp only [insert_union]

def load (s : Bits) : ℝ := ∑ p ∈ s, 1 / (p:ℝ)
def second (s : Bits) : ℝ := ∑ p ∈ s, 1 / (p:ℝ)^2

lemma load_insert {p : ℕ} {s : Bits} (hn : p ∉ s) :
    load (insert p s) = 1 / (p:ℝ) + load s := sum_insert hn

lemma load_union {s t : Bits} (h : Disjoint s t) :
    load (s ∪ t) = load s + load t := sum_union h

lemma load_nonneg (s : Bits) : 0 ≤ load s := sum_nonneg fun _ _ => by positivity

lemma second_nonneg (s : Bits) : 0 ≤ second s := sum_nonneg fun _ _ => by positivity

lemma mean_load (P : Bits) : av P load = second P := by
  induction P using Finset.induction_on with
  | empty => simp [load,second]
  | @insert p P hn ih =>
    have h : av P (fun s => load (insert p s)) = av P (fun s => 1 / (p:ℝ) + load s) :=
      av_congr (fun s hs => load_insert (fun hi => hn (hs hi)))
    rw [av_insert hn,h,av_add,av_const,ih]
    unfold second
    rw [sum_insert hn]
    ring

lemma square_load (P : Bits) {r : ℝ} (h : ∀ p ∈ P, 1/(p:ℝ) ≤ r) :
    av P (fun s => load s ^ 2) ≤ second P ^ 2 + r * second P := by
  induction P using Finset.induction_on with
  | empty => simp [load,second]
  | @insert p P hn ih =>
    rw [forall_mem_insert] at h
    let c := 1/(p:ℝ)
    have eq : av P (fun s => load (insert p s)^2) =
        av P (fun s => load s^2 + (2*c)*load s + c^2) := by
      apply av_congr
      intro s hs
      rw [load_insert (fun h' => hn (hs h'))]
      unfold c
      ring
    have es : second (insert p P) = c^2 + second P := by
      rw [second,sum_insert hn]
      simp [c,second]
    rw [es,av_insert hn,eq,av_add,av_add,av_const,av_mul,mean_load]
    dsimp only [c] at *
    have z := mul_le_mul_of_nonneg_right h.1 (sq_nonneg (1/(p:ℝ)))
    linarith only [ih h.2,z,sq_nonneg ((1/(p:ℝ))^2)]

/-- A telescoping bound for the reciprocal squares. -/
lemma tail_series (R M : ℕ) (hr : 1 ≤ R) :
    (∑ p ∈ Ioc R M, 1 / (p:ℝ)^2) ≤ 1 / (R:ℝ) := by
  by_cases h : R ≤ M
  · have stronger (j : ℕ) (hj : R ≤ j) :
        (∑ p ∈ Ioc R j, 1 / (p:ℝ)^2) ≤ 1 / (R:ℝ) - 1 / (j:ℝ) := by
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ j hj he =>
        have h0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
        have e : Ioc R (j+1) = insert (j+1) (Ioc R j) := by
          ext x; simp; omega
        rw [e, sum_insert (by simp)]
        have d : 1 / ((↑(j+1:ℕ):ℝ))^2 ≤ 1/(j:ℝ) - 1/((↑(j+1:ℕ):ℝ)) := by
          rw [Nat.cast_add_one]
          field_simp
          linarith
        linarith
    exact (stronger M h).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (by omega : M ≤ R),sum_empty]
    positivity

lemma second_le {P : Bits} {R : ℕ} (hR : 1 ≤ R) (h : ∀ p ∈ P, R < p) :
    second P ≤ 1 / (R:ℝ) := by
  have sub : P ⊆ Ioc R (P.sup id) := fun p hp =>
    mem_Ioc.mpr ⟨h p hp, Finset.le_sup (f:=id) hp⟩
  exact le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    (tail_series _ _ hR)

lemma markov (P : Bits) (hP : Good P) (f : Bits → ℝ) (hf : ∀ s, 0 ≤ f s)
    (E : Bits → Prop) {u : ℝ} (hu : ∀ s, ¬E s → u ≤ f s) :
    u*(1-prob P E) ≤ av P f := by
  rw [← prob_not, prob, ← av_mul]
  apply av_mono hP
  intro s _
  split
  · rw [mul_one]; exact hu s ‹_›
  rw [mul_zero]
  exact hf s

lemma long_load {Q : Bits} (hQ : Good Q) (h : ∀ p ∈ Q, 500 < p)
    (v : ℝ) (hv : 0 < v) :
    v^2*(1-prob Q (fun s => load s < v)) ≤ 1/125000 := by
  have u := second_le (by decide : 1 ≤ 500) h
  norm_num at u
  have j := square_load Q (r:=1/500) (by
    intro p hp
    have b : (500:ℝ) ≤ p := by exact_mod_cast (h p hp).le
    gcongr)
  refine le_trans (markov Q hQ (fun s => load s ^ 2) (fun _ => sq_nonneg _) _
    (u:=v^2) (fun _ ht => pow_le_pow_left₀ hv.le (le_of_not_gt ht) _)) ?_
  linarith [pow_le_pow_left₀ (second_nonneg Q) u 2]

lemma load_score {s : Bits} (hs : s ⊆ core) : load s ≤ (score s:ℝ)/363 := by
  rw [score,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro p hp
  have h := (core_good p (hs hp)).pos
  have b : 363 ≤ price p * p := by
    rw [price,add_mul,one_mul]
    exact Nat.lt_div_mul_add (a:=362) h
  rw [div_le_div_iff₀ (show (0:ℝ) < p by exact_mod_cast h) (by norm_num), one_mul]
  exact_mod_cast b

lemma use_cut {x h : ℝ} {s : Bits} {c : ℕ} (hs : s ⊆ core)
    (hc : below x h c) (hv : score s < c) : load s + h < 21*x/100 := by
  have h' : (score s:ℝ) + 1 ≤ c := by exact_mod_cast hv
  rcases hc with rfl | hu
  · omega
  linarith only [load_score hs,h',hu]

lemma conditional_cut {Q : Bits} (hQ : Good Q) (hh : ∀ p ∈ Q, 500 < p)
    (hd : Disjoint core Q) {s : Bits} (hs : s ⊆ core)
    {x v : ℝ} (hv : 0 < v) {c : ℕ} (hc : below x v c) (hs' : score s < c) :
    v^2*(1-prob Q (fun t => load (s ∪ t) < 21*x/100)) ≤ 1/125000 := by
  have m : prob Q (fun t => load t < v) ≤
      prob Q (fun t => load (s ∪ t) < 21*x/100) := by
    apply prob_mono hQ
    intro t ht h
    rw [load_union (Disjoint.mono hs ht hd)]
    exact lt_trans (add_lt_add_right h _) (use_cut hs hc hs')
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left m 1) (sq_nonneg v))
    (long_load hQ hh v hv)

def tick (E : Prop) : ℝ := if E then 1 else 0

lemma conditional_low {Q : Bits} (hQ : Good Q) (hh : ∀ p ∈ Q, 500 < p)
    (hd : Disjoint core Q) {s : Bits} (hs : s ⊆ core)
    {x : ℝ} {c d e : ℕ} (hc : below x (9/1000) c) (hd' : below x (25/1000) d)
    (he : below x (80/1000) e) :
    9000/10000*tick (score s < c) +
      872/10000*tick (score s < d) +
      115/10000*tick (score s < e) ≤
      prob Q (fun t => load (s ∪ t) < 21*x/100) := by
  unfold tick
  by_cases a : score s < e
  · have r := conditional_cut hQ hh hd hs (by norm_num) he a
    split_ifs <;> linarith only [r]
  rw [if_neg a]
  by_cases b : score s < d
  · have r := conditional_cut hQ hh hd hs (by norm_num) hd' b
    split_ifs <;> linarith only [r]
  rw [if_neg b]
  by_cases l : score s < c
  · have r := conditional_cut hQ hh hd hs (by norm_num) hc l
    rw [if_pos l]
    linarith only [r]
  rw [if_neg l]
  simpa using (prob_range hQ (fun t => load (s ∪ t) < 21*x/100)).1

lemma medium_load {P : Bits} (hP : Good P) (h7 : ∀ p ∈ P, 7 ≤ p)
    (hC : core ⊆ P) {x : ℝ} (hl : 1/10 ≤ x) (hu : x ≤ 20/21) :
    x < prob P (fun t => load t < 21*x/100) := by
  let Q := P \ core
  have hQ : Good Q := fun p hp => hP p (mem_sdiff.mp hp).1
  have hh : ∀ p ∈ Q, 500 < p := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact lt_of_not_ge (fun he => hn (mem_core.mpr ⟨h7 p hp,hP p hp,he⟩))
  have hd : Disjoint core Q := disjoint_sdiff
  obtain ⟨c,d,e,hc,hd',he,hx⟩ := score_table hl hu
  have low := av_mono core_good (fun s hs => conditional_low hQ hh hd hs hc hd' he)
  rw [av_add,av_add,av_mul,av_mul,av_mul] at low
  rw [show P = core ∪ Q from (union_sdiff_of_subset hC).symm,prob,av_union hd]
  unfold cdf prob at hx
  unfold prob tick at low
  exact lt_of_lt_of_le hx low

lemma avoid_weight {P Q : Bits} (hP : Good P) (hQ : Good Q) (hd : Disjoint P Q)
    (E : Bits → Prop) : wt P ∅ * prob Q E ≤ prob (P ∪ Q) E := by
  unfold prob
  rw [av_union hd]
  have eq : av Q (fun t => if E (∅ ∪ t) then (1:ℝ) else 0) =
      av Q (fun t => if E t then 1 else 0) := by simp
  refine le_trans (le_of_eq (congrArg (wt P ∅ * ·) eq.symm)) ?_
  refine single_le_sum (f:=fun s => wt P s * prob Q (fun t => E (s ∪ t))) ?_
    (show ∅ ∈ P.powerset by simp)
  intro s _
  exact mul_nonneg (wt_pos hP _).le (prob_range hQ _).1

/-- Multiply (1-1/p)^2 ≥ (p-2)/p over the odd primes starting at 7. -/
lemma avoid_small (P : Bits) (R : ℕ) (hr : 5 ≤ R) (hp : Good P)
    (h : ∀ p ∈ P, 7 ≤ p ∧ p ≤ R) : 5 ≤ (R:ℝ)*wt P ∅ ^ 2 := by
  induction P using Finset.induction_on_max generalizing R with
  | empty =>
    have r : (5:ℝ) ≤ R := by exact_mod_cast hr
    simpa [wt] using r
  | insert p P lt ih =>
    unfold Good at hp
    rw [forall_mem_insert] at hp h
    have hn : p ∉ P := fun v => (lt _ v).false
    have prev := ih (p-2) (by omega) hp.2 (by
      intro a ha
      have v := h.2 a ha
      obtain ⟨m,hm⟩ := hp.1.odd_of_ne_two (by omega)
      obtain ⟨n,hj⟩ := (hp.2 a ha).odd_of_ne_two (by omega)
      have := lt a ha
      omega)
    have hpR : (p:ℝ) ≤ R := by exact_mod_cast h.1.2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.1.pos
    have hl : ((p-2:ℕ):ℝ) ≤ (R:ℝ) * (1-1/(p:ℝ))^2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hpR (sq_nonneg _))
      rw [Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat]
      field_simp
      nlinarith
    rw [wt_no hn (empty_subset P),mul_pow,← mul_assoc]
    exact prev.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))

lemma small_load {P : Bits} (hP : Good P) (h : ∀ p ∈ P, 7 ≤ p)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/10) :
    x < prob P (fun s => load s < 21*x/100) := by
  let R := ⌈15/x⌉₊
  have r : (15:ℝ)/x ≤ R := Nat.le_ceil _
  have r' : (R:ℝ) < 15/x + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₁ : 15 ≤ (R:ℝ)*x := (div_le_iff₀ hx).mp r
  have h₂ : (R:ℝ)*x ≤ 16 := by
    have := (lt_div_iff₀ hx).mp (show (R:ℝ)-1 < 15/x by linarith)
    linarith
  have hR : (5:ℝ) ≤ R := by nlinarith
  have hR' : 5 ≤ R := by exact_mod_cast hR
  let A := P.filter (fun p => p ≤ R)
  let Q := P.filter (fun p => ¬p ≤ R)
  have ha : Good A := fun p hp => hP p (mem_filter.mp hp).1
  have hq : Good Q := fun p hp => hP p (mem_filter.mp hp).1
  have hd : Disjoint A Q := disjoint_filter_filter_not _ _ _
  have u : A ∪ Q = P := filter_union_filter_not_eq _ _
  have e := avoid_small A R hR' ha (fun p hp =>
    ⟨h p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have f : 3*x/2 < wt A ∅ := by
    by_contra! he
    have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos ha ∅).le he 2)
      (show (0:ℝ) ≤ R by positivity)
    nlinarith only [e,z,hu,mul_le_mul_of_nonneg_right h₂ hx.le]
  have z := second_le (P:=Q) (R:=R) (by omega)
    (fun _ hp => lt_of_not_ge (mem_filter.mp hp).2)
  have z' : 1 / (R:ℝ) ≤ x/15 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let E := fun s => load s < 21*x/100
  have m := markov Q hq load load_nonneg E (u:=21*x/100) (fun _ hn => le_of_not_gt hn)
  rw [mean_load] at m
  have big : 2/3 ≤ prob Q E := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [m,z,z',hx]
  rw [← u]
  refine lt_of_lt_of_le ?_ (avoid_weight ha hq hd E)
  exact lt_of_lt_of_le (by linarith : x < wt A ∅ * (2/3))
    (mul_le_mul_of_nonneg_left big (wt_pos ha ∅).le)

lemma find_light {U : Bits} (hU : Good U) (h7 : ∀ p ∈ U, 7 ≤ p)
    (hC : core ⊆ U) (B : Bits → Prop) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 32/63)
    (eq : 1-prob (insert 3 (insert 5 U)) B = q) :
    ∃ s ⊆ U, B s ∧ 5*load s ≤ 63*q/32 := by
  let V : Bits := {3,5}
  have g : Good V := by
    intro p hp
    simp [V] at hp
    rcases hp with rfl|rfl <;> decide
  have hV : wt V ∅ = 8/15 := by norm_num [V,wt]
  have hd : Disjoint V U := by
    rw [Finset.disjoint_left]
    intro p hp he
    simp [V] at hp
    have := h7 p he
    omega
  have hu : V ∪ U = insert 3 (insert 5 U) := by ext; simp [V]
  have small := avoid_weight g hU hd (fun s => ¬ B s)
  rw [hu,hV,prob_not (insert 3 (insert 5 U)) B,eq] at small
  by_contra! bad
  rcases hq.eq_or_lt with h0 | h0
  · have h : ¬ B ∅ := fun b => by
      have t := bad ∅ (empty_subset _) b
      simp [load,← h0] at t
    have a : wt U ∅ ≤ prob U (fun s => ¬ B s) := by
      rw [prob_eq]
      exact single_le_sum (fun s _ => (wt_pos hU s).le) (by simp [h])
    linarith [wt_pos hU ∅]
  let x := 15*q/8
  have tx : x < prob U (fun t => load t < 21*x/100) := by
    rcases le_total x (1/10) with l | l
    · exact small_load hU h7 (by unfold x; positivity) l
    exact medium_load hU h7 hC l (by unfold x; linarith)
  have z : prob U (fun t => load t < 21*x/100) ≤ prob U (fun s => ¬B s) :=
    prob_mono hU (by
      intro s hs hl hb
      unfold x at hl
      linarith [bad s hs hb])
  unfold x at tx z
  linarith

def mask (P : Bits) (x : ℕ) : Bits := P.filter fun p => p ∣ x
def area (X : Bits) : ℝ := X.card
def part (P s X : Bits) : Bits := X.filter fun x => mask P x = s
def mult (q : ℕ) (X : Bits) : Bits := X.filter fun x => q ∣ x
def piece (P s : Bits) (q m : ℕ) : ℝ := area (mult q (part P s (Ioc 0 m)))
def cost (P : Bits) : ℝ := 2 ^ P.card

lemma area_nonneg (X : Bits) : 0 ≤ area X := by unfold area; positivity
lemma area_le {X Y : Bits} (h : X ⊆ Y) : area X ≤ area Y := by
  unfold area
  exact_mod_cast card_le_card h

lemma mask_sub (P : Bits) (x : ℕ) : mask P x ⊆ P := filter_subset _ _

@[simp] lemma mem_mask {P : Bits} {x p : ℕ} : p ∈ mask P x ↔ p ∈ P ∧ p ∣ x :=
  mem_filter

lemma mask_yes {P s : Bits} {p x : ℕ} (hn : p ∉ P) (hs : s ⊆ P) :
    mask (insert p P) x = insert p s ↔ p ∣ x ∧ mask P x = s := by
  have a := fun h => hn (hs h)
  constructor
  · intro h
    have hd := (mem_mask.mp (show p ∈ mask (insert p P) x by rw [h];simp)).2
    refine ⟨hd,?_⟩
    ext i
    by_cases hi : i = p
    · subst i; simp [hn,show p ∉ s from a]
    have e := Finset.ext_iff.mp h i
    simpa [hi] using e
  rintro ⟨hd,rfl⟩
  ext i
  simp
  grind

lemma mask_no {P s : Bits} {p x : ℕ} (hn : p ∉ P) (hs : s ⊆ P) :
    mask (insert p P) x = s ↔ ¬ p ∣ x ∧ mask P x = s := by
  have a : p ∉ s := fun h => hn (hs h)
  constructor
  · intro h
    have hd : ¬ p ∣ x := fun d => a (h ▸ mem_mask.mpr ⟨mem_insert_self _ _,d⟩)
    refine ⟨hd,?_⟩
    ext i
    by_cases hi : i = p
    · subst i; simp [a,hd]
    simpa [hi] using Finset.ext_iff.mp h i
  rintro ⟨hd,rfl⟩
  ext i
  simp
  grind

lemma split_area (X : Bits) (E : ℕ → Prop) [DecidablePred E] [∀ i, Decidable (¬ E i)] :
    area (X.filter E) + area (X.filter fun x => ¬ E x) = area X := by
  unfold area
  exact_mod_cast card_filter_add_card_filter_not (s:=X) E

lemma piece_yes {P s : Bits} {p q : ℕ} (hn : p ∉ P)
    (hs : s ⊆ P) (cop : p.Coprime q) (m : ℕ) :
    piece (insert p P) (insert p s) q m = piece P s (p*q) m := by
  unfold piece
  congr 1
  ext x
  simp only [mult,part,mem_filter,mask_yes hn hs]
  exact ⟨fun ⟨⟨h,d,e⟩,f⟩ => ⟨⟨h,e⟩,cop.mul_dvd_of_dvd_of_dvd d f⟩,
    fun ⟨⟨h,e⟩,g⟩ => ⟨⟨h,dvd_of_mul_right_dvd g,e⟩,dvd_of_mul_left_dvd g⟩⟩

lemma piece_no {P s : Bits} {p q : ℕ} (hn : p ∉ P)
    (hs : s ⊆ P) (cop : p.Coprime q) (m : ℕ) :
    piece (insert p P) s q m = piece P s q m - piece P s (p*q) m := by
  let X := mult q (part P s (Ioc 0 m))
  have a : X.filter (fun x => p ∣ x) = mult (p*q) (part P s (Ioc 0 m)) := by
    ext x
    simp only [X,mult,mem_filter]
    exact ⟨fun ⟨⟨h,d⟩,f⟩ => ⟨h,cop.mul_dvd_of_dvd_of_dvd f d⟩,
      fun ⟨h,e⟩ => ⟨⟨h,dvd_of_mul_left_dvd e⟩,dvd_of_mul_right_dvd e⟩⟩
  have b : X.filter (fun x => ¬p ∣ x) = mult q (part (insert p P) s (Ioc 0 m)) := by
    ext x
    simp only [X,mult,part,mem_filter,mask_no hn hs]
    tauto
  have z := split_area X (fun x => p ∣ x)
  rw [a,b] at z
  rw [eq_sub_iff_add_eq,add_comm]
  exact z

lemma round_error {q m : ℕ} (hq : 0 < q) :
    |((m/q : ℕ):ℝ)-(m:ℝ)/q| ≤ 1 := by
  have h : (0:ℝ) < q := by exact_mod_cast hq
  have l : ((m/q:ℕ):ℝ) ≤ (m:ℝ)/q := by
    rw [le_div_iff₀ h]
    exact_mod_cast Nat.div_mul_le_self m q
  have u : (m:ℝ)/q ≤ ((m/q:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ h,add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a:=m) hq).le
  rw [abs_le]
  constructor <;> linarith

/-- The cost of fixing all the small-prime bits is independent of the extra
divisor q as long as it is coprime to the primes of the mask. -/
lemma discrepancy (P s : Bits) (q m : ℕ) (hP : Good P) (hs : s ⊆ P)
    (hq : 0 < q) (hc : ∀ p ∈ P, ¬p ∣ q) :
    |piece P s q m - (m:ℝ)/q * wt P s| ≤ cost P := by
  induction P using Finset.induction_on generalizing q s with
  | empty =>
    have es : s = ∅ := by simpa using hs
    subst s
    simpa [piece,area,part,mask,mult,wt,cost,Nat.Ioc_filter_dvd_card_eq_div] using
      (round_error (m:=m) hq)
  | @insert p P hn ih =>
    unfold Good at hP
    rw [forall_mem_insert] at hP hc
    have cop := hP.1.coprime_iff_not_dvd.mpr hc.1
    have h2 : ∀ r ∈ P, ¬ r ∣ p*q := by
      intro r hr d
      rcases (hP.2 r hr).dvd_mul.mp d with u | v
      · exact hn ((hP.1.dvd_iff_eq (hP.2 r hr).ne_one).mp u ▸ hr)
      exact hc.2 r hr v
    have ce : cost (insert p P) = cost P + cost P := by
      rw [cost,card_insert_of_notMem hn,pow_succ,cost]
      ring
    rw [ce]
    have hps := mem_powerset.mpr hs
    rw [powerset_insert, mem_union] at hps
    rcases hps with he | he
    · have sub := mem_powerset.mp he
      have e : (m:ℝ)/q * wt (insert p P) s =
          (m:ℝ)/q * wt P s - (m:ℝ)/↑(p*q:ℕ) * wt P s := by
        rw [wt_no hn sub,Nat.cast_mul]
        simp only [div_eq_mul_inv,mul_inv]
        ring
      rw [piece_no hn sub cop,e,sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add (ih s q hP.2 sub hq hc.2)
        (ih s _ hP.2 sub (Nat.mul_pos hP.1.pos hq) h2))
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    have sub := mem_powerset.mp ht
    have e : (m:ℝ)/q * wt (insert p P) (insert p t) =
        (m:ℝ)/↑(p*q:ℕ) * wt P t := by
      rw [wt_yes hn,Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    rw [piece_yes hn sub cop,e]
    exact le_trans (ih t _ hP.2 sub (Nat.mul_pos hP.1.pos hq) h2)
      (le_add_of_nonneg_right (by unfold cost; positivity))

def rest (X : Bits) := X.filter (fun x => ¬2 ∣ x)
def frequent (P T : Bits) (η w : ℝ) (s : Bits) : Prop := η*wt P s*w ≤ area (part P s T)
def Fits (P : Bits) (η w : ℝ) : Prop :=
  ∀ s ⊆ P, 4 * cost P ≤ η * wt P s * w

lemma good_one {P : Bits} (gp : Good P) : ∀ p ∈ P, ¬p ∣ 1 :=
  fun p h => (gp p h).not_dvd_one

lemma good_two {P : Bits} (gp : Good P) (hn : 2 ∉ P) : ∀ p ∈ P, ¬p ∣ 2 := by
  intro p hp d
  exact hn ((Nat.prime_two.dvd_iff_eq (gp p hp).ne_one).mp d ▸ hp)

lemma band_eq {l r : ℕ} (hl : l ≤ r) (P s : Bits) (q : ℕ) :
    area (mult q (part P s (Ioc l r))) = piece P s q r - piece P s q l := by
  have hd : Disjoint (mult q (part P s (Ioc 0 l))) (mult q (part P s (Ioc l r))) := by
    apply Disjoint.mono (filter_subset _ _ |>.trans (filter_subset _ _))
      (filter_subset _ _ |>.trans (filter_subset _ _))
    rw [Ioc_disjoint_Ioc]
    omega
  rw [eq_sub_iff_add_eq,add_comm]
  unfold piece
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le l) hl]
  simp only [part,mult,filter_union] at *
  rw [area,area,area,card_union_of_disjoint hd,Nat.cast_add]

lemma band_error {P s : Bits} {q l r : ℕ} (hl : l ≤ r) (gp : Good P) (hs : s ⊆ P)
    (hq : 0 < q) (hc : ∀ p ∈ P, ¬p ∣ q) :
    |area (mult q (part P s (Ioc l r))) - ((r:ℝ)-l)/q*wt P s| ≤ 2 * cost P := by
  rw [band_eq hl, sub_div, sub_mul,sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (discrepancy P s q r gp hs hq hc)
    (discrepancy P s q l gp hs hq hc))

lemma count_even {P s E : Bits} {l r : ℕ} (hl : l ≤ r) (gp : Good P) (hn : 2 ∉ P)
    (hs : s ⊆ P) (sub : E ⊆ mult 2 (Ioc l r)) :
    area (part P s E) ≤ ((r:ℝ)-l)/2 * wt P s + 4 * cost P := by
  have he := abs_le.mp (band_error hl gp hs (by decide : 0 < 2) (good_two gp hn))
  have hm : part P s E ⊆ mult 2 (part P s (Ioc l r)) := by
    intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    obtain ⟨hx,hd⟩ := mem_filter.mp (sub hx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hg⟩,hd⟩
  push_cast at he
  linarith [area_le hm]

lemma count_odd {P s E : Bits} {l r : ℕ} (hl : l ≤ r) (gp : Good P) (hn : 2 ∉ P)
    (hs : s ⊆ P) (sub : E ⊆ rest (Ioc l r)) :
    area (part P s E) ≤ ((r:ℝ)-l)/2 * wt P s + 4 * cost P := by
  have he := abs_le.mp (band_error hl gp hs (by decide : 0 < 2) (good_two gp hn))
  have ht := abs_le.mp (band_error hl gp hs (by decide : 0 < 1) (good_one gp))
  have hm : part P s E ⊆ rest (part P s (Ioc l r)) := by
    intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    obtain ⟨hx,hd⟩ := mem_filter.mp (sub hx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hg⟩,hd⟩
  have eq : area (mult 2 (part P s (Ioc l r))) + area (rest (part P s (Ioc l r))) =
      area (part P s (Ioc l r)) := split_area _ (fun n => 2 ∣ n)
  have one : mult 1 (part P s (Ioc l r)) = part P s (Ioc l r) := by ext; simp [mult]
  rw [one] at ht
  push_cast at ht he
  linarith [area_le hm]

lemma sum_parts (P T : Bits) : ∑ s ∈ P.powerset, area (part P s T) = area T := by
  have eq : T.filter (fun x => mask P x ∈ P.powerset) = T :=
    filter_true_of_mem (fun i _ => mem_powerset.mpr (mask_sub P i))
  unfold area part
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter T P.powerset (mask P), eq]

lemma heavy_upper {P T : Bits} {η w v : ℝ} (h : Fits P η w)
    (bound : ∀ s ⊆ P, area (part P s T) ≤ v * wt P s + 4 * cost P) :
    area T ≤ v * prob P (frequent P T η w) + η*w := by
  let f := fun s => tick (frequent P T η w s)
  have e : v * prob P (frequent P T η w) + η*w = av P (fun s => v*f s + η*w) := by
    rw [av_add,av_mul,av_const]
    rfl
  rw [e,← sum_parts P T]
  apply sum_le_sum
  intro s hs
  have u := mem_powerset.mp hs
  dsimp [f,tick]
  split
  · linarith only [h s u,bound s u]
  · rename_i ne
    unfold frequent at ne
    linarith only [ne]

lemma count_other {O : Bits} {l r : ℕ} (hl : l ≤ r) (sub : O ⊆ rest (Ioc l r)) :
    area O ≤ ((r:ℝ)-l)/2 + 4 := by
  have h := count_odd (P:=∅) (s:=∅) hl (by simp [Good]) (by simp) (by simp) sub
  simpa [part,mask,wt,cost] using h

end
end Incidence

namespace Incidence
open Finset Filter
open scoped Classical
noncomputable section

def weights (P : Bits) := insert (1:ℝ) (P.powerset.image (wt P))

lemma weight_mem {P s : Bits} (hs : s ⊆ P) : wt P s ∈ weights P :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_powerset.mpr hs))

lemma weight_pos {P : Bits} (hp : Good P) {r : ℝ} (hr : r ∈ weights P) : 0 < r := by
  rcases mem_insert.mp hr with rfl | h
  · norm_num
  obtain ⟨s,_,rfl⟩ := mem_image.mp h
  exact wt_pos hp s

def Wide (P : Bits) (η : ℝ) (C w : ℕ) : Prop :=
  ∀ r ∈ weights P, 4*cost P ≤ η*r*w ∧ 16*(C:ℝ)*cost P^2 < η^2*r^2*w

lemma eventually_wide (P : Bits) (hP : Good P) {η : ℝ} (h : 0 < η) (C : ℕ) :
    ∀ᶠ w in atTop, Wide P η C w := by
  unfold Wide
  rw [eventually_all_finset]
  intro r hr
  have b := weight_pos hP hr
  obtain ⟨u,hu⟩ := exists_nat_gt (4*cost P / (η*r))
  obtain ⟨v,hv⟩ := exists_nat_gt (16*(C:ℝ)*cost P^2 / (η^2*r^2))
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop v] with w wu wv
  have hx : (u:ℝ) ≤ w := by exact_mod_cast wu
  have hy : (v:ℝ) ≤ w := by exact_mod_cast wv
  constructor
  · rw [mul_comm (η*r)]
    exact ((div_lt_iff₀ (by positivity)).mp (hu.trans_le hx)).le
  rw [mul_comm (η^2*r^2)]
  exact (div_lt_iff₀ (by positivity)).mp (hv.trans_le hy)

def beyond (R N : ℕ) := (Ioc R (2*N)).filter Nat.Prime

structure Scale (P : Bits) (η : ℝ) (C R N w : ℕ) : Prop where
  bits : ∀ p, p ∈ P ↔ Nat.Prime p ∧ p ≠ 2 ∧ p ≤ R
  ep : 0 < η
  rp : 500 ≤ R
  big : 32*(C:ℝ)^2 ≤ η^2*R
  cap : N ≤ C*w
  wp : 0 < w
  wide : Wide P η C w

variable {P : Bits} {η r : ℝ} {C R N w : ℕ}

lemma Scale.good (h : Scale P η C R N w) : Good P :=
  fun p hp => ((h.bits p).mp hp).1

lemma Scale.odd (h : Scale P η C R N w) : 2 ∉ P :=
  fun hp => ((h.bits 2).mp hp).2.1 rfl

lemma Scale.fits (h : Scale P η C R N w) : Fits P η w :=
  fun _ hs => (h.wide _ (weight_mem hs)).1

lemma Scale.small (h : Scale P η C R N w) : 4 ≤ η * w := by
  have z := (h.wide 1 (mem_insert_self _ _)).1
  have b : 1 ≤ cost P := one_le_pow₀ (by norm_num)
  linarith

lemma Scale.cap_real (h : Scale P η C R N w) : (N:ℝ) ≤ (C:ℝ)*w := by
  exact_mod_cast h.cap

def Controlled (R N : ℕ) (u : ℝ) (X : ℕ → Bits) : Prop :=
  (∑ p ∈ beyond R N, area (X p)^2) < u^2

lemma controlled (h : Scale P η C R N w) (hr : r ∈ weights P) (X : ℕ → Bits)
    (hx : ∀ p ∈ beyond R N, area (X p) ≤ (2*(C:ℝ)*w*r)/(p:ℝ) + cost P) :
    Controlled R N (η*r*w) X := by
  let b := 2*(C:ℝ)*w*r
  have h0 : 0 < (w:ℝ) := by exact_mod_cast h.wp
  have h1 : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by have := h.rp; omega)
  have hs : second (beyond R N) ≤ 1/(R:ℝ) :=
    second_le (by have := h.rp; omega) (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1)
  have hc : ((beyond R N).card:ℝ) ≤ 2*(C:ℝ)*w := by
    have hcard : (beyond R N).card ≤ 2*N :=
      (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    have hc' : ((beyond R N).card:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hcard
    linarith [h.cap_real]
  have qa : 2*b^2*second (beyond R N) ≤ (η*r*w)^2/4 := by
    refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*b^2)) ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ h1]
    unfold b
    linarith only [mul_le_mul_of_nonneg_right h.big (sq_nonneg (r*(w:ℝ)))]
  have qb : ((beyond R N).card:ℝ)*(2*cost P^2) < (η*r*w)^2/4 := by
    have u := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*cost P^2)
    linarith only [u,mul_lt_mul_of_pos_right (h.wide r hr).2 h0]
  unfold Controlled
  calc
    _ ≤ ∑ p ∈ beyond R N, (2*b^2*(1/(p:ℝ)^2)+2*cost P^2) := by
      apply sum_le_sum
      intro p hp
      refine le_trans (pow_le_pow_left₀ (area_nonneg _) (hx p hp) 2) ?_
      change (b / (p:ℝ) + cost P)^2 ≤ _
      simp only [div_eq_mul_inv, ← inv_pow]
      nlinarith only [sq_nonneg (b * (p:ℝ)⁻¹ - cost P)]
    _ = 2*b^2*second (beyond R N)+ ((beyond R N).card:ℝ)*(2*cost P^2) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      rfl
    _ < _ := by linarith only [qa,qb,sq_nonneg (η*r*(w:ℝ))]

lemma controlled_part (h : Scale P η C R N w) {T s : Bits}
    (sub : T ⊆ Ioc 0 (2*N)) (hs : s ⊆ P) :
    Controlled R N (η*wt P s*w) (fun p => mult p (part P s T)) := by
  apply controlled h (weight_mem hs)
  intro p hp
  obtain ⟨t,pr⟩ := mem_filter.mp hp
  have ne : ∀ q ∈ P, ¬q ∣ p := by
    intro q hq d
    have := (pr.dvd_iff_eq (h.good q hq).ne_one).mp d
    have := ((h.bits q).mp hq).2.2
    have := (mem_Ioc.mp t).1
    omega
  have u := (abs_le.mp (discrepancy P s p (2*N) h.good hs pr.pos ne)).2
  have m : area (mult p (part P s T)) ≤ piece P s p (2*N) := by
    apply area_le
    exact filter_subset_filter _ (filter_subset_filter _ sub)
  have z : (↑(2*N:ℕ):ℝ)/(p:ℝ) * wt P s ≤ (2*(C:ℝ)*w*wt P s)/(p:ℝ) := by
    rw [div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]
    have pos := wt_pos h.good s
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [h.cap_real])
      pos.le) (by positivity)
  linarith only [m,u,z]

end
end Incidence

namespace Incidence
open Finset Filter
open scoped Classical
noncomputable section

variable {P A T E Y : Bits} {η u v : ℝ} {C R N w : ℕ}

/-- Large primes cannot cover a rectangle of two dense classes. -/
lemma uncovered {X Z : ℕ → Bits} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : Controlled R N u X) (hz : Controlled R N v Z)
    (ha : u ≤ area A) (ht : v ≤ area T) :
    ∃ i ∈ A, ∃ j ∈ T, ∀ p ∈ beyond R N, i ∈ X p → j ∉ Z p := by
  by_contra! bad
  have sub : A ×ˢ T ⊆ (beyond R N).biUnion (fun p => X p ×ˢ Z p) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨p,hp,hi',hj'⟩ := bad i hi j hj
    exact mem_biUnion.mpr ⟨p,hp,mem_product.mpr ⟨hi',hj'⟩⟩
  have ct := (card_le_card sub).trans card_biUnion_le
  simp only [card_product] at ct
  have l : area A * area T ≤ ∑ p ∈ beyond R N, area (X p) * area (Z p) := by
    unfold area
    exact_mod_cast ct
  have d := (mul_le_mul ha ht hv (area_nonneg _)).trans l
  have c := sum_mul_sq_le_sq_mul_sq (beyond R N) (fun p => area (X p)) (fun p => area (Z p))
  have b := (pow_le_pow_left₀ (mul_nonneg hu hv) d 2).trans c
  rw [mul_pow] at b
  have hx0 : 0 ≤ ∑ p ∈ beyond R N, area (X p)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have hz0 : 0 ≤ ∑ p ∈ beyond R N, area (Z p)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  exact (not_lt_of_ge b) ((mul_le_mul_of_nonneg_right (le_of_lt hx) hz0).trans_lt
    (mul_lt_mul_of_pos_left hz (hx0.trans_lt hx)))

lemma even_cross (h : Scale P η C R N w) (se : E ⊆ Ioc 0 (2*N))
    (sy : Y ⊆ rest (Ioc 0 (2*N)))
    (cross : ∀ i ∈ E, ∀ j ∈ Y, ¬Nat.Coprime j i) :
    ∀ s ⊆ P, frequent P E η w s → ∀ t ⊆ P,
      frequent P Y η w t → ∃ p ∈ s, p ∈ t := by
  intro s hs he t ht hy
  have ysub : Y ⊆ Ioc 0 (2*N) := sy.trans (filter_subset _ _)
  have ep := h.ep
  have a := wt_pos h.good s
  have b := wt_pos h.good t
  obtain ⟨i,hi,j,hj,ex⟩ := uncovered (by positivity) (by positivity)
    (controlled_part h se hs) (controlled_part h ysub ht) he hy
  obtain ⟨hie,hsi⟩ := mem_filter.mp hi
  obtain ⟨hjy,htj⟩ := mem_filter.mp hj
  obtain ⟨p,hp,dj,di⟩ := Nat.Prime.not_coprime_iff_dvd.mp (cross i hie j hjy)
  have ne : p ≠ 2 := fun e => (mem_filter.mp (sy hjy)).2 (e ▸ dj)
  have lim : p ≤ R := by
    by_contra! gt
    have jj := mem_Ioc.mp (ysub hjy)
    have hi' : i ∈ mult p (part P s E) := mem_filter.mpr ⟨hi,di⟩
    have hj' : j ∈ mult p (part P t Y) := mem_filter.mpr ⟨hj,dj⟩
    exact ex p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,(Nat.le_of_dvd jj.1 dj).trans jj.2⟩,hp⟩)
      hi' hj'
  have pin := (h.bits p).mpr ⟨hp,ne,lim⟩
  exact ⟨p, hsi ▸ mem_mask.mpr ⟨pin,di⟩, htj ▸ mem_mask.mpr ⟨pin,dj⟩⟩

def marks (S : ℕ → Bits) (O : Bits) (p : ℕ) : Bits :=
  O.filter fun i => ∃ x ∈ S i, p ∣ x

lemma mark_bound {S : ℕ → Bits} {O : Bits}
    (hs : ∀ i ∈ O, S i ⊆ Icc 1 N)
    (hd : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → Disjoint (S i) (S j)) (p : ℕ) :
    (marks S O p).card ≤ N / p := by
  have hit : ∀ i ∈ marks S O p, ∃ x, x ∈ S i ∧ p ∣ x :=
    fun i hi => (mem_filter.mp hi).2
  choose! f hf using hit
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply card_le_card_of_injOn f
  · intro i hi
    have h := mem_Icc.mp (hs i (mem_filter.mp hi).1 (hf i hi).1)
    exact mem_filter.mpr ⟨mem_Ioc.mpr h, (hf i hi).2⟩
  · intro i hi j hj e
    by_contra ne
    exact (Finset.disjoint_left.mp
      (hd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne)) (hf i hi).1
      (by rw [e]; exact (hf j hj).1)

lemma controlled_marks (h : Scale P η C R N w) {S : ℕ → Bits} {O : Bits}
    (hs : ∀ i ∈ O, S i ⊆ Icc 1 N)
    (hd : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → Disjoint (S i) (S j)) :
    Controlled R N (η*w) (marks S O) := by
  rw [← mul_one η]
  refine controlled h (mem_insert_self _ _) (marks S O) ?_
  intro p hp
  have pp := (mem_filter.mp hp).2.pos
  have hpp : (0:ℝ) < p := by exact_mod_cast pp
  have b : area (marks S O p)*(p:ℝ) ≤ (N:ℝ) := by
    unfold area
    exact_mod_cast (Nat.le_div_iff_mul_le pp).mp (mark_bound hs hd p)
  apply le_add_of_le_of_nonneg _ (by unfold cost; positivity)
  rw [le_div_iff₀ hpp]
  linarith [h.cap_real]

lemma unmarked_few (h : Scale P η C R N w) {S : ℕ → Bits} {O t : Bits}
    (hs : ∀ i ∈ O, S i ⊆ Icc 1 N)
    (hd : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → Disjoint (S i) (S j))
    (sy : Y ⊆ rest (Ioc 0 (2*N))) (ht : t ⊆ P) (hy : frequent P Y η w t)
    (cross : ∀ i ∈ O, ∀ j ∈ Y, ∃ x ∈ S i, ¬ Nat.Coprime j x) :
    area (O \ t.biUnion (marks S O)) < η*w := by
  by_contra! many
  have ysub : Y ⊆ Ioc 0 (2*N) := sy.trans (filter_subset _ _)
  have ep := h.ep
  have b := wt_pos h.good t
  obtain ⟨i,hi,j,hj,ex⟩ := uncovered (by positivity) (by positivity)
    (controlled_marks h hs hd) (controlled_part h ysub ht) many hy
  obtain ⟨hio,hne⟩ := mem_sdiff.mp hi
  obtain ⟨hjy,htj⟩ := mem_filter.mp hj
  obtain ⟨x,hx,hc⟩ := cross i hio j hjy
  obtain ⟨p,hp,dj,dx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hi' : i ∈ marks S O p := mem_filter.mpr ⟨hio,x,hx,dx⟩
  rcases le_or_gt p R with le | gt
  · have ne : p ≠ 2 := fun e => (mem_filter.mp (sy hjy)).2 (e ▸ dj)
    have pin := (h.bits p).mpr ⟨hp,ne,le⟩
    exact hne (mem_biUnion.mpr ⟨p, htj ▸ mem_mask.mpr ⟨pin,dj⟩, hi'⟩)
  have jj := mem_Ioc.mp (ysub hjy)
  exact ex p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,(Nat.le_of_dvd jj.1 dj).trans jj.2⟩,hp⟩)
    hi' (mem_filter.mpr ⟨hj,dj⟩)

end
end Incidence

namespace Incidence
open Finset Filter
open scoped Classical
noncomputable section

variable {P O E Y : Bits} {η : ℝ} {C R N w D : ℕ} {S : ℕ → Bits}

def Bounds (S : ℕ → Bits) (O : Bits) (D R N w : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ R → D*(2*p*(marks S O p).card) ≤ D*(5*w)+N

lemma one_mark (h : Bounds S O D R N w) (hp : 0 < D)
    {p : ℕ} (pp : p.Prime) (p7 : 7 ≤ p) (pr : p ≤ R) :
    2*area (marks S O p) ≤ (5*(w:ℝ))*(1/(p:ℝ)) + (N:ℝ)/D := by
  have hd : (0:ℝ) < D := by exact_mod_cast hp
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast pp.pos
  have h₂ : (0:ℝ) < p := by linarith
  have a : (D:ℝ)*(2*p*area (marks S O p)) ≤ (D:ℝ)*(5*w)+N := by
    unfold area
    exact_mod_cast h p pp p7 pr
  field_simp
  linarith only [a, mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ N by positivity)]

lemma sum_marks (h : Scale P η C R N w) (hb : Bounds S O D R N w)
    (hp : 0 < D) (budget : area P*C ≤ η*D) {s : Bits} (hs : s ⊆ P)
    (h7 : ∀ p ∈ s, 7 ≤ p) :
    2*area (s.biUnion (marks S O)) ≤ 5*(w:ℝ)*load s + η*w := by
  have ca : area (s.biUnion (marks S O)) ≤ ∑ p ∈ s, area (marks S O p) := by
    unfold area
    exact_mod_cast (card_biUnion_le (s:=s) (t:=marks S O))
  have cb : area s * ((N:ℝ)/D) ≤ η*w := by
    have hd : (0:ℝ) < D := by exact_mod_cast hp
    rw [← mul_div_assoc,div_le_iff₀ hd]
    calc
      _ ≤ area P * ((C:ℝ)*w) := mul_le_mul (area_le hs) h.cap_real (by positivity) (area_nonneg _)
      _ = area P * C * w := (mul_assoc _ _ _).symm
      _ ≤ η*D*w := mul_le_mul_of_nonneg_right budget (by positivity)
      _ = _ := by ring
  refine le_trans (mul_le_mul_of_nonneg_left ca (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, ((5*(w:ℝ))*(1/(p:ℝ)) + (N:ℝ)/D) := by
      apply sum_le_sum
      intro p hv
      exact one_mark hb hp (h.good p (hs hv)) (h7 p hv) ((h.bits p).mp (hs hv)).2.2
    _ = 5*(w:ℝ)*load s + area s * ((N:ℝ)/D) := by
      rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul]; rfl
    _ ≤ _ := by linarith

def high (P : Bits) := P.filter (fun p => 13 ≤ p)

lemma Scale.expand (h : Scale P η C R N w) : P = allBits (high P) := by
  have rr := h.rp
  ext p
  simp only [allBits,tail,large,high,mem_insert,mem_filter]
  constructor
  · intro hp
    have g := (h.bits p).mp hp
    by_cases b : 13 ≤ p
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp,b⟩)))
    revert g
    interval_cases p <;> norm_num
  intro u
  rcases u with rfl | rfl | rfl | rfl | v
  · exact (h.bits _).mpr ⟨by decide,by decide,by omega⟩
  · exact (h.bits _).mpr ⟨by decide,by decide,by omega⟩
  · exact (h.bits _).mpr ⟨by decide,by decide,by omega⟩
  · exact (h.bits _).mpr ⟨by decide,by decide,by omega⟩
  exact v.1

lemma Scale.bound (h : Scale P η C R N w) :
    Bound P (fun q e => e ≤ max (q/32) (2*q-1)) := by
  have g : Good (high P) := fun p hp => h.good p (mem_filter.mp hp).1
  have h13 : ∀ p ∈ high P, 13 ≤ p := fun p hp => (mem_filter.mp hp).2
  exact h.expand.symm ▸ even_bound (high P) g h13

lemma Scale.light (h : Scale P η C R N w) (B : Bits → Prop) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 32/63) (eq : 1 - prob P B = q) :
    ∃ s ⊆ P, (∀ p ∈ s, 7 ≤ p) ∧ B s ∧ 5*load s ≤ 63*q/32 := by
  let U := large (high P)
  have hu : P = insert 3 (insert 5 U) := h.expand
  have sub : U ⊆ P := fun p hp => by rw [hu]; exact mem_insert_of_mem (mem_insert_of_mem hp)
  have g : Good U := fun p hp => h.good p (sub hp)
  have h7 : ∀ p ∈ U, 7 ≤ p := by
    intro p hp
    simp only [U,large,mem_insert,high,mem_filter] at hp
    omega
  have hc : core ⊆ U := by
    intro p hp
    obtain ⟨b,pr,c⟩ := mem_core.mp hp
    have d := (h.bits p).mpr ⟨pr,by omega,c.trans h.rp⟩
    rw [hu,mem_insert,mem_insert] at d
    rcases d with rfl | rfl | d <;> first | assumption | omega
  rw [hu] at eq
  obtain ⟨s,hs,a,b⟩ := find_light g h7 hc B hq hq' eq
  exact ⟨s,hs.trans sub,fun p hp => h7 p (hs hp),a,b⟩

lemma odd_improved (h : Scale P η C R N w) (hb : Bounds S O D R N w)
    (hp : 0 < D) (budget : area P*C ≤ η*D)
    (hs : ∀ i ∈ O, S i ⊆ Icc 1 N)
    (hd : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → Disjoint (S i) (S j))
    (sy : Y ⊆ rest (Ioc 0 (2*N)))
    (cross : ∀ i ∈ O, ∀ j ∈ Y, ∃ x ∈ S i, ¬ Nat.Coprime j x)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 32/63) (eq : 1 - prob P (frequent P Y η w) = q) :
    2 * area O ≤ (63*q/32)*w + 3*η*w := by
  obtain ⟨s,sub,h7,hy,sm⟩ := h.light _ hq hq' eq
  have b := sum_marks h hb hp budget sub h7
  have a := unmarked_few h hs hd sy sub hy cross
  have f : s.biUnion (marks S O) ⊆ O := biUnion_subset.mpr
    (fun _ _ => filter_subset _ _)
  have e : area (O \ s.biUnion (marks S O)) + area (s.biUnion (marks S O)) = area O := by
    unfold area
    exact_mod_cast card_sdiff_add_card_eq_card f
  linarith only [e,a,b,mul_le_mul_of_nonneg_right sm (show (0:ℝ) ≤ w by positivity)]

end
end Incidence

namespace Incidence
open Finset Filter
open scoped Classical
noncomputable section

variable {P A B E O Y : Bits} {η : ℝ} {C R N m w D : ℕ} {S : ℕ → Bits}

lemma joint (h : Scale P η C R N w) (hw : m+w = N) (hl : N < 2*m)
    (hb : Bounds S O D R N w) (hp : 0 < D) (budget : area P*C ≤ η*D)
    (hs : ∀ i ∈ O, S i ⊆ Icc 1 N)
    (hd : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → Disjoint (S i) (S j))
    (se : E ⊆ mult 2 (Ioc m N)) (so : O ⊆ rest (Ioc m N))
    (sy : Y ⊆ rest (Ioc (2*(m-w)) (2*m)))
    (ce : ∀ i ∈ E, ∀ j ∈ Y, ¬Nat.Coprime j i)
    (co : ∀ i ∈ O, ∀ j ∈ Y, ∃ x ∈ S i, ¬ Nat.Coprime j x) :
    area E + area O + area Y ≤ (w:ℝ) + 4*η*w := by
  have e₁ : (N:ℝ) - m = w := by
    rw [← hw,Nat.cast_add]
    ring
  have e₂ : (↑(2*m:ℕ):ℝ)-↑(2*(m-w):ℕ) = 2*(w:ℝ) := by
    push_cast [Nat.cast_sub (by omega : w ≤ m)]
    ring
  have eu := heavy_upper (T:=E) (v:=(w:ℝ)/2) h.fits (by
    intro s sh
    rw [← e₁]
    exact count_even (by omega) h.good h.odd sh se)
  have yu := heavy_upper (T:=Y) (v:=(w:ℝ)) h.fits (by
    intro s sh
    have z := count_odd (by omega) h.good h.odd sh sy
    rwa [e₂,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at z)
  have se' : E ⊆ Ioc 0 (2*N) := by
    intro i hi
    have j := mem_Ioc.mp (mem_filter.mp (se hi)).1
    rw [mem_Ioc]
    omega
  have sy' : Y ⊆ rest (Ioc 0 (2*N)) := by
    intro j hj
    obtain ⟨a,b⟩ := mem_filter.mp (sy hj)
    rw [mem_Ioc] at a
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),b⟩
  let q := 1-prob P (frequent P Y η w)
  let e := prob P (frequent P E η w)
  have hq : 0 ≤ q := sub_nonneg.mpr (prob_range h.good _).2
  have ev : e ≤ max (q/32) (2*q-1) := h.bound _ _ (even_cross h se' sy' ce)
  have w0 : (0:ℝ) ≤ w := by positivity
  have cost0 : 0 ≤ η*w := mul_nonneg h.ep.le w0
  have ey : area E ≤ (w:ℝ)/2*e + η*w := eu
  have yy : area Y ≤ (w:ℝ)*(1-q) + η*w := by simpa [q] using yu
  by_cases simple : e ≤ 2*q-1
  · have ou := count_other (by omega) so
    rw [e₁] at ou
    linarith only [ey,yy,ou,h.small,cost0,mul_le_mul_of_nonneg_right simple w0]
  have strong := (le_max_iff.mp ev).resolve_right simple
  have ou := odd_improved h hb hp budget hs hd sy' co hq (by linarith) rfl
  linarith only [ey,yy,ou,cost0,mul_le_mul_of_nonneg_right strong w0]

def labels (B : Bits) : Bits := B.image fun j => 2*j-1

lemma area_labels (B : Bits) : area (labels B) = area B := by
  unfold area labels
  rw [card_image_iff.mpr (by intro a _ b _ he; dsimp at he; omega)]

lemma incidence (h : Scale P η C R N w) (hw : m+w = N) (hl : N < 2*m)
    (hp : 0 < D) (budget : area P*C ≤ η*D)
    (sa : A ⊆ Ioc m N) (sb : B ⊆ Ioc (m-w) m)
    (hs : ∀ i ∈ A, S i ⊆ Icc 1 N)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (S i) (S j))
    (he : ∀ i ∈ A, Even i → ∀ x ∈ S i, x = i)
    (cross : ∀ i ∈ A, ∀ j ∈ B, ∃ x ∈ S i, ¬ Nat.Coprime (2*j-1) x)
    (marginal : ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ R → ∀ T : Bits, T ⊆ A →
      (∀ i ∈ T, Odd i ∧ ∃ x ∈ S i, p ∣ x) → D*(2*p*T.card) ≤ D*(5*w)+N) :
    area A + area B ≤ (w:ℝ) + 4*η*w := by
  have ee : mult 2 A ⊆ mult 2 (Ioc m N) := filter_subset_filter _ sa
  have oo : rest A ⊆ rest (Ioc m N) := filter_subset_filter _ sa
  have yy : labels B ⊆ rest (Ioc (2*(m-w)) (2*m)) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have z := mem_Ioc.mp (sb hj)
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),by omega⟩
  have co : ∀ i ∈ A, ∀ j ∈ labels B, ∃ x ∈ S i, ¬Nat.Coprime j x := by
    intro i hi y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact cross i hi j hj
  have ec : ∀ i ∈ mult 2 A, ∀ j ∈ labels B, ¬Nat.Coprime j i := by
    intro i hi j hj
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨x,hx,hc⟩ := co i a j hj
    rwa [he i a (even_iff_two_dvd.mpr b) x hx] at hc
  have om : Bounds S (rest A) D R N w := by
    intro p pr l u
    apply marginal p pr l u
    · exact (filter_subset _ _).trans (filter_subset _ _)
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have d := (mem_filter.mp a).2
    exact ⟨Nat.odd_iff.mpr (by omega),b⟩
  have sub : rest A ⊆ A := filter_subset _ _
  have out := joint h hw hl om hp budget (fun i hi => hs i (sub hi))
    (fun i hi j hj => hd i (sub hi) j (sub hj)) ee oo yy ec (fun i hi => co i (sub hi))
  have z : area (mult 2 A) + area (rest A) = area A := split_area _ _
  rwa [area_labels,z] at out

end
end Incidence

open Incidence Finset Filter in
theorem OMA.solution : OMA.R_oeis_a285848_R3.H2 := by
  intro k C kp
  have hk : (0:ℝ) < k := by exact_mod_cast kp
  let η := 1/(10*(k:ℝ))
  have ep : 0 < η := by unfold η; positivity
  obtain ⟨r,hr⟩ := exists_nat_ge (32*(C:ℝ)^2/η^2)
  let R := 500+r
  have big : 32*(C:ℝ)^2 ≤ η^2*R := by
    have e : (r:ℝ) ≤ R := by exact_mod_cast (show r ≤ R by unfold R; omega)
    rw [mul_comm (η^2)]
    exact (div_le_iff₀ (by positivity)).mp (hr.trans e)
  let P := (Ioc 2 R).filter Nat.Prime
  have bits : ∀ p, p ∈ P ↔ Nat.Prime p ∧ p ≠ 2 ∧ p ≤ R := by
    intro p
    simp only [P,mem_filter,mem_Ioc]
    exact ⟨fun ⟨⟨l,u⟩,pr⟩ => ⟨pr,l.ne',u⟩, fun ⟨pr,ne,u⟩ =>
      ⟨⟨by have := pr.two_le; omega,u⟩,pr⟩⟩
  have gp : Good P := fun p hp => ((bits _).mp hp).1
  obtain ⟨d,hd⟩ := exists_nat_ge (area P*C/η)
  let D := d+1
  have budget : area P*C ≤ η*D := by
    have e : (d:ℝ) ≤ D := by exact_mod_cast (show d ≤ D by unfold D; omega)
    rw [mul_comm η]
    exact (div_le_iff₀ ep).mp (hd.trans e)
  obtain ⟨W,hW⟩ := eventually_atTop.mp (eventually_wide P gp ep C)
  refine ⟨R,D,C*W+1,?_⟩
  intro N m w l wp hw hl cap A B sa sb S hs ds ev cross marginal
  have ww : W ≤ w := by
    by_contra! u
    exact (Nat.not_succ_le_self _) (l.trans (cap.trans (Nat.mul_le_mul_left C u.le)))
  have h : Scale P η C R N w := ⟨bits,ep,by unfold R; omega,big,cap,wp,hW w ww⟩
  have res := incidence h hw hl (show 0 < D by unfold D; omega) budget sa sb
    hs ds ev cross marginal
  have lim : (k:ℝ)*(area A + area B) ≤ (k:ℝ)*w + w := by
    have z := mul_le_mul_of_nonneg_left res hk.le
    have t : (k:ℝ)*η = 1/10 := by unfold η; field_simp
    linarith only [z,congrArg (fun a : ℝ => a*w) t, Nat.cast_nonneg (α:=ℝ) w]
  unfold area at lim
  exact_mod_cast lim
