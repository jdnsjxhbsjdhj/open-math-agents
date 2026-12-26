import OMAReductions.R_mo_514729_R5

-- Credit: @mjkang-estrella
-- Two-path formulation by @manolosake, reduction R5.
-- https://github.com/lefttosolve2/open-math-agents/blob/e516269166fc9fca0f8f0cf8252a3f60e8a45a8f/reductions/mo-514729.R5.lean#L703-L718
-- Original question by Jörg Neunhäuserer, https://mathoverflow.net/questions/514729

namespace TwoPath
open Finset OMA.S_mo_514729
noncomputable section
abbrev Mask := Finset ℕ
abbrev Diff := Mask × Mask
def cost (w : ℕ → ℕ) (x : Mask) := ∑ j ∈ x, w j
def wt (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => a (n+1) - a n
def prob (p : ℝ) (s x : Mask) := (1-p)^x.card*p^(s.card-x.card)
def fib (w : ℕ → ℕ) (s : Mask) (i : ℕ) := {x ∈ s.powerset | cost w x = i}

lemma totalCost (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 2) (n : ℕ) :
    cost (wt a) (range (n+1)) + 1 = a n := by
  unfold cost
  induction n with
  | zero => simp [wt,h0]
  | succ n ih =>
    rw [sum_range_succ, wt]
    have := ha n.lt_add_one
    omega

lemma probStep (p : ℝ) {s x : Mask} {j : ℕ} (hj : j ∉ s) (hx : x ⊆ s) :
    prob p (insert j s) x = p * prob p s x ∧
    prob p (insert j s) (insert j x) = (1-p) * prob p s x := by
  unfold prob
  rw [card_insert_of_notMem hj, card_insert_of_notMem (mt (@hx j) hj),
    Nat.succ_sub (card_le_card hx), Nat.succ_sub_succ_eq_sub, pow_succ]
  constructor <;> ring

lemma norm (s : Mask) (p : ℝ) : ∑ x ∈ s.powerset, prob p s x = 1 := by
  simp [prob, sum_pow_mul_eq_add_pow]

lemma massEq (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 2) (p : ℝ) (n i : ℕ) :
    mass a p n i = ∑ x ∈ fib (wt a) (range (n+1)) i, prob p (range (n+1)) x := by
  rw [fib, sum_filter]
  induction n generalizing i with
  | zero =>
    rw [range_add_one, sum_powerset_insert (by simp)]
    rcases i with _|_|i <;> simp [mass, cost, wt, prob]
  | succ n ih =>
    rw [mass, range_add_one, sum_powerset_insert (by simp)]
    simp only [ih, ite_sum_zero, mul_sum]
    have := totalCost a ha h0 n
    have := ha n.lt_add_one
    congr 1 <;> refine sum_congr rfl fun x hx => ?_ <;> have h := mem_powerset.mp hx <;>
      have : cost (wt a) x ≤ cost (wt a) (range (n+1)) := sum_le_sum_of_subset h
    · rw [(probStep p notMem_range_self h).1]
      split_ifs <;> first | ring1 | omega
    · have e : cost (wt a) (insert (n+1) x) = a (n+1) - a n + cost (wt a) x := by
        unfold cost
        rw [sum_insert fun j => notMem_range_self (h j), wt]
      rw [(probStep p notMem_range_self h).2, e]
      split_ifs <;> first | ring1 | omega

def L (x : ℝ) := x * Real.log x
def loss (x y : ℝ) := L (x+y) - L x - L y
lemma Lmul (x y : ℝ) : L (x*y) = x*L y + y*L x := by
  have := Real.negMulLog_mul x y
  simp only [Real.negMulLog, L] at *
  linarith

lemma scale (t x y : ℝ) : loss (t*x) (t*y) = t*loss x y := by
  unfold loss
  rw [← mul_add,Lmul,Lmul t x,Lmul t y]
  ring

lemma entropyCube (s : Mask) (p : ℝ) :
    ∑ x ∈ s.powerset, L (prob p s x) = -(s.card:ℝ)*Real.binEntropy p := by
  induction s using Finset.induction_on with
  | empty => simp [prob,L]
  | @insert j s hj ih =>
    rw [sum_powerset_insert hj, ← sum_add_distrib, card_insert_of_notMem hj]
    trans ∑ x ∈ s.powerset, (L (prob p s x) + prob p s x * (L p + L (1-p)))
    · refine sum_congr rfl fun x hx => ?_
      obtain ⟨e,f⟩ := probStep p hj (mem_powerset.mp hx)
      rw [e,f,Lmul,Lmul (1-p)]
      ring
    · rw [sum_add_distrib, ← sum_mul, norm, ih]
      simp only [Real.binEntropy, Real.log_inv, L]
      push_cast
      ring

def score (s x : Mask) : ℝ := 2*(x.card:ℝ) - s.card
lemma moment (s : Mask) :
    ∑ x ∈ s.powerset, score s x^2 = s.card * 2^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [score]
  | @insert j s hj ih =>
    rw [sum_powerset_insert hj, ← sum_add_distrib]
    trans ∑ x ∈ s.powerset, (2*score s x^2 + 2)
    · refine sum_congr rfl fun x hx => ?_
      simp only [score, card_insert_of_notMem hj,
        card_insert_of_notMem fun h => hj (mem_powerset.mp hx h)]
      push_cast
      ring
    · rw [sum_add_distrib, ← mul_sum, ih, sum_const, card_powerset, nsmul_eq_mul,
        card_insert_of_notMem hj, pow_succ]
      push_cast
      ring

def pairs (w : ℕ → ℕ) (s : Mask) := {d ∈ s.powerset ×ˢ s.powerset |
  Disjoint d.1 d.2 ∧ cost w d.1 = cost w d.2 ∧ Encodable.encode d.1 < Encodable.encode d.2}
def out (s : Mask) (d : Diff) := s \ (d.1 ∪ d.2)
def size (d : Diff) := d.2.card + d.1.card

variable {s : Mask} {w : ℕ → ℕ} {d : Diff} {c : Mask} {m : ℕ}
lemma props (hd : d ∈ pairs w s) :
    d.1 ⊆ s ∧ d.2 ⊆ s ∧ Disjoint d.1 d.2 ∧ cost w d.1 = cost w d.2 ∧
      Encodable.encode d.1 < Encodable.encode d.2 := by
  simpa only [pairs,mem_filter,mem_product,mem_powerset,and_assoc] using hd

lemma parts (hd : d ∈ pairs w s) (hc : c ∈ (out s d).powerset) :
    (d.1 ∪ c) ⊆ s ∧ (d.2 ∪ c) ⊆ s ∧ Disjoint d.1 c ∧ Disjoint d.2 c ∧
    (d.1 ∪ c) \ (d.2 ∪ c) = d.1 ∧ (d.2 ∪ c) \ (d.1 ∪ c) = d.2 ∧
    (d.1 ∪ c) ∩ (d.2 ∪ c) = c := by
  have := props hd
  simp only [mem_powerset, out, Finset.subset_iff, Finset.disjoint_left, Finset.ext_iff,
    mem_union, mem_inter, mem_sdiff] at *
  grind

lemma distinct (hd : d ∈ pairs w s) (hc : c ∈ (out s d).powerset) :
    d.1 ∪ c ≠ d.2 ∪ c := by
  obtain ⟨-, -, -, -, l, r, -⟩ := parts hd hc
  intro h
  rw [h] at l r
  exact (props hd).2.2.2.2.ne (by rw [← l, r])

lemma decompose {x y : Mask} (hx : x ⊆ s) (hy : y ⊆ s) (hw : cost w x = cost w y)
    (h : Encodable.encode (x \ y) < Encodable.encode (y \ x)) :
    (x \ y, y \ x) ∈ pairs w s ∧ x ∩ y ∈ (out s (x \ y, y \ x)).powerset := by
  have := sum_inter_add_sum_sdiff x y w
  have := sum_inter_add_sum_sdiff y x w
  rw [inter_comm] at this
  unfold cost at hw
  simp only [pairs, out, mem_filter, mem_product, mem_powerset]
  refine ⟨⟨⟨sdiff_subset.trans hx, sdiff_subset.trans hy⟩, disjoint_sdiff_sdiff, by unfold cost; omega, h⟩, ?_⟩
  simp only [Finset.subset_iff, mem_sdiff, mem_union, mem_inter]
  grind

structure Good (w : ℕ → ℕ) (s : Mask) (m : ℕ) : Prop where
  bound : ∀ x ∈ s.powerset, cost w x ∈ range m
  small : ∀ i ∈ range m, (fib w s i).card ≤ 2
  pos : ∀ j, 0 < w j

lemma exactly (g : Good w s m) (hd : d ∈ pairs w s) (hc : c ∈ (out s d).powerset) :
    cost w (d.1 ∪ c) ∈ range m ∧ fib w s (cost w (d.1 ∪ c)) = {d.1 ∪ c,d.2 ∪ c} := by
  obtain ⟨a,b,l,r,-⟩ := parts hd hc
  have lt := g.bound _ (mem_powerset.mpr a)
  refine ⟨lt, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · have h := (props hd).2.2.2.1
    unfold cost at h
    simp [fib,insert_subset_iff,a,b,cost,sum_union l,sum_union r,h]
  · rw [card_pair (distinct hd hc)]
    exact g.small _ lt

lemma uniqueRep {e : Diff} {t : Mask}
    (hd : d ∈ pairs w s) (hc : c ∈ (out s d).powerset)
    (he : e ∈ pairs w s) (ht : t ∈ (out s e).powerset)
    (eq : ({d.1 ∪ c,d.2 ∪ c} : Finset Mask) = {e.1 ∪ t,e.2 ∪ t}) :
    d = e ∧ c = t := by
  obtain ⟨-,-,-,-,l,r,b⟩ := parts hd hc
  obtain ⟨-,-,-,-,l',r',b'⟩ := parts he ht
  have x : d.1 ∪ c ∈ ({e.1 ∪ t,e.2 ∪ t} : Finset Mask) := by simp [← eq]
  have y : d.2 ∪ c ∈ ({e.1 ∪ t,e.2 ∪ t} : Finset Mask) := by simp [← eq]
  simp only [mem_insert,mem_singleton] at x y
  have ne := distinct hd hc
  rcases x with x|x <;> rcases y with y|y <;> try exact (ne (x.trans y.symm)).elim
  · rw [x,y] at l r b
    exact ⟨Prod.ext (l.symm.trans l') (r.symm.trans r'), b.symm.trans b'⟩
  · rw [x,y] at l r
    have h := (props hd).2.2.2.2
    rw [l.symm.trans r', r.symm.trans l'] at h
    exact absurd h (props he).2.2.2.2.asymm

lemma regroup (g : Good w s m) (F : Finset Mask → ℝ) :
    (∑ i ∈ range m with (fib w s i).card = 2, F (fib w s i)) =
    ∑ d ∈ pairs w s, ∑ c ∈ (out s d).powerset, F {d.1 ∪ c,d.2 ∪ c} := by
  rw [sum_sigma']
  symm
  apply sum_bij (fun z _ => cost w (z.1.1 ∪ z.2))
  · rintro ⟨d,c⟩ hz
    obtain ⟨hd,hc⟩ := mem_sigma.mp hz
    obtain ⟨l,e⟩ := exactly g hd hc
    exact mem_filter.mpr ⟨l,e ▸ card_pair (distinct hd hc)⟩
  · rintro ⟨d,c⟩ hz ⟨e,t⟩ hz' eq
    obtain ⟨hd,hc⟩ := mem_sigma.mp hz
    obtain ⟨he,ht⟩ := mem_sigma.mp hz'
    obtain ⟨rfl,rfl⟩ := uniqueRep hd hc he ht
      ((exactly g hd hc).2.symm.trans ((congrArg (fib w s) eq).trans (exactly g he ht).2))
    rfl
  · intro i hi
    obtain ⟨x,y,hne,hxy⟩ := card_eq_two.mp (mem_filter.mp hi).2
    have hx : x ∈ fib w s i := by simp [hxy]
    have hy : y ∈ fib w s i := by simp [hxy]
    simp only [fib,mem_filter,mem_powerset] at hx hy
    rcases lt_or_gt_of_ne (Encodable.encode_injective.ne fun e : x \ y = y \ x => hne (by
      rw [← sdiff_union_inter x y, e, inter_comm, sdiff_union_inter])) with h | h
    · exact ⟨⟨_,_⟩, mem_sigma.mpr (decompose hx.1 hy.1 (hx.2.trans hy.2.symm) h),
        by simp [sdiff_union_inter, hx.2]⟩
    · exact ⟨⟨_,_⟩, mem_sigma.mpr (decompose hy.1 hx.1 (hy.2.trans hx.2.symm) h),
        by simp [sdiff_union_inter, hy.2]⟩
  · rintro ⟨d,c⟩ hz
    obtain ⟨hd,hc⟩ := mem_sigma.mp hz
    exact congrArg F (exactly g hd hc).2.symm

lemma lengthEq (hd : d ∈ pairs w s) : (out s d).card + size d = s.card := by
  obtain ⟨a,b,h,-⟩ := props hd
  rw [out, size, add_comm d.2.card, ← card_union_of_disjoint h,
    card_sdiff_add_card_eq_card (union_subset a b)]

lemma costZero (g : Good w s m) {x : Mask} (h : cost w x = 0) : x = ∅ := by
  by_contra hn
  exact (sum_pos (fun j _ => g.pos j) (Finset.nonempty_iff_ne_empty.mpr hn)).ne' h

lemma minSize (g : Good w s m) (hd : d ∈ pairs w s) : 2 ≤ size d := by
  obtain ⟨-,-,-,h,e⟩ := props hd
  have l : d.1 ≠ ∅ := fun h1 =>
    e.ne (by rw [h1, costZero g (x := d.2) (by rw [← h, h1]; simp [cost])])
  have r : d.2 ≠ ∅ := fun h2 => l (costZero g (by rw [h, h2]; simp [cost]))
  have := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr l)
  have := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr r)
  unfold size
  omega

lemma spend (g : Good w s m) (f : Mask → ℝ) (hf : ∀ x, 0 ≤ f x) (h0 : 0 < f ∅)
    (b : Diff → ℝ) (hb : ∀ d ∈ pairs w s, ∀ c ∈ (out s d).powerset,
      2 * b d ≤ f (d.1 ∪ c) + f (d.2 ∪ c)) {k : ℝ}
    (hk : ∑ x ∈ s.powerset, f x = k * 2^s.card) :
    ∑ d ∈ pairs w s, 2 / (2:ℝ)^size d * b d < k := by
  refine lt_of_mul_lt_mul_right ?_ (by positivity : (0:ℝ) ≤ 2^s.card)
  rw [← hk]
  let F (t : Finset Mask) := ∑ x ∈ t, f x
  have hzero : fib w s 0 = {∅} := eq_singleton_iff_unique_mem.mpr
    ⟨by simp [fib, cost], fun x hx => costZero g (mem_filter.mp hx).2⟩
  calc
    _ ≤ ∑ d ∈ pairs w s, ∑ c ∈ (out s d).powerset, F {d.1 ∪ c,d.2 ∪ c} := by
      rw [sum_mul]
      refine sum_le_sum fun d hd => le_of_eq_of_le ?_ (sum_le_sum fun c hc =>
        (by simpa [F, distinct hd hc] using hb d hd c hc : 2 * b d ≤ _))
      rw [sum_const, nsmul_eq_mul, card_powerset, ← lengthEq hd, pow_add]
      push_cast
      field_simp
    _ = _ := (regroup g F).symm
    _ < ∑ i ∈ range m, F (fib w s i) := by
      rw [sum_filter]
      exact sum_lt_sum (fun i _ => by split; rfl; exact sum_nonneg fun x _ => hf x)
        ⟨0, by simpa [cost] using g.bound ∅ (by simp), by simp [hzero, F, h0]⟩
    _ = _ := sum_fiberwise_of_maps_to g.bound f

def delta (d : Diff) : ℝ := (d.2.card:ℝ) - d.1.card
lemma budgets (g : Good w s m) (hs : 0 < s.card) :
    (∑ d ∈ pairs w s, 2 / (2:ℝ)^size d * size d) < s.card ∧
    (∑ d ∈ pairs w s, 2 / (2:ℝ)^size d * delta d^2) ≤ (s.card:ℝ) := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast hs
  refine ⟨spend g (fun _ => s.card) (fun _ => hp.le) hp _ (fun d hd c _ => ?_) (by simp [mul_comm]),
    (spend g (fun x => score s x^2) (fun _ => sq_nonneg _) (by simp [score]; positivity) _
      (fun d hd c hc => ?_) (moment s)).le⟩
  · have := lengthEq hd
    exact_mod_cast (by omega : 2 * size d ≤ s.card + s.card)
  · obtain ⟨-,-,l,r,-⟩ := parts hd hc
    simp only [score, delta, card_union_of_disjoint l, card_union_of_disjoint r]
    push_cast
    linarith [sq_nonneg ((d.1.card:ℝ) + d.2.card + 2*c.card - s.card)]

def gap (p : ℝ) (s : Mask) (t : Finset Mask) :=
  L (∑ x ∈ t, prob p s x) - ∑ x ∈ t, L (prob p s x)
def term (p : ℝ) (d : Diff) :=
  loss (p^d.2.card*(1-p)^d.1.card) (p^d.1.card*(1-p)^d.2.card)

lemma outside (p : ℝ) (hd : d ∈ pairs w s) :
    (∑ c ∈ (out s d).powerset, gap p s {d.1 ∪ c,d.2 ∪ c}) = term p d := by
  rw [← one_mul (term p d), ← norm (out s d) p, sum_mul]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨-,-,l,r,-⟩ := parts hd hc
  have := lengthEq hd
  unfold size at this
  have := card_le_card (mem_powerset.mp hc)
  have h (x y : Mask) (l : Disjoint x c) (e : (out s d).card + y.card + x.card = s.card) :
      prob p s (x ∪ c) = prob p (out s d) c * (p^y.card*(1-p)^x.card) := by
    rw [prob, prob, card_union_of_disjoint l,
      show s.card - (x.card + c.card) = (out s d).card - c.card + y.card by omega]
    ring
  simp only [gap, sum_pair (distinct hd hc), h d.1 d.2 l (by omega), h d.2 d.1 r (by omega), ← sub_sub]
  exact scale _ _ _

lemma allGaps (g : Good w s m) (p : ℝ) :
    ∑ i ∈ range m, L (∑ x ∈ fib w s i, prob p s x) =
    ∑ d ∈ pairs w s, term p d + -(s.card:ℝ)*Real.binEntropy p := by
  have h : ∑ i ∈ range m, gap p s (fib w s i) = ∑ d ∈ pairs w s, term p d := by
    rw [← sum_filter_of_ne (p := fun i => (fib w s i).card = 2) ?_, regroup g]
    · exact sum_congr rfl fun _ hd => outside p hd
    intro i hi hn
    contrapose! hn
    obtain h | h : (fib w s i).card = 0 ∨ (fib w s i).card = 1 := by
      have := g.small i hi
      omega
    · simp [card_eq_zero.mp h, gap, L]
    · obtain ⟨x,hx⟩ := card_eq_one.mp h
      simp [hx, gap]
  rw [← h, ← entropyCube, ← sum_fiberwise_of_maps_to g.bound, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (sub_add_cancel _ _).symm

lemma goodCube (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 2) (n : ℕ)
    (hf : ∀ i < a n, (2:ℝ)^(n+1) * mass a (1/2) n i ≤ 2) :
    Good (wt a) (range (n+1)) (a n) := by
  refine ⟨fun x hx => mem_range.mpr ((sum_le_sum_of_subset (mem_powerset.mp hx)).trans_lt
    ((Nat.lt_add_one _).trans_eq (totalCost a ha h0 n))), fun i hi => ?_,
    fun j => by cases j <;> simp [wt, ha.lt_iff_lt]⟩
  have h := hf i (mem_range.mp hi)
  rw [massEq a ha h0, mul_sum, sum_congr rfl fun x hx => (?_ : _ = (1:ℝ)), sum_const,
    nsmul_eq_mul, mul_one] at h
  · exact_mod_cast h
  have := card_le_card (mem_powerset.mp (mem_filter.mp hx).1)
  rw [card_range] at this
  rw [prob, card_range, show (1:ℝ)-1/2 = 1/2 by norm_num, ← pow_add, Nat.add_sub_of_le this,
    ← mul_pow]
  norm_num

lemma indexSum (D : Finset Diff) (f : Diff → ℝ) :
    ∑ i : Fin D.card, f (D.equivFin.symm i).1 = ∑ d ∈ D, f d :=
  (D.equivFin.symm.sum_comp fun x => f x.1).trans (D.sum_coe_sort f)

end
end TwoPath

section
open TwoPath Finset OMA.S_mo_514729

theorem OMA.solution : OMA.R_mo_514729_R5.H1 := by
  intro a ha h0 n hf
  have g := goodCube a ha h0 n hf
  obtain ⟨h₁,h₂⟩ := budgets g (by simp)
  let D := pairs (wt a) (range (n+1))
  rw [card_range] at h₁ h₂
  refine ⟨D.card, fun i => (D.equivFin.symm i).1.2.card, fun i => (D.equivFin.symm i).1.1.card,
    fun i => minSize g (D.equivFin.symm i).2, (indexSum D _).trans_lt h₁,
    (indexSum D _).trans_le h₂, fun p _ => ?_⟩
  change -(∑ i ∈ range (a n), L (mass a p n i)) = _ - ∑ i, term p (D.equivFin.symm i).1
  simp only [massEq a ha h0, allGaps g p, indexSum, card_range, D]
  ring

end
