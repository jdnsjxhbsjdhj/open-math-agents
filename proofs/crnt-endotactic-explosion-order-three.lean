import OMAStatements.S_crnt_endotactic_explosion_order_three

/-!
# Non-explosion of endotactic stochastic mass-action systems of order at most three

Source: https://arxiv.org/abs/2409.05340
Credit: @Cameron-Lyons

We use a maximum of exponentially weighted moments of a finite measure.
The penalty for a test direction depends on the gaps in a finite arrangement
of hyperplanes. Varying one coordinate at a time controls both its first
moment and its lower tail under the exponentially tilted measure.

The restriction on the order enters in the comparison of factorial moments.
For a source growing faster than linearly on the scale of the test, at most
one factor can have a nonpositive level. Its mean still gives a lower bound
after removing the rare events on which another factor is too small. This
argument allows arbitrary dependence between the counts.

The resulting bound is uniform in the size of the finite box. Apply it to
small Euler steps in the box with killing at exit. The boundary error can be
made arbitrarily small. A bounded nonzero nonnegative solution of Lu = u
would grow past its supremum in a fixed number of units of rescaled time.

All estimates below are over finite sums. The conclusion uses exactly the
Reuter criterion in the statement.
-/

/-! ## 1. Individual levels and the conditions on the test directions -/

namespace Triad
open Real Finset OMA.S_crnt_endotactic_explosion_order_three
noncomputable section

variable {d m : ℕ}

/- A step between adjacent permitted levels. -/
def Apart (z : Finset ℝ) (R : ℝ) := ∀ x ∈ z, ∀ y ∈ z, x ≠ y → 10 * R ≤ |x - y|
def Loose (z : Finset ℝ) (R a : ℝ) := (∃ n : ℤ, a = n) ∧ ∀ x ∈ z, R+1 < |a-x|
def Permit (z : Finset ℝ) (R a : ℝ) := a ∈ z ∨ Loose z R a
def width (z : Finset ℝ) (R w a : ℝ) := if a ∈ z then R else w
def foot (z : Finset ℝ) (R a : ℝ) := if a ∈ z then a - R else a

variable {z : Finset ℝ} {R a w : ℝ}

lemma Loose.out (h : Loose z R a) (hr : 2 ≤ R) : a ∉ z := by
  intro ha
  have u := h.2 a ha
  rw [sub_self,abs_zero] at u
  linarith

lemma Apart.free (hz : Apart z R) (hr : 2 ≤ R) (ha : a ∈ z)
    {n : ℤ} (h : R + 1 < |(n:ℝ)-a|) (k : |(n:ℝ)-a| ≤ R+2) :
    Loose z R n := by
  refine ⟨⟨n,rfl⟩, fun x hx => ?_⟩
  by_cases e : a = x
  · rwa [← e]
  have h₁ := hz a ha x hx e
  have h₂ := abs_sub_le a (n:ℝ) x
  rw [abs_sub_comm a (n:ℝ)] at h₂
  linarith

lemma adjacent_up (hz : Apart z R) (hr : 2 ≤ R) (hw : 1 ≤ w)
    (ha : Permit z R a) :
    ∃ b, Permit z R b ∧ a+1 ≤ b ∧ b ≤ a+R+2 ∧ foot z R b ≤ a+2*width z R w a ∧
      ∀ x ∈ z, a < x → b ≤ x := by
  rcases ha with ha | ha
  · let n := ⌊a+R+1⌋ + 1
    have h : a+R+1 < (n:ℝ) := by
      simp [n, Int.lt_floor_add_one]
    have k : (n:ℝ) ≤ a+R+2 := by
      dsimp [n]; push_cast; linarith [Int.floor_le (a+R+1)]
    have u := hz.free hr ha (n := n) (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith)
    refine ⟨n, .inr u, by linarith, k, ?_, ?_⟩
    · simp only [foot, width, if_neg (u.out hr), if_pos ha]
      linarith
    · intro x hx hax
      have p := hz x hx a ha (ne_of_gt hax)
      rw [abs_of_pos (by linarith)] at p
      linarith
  · by_cases h : ∀ x ∈ z, R+1 < |a+1-x|
    · refine ⟨a+1, .inr ⟨?_,h⟩, le_rfl, by linarith, ?_, ?_⟩
      · obtain ⟨n,hn⟩ := ha.1
        exact ⟨n+1,by simp [hn]⟩
      · rw [width, if_neg (ha.out hr),foot]
        split <;> linarith
      · intro x hx hax
        have p := ha.2 x hx
        rw [abs_of_neg (by linarith)] at p
        linarith
    push Not at h
    obtain ⟨b,hb,h⟩ := h
    have p := ha.2 b hb
    rw [lt_abs] at p
    rw [abs_le] at h
    have g : a+R+1 < b := by rcases p with p|p <;> linarith
    refine ⟨b,.inl hb,by linarith,by linarith,?_,?_⟩
    · rw [width,if_neg (ha.out hr),foot,if_pos hb]
      linarith
    · intro x hx hax
      by_contra! hxb
      have t := hz b hb x hx (ne_of_gt hxb)
      rw [abs_of_pos (by linarith)] at t
      linarith

lemma adjacent_down (hz : Apart z R) (hr : 2 ≤ R) (ha : Permit z R a) :
    ∃ b, Permit z R b ∧ a-R-2 ≤ b ∧ b ≤ a-1 ∧ foot z R b ≤ foot z R a-1 := by
  rcases ha with ha | ha
  · let n := ⌈a-R-1⌉ - 1
    have h : (n:ℝ) < a-R-1 := by
      dsimp [n]; push_cast; linarith [Int.ceil_lt_add_one (a-R-1)]
    have k : a-R-2 ≤ (n:ℝ) := by
      dsimp [n]; push_cast; linarith [Int.le_ceil (a-R-1)]
    have u := hz.free hr ha (n := n) (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith)
    refine ⟨n, .inr u, k, by linarith, ?_⟩
    simp only [foot, if_neg (u.out hr),if_pos ha]
    linarith
  · by_cases h : ∀ x ∈ z, R+1 < |a-1-x|
    · refine ⟨a-1, .inr ⟨?_,h⟩, by linarith, le_rfl, ?_⟩
      · obtain ⟨n,hn⟩ := ha.1
        exact ⟨n-1,by simp [hn]⟩
      · simp only [foot,if_neg (ha.out hr)]
        split <;> linarith
    push Not at h
    obtain ⟨b,hb,h⟩ := h
    have p := ha.2 b hb
    rw [lt_abs] at p
    rw [abs_le] at h
    have g : b < a-R-1 := by rcases p with p|p <;> linarith
    refine ⟨b,.inl hb,by linarith,by linarith,?_⟩
    simp only [foot, if_neg (ha.out hr), if_pos hb]
    linarith

lemma allowed_finite (z : Finset ℝ) (R N : ℝ) :
    Set.Finite {a : ℝ | Permit z R a ∧ |a| ≤ N} := by
  refine (z.finite_toSet.union ((Set.finite_Icc (-⌈N⌉) ⌈N⌉).image (Int.cast : ℤ → ℝ))).subset ?_
  rintro a ⟨ha,h⟩
  rcases ha with ha | ⟨⟨n,rfl⟩,_⟩
  · exact .inl ha
  refine .inr ⟨n,?_,rfl⟩
  rw [Set.mem_Icc]
  rw [abs_le] at h
  have e := Int.le_ceil N
  have f : -((⌈N⌉ : ℤ) : ℝ) ≤ (n:ℝ) := by linarith
  exact ⟨by exact_mod_cast f, by exact_mod_cast h.2.trans e⟩

abbrev V (d : ℕ) := Fin d → ℝ
def ev (t v : V d) : ℝ := ∑ i, t i * v i

@[simp] lemma ev_sub (t v u : V d) : ev t (v-u) = ev t v - ev t u := by
  simp [ev,mul_sub,sum_sub_distrib]

@[simp] lemma ev_one (t : V d) (i : Fin d) : ev t (Pi.single i 1) = t i := by
  simp [ev,Pi.single_apply]

structure Test (d : ℕ) where
  t : V d
  w : ℝ
  P : ℝ

def Gap (F : Finset (V d)) (A : ℝ) (p : Test d) : Prop :=
  ∀ v ∈ F, ev p.t v ≠ 0 → A * p.w ≤ |ev p.t v|

structure Valid (F : Finset (V d)) (A M B N : ℝ) (p : Test d) : Prop where
  one : 1 ≤ p.w
  cap : p.w ≤ M
  box : ∀ i, |p.t i| ≤ N
  cost : 1 ≤ p.P
  steep : ∀ i, exp (B * (p.t i - p.w)) ≤ p.P
  gap : Gap F A p

def Rises (p q : Test d) (i : Fin d) : Prop :=
  p.t i + 1 ≤ q.t i ∧ (∀ j, p.t j ≤ q.t j)

def Falls (M : ℝ) (p q : Test d) (i : Fin d) : Prop :=
  (∀ j, p.t i - M ≤ q.t j) ∧ ∀ j, j ≠ i → p.t i ≤ p.t j → p.t j ≤ q.t j

def spare (B : ℝ) (p : Test d) (i : Fin d) : ℝ := exp (B*(p.t i - p.w))

structure Tree (F : Finset (V d)) (A M B N : ℝ) (S : Finset (Test d)) : Prop where
  valid : ∀ p ∈ S, Valid F A M B N p
  start : ∃ p ∈ S, p.t = 0 ∧ p.P ≤ (d:ℝ)+1
  up : ∀ p ∈ S, ∀ x, (∃ i, p.t i = x) → x+M ≤ N →
    ∃ q ∈ S, (∃ i, p.t i = x ∧ Rises p q i) ∧
      ∃ j, q.P - p.P + spare B q j ≤ 2 * exp (B*(x+2*p.w))
  down : ∀ p ∈ S, ∀ x, (∃ i, p.t i = x) → -N ≤ x-M →
    ∃ q ∈ S, (∃ i, p.t i = x ∧ Falls M p q i) ∧
      ∃ j, exp (B*(x-p.w))/2 + spare B q j ≤ p.P - q.P

def addLevel (p : Test d) (z : Finset ℝ) (R B a : ℝ) : Test (d+1) :=
  ⟨Fin.cons a p.t, width z R p.w a, p.P + exp (B*foot z R a)⟩

@[simp] lemma addLevel_zero (p : Test d) (z : Finset ℝ) (R B a : ℝ) :
    (addLevel p z R B a).t 0 = a := rfl
@[simp] lemma addLevel_succ (p : Test d) (z : Finset ℝ) (R B a : ℝ) (i : Fin d) :
    (addLevel p z R B a).t i.succ = p.t i := by simp [addLevel]

lemma foot_spec (z : Finset ℝ) (a : ℝ) (hw : 1 ≤ w) (hr : w ≤ R) :
    w ≤ width z R w a ∧ width z R w a ≤ R ∧
    a - width z R w a ≤ foot z R a ∧ foot z R a ≤ a := by
  unfold width foot
  split <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma exp_shrink {B x y : ℝ} (hB : 4 ≤ B) (h : x+1 ≤ y) :
    4 * exp (B*x) ≤ exp (B*y) := by
  have e : 4 ≤ exp B := by linarith [Real.add_one_le_exp B]
  calc
    _ ≤ exp B * exp (B*x) := by gcongr
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; nlinarith

lemma spare_le {p : Test d} {B : ℝ} (hw : 1 ≤ p.w) (hr : p.w ≤ R)
    (hB : 4 ≤ B) : spare B (addLevel p z R B a) 0 ≤ exp (B*foot z R a) := by
  have h := (foot_spec z a hw hr).2.2.1
  unfold spare
  rw [addLevel_zero, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left h (by linarith)

end
end Triad

/-! ## 2. Existence of a finite grid, including comparisons at tied levels -/

namespace Triad
open Real Finset OMA.S_crnt_endotactic_explosion_order_three
noncomputable section

variable {d m : ℕ}

/- Elimination of the first coordinate. The walls are the roots of all
   the given forms, together with zero and each of the old levels. -/
def cut (v : V (d+1)) : V d := fun i => -v i.succ / v 0
def tailV (v : V (d+1)) : V d := fun i => v i.succ
def walls (F : Finset (V (d+1))) : Finset (V d) :=
  insert 0 ((univ.image fun i => Pi.single i 1) ∪ F.image cut)
def roots (F : Finset (V (d+1))) (p : Test d) : Finset ℝ := (walls F).image (ev p.t)
def eliminate (F : Finset (V (d+1))) : Finset (V d) :=
  F.image tailV ∪ ((walls F) ×ˢ (walls F)).image (fun u => u.1 - u.2)

lemma root_zero (F : Finset (V (d+1))) (p : Test d) : 0 ∈ roots F p := by
  apply mem_image.mpr
  exact ⟨0,by simp [walls],by simp [ev]⟩

lemma root_prev (F : Finset (V (d+1))) (p : Test d) (i : Fin d) : p.t i ∈ roots F p := by
  apply mem_image.mpr
  exact ⟨Pi.single i 1,by simp [walls],ev_one _ _⟩

lemma root_cut {F : Finset (V (d+1))} (p : Test d) {v : V (d+1)} (h : v ∈ F) :
    ev p.t (cut v) ∈ roots F p :=
  mem_image_of_mem _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ h)))

lemma ev_cons (v : V (d+1)) (a : ℝ) (t : V d) :
    ev (Fin.cons a t) v = a*v 0 + ev t (tailV v) := by
  simp [ev,Fin.sum_univ_succ,tailV]

lemma ev_cut {v : V (d+1)} (h : v 0 ≠ 0) (a : ℝ) (t : V d) :
    ev (Fin.cons a t) v = (a - ev t (cut v)) * v 0 := by
  rw [ev_cons,sub_mul]
  have e : ev t (cut v) * v 0 = -ev t (tailV v) := by
    unfold ev
    rw [sum_mul,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp [cut,tailV,mul_assoc,div_mul_cancel₀ _ h]
  rw [e,sub_neg_eq_add]

structure Factor (F : Finset (V (d+1))) (A H : ℝ) : Prop where
  base : 1 ≤ A
  big : 10 ≤ H
  scale : A ≤ H
  coeff : ∀ v ∈ F, v 0 ≠ 0 → A ≤ H * |v 0|

lemma factor_exists (F : Finset (V (d+1))) {A : ℝ} (hA : 1 ≤ A) :
    ∃ H, Factor F A H := by
  let D := ∑ v ∈ F, A / |v 0|
  have z : ∀ v : V (d+1), 0 ≤ A / |v 0| := fun _ =>
    div_nonneg (by linarith) (abs_nonneg _)
  have hz : 0 ≤ D := sum_nonneg (fun i _ => z i)
  refine ⟨10+A+D,hA,by linarith,by linarith,fun v hv h => ?_⟩
  have t : A / |v 0| ≤ D := single_le_sum (f := fun w => A / |w 0|) (fun i _ => z i) hv
  exact (div_le_iff₀ (abs_pos.mpr h)).mp (by linarith)

variable {F : Finset (V (d+1))} {A H M B N : ℝ} {p : Test d}

lemma root_gap (hp : Gap (eliminate F) (H*H) p) {x y : ℝ} (hx : x ∈ roots F p)
    (hy : y ∈ roots F p) (h : x ≠ y) : H*H*p.w ≤ |x-y| := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have q : u-v ∈ eliminate F :=
    mem_union_right _ (mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩)
  simpa only [ev_sub] using hp (u-v) q (by rw [ev_sub]; exact sub_ne_zero.mpr h)

lemma Factor.wide (f : Factor F A H) (hw : 1 ≤ p.w) : p.w + 1 ≤ H*p.w := by
  nlinarith [f.big]

lemma Factor.apart (f : Factor F A H) (hp : Valid (eliminate F) (H*H) M B N p) :
    Apart (roots F p) (H*p.w) := by
  intro x hx y hy h
  apply le_trans _ (root_gap hp.gap hx hy h)
  rw [mul_assoc]
  have hw := f.wide hp.one
  exact mul_le_mul_of_nonneg_right f.big (by linarith [hp.one])

def extendT (F : Finset (V (d+1))) (H B : ℝ) (p : Test d) (a : ℝ) : Test (d+1) :=
  addLevel p (roots F p) (H*p.w) B a

lemma Factor.stepGap (f : Factor F A H) (hp : Valid (eliminate F) (H*H) M B N p)
    {a : ℝ} (ha : Permit (roots F p) (H*p.w) a) :
    Gap F A (extendT F H B p a) := by
  have hr := f.wide hp.one
  have hr' : p.w ≤ H*p.w := by linarith
  have hw := (foot_spec (roots F p) a hp.one hr').2.1
  intro v hv h
  change ev (Fin.cons a p.t) v ≠ 0 at h
  change A * width (roots F p) (H*p.w) p.w a ≤ |ev (Fin.cons a p.t) v|
  by_cases e : v 0 = 0
  · simp only [ev_cons, e,mul_zero,zero_add] at h ⊢
    apply le_trans _ (hp.gap _ (mem_union_left _ (mem_image_of_mem tailV hv)) h)
    rw [mul_assoc]
    exact mul_le_mul f.scale hw (by linarith [(foot_spec (roots F p) a hp.one hr').1,hp.one])
      (by linarith [f.big])
  rw [ev_cut e] at h ⊢
  rw [abs_mul]
  have hne : a ≠ ev p.t (cut v) := fun he => h (by rw [he,sub_self,zero_mul])
  have hg : H * width (roots F p) (H*p.w) p.w a ≤ |a - ev p.t (cut v)| := by
    rcases ha with ha | ha
    · rw [width, if_pos ha, ← mul_assoc]
      exact root_gap hp.gap ha (root_cut p hv) hne
    rw [width, if_neg (ha.out (by linarith [hp.one]))]
    linarith [ha.2 _ (root_cut p hv)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hg (abs_nonneg _))
  rw [mul_right_comm H]
  exact mul_le_mul_of_nonneg_right (f.coeff v hv e)
    (by linarith [(foot_spec (roots F p) a hp.one hr').1,hp.one])

@[simp] lemma ext_zero (a : ℝ) : (extendT F H B p a).t 0 = a := rfl
@[simp] lemma ext_succ (a : ℝ) (i : Fin d) : (extendT F H B p a).t i.succ = p.t i :=
  addLevel_succ _ _ _ _ _ _

def CanAdd (F : Finset (V (d+1))) (H N : ℝ) (p : Test d) (a : ℝ) :=
  Permit (roots F p) (H*p.w) a ∧ |a| ≤ N ∧ ∀ i, a ≤ p.t i

lemma Factor.stepValid (f : Factor F A H) (hp : Valid (eliminate F) (H*H) M B N p)
    (hB : 4 ≤ B) {a : ℝ} (ha : CanAdd F H N p a) :
    Valid F A (H*M+2) B N (extendT F H B p a) := by
  have hr := f.wide hp.one
  obtain ⟨hw,hw',h₁,h₂⟩ := foot_spec (roots F p) a hp.one (show p.w ≤ H*p.w by linarith)
  have hP : p.P ≤ (extendT F H B p a).P :=
    le_add_of_nonneg_right (exp_pos _).le
  refine ⟨hp.one.trans hw,hw'.trans ?_,?_,hp.cost.trans hP,?_,f.stepGap hp ha.1⟩
  · nlinarith [hp.cap,f.big]
  · intro i
    cases i using Fin.cases with
    | zero => exact ha.2.1
    | succ j => simpa using hp.box j
  intro i
  cases i using Fin.cases with
  | zero =>
    apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ p.P by linarith [hp.cost]))
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ (by linarith))
  | succ j =>
    apply le_trans _ ((hp.steep j).trans hP)
    rw [exp_le_exp,ext_succ]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hw _) (by linarith)

lemma children_finite (F : Finset (V (d+1))) (H B N : ℝ) (S : Finset (Test d)) :
    ∃ T : Finset (Test (d+1)), ∀ t, t ∈ T ↔
      ∃ p ∈ S, ∃ a, CanAdd F H N p a ∧ t = extendT F H B p a := by
  classical
  let child (p : Test d) := {a | CanAdd F H N p a}
  have h : ∀ p, (child p).Finite := fun p =>
    (allowed_finite _ _ _).subset (fun _ ha => ⟨ha.1,ha.2.1⟩)
  let T := S.biUnion fun p => (h p).toFinset.image (extendT F H B p)
  refine ⟨T,fun t => ?_⟩
  simp only [T,mem_biUnion,mem_image,Set.Finite.mem_toFinset,child,Set.mem_ofPred_eq,eq_comm]

lemma repeat_low (f : Factor F A H) (hB : 4 ≤ B)
    (hp : Valid (eliminate F) (H*H) M B N p) (j : Fin d) :
    ∃ a, CanAdd F H N p a ∧ (∃ k, p.t k = a) ∧
      (extendT F H B p a).P + spare B (extendT F H B p a) 0 ≤ p.P + spare B p j := by
  obtain ⟨k,_,hk⟩ := exists_min_image univ p.t (univ_nonempty_iff.mpr ⟨j⟩)
  have hm : ∀ i, p.t k ≤ p.t i := fun i => hk i (mem_univ i)
  have hk' := root_prev F p k
  refine ⟨p.t k,⟨.inl hk',hp.box k,hm⟩,⟨k,rfl⟩,?_⟩
  have h := f.wide hp.one
  have h₁ := exp_shrink (x := p.t k - H*p.w) (y := p.t j - p.w) hB (by linarith [hm j])
  simp only [extendT,addLevel,spare,foot,width,if_pos hk',Fin.cons_zero]
  linarith [exp_pos (B*(p.t k - H*p.w))]

variable {S : Finset (Test d)} {T : Finset (Test (d+1))}

lemma rise_extension (f : Factor F A H) (hB : 4 ≤ B)
    (tree : Tree (eliminate F) (H*H) M B N S)
    (child : ∀ q ∈ S, ∀ a, CanAdd F H N q a → extendT F H B q a ∈ T)
    (hp : p ∈ S) {a : ℝ} (ha : CanAdd F H N p a) {x : ℝ}
    (hx : ∃ i, (extendT F H B p a).t i = x) (hn : x+(H*M+2) ≤ N) :
    ∃ q ∈ T, (∃ i, (extendT F H B p a).t i = x ∧ Rises (extendT F H B p a) q i) ∧
      ∃ j, q.P - (extendT F H B p a).P + spare B q j ≤
        2 * exp (B*(x+2*(extendT F H B p a).w)) := by
  have v := tree.valid p hp
  have hr := f.wide v.one
  have he : H*p.w ≤ H*M := mul_le_mul_of_nonneg_left v.cap (by linarith [f.big])
  by_cases h : ∃ i, p.t i = x
  · obtain ⟨q,hq,⟨i,hi,ri⟩,j,hj⟩ := tree.up p hp x h (by nlinarith [f.big,v.cap,v.one])
    obtain ⟨b,hb,⟨k,hk⟩,cb⟩ := repeat_low f hB (tree.valid q hq) j
    refine ⟨_,child q hq b hb,⟨i.succ,by simpa using hi,?_,?_⟩,0,?_⟩
    · simpa using ri.1
    · intro l
      cases l using Fin.cases with
      | zero =>
        exact (ha.2.2 k).trans ((ri.2 k).trans hk.le)
      | succ k => simpa using ri.2 k
    · have h₁ : p.w ≤ (extendT F H B p a).w :=
        (foot_spec (roots F p) a v.one (show p.w ≤ H*p.w by linarith)).1
      have h₂ : p.P ≤ (extendT F H B p a).P := le_add_of_nonneg_right (exp_pos _).le
      have h₃ : exp (B*(x+2*p.w)) ≤ exp (B*(x+2*(extendT F H B p a).w)) := by
        rw [exp_le_exp]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  have eq : a = x := by
    obtain ⟨i,hi⟩ := hx
    cases i using Fin.cases with
    | zero => exact hi
    | succ j => exact (h ⟨j,by simpa using hi⟩).elim
  subst x
  obtain ⟨b,hb,lo,hi,c,g⟩ := adjacent_up (f.apart v) (by linarith [v.one]) v.one ha.1
  have hc : CanAdd F H N p b := by
    refine ⟨hb,abs_le.mpr ⟨by linarith [(abs_le.mp ha.2.1).1],by linarith⟩,fun i => ?_⟩
    exact g _ (root_prev F p i) (lt_of_le_of_ne (ha.2.2 i) (fun u => h ⟨i,u.symm⟩))
  refine ⟨_,child p hp b hc,⟨0,rfl,lo,?_⟩,0,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp only [ext_zero]; linarith
    | succ j => simp
  · have hs := spare_le (a := b) (z := roots F p) (R := H*p.w) v.one (by linarith) hB
    have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left c (show 0 ≤ B by linarith))
    unfold extendT
    simp only [addLevel] at hs ⊢
    linarith [exp_pos (B*foot (roots F p) (H*p.w) a)]

lemma fall_extension (f : Factor F A H) (hB : 4 ≤ B)
    (tree : Tree (eliminate F) (H*H) M B N S)
    (child : ∀ q ∈ S, ∀ a, CanAdd F H N q a → extendT F H B q a ∈ T)
    (hp : p ∈ S) {a : ℝ} (ha : CanAdd F H N p a) {x : ℝ}
    (hx : ∃ i, (extendT F H B p a).t i = x) (hn : -N ≤ x-(H*M+2)) :
    ∃ q ∈ T, (∃ i, (extendT F H B p a).t i = x ∧ Falls (H*M+2) (extendT F H B p a) q i) ∧
      ∃ j, exp (B*(x-(extendT F H B p a).w))/2 + spare B q j ≤
        (extendT F H B p a).P - q.P := by
  have v := tree.valid p hp
  have hr := f.wide v.one
  have he : H*p.w ≤ H*M := mul_le_mul_of_nonneg_left v.cap (by linarith [f.big])
  by_cases h : a = x
  · subst x
    obtain ⟨b,hb,lo,hi,c⟩ := adjacent_down (f.apart v) (by linarith [v.one]) ha.1
    have hc : CanAdd F H N p b :=
      ⟨hb,abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp ha.2.1).2]⟩,
        fun i => by linarith [ha.2.2 i]⟩
    refine ⟨_,child p hp b hc,⟨0,rfl,?_,?_⟩,0,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp only [ext_zero]; linarith
      | succ j => simp only [ext_zero,ext_succ]; linarith [ha.2.2 j]
    · intro i hi _
      cases i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ j => simp
    · have hs := spare_le (a := b) (z := roots F p) (R := H*p.w) v.one (by linarith) hB
      have h₁ := (foot_spec (roots F p) a v.one (show p.w ≤ H*p.w by linarith)).2.2.1
      have h₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ B by linarith))
      have h₃ := exp_shrink (x := foot (roots F p) (H*p.w) b)
        (y := foot (roots F p) (H*p.w) a) hB (by linarith)
      unfold extendT
      simp only [addLevel] at hs ⊢
      linarith
  have ht : ∃ i, p.t i = x := by
    obtain ⟨i,hi⟩ := hx
    cases i using Fin.cases with
    | zero => exact (h hi).elim
    | succ j => exact ⟨j,by simpa using hi⟩
  have hl : M ≤ H*M+2 := by nlinarith [f.big,v.cap,v.one]
  obtain ⟨q,hq,⟨i,hi,ri⟩,j,hj⟩ := tree.down p hp x ht (by linarith)
  obtain ⟨b,hb,⟨k,hk⟩,cb⟩ := repeat_low f hB (tree.valid q hq) j
  refine ⟨_,child q hq b hb,⟨i.succ,by simpa using hi,?_,?_⟩,0,?_⟩
  · intro l
    cases l using Fin.cases with
    | zero => simp only [ext_zero,ext_succ]; linarith [ri.1 k]
    | succ j => simp only [ext_succ]; linarith [ri.1 j]
  · intro l ne hg
    cases l using Fin.cases with
    | zero =>
      simp only [ext_zero,ext_succ] at hg
      exact (h ((le_antisymm (ha.2.2 i) hg).trans hi)).elim
    | succ j =>
      simp only [ext_succ] at hg ⊢
      exact ri.2 j (fun e => ne (congrArg Fin.succ e)) hg
  · have h₁ : p.w ≤ (extendT F H B p a).w :=
      (foot_spec (roots F p) a v.one (show p.w ≤ H*p.w by linarith)).1
    have h₂ : p.P ≤ (extendT F H B p a).P := le_add_of_nonneg_right (exp_pos _).le
    have h₃ : exp (B*(x-(extendT F H B p a).w)) ≤ exp (B*(x-p.w)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    linarith

theorem tree_exists (F : Finset (V d)) {A : ℝ} (hA : 1 ≤ A) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ B : ℝ, 4 ≤ B → ∀ N : ℝ, 0 ≤ N →
      ∃ S : Finset (Test d), Tree F A M B N S := by
  classical
  induction d generalizing A with
  | zero =>
    refine ⟨1,le_rfl,fun B _ N _ => ⟨{⟨0,1,1⟩},?_,?_,?_,?_⟩⟩
    · intro p hp
      obtain rfl := mem_singleton.mp hp
      refine ⟨le_rfl,le_rfl,fun i => Fin.elim0 i,le_rfl,fun i => Fin.elim0 i,fun v _ h => ?_⟩
      exact (h (by simp [ev])).elim
    · exact ⟨_,mem_singleton_self _,rfl,by simp⟩
    · rintro p hp x ⟨i,hi⟩
      exact Fin.elim0 i
    · rintro p hp x ⟨i,hi⟩
      exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨H,f⟩ := factor_exists F hA
    obtain ⟨M,hM,G⟩ := ih (eliminate F) (A := H*H) (by nlinarith [f.big])
    refine ⟨H*M+2,by nlinarith [f.big],fun B hB N hN => ?_⟩
    obtain ⟨S,tree⟩ := G B hB N hN
    obtain ⟨T,hT⟩ := children_finite F H B N S
    have child : ∀ q ∈ S, ∀ a, CanAdd F H N q a → extendT F H B q a ∈ T :=
      fun q hq a ha => (hT _).mpr ⟨q,hq,a,ha,rfl⟩
    refine ⟨T,?_,?_,?_,?_⟩
    · intro t ht
      obtain ⟨p,hp,a,ha,rfl⟩ := (hT t).mp ht
      exact f.stepValid (tree.valid p hp) hB ha
    · obtain ⟨p,hp,hz,hP⟩ := tree.start
      have ha : CanAdd F H N p 0 :=
        ⟨.inl (root_zero F p),by simpa,fun i => by simp [hz]⟩
      refine ⟨_,child p hp 0 ha,?_,?_⟩
      · funext i
        cases i using Fin.cases <;> simp [hz]
      · have f₁ := f.wide (tree.valid p hp).one
        have c : exp (B*(0-H*p.w)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (by linarith [(tree.valid p hp).one])
        simp only [extendT,addLevel,foot,if_pos (root_zero F p)]
        push_cast
        linarith
    · intro t ht x hx hn
      obtain ⟨p,hp,a,ha,rfl⟩ := (hT t).mp ht
      exact rise_extension f hB tree child hp ha hx hn
    · intro t ht x hx hn
      obtain ⟨p,hp,a,ha,rfl⟩ := (hT t).mp ht
      exact fall_extension f hB tree child hp ha hx hn

/- Unscrambling equal coordinates lets us move a specified coordinate. -/
def renameT (p : Test d) (σ : Equiv.Perm (Fin d)) : Test d := ⟨p.t ∘ σ,p.w,p.P⟩

def perms (G : Finset (V d)) : Finset (V d) :=
  univ.biUnion fun σ : Equiv.Perm (Fin d) => G.image fun v => v ∘ σ

lemma perm_valid {G : Finset (V d)} (h : Valid (perms G) A M B N p)
    (σ : Equiv.Perm (Fin d)) : Valid G A M B N (renameT p σ) := by
  refine ⟨h.one,h.cap,fun i => h.box (σ i),h.cost,fun i => h.steep (σ i),?_⟩
  intro v hv hn
  have e : ev (renameT p σ).t v = ev p.t (v ∘ σ.symm) := by
    unfold ev
    rw [← Equiv.sum_comp σ (fun i => p.t i * (v ∘ σ.symm) i)]
    simp [renameT]
  rw [e] at hn ⊢
  exact h.gap _ (mem_biUnion.mpr ⟨σ.symm,mem_univ _,mem_image_of_mem _ hv⟩) hn

lemma switch {σ : Equiv.Perm (Fin d)} {i j : Fin d} (he : p.t j = p.t (σ i)) :
    ∃ τ : Equiv.Perm (Fin d), τ i = j ∧ renameT p σ = renameT p τ := by
  refine ⟨σ.trans (Equiv.swap (σ i) j),by simp,?_⟩
  have ht : ∀ l, p.t (Equiv.swap (σ i) j l) = p.t l := by
    intro l
    by_cases e : l = j
    · simp [e,he]
    by_cases u : l = σ i
    · simp [u,he]
    rw [Equiv.swap_apply_of_ne_of_ne u e]
  unfold renameT
  congr 1
  funext l
  exact (ht _).symm

structure Grid (G : Finset (V d)) (A M B N : ℝ) (S : Finset (Test d)) : Prop where
  valid : ∀ p ∈ S, Valid G A M B N p
  start : ∃ p ∈ S, p.t = 0 ∧ p.P ≤ (d:ℝ)+1
  up : ∀ p ∈ S, ∀ i, p.t i+M ≤ N →
    ∃ q ∈ S, Rises p q i ∧ q.P - p.P ≤ 2*exp (B*(p.t i+2*p.w))
  down : ∀ p ∈ S, ∀ i, -N ≤ p.t i-M →
    ∃ q ∈ S, Falls M p q i ∧ exp (B*(p.t i-p.w))/2 ≤ p.P - q.P

theorem grid_exists (G : Finset (V d)) {A : ℝ} (hA : 1 ≤ A) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ B : ℝ, 4 ≤ B → ∀ N : ℝ, 0 ≤ N →
      ∃ S : Finset (Test d), Grid G A M B N S := by
  classical
  obtain ⟨M,hM,hm⟩ := tree_exists (perms G) hA
  refine ⟨M,hM,fun B hB N hN => ?_⟩
  obtain ⟨S,u⟩ := hm B hB N hN
  let T := S.biUnion fun p => univ.image (renameT p)
  have mem (p) (hp : p ∈ S) (σ) : renameT p σ ∈ T :=
    mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ (mem_univ _)⟩
  have decomp (t) (ht : t ∈ T) : ∃ p ∈ S, ∃ σ, renameT p σ = t := by
    obtain ⟨p,hp,x⟩ := mem_biUnion.mp ht
    obtain ⟨σ,_,e⟩ := mem_image.mp x
    exact ⟨p,hp,σ,e⟩
  refine ⟨T,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨p,hp,σ,rfl⟩ := decomp _ ht
    exact perm_valid (u.valid p hp) σ
  · obtain ⟨p,hp,z,c⟩ := u.start
    exact ⟨_,mem p hp 1,by simp [renameT,z],c⟩
  · intro t ht i hi
    obtain ⟨p,hp,σ,rfl⟩ := decomp _ ht
    obtain ⟨q,hq,⟨j,hj,r⟩,l,c⟩ := u.up p hp _ ⟨σ i,rfl⟩ hi
    obtain ⟨τ,hτ,e⟩ := switch hj
    refine ⟨_,mem q hq τ,?_,?_⟩
    · rw [e]
      exact ⟨by simpa [renameT,hτ] using r.1,fun k => r.2 (τ k)⟩
    exact le_trans (le_add_of_nonneg_right (exp_pos _).le) c
  · intro t ht i hi
    obtain ⟨p,hp,σ,rfl⟩ := decomp _ ht
    obtain ⟨q,hq,⟨j,hj,r⟩,l,c⟩ := u.down p hp _ ⟨σ i,rfl⟩ hi
    obtain ⟨τ,hτ,e⟩ := switch hj
    refine ⟨_,mem q hq τ,?_,?_⟩
    · rw [e]
      subst j
      exact ⟨fun k => r.1 (τ k),fun k hk => r.2 (τ k) (τ.injective.ne hk)⟩
    exact le_trans (le_add_of_nonneg_right (exp_pos _).le) c

end
end Triad

/-! ## 3. A uniform consequence of endotacticity -/

namespace Triad
open Real Finset OMA.S_crnt_endotactic_explosion_order_three
noncomputable section

variable {d m : ℕ}

/- Quantitative version of the directional condition. -/
lemma finite_bound {ι : Type} (S : Finset ι) (P : ι → ℝ → Prop)
    (hu : ∀ i ∈ S, ∃ c, ∀ x : ℝ, c ≤ x → P i x) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ i ∈ S, P i c := by
  classical
  choose! c h using hu
  obtain ⟨b,hb⟩ := (S.finite_toSet.image c).bddAbove
  refine ⟨max 1 b, le_max_left _ _, fun i hi => h i hi _ ?_⟩
  exact le_trans (hb ⟨i,hi,rfl⟩) (le_max_right _ _)

lemma rbound {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ S, f i ≤ C :=
  finite_bound S (fun i x => f i ≤ x) fun i _ => ⟨f i,fun _ h => h⟩

lemma ev_sub_scale (t z v : V d) (x : ℝ) :
    ev (t-x • z) v = ev t v - x*ev z v := by
  simp [ev,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

lemma ev_smul (t v : V d) (x : ℝ) : ev (x • t) v = x*ev t v := by
  simp [ev,mul_sum,mul_assoc]

def PairWin (a : V d) (g h : Fin m → V d) (K : ℝ) (t : V d) :=
  ∃ j, ev t a ≤ K*ev t (g j) ∧ ev t a ≤ K*ev t (h j)

lemma PairWin.mono {a : V d} {g h : Fin m → V d} {K R : ℝ} {t : V d}
    (hw : PairWin a g h K t) (hk : 1 ≤ K) (hr : K ≤ R) (ha : 0 < ev t a) :
    PairWin a g h R t := by
  obtain ⟨j,h₁,h₂⟩ := hw
  exact ⟨j,h₁.trans (mul_le_mul_of_nonneg_right hr
    (nonneg_of_mul_nonneg_right (ha.le.trans h₁) (by linarith))),
    h₂.trans (mul_le_mul_of_nonneg_right hr
    (nonneg_of_mul_nonneg_right (ha.le.trans h₂) (by linarith)))⟩

lemma project_aux (a : V d) (g h : Fin m → V d) (z : V d)
    {K : ℝ} (hk : 1 ≤ K) :
    ∃ D : ℝ, ∀ R ≥ D, ∀ (t : V d) (x : ℝ), 0 < x → R*x < ev t a →
      0 < ev (t-x • z) a ∧
      (PairWin a g h K (t-x • z) → PairWin a g h R t) := by
  obtain ⟨C,hC,hz⟩ := rbound univ (fun j =>
    max (ev z a - K*ev z (g j)) (ev z a - K*ev z (h j)))
  refine ⟨max (2*K) (max (ev z a) (2*C)),fun R hR t x hx htx => ?_⟩
  simp only [ge_iff_le,max_le_iff] at hR
  have hm : 0 < ev t a := by nlinarith [hR.1]
  refine ⟨?_,?_⟩
  · rw [ev_sub_scale]
    linarith [mul_le_mul_of_nonneg_left hR.2.1 hx.le]
  rintro ⟨j,h₁,h₂⟩
  rw [ev_sub_scale,ev_sub_scale] at h₁ h₂
  have hc := max_le_iff.mp (hz j (mem_univ _))
  have hxr := mul_le_mul_of_nonneg_left hR.2.2 hx.le
  apply PairWin.mono (K := 2*K) _ (by linarith) hR.1 hm
  refine ⟨j,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hc.1 hx.le]
  · linarith [mul_le_mul_of_nonneg_left hc.2 hx.le]

def Flatten (F S : Finset (V d)) (t : V d) := ∀ v ∈ F, v ∉ S → ev t v = 0

lemma uniform_aux (a : V d) (g h : Fin m → V d) (F : Finset (V d))
    (hg : ∀ i, g i ∈ F) (hh : ∀ i, h i ∈ F)
    (base : ∀ t, 0 < ev t a → ∃ j, 0 < ev t (g j) ∧ 0 < ev t (h j)) (S : Finset (V d)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t, Flatten F S t → 0 < ev t a → PairWin a g h K t := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let Good := fun (v : V d) (R : ℝ) => ∀ t, Flatten F S t →
      0 < ev t v → R*ev t v < ev t a → PairWin a g h R t
    have good : ∀ v ∈ S, ∃ D, ∀ R : ℝ, D ≤ R → Good v R := by
      intro v hv
      by_cases w : ∃ z, Flatten F S z ∧ ev z v = 1
      · obtain ⟨z,hz,e⟩ := w
        obtain ⟨K,hk,hk'⟩ := ih (S.erase v) (erase_ssubset hv)
        obtain ⟨D,hd⟩ := project_aux a g h z hk
        refine ⟨D,fun R hr t ht hv' htv => ?_⟩
        obtain ⟨pos,win⟩ := hd R hr t (ev t v) hv' htv
        apply win (hk' _ _ pos)
        intro u hu hne
        rw [ev_sub_scale]
        by_cases he : u = v
        · simp [he,e]
        have hs : u ∉ S := fun hu' => hne (mem_erase.mpr ⟨he,hu'⟩)
        simp [hz _ hu hs,ht _ hu hs]
      refine ⟨1,fun R _ t ht hv' _ => (w ⟨(ev t v)⁻¹ • t,?_,?_⟩).elim⟩
      · intro u hu hnu
        rw [ev_smul,ht u hu hnu,mul_zero]
      · rw [ev_smul,inv_mul_cancel₀ hv'.ne']
    obtain ⟨K,hK,hgood⟩ := finite_bound S Good good
    refine ⟨K,hK,fun t ht ha => ?_⟩
    have pay : ∀ v ∈ F, 0 < ev t v → ev t a ≤ K*ev t v ∨ PairWin a g h K t := by
      intro v hv hp
      by_cases e : ev t a ≤ K*ev t v
      · exact .inl e
      have hs : v ∈ S := by
        by_contra hn
        exact hp.ne' (ht v hv hn)
      exact .inr (hgood v hs t ht hp (lt_of_not_ge e))
    obtain ⟨j,h₁,h₂⟩ := base t ha
    rcases pay _ (hg j) h₁ with w|w
    · rcases pay _ (hh j) h₂ with u|u
      · exact ⟨j,w,u⟩
      exact u
    exact w

abbrev State (d : ℕ) := Fin d → ℕ
def cv (x : State d) : V d := fun i => x i
def inc (y y' : Fin m → State d) (r : Fin m) : V d := cv (y' r) - cv (y r)
def lev (t : V d) (x : State d) := ev t (cv x)

lemma inward {y y' : Fin m → State d} (hen : IsEndotactic y y') (r : Fin m)
    (t : V d) (h : 0 < ev t (inc y y' r)) :
    ∃ s, 0 < ev t (-inc y y' s) ∧ 0 < ev t (cv (y s)-cv (y r)) := by
  classical
  let S := univ.filter (fun s => ev t (inc y y' s) ≠ 0)
  have hr : r ∈ S := mem_filter.mpr ⟨mem_univ _,h.ne'⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image S (fun j => ev t (cv (y j))) ⟨r,hr⟩
  have q : ∀ j ∈ S, ev t (cv (y s)) ≤ ev t (cv (y j)) → ev t (inc y y' j) < 0 := by
    intro j hj hj'
    exact hen t j (mem_filter.mp hj).2 (fun l hl =>
      (hmax _ (mem_filter.mpr ⟨mem_univ _,hl⟩)).trans hj')
  refine ⟨s,?_,?_⟩
  · have neg := q _ hs le_rfl
    simpa only [ev,Pi.neg_apply,mul_neg,sum_neg_distrib,neg_pos] using neg
  rw [ev_sub,sub_pos]
  exact lt_of_not_ge fun he => (q _ hr he).not_ge h.le

def Dominates (y y' : Fin m → State d) (K : ℝ) : Prop :=
  ∀ r t, 0 < ev t (inc y y' r) → ∃ s, ev t (inc y y' s) < 0 ∧
    lev t (y r) < lev t (y s) ∧
    ev t (inc y y' r) ≤ K*(lev t (y s) - lev t (y r))

lemma dominates_exists {y y' : Fin m → State d} (hen : IsEndotactic y y') :
    ∃ K : ℝ, 1 ≤ K ∧ Dominates y y' K := by
  let g := fun s => -inc y y' s
  let h := fun r s => cv (y s) - cv (y r)
  let P := fun (r : Fin m) (K : ℝ) => ∀ t, 0 < ev t (inc y y' r) →
    PairWin (inc y y' r) g (h r) K t
  have hp : ∀ r ∈ (univ : Finset (Fin m)), ∃ D : ℝ, ∀ K : ℝ, D ≤ K → P r K := by
    intro r _
    let F := (univ.image g) ∪ univ.image (h r)
    obtain ⟨D,hD,ht⟩ := uniform_aux (inc y y' r) g (h r) F
      (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
      (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
      (inward hen r) F
    exact ⟨D,fun K hk t ha => (ht t (fun _ e ne => (ne e).elim) ha).mono hD hk ha⟩
  obtain ⟨K,hK,hh⟩ := finite_bound univ P hp
  refine ⟨K,hK,fun r t ha => ?_⟩
  obtain ⟨s,h₁,h₂⟩ := hh r (mem_univ r) t ha
  have hK' : 0 < K := by linarith
  have h₃ := pos_of_mul_pos_right (ha.trans_le h₁) hK'.le
  have h₄ := pos_of_mul_pos_right (ha.trans_le h₂) hK'.le
  simp only [h,ev_sub] at h₄ h₂
  refine ⟨s,?_,sub_pos.mp h₄,h₂⟩
  simpa only [g,ev,Pi.neg_apply,mul_neg,sum_neg_distrib,neg_pos] using h₃

def forms (y y' : Fin m → State d) : Finset (V d) :=
  let e : Fin d → V d := fun i => Pi.single i 1
  let L := insert 0 ((univ.image e) ∪ (univ.image (cv ∘ y)))
  univ.image (inc y y') ∪ (L ×ˢ L).image (fun x => x.1 - x.2)

def topSet (t : V d) : Finset ℝ := insert 0 (univ.image t)
def peak (t : V d) : ℝ := (topSet t).max' ⟨0,by simp [topSet]⟩

lemma peak_zero (t : V d) : 0 ≤ peak t := le_max' _ _ (by simp [topSet])
lemma peak_co (t : V d) (i : Fin d) : t i ≤ peak t := le_max' _ _ (by simp [topSet])
lemma peak_mem (t : V d) : peak t = 0 ∨ ∃ i, t i = peak t := by
  have e : peak t ∈ topSet t := max'_mem _ _
  simpa [topSet] using e

structure NetGap (y y' : Fin m → State d) (p : Test d) : Prop where
  coord : ∀ i j, p.t i < p.t j → p.t i + 10000*p.w ≤ p.t j
  neg : ∀ r, ev p.t (inc y y' r) < 0 → ev p.t (inc y y' r) ≤ -10000*p.w
  higher : ∀ r s, lev p.t (y r) < lev p.t (y s) →
    lev p.t (y r)+10000*p.w ≤ lev p.t (y s)
  peak : ∀ r, peak p.t < lev p.t (y r) → peak p.t + 10000*p.w ≤ lev p.t (y r)

lemma net_gap {y y' : Fin m → State d} {p : Test d} (hp : Gap (forms y y') 10000 p) :
    NetGap y y' p := by
  let e : Fin d → V d := fun i => Pi.single i 1
  let L := insert 0 ((univ.image e) ∪ (univ.image (cv ∘ y)))
  have hi (i : Fin d) : e i ∈ L := by simp [L]
  have hr (r : Fin m) : cv (y r) ∈ L :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (cv ∘ y) (mem_univ r)))
  have bound (u v : V d) (hu : u ∈ L) (hv : v ∈ L) (h : ev p.t u < ev p.t v) :
      ev p.t u + 10000*p.w ≤ ev p.t v := by
    have mem : v-u ∈ forms y y' :=
      mem_union_right _ (mem_image.mpr ⟨(v,u),mem_product.mpr ⟨hv,hu⟩,rfl⟩)
    have q := hp _ mem (by rw [ev_sub]; exact sub_ne_zero.mpr h.ne')
    rw [ev_sub,abs_of_pos (sub_pos.mpr h)] at q
    linarith
  refine ⟨?_,?_,fun r s => bound _ _ (hr r) (hr s),?_⟩
  · intro i j
    simpa [e] using bound _ _ (hi i) (hi j)
  · intro r h
    have q := hp _ (mem_union_left _ (mem_image_of_mem _ (mem_univ r))) h.ne
    rw [abs_of_neg h] at q
    linarith
  · intro r
    unfold lev
    rcases peak_mem p.t with h|⟨i,h⟩
    · rw [h]
      simpa only [show ev p.t 0 = 0 by simp [ev]] using
        bound _ _ (show 0 ∈ L by simp [L]) (hr r)
    rw [←h]
    simpa [e] using bound _ _ (hi i) (hr r)

end
end Triad

/-! ## 4. Exponential tilting and three-factor estimates -/

namespace Triad
open Real Finset OMA.S_crnt_endotactic_explosion_order_three
noncomputable section

variable {d m : ℕ}

/- Finite probability spaces and a one-coordinate estimate. -/
structure Law (ι : Type) [Fintype ι] where
  wt : ι → ℝ
  pos : ∀ i, 0 ≤ wt i
  total : ∑ i, wt i = 1

variable {ι : Type} [Fintype ι] (μ : Law ι)

def Law.E (f : ι → ℝ) : ℝ := ∑ i, μ.wt i * f i

lemma Law.mono {f g : ι → ℝ} (h : ∀ x, f x ≤ g x) : μ.E f ≤ μ.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)

lemma Law.nonneg {f : ι → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.E f :=
  sum_nonneg fun i _ => mul_nonneg (μ.pos i) (h i)

lemma Law.constE (a : ℝ) : μ.E (fun _ => a) = a := by
  simp [Law.E,←sum_mul,μ.total]
lemma Law.addE (f g : ι → ℝ) : μ.E (fun i => f i + g i) = μ.E f + μ.E g := by
  simp [Law.E,mul_add,sum_add_distrib]
lemma Law.subE (f g : ι → ℝ) : μ.E (fun i => f i - g i) = μ.E f - μ.E g := by
  simp [Law.E,mul_sub,sum_sub_distrib]
lemma Law.mulE (a : ℝ) (f : ι → ℝ) : μ.E (fun i => a * f i) = a * μ.E f := by
  simp [Law.E,mul_sum,mul_left_comm]
lemma Law.sumE {κ : Type} [Fintype κ] (f : ι → κ → ℝ) :
    μ.E (fun x => ∑ j, f x j) = ∑ j, μ.E (fun x => f x j) := by
  simp only [Law.E,mul_sum]
  exact sum_comm
lemma Law.jensen (f : ι → ℝ) : exp (μ.E f) ≤ μ.E (fun i => exp (f i)) := by
  have q := μ.mono (fun i => Real.add_one_le_exp (f i - μ.E f))
  simp only [Law.addE,Law.subE,Law.constE,sub_self,zero_add] at q
  have e : ∀ i, exp (f i - μ.E f) = (exp (μ.E f))⁻¹ * exp (f i) :=
    fun i => by rw [exp_sub,div_eq_inv_mul]
  simp only [e,Law.mulE] at q
  simpa using (le_inv_mul_iff₀ (exp_pos _)).mp q

def bad (X : ι → ℝ) (c : ℝ) (i : ι) : ℝ := if X i < c then 1 else 0

structure Obs (b w x : ℝ) (X : ι → ℝ) : Prop where
  le : x ≤ b
  pos : ∀ i, 0 ≤ X i
  mgf : μ.E (fun i => exp (X i)) ≤ exp (exp (x+3*w))
  low : -b ≤ x → exp (x-2*w) ≤ μ.E X
  rare : 100*w ≤ x → μ.E (bad X (exp (x-3*w))) ≤ exp (-(6*x))

variable {μ} {b w x y z : ℝ} {X Y Z : ι → ℝ}

lemma Obs.mean (h : Obs μ b w x X) : μ.E X ≤ exp (x+3*w) :=
  exp_le_exp.mp ((μ.jensen X).trans h.mgf)

lemma obs_one (μ : Law ι) (hb : 0 ≤ b) (hw : 1 ≤ w) :
    Obs μ b w 0 (fun _ => 1) := by
  refine ⟨hb,fun _ => by norm_num,?_,?_,?_⟩
  · rw [Law.constE,exp_le_exp,Real.one_le_exp_iff]
    linarith
  · intro _
    rw [Law.constE,Real.exp_le_one_iff]
    linarith
  intro h
  linarith

lemma sum_bound {f : Fin d → ℝ} {a : ℝ} (h : ∀ j, f j ≤ a) :
    ∑ j, f j ≤ (d:ℝ)*a := by
  simpa using (sum_le_sum (s := univ) (fun j _ => h j))

def extra (t : V d) (i j : Fin d) (u : ℝ) : ℝ := if t j < t i then u else 0

def loss (M : ℝ) (t : V d) (i : Fin d) (u : V d) :=
  M*(u i + ∑ j, extra t i j (u j))

structure Controls (μ : Law ι) (U : ι → V d) (t : V d) (b w M : ℝ) : Prop where
  wide : 10000 ≤ w
  huge : 100*M*((d:ℝ)+1) ≤ w
  one : 1 ≤ M
  top : ∀ i, t i ≤ b
  pos : ∀ r i, 0 ≤ U r i
  sep : ∀ i j, t j < t i → t j+10000*w ≤ t i
  mgf : ∀ i, μ.E (fun r => exp (U r i)) ≤ exp (exp (t i+3*w))
  laplace : ∀ i, -b ≤ t i →
    μ.E (fun r => exp (-loss M t i (U r))) ≤ exp (-(exp (t i-w)/4))

variable {M : ℝ} {U : ι → V d} {t : V d}

lemma Controls.wmid (h : Controls μ U t b w M) :
    0 ≤ M ∧ 100*M ≤ w ∧ 100*((d:ℝ)+1) ≤ w := by
  have u : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have v := h.one
  exact ⟨by linarith,by nlinarith [h.huge],by nlinarith [h.huge]⟩

lemma Controls.extra_mean (h : Controls μ U t b w M) (i j : Fin d) :
    μ.E (fun r => extra t i j (U r j)) ≤ exp (t i-2*w) := by
  unfold extra
  by_cases e : t j < t i
  · simp only [if_pos e]
    have q := exp_le_exp.mp ((μ.jensen (fun r => U r j)).trans (h.mgf j))
    exact q.trans (exp_le_exp.mpr (by linarith [h.sep i j e,h.wide]))
  simp only [if_neg e,Law.constE]
  exact (exp_pos _).le

lemma Controls.low (h : Controls μ U t b w M) (i : Fin d) (hi : -b ≤ t i) :
    exp (t i-2*w) ≤ μ.E (fun r => U r i) := by
  have hl := h.laplace i hi
  have ht := exp_le_exp.mp ((μ.jensen (fun r => -loss M t i (U r))).trans hl)
  change μ.E (fun r => -(M * (U r i + ∑ j, extra t i j (U r j)))) ≤ _ at ht
  simp only [←neg_mul,Law.mulE,Law.addE,Law.sumE] at ht
  have q := sum_bound (h.extra_mean i)
  have hM := h.wmid.1
  have h₁ : 4*M*((d:ℝ)+1) ≤ exp w := by linarith [Real.add_one_le_exp w,h.huge,h.wide]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos (t i-2*w)).le
  rw [←exp_add,show w + (t i - 2*w) = t i-w by ring] at h₂
  by_contra! hn
  have bad := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hn q)
    (show 0 < M by linarith [h.one])
  linarith

lemma exp_budget {y w : ℝ} (hw : 10000 ≤ w) (hy : 100*w ≤ y) :
    100*y ≤ exp (y-3*w) := by
  have e : 200 ≤ exp w := by linarith [Real.add_one_le_exp w]
  have f : y/2 ≤ exp (y-4*w) := by linarith [Real.add_one_le_exp (y-4*w)]
  have g := mul_le_mul e f (by linarith) (exp_pos _).le
  rwa [←exp_add,show w+(y-4*w)=y-3*w by ring,show 200*(y/2)=100*y by ring] at g

lemma Controls.side (h : Controls μ U t b w M) (i j : Fin d) (hi : 100*w ≤ t i)
    (r : ι) (hj : exp (t i-3*w) < extra t i j (U r j)) :
    exp (7*t i) ≤ exp (U r j - exp (t j+3*w)) := by
  have hw := h.wide
  unfold extra at hj
  split at hj
  next e =>
    have hm : 2*exp (t j+3*w) ≤ exp (t i-3*w) := by
      have u : 2 ≤ exp w := by linarith [Real.add_one_le_exp w]
      apply le_trans (mul_le_mul_of_nonneg_right u (exp_pos _).le)
      rw [←exp_add,exp_le_exp]
      linarith [h.sep i j e]
    rw [exp_le_exp]
    linarith [exp_budget hw hi]
  exact (hj.not_ge (exp_pos _).le).elim

lemma Controls.center (h : Controls μ U t b w M) (i : Fin d) (hi : 100*w ≤ t i)
    (r : ι) (hu : U r i < exp (t i-3*w))
    (he : ∀ j, extra t i j (U r j) ≤ exp (t i-3*w)) :
    exp (7*t i) ≤ exp (-loss M t i (U r)+exp (t i-w)/4) := by
  have hw := h.wide
  rw [exp_le_exp]
  have hm : loss M t i (U r) ≤ M*((d:ℝ)+1)*exp (t i-3*w) := by
    unfold loss
    rw [mul_assoc M,add_mul,one_mul,add_comm (_*_)]
    exact mul_le_mul_of_nonneg_left (add_le_add hu.le (sum_bound he)) h.wmid.1
  have e : 4*(M*((d:ℝ)+1)+1) ≤ exp (2*w) := by
    linarith [Real.add_one_le_exp (2*w),h.huge]
  have f := mul_le_mul_of_nonneg_right e (exp_pos (t i-3*w)).le
  rw [←exp_add,show 2*w+(t i-3*w)=t i-w by ring] at f
  linarith [exp_budget hw hi]

lemma Law.normalize {f : ι → ℝ} {c : ℝ}
    (he : μ.E (fun r => exp (f r)) ≤ exp c) :
    μ.E (fun r => exp (f r - c)) ≤ 1 := by
  simp only [exp_sub,div_eq_inv_mul,Law.mulE]
  exact (inv_mul_le_iff₀ (exp_pos c)).mpr (by simpa)

lemma Controls.rare (h : Controls μ U t b w M) (i : Fin d) (hi : 100*w ≤ t i) :
    μ.E (bad (fun r => U r i) (exp (t i-3*w))) ≤ exp (-(6*t i)) := by
  let Y := fun r => exp (-loss M t i (U r)- -(exp (t i-w)/4))
  let Z := fun r j => exp (U r j - exp (t j+3*w))
  let D := bad (fun r => U r i) (exp (t i-3*w))
  have hw := h.wide
  have hY : μ.E Y ≤ 1 := μ.normalize (h.laplace i (by linarith [h.top i]))
  have hZ : ∀ j, μ.E (fun r => Z r j) ≤ 1 := fun j => μ.normalize (h.mgf j)
  have g : ∀ r, exp (7*t i)*D r ≤ Y r + ∑ j, Z r j := by
    intro r
    have z : ∀ j, 0 ≤ Z r j := fun j => (exp_pos _).le
    have y : 0 ≤ Y r := (exp_pos _).le
    have p : 0 ≤ ∑ j, Z r j := sum_nonneg (fun j _ => z j)
    simp only [D,bad]
    split
    next e =>
      rw [mul_one]
      by_cases he : ∀ j, extra t i j (U r j) ≤ exp (t i-3*w)
      · apply le_add_of_le_of_nonneg _ p
        unfold Y
        rw [sub_neg_eq_add]
        exact h.center i hi r e he
      push Not at he
      obtain ⟨j,hj⟩ := he
      exact le_add_of_nonneg_of_le y ((h.side i j hi r hj).trans
        (single_le_sum (fun k _ => z k) (mem_univ j)))
    rw [mul_zero]
    exact add_nonneg y p
  have gg := μ.mono g
  rw [Law.mulE,Law.addE,Law.sumE] at gg
  apply le_of_mul_le_mul_left _ (exp_pos (7*t i))
  rw [←exp_add,show 7*t i + -(6*t i) = t i by ring]
  linarith [sum_bound hZ,Real.add_one_le_exp (t i),h.wmid.2.2]

lemma Controls.obs (h : Controls μ U t b w M) (i : Fin d) :
    Obs μ b w (t i) (fun r => U r i) :=
  ⟨h.top i,fun r => h.pos r i,h.mgf i,h.low i,h.rare i⟩

/- Even when X has a very small first moment, little of it can lie where Y is small.
   This uses no independence. -/
lemma linear_exp (u : ℝ) : u ≤ exp (u/2+1) := by
  rw [exp_add]
  have e : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  linarith [Real.add_one_le_exp (u/2),mul_le_mul_of_nonneg_left e (exp_pos (u/2)).le]

lemma Obs.bad_loss (u : Obs μ b w x X) (v : Obs μ b w y Y)
    (hw : 10000 ≤ w) (hy : 100*w ≤ y) (hy' : x ≤ y) (hy'' : -x ≤ y) :
    μ.E (fun i => X i * bad Y (exp (y-3*w)) i) ≤ exp (x-2*w)/4 := by
  let D := bad Y (exp (y-3*w))
  let T := fun i => exp (X i - exp (x+3*w))
  have ht : μ.E T ≤ 1 := μ.normalize u.mgf
  have hd : μ.E D ≤ exp (-(6*y)) := v.rare hy
  have hh : ∀ i, X i * D i ≤ exp (2*y) * D i + exp (-(2*y)) * T i := by
    intro i
    have d : 0 ≤ D i := by unfold D bad; split <;> norm_num
    have t : 0 ≤ T i := (exp_pos _).le
    by_cases e : X i ≤ exp (2*y)
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right e d)
        (mul_nonneg (exp_pos _).le t)
    have dh : D i ≤ 1 := by unfold D bad; split <;> norm_num
    apply le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le d)
    apply le_trans (mul_le_of_le_one_right (u.pos i) dh)
    unfold T
    rw [←exp_add]
    apply le_trans (linear_exp _)
    rw [exp_le_exp]
    have c : 4*exp (x+3*w) ≤ exp (2*y) := by
      have q : 4 ≤ exp w := by linarith [Real.add_one_le_exp w]
      apply le_trans (mul_le_mul_of_nonneg_right q (exp_pos _).le)
      rw [←exp_add,exp_le_exp]
      linarith
    have q : exp (y-3*w) ≤ exp (2*y) := exp_le_exp.mpr (by linarith)
    linarith [exp_budget hw hy]
  have g := μ.mono hh
  rw [Law.addE,Law.mulE,Law.mulE] at g
  apply g.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
    (mul_le_mul_of_nonneg_left ht (exp_pos _).le))
  rw [←exp_add,mul_one]
  have q : 8*exp (-(2*y)) ≤ exp (x-2*w) := by
    have k : 8 ≤ exp w := by linarith [Real.add_one_le_exp w]
    apply le_trans (mul_le_mul_of_nonneg_right k (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    linarith
  linarith [show exp (2*y + -(6*y)) ≤ exp (-(2*y)) from exp_le_exp.mpr (by linarith)]

lemma enough_count (hw : 10000 ≤ w) (hy : 100*w ≤ y) {c : ℝ}
    (h : exp (y-3*w) ≤ c) : 2 ≤ c ∧ exp (y-4*w) ≤ c-2 := by
  have e : 3*exp (y-4*w) ≤ exp (y-3*w) := by
    have k : 3 ≤ exp w := by linarith [Real.add_one_le_exp w]
    apply le_trans (mul_le_mul_of_nonneg_right k (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    linarith
  have q := Real.add_one_le_exp (y-4*w)
  constructor <;> linarith

lemma triple_low (u : Obs μ b w x X) (v : Obs μ b w y Y) (r : Obs μ b w z Z)
    (hw : 10000 ≤ w) (xy : x ≤ y) (xz : x ≤ z)
    (hh : b + 10000*w ≤ x+y+z) {F : ι → ℝ} (hpos : ∀ i, 0 ≤ F i)
    (hF : ∀ i, 2 ≤ Y i → 2 ≤ Z i → X i * (Y i-2) * (Z i-2) ≤ F i) :
    exp (x+y+z-12*w) ≤ μ.E F := by
  have hy : 100*w ≤ y := by linarith [r.le]
  have hz : 100*w ≤ z := by linarith [v.le]
  have hl := u.low (by linarith [v.le,r.le])
  have hl₁ := u.bad_loss v hw hy xy (by linarith [r.le])
  have hl₂ := u.bad_loss r hw hz xz (by linarith [v.le])
  let D := bad Y (exp (y-3*w))
  let G := bad Z (exp (z-3*w))
  let c := exp (y-4*w)*exp (z-4*w)
  have hp : 0 < c := mul_pos (exp_pos _) (exp_pos _)
  have point : ∀ i, c*(X i - X i * D i - X i * G i) ≤ F i := by
    intro i
    by_cases h₁ : Y i < exp (y-3*w)
    · have e : 0 ≤ G i := by unfold G bad; split <;> norm_num
      simp only [D,bad,if_pos h₁,mul_one,sub_self,zero_sub]
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hp.le
        (neg_nonpos.mpr (mul_nonneg (u.pos i) e))) (hpos i)
    by_cases h₂ : Z i < exp (z-3*w)
    · simp only [D,G,bad,if_neg h₁,if_pos h₂,mul_one,mul_zero,sub_zero,sub_self]
      exact hpos i
    simp only [D,G,bad,if_neg h₁,if_neg h₂,mul_zero,sub_zero]
    obtain ⟨y₁,y₂⟩ := enough_count hw hy (le_of_not_gt h₁)
    obtain ⟨z₁,z₂⟩ := enough_count hw hz (le_of_not_gt h₂)
    apply le_trans _ (hF i y₁ z₁)
    unfold c
    rw [mul_comm _ (X i),←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left y₂ (u.pos i)) z₂
      (exp_pos _).le (mul_nonneg (u.pos i) (by linarith))
  have g := μ.mono point
  rw [Law.mulE,Law.subE,Law.subE] at g
  apply le_trans _ g
  have h : exp (x-2*w)/2 ≤ μ.E X - μ.E (fun i => X i * D i) - μ.E (fun i => X i * G i) := by
    dsimp [D,G]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h hp.le)
  unfold c
  rw [←exp_add,←mul_div_assoc,←exp_add]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans (mul_le_mul_of_nonneg_left (show 2 ≤ exp w by linarith [Real.add_one_le_exp w])
    (exp_pos _).le)
  rw [←exp_add,exp_le_exp]
  linarith

/- Upper bound. We cut off only the last two factors. Above the cutoff all
   three are controlled by exponential moments. -/
lemma prod_factor {c t a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (h : t - exp c ≤ a) :
    t ≤ 8 * exp c * exp (a/8) := by
  have e := Real.one_le_exp_iff.mpr hc
  have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a/8)) (exp_pos c).le
  nlinarith [mul_nonneg (sub_nonneg.mpr e) ha]

lemma prod_control {i j k A D E a : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (ha : 0 ≤ a) :
    i*j*k ≤ (exp D + 2*a)*(exp E + 2*a)*i +
      (512*exp (A-a)*exp D*exp E) *
        (exp (i-exp A) + exp (j-exp D) + exp (k-exp E)) := by
  let H := max (i-exp A) (max (j-exp D) (k-exp E))
  have h₁ : i-exp A ≤ H := le_max_left _ _
  have h₂ : j-exp D ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₃ : k-exp E ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases e : H ≤ 2*a
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_assoc,mul_comm i]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) hk
      (by positivity)) hi
  apply le_add_of_nonneg_of_le (by positivity)
  have g : 0 ≤ H := by linarith
  have r₁ := prod_factor hA g h₁
  have r₂ := prod_factor hD g h₂
  have r₃ := prod_factor hE g h₃
  have b : exp H ≤ exp (i-exp A) + exp (j-exp D) + exp (k-exp E) := by
    have u := exp_pos (i-exp A)
    have v := exp_pos (j-exp D)
    have w := exp_pos (k-exp E)
    unfold H
    rcases max_choice (i-exp A) (max (j-exp D) (k-exp E)) with p|p
    · rw [p]; linarith
    rw [p]
    rcases max_choice (j-exp D) (k-exp E) with q|q <;> rw [q] <;> linarith
  apply le_trans (mul_le_mul (mul_le_mul r₁ r₂ hj (by positivity)) r₃ hk (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity))
  calc
    _ = 512 * exp (A+H/8 + D+H/8 + E+H/8) := by simp only [exp_add]; ring
    _ ≤ 512 * exp ((A-a)+D+E+H) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [exp_le_exp]
      linarith
    _ = _ := by rw [exp_add,exp_add,exp_add]; ring

lemma cutoff_le {g u a : ℝ} (hw : 10000 ≤ w) (hg : 0 ≤ g) (hu : 0 ≤ u) (ha : a ≤ g+u) :
    exp (u+3*w)+2*a ≤ exp (u+4*w+g/16) := by
  have e : 33 ≤ exp w := by linarith [Real.add_one_le_exp w]
  have f : exp (u+3*w) ≤ exp (u+3*w+g/16) := exp_le_exp.mpr (by linarith)
  rw [show u+4*w+g/16 = w+(u+3*w+g/16) by ring,exp_add w]
  apply le_trans _ (mul_le_mul_of_nonneg_right e (exp_pos _).le)
  linarith [Real.add_one_le_exp (u+3*w+g/16)]

lemma negative_gap {g : ℝ} (hb : 0 ≤ b) (hy : y ≤ b) (hz : z ≤ b)
    (xy : x ≤ y) (xz : x ≤ z) (hg : 0 ≤ g) (h : b - (x+y+z) ≤ g) :
    max y 0 + max z 0 ≤ y + z + 2*g/3 := by
  rcases max_choice y 0 with p|p <;> rcases max_choice z 0 with q|q <;>
    rw [p,q] <;> linarith

lemma Obs.normal (u : Obs μ b w x X) :
    μ.E (fun i => exp (X i - exp (max x 0+3*w))) ≤ 1 :=
  μ.normalize (u.mgf.trans (exp_le_exp.mpr (exp_le_exp.mpr
    (add_le_add_left (le_max_left x 0) _))))

lemma triple_high (u : Obs μ b w x X) (v : Obs μ b w y Y) (r : Obs μ b w z Z)
    (hw : 10000 ≤ w) (hb : 0 ≤ b) (xy : x ≤ y) (xz : x ≤ z)
    {g : ℝ} (hg : 0 ≤ g) (h : b - (x+y+z) ≤ g) :
    μ.E (fun i => X i * Y i * Z i) ≤ exp (x+y+z+30*w+9*g/10) := by
  let a := max (-x) 0
  let A := max x 0 + 3*w
  let D := max y 0 + 3*w
  let G := max z 0 + 3*w
  have ha : 0 ≤ a := le_max_right _ _
  have hA : 0 ≤ A := by unfold A; linarith [le_max_right x 0]
  have hD : 0 ≤ D := by unfold D; linarith [le_max_right y 0]
  have hG : 0 ≤ G := by unfold G; linarith [le_max_right z 0]
  have eq : A-a = x+3*w := by
    unfold A a
    by_cases e : x ≤ 0
    · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e)]
      ring
    rw [max_eq_left (le_of_not_ge e),max_eq_right (neg_nonpos.mpr (le_of_not_ge e))]
    ring
  have k := μ.mono (fun i => prod_control (u.pos i) (v.pos i) (r.pos i) hA hD hG ha)
  rw [Law.addE,Law.mulE,Law.mulE,Law.addE,Law.addE,eq] at k
  have hl := add_le_add (add_le_add u.normal v.normal) r.normal
  apply le_trans k
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left u.mean (by positivity))
    (mul_le_mul_of_nonneg_left hl (by positivity)))
  calc
    _ ≤ 1537 * exp (x+3*w) * (exp D + 2*a)*(exp G+2*a) := by
      have q : exp D*exp G ≤ (exp D+2*a)*(exp G+2*a) :=
        mul_le_mul (by linarith) (by linarith) (exp_pos _).le (by positivity)
      linarith [mul_le_mul_of_nonneg_left q (exp_pos (x+3*w)).le]
    _ ≤ exp w * exp (x+3*w) * exp (max y 0+4*w+g/16) * exp (max z 0+4*w+g/16) := by
      have e₁ : a ≤ g + max y 0 := max_le (by linarith [r.le,le_max_left y 0])
        (by linarith [le_max_right y 0])
      have e₂ : a ≤ g + max z 0 := max_le (by linarith [v.le,le_max_left z 0])
        (by linarith [le_max_right z 0])
      have q₁ : exp D + 2*a ≤ exp (max y 0+4*w+g/16) :=
        cutoff_le hw hg (le_max_right y 0) e₁
      have q₂ : exp G + 2*a ≤ exp (max z 0+4*w+g/16) :=
        cutoff_le hw hg (le_max_right z 0) e₂
      have q₃ : 1537 ≤ exp w := by linarith [Real.add_one_le_exp w]
      gcongr
    _ ≤ _ := by
      rw [←exp_add,←exp_add,←exp_add,exp_le_exp]
      linarith [negative_gap hb v.le r.le xy xz hg h]

end
end Triad

/-! ## 5. Falling factorial moments of complexes of order at most three -/

namespace Triad
open Real Finset OMA.S_crnt_endotactic_explosion_order_three
noncomputable section

variable {d m : ℕ}

/- Encoding the source by three factors, with unit padding. -/
abbrev Slot (d : ℕ) := Option (Fin d)
def atom : Slot d → State d
  | none => 0
  | some i => Pi.single i 1

def mark (t : V d) : Slot d → ℝ
  | none => 0
  | some i => t i

def countAt (x : State d) : Slot d → ℝ
  | none => 1
  | some i => x i

def fac (x y : State d) : ℝ := ∏ i, ((x i).descFactorial (y i) : ℝ)

lemma cv_add (x y : State d) : cv (x+y) = cv x + cv y := by
  ext i
  simp [cv]
lemma lev_add (t : V d) (x y : State d) : lev t (x+y) = lev t x + lev t y := by
  simp [lev,cv_add,ev,mul_add,sum_add_distrib]
lemma lev_scale (B : ℝ) (t : V d) (x : State d) :
    lev (B • t) x = B*lev t x := ev_smul _ _ _
lemma lev_atom (t : V d) (a : Slot d) : lev t (atom a) = mark t a := by
  cases a <;> simp [lev,atom,ev,cv,mark,Pi.single_apply,apply_ite]

lemma atom_le (a : Slot d) (i : Fin d) : atom a i ≤ 1 := by
  cases a <;> simp [atom,Pi.single_apply]
  split <;> simp

lemma count_pos (x : State d) (a : Slot d) : 0 ≤ countAt x a := by
  cases a <;> simp [countAt]

lemma fac_pos (x y : State d) : 0 ≤ fac x y := prod_nonneg fun _ _ => Nat.cast_nonneg _

lemma split_atom {y : State d} {n : ℕ} (h : ∑ i, y i ≤ n+1) :
    ∃ a : Slot d, ∃ z, y = z + atom a ∧ ∑ i, z i ≤ n := by
  by_cases hz : ∃ i, 0 < y i
  · obtain ⟨i,hi⟩ := hz
    let z := y - atom (some i)
    have e : y = z + atom (some i) := by
      apply (tsub_add_cancel_of_le _).symm
      intro j
      simp [atom,Pi.single_apply]
      split <;> subst_vars <;> omega
    have g : (∑ j, y j) = (∑ j, z j)+1 := by
      conv => lhs; rw [e]
      simp [Pi.add_apply,sum_add_distrib,atom,Pi.single_apply]
    exact ⟨some i,z,e,by omega⟩
  push Not at hz
  have hy : y = 0 := funext fun i => Nat.eq_zero_of_le_zero (hz i)
  exact ⟨none,0,by simp [hy,atom]⟩

lemma ordered_atoms (t : V d) {y : State d} (h : ∑ i, y i ≤ 3) :
    ∃ a b c : Slot d, y = atom a + atom b + atom c ∧
      mark t a ≤ mark t b ∧ mark t a ≤ mark t c := by
  obtain ⟨c,y₁,rfl,h₁⟩ := split_atom (n := 2) h
  obtain ⟨b,y₂,rfl,h₂⟩ := split_atom (n := 1) h₁
  obtain ⟨a,z,rfl,hz⟩ := split_atom (n := 0) h₂
  have e : z = 0 := funext fun i => Nat.eq_zero_of_le_zero
    ((single_le_sum (f := z) (fun j _ => Nat.zero_le _) (mem_univ i)).trans hz)
  rw [e,zero_add]
  rcases le_total (mark t a) (mark t b) with ab|ba
  · rcases le_total (mark t a) (mark t c) with ac|ca
    · exact ⟨a,b,c,rfl,ab,ac⟩
    exact ⟨c,a,b,by ac_rfl,ca,ca.trans ab⟩
  rcases le_total (mark t b) (mark t c) with bc|cb
  · exact ⟨b,a,c,by ac_rfl,ba,bc⟩
  exact ⟨c,a,b,by ac_rfl,cb.trans ba,cb⟩

def remAt (x y : State d) : Slot d → ℝ
  | none => 1
  | some i => (↑(x i - y i : ℕ))

lemma fac_step (x y : State d) (a : Slot d) :
    fac x (y + atom a) = fac x y * remAt x y a := by
  cases a with
  | none => simp [atom,remAt]
  | some i =>
    have e : ∀ j, ((x j).descFactorial ((y + atom (some i)) j) : ℝ) =
        ((x j).descFactorial (y j) : ℝ) * (if j = i then remAt x y (some i) else 1) := by
      intro j
      by_cases h : j = i
      · subst j
        simp [atom,Nat.descFactorial_succ,remAt,mul_comm]
      simp [atom,h]
    unfold fac
    simp only [e,prod_mul_distrib]
    simp

lemma fac_atom (x : State d) (a : Slot d) : fac x (atom a) = countAt x a := by
  have h := fac_step x 0 a
  rw [zero_add] at h
  rw [h]
  cases a <;> simp [fac,countAt,remAt]

lemma rem_le (x y : State d) (a : Slot d) : 0 ≤ remAt x y a ∧ remAt x y a ≤ countAt x a := by
  cases a <;> simp [remAt,countAt]

lemma rem_ge (x y : State d) (a : Slot d) (hy : ∀ i, y i ≤ 2) :
    countAt x a - 2 ≤ remAt x y a := by
  cases a with
  | none => simp [countAt,remAt]
  | some i =>
    simp only [countAt,remAt,sub_le_iff_le_add]
    exact_mod_cast (show x i ≤ x i - y i + 2 from by have := hy i; omega)

lemma fac_at (x : State d) (a b c : Slot d) :
    fac x (atom a + atom b + atom c) =
      countAt x a * remAt x (atom a) b * remAt x (atom a + atom b) c := by
  rw [fac_step,fac_step,fac_atom]

lemma fac_hi (x : State d) (a b c : Slot d) :
    fac x (atom a + atom b + atom c) ≤ countAt x a * countAt x b * countAt x c := by
  rw [fac_at]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rem_le _ _ _).2 (count_pos _ _))
    (rem_le _ _ _).2 (rem_le _ _ _).1 (mul_nonneg (count_pos _ _) (count_pos _ _))

lemma fac_lo (x : State d) (a b c : Slot d) (_hb : 2 ≤ countAt x b) (hc : 2 ≤ countAt x c) :
    countAt x a * (countAt x b - 2) * (countAt x c - 2) ≤
      fac x (atom a + atom b + atom c) := by
  rw [fac_at]
  have u := rem_ge x (atom a) b (fun i => (atom_le a i).trans (by norm_num))
  have v := rem_ge x (atom a+atom b) c (fun i => Nat.add_le_add (atom_le a i) (atom_le b i))
  exact mul_le_mul (mul_le_mul_of_nonneg_left u (count_pos _ _)) v (sub_nonneg.mpr hc)
    (mul_nonneg (count_pos _ _) (rem_le _ _ _).1)

lemma fac_box {x y : State d} (hy : ∑ i, y i ≤ 3) {N : ℝ} (hN : 0 ≤ N)
    (hx : ∀ i, (x i : ℝ) ≤ N) : fac x y ≤ (N+1)^3 := by
  obtain ⟨a,b,c,rfl,_⟩ := ordered_atoms 0 hy
  have e (i : Slot d) : countAt x i ≤ N+1 := by
    cases i with
    | none => simp [countAt,hN]
    | some j => simp only [countAt]; linarith [hx j]
  apply (fac_hi x a b c).trans
  rw [pow_succ,pow_two]
  exact mul_le_mul (mul_le_mul (e a) (e b) (count_pos _ _) (by linarith)) (e c)
    (count_pos _ _) (by positivity)

lemma fac_enable {x y : State d} (h : fac x y ≠ 0) : y ≤ x := by
  intro i
  by_contra! hi
  exact h (prod_eq_zero (mem_univ i) (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]; simp))

variable {ι : Type} [Fintype ι] {μ : Law ι} {X : ι → State d} {t : V d} {b w M : ℝ}

lemma slot_obs (h : Controls μ (cv ∘ X) t b w M) (hb : 0 ≤ b) (a : Slot d) :
    Obs μ b w (mark t a) (fun i => countAt (X i) a) := by
  cases a with
  | none => exact obs_one μ hb (by linarith [h.wide])
  | some i => exact h.obs i

def moment (μ : Law ι) (X : ι → State d) (y : State d) := μ.E (fun i => fac (X i) y)

lemma moment_high (h : Controls μ (cv ∘ X) t b w M) (hb : 0 ≤ b)
    {y : State d} (hy : ∑ i, y i ≤ 3) {g : ℝ} (hg : 0 ≤ g) (hg' : b - lev t y ≤ g) :
    moment μ X y ≤ exp (lev t y+30*w+9*g/10) := by
  obtain ⟨a,c,e,rfl,hac,hae⟩ := ordered_atoms t hy
  simp only [lev_add,lev_atom] at hg' ⊢
  apply le_trans (μ.mono (fun i => fac_hi (X i) a c e))
  exact triple_high (slot_obs h hb a) (slot_obs h hb c) (slot_obs h hb e)
    h.wide hb hac hae hg hg'

lemma moment_low (h : Controls μ (cv ∘ X) t b w M) (hb : 0 ≤ b)
    {y : State d} (hy : ∑ i, y i ≤ 3) (hg : b+10000*w ≤ lev t y) :
    exp (lev t y-12*w) ≤ moment μ X y := by
  obtain ⟨a,c,e,rfl,hac,hae⟩ := ordered_atoms t hy
  simp only [lev_add,lev_atom] at hg ⊢
  exact triple_low (slot_obs h hb a) (slot_obs h hb c) (slot_obs h hb e)
    h.wide hac hae hg (fun i => fac_pos _ _) (fun i => fac_lo (X i) a c e)

end
end Triad

/-! ## 6. Control at an approximate maximum and the generator inequality -/

namespace Triad
open Real Finset OMA.S_crnt_endotactic_explosion_order_three
noncomputable section

variable {d m : ℕ}

/- Moment control at an approximate maximum. -/
variable {ι : Type} [Fintype ι] {μ : Law ι} {X : ι → State d} {t : V d}
  {S : Finset (Test d)} {p q : Test d} {B N M a : ℝ}

def eps (B M N : ℝ) := exp (B*(-N-M))/8

def Near (μ : Law ι) (X : ι → State d) (S : Finset (Test d)) (p : Test d)
    (a e : ℝ) : Prop :=
  ∀ q ∈ S, μ.E (fun r => exp (lev q.t (X r) - lev p.t (X r))) ≤ exp (a*(q.P-p.P)+e)

structure Regime (d : ℕ) (B M N : ℝ) : Prop where
  hm : 1 ≤ M
  hb : 10000 ≤ B
  hd : 100*M*((d:ℝ)+1) ≤ B
  hn : 4*M ≤ N
  hn' : d*N^2 + 2*((d:ℝ)+1) + 1 < exp N

lemma Regime.b (h : Regime d B M N) : 0 ≤ B := by linarith [h.hb]
lemma Regime.n (h : Regime d B M N) : 0 ≤ N := by linarith [h.hm,h.hn]

lemma eps_pos (B M N : ℝ) : 0 < eps B M N := by unfold eps; positivity

lemma Regime.e_small (h : Regime d B M N) : eps B M N ≤ 1 := by
  have q : exp (B*(-N-M)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos h.b (by linarith [h.n,h.hm]))
  unfold eps
  linarith

variable {F : Finset (V d)}

lemma Valid.e_small (v : Valid F 10000 M B N p) (h : Regime d B M N) (i : Fin d) :
    eps B M N ≤ exp (B*(p.t i-p.w))/8 := by
  unfold eps
  exact div_le_div_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (v.box i)).1,v.cap]) h.b))
    (by norm_num)

lemma lev_peak (t : V d) (x : State d) :
    lev t x ≤ peak t * ∑ i, (x i : ℝ) := by
  rw [mul_sum]
  exact sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right (peak_co t i)
    (Nat.cast_nonneg (x i))

lemma Valid.lev_box (v : Valid F 10000 M B N p) (h : Regime d B M N)
    {x : State d} (hx : ∀ i, (x i : ℝ) ≤ N) : lev p.t x ≤ d*N^2 := by
  apply sum_bound
  intro i
  rw [sq]
  exact mul_le_mul (abs_le.mp (v.box i)).2 (hx i) (Nat.cast_nonneg _) h.n

lemma Near.ceiling (h : Regime d B M N) (g : Grid F 10000 M B N S)
    (hp : p ∈ S) (hx : ∀ r i, (X r i : ℝ) ≤ N) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (near : Near μ X S p a (eps B M N)) : peak p.t ≤ N/2 := by
  have v := g.valid p hp
  obtain ⟨q,hq,hz,hc⟩ := g.start
  have l : exp (-(d*N^2)) ≤ exp (a*(q.P-p.P)+eps B M N) := by
    apply le_trans _ (near q hq)
    rw [← μ.constE (exp (-(d*N^2)))]
    apply μ.mono
    intro r
    rw [exp_le_exp,hz,show lev 0 (X r) = 0 by simp [lev,ev]]
    linarith [v.lev_box h (hx r)]
  rw [exp_le_exp] at l
  by_contra! hn
  rcases peak_mem p.t with e|⟨i,e⟩
  · linarith [h.n]
  have t : exp N ≤ p.P := by
    apply le_trans _ (v.steep i)
    rw [exp_le_exp]
    have u : N/4 ≤ p.t i - p.w := by linarith [h.hn,v.cap]
    nlinarith [h.hb,h.n]
  have qP : a*q.P ≤ 2*((d:ℝ)+1) :=
    mul_le_mul ha' hc (by linarith [(g.valid q hq).cost]) (by norm_num)
  have pP := mul_le_mul_of_nonneg_right ha (show 0 ≤ p.P by linarith [v.cost])
  linarith [h.hn',h.e_small]

lemma Rises.gain {i : Fin d} (r : Rises p q i) (x : State d) :
    (x i : ℝ) ≤ lev q.t x - lev p.t x := by
  unfold lev ev
  rw [←sum_sub_distrib]
  apply le_trans _ (single_le_sum (f := fun j => q.t j * cv x j - p.t j * cv x j)
    _ (mem_univ i))
  · have e := mul_le_mul_of_nonneg_right r.1 (Nat.cast_nonneg (α := ℝ) (x i))
    simp only [cv]
    linarith
  exact fun j _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (r.2 j) (Nat.cast_nonneg _))

lemma extra_smul (t : V d) (hB : 0 < B) (i j : Fin d) (u : ℝ) :
    extra (B • t) i j u = extra t i j u := by
  simp [extra,mul_lt_mul_iff_right₀ hB]

lemma Falls.loss_le {i : Fin d} (r : Falls M p q i) (hB : 0 < B)
    (x : State d) : -loss M (B • p.t) i (cv x) ≤ lev q.t x - lev p.t x := by
  have u (j) : p.t j * cv x j - q.t j * cv x j ≤
      M * ((if j = i then cv x j else 0) + extra (B • p.t) i j (cv x j)) := by
    rw [← sub_mul,extra_smul _ hB]
    have pos : 0 ≤ cv x j := Nat.cast_nonneg (x j)
    by_cases h : j = i
    · subst j
      simp only [extra,lt_self_iff_false,if_false,add_zero]
      exact mul_le_mul_of_nonneg_right (by linarith [r.1 i]) pos
    rw [if_neg h,zero_add]
    unfold extra
    split
    · exact mul_le_mul_of_nonneg_right (by linarith [r.1 j]) pos
    next ht =>
      rw [mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (r.2 j h (le_of_not_gt ht))) pos
  have he := sum_le_sum (s := univ) (fun j _ => u j)
  rw [sum_sub_distrib,←mul_sum,sum_add_distrib,sum_ite_eq' _ i,if_pos (mem_univ _)] at he
  unfold loss lev ev
  linarith

lemma Near.upper (h : Regime d B M N) (g : Grid F 10000 M B N S)
    (hp : p ∈ S) (hx : ∀ r i, (X r i : ℝ) ≤ N) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (near : Near μ X S p a (eps B M N)) (i : Fin d) :
    μ.E (fun r => exp ((X r i : ℝ))) ≤ exp (exp (B*p.t i+3*(B*p.w))) := by
  have v := g.valid p hp
  have cap := near.ceiling h g hp hx ha ha'
  obtain ⟨q,hq,r,c⟩ := g.up p hp i (by linarith [h.hn,h.hm,peak_co p.t i])
  apply le_trans (μ.mono (fun x => exp_le_exp.mpr (r.gain (X x))))
  apply le_trans (near q hq)
  rw [exp_le_exp]
  have cp := (mul_le_mul_of_nonneg_left c (show 0 ≤ a by linarith)).trans
    (mul_le_mul_of_nonneg_right ha' (by positivity))
  have e := exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show p.t i-p.w ≤ p.t i+2*p.w by linarith [v.one]) h.b)
  have ew : 5 ≤ exp (B*p.w) := by
    linarith [Real.add_one_le_exp (B*p.w),mul_le_mul_of_nonneg_left v.one h.b,h.hb]
  have k := mul_le_mul_of_nonneg_right ew (exp_pos (B*(p.t i+2*p.w))).le
  rw [←exp_add,show B*p.w+B*(p.t i+2*p.w)=B*p.t i+3*(B*p.w) by ring] at k
  linarith [v.e_small h i,exp_pos (B*(p.t i+2*p.w))]

lemma Near.lower (h : Regime d B M N) (g : Grid F 10000 M B N S)
    (hp : p ∈ S) (hx : ∀ r i, (X r i : ℝ) ≤ N) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (near : Near μ X S p a (eps B M N)) (i : Fin d) (hi : -(B*peak p.t) ≤ B*p.t i) :
    μ.E (fun r => exp (-loss M (B • p.t) i (cv (X r)))) ≤ exp (-(exp (B*p.t i-B*p.w)/4)) := by
  have v := g.valid p hp
  have cap := near.ceiling h g hp hx ha ha'
  have hb : 0 < B := by linarith [h.hb]
  rw [←mul_neg] at hi
  have u := (mul_le_mul_iff_right₀ hb).mp hi
  obtain ⟨q,hq,r,c⟩ := g.down p hp i (by linarith [h.hn,h.hm])
  apply le_trans (μ.mono (fun x => exp_le_exp.mpr (r.loss_le hb (X x))))
  apply le_trans (near q hq)
  rw [exp_le_exp,←mul_sub]
  have cp := mul_le_mul_of_nonneg_right ha (le_trans (by positivity) c)
  linarith [v.e_small h i,exp_pos (B*(p.t i-p.w))]

lemma Near.control {y y' : Fin m → State d} (h : Regime d B M N)
    (g : Grid (forms y y') 10000 M B N S)
    (hp : p ∈ S) (hx : ∀ r i, (X r i : ℝ) ≤ N) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (near : Near μ X S p a (eps B M N)) :
    Controls μ (cv ∘ X) (B • p.t) (B*peak p.t) (B*p.w) M := by
  have v := g.valid p hp
  have w : B ≤ B*p.w := by linarith [mul_le_mul_of_nonneg_left v.one h.b]
  refine ⟨h.hb.trans w,h.hd.trans w,h.hm,fun i => mul_le_mul_of_nonneg_left (peak_co _ i) h.b,
    fun r i => Nat.cast_nonneg _,?_,near.upper h g hp hx ha ha',near.lower h g hp hx ha ha'⟩
  intro i j e
  have hb : 0 < B := by linarith [h.hb]
  simp only [Pi.smul_apply,smul_eq_mul] at e ⊢
  have q := (net_gap v.gap).coord j i ((mul_lt_mul_iff_right₀ hb).mp e)
  linarith [mul_le_mul_of_nonneg_left q h.b]

/- Comparing reactions at the same tilted law. -/
structure Prices (k : Fin m → ℝ) (K B : ℝ) : Prop where
  pos : ∀ r, 0 < k r
  cost : ∀ r, k r ≤ exp B
  ratio : ∀ r s, 2*m*k r ≤ exp B*k s
  big : 20*K ≤ B

lemma prices_exist {k : Fin m → ℝ} (hk : ∀ i, 0 < k i) (K M : ℝ) (d : ℕ) :
    ∃ B : ℝ, 10000 ≤ B ∧ 100*M*((d:ℝ)+1) ≤ B ∧ Prices k K B := by
  obtain ⟨R,_,hr⟩ := rbound univ (fun i => k i)
  obtain ⟨D,_,hd⟩ := rbound univ (fun u : Fin m × Fin m => 2*m*k u.1/k u.2)
  let B := max 10000 (max (100*M*((d:ℝ)+1)) (max (20*K) (max R D)))
  have h : 10000 ≤ B ∧ 100*M*((d:ℝ)+1) ≤ B ∧ 20*K ≤ B ∧ R ≤ B ∧ D ≤ B := by
    simp only [←max_le_iff]; exact le_rfl
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨B,h₁,h₂,hk,fun r => ?_,fun r s => ?_,h₃⟩
  · linarith [hr r (mem_univ _),Real.add_one_le_exp B]
  apply (div_le_iff₀ (hk s)).mp
  exact (hd (r,s) (mem_univ _)).trans (by linarith [Real.add_one_le_exp B])

lemma total_charge (f : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r, f r ≤ c ∨ ∃ s, m*f r ≤ -f s) : ∑ i, f i ≤ m*c := by
  by_cases e : ∀ r, f r ≤ c
  · exact sum_bound e
  push Not at e
  obtain ⟨i,hi⟩ := e
  obtain ⟨r,_,hr⟩ := exists_max_image univ f ⟨i,mem_univ i⟩
  have cr := hi.trans_le (hr _ (mem_univ i))
  obtain ⟨s,hs⟩ := (h r).resolve_left cr.not_ge
  have u : ∀ j, f j ≤ f r + if j = s then f s else 0 := by
    intro j
    split
    · subst j
      linarith
    exact (hr _ (mem_univ _)).trans (by simp)
  have g := sum_le_sum (s := univ) (fun j _ => u j)
  rw [sum_add_distrib] at g
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true] at g
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hc]

def charge (μ : Law ι) (X : ι → State d) (y y' : Fin m → State d)
    (k : Fin m → ℝ) (p : Test d) (r : Fin m) : ℝ :=
  k r * moment μ X (y r) * (exp (ev p.t (inc y y' r)) - 1)

def fee (B M : ℝ) := exp (B*(31*M+1))

variable {k : Fin m → ℝ} {K : ℝ} {y y' : Fin m → State d}

lemma moment_pos (μ : Law ι) (X : ι → State d) (z : State d) : 0 ≤ moment μ X z :=
  μ.nonneg (fun _ => fac_pos _ _)

lemma charge_hi (h : Regime d B M N) (pr : Prices k K B)
    (ctrl : Controls μ (cv ∘ X) (B • p.t) (B*peak p.t) (B*p.w) M)
    (ord : ∀ r, ∑ i, y r i ≤ 3) (r : Fin m) {g : ℝ}
    (hg : 0 ≤ g) (hg' : peak p.t - lev p.t (y r) ≤ g) :
    charge μ X y y' k p r ≤
      k r * exp (B*lev p.t (y r)+30*(B*p.w)+9*(B*g)/10+ev p.t (inc y y' r)) := by
  have q := moment_high ctrl (mul_nonneg h.b (peak_zero _)) (ord r) (mul_nonneg h.b hg)
    (by rw [lev_scale,←mul_sub]; exact mul_le_mul_of_nonneg_left hg' h.b)
  rw [lev_scale] at q
  rw [charge,exp_add _ (ev _ _),←mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left
    (show exp (ev p.t (inc y y' r))-1 ≤ exp (ev p.t (inc y y' r)) by linarith)
    (mul_nonneg (pr.pos r).le (moment_pos μ X _)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q (pr.pos r).le) (exp_pos _).le

lemma charge_lo (h : Regime d B M N) (pr : Prices k K B)
    (ctrl : Controls μ (cv ∘ X) (B • p.t) (B*peak p.t) (B*p.w) M)
    (ord : ∀ r, ∑ i, y r i ≤ 3) (s : Fin m) (gap : NetGap y y' p)
    (one : 1 ≤ p.w) (hs : ev p.t (inc y y' s) < 0) (hg : peak p.t < lev p.t (y s)) :
    k s * exp (B*lev p.t (y s)-12*(B*p.w))/2 ≤ -charge μ X y y' k p s := by
  have q := moment_low ctrl (mul_nonneg h.b (peak_zero _)) (ord s)
    (by rw [lev_scale]; linarith [mul_le_mul_of_nonneg_left (gap.peak s hg) h.b])
  rw [lev_scale] at q
  have c : exp (ev p.t (inc y y' s)) ≤ 1/2 := by
    have e : 2 ≤ exp (-ev p.t (inc y y' s)) := by
      linarith [gap.neg s hs,Real.add_one_le_exp (-ev p.t (inc y y' s))]
    have f := mul_le_mul_of_nonneg_left e (exp_pos (ev p.t (inc y y' s))).le
    rw [←exp_add,add_neg_cancel,exp_zero] at f
    linarith
  have z := mul_le_mul_of_nonneg_left q (pr.pos s).le
  unfold charge
  linarith [mul_le_mul_of_nonneg_left c (mul_nonneg (pr.pos s).le (moment_pos μ X (y s)))]

lemma peak_cost (v : Valid F 10000 M B N p) (hb : 0 ≤ B) :
    exp (B*(peak p.t-M)) ≤ p.P := by
  rcases peak_mem p.t with h|⟨i,h⟩
  · apply le_trans _ v.cost
    rw [h,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hb (by linarith [v.one,v.cap])
  rw [←h]
  exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith [v.cap]) hb)) (v.steep i)

lemma big_charge (h : Regime d B M N) (pr : Prices k K B)
    (ctrl : Controls μ (cv ∘ X) (B • p.t) (B*peak p.t) (B*p.w) M)
    (ord : ∀ r, ∑ i, y r i ≤ 3) (r s : Fin m) (gap : NetGap y y' p)
    (one : 1 ≤ p.w) (hs : ev p.t (inc y y' s) < 0) (hg : peak p.t < lev p.t (y s))
    (hh : lev p.t (y r) < lev p.t (y s))
    (hd : ev p.t (inc y y' r) ≤ K*(lev p.t (y s) - lev p.t (y r))) :
    m*charge μ X y y' k p r ≤ -charge μ X y y' k p s := by
  let g := lev p.t (y s) - lev p.t (y r)
  have hg' : 0 ≤ g := sub_nonneg.mpr hh.le
  let U := B*lev p.t (y r)+30*(B*p.w)+9*(B*g)/10+ev p.t (inc y y' r)
  have u : charge μ X y y' k p r ≤ k r * exp U :=
    charge_hi h pr ctrl ord r hg' (by unfold g; linarith)
  apply le_trans (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _))
  apply le_trans _ (charge_lo h pr ctrl ord s gap one hs hg)
  have bound : B + U ≤ B*lev p.t (y s)-12*(B*p.w) := by
    have l := mul_le_mul_of_nonneg_right pr.big hg'
    have l' := mul_le_mul_of_nonneg_left (gap.higher r s hh) h.b
    unfold U g at *
    linarith [mul_le_mul_of_nonneg_left one h.b,h.b]
  have e := mul_le_mul_of_nonneg_left (exp_le_exp.mpr bound) (pr.pos s).le
  rw [exp_add B] at e
  linarith [mul_le_mul_of_nonneg_right (pr.ratio r s) (exp_pos U).le]

lemma small_charge (h : Regime d B M N) (pr : Prices k K B)
    (ctrl : Controls μ (cv ∘ X) (B • p.t) (B*peak p.t) (B*p.w) M)
    (ord : ∀ r, ∑ i, y r i ≤ 3) (r s : Fin m)
    (v : Valid F 10000 M B N p) (hk : 1 ≤ K) (hg : lev p.t (y s) ≤ peak p.t)
    (hh : lev p.t (y r) < lev p.t (y s))
    (hd : ev p.t (inc y y' r) ≤ K*(lev p.t (y s) - lev p.t (y r))) :
    charge μ X y y' k p r ≤ fee B M * p.P := by
  let g := peak p.t - lev p.t (y r)
  have hg' : 0 ≤ g := sub_nonneg.mpr (hh.le.trans hg)
  apply le_trans (charge_hi h pr ctrl ord r hg' le_rfl)
  apply le_trans (mul_le_mul_of_nonneg_right (pr.cost r) (exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (peak_cost v h.b) (show 0 ≤ fee B M from
    (exp_pos _).le))
  unfold fee
  rw [←exp_add,←exp_add,exp_le_exp]
  have l := mul_le_mul_of_nonneg_right pr.big hg'
  have l' := mul_le_mul_of_nonneg_left hg (show 0 ≤ K by linarith)
  unfold g at *
  linarith [mul_le_mul_of_nonneg_left v.cap h.b,mul_nonneg h.b hg']

lemma generator_bound (h : Regime d B M N) (pr : Prices k K B) (hk : 1 ≤ K)
    (ord : ∀ r, ∑ i, y r i ≤ 3) (dom : Dominates y y' K)
    (g : Grid (forms y y') 10000 M B N S)
    (hp : p ∈ S) (hx : ∀ r i, (X r i : ℝ) ≤ N) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (near : Near μ X S p a (eps B M N)) :
    (∑ r, charge μ X y y' k p r) ≤ m*fee B M * p.P := by
  have v := g.valid p hp
  have gap := net_gap v.gap
  have ctrl := near.control h g hp hx ha ha'
  have hc : 0 ≤ fee B M*p.P :=
    mul_nonneg (exp_pos _).le (by linarith [v.cost])
  rw [mul_assoc]
  apply total_charge _ hc
  intro r
  by_cases hr : 0 < ev p.t (inc y y' r)
  · obtain ⟨s,hs,hh,hd⟩ := dom r p.t hr
    rcases lt_or_ge (peak p.t) (lev p.t (y s)) with hg|hg
    · exact .inr ⟨s,big_charge h pr ctrl ord r s gap v.one hs hg hh hd⟩
    exact .inl (small_charge h pr ctrl ord r s v hk hg hh hd)
  exact .inl (le_trans (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (pr.pos r).le (moment_pos μ X (y r)))
    (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (le_of_not_gt hr)))) hc)

end
end Triad

/-! ## 7. Finite evolution, the boundary estimate and non-explosion -/

namespace Triad
open Real Finset OMA.S_crnt_endotactic_explosion_order_three
noncomputable section

variable {d m : ℕ}

/- Finite boxes. Measures are not assumed normalized. -/
def boxCap (d n : ℕ) : State d := fun _ => n
abbrev Box (d n : ℕ) := ↥(Set.Iic (boxCap d n))

variable {n : ℕ} {ι : Type} [Fintype ι]

def mass (q f : ι → ℝ) := ∑ i, q i * f i

lemma mass_mono {q f g : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (h : ∀ i, f i ≤ g i) :
    mass q f ≤ mass q g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hq i)

lemma mass_const (q : ι → ℝ) (c : ℝ) : mass q (fun _ => c) = (∑ i, q i)*c := by
  simp [mass,sum_mul]
lemma mass_add (q f g : ι → ℝ) :
    mass q (fun i => f i+g i) = mass q f + mass q g := by
  simp [mass,mul_add,sum_add_distrib]
lemma mass_sub (q f g : ι → ℝ) :
    mass q (fun i => f i-g i) = mass q f - mass q g := by
  simp [mass,mul_sub,sum_sub_distrib]
lemma mass_mul (q : ι → ℝ) (a : ℝ) (f : ι → ℝ) :
    mass q (fun i => a*f i) = a*mass q f := by simp [mass,mul_sum,mul_left_comm]
lemma mass_sum {κ : Type} [Fintype κ] (q : ι → ℝ) (f : ι → κ → ℝ) :
    mass q (fun i => ∑ j, f i j) = ∑ j, mass q (fun i => f i j) := by
  simp only [mass,mul_sum]
  exact sum_comm

def wtTest (X : ι → State d) (p : Test d) (i : ι) := exp (lev p.t (X i))

variable {q : ι → ℝ} {X : ι → State d} {p : Test d}

def tilt (hq : ∀ i, 0 ≤ q i) (hz : 0 < mass q (wtTest X p)) : Law ι where
  wt i := q i * wtTest X p i / mass q (wtTest X p)
  pos i := div_nonneg (mul_nonneg (hq i) (exp_pos _).le) hz.le
  total := by rw [←sum_div]; exact div_self hz.ne'

lemma tilt_mass (hq : ∀ i, 0 ≤ q i) (hz : 0 < mass q (wtTest X p)) (f : ι → ℝ) :
    mass q (wtTest X p) * (tilt hq hz).E f = mass q (fun i => wtTest X p i * f i) := by
  unfold Law.E
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [tilt]
  field_simp

def Envelope (q : ι → ℝ) (X : ι → State d) (S : Finset (Test d)) (W a : ℝ) : Prop :=
  ∀ p ∈ S, mass q (wtTest X p) ≤ exp (W+a*p.P)

lemma comparison {W a e : ℝ} {S : Finset (Test d)}
    (hq : ∀ i, 0 ≤ q i) (hz : 0 < mass q (wtTest X p)) (he : Envelope q X S W a)
    (hnear : exp (W+a*p.P) ≤ exp e*mass q (wtTest X p)) :
    Near (tilt hq hz) X S p a e := by
  intro s hs
  apply le_of_mul_le_mul_left _ hz
  rw [tilt_mass]
  have t : (fun i => wtTest X p i * exp (lev s.t (X i) - lev p.t (X i))) = wtTest X s := by
    funext i
    unfold wtTest
    rw [←exp_add,add_sub_cancel]
  rw [t]
  apply le_trans (he _ hs)
  calc
    _ = exp (a*(s.P-p.P))*exp (W+a*p.P) := by rw [←exp_add]; congr 1; ring
    _ ≤ exp (a*(s.P-p.P))*(exp e*mass q (wtTest X p)) :=
      mul_le_mul_of_nonneg_left hnear (exp_pos _).le
    _ = _ := by rw [exp_add]; ring

def jump (x y z : State d) : State d := x-y+z

lemma lev_jump {x u v : State d} (h : u ≤ x) (t : V d) :
    lev t (jump x u v) = lev t x + ev t (cv v-cv u) := by
  unfold lev ev
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [cv,jump,Pi.add_apply,Pi.sub_apply,Nat.cast_add,Nat.cast_sub (h i)]
  ring

lemma prop_rate (y : Fin m → State d) (k : Fin m → ℝ) (r : Fin m) (x : State d) :
    propensity y k r x = k r * fac x (y r) := rfl

lemma total_increments {y y' : Fin m → State d} {k : Fin m → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hz : 0 < mass q (wtTest X p)) :
    mass q (fun i => generator y y' k (fun x => exp (lev p.t x)) (X i)) =
      mass q (wtTest X p) * ∑ r, charge (tilt hq hz) X y y' k p r := by
  unfold generator
  rw [mass_sum,mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [charge,moment]
  have aux := tilt_mass hq hz (fun i => fac (X i) (y r))
  rw [show mass q (wtTest X p) *
      (k r * (tilt hq hz).E (fun i => fac (X i) (y r)) * (exp (ev p.t (inc y y' r)) - 1)) =
      k r * (exp (ev p.t (inc y y' r)) - 1) *
      (mass q (wtTest X p) * (tilt hq hz).E (fun i => fac (X i) (y r))) by ring,
      aux,←mass_mul]
  congr 1
  funext i
  rw [prop_rate]
  by_cases hf : fac (X i) (y r) = 0
  · simp [hf]
  have e := lev_jump (v := y' r) (fac_enable hf) p.t
  unfold jump at e
  rw [e,exp_add]
  unfold wtTest inc
  ring

lemma rate_pos {y : Fin m → State d} {k : Fin m → ℝ}
    (hk : ∀ r, 0 < k r) (r : Fin m) (x : State d) : 0 ≤ propensity y k r x :=
  mul_nonneg (hk r).le (fac_pos _ _)

def state (i : Box d n) : State d := i.val

lemma in_box (i : Box d n) (j : Fin d) : (state i j : ℝ) ≤ (n:ℝ) :=
  Nat.cast_le.mpr (show i.val j ≤ n from i.property j)

def kill (f : Box d n → ℝ) (x : State d) : ℝ := by
  classical
  exact if h : x ≤ boxCap d n then f ⟨x,h⟩ else 0

@[simp] lemma kill_at (f : Box d n → ℝ) (i : Box d n) :
    kill f (state i) = f i := by
  rw [kill,dif_pos (show state i ≤ boxCap d n from i.property)]
  rfl

def Lbox (y y' : Fin m → State d) (k : Fin m → ℝ) (f : Box d n → ℝ) (i : Box d n) :=
  generator y y' k (kill f) (state i)

def step (y y' : Fin m → State d) (k : Fin m → ℝ) (δ : ℝ)
    (f : Box d n → ℝ) (i : Box d n) := f i + δ * Lbox y y' k f i

variable {y y' : Fin m → State d} {k : Fin m → ℝ} {δ : ℝ}

lemma Lbox_formula (y y' : Fin m → State d) (k : Fin m → ℝ)
    (f : Box d n → ℝ) (i : Box d n) :
    Lbox y y' k f i =
      ∑ r, propensity y k r (state i)*(kill f (jump (state i) (y r) (y' r)) - f i) := by
  simp only [jump,Lbox,generator,kill_at]

lemma Lbox_upper (hk : ∀ r, 0 < k r) (g : State d → ℝ) (hg : ∀ i, 0 ≤ g i)
    (i : Box d n) :
    Lbox y y' k (fun j => g (state j)) i ≤ generator y y' k g (state i) := by
  rw [Lbox_formula,generator]
  apply sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (rate_pos hk _ _)
  apply sub_le_sub_right
  unfold kill jump
  split
  · exact le_rfl
  exact hg _

lemma step_positive (hk : ∀ r, 0 < k r) (hδ : 0 ≤ δ)
    (f : Box d n → ℝ) (hf : ∀ i, 0 ≤ f i) (i : Box d n)
    (hs : δ * (∑ r, propensity y k r (state i)) ≤ 1) :
    0 ≤ step y y' k δ f i := by
  rw [step,Lbox_formula]
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  have h : 0 ≤ ∑ r, propensity y k r (state i)*kill f (jump (state i) (y r) (y' r)) :=
    sum_nonneg fun j _ => mul_nonneg (rate_pos hk _ _) (by unfold kill; split; exact hf _; rfl)
  linarith [mul_nonneg hδ h,mul_le_mul_of_nonneg_right hs (hf i)]

lemma step_one (hk : ∀ r, 0 < k r) (hδ : 0 ≤ δ) (i : Box d n) :
    step y y' k δ (fun _ => 1) i ≤ 1 := by
  have e : generator y y' k (fun _ => 1) (state i) = 0 := by simp [generator]
  have g := (Lbox_upper hk (y := y) (y' := y') (fun _ => 1) (by simp) i).trans_eq e
  unfold step
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hδ g)

def unitPoint (i j : Box d n) : ℝ := if i = j then 1 else 0

lemma units (f : Box d n → ℝ) (i : Box d n) : (∑ j, unitPoint j i*f j) = f i := by
  simp [unitPoint,ite_mul]

lemma units_kill (f : Box d n → ℝ) (x : State d) :
    (∑ j, kill (unitPoint j) x * f j) = kill f x := by
  by_cases h : x ≤ boxCap d n
  · simp only [kill,dif_pos h,units]
  simp [kill,h]

lemma step_units (y y' : Fin m → State d) (k : Fin m → ℝ) (δ : ℝ)
    (i : Box d n) (f : Box d n → ℝ) :
    (∑ j, step y y' k δ (unitPoint j) i*f j) = step y y' k δ f i := by
  simp only [step,Lbox_formula,add_mul,mul_assoc,sum_add_distrib,units,← mul_sum]
  congr 2
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [mul_assoc,sub_mul,←mul_sum,sum_sub_distrib,units_kill,units]

def advance (y y' : Fin m → State d) (k : Fin m → ℝ) (δ : ℝ)
    (ρ : Box d n → ℝ) (j : Box d n) : ℝ := mass ρ (step y y' k δ (unitPoint j))

lemma advance_mass (y y' : Fin m → State d) (k : Fin m → ℝ) (δ : ℝ)
    (ρ f : Box d n → ℝ) :
    mass (advance y y' k δ ρ) f = mass ρ (step y y' k δ f) := by
  simp only [advance,mass,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [←mul_sum,step_units]

lemma advance_eq (y y' : Fin m → State d) (k : Fin m → ℝ) (δ : ℝ)
    (ρ f : Box d n → ℝ) :
    mass (advance y y' k δ ρ) f = mass ρ f + δ * mass ρ (Lbox y y' k f) := by
  rw [advance_mass]
  unfold step
  rw [mass_add,mass_mul]

def Subprob (ρ : ι → ℝ) : Prop := (∀ i, 0 ≤ ρ i) ∧ ∑ i, ρ i ≤ 1

lemma advance_subprob {ρ : Box d n → ℝ} (hq : Subprob ρ)
    (hk : ∀ r, 0 < k r) (hδ : 0 ≤ δ)
    (hs : ∀ i : Box d n, δ * (∑ r, propensity y k r (state i)) ≤ 1) :
    Subprob (advance y y' k δ ρ) := by
  constructor
  · intro j
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hq.1 i)
    exact step_positive hk hδ _ (by intro i; unfold unitPoint; split <;> norm_num) i (hs i)
  have h := mass_mono hq.1 (fun i => step_one (y := y) (y' := y') hk hδ i)
  rw [←advance_mass,mass_const,mass_const,mul_one,mul_one] at h
  exact h.trans hq.2

structure Tiny (y y' : Fin m → State d) (k : Fin m → ℝ) (S : Finset (Test d))
    (n : ℕ) (e δ : ℝ) : Prop where
  pos : 0 < δ
  rates : ∀ i : Box d n, δ*(∑ r, propensity y k r (state i)) ≤ 1
  growth : ∀ p ∈ S, ∀ i : Box d n,
    step y y' k δ (wtTest state p) i ≤ exp e * wtTest state p i

lemma tiny_exists (y y' : Fin m → State d) (k : Fin m → ℝ) (S : Finset (Test d))
    (n : ℕ) {e C : ℝ} (he : 0 < e) (hc : 1 ≤ C) :
    ∃ l : ℕ, ∃ δ : ℝ, Tiny y y' k S n e δ ∧ (l:ℝ)*δ*C = 1 := by
  obtain ⟨R,_,hr⟩ := rbound univ (fun i : Box d n => ∑ r, propensity y k r (state i))
  let cost := fun v : Test d × Box d n =>
    Lbox y y' k (wtTest state v.1) v.2 / (e * wtTest state v.1 v.2)
  obtain ⟨D,_,hd⟩ := rbound (S ×ˢ univ) cost
  obtain ⟨l,hl⟩ := exists_nat_gt (max R (max D 1))
  rw [max_lt_iff,max_lt_iff] at hl
  have cl : (l:ℝ) ≤ l*C := by nlinarith [hl.2.2]
  have g : 0 < (l:ℝ)*C := by linarith [hl.2.2]
  let δ := ((l:ℝ)*C)⁻¹
  have hδ : 0 < δ := inv_pos.mpr g
  refine ⟨l,δ,⟨hδ,?_,?_⟩,?_⟩
  · intro i
    exact (inv_mul_le_iff₀ g).mpr (by rw [mul_one]; linarith [hr i (mem_univ _),hl.1])
  · intro p hp i
    have u : 0 < wtTest state p i := exp_pos _
    have f : cost (p,i) ≤ (l:ℝ)*C :=
      le_trans (hd (p,i) (mem_product.mpr ⟨hp,mem_univ _⟩)) (hl.2.1.le.trans cl)
    have v : δ*Lbox y y' k (wtTest state p) i ≤ e * wtTest state p i :=
      (inv_mul_le_iff₀ g).mpr ((div_le_iff₀ (mul_pos he u)).mp f)
    unfold step
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp e) u.le]
  unfold δ
  have h := mul_inv_cancel₀ g.ne'
  linarith

def speed (m : ℕ) (B M : ℝ) := 1 + m*fee B M

lemma speed_one (m : ℕ) (B M : ℝ) : 1 ≤ speed m B M := by
  unfold speed fee
  exact le_add_of_nonneg_right (by positivity)

variable {S : Finset (Test d)} {B M K W a : ℝ} {ρ : Box d n → ℝ}

lemma near_generator (h : Regime d B M n) (pr : Prices k K B) (hk : 1 ≤ K)
    (ord : ∀ r, ∑ i, y r i ≤ 3) (dom : Dominates y y' K)
    (g : Grid (forms y y') 10000 M B n S) (hp : p ∈ S) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hq : Subprob ρ) (hz : 0 < mass ρ (wtTest state p))
    (near : Near (tilt hq.1 hz) state S p a (eps B M n)) :
    mass ρ (Lbox y y' k (wtTest state p)) ≤ speed m B M * p.P * mass ρ (wtTest state p) := by
  have b := generator_bound h pr hk ord dom g hp in_box ha ha' near
  apply le_trans (mass_mono hq.1
    (fun i => Lbox_upper (y := y) (y' := y') pr.pos (fun x => exp (lev p.t x))
      (fun x => (exp_pos _).le) i))
  rw [total_increments hq.1 hz, mul_comm _ (mass ρ _)]
  apply mul_le_mul_of_nonneg_left _ hz.le
  apply b.trans
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
    (by linarith [(g.valid p hp).cost])

lemma advance_envelope (h : Regime d B M n) (pr : Prices k K B) (hk : 1 ≤ K)
    (ord : ∀ r, ∑ i, y r i ≤ 3) (dom : Dominates y y' K)
    (g : Grid (forms y y') 10000 M B n S) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hq : Subprob ρ) (ht : Tiny y y' k S n (eps B M n) δ) (he : Envelope ρ state S W a) :
    Envelope (advance y y' k δ ρ) state S W (a+δ*speed m B M) := by
  intro p hp
  have hc : 0 ≤ p.P := by linarith [(g.valid p hp).cost]
  have hs : 0 ≤ speed m B M := by linarith [speed_one m B M]
  have hδ := ht.pos
  by_cases hn : exp (W+a*p.P) ≤ exp (eps B M n)*mass ρ (wtTest state p)
  · have hz := pos_of_mul_pos_right ((exp_pos _).trans_le hn) (exp_pos _).le
    have near := comparison hq.1 hz he hn
    have l := near_generator h pr hk ord dom g hp ha ha' hq hz near
    rw [advance_eq]
    calc
      _ ≤ (δ * speed m B M * p.P + 1)*mass ρ (wtTest state p) := by
        linarith [mul_le_mul_of_nonneg_left l hδ.le]
      _ ≤ exp (δ*speed m B M*p.P)*exp (W+a*p.P) :=
        mul_le_mul (Real.add_one_le_exp _) (he _ hp) hz.le (exp_pos _).le
      _ = _ := by rw [←exp_add]; congr 1; ring
  rw [advance_mass]
  apply le_trans (mass_mono hq.1 (ht.growth p hp))
  rw [mass_mul]
  apply le_trans (le_of_not_ge hn)
  rw [exp_le_exp]
  linarith [mul_nonneg (mul_nonneg hδ.le hs) hc]

def size (x : State d) : ℝ := ∑ i, (x i : ℝ)
def initial (M : ℝ) (x : State d) := 2*M*size x + (size x)^2

lemma init_cost {F : Finset (V d)} (h : Regime d B M n) (v : Valid F 10000 M B n p)
    (x : State d) : lev p.t x ≤ initial M x + p.P := by
  have hx : 0 ≤ size x := sum_nonneg fun _ _ => Nat.cast_nonneg _
  apply (lev_peak p.t x).trans
  change peak p.t * size x ≤ _
  unfold initial
  by_cases e : peak p.t ≤ 2*M
  · linarith [mul_le_mul_of_nonneg_right e hx,sq_nonneg (size x),v.cost]
  have h₁ : 2*peak p.t ≤ B*(peak p.t-M) := by nlinarith [h.hb,h.hm]
  have h₂ := peak_cost v h.b
  have ht : peak p.t ≤ exp (peak p.t) := by linarith [Real.add_one_le_exp (peak p.t)]
  have hq := mul_le_mul ht ht (peak_zero p.t) (exp_pos _).le
  rw [←exp_add,←two_mul] at hq
  have h₃ := hq.trans ((exp_le_exp.mpr h₁).trans h₂)
  nlinarith [sq_nonneg (peak p.t - size x),mul_nonneg (show 0 ≤ M by linarith [h.hm]) hx]

lemma unit_mass (x : Box d n) (f : Box d n → ℝ) : mass (unitPoint x) f = f x := by
  simp [mass,unitPoint,ite_mul]

lemma unit_subprob (x : Box d n) : Subprob (unitPoint x) := by
  refine ⟨fun i => ?_,?_⟩
  · unfold unitPoint
    split <;> norm_num
  simp [unitPoint]

lemma initial_envelope {F : Finset (V d)} (h : Regime d B M n)
    (g : Grid F 10000 M B n S) (x : Box d n) :
    Envelope (unitPoint x) state S (initial M (state x)) 1 := by
  intro p hp
  rw [unit_mass,wtTest,one_mul,exp_le_exp]
  exact init_cost h (g.valid p hp) _

/- A single-coordinate exponential tail suffices for the boundary. -/
def tailCost (d : ℕ) (B M W : ℝ) := exp (W + 2*((d:ℝ)+1+2*exp (B*(2*M))))
def tailSum (x : State d) : ℝ := ∑ i, exp (x i : ℝ)

lemma one_tail {F : Finset (V d)} (h : Regime d B M n) (g : Grid F 10000 M B n S)
    (ha : a ≤ 2) (hq : Subprob ρ) (he : Envelope ρ state S W a) (i : Fin d) :
    mass ρ (fun j => exp (state j i : ℝ)) ≤ tailCost d B M W := by
  obtain ⟨p,hp,z,c⟩ := g.start
  obtain ⟨t,ht,r,u⟩ := g.up p hp i (by rw [z]; simp; linarith [h.hn,h.hm])
  have l : ∀ j : Box d n, exp (state j i : ℝ) ≤ wtTest state t j := by
    intro j
    have f := r.gain (state j)
    simp only [z,show lev 0 (state j) = 0 by simp [lev,ev],sub_zero] at f
    exact exp_le_exp.mpr f
  apply (mass_mono hq.1 l).trans
  apply (he t ht).trans
  unfold tailCost
  rw [exp_le_exp]
  have u₁ : exp (B*(p.t i+2*p.w)) ≤ exp (B*(2*M)) := by
    rw [z,Pi.zero_apply,exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith [(g.valid p hp).cap]) h.b
  linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ t.P by linarith [(g.valid t ht).cost])]

lemma total_tail {F : Finset (V d)} (h : Regime d B M n) (g : Grid F 10000 M B n S)
    (ha : a ≤ 2) (hq : Subprob ρ) (he : Envelope ρ state S W a) :
    mass ρ (fun j => tailSum (state j)) ≤ d*tailCost d B M W := by
  unfold tailSum
  rw [mass_sum]
  exact sum_bound (one_tail h g ha hq he)

lemma tail_pos (x : State d) : 0 ≤ tailSum x := sum_nonneg fun _ _ => (exp_pos _).le

lemma trunc_error {u : State d → ℝ} (hu : ∀ x, u x ≤ 1) {x v w : State d}
    {R : ℝ} (hr : ∀ i, (w i : ℝ) ≤ R) (n : ℕ) :
    exp (n : ℝ)*(u (jump x v w) - kill (fun i : Box d n => u (state i)) (jump x v w)) ≤
      exp R * tailSum x := by
  unfold kill
  split
  · change exp (n:ℝ)*(u (jump x v w) - u (jump x v w)) ≤ _
    rw [sub_self,mul_zero]
    exact mul_nonneg (exp_pos _).le (tail_pos _)
  next h =>
    have e : ∃ i, n < x i - v i + w i := by
      by_contra! h'
      exact h (fun i => h' i)
    obtain ⟨i,hi⟩ := e
    have hi' : (n:ℝ) ≤ (x i : ℝ) + (w i : ℝ) := by
      exact_mod_cast (show n ≤ x i+w i by omega)
    rw [sub_zero]
    apply le_trans (mul_le_of_le_one_right (exp_pos _).le (hu _))
    have q : exp (x i : ℝ) ≤ tailSum x :=
      single_le_sum (f := fun j => exp (x j : ℝ)) (fun _ _ => (exp_pos _).le) (mem_univ _)
    apply le_trans _ (mul_le_mul_of_nonneg_left q (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    linarith [hr i]

def boundary (m : ℕ) (B R N : ℝ) := (m:ℝ)*(exp B*(N+1)^3*exp R)

variable {u : State d → ℝ} {R η : ℝ}

lemma Lbox_error (pr : Prices k K B) (ord : ∀ r, ∑ i, y r i ≤ 3)
    (hr : ∀ r i, (y' r i : ℝ) ≤ R) (hu : ∀ x, u x ≤ 1)
    (harm : ∀ x, generator y y' k u x = u x) (j : Box d n) :
    exp (n:ℝ)*(u (state j) - Lbox y y' k (fun i => u (state i)) j) ≤
      boundary m B R n * tailSum (state j) := by
  rw [←harm (state j),generator,Lbox_formula,←sum_sub_distrib,mul_sum,boundary,mul_assoc]
  apply sum_bound
  intro r
  have hu' := trunc_error (x := state j) (v := y r) hu (hr r) n
  have hrate := rate_pos (y := y) pr.pos r (state j)
  have hr' : propensity y k r (state j) ≤ exp B*((n:ℝ)+1)^3 :=
    mul_le_mul (pr.cost r) (fac_box (ord r) (Nat.cast_nonneg _) (in_box j))
      (fac_pos _ _) (exp_pos _).le
  rw [← mul_sub,sub_sub_sub_cancel_right]
  unfold jump at *
  linarith only [mul_le_mul_of_nonneg_left hu' hrate,
    mul_le_mul_of_nonneg_right hr' (mul_nonneg (exp_pos R).le (tail_pos (state j)))]

def Enough (d m n : ℕ) (B R M W η : ℝ) :=
  boundary m B R n * (d*tailCost d B M W) ≤ exp (n:ℝ)*η

lemma mass_error (h : Regime d B M n) (pr : Prices k K B)
    (ord : ∀ r, ∑ i, y r i ≤ 3) (hr : ∀ r i, (y' r i : ℝ) ≤ R)
    (hu : ∀ x, u x ≤ 1) (harm : ∀ x, generator y y' k u x = u x)
    (g : Grid (forms y y') 10000 M B n S) (ha : a ≤ 2) (hq : Subprob ρ)
    (he : Envelope ρ state S W a) (hn : Enough d m n B R M W η) :
    mass ρ (fun i => u (state i)) - mass ρ (Lbox y y' k (fun i => u (state i))) ≤ η := by
  have e := mass_mono hq.1 (Lbox_error (n := n) pr ord hr hu harm)
  rw [mass_mul,mass_sub,mass_mul] at e
  apply le_of_mul_le_mul_left _ (exp_pos (n:ℝ))
  have q := total_tail h g ha hq he
  exact e.trans ((mul_le_mul_of_nonneg_left q (by unfold boundary; positivity)).trans hn)

/- Choosing the box after the initial point and desired error are known. -/
lemma cubic_exp {x c : ℝ} (hx : 0 ≤ x) (hc : 256*c < x) :
    c*(x+1)^3 < exp x := by
  have a : (x+1)/4 ≤ exp (x/4) := by linarith [Real.add_one_le_exp (x/4)]
  calc
    _ < (x/256)*(x+1)^3 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ ≤ ((x+1)/4)^4 := by
      have q := pow_nonneg (show 0 ≤ x+1 by linarith) 3
      linarith
    _ ≤ exp (x/4)^4 := pow_le_pow_left₀ (by positivity) a _
    _ = _ := by rw [←Real.exp_nat_mul]; norm_num; ring

lemma wide_box (d m : ℕ) (M B R W η : ℝ) (hm : 1 ≤ M) (hb : 10000 ≤ B)
    (hd : 100*M*((d:ℝ)+1) ≤ B) (hη : 0 < η) (x : State d) :
    ∃ n : ℕ, Regime d B M n ∧ Enough d m n B R M W η ∧ x ≤ boxCap d n := by
  let C := (m:ℝ)*(exp B*exp R)*(d*tailCost d B M W)
  obtain ⟨n,hn⟩ := exists_nat_gt
    (max (4*M) (max (size x) (max (256*(3*(d:ℝ)+4)) (256*(C/η)))))
  simp only [max_lt_iff] at hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hn
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  refine ⟨n,⟨hm,hb,hd,h₁.le,?_⟩,?_,?_⟩
  · apply lt_of_le_of_lt _ (cubic_exp hn h₃)
    have a : (n:ℝ)^2 ≤ ((n:ℝ)+1)^3 := by nlinarith [pow_nonneg hn 3]
    have f : 1 ≤ ((n:ℝ)+1)^3 := one_le_pow₀ (by linarith)
    linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) d)]
  · have q := mul_le_mul_of_nonneg_right (cubic_exp hn h₄).le hη.le
    unfold Enough boundary
    apply le_trans _ q
    apply le_of_eq
    unfold C
    field_simp
  intro i
  have hi : (x i : ℝ) ≤ size x := single_le_sum (f := fun j => (x j : ℝ))
    (fun j _ => Nat.cast_nonneg _) (mem_univ i)
  exact Nat.cast_le.mp (hi.trans h₂.le)

lemma march (h : Regime d B M n) (pr : Prices k K B) (hk : 1 ≤ K)
    (ord : ∀ r, ∑ i, y r i ≤ 3) (dom : Dominates y y' K)
    (g : Grid (forms y y') 10000 M B n S) (hr : ∀ r i, (y' r i : ℝ) ≤ R)
    (hu : ∀ x, u x ≤ 1) (harm : ∀ x, generator y y' k u x = u x)
    (x : Box d n) (hx : η ≤ u (state x))
    (hn : Enough d m n B R M (initial M (state x)) η)
    (ht : Tiny y y' k S n (eps B M n) δ) (j : ℕ) (hj : j*δ*speed m B M ≤ 1) :
    ∃ ρ : Box d n → ℝ, Subprob ρ ∧
      Envelope ρ state S (initial M (state x)) (1+j*δ*speed m B M) ∧
      u (state x) + j*δ*(u (state x) - η) ≤ mass ρ (fun i => u (state i)) := by
  induction j with
  | zero =>
    refine ⟨_,unit_subprob x,?_,?_⟩
    · simpa using initial_envelope h g x
    simp [unit_mass]
  | succ j ih =>
    have hδ := ht.pos
    have hs : 0 ≤ speed m B M := by linarith [speed_one m B M]
    push_cast at hj ⊢
    have prev : j*δ*speed m B M ≤ 1 := by linarith [mul_nonneg hδ.le hs]
    obtain ⟨ρ,hq,he,hm⟩ := ih prev
    have ha : 1 ≤ 1+j*δ*speed m B M := le_add_of_nonneg_right (by positivity)
    have ha' : 1+j*δ*speed m B M ≤ 2 := by linarith
    refine ⟨_,advance_subprob (y' := y') hq pr.pos hδ.le ht.rates,?_,?_⟩
    · rw [show 1+((j:ℝ)+1)*δ*speed m B M =
        (1+j*δ*speed m B M)+δ*speed m B M by ring]
      exact advance_envelope h pr hk ord dom g ha ha' hq ht he
    rw [advance_eq]
    have e := mass_error h pr ord hr hu harm g ha' hq he hn
    have h₁ : u (state x) ≤ mass ρ (fun i => u (state i)) :=
      le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hx))) hm
    have h₂ : u (state x) - η ≤ mass ρ (Lbox y y' k (fun i => u (state i))) := by
      linarith
    linarith [mul_le_mul_of_nonneg_left h₂ hδ.le]

lemma close_to_top (hu : ∀ x, u x ≤ 1) {z : State d} (hz : 0 < u z)
    {C : ℝ} (hc : 1 ≤ C) :
    ∃ x, 3*(u z/4) ≤ u x ∧ ∀ j, u j ≤ u x + (u z/4)/C := by
  have hp : 0 < C := by linarith
  have hb : BddAbove (Set.range u) := ⟨1,by rintro _ ⟨i,rfl⟩; exact hu i⟩
  have e : sSup (Set.range u) - (u z/4)/C < sSup (Set.range u) :=
    sub_lt_self _ (by positivity)
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) e
  have f (j) := le_csSup hb (Set.mem_range_self (f := u) j)
  have g : (u z/4)/C ≤ u z/4 := div_le_self (by positivity) hc
  exact ⟨x,by linarith [f z],fun j => by linarith [f j]⟩

theorem prevent (hen : IsEndotactic y y') (ord : ∀ r, ∑ i, y r i ≤ 3)
    (hk : ∀ r, 0 < k r) : ¬ IsExplosive y y' k := by
  rintro ⟨u,hu,ne,harm⟩
  have pos : ∃ z, 0 < u z := by
    by_contra! hn
    exact ne (funext fun z => le_antisymm (hn z) (hu z).1)
  obtain ⟨z,hz⟩ := pos
  have hi : ∀ x, u x ≤ 1 := fun x => (hu x).2
  obtain ⟨K,hK,dom⟩ := dominates_exists hen
  obtain ⟨M,hM,tree⟩ := grid_exists (forms y y') (A := 10000) (by norm_num)
  obtain ⟨B,hB,hD,pr⟩ := prices_exist hk K M d
  obtain ⟨R,_,hR⟩ := rbound univ (fun j : Fin m × Fin d => (y' j.1 j.2 : ℝ))
  have hr : ∀ r i, (y' r i : ℝ) ≤ R := fun r i => hR (r,i) (mem_univ _)
  let C := speed m B M
  have hc : 1 ≤ C := speed_one _ _ _
  let η := u z/4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨x,hx,hx'⟩ := close_to_top hi hz hc
  have b₂ : 3*η ≤ u x := hx
  obtain ⟨n,h,hn,hbox⟩ := wide_box d m M B R (initial M x) η hM hB hD hη x
  obtain ⟨S,g⟩ := tree B (by linarith) n (Nat.cast_nonneg _)
  obtain ⟨l,δ,ht,hl⟩ := tiny_exists y y' k S n (eps_pos B M n) hc
  let x₀ : Box d n := ⟨x,hbox⟩
  obtain ⟨ρ,hq,_,hm⟩ := march h pr hK ord dom g hr hi harm x₀ (show η ≤ u x by linarith) hn ht l hl.le
  have bound : mass ρ (fun i => u (state i)) ≤ u x + η/C := by
    have f := mass_mono hq.1 (fun i => hx' (state i))
    rw [mass_const] at f
    have hc' : 0 < C := by linarith
    exact f.trans (mul_le_of_le_one_left (add_nonneg (hu x).1 (div_nonneg hη.le hc'.le)) hq.2)
  have q : u x + l*δ*(u x-η) ≤ u x + η/C := hm.trans bound
  have hc' : 0 < C := by linarith
  have b₁ := (le_div_iff₀ hc').mp (le_of_add_le_add_left q)
  linarith only [b₁,b₂,hη,congrArg (fun t => t*(u x-η)) hl]

end
end Triad

theorem OMA.disproof : ¬ (type_of% @OMA.S_crnt_endotactic_explosion_order_three.main) := by
  rintro ⟨d,m,y,y',_,he,ho,k,hk,hu⟩
  exact Triad.prevent he ho hk hu
