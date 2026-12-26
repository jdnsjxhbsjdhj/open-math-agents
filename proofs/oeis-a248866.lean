import OMAStatements.S_oeis_a248866

/-!
# A248866. The discrete Heilbronn optimum tends to infinity

For each positive integer D, every sufficiently large n by n grid contains
n points whose distinct triples have unsigned determinant greater than D.
Thus the set of values attained infinitely often is empty.

The argument adapts the compensated sweep of Thomas Prellberg, *A discrete
wavefront construction for the no-three-in-line problem*, sections 2–3,
https://arxiv.org/abs/2612.12629. The finite averaging argument and lattice
estimates are proved here. To exclude small nonzero determinants we also
forbid close pairs and bound the number of common witnesses in narrow strips.

The sweep visits points in lexicographic order. The average of the final
number of selected points exceeds n once the cost bounds in Space.Costs
hold. Grid.Large.cert verifies these bounds for an integer scale t near
the 300th root of n. Grid.best_gt passes from a successful sample to the
supremum in the statement.
-/

/-! ## Finite weighted averages and a single Bernoulli trial -/

namespace Sweep

noncomputable section
open Finset Real
open scoped BigOperators
variable {V Ω : Type}

structure Avg (Ω : Type) where
  val : (Ω → ℝ) → ℝ
  add : ∀ f g, val (fun x ↦ f x + g x) = val f + val g
  scale : ∀ c f, val (fun x ↦ c * f x) = c * val f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → val f ≤ val g
  const : ∀ c, val (fun _ ↦ c) = c

instance : CoeFun (Avg Ω) (fun _ ↦ (Ω → ℝ) → ℝ) := ⟨Avg.val⟩

namespace Avg

def single (x : Ω) : Avg Ω where
  val f := f x
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h x
  const _ := rfl

def mix (p : ℝ) (h : p ∈ Set.Icc 0 1) (F G : Avg Ω) : Avg Ω where
  val f := (1-p) * F f + p * G f
  add f g := by rw [F.add, G.add]; ring
  scale c f := by rw [F.scale, G.scale]; ring
  mono e :=
    add_le_add (mul_le_mul_of_nonneg_left (F.mono e) (sub_nonneg.mpr h.2))
      (mul_le_mul_of_nonneg_left (G.mono e) h.1)
  const c := by rw [F.const, G.const]; ring

theorem sum (E : Avg Ω) (s : Finset V) (f : V → Ω → ℝ) :
    E (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E.const]
  | @insert a s ha ih => simp only [sum_insert ha, E.add, ih]

theorem right (E : Avg Ω) (f : Ω → ℝ) (c : ℝ) :
    E (fun x ↦ f x * c) = E f * c := by
  simpa only [mul_comm c] using E.scale c f

theorem cong (E : Avg Ω) {f g : Ω → ℝ} (e : ∀ x, f x = g x) : E f = E g :=
  congrArg E.val (funext e)

theorem nonneg (E : Avg Ω) {f : Ω → ℝ} (e : ∀ x, 0 ≤ f x) : 0 ≤ E f :=
  (E.const 0).symm.le.trans (E.mono e)

end Avg

def pairCost (s : Finset V) (a : V → V → ℝ) : ℝ :=
  ∑ v ∈ s, ∑ w ∈ s, a v w

/-- One Bernoulli trial. A pair is charged only if both factors increase on failure. -/
theorem trial (s : Finset V) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (Z F G : V → ℝ) (a : V → V → ℝ)
    (hf : ∀ v ∈ s, 0 ≤ F v) (hg : ∀ v ∈ s, 0 ≤ G v)
    (ha : ∀ v ∈ s, ∀ w ∈ s, 0 ≤ a v w)
    (hfg : ∀ v ∈ s, (1-p)*F v+p*G v ≤ Z v)
    (hG : ∀ v ∈ s, Z v < G v → F v = 0 ∧ ∀ w ∈ s, w ≠ v → G w ≤ Z w)
    (hA : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Z v < F v → Z w < F w → 2*p ≤ a v w) :
    (1-p)*(∏ v ∈ s, F v) + p*(∏ v ∈ s, G v) ≤
      (∏ v ∈ s, Z v) * exp (pairCost s a) := by
  classical
  have hp1 : 0 ≤ 1-p := by linarith
  have hz (v) (hv : v ∈ s) : 0 ≤ Z v :=
    le_trans (add_nonneg (mul_nonneg hp1 (hf v hv)) (mul_nonneg hp (hg v hv))) (hfg v hv)
  have hr (v) (hv : v ∈ s) : 0 ≤ ∑ w ∈ s, a v w := sum_nonneg (ha v hv)
  have pz := prod_nonneg hz
  have he : 1 ≤ exp (pairCost s a) := Real.one_le_exp (sum_nonneg hr)
  have base := le_mul_of_one_le_right pz he
  have one (v) (hv : v ∈ s) (g : ∀ w ∈ s, w ≠ v → G w ≤ Z w)
      (f : F v = 0 ∨ ∀ w ∈ s, w ≠ v → F w ≤ Z w) :
      (1-p)*(∏ v ∈ s, F v) + p*(∏ v ∈ s, G v) ≤ ∏ v ∈ s, Z v := by
    rw [← prod_erase_mul _ _ hv, ← prod_erase_mul s G hv, ← prod_erase_mul s Z hv]
    have b : (∏ w ∈ s.erase v, F w)*F v ≤ (∏ w ∈ s.erase v, Z w)*F v := by
      rcases f with h|h
      · simp [h]
      · exact mul_le_mul_of_nonneg_right
          (prod_le_prod (fun w hw ↦ hf w (mem_erase.mp hw).2)
            (fun w hw ↦ h w (mem_erase.mp hw).2 (mem_erase.mp hw).1)) (hf v hv)
    have c : (∏ w ∈ s.erase v, G w)*G v ≤ (∏ w ∈ s.erase v, Z w)*G v :=
      mul_le_mul_of_nonneg_right (prod_le_prod (fun w hw ↦ hg w (mem_erase.mp hw).2)
        (fun w hw ↦ g w (mem_erase.mp hw).2 (mem_erase.mp hw).1)) (hg v hv)
    refine (add_le_add (mul_le_mul_of_nonneg_left b hp1)
      (mul_le_mul_of_nonneg_left c hp)).trans ?_
    rw [mul_left_comm, mul_left_comm p, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hfg v hv)
      (prod_nonneg (fun w hw ↦ hz w (mem_erase.mp hw).2))
  by_cases g : ∃ v ∈ s, Z v < G v
  · obtain ⟨v,hv,eg⟩ := g
    exact (one v hv (hG v hv eg).2 (.inl (hG v hv eg).1)).trans base
  push Not at g
  by_cases e : ∃ v ∈ s, Z v < F v ∧ ∀ w ∈ s, w ≠ v → F w ≤ Z w
  · obtain ⟨v,hv,_,ef⟩ := e
    exact (one v hv (fun w hw _ ↦ g w hw) (.inr ef)).trans base
  have bound (v) (hv : v ∈ s) : F v ≤ Z v * exp (∑ w ∈ s, a v w) := by
    by_cases h : F v ≤ Z v
    · exact h.trans (le_mul_of_one_le_right (hz v hv) (Real.one_le_exp (hr v hv)))
    have H : ¬ ∀ w ∈ s, w ≠ v → F w ≤ Z w := fun h' ↦ e ⟨v,hv,lt_of_not_ge h,h'⟩
    push Not at H
    obtain ⟨w,hw,ne,hwf⟩ := H
    have low := (hA v hv w hw ne.symm (lt_of_not_ge h) hwf).trans
      (single_le_sum (ha v hv) hw)
    have b : (1-p)*F v ≤ Z v :=
      (le_add_of_nonneg_right (mul_nonneg hp (hg v hv))).trans (hfg v hv)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((add_le_add_left low 1).trans (add_one_le_exp _)) (hz v hv))
    have k : 1 ≤ (1-p)*(2*p+1) := by nlinarith
    calc
      _ ≤ F v * ((1-p)*(2*p+1)) := le_mul_of_one_le_right (hf v hv) k
      _ = ((1-p)*F v)*(2*p+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)
  have h0 := prod_le_prod hf bound
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at h0
  have h1 := (prod_le_prod hg g).trans base
  exact (add_le_add (mul_le_mul_of_nonneg_left h0 hp1)
    (mul_le_mul_of_nonneg_left h1 hp)).trans (by unfold pairCost; exact le_of_eq (by ring))

end
end Sweep

/-! ## Propagation of mixed product bounds -/

namespace Sweep
noncomputable section
open Finset Real

variable {V L Ω : Type}

inductive Kind (L : Type)
| z
| p
| x
| o (l : L)

structure Frame (V L : Type) where
  z : V → ℝ
  d : V → ℝ
  f : (V → Kind L) → V → ℝ
  c : (V → Kind L) → V → V → ℝ

namespace Frame

def Dom (A : Ω → Frame V L) (F : Frame V L) (E : Avg Ω) : Prop :=
  (∀ v, E (fun x ↦ (A x).z v) = F.z v) ∧
  (∀ v, E (fun x ↦ (A x).d v) = F.d v) ∧
  (∀ t s, E (fun x ↦ ∏ v ∈ s, (A x).f t v) ≤
    (∏ v ∈ s, F.f t v) * exp (pairCost s (F.c t)))

theorem start (A : Ω → Frame V L) (x : Ω)
    (hf : ∀ t v, 0 ≤ (A x).f t v) (hc : ∀ t v w, 0 ≤ (A x).c t v w) :
    Dom A (A x) (Avg.single x) := by
  refine ⟨fun _ ↦ rfl,fun _ ↦ rfl,fun t s ↦ ?_⟩
  exact le_mul_of_one_le_right (prod_nonneg fun v _ ↦ hf t v)
    (Real.one_le_exp (sum_nonneg fun v _ ↦ sum_nonneg fun w _ ↦ hc t v w))

structure Step (F U W : Frame V L) (p : ℝ) (i : V) : Prop where
  hp : 0 ≤ p
  hp' : p ≤ 1/2
  hz : ∀ v, (1-p)*U.z v + p*W.z v = F.z v
  hd : ∀ v, (1-p)*U.d v + p*W.d v = F.d v
  hf : ∀ t v, 0 ≤ U.f t v
  hg : ∀ t v, 0 ≤ W.f t v
  hav : ∀ t v, (1-p)*U.f t v + p*W.f t v ≤ F.f t v
  hX : ∀ t v, F.f t v < W.f t v → v = i ∧ U.f t v = 0
  dec : ∀ t v w, U.c t v w ≤ F.c t v w ∧ W.c t v w ≤ F.c t v w
  inc : ∀ t v w, v ≠ w → F.f t v < U.f t v → F.f t w < U.f t w →
    max (U.c t v w) (W.c t v w) + 2*p ≤ F.c t v w

theorem blend {A : Ω → Frame V L} {F U W : Frame V L} {p : ℝ} {i : V}
    (H : Step F U W p i) {E G : Avg Ω} (hE : Dom A U E) (hG : Dom A W G) :
    ∃ D, Dom A F D := by
  have hp := H.hp
  have hp1 : 0 ≤ 1-p := by linarith [H.hp']
  refine ⟨Avg.mix p ⟨hp,by linarith⟩ E G, ?_, ?_, ?_⟩
  · intro v
    change (1-p)*E _+p*G _=_
    rw [hE.1, hG.1, H.hz]
  · intro v
    change (1-p)*E _+p*G _=_
    rw [hE.2.1, hG.2.1, H.hd]
  intro t s
  let b := fun v w ↦ max (U.c t v w) (W.c t v w)
  let a := fun v w ↦ F.c t v w - b v w
  have ha : ∀ v ∈ s, ∀ w ∈ s, 0 ≤ a v w := fun v _ w _ ↦
    sub_nonneg.mpr (max_le (H.dec t v w).1 (H.dec t v w).2)
  have hA : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → F.f t v < U.f t v → F.f t w < U.f t w →
      2*p ≤ a v w := by
    intro v _ w _ e j k
    exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans (H.inc t v w e j k))
  have hx : ∀ v ∈ s, F.f t v < W.f t v → U.f t v = 0 ∧
      ∀ w ∈ s, w ≠ v → W.f t w ≤ F.f t w := by
    intro v _ h
    exact ⟨(H.hX t v h).2, fun w _ ne ↦ le_of_not_gt fun j ↦
      ne ((H.hX t w j).1.trans (H.hX t v h).1.symm)⟩
  have tr := trial s p hp H.hp' (F.f t) (U.f t) (W.f t) a
    (fun v _ ↦ H.hf t v) (fun v _ ↦ H.hg t v) ha (fun v _ ↦ H.hav t v) hx hA
  have m0 : pairCost s (U.c t) ≤ pairCost s b := sum_le_sum fun v _ ↦
    sum_le_sum fun w _ ↦ le_max_left _ _
  have m1 : pairCost s (W.c t) ≤ pairCost s b := sum_le_sum fun v _ ↦
    sum_le_sum fun w _ ↦ le_max_right _ _
  have ue := (hE.2.2 t s).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr m0)
    (prod_nonneg fun v _ ↦ H.hf t v))
  have we := (hG.2.2 t s).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr m1)
    (prod_nonneg fun v _ ↦ H.hg t v))
  refine (add_le_add (mul_le_mul_of_nonneg_left ue hp1)
    (mul_le_mul_of_nonneg_left we hp)).trans ?_
  rw [← mul_assoc, ← mul_assoc p, ← add_mul]
  refine (mul_le_mul_of_nonneg_right tr (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add]
  have eq : pairCost s a + pairCost s b = pairCost s (F.c t) := by
    simp only [pairCost,a,sum_sub_distrib,sub_add_cancel]
  rw [eq]

end Frame
end
end Sweep

/-! ## States, admissible choices and transitions of the sweep -/

namespace Sweep
noncomputable section
open Finset Real
open scoped Classical

variable {V L : Type} [LinearOrder V] [Fintype V]

structure Space (V L : Type) [LinearOrder V] where
  onL : L → V → Prop
  line : V → V → L
  left : ∀ v i, v ≠ i → onL (line v i) v
  right : ∀ v i, v ≠ i → onL (line v i) i
  uniq : ∀ {l v i}, v ≠ i → onL l v → onL l i → line v i = l
  short : L → Prop
  near : V → V → Prop
  W : V → V → Finset V
  early : ∀ {v i x}, x ∈ W v i → x < i
  incl : ∀ {v i x}, x < i → i < v → onL (line v i) x → x ∈ W v i
  m : ℝ
  b : ℝ
  d : ℝ
  A : L → ℝ
  hm : 0 < m
  mb : m ≤ b
  bd : b ≤ 1/200
  dp : 0 ≤ d
  ap : ∀ l, 0 ≤ A l
  ab : ∀ l, A l ≤ if short l then 1.2 else 0.6

structure History (V L : Type) where
  z : V → ℝ
  x : V → ℝ
  p : V → ℝ
  o : L → V → ℝ

namespace Space
variable (G : Space V L)

theorem bp : 0 < G.b := G.hm.trans_le G.mb

def special (v i : V) : Prop :=
  G.near v i ∨ ∃ x ∈ G.W v i, ¬G.onL (G.line v i) x

def danger (S : History V L) (v i : V) : Prop :=
  G.near v i ∨ ∃ x ∈ G.W v i, S.x x = 1

def hit (S : History V L) (v i : V) : Prop :=
  G.danger S v i ∨ G.short (G.line v i)

def shared (S : History V L) (v w i : V) : Prop :=
  i < v ∧ i < w ∧ G.hit S v i ∧ G.hit S w i ∧
  (¬G.onL (G.line v w) i ∨ G.special v i ∨ G.special w i)

def Q (S : History V L) (v w : V) : ℝ :=
  ∑ i : V, if G.shared S v w i then S.p i else 0

def I (S : History V L) (v : V) : ℝ :=
  ∑ i : V, if i < v ∧ G.hit S v i then S.p i else 0

def loaded (S : History V L) (l : L) : Prop := ∃ j, G.onL l j ∧ S.x j = 1

def capacity (l : L) : ℝ := if G.short l then 2 else 1

def U (S : History V L) (l : L) : ℝ := G.capacity l - ∑ v, S.o l v

def D (S : History V L) (l : L) : ℝ :=
  if G.short l ∧ ¬G.loaded S l then G.U S l / 2 else G.U S l

def enabled (S : History V L) (v : V) : Prop :=
  0 < S.z v ∧ S.z v ≤ G.b ∧ (∀ l, G.onL l v → ∑ j, S.o l j ≤ G.A l) ∧
    ∀ w, w ≠ v → G.Q S v w ≤ G.d

def allows (S : History V L) (v : V) : Prop :=
  ∀ i, i < v → S.x i = 1 → ¬G.danger S v i

structure Valid (r : Finset V) (S : History V L) : Prop where
  x : ∀ v, S.x v = 0 ∨ S.x v = 1
  z : ∀ v, 0 ≤ S.z v
  zmax : ∀ v, S.z v ≤ 2*G.b
  p : ∀ v, 0 ≤ S.p v
  pb : ∀ v, S.p v ≤ G.b
  o : ∀ l v, 0 ≤ S.o l v
  ob : ∀ l v, S.o l v ≤ 2*G.b
  op : ∀ l v, G.onL l v → S.p v ≤ 4*S.o l v
  off : ∀ l v, ¬G.onL l v → S.o l v = 0
  cap : ∀ l, ∑ v, S.o l v ≤ G.A l + 2*G.b
  openV : ∀ v ∈ r, S.x v = 0 ∧ S.p v = 0 ∧ ∀ l, S.o l v = 0
  closeV : ∀ v ∉ r, G.enabled S v → S.p v = S.z v
  legal : ∀ v, S.x v = 1 ∨ (v ∈ r ∧ G.enabled S v) → G.allows S v
  energy : ∀ v, S.z v ≤ G.m * exp (1.01 * G.I S v)

variable {G} {S R : History V L} {r : Finset V} {i : V}

theorem Valid.Ub (h : G.Valid r S) (l : L) : 1/4 ≤ G.U S l ∧ G.U S l ≤ G.capacity l := by
  dsimp [U]
  have e := h.cap l
  have c := G.ab l
  have z : 0 ≤ ∑ v, S.o l v := sum_nonneg fun v _ ↦ h.o l v
  unfold capacity
  split <;> split at c <;> first | contradiction | constructor <;> linarith [G.bd]

theorem Valid.Db (h : G.Valid r S) (l : L) : 1/4 ≤ G.D S l ∧ G.D S l ≤ 2 := by
  have a := h.Ub l
  have c := G.ab l
  have e := h.cap l
  unfold D
  by_cases t : G.short l
  · simp only [t,capacity,if_true,U] at *
    split <;> constructor <;> linarith [G.bd]
  · simp only [t,capacity,if_false,false_and] at *
    constructor <;> linarith

variable (G)
def val (S : History V L) (i : V) : ℝ := if G.enabled S i then S.z i else 0

def cf (S : History V L) (v i : V) : ℝ :=
  if G.danger S v i then 1 else if G.short (G.line v i) then 1/2 else 0

def up (z a p e : ℝ) := z * (1-a*e) / (1-a*p)

def child (r : Finset V) (S : History V L) (i : V) (e : ℝ) : History V L where
  z v := if v ∈ r ∧ G.enabled S v then up (S.z v) (G.cf S v i) (G.val S i) e else S.z v
  x v := if v = i then e else S.x v
  p v := if v = i then G.val S i else S.p v
  o l v := if v = i then (if G.onL l i then G.val S i * G.D S l else 0) else S.o l v

def Outcome (S : History V L) (i : V) (e : ℝ) := e = 0 ∨ e = 1 ∧ G.enabled S i
variable {G}

theorem Outcome.bit {e : ℝ} (h : G.Outcome S i e) : e = 0 ∨ e = 1 := h.imp_right And.left

theorem cv (G : Space V L) (S : History V L) (i : V) :
    0 ≤ G.val S i ∧ G.val S i ≤ G.b := by
  rw [val]
  split
  · rename_i h
    exact ⟨h.1.le,h.2.1⟩
  · exact ⟨le_rfl,G.bp.le⟩

theorem cf_b (G : Space V L) (S : History V L) (v i : V) :
    0 ≤ G.cf S v i ∧ G.cf S v i ≤ 1 := by
  unfold cf
  split_ifs <;> norm_num

theorem up_b {z a p e : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1/200)
    (hz : 0 ≤ z) (he : e = 0 ∨ e = 1) :
    0 ≤ up z a p e ∧ up z a p e ≤ z * (1 + 1.01*p) := by
  have ap : a * p ≤ p := mul_le_of_le_one_left hp.1 ha.2
  have d : 0 < 1 - a*p := by linarith [hp.2]
  have f : 0 ≤ a * e ∧ a * e ≤ 1 := by rcases he with rfl|rfl <;> simp [ha.1,ha.2]
  constructor
  · exact div_nonneg (mul_nonneg hz (sub_nonneg.mpr f.2)) d.le
  rw [up,div_le_iff₀ d,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hz
  have b : (1 + 1.01*p)*(1-p) ≤ (1 + 1.01*p)*(1-a*p) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [hp.1])
  exact le_trans (by nlinarith [f.1,hp.1,hp.2]) b

theorem up_one {z a p : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1/200)
    (hz : 0 ≤ z) : up z a p 1 ≤ z := by
  have d : 0 < 1 - a*p := by nlinarith [hp.1,hp.2,ha.2]
  rw [up,div_le_iff₀ d]
  exact mul_le_mul_of_nonneg_left (by nlinarith [ha.1,hp.2]) hz

theorem up_mean {z a p : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1/200) :
    (1-p)*up z a p 0 + p*up z a p 1 = z := by
  have d : 0 < 1 - a*p := by nlinarith [hp.1,hp.2,ha.2]
  unfold up
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff d.ne']
  ring

theorem cv' (G : Space V L) (S : History V L) (i : V) :
    0 ≤ G.val S i ∧ G.val S i ≤ 1/200 := ⟨(cv G S i).1,(cv G S i).2.trans G.bd⟩

structure Play (G : Space V L) (S : History V L) (r : Finset V) (i : V) : Prop where
  h : G.Valid (insert i r) S
  next : ∀ v ∈ r, i < v
  past : ∀ v ∉ insert i r, v < i

namespace Play
variable (P : G.Play S r i) {e : ℝ}
include P
theorem ni : i ∉ r := fun h ↦ lt_irrefl _ (P.next i h)
theorem ix : S.x i = 0 := (P.h.openV i (mem_insert_self ..)).1
theorem ip : S.p i = 0 := (P.h.openV i (mem_insert_self ..)).2.1
theorem io (l : L) : S.o l i = 0 := (P.h.openV i (mem_insert_self ..)).2.2 l

theorem retain (v) (h : S.x v = 1) : (G.child r S i e).x v = 1 := by
  have f : v ≠ i := by rintro rfl; linarith [P.ix]
  simp [child,f,h]

theorem addO (l : L) (e : ℝ) :
    ∑ v, (G.child r S i e).o l v =
      (∑ v, S.o l v) + if G.onL l i then G.val S i*G.D S l else 0 := by
  simp only [child]
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (S.o l) (mem_univ i),P.io,add_zero]
  simp only [if_true]
  congr 1
  exact sum_congr rfl fun v hv ↦ if_neg (mem_erase.mp hv).1

theorem moreO (l : L) : ∑ v, S.o l v ≤ ∑ v, (G.child r S i e).o l v := by
  rw [P.addO]
  have h := (cv G S i).1
  have k := (P.h.Db l).1
  split <;> first | linarith | nlinarith

theorem moreHit (v j) (h : G.hit S v j) : G.hit (G.child r S i e) v j := by
  rcases h with (h|⟨x,hx,k⟩)|h
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨x,hx,P.retain _ k⟩)
  · exact .inr h

theorem boost (U : History V L → V → Prop) (hm : ∀ j, U S j → U (G.child r S i e) j) :
    (∑ j, if U S j then S.p j else 0) + (if U S i then G.val S i else 0) ≤
    ∑ j, if U (G.child r S i e) j then (G.child r S i e).p j else 0 := by
  rw [← sum_erase_add _ _ (mem_univ i),add_assoc,← sum_erase_add _ _ (mem_univ i)]
  apply add_le_add
  · apply sum_le_sum
    intro j hj
    have n := (mem_erase.mp hj).1
    simp only [child,if_neg n]
    have k := hm j
    simp only [child] at k
    split_ifs <;> first | contradiction | exact P.h.p j | exact le_rfl | tauto
  · rw [P.ip]
    simp only [ite_self,zero_add]
    have k := hm i
    have x : (G.child r S i e).p i = G.val S i := by simp [child]
    rw [x]
    split_ifs <;> first | contradiction | exact (cv G S i).1 | exact le_rfl | tauto

theorem addQ (v w) :
    G.Q S v w + (if G.shared S v w i then G.val S i else 0) ≤ G.Q (G.child r S i e) v w :=
  P.boost (fun T j ↦ G.shared T v w j) fun j h ↦
    ⟨h.1,h.2.1,P.moreHit _ _ h.2.2.1,P.moreHit _ _ h.2.2.2.1,h.2.2.2.2⟩

theorem addI (v) :
    G.I S v + (if i < v ∧ G.hit S v i then G.val S i else 0) ≤ G.I (G.child r S i e) v :=
  by convert! P.boost (e := e) (fun T j ↦ j < v ∧ G.hit T v j) (fun _ h ↦ ⟨h.1,P.moreHit _ _ h.2⟩) using 1 <;> unfold I <;> congr!

theorem moreQ (v w) : G.Q S v w ≤ G.Q (G.child r S i e) v w := by
  refine le_trans (le_add_of_nonneg_right ?_) (P.addQ v w)
  split <;> exact_mod_cast (by first | exact (cv G S i).1 | exact le_rfl)

theorem prev (v) (h : G.enabled (G.child r S i e) v) : G.enabled S v := by
  by_contra hh
  have hz : (G.child r S i e).z v = S.z v := if_neg fun k ↦ hh k.2
  apply hh
  exact ⟨hz ▸ h.1,hz ▸ h.2.1,fun l hl ↦ (P.moreO l).trans (h.2.2.1 _ hl),
    fun w hw ↦ (P.moreQ v w).trans (h.2.2.2 _ hw)⟩

end Play
end Space
end
end Sweep

/-! ## Legality and the state invariants after one step -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {S : History V L} {r : Finset V} {i : V} {e : ℝ}
namespace Play
variable (P : G.Play S r i)
include P
theorem oldx {j : V} (hj : S.x j = 1) : j < i :=
  P.past j (fun h ↦ zero_ne_one ((P.h.openV _ h).1.symm.trans hj))

theorem enough {j : V} (hj : i < j) : j ∈ r := by
  by_contra h
  exact (not_lt_of_ge hj.le) (P.past _ (by simp [h,hj.ne']))

theorem legal' (he : G.Outcome S i e) (v)
    (hv : (G.child r S i e).x v = 1 ∨ v ∈ r ∧ G.enabled (G.child r S i e) v) :
    G.allows (G.child r S i e) v := by
  have hv' : G.allows S v := by
    apply P.h.legal
    rcases hv with hv|hv
    · by_cases h : v = i
      · subst v
        have a : e = 1 := by simpa [child] using hv
        exact .inr ⟨mem_insert_self ..,he.resolve_left (by linarith) |>.2⟩
      · exact .inl (by simpa [child,h] using hv)
    · exact .inr ⟨mem_insert_of_mem hv.1,P.prev _ hv.2⟩
  intro j hj hx ha
  have jc : j ≤ i := by
    by_cases h : j = i
    · exact h.le
    exact (P.oldx (j := j) (by simpa [child,h] using hx)).le
  have h0 : G.danger S v j := by
    rcases ha with a|⟨x,hb,hx⟩
    · exact .inl a
    · have ne : x ≠ i := ((G.early hb).trans_le jc).ne
      exact .inr ⟨x,hb,by simpa [child,ne] using hx⟩
  by_cases ne : j = i
  · subst j
    have vr := P.enough hj
    have a : e = 1 := by simpa [child] using hx
    have f := hv.resolve_left (by simp [child,hj.ne',(P.h.openV v (mem_insert_of_mem vr)).1])
    have z := f.2.1
    have t := P.prev v f.2
    simp [child,vr,t,cf,h0,up,a] at z
  · exact hv' _ hj (by simpa [child,ne] using hx) h0

theorem energy' (he : G.Outcome S i e) (v) :
    (G.child r S i e).z v ≤ G.m * exp (1.01 * G.I (G.child r S i e) v) := by
  have h := P.addI (e := e) v
  have c := (cv G S i).1
  have m := G.hm
  have d : G.I S v ≤ G.I (G.child r S i e) v := by split at h <;> linarith
  have base := (P.h.energy v).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show 1.01*G.I S v ≤ 1.01*G.I (G.child r S i e) v
      by linarith)) m.le)
  change (if v ∈ r ∧ G.enabled S v then up (S.z v) (G.cf S v i) (G.val S i) e else S.z v) ≤ _
  split
  · rename_i a
    by_cases t : G.hit S v i
    · have j := (up_b (cf_b G S v i) (cv' G S i) (P.h.z v) he.bit).2
      rw [if_pos ⟨P.next _ a.1,t⟩] at h
      refine j.trans ((mul_le_mul (P.h.energy v) (show 1+1.01*G.val S i ≤ exp (1.01*G.val S i)
        by linarith [add_one_le_exp (1.01*G.val S i)]) (by positivity) (by positivity)).trans ?_)
      rw [mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) m.le
    · have f : G.cf S v i = 0 := by
        simp only [hit, not_or] at t
        simp [cf,t.1,t.2]
      simpa [up,f] using base
  · exact base

theorem valid' (he : G.Outcome S i e) : G.Valid r (G.child r S i e) := by
  have b := G.bp
  have bd := G.bd
  have p := cv G S i
  have p' := cv' G S i
  have hO (l : L) : 0 ≤ G.val S i * G.D S l ∧ G.val S i * G.D S l ≤ 2*G.b := by
    have k := P.h.Db l
    constructor
    · exact mul_nonneg p.1 (by linarith [k.1])
    · nlinarith [k.2,p.1,p.2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,P.legal' he,P.energy' he⟩
  · intro v
    by_cases e0 : v = i
    · simpa [child,e0] using he.bit
    · simpa [child,e0] using P.h.x v
  · intro v
    simp only [child]
    split
    · exact (up_b (cf_b G S v i) p' (P.h.z v) he.bit).1
    · exact P.h.z v
  · intro v
    simp only [child]
    split
    · rename_i a
      refine (up_b (cf_b G S v i) p' (P.h.z v) he.bit).2.trans ?_
      nlinarith [a.2.1,a.2.2.1,p'.2]
    · exact P.h.zmax v
  · intro v
    simp only [child]
    split <;> first | exact p.1 | exact P.h.p v
  · intro v
    simp only [child]
    split <;> first | exact p.2 | exact P.h.pb v
  · intro l v
    simp only [child]
    split_ifs <;> first | exact (hO l).1 | exact le_rfl | exact P.h.o l v
  · intro l v
    simp only [child]
    split_ifs <;> first | exact (hO l).2 | exact P.h.ob l v | positivity
  · intro l v hl
    simp only [child]
    by_cases ne : v = i
    · subst v
      simp only [hl,if_true]
      nlinarith [(P.h.Db l).1,p.1]
    · simpa only [if_neg ne] using P.h.op l v hl
  · intro l v h
    simp [child,P.h.off l v h]
    rintro rfl
    simp [h]
  · intro l
    rw [P.addO]
    by_cases h : G.onL l i ∧ G.enabled S i
    · rw [if_pos h.1]
      exact add_le_add (h.2.2.2.1 _ h.1) (hO l).2
    · have hz : (if G.onL l i then G.val S i * G.D S l else 0) = 0 := by
        by_cases j : G.onL l i
        · simp [val,show ¬G.enabled S i from fun a ↦ h ⟨j,a⟩]
        · simp [j]
      simpa only [hz,add_zero] using P.h.cap l
  · intro v hv
    have ne := (P.next v hv).ne'
    simpa only [child, if_neg ne] using P.h.openV v (mem_insert_of_mem hv)
  · intro v hv hen
    have en := P.prev _ hen
    by_cases t : v = i
    · subst v
      simp [child,val,en,hv]
    · simp [child,t,hv,P.h.closeV _ (by simp [t,hv]) en]
end Play
end
end Sweep.Space

/-! ## Line capacities and the cost of a shared constraint -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {S : History V L} {r : Finset V} {i v : V} {e : ℝ}
namespace Play
variable (P : G.Play S r i)
include P

theorem loaded' (l : L) :
    G.loaded (G.child r S i e) l ↔ G.loaded S l ∨ (G.onL l i ∧ e = 1) := by
  constructor
  · rintro ⟨x,hx,k⟩
    by_cases h : x = i
    · subst x
      exact .inr ⟨hx,by simpa [child] using k⟩
    · exact .inl ⟨x,hx,by simpa [child,h] using k⟩
  · rintro (⟨x,hx,k⟩|⟨hi,he⟩)
    · exact ⟨x,hx,P.retain _ k⟩
    · exact ⟨i,hi,by simp [child,he]⟩

theorem idle {l} (hi : ¬G.onL l i) : G.D (G.child r S i e) l = G.D S l := by
  unfold D U
  simp [P.loaded', P.addO,hi]

theorem busy {l} (hi : G.onL l i) :
    G.U (G.child r S i e) l = G.U S l - G.val S i * G.D S l := by
  unfold U
  rw [P.addO,if_pos hi,← sub_sub]

theorem danger_iff (h : v ∈ r) {l} (hi : G.onL l i) (hv : G.onL l v) :
    (G.loaded S l → G.danger S v i) ∧
    (G.danger S v i → ¬G.loaded S l → G.special v i) := by
  have eq := G.uniq (P.next v h).ne' hv hi
  constructor
  · rintro ⟨x,hx,k⟩
    have old := P.past x (fun H ↦ zero_ne_one ((P.h.openV _ H).1.symm.trans k))
    exact .inr ⟨x,G.incl old (P.next v h) (eq ▸ hx),k⟩
  · rintro (u|⟨x,hx,k⟩) n
    · exact .inl u
    exact .inr ⟨x,hx,fun h ↦ n ⟨x,eq ▸ h,k⟩⟩

theorem danger_sum {l} (hi : G.onL l i) (hx : G.danger S v i) (he : e = 1 ∨ G.val S i = 0) :
    (1-G.val S i)* (up (S.z v) (G.cf S v i) (G.val S i) 0 * G.D (G.child r S i 0) l) +
      G.val S i * (up (S.z v) (G.cf S v i) (G.val S i) e * G.D (G.child r S i e) l) ≤
        S.z v * G.D S l := by
  have h : 0 < 1 - G.val S i := by linarith [(cv' G S i).2]
  have x : G.val S i * (up (S.z v) (G.cf S v i) (G.val S i) e * G.D (G.child r S i e) l) = 0 := by
    rcases he with rfl|k
    · simp [cf,hx,up]
    · rw [k,zero_mul]
  rw [x,add_zero,← mul_assoc]
  have eq : (1-G.val S i) * up (S.z v) (G.cf S v i) (G.val S i) 0 = S.z v := by
    simp [up,cf,hx]
    field_simp
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (P.h.z v)
  have u := mul_nonneg (cv G S i).1 (show 0 ≤ G.D S l by linarith [(P.h.Db l).1])
  unfold D
  rw [P.loaded',P.busy hi]
  simp only [hi,true_and,zero_ne_one,or_false]
  split <;> linarith

theorem on_cost {l} (hi : G.onL l i) (hv : G.onL l v)
    (vr : v ∈ r) (he : e = 1 ∨ e = 0 ∧ G.val S i = 0) :
    let F := fun t ↦ up (S.z v) (G.cf S v i) (G.val S i) t * G.D (G.child r S i t) l
    ((1-G.val S i)*F 0 + G.val S i*F e ≤ S.z v * G.D S l) ∧
    F e ≤ S.z v * G.D S l ∧
    (S.z v * G.D S l < F 0 → G.hit S v i ∧ G.special v i) := by
  dsimp only
  have cn := (P.h.Db l).1
  have zn := P.h.z v
  have eq := G.uniq (P.next v vr).ne' hv hi
  have d : 0 < 1-G.val S i := by linarith [(cv' G S i).2]
  have m := P.danger_iff vr hi hv
  have hn := mul_nonneg zn (show 0 ≤ G.D S l by linarith)
  by_cases k : G.danger S v i
  · refine ⟨P.danger_sum hi k (he.imp_right And.right),?_,fun h ↦ ⟨.inl k,m.2 k ?_⟩⟩
    · rcases he with rfl|q
      · simpa [up,cf,k] using hn
      · rw [q.1]
        have de : G.D (G.child r S i 0) l = G.D S l := by
          simp [D,P.loaded',P.busy hi,q.2]
        simp [up,de,q.2]
    · intro hl
      have f : G.D (G.child r S i 0) l = G.D S l * (1-G.val S i) := by
        simp [D,P.loaded',hl,P.busy hi]
        ring
      rw [f] at h
      simp only [cf,k,if_true,up,mul_zero,sub_zero,mul_one,one_mul] at h
      have c : S.z v / (1-G.val S i) * (G.D S l*(1-G.val S i)) = S.z v * G.D S l := by
        field_simp
      exact (ne_of_lt h) c.symm
  have no : ¬G.loaded S l := fun h ↦ k (m.1 h)
  by_cases sh : G.short l
  · have p : 0 < 2 - G.val S i := by linarith
    have e0 : up (S.z v) (G.cf S v i) (G.val S i) 0 * G.D (G.child r S i 0) l =
        S.z v * G.D S l := by
      simp [cf,k,eq,sh,up,D,no,P.loaded',P.busy hi]
      field_simp
    have e1 : up (S.z v) (G.cf S v i) (G.val S i) e * G.D (G.child r S i e) l ≤
        S.z v * G.D S l := by
      rcases he with rfl|q
      · apply le_of_eq
        simp [cf,k,eq,sh,up,D,no,P.loaded',P.busy hi,hi]
        field_simp
        ring
      · rw [q.1,e0]
    rw [e0]
    refine ⟨?_,e1,by simp⟩
    nlinarith [mul_le_mul_of_nonneg_left e1 (cv G S i).1]
  · have z := (cv G S i).1
    have a : 0 ≤ S.z v * G.U S l := mul_nonneg zn (by linarith [(P.h.Ub l).1])
    simp only [cf,k,if_false,eq,sh,up,zero_mul,sub_zero,mul_one,div_one,D,
      false_and,P.busy hi,hit,false_or]
    constructor
    · nlinarith [mul_nonneg a z]
    constructor
    · nlinarith [mul_nonneg a z]
    · intro x
      nlinarith [mul_nonneg a z]
end Play
end
end Sweep.Space

/-! ## Effect of one step on each projected weight -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {S : History V L} {r : Finset V} {i v : V} {e : ℝ}

def proj (G : Space V L) (r : Finset V) (S : History V L) (k : Kind L) (v : V) : ℝ :=
  match k with
  | .z => S.z v
  | .p => if v ∈ r then G.val S v else S.p v
  | .x => if v ∈ r then G.val S v else S.x v
  | .o l => if v ∈ r then (if G.onL l v then G.val S v * G.D S l else 0) else S.o l v

theorem Valid.proj0 (h : G.Valid r S) (k : Kind L) (v : V) : 0 ≤ G.proj r S k v := by
  have p := (cv G S v).1
  cases k with
  | z => exact h.z v
  | p => simp only [proj]; split <;> first | exact p | exact h.p v
  | x =>
    simp only [proj]
    split
    · exact p
    · rcases h.x v with j|j <;> rw [j] <;> norm_num
  | o l =>
    simp only [proj]
    split_ifs <;> first | exact le_rfl | exact h.o l v | exact mul_nonneg p (by linarith [(h.Db l).1])

theorem Valid.vz (h : G.Valid r S) (v : V) : G.val S v ≤ S.z v := by
  unfold val
  split <;> first | exact le_rfl | exact h.z v

def raise (G : Space V L) (S : History V L) (i v : V) (k : Kind L) : Prop :=
  i < v ∧ G.enabled S v ∧ G.hit S v i ∧
    (∀ l, k = .o l → G.onL l i → G.special v i)

def localTest (p f u w : ℝ) (X R : Prop) : Prop :=
  (1-p)*u + p*w ≤ f ∧ (f < w → X ∧ u = 0) ∧ (f < u → R)

theorem localTest.down {p f u w u' w' : ℝ} {X R : Prop}
    (h : localTest p f u w X R) (hp : 0 ≤ p ∧ p ≤ 1/200)
    (a : u' ≤ u) (b : w' ≤ w) (c : 0 ≤ u') : localTest p f u' w' X R :=
  ⟨(add_le_add (mul_le_mul_of_nonneg_left a (by linarith [hp.2]))
    (mul_le_mul_of_nonneg_left b hp.1)).trans h.1,
    fun j ↦ ⟨(h.2.1 (j.trans_le b)).1, (a.trans (h.2.1 (j.trans_le b)).2.le).antisymm c⟩,
    fun j ↦ h.2.2 (j.trans_le a)⟩

theorem localTest.still {p f : ℝ} {X R : Prop} : localTest p f f f X R :=
  ⟨by linarith,fun h ↦ False.elim ((lt_irrefl _) h),fun h ↦ False.elim ((lt_irrefl _) h)⟩

namespace Play
variable (P : G.Play S r i)
include P
theorem plain {k : Kind L} (vr : v ∈ r) (ven : G.enabled S v)
    (he : e = 1 ∨ e = 0 ∧ G.val S i = 0)
    (hk : ∀ l, k = .o l → ¬G.onL l i) :
    localTest (G.val S i) (S.z v) ((G.child r S i 0).z v)
      ((G.child r S i e).z v) (v = i) (G.raise S i v k) := by
  have m := up_mean (z := S.z v) (cf_b G S v i) (cv' G S i)
  have b := up_one (cf_b G S v i) (cv' G S i) (P.h.z v)
  simp only [child,vr,ven,and_self,if_true]
  refine ⟨?_,?_,?_⟩
  · rcases he with rfl|⟨rfl,a⟩
    · exact m.le
    · simp [up,a]
  · intro h
    rcases he with rfl|⟨rfl,a⟩
    · exact (not_lt_of_ge b h).elim
    · simp [up,a] at h
  intro h
  refine ⟨P.next _ vr,ven,?_,fun l ek hl ↦ False.elim (hk l ek hl)⟩
  by_contra n
  simp only [hit,not_or] at n
  simp [up,cf,n.1,n.2] at h

theorem omitK {l} (vr : v ∈ r) (ven : G.enabled S v) (hv : G.onL l v)
    (he : e = 1 ∨ e = 0 ∧ G.val S i = 0) :
    localTest (G.val S i) (S.z v*G.D S l) ((G.child r S i 0).z v*G.D (G.child r S i 0) l)
      ((G.child r S i e).z v*G.D (G.child r S i e) l) (v = i) (G.raise S i v (.o l)) := by
  by_cases b : G.onL l i
  · have h := P.on_cost b hv vr he
    simp only [child,vr,ven,and_self,if_true]
    refine ⟨h.1,fun j ↦ False.elim (not_lt_of_ge h.2.1 j),
      fun j ↦ ⟨P.next v vr,ven,(h.2.2 j).1,fun _ _ _ ↦ (h.2.2 j).2⟩⟩
  · rw [P.idle b,P.idle b]
    have h := P.plain (k := .o l) vr ven he (by rintro l' a; cases a; exact b)
    have d : 0 < G.D S l := by linarith [(P.h.Db l).1]
    unfold localTest
    rw [← mul_assoc,← mul_assoc (G.val S i),← add_mul]
    refine ⟨mul_le_mul_of_nonneg_right h.1 d.le,fun j ↦ ?_,fun j ↦
      h.2.2 ((mul_lt_mul_iff_left₀ d).mp j)⟩
    exact False.elim ((P.next _ vr).ne' (h.2.1 ((mul_lt_mul_iff_left₀ d).mp j)).1)

theorem projection (k : Kind L) (v : V) (he : G.Outcome S i e)
    (ee : e = 1 ∨ e = 0 ∧ G.val S i = 0) :
    localTest (G.val S i) (G.proj (insert i r) S k v) (G.proj r (G.child r S i 0) k v)
      (G.proj r (G.child r S i e) k v) (v = i) (G.raise S i v k) := by
  have u := P.valid' (e := 0) (.inl rfl)
  have w := P.valid' he
  have h0 := u.proj0 k v
  have pn := cv' G S i
  by_cases vi : v = i
  · subst v
    have n := P.ni
    cases k with
    | x =>
      simp only [proj,mem_insert_self, if_true,if_neg n,child]
      refine ⟨?_,fun _ ↦ ⟨trivial,rfl⟩,fun j ↦ False.elim (not_lt_of_ge pn.1 j)⟩
      rcases ee with rfl|⟨rfl,a⟩ <;> simp [*]
    | _ =>
      simp only [proj,mem_insert_self,if_true,if_neg n,child,n,false_and,if_false]
      exact localTest.still
  by_cases vr : v ∈ r
  · by_cases en : G.enabled S v
    · cases k with
      | z => exact P.plain vr en ee (by simp)
      | o l =>
        by_cases hv : G.onL l v
        · have a := P.omitK vr en hv ee
          have b0 := mul_le_mul_of_nonneg_right (u.vz v)
            (show 0 ≤ G.D (G.child r S i 0) l by linarith [(u.Db l).1])
          have b1 := mul_le_mul_of_nonneg_right (w.vz v)
            (show 0 ≤ G.D (G.child r S i e) l by linarith [(w.Db l).1])
          simp only [proj,mem_insert_of_mem vr,vr,hv,if_true] at h0 ⊢
          have j : G.val S v = S.z v := if_pos en
          rw [j]
          exact a.down pn b0 b1 h0
        · simp only [proj,mem_insert_of_mem vr,vr,hv,if_true,if_false]
          exact localTest.still
      | _ =>
        simp only [proj,mem_insert_of_mem vr,vr,if_true] at h0 ⊢
        rw [show G.val S v = S.z v from if_pos en]
        apply localTest.down _ pn (u.vz v) (w.vz v) h0
        exact P.plain vr en ee (by simp)
    · have l0 : ¬G.enabled (G.child r S i 0) v := fun a ↦ en (P.prev _ a)
      have l1 : ¬G.enabled (G.child r S i e) v := fun a ↦ en (P.prev _ a)
      have n (a : ℝ) : (G.child r S i a).z v = S.z v := if_neg (fun j ↦ en j.2)
      have b : G.val S v = 0 := if_neg en
      have b0 : G.val (G.child r S i 0) v = 0 := if_neg l0
      have b1 : G.val (G.child r S i e) v = 0 := if_neg l1
      cases k <;> simp only [proj,mem_insert_of_mem vr,vr,if_true,n,b,b0,b1,zero_mul] <;>
        exact localTest.still
  · cases k <;>
      simp only [proj,child,mem_insert,vi,vr,or_self,false_and,if_false] <;>
      exact localTest.still
end Play
end
end Sweep.Space

/-! ## Pair costs and construction of the averaging law -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {S : History V L} {r : Finset V} {i v w : V} {e : ℝ}

def lineCost (G : Space V L) (S : History V L) (t : V → Kind L) (v w : V) : ℝ :=
  if t v = .o (G.line v w) ∨ t w = .o (G.line v w) then 0
  else 8 * (G.A (G.line v w) + 2*G.b - ∑ j, S.o (G.line v w) j)

def cost (G : Space V L) (S : History V L) (t : V → Kind L) (v w : V) : ℝ :=
  if v = w then 0 else 2*max 0 (G.d+G.b-G.Q S v w) + G.lineCost S t v w

def frame (G : Space V L) (r : Finset V) (S : History V L) : Frame V L where
  z := S.z
  d v := S.x v - S.p v
  f t v := G.proj r S (t v) v
  c := G.cost S

theorem Valid.cost0 (h : G.Valid r S) (t : V → Kind L) (v w) : 0 ≤ G.cost S t v w := by
  have j : 0 ≤ G.lineCost S t v w := by
    unfold lineCost
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (h.cap _))
  unfold cost
  split <;> positivity

namespace Play
variable (P : G.Play S r i)
include P
theorem cl (t : V → Kind L) (v w) : G.lineCost (G.child r S i e) t v w ≤ G.lineCost S t v w := by
  unfold lineCost
  split
  · exact le_rfl
  · linarith [P.moreO (e := e) (G.line v w)]

theorem cq (v w) : 2*max 0 (G.d+G.b-G.Q (G.child r S i e) v w) ≤
    2*max 0 (G.d+G.b-G.Q S v w) :=
  mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left (P.moreQ v w) _)) (by norm_num)

theorem decrease (t : V → Kind L) (v w) :
    G.cost (G.child r S i e) t v w ≤ G.cost S t v w := by
  unfold cost
  split
  · exact le_rfl
  · exact add_le_add (P.cq v w) (P.cl t v w)

theorem increase (t : V → Kind L) (vw : v ≠ w)
    (hv : G.raise S i v (t v)) (hw : G.raise S i w (t w)) :
    G.cost (G.child r S i e) t v w + 2 * G.val S i ≤ G.cost S t v w := by
  simp only [cost,if_neg vw]
  by_cases h : G.shared S v w i
  · have m := P.addQ (e := e) v w
    rw [if_pos h] at m
    have a := hv.2.1.2.2.2 w vw.symm
    have b := (cv G S i).2
    have d : max 0 (G.d+G.b-G.Q (G.child r S i e) v w) ≤ G.d+G.b-G.Q S v w-G.val S i :=
      max_le (by linarith) (by linarith)
    linarith [P.cl (e := e) t v w,le_max_right 0 (G.d+G.b-G.Q S v w)]
  · have j : ¬(¬G.onL (G.line v w) i ∨ G.special v i ∨ G.special w i) :=
      fun h' ↦ h ⟨hv.1,hw.1,hv.2.2.1,hw.2.2.1,h'⟩
    have hi := not_not.mp (not_or.mp j).1
    have ne : ¬(t v = .o (G.line v w) ∨ t w = .o (G.line v w)) :=
      or_imp.mpr ⟨fun h' ↦ j (.inr (.inl (hv.2.2.2 _ h' hi))),
        fun h' ↦ j (.inr (.inr (hw.2.2.2 _ h' hi)))⟩
    simp only [lineCost,if_neg ne,P.addO,if_pos hi]
    nlinarith [P.cq (e := e) v w,(P.h.Db (G.line v w)).1,(cv G S i).1]

theorem step (he : G.Outcome S i e) (ee : e = 1 ∨ e = 0 ∧ G.val S i = 0) :
    Frame.Step (G.frame (insert i r) S) (G.frame r (G.child r S i 0))
      (G.frame r (G.child r S i e)) (G.val S i) i := by
  have b := cv' G S i
  have u := P.valid' (e := 0) (.inl rfl)
  have w := P.valid' he
  refine ⟨b.1,by linarith [b.2],?_,?_,fun t v ↦ u.proj0 (t v) v,
    fun t v ↦ w.proj0 (t v) v,fun t v ↦ (P.projection (t v) v he ee).1,
    fun t v ↦ (P.projection (t v) v he ee).2.1,
    fun t v w ↦ ⟨P.decrease t v w,P.decrease t v w⟩,?_⟩
  · intro v
    simp only [frame,child]
    split
    · rcases ee with rfl|⟨rfl,q⟩
      · exact up_mean (cf_b G S v i) b
      · simp [up,q]
    · ring
  · intro v
    simp only [frame,child]
    by_cases h : v = i
    · subst v
      rcases ee with rfl|⟨rfl,q⟩ <;> simp [P.ix,P.ip, *] <;> ring
    · simp only [if_neg h]
      ring
  · intro t v w vw x y
    have a := (P.projection (t v) v he ee).2.2 x
    have b' := (P.projection (t w) w he ee).2.2 y
    rw [← max_add_add_right]
    exact max_le (P.increase t vw a b') (P.increase t vw a b')
end Play

def blank (G : Space V L) : History V L := ⟨fun _ ↦ G.m,fun _ ↦ 0,fun _ ↦ 0,fun _ _ ↦ 0⟩

theorem init (G : Space V L) : G.Valid univ G.blank := by
  have b := G.bp
  have m := G.hm
  have ht (v : V) : G.I G.blank v = 0 := by
    apply sum_eq_zero
    intro j _
    split <;> rfl
  constructor <;> (try simp only [ht]) <;> simp [blank,m.le,b.le,allows]
  all_goals first | exact fun l ↦ add_nonneg (G.ap l) (by positivity) | (intros; linarith [G.mb])

abbrev Sample (G : Space V L) := {S : History V L // G.Valid ∅ S}

def finalFrame (G : Space V L) (x : G.Sample) := G.frame ∅ x.val

theorem roll (G : Space V L) (r : Finset V) (S : History V L) (h : G.Valid r S)
    (sorted : ∀ x ∈ r, ∀ y ∉ r, y < x) : ∃ D, Frame.Dom G.finalFrame (G.frame r S) D := by
  induction r using Finset.induction_on_min generalizing S with
  | empty =>
    refine ⟨Avg.single ⟨S,h⟩,Frame.start G.finalFrame ⟨S,h⟩ (fun t v ↦ h.proj0 (t v) v)
      (fun t v w ↦ h.cost0 t v w)⟩
  | insert i r next ih =>
    have P : G.Play S r i := ⟨h,next,sorted _ (mem_insert_self ..)⟩
    have ord : ∀ x ∈ r, ∀ y ∉ r, y < x := by
      intro x hx y hy
      by_cases e : y = i
      · exact e ▸ next _ hx
      · exact sorted x (mem_insert_of_mem hx) y (by simp [hy,e])
    obtain ⟨e,he,ee⟩ : ∃ e, G.Outcome S i e ∧ (e = 1 ∨ e = 0 ∧ G.val S i = 0) := by
      by_cases a : G.enabled S i
      · exact ⟨1,.inr ⟨rfl,a⟩,.inl rfl⟩
      · exact ⟨0,.inl rfl,.inr ⟨rfl,if_neg a⟩⟩
    obtain ⟨E,hE⟩ := ih _ (P.valid' (e := 0) (.inl rfl)) ord
    obtain ⟨F,hF⟩ := ih _ (P.valid' he) ord
    exact Frame.blend (P.step he ee) hE hF

abbrev Law (G : Space V L) (D : Avg G.Sample) :=
  Frame.Dom G.finalFrame (G.frame univ G.blank) D

theorem exists_law (G : Space V L) : ∃ D, G.Law D :=
  G.roll _ _ G.init fun _ _ y hy ↦ False.elim (hy (mem_univ y))

end
end Sweep.Space

/-! ## Bounds on products with repeated sites -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {E : Avg G.Sample}

def unitWeight (G : Space V L) (u : V) (k : Kind L) (x : G.Sample) :=
  G.proj ∅ x.val k u / G.m

def wd (G : Space V L) (s : Finset V) (t : V → Kind L) (x : G.Sample) :=
  ∏ u ∈ s, G.unitWeight u (t u) x

theorem wd0 (x : G.Sample) (s : Finset V) (t : V → Kind L) : 0 ≤ G.wd s t x :=
  prod_nonneg fun _ _ ↦ div_nonneg (x.property.proj0 _ _) G.hm.le

theorem init_proj (G : Space V L) (v : V) (k : Kind L) : G.proj univ G.blank k v ≤ G.m := by
  have f : G.val G.blank v ≤ G.m := G.init.vz v
  have p := G.hm
  cases k with
  | z => exact le_rfl
  | o l =>
    have j : G.D G.blank l = 1 := by
      by_cases h : G.short l <;> norm_num [D,U,capacity,blank,loaded,h]
    simp only [proj,mem_univ,if_true,j,mul_one]
    split <;> first | exact f | exact p.le
  | _ => simpa only [proj,mem_univ,if_true] using f

theorem Law.wd_le (law : G.Law E) (s : Finset V) (t : V → Kind L) :
    E (G.wd s t) ≤ exp (pairCost s (G.cost G.blank t)) := by
  have hp : 0 < G.m ^ s.card := pow_pos G.hm _
  apply le_of_mul_le_mul_left _ hp
  rw [← E.scale]
  have eq (x : G.Sample) :
      G.m ^ s.card * G.wd s t x = ∏ v ∈ s, (G.finalFrame x).f t v := by
    unfold wd unitWeight
    rw [prod_div_distrib,prod_const] <;> try rfl
    apply mul_div_cancel₀ _ hp.ne'
  rw [E.cong eq]
  refine (law.2.2 t s).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  have a := prod_le_prod (s := s)
    (fun v _ ↦ G.init.proj0 (t v) v) (fun v _ ↦ G.init_proj v (t v))
  simpa only [prod_const] using! a

theorem Law.scalar (law : G.Law E) (s : Finset V) (t : V → Kind L) {c : ℝ}
    (hc : ∀ v ∈ s, ∀ w ∈ s, G.cost G.blank t v w ≤ c) :
    E (G.wd s t) ≤ exp (s.card * (s.card*c)) := by
  refine (law.wd_le s t).trans (exp_le_exp.mpr ?_)
  have h := sum_le_sum (s := s) (fun v hv ↦ sum_le_sum (s := s) (hc v hv))
  simpa only [sum_const,nsmul_eq_mul] using! h

def repeatCost (G : Space V L) (s : Finset V) (v : V) (b : ℝ) := if v ∈ s then b else G.m

def retag (s : Finset V) (t : V → Kind L) (v : V) (k : Kind L) :=
  if v ∈ s then t else Function.update t v k

theorem wd_add (s : Finset V) (t : V → Kind L) (v : V) (k : Kind L)
    (x : G.Sample) {b : ℝ} (hb : G.proj ∅ x.val k v ≤ b) :
    G.wd s t x * G.proj ∅ x.val k v ≤
    G.repeatCost s v b * G.wd (insert v s) (retag s t v k) x := by
  by_cases h : v ∈ s
  · simp only [repeatCost,retag,h,if_true,insert_eq_of_mem]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hb (wd0 ..)
  simp only [repeatCost,retag,h,if_false,wd,prod_insert h,Function.update_self]
  have j : (∏ u ∈ s, G.unitWeight u (Function.update t v k u) x) = G.wd s t x :=
    prod_congr rfl fun u hu ↦ by rw [Function.update_of_ne (by rintro rfl; contradiction)]
  rw [j,← mul_assoc,unitWeight,mul_div_cancel₀ _ G.hm.ne',mul_comm]
  exact le_rfl

def OK (A : V → Kind L → Prop) (s : Finset V) (t : V → Kind L) :=
  ∀ u ∈ s, A u (t u)

theorem OK.add {A : V → Kind L → Prop} {s : Finset V} {t : V → Kind L}
    {v : V} {k : Kind L} (a : OK A s t) (h : A v k) :
    OK A (insert v s) (retag s t v k) := by
  by_cases j : v ∈ s
  · simpa [retag,j] using a
  simp only [retag,j,if_false]
  intro u hu
  rcases mem_insert.mp hu with rfl|h'
  · simpa using h
  rw [Function.update_of_ne (by rintro rfl; contradiction)]
  exact a _ h'

def mass (E : Avg G.Sample) (F : G.Sample → ℝ) (s : Finset V) (t : V → Kind L) :=
  E fun x ↦ F x * G.wd s t x

def Bound (E : Avg G.Sample) (A : V → Kind L → Prop) (N : ℕ)
    (M : Finset V → ℝ) (F : G.Sample → ℝ) :=
  ∀ s t, OK A s t → s.card ≤ N → mass E F s t ≤ M s

theorem Bound.start {A : V → Kind L → Prop} {N : ℕ} {M : Finset V → ℝ}
    (h : ∀ s t, OK A s t → s.card ≤ N → E (G.wd s t) ≤ M s) :
    Bound E A N M (fun _ ↦ 1) :=
  fun s t a b ↦ by simpa only [mass,one_mul] using h s t a b

/-- Adjoin one requested factor. Its price is m on a new site and the given cap on an old site. -/
theorem add_weight (E : Avg G.Sample) {F Y : G.Sample → ℝ}
    (f : ∀ x, 0 ≤ F x) (y : ∀ x, 0 ≤ Y x) (s : Finset V) (t : V → Kind L)
    (v : V) (k : Kind L) {b : ℝ} (h : ∀ x : G.Sample, G.proj ∅ x.val k v ≤ b) :
    E (fun x ↦ F x * G.wd s t x * (G.proj ∅ x.val k v * Y x)) ≤
      G.repeatCost s v b * E (fun x ↦ F x *
        G.wd (insert v s) (retag s t v k) x * Y x) := by
  rw [← E.scale]
  apply E.mono
  intro x
  convert! mul_le_mul_of_nonneg_left (wd_add s t v k x (h x)) (mul_nonneg (f x) (y x)) using 1 <;>
    ring

theorem add_one (E : Avg G.Sample) {F : G.Sample → ℝ} (f : ∀ x, 0 ≤ F x)
    (s : Finset V) (t : V → Kind L) (v : V) (k : Kind L) {b : ℝ}
    (h : ∀ x : G.Sample, G.proj ∅ x.val k v ≤ b) :
    E (fun x ↦ F x * G.wd s t x * G.proj ∅ x.val k v) ≤ G.repeatCost s v b *
      mass E F (insert v s) (retag s t v k) := by
  simpa only [mul_one] using! add_weight E f (fun _ ↦ zero_le_one) s t v k h

theorem pc (G : Space V L) (i : V) (x : G.Sample) : G.proj ∅ x.val .p i ≤ G.b :=
  x.property.pb _
theorem xc (G : Space V L) (i : V) (x : G.Sample) : G.proj ∅ x.val .x i ≤ 1 := by
  change x.val.x i ≤ 1
  rcases x.property.x i with j|j <;> rw [j] <;> norm_num
theorem oc (G : Space V L) (l : L) (i : V) (x : G.Sample) :
    G.proj ∅ x.val (.o l) i ≤ 2*G.b := x.property.ob _ _

theorem rc0 (G : Space V L) (s : Finset V) (v : V) {b : ℝ} (h : 0 ≤ b) :
    0 ≤ G.repeatCost s v b := by
  unfold repeatCost
  split <;> first | exact h | exact G.hm.le

end
end Sweep.Space

/-! ## Moment estimates for sums of weights -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {E : Avg G.Sample}

def normZ (G : Space V L) (v : V) (x : G.Sample) := x.val.z v / G.m

theorem normZ0 (G : Space V L) (v : V) (x : G.Sample) : 0 ≤ G.normZ v x :=
  div_nonneg (x.property.z v) G.hm.le

theorem Law.norm (a : G.Law E) (v : V) : E (G.normZ v) = 1 := by
  let f := fun x : G.Sample ↦ x.val.z v
  have eq : E f = G.m := a.1 v
  unfold normZ
  simp only [div_eq_mul_inv]
  rw [E.right,eq,mul_inv_cancel₀ G.hm.ne']

theorem power {k d : ℕ} {A : V → Kind L → Prop} {M : Finset V → ℝ} {v : V}
    {H : G.Sample → ℝ} {c : ℝ} (hC : 0 ≤ c) (hH : ∀ x, 0 ≤ H x)
    (ha : A v .z)
    (init : ∀ s t, OK A s t → s.card ≤ 1+k*d → E (G.wd s t) ≤ M s)
    (step : ∀ (s : Finset V) t, OK A s t → s.card+d ≤ 1+k*d →
      ∀ (F : G.Sample → ℝ), (∀ x, 0 ≤ F x) → ∀ R : ℝ, 0 ≤ R →
      Bound E A (s.card+d) (fun u ↦ M u * R) F →
      E (fun x ↦ F x * G.wd s t x * H x) ≤ M s * R * c) :
    E (fun x ↦ G.normZ v x * H x ^ k) ≤ M {v} * c^k := by
  have iter (j : ℕ) (s : Finset V) (t) (a : OK A s t)
      (h : s.card+j*d ≤ 1+k*d) :
      mass E (fun x ↦ H x^j) s t ≤ M s * c^j := by
    induction j generalizing s t with
    | zero => simpa only [mass,pow_zero,one_mul,mul_one] using! (init s t a (by simpa using h))
    | succ j ih =>
      rw [Nat.succ_mul] at h
      have b : Bound E A (s.card+d) (fun u ↦ M u*c^j) (fun x ↦ H x^j) :=
        fun u m hu hcard ↦ ih u m hu (by omega)
      have e := step s t a (by omega) _ (fun x ↦ pow_nonneg (hH x) _) _
        (pow_nonneg hC _) b
      rw [pow_succ,← mul_assoc]
      convert! e using 1
      unfold mass
      apply congrArg E.val
      funext x
      ring
  have a : OK A {v} (fun _ ↦ .z) := by simpa [OK] using ha
  have h := iter k {v} _ a (by simp)
  refine le_trans (le_of_eq (E.cong ?_)) h
  intro x
  simp [wd,unitWeight,normZ,proj,mul_comm]

theorem scalar_card (law : G.Law E) {s : Finset V} (t : V → Kind L) {c : ℝ} {N : ℕ}
    (hc : 0 ≤ c) (hs : s.card ≤ N)
    (h : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → G.cost G.blank t v w ≤ c) :
    E (G.wd s t) ≤ exp (N*(N*c)) := by
  have h0 : ∀ v ∈ s, ∀ w ∈ s, G.cost G.blank t v w ≤ c := by
    intro v hv w hw
    by_cases e : v = w
    · simpa [e,cost] using hc
    · exact h v hv w hw e
  refine (law.scalar s t h0).trans (exp_le_exp.mpr ?_)
  have b : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  gcongr

theorem charge_bound (G : Space V L) (t : V → Kind L) (v w : V) :
    G.cost G.blank t v w ≤ 2*(G.d+G.b)+8*(G.A (G.line v w)+2*G.b) := by
  have b := G.bp
  have a := G.ap (G.line v w)
  have p := G.dp
  have q : G.Q G.blank v w = 0 := by
    apply sum_eq_zero
    intro j _
    split <;> rfl
  unfold cost lineCost
  rw [q,sub_zero,max_eq_right (by linarith : 0 ≤ G.d + G.b)]
  have s : ∑ i, G.blank.o (G.line v w) i = 0 := sum_eq_zero fun _ _ ↦ rfl
  rw [s]
  split_ifs <;> linarith

theorem scalar_global (law : G.Law E) {s : Finset V} (t : V → Kind L) {N : ℕ}
    (hd : G.d ≤ 1) (hs : s.card ≤ N) :
    E (G.wd s t) ≤ exp (N*(N*16 : ℝ)) := by
  apply scalar_card law t (by norm_num) hs
  intro v _ w _ _
  apply (charge_bound G t v w).trans
  have a := G.ab (G.line v w)
  split at a <;> linarith [G.bd]

theorem total_price (G : Space V L) (s a : Finset V) {b : ℝ} (hb : 0 ≤ b) :
    ∑ i ∈ a, G.repeatCost s i b ≤ a.card*G.m + s.card*b := by
  calc
    _ ≤ ∑ i ∈ a, (G.m + if i ∈ s then b else 0) := by
      apply sum_le_sum
      intro i _
      unfold repeatCost
      split <;> linarith [G.hm]
    _ = a.card*G.m + (a.filter (· ∈ s)).card*b := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ _ := by
      have h : a.filter (· ∈ s) ⊆ s := fun i hi ↦ (mem_filter.mp hi).2
      gcongr

theorem sumAvg {ι : Type} (E : Avg G.Sample) (F : G.Sample → ℝ) (s : Finset ι)
    (f : ι → G.Sample → ℝ) :
    E (fun x ↦ F x * (∑ i ∈ s, f i x)) = ∑ i ∈ s, E (fun x ↦ F x * f i x) := by
  simp only [mul_sum]
  exact E.sum s (fun i x ↦ F x * f i x)
end
end Sweep.Space

/-! ## Loss from a saturated line -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {E : Avg G.Sample}

def sites (G : Space V L) (v : V) (l : L) := univ.filter fun i ↦ G.onL l i ∧ i ≠ v

def spend (G : Space V L) (v : V) (l : L) (x : G.Sample) :=
  ∑ i ∈ G.sites v l, x.val.o l i

theorem spend0 (G : Space V L) (v : V) (l : L) (x : G.Sample) : 0 ≤ G.spend v l x :=
  sum_nonneg fun i _ ↦ x.property.o l i

theorem spendB (G : Space V L) (v : V) (l : L) (x : G.Sample) :
    ∑ i, x.val.o l i ≤ G.spend v l x + 2*G.b := by
  rw [← sum_erase_add _ _ (mem_univ v)]
  apply add_le_add _ (x.property.ob l v)
  apply le_of_eq
  symm
  apply sum_subset
  · intro i hi
    exact mem_erase.mpr ⟨(mem_filter.mp hi).2.2,mem_univ _⟩
  · intro i hi n
    exact x.property.off _ _ fun a ↦ n (mem_filter.mpr ⟨mem_univ _,a,(mem_erase.mp hi).1⟩)

def lineTag (G : Space V L) (v : V) (l : L) (i : V) (k : Kind L) :=
  (i = v ∧ k = .z) ∨ (G.onL l i ∧ k = .o l)

theorem line_moment (law : G.Law E) (k : ℕ) (v : V) (l : L) (hv : G.onL l v) :
    E (fun x ↦ G.normZ v x * G.spend v l x ^ k) ≤
    exp ((k+1:ℝ)*((k+1:ℝ)*(2*(G.d+G.b)))) *
      ((G.sites v l).card*G.m + (k+1:ℝ)*(2*G.b)) ^ k := by
  let C := exp ((k+1:ℝ)*((k+1:ℝ)*(2*(G.d+G.b))))
  have mb := G.hm
  have bb := G.bp
  have db := G.dp
  apply power (A := G.lineTag v l) (M := fun _ ↦ C) (d := 1) (by positivity) (G.spend0 v l)
    (Or.inl ⟨rfl,rfl⟩)
  · intro s t o ns
    change _ ≤ exp _
    have b : s.card ≤ k+1 := by omega
    have lt : 0 ≤ 2*(G.d+G.b) := by positivity
    rw [show (k:ℝ)+1 = ((k+1:ℕ):ℝ) by push_cast; rfl]
    apply scalar_card law t lt b
    intro i hi j hj ne
    have on : ∀ x ∈ s, G.onL l x := by
      intro x hx
      rcases o x hx with ⟨rfl,_⟩|h
      · exact hv
      · exact h.1
    have e := G.uniq ne (on _ hi) (on _ hj)
    have os : t i = .o l ∨ t j = .o l := by
      have u := o i hi
      have w := o j hj
      unfold lineTag at u w
      grind
    have q : G.Q G.blank i j = 0 := by
      apply sum_eq_zero
      intro u _
      split <;> rfl
    simp only [cost,if_neg ne,q,sub_zero,max_eq_right (by positivity : 0 ≤ G.d+G.b),
      lineCost,e,if_pos os,add_zero,le_refl]
  intro s t a ns F f R r M
  let B := fun i ↦ G.repeatCost s i (2*G.b)
  have bound (i) (hi : i ∈ G.sites v l) :
      E (fun x ↦ F x * G.wd s t x * x.val.o l i) ≤ B i * (C * R) := by
    have u : G.lineTag v l i (.o l) := .inr ⟨(mem_filter.mp hi).2.1,rfl⟩
    exact (add_one E f s t i _ (G.oc l i)).trans
      (mul_le_mul_of_nonneg_left (M _ _ (a.add u) (card_insert_le _ _))
        (G.rc0 _ _ (by positivity)))
  have p : (s.card : ℝ) ≤ k+1 := by exact_mod_cast (show s.card ≤ k+1 by omega)
  have b : ∑ i ∈ G.sites v l, B i ≤ (G.sites v l).card*G.m + (k+1:ℝ)*(2*G.b) :=
    (G.total_price s _ (by positivity)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right p (by positivity)))
  unfold spend
  rw [sumAvg E _ _ (fun i x ↦ x.val.o l i)]
  refine (sum_le_sum bound).trans ?_
  rw [← sum_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left b (mul_nonneg (exp_pos _).le r)
end
end Sweep.Space

/-! ## Risk from forbidden triples and the price of adding a pair -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {E : Avg G.Sample}

def risk (G : Space V L) (P : Finset (V × V)) (x : G.Sample) :=
  ∑ p ∈ P, x.val.p p.1 * x.val.x p.2

theorem risk0 (G : Space V L) (P : Finset (V × V)) (x : G.Sample) : 0 ≤ G.risk P x := by
  refine sum_nonneg fun p _ ↦ mul_nonneg (x.property.p _) ?_
  rcases x.property.x p.2 with h|h <;> rw [h] <;> norm_num

def low (G : Space V L) (a : ℝ) (i j : V) := i ≠ j ∧ a < G.A (G.line i j)

theorem low_comm {a : ℝ} {i j : V} (h : G.low a i j) : G.low a j i := by
  have e := G.uniq h.1.symm (G.right i j h.1) (G.left i j h.1)
  exact ⟨h.1.symm,e.symm ▸ h.2⟩

def regular (G : Space V L) (a : ℝ) (s : Finset V) := ∀ i ∈ s, ∀ j ∈ s, ¬G.low a i j

def exception (G : Space V L) (a : ℝ) (s : Finset V) (p : V × V) :=
  G.low a p.1 p.2 ∨ ∃ x ∈ s, G.low a p.1 x ∨ G.low a p.2 x

theorem reg_add {a : ℝ} {s : Finset V} {p : V × V} (h : G.regular a s)
    (n : ¬G.exception a s p) : G.regular a (insert p.2 (insert p.1 s)) := by
  unfold regular at *
  unfold exception at n
  have ns (v) : ¬G.low a v v := fun e ↦ e.1 rfl
  have nc : ¬G.low a p.2 p.1 := fun e ↦ n (.inl (low_comm e))
  have f (i) (hi : i ∈ s) : ¬G.low a i p.1 ∧ ¬G.low a i p.2 :=
    ⟨fun e ↦ n (.inr ⟨i,hi,.inl (low_comm e)⟩),fun e ↦ n (.inr ⟨i,hi,.inr (low_comm e)⟩)⟩
  simp only [mem_insert]
  grind

def weight (G : Space V L) (a B : ℝ) (s : Finset V) := if G.regular a s then 1 else B

theorem mass_pair {F : G.Sample → ℝ} (f : ∀ x, 0 ≤ F x) (s : Finset V)
    (t : V → Kind L) {A : ℝ} {M : Finset V → ℝ}
    (h : Bound E (fun _ _ ↦ True) (s.card+2) (fun u ↦ M u * A) F)
    {i j : V} (ne : j ≠ i) :
    E (fun x ↦ F x * G.wd s t x * (x.val.p i * x.val.x j)) ≤
      G.repeatCost s i G.b * G.repeatCost s j 1 * (M (insert j (insert i s)) * A) := by
  have x0 (x : G.Sample) : 0 ≤ x.val.x j := x.property.proj0 .x j
  have h1 := add_weight E f x0 s t i _ (G.pc i)
  have h2 := add_one E f (insert i s) (retag s t i .p) j _ (G.xc j)
  have h3 := h _ (retag (insert i s) (retag s t i .p) j .x) (fun _ _ ↦ trivial)
    (show (insert j (insert i s)).card ≤ s.card+2 by
      have := card_insert_le i s
      have := card_insert_le j (insert i s)
      omega)
  have b := G.rc0 s i G.bp.le
  have d := G.rc0 (insert i s) j zero_le_one
  have e : G.repeatCost (insert i s) j 1 = G.repeatCost s j 1 := by simp [repeatCost,ne]
  rw [mul_assoc,← e]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left h3 d)) b)

def price (G : Space V L) (a B : ℝ) (s : Finset V) (p : V × V) :=
  G.repeatCost s p.1 G.b * G.repeatCost s p.2 1 *
    G.weight a B (insert p.2 (insert p.1 s))

theorem price_bound (G : Space V L) (a : ℝ) {B : ℝ} (b : 1 ≤ B) (s : Finset V) (p : V × V) :
    G.price a B s p ≤ G.weight a B s * G.m ^ 2 +
      B * ((if G.exception a s p then G.m ^ 2 else 0) +
      (if p.1 ∈ s then G.m else 0) + (if p.2 ∈ s then G.m else 0) +
      (if p ∈ s ×ˢ s then 1 else 0)) := by
  have c := G.bd
  have m := G.hm
  have d := G.bp
  have ub : G.weight a B (insert p.2 (insert p.1 s)) ≤ B := by
    unfold weight
    split <;> linarith
  have lb : 1 ≤ G.weight a B s := by unfold weight; split <;> linarith
  have u : G.price a B s p ≤ G.repeatCost s p.1 G.b * G.repeatCost s p.2 1 * B :=
    mul_le_mul_of_nonneg_left ub (mul_nonneg (G.rc0 s p.1 d.le) (G.rc0 s p.2 zero_le_one))
  have z : 0 ≤ G.weight a B s * G.m ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have z' : 0 ≤ if G.exception a s p then G.m ^ 2 else (0 : ℝ) := by split <;> positivity
  have e : p ∈ s ×ˢ s ↔ p.1 ∈ s ∧ p.2 ∈ s := mem_product
  by_cases x : p.1 ∈ s
  · apply u.trans
    simp only [repeatCost,x,if_true,e,true_and]
    rw [mul_comm _ B]
    refine le_trans ?_ (le_add_of_nonneg_left z)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    split <;> nlinarith
  by_cases y : p.2 ∈ s
  · apply u.trans
    simp only [repeatCost,y,x,if_true,if_false,e,false_and]
    rw [mul_comm _ B]
    refine le_trans ?_ (le_add_of_nonneg_left z)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  simp only [price,repeatCost,x,y,e,false_and,if_false,add_zero,←sq]
  by_cases ex : G.exception a s p
  · rw [if_pos ex]
    exact (mul_le_mul_of_nonneg_left ub (sq_nonneg _)).trans
      (by rw [mul_comm _ B]; exact le_add_of_nonneg_left z)
  rw [if_neg ex,mul_zero,add_zero,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases g : G.regular a s
  · simp [weight,reg_add g ex,g]
  simpa only [weight,g,if_false] using ub

theorem price_sum (G : Space V L) (a : ℝ) {B C : ℝ} (b : 1 ≤ B)
    (s : Finset V) (P : Finset (V × V))
    (f : ((P.filter (G.exception a s)).card:ℝ)*G.m^2 +
        ((P.filter (fun p ↦ p.1 ∈ s)).card:ℝ)*G.m +
        ((P.filter (fun p ↦ p.2 ∈ s)).card:ℝ)*G.m + (s.card:ℝ)^2 ≤ C) :
    ∑ p ∈ P, G.price a B s p ≤ G.weight a B s * (P.card*G.m^2 + B*C) := by
  have ub : ∑ p ∈ P, (if p ∈ s ×ˢ s then (1:ℝ) else 0) ≤ (s.card:ℝ)^2 := by
    rw [sum_boole]
    have sub : (P.filter (· ∈ s ×ˢ s)) ⊆ s ×ˢ s := fun i hi ↦ (mem_filter.mp hi).2
    have h := card_le_card sub
    rw [card_product,←sq] at h
    exact_mod_cast h
  refine (sum_le_sum fun p hp ↦ G.price_bound a b s p).trans ?_
  rw [sum_add_distrib,sum_const,← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_filter,← sum_filter,← sum_filter]
  simp only [sum_const,nsmul_eq_mul]
  have h : 1 ≤ G.weight a B s := by unfold weight; split <;> linarith
  have d := G.hm
  have p : 0 ≤ C := le_trans (by positivity) f
  have b0 : 0 ≤ B := by linarith
  calc
    _ ≤ P.card*(G.weight a B s * G.m^2)+B*C := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ b0
      exact (add_le_add le_rfl ub).trans f
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg b0 p)]
end
end Sweep.Space

/-! ## Bounding the risk moment by separating exceptional pairs -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {E : Avg G.Sample}

def top (n : ℕ) := exp (n*(n*16 : ℝ))
def side (G : Space V L) (a : ℝ) (n : ℕ) :=
  exp ((n:ℝ)*((n:ℝ)*(2*(G.d+G.b)+8*(a+2*G.b))))

theorem one_top (n : ℕ) : 1 ≤ top n := Real.one_le_exp (by positivity)
theorem one_side (G : Space V L) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 1 ≤ G.side a n := by
  have p := G.bp
  have q := G.dp
  exact Real.one_le_exp (by positivity)

def exc (G : Space V L) (a : ℝ) (s : Finset V) (P : Finset (V × V)) :=
  ((P.filter (G.exception a s)).card:ℝ)*G.m^2 +
  ((P.filter (fun p ↦ p.1 ∈ s)).card:ℝ)*G.m +
  ((P.filter (fun p ↦ p.2 ∈ s)).card:ℝ)*G.m + (s.card:ℝ)^2

theorem risk_moment (law : G.Law E) (hd : G.d ≤ 1) (k : ℕ)
    {a C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C) (P : Finset (V × V))
    (ne : ∀ p ∈ P, p.2 ≠ p.1)
    (hC : ∀ s : Finset V, s.card ≤ 1+k*2 → G.exc a s P ≤ C) (v : V) :
    E (fun x ↦ G.normZ v x * G.risk P x ^ k) ≤
    G.side a (1+k*2) * (P.card*G.m^2 + top (1+k*2) * C)^k := by
  let N := 1+k*2
  let B := top N
  let D := G.side a N
  let M := fun s ↦ D*G.weight a B s
  have b : 1 ≤ B := one_top N
  have c : 1 ≤ D := G.one_side ha N
  have d : 0 ≤ D := by linarith
  have m := G.hm
  have bb : 0 ≤ B := by linarith
  have j : M {v} = D := by
    have h : G.regular a {v} := by simp [regular,low]
    simp [M,weight,h]
  change _ ≤ D * (P.card*G.m^2+B*C)^k
  rw [← j]
  apply power (A := fun _ _ ↦ True) (M := M) (d := 2) (by positivity) (G.risk0 _) trivial
  · intro s t _ hs
    by_cases g : G.regular a s
    · have p := G.bp
      have q := G.dp
      simp only [M,weight,g,if_true,mul_one]
      refine scalar_card law t (by positivity) hs ?_
      intro v hv w hw ne
      have l : G.A (G.line v w) ≤ a := le_of_not_gt fun h ↦ g _ hv _ hw ⟨ne,h⟩
      linarith [G.charge_bound t v w]
    · simp only [M,weight,g,if_false]
      exact (scalar_global law t hd hs).trans (le_mul_of_one_le_left bb c)
  intro s t _ ns F f R r h
  have est (p : V × V) (hp : p ∈ P) :
      E (fun x ↦ F x*G.wd s t x * (x.val.p p.1 * x.val.x p.2)) ≤
        G.price a B s p * (D*R) := by
    have u := mass_pair (E := E) (A := R) (M := M) f s t h (ne p hp)
    exact u.trans (by unfold M price; exact le_of_eq (by ring))
  unfold risk
  rw [sumAvg E (fun x ↦ F x*G.wd s t x) P (fun p x ↦ x.val.p p.1 * x.val.x p.2)]
  refine (sum_le_sum est).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (G.price_sum a b s P (hC s (by omega)))
    (mul_nonneg d r)).trans ?_
  unfold M
  exact le_of_eq (by ring)
end
end Sweep.Space

/-! ## Costs for earlier witnesses of a forbidden triple -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {E : Avg G.Sample}

def witnesses (G : Space V L) (A : Finset V) (c : ℝ) (x : G.Sample) :=
  c + ∑ j ∈ A, x.val.x j

def bill (G : Space V L) (s A : Finset V) (c : ℝ) :=
  c + ∑ j ∈ A, G.repeatCost s j 1

theorem witness0 (G : Space V L) (A : Finset V) {c : ℝ} (h : 0 ≤ c) (x : G.Sample) :
    0 ≤ G.witnesses A c x :=
  add_nonneg h (sum_nonneg fun i _ ↦ x.property.proj0 .x i)
theorem bill0 (G : Space V L) (s A : Finset V) {c : ℝ} (h : 0 ≤ c) :
    0 ≤ G.bill s A c := add_nonneg h (sum_nonneg fun i _ ↦ G.rc0 _ _ zero_le_one)

theorem bill_same (G : Space V L) (s : Finset V) {A : Finset V} (c : ℝ) {i : V} (h : i ∉ A) :
    G.bill (insert i s) A c = G.bill s A c := by
  unfold bill
  congr 1
  apply sum_congr rfl
  intro j hj
  have ne : j ≠ i := by rintro rfl; contradiction
  simp [repeatCost,ne]

theorem extra (G : Space V L) (s A : Finset V) (c : ℝ) (j : V) :
    G.repeatCost s j 1 * G.bill (insert j s) A c ≤
    G.repeatCost s j 1 * G.bill s A c + (if j ∈ A then G.m else 0) := by
  by_cases h : j ∈ A
  · rw [if_pos h]
    by_cases a : j ∈ s
    · rw [insert_eq_of_mem a]
      exact le_add_of_nonneg_right G.hm.le
    rw [show G.repeatCost s j 1 = G.m from if_neg a]
    have b : G.bill (insert j s) A c ≤ G.bill s A c + 1 := by
      unfold bill
      rw [← sum_erase_add _ _ h,← sum_erase_add _ (fun i ↦ G.repeatCost s i 1) h]
      have e : ∑ i ∈ A.erase j, G.repeatCost (insert j s) i 1 =
          ∑ i ∈ A.erase j, G.repeatCost s i 1 := by
        apply sum_congr rfl
        intro i hi
        simp [repeatCost,(mem_erase.mp hi).1]
      rw [e]
      simp only [repeatCost,mem_insert_self,if_true,if_neg a]
      linarith [G.hm]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left b G.hm.le
  · rw [if_neg h,G.bill_same s c h,add_zero]

theorem expect_witness (E : Avg G.Sample) (Y : G.Sample → ℝ) (A : Finset V) (c : ℝ) :
    E (fun x ↦ Y x * G.witnesses A c x) =
      c * E Y + ∑ j ∈ A, E (fun x ↦ Y x * x.val.x j) := by
  simp only [witnesses,mul_add]
  rw [E.add,E.right,mul_comm _ c,sumAvg E _ _ (fun j x ↦ x.val.x j)]

def Flat (E : Avg G.Sample) (N : ℕ) (R : ℝ) (F : G.Sample → ℝ) :=
  Bound E (fun _ _ ↦ True) N (fun _ ↦ R) F

theorem Flat.get {F : G.Sample → ℝ} {N : ℕ} {R : ℝ}
    (H : Flat E N R F) (s : Finset V) (t : V → Kind L) (h : s.card ≤ N) :
    mass E F s t ≤ R := H s t (fun _ _ ↦ trivial) h

theorem Flat.single {F : G.Sample → ℝ} {N : ℕ} {R : ℝ} (H : Flat E N R F)
    (f : ∀ x, 0 ≤ F x) (s : Finset V) (t : V → Kind L) (h : s.card + 1 ≤ N)
    (A : Finset V) {c : ℝ} (hc : 0 ≤ c) :
    E (fun x ↦ F x * G.wd s t x * G.witnesses A c x) ≤ G.bill s A c * R := by
  rw [expect_witness,bill,add_mul,sum_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (H.get s t (by omega)) hc)
  refine sum_le_sum fun i _ ↦ ?_
  exact (add_one E f s t i _ (G.xc i)).trans
    (mul_le_mul_of_nonneg_left (H.get _ _ ((card_insert_le i s).trans h))
      (G.rc0 s i zero_le_one))

theorem Flat.double {F : G.Sample → ℝ} {N : ℕ} {R : ℝ} (H : Flat E N R F)
    (f : ∀ x, 0 ≤ F x) (r : 0 ≤ R) (s : Finset V) (t : V → Kind L) (h : s.card + 2 ≤ N)
    (A B : Finset V) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    E (fun x ↦ F x * G.wd s t x * (G.witnesses A c x * G.witnesses B d x)) ≤
      (G.bill s A c * G.bill s B d + ((A ∩ B).card:ℝ)*G.m) * R := by
  have part (j) : E (fun x ↦ F x * G.wd s t x * G.witnesses B d x * x.val.x j) ≤
      (G.repeatCost s j 1 * G.bill s B d + (if j ∈ B then G.m else 0))*R := by
    have a := add_weight E f (G.witness0 B hd) s t j _ (G.xc j)
    have b := H.single f (insert j s) (retag s t j .x)
      (by have := card_insert_le j s; omega) B hd
    rw [show (fun x : G.Sample ↦ F x * G.wd s t x * G.witnesses B d x * x.val.x j) =
        (fun x ↦ F x * G.wd s t x * (G.proj ∅ x.val .x j * G.witnesses B d x)) by
          funext x; change _ = _ * (x.val.x j * _); ring]
    refine a.trans ((mul_le_mul_of_nonneg_left b (G.rc0 s j zero_le_one)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (G.extra s B d j) r
  rw [show (fun x : G.Sample ↦ F x*G.wd s t x*(G.witnesses A c x * G.witnesses B d x)) =
       (fun x ↦ F x*G.wd s t x*G.witnesses B d x*G.witnesses A c x) by funext x; ring,
       expect_witness]
  refine (add_le_add (mul_le_mul_of_nonneg_left (H.single f s t (by omega) B hd) hc)
    (sum_le_sum fun j _ ↦ part j)).trans ?_
  have eq : ∑ j ∈ A, (if j ∈ B then G.m else 0) = ((A ∩ B).card:ℝ)*G.m := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  rw [← sum_mul,sum_add_distrib,eq,← sum_mul]
  unfold bill
  exact le_of_eq (by ring)

theorem Flat.triple {F : G.Sample → ℝ} {N : ℕ} {R : ℝ} (H : Flat E N R F)
    (f : ∀ x, 0 ≤ F x) (r : 0 ≤ R) (s : Finset V) (t : V → Kind L) (h : s.card + 3 ≤ N)
    (i : V) (A B : Finset V) (ha : i ∉ A) (hb : i ∉ B) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    E (fun x ↦ F x * G.wd s t x * (x.val.p i*(G.witnesses A c x * G.witnesses B d x))) ≤
      G.repeatCost s i G.b * (G.bill s A c * G.bill s B d + ((A ∩ B).card:ℝ)*G.m) * R := by
  have j (x) := mul_nonneg (G.witness0 A hc x) (G.witness0 B hd x)
  have a := add_weight E f j s t i _ (G.pc i)
  have b := H.double f r (insert i s) (retag s t i .p)
    (by have := card_insert_le i s; omega) A B hc hd
  rw [G.bill_same s c ha,G.bill_same s d hb] at b
  rw [mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left b (G.rc0 s i G.bp.le))
end
end Sweep.Space

/-! ## Moment estimate for shared constraints -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {E : Avg G.Sample}

def off (G : Space V L) (v w : V) := univ.filter fun i ↦
  i < v ∧ i < w ∧ ¬G.onL (G.line v w) i

def tiny (G : Space V L) (v w : V) := univ.filter fun i ↦
  G.near v i ∨ G.near w i ∨ G.onL (G.line v w) i ∧ (G.special v i ∨ G.special w i)

def shortC (G : Space V L) (v i : V) : ℝ := if G.short (G.line v i) then 1 else 0

theorem shortC0 (G : Space V L) (v i : V) : 0 ≤ G.shortC v i := by unfold shortC; split <;> norm_num

def J (G : Space V L) (v i : V) := G.witnesses (G.W v i) (G.shortC v i)

def cross (G : Space V L) (v w : V) (x : G.Sample) :=
  ∑ i ∈ G.off v w, x.val.p i * (G.J v i x * G.J w i x)

theorem J0 (G : Space V L) (v i : V) (x : G.Sample) : 0 ≤ G.J v i x :=
  G.witness0 _ (G.shortC0 ..) x

theorem cross0 (G : Space V L) (v w : V) (x : G.Sample) : 0 ≤ G.cross v w x :=
  sum_nonneg fun i _ ↦ mul_nonneg (x.property.p i) (mul_nonneg (G.J0 ..) (G.J0 ..))

theorem J1 {v i} {x : G.Sample} (h : G.hit x.val v i) (n : ¬G.near v i) : 1 ≤ G.J v i x := by
  have nn (j : V) (hj : j ∈ G.W v i) : 0 ≤ x.val.x j := x.property.proj0 .x _
  rcases h with (a|⟨j,hj,q⟩)|a
  · exact False.elim (n a)
  · exact q.symm.le.trans ((single_le_sum nn hj).trans (le_add_of_nonneg_left (G.shortC0 ..)))
  · unfold J witnesses shortC
    rw [if_pos a]
    exact le_add_of_nonneg_right (sum_nonneg nn)

theorem crossQ (G : Space V L) (v w : V) (x : G.Sample) :
    G.Q x.val v w ≤ (G.tiny v w).card*G.b + G.cross v w x := by
  have eq : (G.tiny v w).card*G.b = ∑ i ∈ G.tiny v w, G.b := by rw [sum_const,nsmul_eq_mul]
  rw [eq]
  unfold Q tiny cross off
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have p := x.property.p i
  have z := mul_nonneg p (mul_nonneg (G.J0 v i x) (G.J0 w i x))
  have h := G.bp
  split
  · rename_i a
    split
    · exact (x.property.pb i).trans (le_add_of_nonneg_right (by split <;> positivity))
    · rename_i n
      have c : ¬G.onL (G.line v w) i := fun j ↦ n (.inr (.inr ⟨j,a.2.2.2.2.resolve_left
        (not_not.mpr j)⟩))
      rw [zero_add,if_pos ⟨a.1,a.2.1,c⟩]
      exact le_mul_of_one_le_right p (one_le_mul_of_one_le_of_one_le
        (J1 a.2.2.1 (fun u ↦ n (.inl u))) (J1 a.2.2.2.1 (fun u ↦ n (.inr (.inl u)))))
  · split_ifs <;> positivity

def unitBill (G : Space V L) (s : Finset V) (v i : V) :=
  G.bill s (G.W v i) (G.shortC v i)

def crossCost (G : Space V L) (s : Finset V) (v w : V) :=
  ∑ i ∈ G.off v w, G.repeatCost s i G.b *
    (G.unitBill s v i * G.unitBill s w i + ((G.W v i ∩ G.W w i).card:ℝ)*G.m)

theorem cross_moment (law : G.Law E) (hd : G.d ≤ 1) (k : ℕ) {C : ℝ}
    (hc : 0 ≤ C) (v w : V)
    (hC : ∀ s : Finset V, s.card ≤ 1+k*3 → G.crossCost s v w ≤ C) :
    E (fun x ↦ G.normZ v x * G.cross v w x ^ k) ≤ top (1+k*3) * C^k := by
  let B := top (1+k*3)
  apply power (A := fun _ _ ↦ True) (M := fun _ ↦ B) (d := 3) hc (G.cross0 v w) trivial
  · exact fun s t _ ns ↦ scalar_global law t hd ns
  intro s t _ ns F f R r h
  have u : Flat E (s.card+3) (B*R) F := h
  have br : 0 ≤ B * R := mul_nonneg (exp_pos _).le r
  have n (v i) : i ∉ G.W v i := fun j ↦ (lt_irrefl _) (G.early j)
  unfold cross
  rw [sumAvg E _ _ (fun i x ↦ x.val.p i * (G.J v i x * G.J w i x))]
  refine (sum_le_sum fun i hi ↦ u.triple f br s t le_rfl i _ _ (n v i) (n w i)
    (G.shortC0 v i) (G.shortC0 w i)).trans ?_
  rw [← sum_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hC s (by omega)) br
end
end Sweep.Space

/-! ## Combining the losses to obtain a large legal sample -/

namespace Sweep.Space
noncomputable section
open Finset Real
open scoped Classical
variable {V L : Type} [LinearOrder V] [Fintype V] {G : Space V L}
variable {E : Avg G.Sample}

def loss (G : Space V L) (v : V) (H : G.Sample → ℝ) (c : ℝ) (x : G.Sample) :=
  if c ≤ H x then G.normZ v x else 0

theorem loss0 (G : Space V L) (v : V) (H : G.Sample → ℝ) (c : ℝ) (x : G.Sample) :
    0 ≤ G.loss v H c x := by unfold loss; split <;> first | exact G.normZ0 .. | exact le_rfl

theorem markov (E : Avg G.Sample) (v : V) (H : G.Sample → ℝ) (n : ℕ) {c B : ℝ}
    (hc : 0 < c) (h : ∀ x, 0 ≤ H x)
    (p : E (fun x ↦ G.normZ v x * H x^n) ≤ B*c^n) : E (G.loss v H c) ≤ B := by
  apply le_of_mul_le_mul_right _ (pow_pos hc n)
  rw [← E.right]
  refine le_trans (E.mono ?_) p
  intro x
  unfold loss
  split
  · rename_i j
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le j _) (G.normZ0 ..)
  rw [zero_mul]
  exact mul_nonneg (G.normZ0 ..) (pow_nonneg (h _) _)

def lineList (G : Space V L) (v : V) := (univ.erase v).image (G.line v)

theorem ls_card (G : Space V L) (v : V) : (G.lineList v).card ≤ Fintype.card V :=
  card_image_le.trans ((card_le_card (erase_subset _ _)).trans_eq card_univ)

theorem ls_on {v : V} {l : L} (e : l ∈ G.lineList v) : G.onL l v := by
  obtain ⟨w,h,rfl⟩ := mem_image.mp e
  exact G.left _ _ (mem_erase.mp h).1.symm

def lostL (G : Space V L) (v : V) (x : G.Sample) :=
  ∑ l ∈ G.lineList v, G.loss v (G.spend v l) (G.A l-2*G.b) x

def lostQ (G : Space V L) (v : V) (x : G.Sample) :=
  ∑ w ∈ univ.erase v, G.loss v (G.cross v w) (G.d/2) x

structure Costs (G : Space V L) where
  a : ℝ
  C : ℝ
  R : ℝ
  T : ℝ
  pc : ℝ
  err : ℝ
  k : ℕ
  j : ℕ
  t : ℕ
  P : V → Finset (V × V)
  de : G.d ≤ 1
  dp : 0 < G.d
  ap : 0 ≤ a
  cp : 0 ≤ C
  rp : 0 < R
  pp : 0 ≤ pc
  ep : 0 ≤ err
  error : (Fintype.card V : ℝ)*err ≤ 0.001
  exposure : ∀ v (x : G.Sample), G.I x.val v ≤ T + G.risk (P v) x
  scale : G.m*exp (1.01*(T+R)) ≤ G.b
  ne : ∀ v p, p ∈ P v → p.2 ≠ p.1
  exc : ∀ v (s : Finset V), s.card ≤ 1+k*2 → G.exc a s (P v) ≤ C
  price : ∀ v, G.side a (1+k*2) * ((P v).card*G.m^2 + top (1+k*2)*C)^k ≤ 0.001*R^k
  pair : ∀ v w, v ≠ w → ∀ s : Finset V, s.card ≤ 1+j*3 → G.crossCost s v w ≤ pc
  tiny : ∀ v w, v ≠ w → (G.tiny v w).card*G.b ≤ G.d/2
  control : top (1+j*3)*pc^j ≤ err*(G.d/2)^j
  cover : ∀ l v, G.onL l v → l ∈ G.lineList v
  sep : ∀ l, 2*G.b < G.A l
  line : ∀ l v, G.onL l v →
    exp ((t+1:ℝ)*((t+1:ℝ)*(2*(G.d+G.b)))) *
      ((G.sites v l).card*G.m + (t+1:ℝ)*(2*G.b)) ^ t ≤ err*(G.A l-2*G.b)^t

namespace Costs
variable (c : G.Costs)
include c

theorem lost (v : V) (x : G.Sample) :
    G.normZ v x ≤ x.val.p v / G.m + G.loss v (G.risk (c.P v)) c.R x + G.lostL v x + G.lostQ v x := by
  have p := div_nonneg (x.property.p v) G.hm.le
  have r := G.loss0 v (G.risk (c.P v)) c.R x
  have l : 0 ≤ G.lostL v x := sum_nonneg fun _ _ ↦ G.loss0 ..
  have q : 0 ≤ G.lostQ v x := sum_nonneg fun _ _ ↦ G.loss0 ..
  by_cases z : 0 < x.val.z v
  swap
  · have u : G.normZ v x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt z) G.hm.le
    linarith
  by_cases b : x.val.z v ≤ G.b
  swap
  · have t : c.R ≤ G.risk (c.P v) x := by
      by_contra! h
      have i : 1.01*G.I x.val v ≤ 1.01*(c.T+c.R) := by linarith [c.exposure v x]
      exact b ((x.property.energy v).trans
        ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr i) G.hm.le).trans c.scale))
    rw [loss,if_pos t]
    linarith
  by_cases a : ∀ line, G.onL line v → ∑ j, x.val.o line j ≤ G.A line
  swap
  · push Not at a
    obtain ⟨line,onL,m⟩ := a
    have j : G.A line-2*G.b ≤ G.spend v line x := by linarith [G.spendB v line x]
    have u : G.loss v (G.spend v line) (G.A line-2*G.b) x ≤ G.lostL v x :=
      single_le_sum (f := fun y ↦ G.loss v (G.spend v y) (G.A y-2*G.b) x)
        (fun _ _ ↦ G.loss0 ..) (c.cover line v onL)
    rw [loss,if_pos j] at u
    linarith
  by_cases e : ∀ w, w ≠ v → G.Q x.val v w ≤ G.d
  · have u := x.property.closeV v (notMem_empty v) ⟨z,b,a,e⟩
    rw [u,normZ]
    linarith
  push Not at e
  obtain ⟨w,ne,k⟩ := e
  have j : G.d/2 ≤ G.cross v w x := by linarith [G.crossQ v w x,c.tiny v w ne.symm]
  have u : G.loss v (G.cross v w) (G.d/2) x ≤ G.lostQ v x :=
    single_le_sum (f := fun y ↦ G.loss v (G.cross v y) (G.d/2) x)
      (fun _ _ ↦ G.loss0 ..) (mem_erase.mpr ⟨ne,mem_univ w⟩)
  rw [loss,if_pos j] at u
  linarith

theorem line_loss (h : G.Law E) (v : V) : E (G.lostL v) ≤ 0.001 := by
  have est (l) (hl : l ∈ G.lineList v) :
      E (G.loss v (G.spend v l) (G.A l - 2*G.b)) ≤ c.err :=
    markov E _ _ c.t (sub_pos.mpr (c.sep l)) (G.spend0 v l)
      ((line_moment h c.t v l (ls_on hl)).trans (c.line l v (ls_on hl)))
  unfold lostL
  rw [E.sum (G.lineList v) (fun l ↦ G.loss v (G.spend v l) (G.A l - 2*G.b))]
  refine (sum_le_sum est).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.ls_card v)) c.ep).trans c.error

theorem pair_loss (h : G.Law E) (v : V) : E (G.lostQ v) ≤ 0.001 := by
  have est (w) (hw : w ∈ univ.erase v) :
      E (G.loss v (G.cross v w) (G.d/2)) ≤ c.err :=
    markov E _ _ c.j (half_pos c.dp) (G.cross0 v w)
      ((cross_moment h c.de c.j c.pp v w (c.pair _ _ (mem_erase.mp hw).1.symm)).trans c.control)
  unfold lostQ
  rw [E.sum (univ.erase v) (fun w ↦ G.loss v (G.cross v w) (G.d/2))]
  refine (sum_le_sum est).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) c.ep).trans c.error

theorem marginal (h : G.Law E) (v : V) :
    0.997*G.m ≤ E (fun x ↦ x.val.x v) := by
  have a := (risk_moment h c.de c.k c.ap c.cp (c.P v) (c.ne v) (c.exc v) v).trans (c.price v)
  have b := markov E v _ c.k c.rp (G.risk0 _) a
  have t := E.mono (c.lost v)
  rw [h.norm,E.add,E.add,E.add] at t
  have d : E (fun x ↦ x.val.p v/G.m) = E (fun x ↦ x.val.p v)/G.m := by
    simp only [div_eq_mul_inv,E.right]
  rw [d] at t
  have y := h.2.1 v
  change E (fun x ↦ x.val.x v - x.val.p v) = 0-0 at y
  rw [show (fun x : G.Sample ↦ x.val.x v - x.val.p v) = (fun x ↦ x.val.x v + (-1)*x.val.p v) by funext x; ring,E.add,E.scale] at y
  have r : 0.997 ≤ E (fun x ↦ x.val.p v)/G.m :=
    by linarith [c.line_loss h v,c.pair_loss h v]
  linarith [(le_div_iff₀ G.hm).mp r]

theorem many {n : ℕ} (h : (n:ℝ) < Fintype.card V * (0.997*G.m)) :
    ∃ x : G.Sample, (n:ℝ) < ∑ v, x.val.x v := by
  obtain ⟨E,e⟩ := G.exists_law
  by_contra! f
  have u := E.mono (f := fun x ↦ ∑ v, x.val.x v) (g := fun _ ↦ (n:ℝ)) f
  rw [E.const,E.sum univ (fun v x ↦ x.val.x v)] at u
  have g := (sum_le_sum (s := univ) (fun v _ ↦ c.marginal e v)).trans u
  rw [sum_const,nsmul_eq_mul,card_univ] at g
  exact h.not_ge g
end Costs
end
end Sweep.Space

/-! ## Integer vectors, determinants and primitive directions -/

namespace Sweep.Grid
noncomputable section
open Finset
open scoped Classical

abbrev Vec := ℤ × ℤ
abbrev Pt (n : ℕ) := Lex (Fin n × Fin n)
variable {n : ℕ}

def xy (v : Pt n) : Vec := ((ofLex v).1.val,(ofLex v).2.val)
def det (x y : Vec) := x.1*y.2 - x.2*y.1
def mag (x : Vec) := max x.1.natAbs x.2.natAbs
def axis (u x : Vec) := if u.2.natAbs ≤ u.1.natAbs then x.1 else x.2
def tri (v i j : Pt n) := det (xy i-xy v) (xy j-xy v)
def box (r : ℕ) := Icc (-(r:ℤ)) (r:ℤ) ×ˢ Icc (-(r:ℤ)) (r:ℤ)

theorem pt_card (n : ℕ) : Fintype.card (Pt n) = n^2 := by
  rw [Fintype.card_congr (ofLex : Pt n ≃ (Fin n × Fin n)),Fintype.card_prod,Fintype.card_fin,sq]

theorem xy_inj : Function.Injective (xy (n := n)) := by
  intro u v h
  apply ofLex.injective
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [xy,Int.natCast_inj] at a b
  exact Prod.ext (Fin.ext a) (Fin.ext b)

theorem dv_ne {i v : Pt n} (h : i ≠ v) : xy i-xy v ≠ 0 :=
  sub_ne_zero.mpr (xy_inj.ne h)

theorem ord {i v : Pt n} (h : i < v) :
    (xy i).1 < (xy v).1 ∨ (xy i).1 = (xy v).1 ∧ (xy i).2 < (xy v).2 := by
  have t := Prod.Lex.toLex_lt_toLex.mp (show toLex (ofLex i) < toLex (ofLex v) by simpa)
  simp only [xy,Int.ofNat_lt,Int.natCast_inj]
  rcases t with h|⟨h,k⟩
  · exact .inl h
  · exact .inr ⟨congrArg Fin.val h,k⟩

theorem xyb (v : Pt n) :
    0 ≤ (xy v).1 ∧ (xy v).1 < n ∧ 0 ≤ (xy v).2 ∧ (xy v).2 < n := by
  simp [xy]

theorem mb (v i : Pt n) : mag (xy i-xy v) < n := by
  have a := xyb v
  have b := xyb i
  simp only [mag,Prod.fst_sub,Prod.snd_sub]
  omega

theorem mp {x : Vec} (e : x ≠ 0) : 0 < mag x := by
  have a : ¬(x.1 = 0 ∧ x.2 = 0) := fun t ↦ e (Prod.ext t.1 t.2)
  unfold mag
  omega

theorem box_mem {r : ℕ} {u : Vec} : u ∈ box r ↔ mag u ≤ r := by
  simp only [box,mem_product,mem_Icc,mag]
  omega

theorem box_card (r : ℕ) : (box r).card = (2*r+1)^2 := by
  unfold box
  rw [card_product,Int.card_Icc,sq,show ((r:ℤ)+1- -r).toNat = 2*r+1 by omega]

theorem mag_neg (x : Vec) : mag (-x) = mag x := by simp [mag]
theorem rev (x y : Vec) : mag (x-y) = mag (y-x) := by rw [← mag_neg,neg_sub]
theorem axis_sub (u v w : Vec) : axis u (v-w) = axis u v-axis u w := by
  simp only [axis,Prod.fst_sub,Prod.snd_sub]; split <;> rfl

theorem axis_self (u : Vec) : (axis u u).natAbs = mag u := by
  unfold axis mag
  split <;> omega

theorem axis_grid (u : Vec) (v : Pt n) : 0 ≤ axis u (xy v) ∧ axis u (xy v) < n := by
  have := xyb v
  unfold axis
  split <;> omega

theorem det_swap (u v : Vec) : det u v = -det v u := by unfold det; ring
theorem det0 (u : Vec) : det u u = 0 := by unfold det; ring
theorem det_sub (u x y : Vec) : det u (x-y) = det u x - det u y := by
  simp [det]; ring

theorem ax_mag {u z : Vec} (un : u ≠ 0) (d : det u z = 0) :
    (axis u z).natAbs = mag z := by
  have a : u.1.natAbs*z.2.natAbs = u.2.natAbs*z.1.natAbs := by
    rw [← Int.natAbs_mul,← Int.natAbs_mul]
    exact congrArg _ (sub_eq_zero.mp d)
  have p := mp un
  unfold axis mag
  unfold mag at p
  split
  · have q : 0 < u.1.natAbs := by omega
    apply (max_eq_left _).symm
    exact le_of_mul_le_mul_left (a.le.trans (Nat.mul_le_mul_right _ (by omega))) q
  · have q : 0 < u.2.natAbs := by omega
    apply (max_eq_right _).symm
    exact le_of_mul_le_mul_left (a.ge.trans (Nat.mul_le_mul_right _ (by omega))) q

theorem det_trans {u z w : Vec} (n : z ≠ 0) (a : det u z = 0) (b : det z w = 0) :
    det u w = 0 := by
  by_cases h : z.1 = 0
  · have p : z.2 ≠ 0 := fun t ↦ n (Prod.ext h t)
    apply (mul_eq_zero.mp (show z.2*det u w = 0 by unfold det at *; linear_combination w.2*a + u.2*b)).resolve_left p
  apply (mul_eq_zero.mp (show z.1*det u w = 0 by unfold det at *; linear_combination w.1*a + u.1*b)).resolve_left h

theorem det_rev {u z : Vec} (a : det u z = 0) : det z u = 0 := by rw [det_swap, a,neg_zero]

theorem parallel_bound {u z : Vec} (d : det u z = 0) (x : Vec) :
    mag u * (det z x).natAbs ≤ mag z * (det u x).natAbs := by
  have e : axis u u * det z x = axis u z * det u x := by
    unfold axis det at *
    split
    · linear_combination -x.1*d
    · linear_combination -x.2*d
  have b : (axis u z).natAbs ≤ mag z := by unfold axis mag; split <;> omega
  rw [← axis_self,← Int.natAbs_mul,e,Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ b

theorem step_bound {u z x : Vec} (n : z ≠ 0) (d : det u z = 0) (a : det u x ≠ 0) :
    mag u ≤ mag z * (det u x).natAbs := by
  have nz : det z x ≠ 0 := fun h ↦ a (det_trans n d h)
  exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr nz)).trans (parallel_bound d x)

theorem tri_swap (u v w : Pt n) : tri u v w = -tri u w v := det_swap _ _
theorem tri_swap' (u v w : Pt n) : tri u v w = -tri v u w := by simp [tri,det]; ring
theorem tri_rot (u v w : Pt n) : tri u v w = tri v w u := by simp [tri,det]; ring
theorem tri_sub (u v w i : Pt n) : tri u v w - tri u v i = det (xy v-xy u) (xy w-xy i) :=
  by simp [tri,det]; ring

theorem fibers {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β) (f : α → β) (k : ℕ)
    (map : ∀ x ∈ s, f x ∈ t)
    (b : ∀ y ∈ t, (s.filter (fun x ↦ f x = y)).card ≤ k) :
    s.card ≤ t.card * k := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) (s := s) (fun x hx ↦ map x hx)]
  exact (sum_le_sum b).trans_eq (by rw [sum_const,smul_eq_mul])

theorem separated {α : Type} (s : Finset α) (f : α → ℤ) {r d : ℕ} (hr : 0 < r)
    (b : ∀ i ∈ s, 0 ≤ f i ∧ f i < n)
    (step : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r ≤ d*(f i-f j).natAbs) :
    s.card ≤ d*n/r + 1 := by
  let g (i : α) := (d*(f i).toNat)/r
  have q (i) (hi : i ∈ s) : g i ∈ range (d*n/r+1) := by
    have e : (f i).toNat ≤ n := by have := b _ hi; omega
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left d e)))
  have eq (i) : g i*r ≤ d*(f i).toNat ∧ d*(f i).toNat < g i*r+r := by
    exact ⟨Nat.div_mul_le_self _ _,(Nat.lt_mul_div_succ _ hr).trans_eq (by unfold g; ring)⟩
  have inj : Set.InjOn g ↑s := by
    intro i hi j hj e
    by_contra ne
    have a := step i hi j hj ne
    have k := eq i
    have t := eq j
    rw [e] at k
    have u := b i hi
    have v := b j hj
    rcases le_total (f i) (f j) with h|h
    · have z : d*(f j).toNat = d*(f i).toNat + d*(f i-f j).natAbs := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    · have z : d*(f i).toNat = d*(f j).toNat + d*(f i-f j).natAbs := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
  exact (card_le_card_of_injOn g (fun _ hx ↦ q _ hx) inj).trans_eq (card_range _)

theorem uniform {α : Type} (s : Finset α) (f : α → ℤ)
    (b : ∀ i ∈ s, 0 ≤ f i ∧ f i < n) (h : Set.InjOn f ↑s) : s.card ≤ n := by
  have u : Set.MapsTo f ↑s ↑(Ico 0 (n:ℤ)) := fun i hi ↦ mem_Ico.mpr (b _ hi)
  exact (card_le_card_of_injOn f u h).trans_eq (by simp)

end
end Sweep.Grid

/-! ## Grid lines and incidence bounds -/

namespace Sweep.Grid
noncomputable section
open Finset
open scoped Classical
variable {n h : ℕ}

def line (v i : Pt n) := univ.filter (fun x ↦ tri v i x = 0)
def incident (l : Finset (Pt n)) (x : Pt n) :=
  x ∈ l ∧ ∃ u v, u ≠ v ∧ line u v = l

theorem member {v i x : Pt n} : x ∈ line v i ↔ tri v i x = 0 := by simp [line]

theorem inc_left (v i : Pt n) (h : v ≠ i) : incident (line v i) v :=
  ⟨member.mpr (by simp [tri,det]),v,i,h,rfl⟩

theorem inc_right (v i : Pt n) (h : v ≠ i) : incident (line v i) i :=
  ⟨member.mpr (det0 _),v,i,h,rfl⟩

theorem inc_iff {v i : Pt n} (h : v ≠ i) (x) : incident (line v i) x ↔ tri v i x = 0 :=
  ⟨fun j ↦ member.mp j.1,fun e ↦ ⟨member.mpr e,v,i,h,rfl⟩⟩

theorem unique {l : Finset (Pt n)} {v i} (e : v ≠ i)
    (a : incident l v) (b : incident l i) : line v i = l := by
  rcases a with ⟨h,u,w,ne,rfl⟩
  have g := member.mp b.1
  have t := member.mp h
  have p : det (xy w-xy u) (xy i-xy v) = 0 := by rw [← tri_sub,g,t,sub_self]
  ext x
  rw [member,member]
  have q := tri_sub u w x v
  rw [t,sub_zero] at q
  rw [q]
  exact ⟨fun hx ↦ det_trans (dv_ne e.symm) p hx,
    fun hx ↦ det_trans (dv_ne ne.symm) (det_rev p) hx⟩

theorem ax_inj {u : Vec} (nu : u ≠ 0) (s : Finset (Pt n))
    (hs : ∀ i ∈ s, ∀ j ∈ s, det u (xy i-xy j) = 0) :
    Set.InjOn (fun i : Pt n ↦ axis u (xy i)) ↑s := by
  intro i hi j hj h
  by_contra e
  have a := ax_mag nu (hs i hi j hj)
  dsimp only at h
  rw [axis_sub,h,sub_self,Int.natAbs_zero] at a
  exact (mp (dv_ne e)).ne a

theorem line_card {v i : Pt n} (e : v ≠ i) : (line v i).card ≤ n := by
  refine uniform _ (fun x ↦ axis (xy i-xy v) (xy x))
    (fun x _ ↦ axis_grid _ x) (ax_inj (dv_ne e.symm) _ ?_)
  intro x hx y hy
  rw [← tri_sub,member.mp hx,member.mp hy,sub_self]

def lowV (u : Vec) (h : ℕ) : Prop := ∃ z ∈ box h, z ≠ 0 ∧ det u z = 0
def lowL (v i : Pt n) (h : ℕ) := lowV (xy i-xy v) h

theorem low_mono {u : Vec} {a b} (h : lowV u a) (e : a ≤ b) : lowV u b := by
  obtain ⟨x,hx,nx,q⟩ := h
  exact ⟨x,box_mem.mpr ((box_mem.mp hx).trans e),nx,q⟩

theorem low_of_col {v i j : Pt n} (iv : i ≠ v) (eq : tri v i j = 0)
    (a : lowL v i h) : lowL v j h := by
  obtain ⟨x,hx,nx,q⟩ := a
  exact ⟨x,hx,nx,det_trans (dv_ne iv) (det_rev eq) q⟩

theorem small {v i j : Pt n} {D : ℕ} (d : tri v i j ≠ 0)
    (a : (tri v i j).natAbs ≤ D) (b : lowL v i h) : mag (xy i-xy v) ≤ D*h := by
  obtain ⟨x,hx,nx,q⟩ := b
  rw [mul_comm]
  exact (step_bound nx q d).trans (Nat.mul_le_mul (box_mem.mp hx) a)

theorem sparse {v i : Pt n} (e : v ≠ i) (a : ¬lowL v i h) :
    (line v i).card ≤ n/(h+1)+1 := by
  let u := xy i - xy v
  have f : (line v i).card ≤ 1*n/(h+1)+1 := by
    apply separated _ (fun j ↦ axis u (xy j)) (by omega) (fun j _ ↦ axis_grid _ _)
    intro x hx y hy ne
    have k : det u (xy x-xy y) = 0 := by
      unfold u
      rw [← tri_sub,member.mp hx,member.mp hy,sub_self]
    rw [one_mul,← axis_sub,ax_mag (dv_ne e.symm) k]
    exact Nat.succ_le_of_lt (lt_of_not_ge fun p ↦ a ⟨_,box_mem.mpr p,dv_ne ne,k⟩)
  simpa only [one_mul] using f

def dirs (v : Pt n) (h : ℕ) := (box h).image fun u ↦
  univ.filter (fun i : Pt n ↦ det u (xy i - xy v) = 0)

theorem dirs_card (v : Pt n) (h : ℕ) : (dirs v h).card ≤ (2*h+1)^2 :=
  card_image_le.trans_eq (box_card h)

theorem has_dir {v i : Pt n} (e : v ≠ i) (a : lowL v i h) : line v i ∈ dirs v h := by
  obtain ⟨z,hz,nz,p⟩ := a
  refine mem_image.mpr ⟨z,hz,?_⟩
  ext x
  rw [member,mem_filter]
  exact ⟨fun b ↦ det_trans nz p b.2,fun b ↦ ⟨mem_univ _,det_trans (dv_ne e.symm) (det_rev p) b⟩⟩

theorem low_card {v : Pt n} {s : Finset (Pt n)} (a : ∀ i ∈ s, v ≠ i ∧ lowL v i h) :
    s.card ≤ (2*h+1)^2*n := by
  refine (fibers s (dirs v h) (line v) n
    (fun i hi ↦ has_dir (a _ hi).1 (a _ hi).2) ?_).trans (Nat.mul_le_mul_right n (dirs_card _ _))
  intro l _
  by_cases ne : (s.filter (fun i ↦ line v i = l)).Nonempty
  · obtain ⟨i,hi⟩ := ne
    have x := mem_filter.mp hi
    refine le_trans (card_le_card ?_) (line_card (a _ x.1).1)
    intro j hj
    have p := mem_filter.mp hj
    rw [x.2,← p.2]
    exact (inc_right _ _ (a _ p.1).1).1
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem low_cross_card {v w : Pt n} {s : Finset (Pt n)} (vw : v ≠ w)
    (a : ∀ i ∈ s, v ≠ i ∧ w ≠ i ∧ ¬incident (line v w) i ∧ lowL v i h ∧ lowL w i h) :
    s.card ≤ ((2*h+1)^2)^2 := by
  let f := fun i ↦ (line v i,line w i)
  have inj : Set.InjOn f ↑s := by
    intro i hi j hj e
    by_contra ne
    have p := a i hi
    have q := a j hj
    have b : line v i = line v j := congrArg Prod.fst e
    have c : line w i = line w j := congrArg Prod.snd e
    have ev := unique ne (inc_right _ _ p.1) (show incident (line v i) j by rw [b];exact inc_right _ _ q.1)
    have ew := unique ne (inc_right _ _ p.2.1)
      (show incident (line w i) j by rw [c];exact inc_right _ _ q.2.1)
    have z := unique vw (inc_left _ _ p.1)
      (show incident (line v i) w by rw [← ev,ew];exact inc_left _ _ p.2.1)
    exact p.2.2.1 (z.symm ▸ inc_right _ _ p.1)
  refine (card_le_card_of_injOn f (t := dirs v h ×ˢ dirs w h) ?_ inj).trans ?_
  · intro i hi
    have p := a i hi
    exact mem_product.mpr ⟨has_dir p.1 p.2.2.2.1,has_dir p.2.1 p.2.2.2.2⟩
  · rw [card_product,sq ((2*h+1)^2)]
    exact Nat.mul_le_mul (dirs_card _ _) (dirs_card _ _)
end
end Sweep.Grid

/-! ## Counting lattice points with a small nonzero determinant -/

namespace Sweep.Grid
noncomputable section
open Finset
open scoped Classical
variable {n D : ℕ} {α : Type}

theorem fiber_weight {β : Type} [DecidableEq β] (s : Finset α) (t : Finset β) (f : α → β)
    {w A : ℕ} (map : ∀ x ∈ s, f x ∈ t)
    (e : ∀ b ∈ t, (s.filter (fun x ↦ f x = b)).card * w ≤ A) :
    s.card*w ≤ t.card*A := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) (s := s) (fun x hx ↦ map x hx),sum_mul]
  exact (sum_le_sum e).trans_eq (by rw [sum_const,smul_eq_mul])

theorem project_bound {β : Type} [DecidableEq β] (s : Finset α) (f : α → β) {k : ℕ}
    (e : ∀ b ∈ s.image f, (s.filter (fun x ↦ f x = b)).card ≤ k) :
    s.card ≤ (s.image f).card*k :=
  fibers _ _ _ _ (fun _ h ↦ mem_image_of_mem _ h) e

def stripC (D : ℕ) := (2*D+1)*(D+1)

theorem int_count (D : ℕ) : (Icc (-(D:ℤ)) D).card = 2*D+1 := by rw [Int.card_Icc]; omega

theorem strip (s : Finset α) (u : Vec) (v : Pt n) (g : α → Pt n)
    (un : u ≠ 0) (b : mag u ≤ n) (inj : Set.InjOn g ↑s)
    (h : ∀ i ∈ s, det u (xy (g i)-xy v) ≠ 0 ∧ (det u (xy (g i)-xy v)).natAbs ≤ D) :
    s.card * mag u ≤ stripC D*n := by
  let f := fun i ↦ det u (xy (g i)-xy v)
  have H : s.card ≤ (Icc (-(D:ℤ)) D).card * (D*n/mag u+1) := by
    refine fibers _ _ f _ ?_ ?_
    · intro i hi
      have t : (f i).natAbs ≤ D := (h i hi).2
      rw [mem_Icc]; omega
    intro k _
    refine separated _ (fun i ↦ axis u (xy (g i))) (mp un) (fun i _ ↦ axis_grid _ _) ?_
    intro i hi j hj ne
    have a := mem_filter.mp hi
    have c := mem_filter.mp hj
    have z : det u (xy (g i)-xy (g j)) = 0 := by
      have q : f i = f j := a.2.trans c.2.symm
      unfold f at q
      rw [det_sub] at q ⊢
      rw [det_sub] at q
      linarith
    have gi : g i ≠ g j := fun e ↦ ne (inj a.1 c.1 e)
    rw [← axis_sub,ax_mag un z,mul_comm]
    exact (step_bound (dv_ne gi) z (h _ a.1).1).trans (Nat.mul_le_mul_left _ (h _ a.1).2)
  rw [int_count] at H
  refine (Nat.mul_le_mul_right _ H).trans ?_
  rw [mul_assoc,add_mul (D*n/mag u) 1,one_mul,stripC,mul_assoc (2*D+1) (D+1) n,add_mul D 1 n,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self _ _) b)

theorem strip_any (s : Finset α) (u : Vec) (v : Pt n) (g : α → Pt n)
    (un : u ≠ 0) (inj : Set.InjOn g ↑s)
    (h : ∀ i ∈ s, (det u (xy (g i)-xy v)).natAbs ≤ D) :
    s.card ≤ (2*D+1)*n := by
  let f := fun i ↦ det u (xy (g i)-xy v)
  rw [← int_count D]
  refine fibers _ _ f _ ?_ ?_
  · intro i hi
    have t : (f i).natAbs ≤ D := h i hi
    rw [mem_Icc]; omega
  intro k _
  refine uniform _ (fun i ↦ axis u (xy (g i))) (fun i _ ↦ axis_grid _ _) ?_
  intro i hi j hj e
  obtain ⟨a,h1⟩ := mem_filter.mp hi
  obtain ⟨b,h2⟩ := mem_filter.mp hj
  have z : det u (xy (g i)-xy (g j)) = 0 := by
    unfold f at h1 h2
    rw [det_sub] at h1 h2 ⊢
    linarith
  by_contra ne
  have gi : g i ≠ g j := fun e ↦ ne (inj a b e)
  have m := ax_mag un z
  try dsimp only at e
  rw [axis_sub,e,sub_self,Int.natAbs_zero] at m
  exact (mp (dv_ne gi)).ne m

theorem strip_box (s : Finset Vec) (u : Vec)
    (un : u ≠ 0) (h : ∀ i ∈ s, mag i ≤ n ∧ (det u i).natAbs ≤ D) :
    s.card ≤ (2*D+1)*(2*n+1) := by
  rw [← int_count D]
  apply fibers _ _ (det u)
  · intro i hi
    rw [mem_Icc]
    have := (h i hi).2
    omega
  intro k _
  rw [← int_count n]
  apply card_le_card_of_injOn (axis u)
  · intro i hi
    have g := (h i (mem_filter.mp hi).1).1
    apply mem_Icc.mpr
    unfold axis
    unfold mag at g
    split <;> omega
  intro i hi j hj e
  have z : det u (i-j) = 0 := by rw [det_sub,(mem_filter.mp hi).2,(mem_filter.mp hj).2,sub_self]
  by_contra ne
  have m := ax_mag un z
  try dsimp only at e
  rw [axis_sub,e,sub_self,Int.natAbs_zero] at m
  exact (mp (sub_ne_zero.mpr ne)).ne m

theorem shell_count (v : Pt n) (s : Finset (Pt n)) (r : ℕ) (a : 0 < r)
    (h : ∀ j ∈ s, mag (xy j-xy v) = r) : s.card ≤ 8*r := by
  have sub : box (r-1) ⊆ box r :=
    fun i hi ↦ box_mem.mpr ((box_mem.mp hi).trans (Nat.sub_le ..))
  refine (card_le_card_of_injOn (fun j : Pt n ↦ xy j - xy v) (t := box r \ box (r-1))
    (fun j hj ↦ mem_sdiff.mpr ⟨box_mem.mpr (h _ hj).le,fun b ↦ by
      have := box_mem.mp b; rw [h _ hj] at this;omega⟩)
      (fun _ _ _ _ e ↦ xy_inj (sub_left_inj.mp e))).trans ?_
  rw [card_sdiff_of_subset sub,box_card,box_card]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [Nat.succ_sub_one]
  exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.succ_eq_add_one]; exact le_of_eq (by ring))

theorem small_area_count (v : Pt n) (s : Finset (Pt n × Pt n))
    (h : ∀ p ∈ s, v ≠ p.1 ∧ tri v p.1 p.2 ≠ 0 ∧ (tri v p.1 p.2).natAbs ≤ D) :
    s.card ≤ n*(8*stripC D*n) := by
  rw [show n*(8*stripC D*n) = (Icc 1 n).card*(8*stripC D*n) by simp]
  let r := fun p : Pt n × Pt n ↦ mag (xy p.1 - xy v)
  refine fibers _ _ r _ (fun p hp ↦ mem_Icc.mpr ⟨mp (dv_ne (h p hp).1.symm),(mb v p.1).le⟩) ?_
  intro b hb
  let t := s.filter (fun p ↦ r p = b)
  have B : (t.image Prod.fst).card ≤ 8*b := by
    apply shell_count v _ _ (mem_Icc.mp hb).1
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hp).2
  have g : t.card*b ≤ (t.image Prod.fst).card*(stripC D*n) := by
    refine fiber_weight _ _ Prod.fst (fun _ h ↦ mem_image_of_mem _ h) ?_
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have pv := (h p (mem_filter.mp hp).1).1
    have rr : mag (xy p.1-xy v) = b := (mem_filter.mp hp).2
    rw [← rr]
    apply strip _ _ v Prod.snd (dv_ne pv.symm) (mb v _).le
    · intro x hx y hy e
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e
    intro q hq
    have z := mem_filter.mp hq
    rw [← z.2]
    exact (h q (mem_filter.mp z.1).1).2
  have h1 := g.trans (Nat.mul_le_mul_right _ B)
  rw [show 8*b*(stripC D*n) = 8*stripC D*n*b by ring] at h1
  exact le_of_mul_le_mul_right h1 (mem_Icc.mp hb).1
end
end Sweep.Grid

/-! ## Arithmetic estimates for the count of collinear triples -/

namespace Sweep.Grid
noncomputable section
open Finset Real
open scoped Classical
variable {n : ℕ}

theorem phi_even (j : ℕ) : (2*j).totient ≤ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases z : j = 0
    · simp [z]
    rcases Nat.even_or_odd j with h|h
    · rw [Nat.totient_two_mul_of_even h]
      obtain ⟨q,rfl⟩ := even_iff_two_dvd.mp h
      exact Nat.mul_le_mul_left 2 (ih q (by omega))
    · rw [Nat.totient_two_mul_of_odd h]
      exact Nat.totient_le _

theorem phi_series (n : ℕ) :
    ∑ i ∈ range (n+1), (i.totient:ℝ)/(i:ℝ)^2 ≤
      3/4 * (∑ i ∈ range (n+1), (i:ℝ)⁻¹) + 1/4 -
        (if Even n then 1/(4*((n:ℝ)+1)) else 0) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ _ (n+1),sum_range_succ _ (n+1)]
    push_cast
    have p : 0 < (n:ℝ)+1 := by positivity
    by_cases e : Even n
    · have k : ¬Even (n+1) := by simp [Nat.even_add,e]
      rw [if_neg k]
      rw [if_pos e] at ih
      have b : ((n+1).totient:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.totient_le (n+1)
      have j := div_le_div_of_nonneg_right b (sq_nonneg ((n:ℝ)+1))
      have t : ((n:ℝ)+1)/((n:ℝ)+1)^2 = ((n:ℝ)+1)⁻¹ := by field_simp
      rw [t] at j
      rw [one_div (4*((n:ℝ)+1)),mul_inv] at ih
      linarith
    · have k : Even (n+1) := by simp [Nat.even_add,e]
      rw [if_pos k]
      rw [if_neg e] at ih
      have b : 2*((n+1).totient:ℝ) ≤ (n:ℝ)+1 := by
        have g : 2*(n+1).totient ≤ n+1 := by
          obtain ⟨q,h⟩ := even_iff_two_dvd.mp k
          rw [h]
          exact Nat.mul_le_mul_left _ (phi_even q)
        exact_mod_cast g
      have j : ((n+1).totient:ℝ)/((n:ℝ)+1)^2 ≤ 1/2*((n:ℝ)+1)⁻¹ := by
        field_simp
        linarith
      have l : 1/(4*((n:ℝ)+1+1)) ≤ 1/4*((n:ℝ)+1)⁻¹ := by
        field_simp
        linarith
      linarith

theorem phi_log (n : ℕ) :
    ∑ d ∈ Icc 1 n, (d.totient:ℝ)/(d:ℝ)^2 ≤ 0.75 * log n + 1 := by
  have a (f : ℕ → ℝ) (z : f 0 = 0) : ∑ i ∈ range (n+1), f i = ∑ i ∈ Icc 1 n, f i := by
    have r : range (n+1) = insert 0 (Icc 1 n) := by ext x; simp; omega
    rw [r,sum_insert (by simp),z,zero_add]
  have b := phi_series n
  rw [a _ (by simp),a (fun i ↦ (i:ℝ)⁻¹) (by simp)] at b
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have q : 0 ≤ if Even n then 1/(4*((n:ℝ)+1)) else 0 := by split <;> positivity
  linarith

theorem gcd_sum_le (s : Finset (Pt n)) (g : Pt n → ℕ)
    (a : ∀ j ∈ s, g j ≤ n) (p : ∀ j ∈ s, 0 < g j)
    (b : ∀ d ∈ Icc 1 n, (s.filter (fun j ↦ d ∣ g j)).card ≤ n/d*(n/d+1)) :
    ((∑ j ∈ s, g j : ℕ):ℝ) ≤ (0.75*log n + 2)*n^2 := by
  have eq (j) (hj : j ∈ s) :
      g j = ∑ d ∈ Icc 1 n, if d ∣ g j then d.totient else 0 := by
    rw [← sum_filter]
    have t : (Icc 1 n).filter (· ∣ g j) = (g j).divisors := by
      ext x
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun k ↦ ⟨k.2,(p j hj).ne'⟩,fun k ↦ ⟨⟨Nat.pos_of_dvd_of_pos k.1 (p j hj),
        (Nat.le_of_dvd (p j hj) k.1).trans (a _ hj)⟩,k.1⟩⟩
    rw [t,Nat.sum_totient]
  rw [sum_congr rfl eq,sum_comm,Nat.cast_sum]
  have step (d) (hd : d ∈ Icc 1 n) :
      ((∑ j ∈ s, if d ∣ g j then d.totient else 0:ℕ):ℝ) ≤
        (d.totient:ℝ)/(d:ℝ)^2*(n:ℝ)^2 + n := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    have dn : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
    have e : (↑(s.filter (fun j ↦ d ∣ g j)).card:ℝ) ≤ (n:ℝ)/d*((n:ℝ)/d+1) := by
      refine (Nat.cast_le.mpr (b _ hd)).trans ?_
      push_cast
      have u : (↑(n/d):ℝ) ≤ (n:ℝ)/d := Nat.cast_div_le
      gcongr
    have t : (↑d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ d.totient)).trans ?_
    have u : (n:ℝ)/d * d.totient ≤ n :=
      (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq (div_mul_cancel₀ _ dn.ne')
    exact le_trans (le_of_eq (show (n:ℝ)/d*((n:ℝ)/d+1)*d.totient =
      (d.totient:ℝ)/(d:ℝ)^2*(n:ℝ)^2 + (n:ℝ)/d * d.totient by field_simp))
      (add_le_add le_rfl u)
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,Nat.card_Icc]
  simp only [Nat.add_sub_cancel_right]
  linarith [mul_le_mul_of_nonneg_right (phi_log n) (sq_nonneg (n:ℝ))]

end
end Sweep.Grid

/-! ## Counting collinear pairs preceding a fixed vertex -/

namespace Sweep.Grid
noncomputable section
open Finset Real
open scoped Classical
variable {n : ℕ}

def gap (v j : Pt n) := Int.gcd (xy v-xy j).1 (xy v-xy j).2
def left (v : Pt n) := univ.filter (fun j : Pt n ↦ (xy j).1 < (xy v).1)

theorem g_small (v j : Pt n) (h : j ∈ left v) : 0 < gap v j ∧ gap v j ≤ n := by
  have x := (mem_filter.mp h).2
  have a : 0 < (xy v-xy j).1.natAbs := by simp only [Prod.fst_sub]; omega
  have b := mb j v
  unfold mag at b
  exact ⟨Nat.gcd_pos_of_pos_left _ a,(Nat.gcd_le_left _ a).trans (by omega)⟩

theorem common_gcd (v j : Pt n) (d : ℕ) (h : d ∣ gap v j) :
    (d:ℤ) ∣ (xy v-xy j).1 ∧ (d:ℤ) ∣ (xy v-xy j).2 := by
  rw [Int.ofNat_dvd_left,Int.ofNat_dvd_left]
  exact ⟨dvd_trans h (Nat.gcd_dvd_left ..),dvd_trans h (Nat.gcd_dvd_right ..)⟩

theorem div_count (v : Pt n) (d : ℕ) (hd : 0 < d) :
    ((left v).filter fun j ↦ d ∣ gap v j).card ≤ n/d * (n/d+1) := by
  let s := (left v).filter fun j ↦ d ∣ gap v j
  let f := fun j : Pt n ↦ (xy v-xy j).1.natAbs/d
  have eq (j : Pt n) (hj : j ∈ s) : (xy v-xy j).1 = (f j*d:ℕ) := by
    have a := mem_filter.mp hj
    have p := (mem_filter.mp a.1).2
    have q := (common_gcd _ _ d a.2).1
    unfold f
    rw [Nat.div_mul_cancel (Int.ofNat_dvd_left.mp q)]
    simp only [Prod.fst_sub]
    omega
  suffices s.card ≤ (Icc 1 (n/d)).card*(n/d+1) by simpa using this
  apply fibers s _ f
  · intro j hj
    have a := (mem_filter.mp (mem_filter.mp hj).1).2
    have k := eq _ hj
    have b := mb j v
    unfold mag at b
    simp only [Prod.fst_sub] at k b
    apply mem_Icc.mpr
    constructor
    · by_contra! h
      rw [show f j = 0 by omega,zero_mul] at k
      omega
    · exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
  intro k _
  suffices (s.filter (fun j ↦ f j = k)).card ≤ 1*n/d + 1 by simpa using this
  apply separated _ (fun j : Pt n ↦ (xy j).2) hd (fun j _ ↦ (xyb j).2.2)
  intro i hi j hj ne
  obtain ⟨a,u⟩ := mem_filter.mp hi
  obtain ⟨b,t⟩ := mem_filter.mp hj
  have c := eq _ a
  have g := eq _ b
  rw [u] at c
  rw [t] at g
  have y : (xy i).2 - (xy j).2 ≠ 0 := by
    intro h
    apply ne
    apply xy_inj
    apply Prod.ext <;> simp only [Prod.fst_sub] at * <;> omega
  have w : (d:ℤ) ∣ (xy i).2 - (xy j).2 := by
    have q := dvd_sub (common_gcd v j d (mem_filter.mp b).2).2
      (common_gcd v i d (mem_filter.mp a).2).2
    simp only [Prod.snd_sub] at q
    convert! q using 1
    ring
  rw [one_mul]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr y) (Int.ofNat_dvd_left.mp w)

theorem index_fiber {v j : Pt n} (x : j ∈ left v) (s : Finset (Pt n × Pt n))
    (h : ∀ p ∈ s, p.2 = j ∧ j < p.1 ∧ p.1 < v ∧ tri v p.1 j = 0) :
    s.card ≤ gap v j + 1 := by
  let u := xy v - xy j
  let g := gap v j
  have un : 0 < u.1 := sub_pos.mpr (mem_filter.mp x).2
  have gp : (0:ℤ) < g := by exact_mod_cast (g_small v j x).1
  let f := fun p : Pt n × Pt n ↦
    Int.gcdA u.1 u.2 * (xy p.1-xy j).1 + Int.gcdB u.1 u.2 * (xy p.1-xy j).2
  have eq (p) (hp : p ∈ s) : u.1*f p = (g:ℤ)*((xy p.1).1-(xy j).1) := by
    have q : det u (xy p.1-xy j) = 0 := by
      change tri j v p.1 = 0
      rw [← tri_rot,← tri_rot]
      exact (h p hp).2.2.2
    have t : (g:ℤ) = u.1 * u.1.gcdA u.2 + u.2 * u.1.gcdB u.2 := Int.gcd_eq_gcd_ab ..
    unfold f
    rw [t]
    simp only [det,Prod.fst_sub,Prod.snd_sub] at q ⊢
    linear_combination (u.1.gcdB u.2)*q
  have b : s.card ≤ (Icc 0 (g:ℤ)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      have a := ord (h p hp).2.1
      have c := ord (h p hp).2.2.1
      have e := eq _ hp
      apply mem_Icc.mpr
      constructor
      · exact nonneg_of_mul_nonneg_right (by rw [e]; exact mul_nonneg gp.le (by omega)) un
      apply le_of_mul_le_mul_left _ un
      rw [e,mul_comm u.1]
      exact mul_le_mul_of_nonneg_left (show (xy p.1).1-(xy j).1 ≤ (xy v).1-(xy j).1 by omega) gp.le
    intro p hp q hq e
    have a := eq p hp
    rw [e,eq q hq] at a
    have z := mul_left_cancel₀ gp.ne' a
    have col (p) (hp : p ∈ s) : det u (xy p.1-xy j) = 0 := by
      change tri j v p.1 = 0
      rw [← tri_rot,← tri_rot]
      exact (h p hp).2.2.2
    have d := col p hp
    have t := col q hq
    simp only [det,Prod.fst_sub,Prod.snd_sub] at d t
    rw [z] at t
    have k : (xy p.1).2 - (xy j).2 = (xy q.1).2 - (xy j).2 :=
      mul_left_cancel₀ un.ne' (by linarith)
    exact Prod.ext (xy_inj (Prod.ext (by omega) (by omega))) ((h p hp).1.trans (h q hq).1.symm)
  rw [Int.card_Icc] at b
  change s.card ≤ g+1
  omega

theorem collinear (v : Pt n) (s : Finset (Pt n × Pt n))
    (h : ∀ p ∈ s, p.2 < p.1 ∧ p.1 < v ∧ tri v p.1 p.2 = 0) :
    (s.card:ℝ) ≤ (0.75*log n + 4)*(n:ℝ)^2 := by
  let t := s.filter fun p ↦ p.2 ∈ left v
  let u := s.filter fun p ↦ p.2 ∉ left v
  have a : t.card ≤ (∑ j ∈ left v, gap v j) + n^2 := by
    have c : (left v).card ≤ n^2 := (card_le_univ _).trans_eq (pt_card n)
    rw [card_eq_sum_card_fiberwise (s := t) (t := left v) (f := Prod.snd)
      (fun p hp ↦ (mem_filter.mp hp).2)]
    have j (x) (hx : x ∈ left v) :
        (t.filter (fun p ↦ p.2 = x)).card ≤ gap v x + 1 := by
      apply index_fiber hx
      intro p hp
      obtain ⟨z,k⟩ := mem_filter.mp hp
      have y := h p (mem_filter.mp z).1
      subst x
      exact ⟨rfl,y⟩
    exact (sum_le_sum j).trans (by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one];omega)
  have b : u.card ≤ n^2 := by
    have eq (p) (hp : p ∈ u) : (xy p.1).1 = (xy v).1 ∧ (xy p.2).1 = (xy v).1 := by
      have k := mem_filter.mp hp
      have w := h _ k.1
      have j := ord w.1
      have l := ord w.2.1
      simp [left] at k
      omega
    rw [← pt_card n]
    let F := fun p : Pt n × Pt n ↦ toLex ((ofLex p.1).2,(ofLex p.2).2)
    refine (card_le_card_of_injOn F (t := univ) (fun _ _ ↦ mem_univ _) ?_).trans_eq card_univ
    intro p hp q hq e
    have t := toLex.injective e
    have yt := congrArg Prod.snd t
    exact Prod.ext (xy_inj (Prod.ext ((eq _ hp).1.trans (eq _ hq).1.symm)
      (congrArg (fun x : Fin n ↦ (x.val:ℤ)) (congrArg Prod.fst t))))
      (xy_inj (Prod.ext ((eq _ hp).2.trans (eq _ hq).2.symm)
      (congrArg (fun x : Fin n ↦ (x.val:ℤ)) yt)))
  have c : t.card+u.card = s.card := card_filter_add_card_filter_not _
  have q : s.card ≤ (∑ j ∈ left v, gap v j) + n^2+n^2 := by omega
  have U := gcd_sum_le (left v) (gap v) (fun j hj ↦ (g_small _ _ hj).2)
    (fun j hj ↦ (g_small _ _ hj).1) (fun d hd ↦ div_count v d (mem_Icc.mp hd).1)
  have Q := Nat.cast_le (α := ℝ) |>.mpr q
  simp only [Nat.cast_add,Nat.cast_pow] at Q
  linarith

end
end Sweep.Grid

/-! ## The sweep on the square grid, with close pairs forbidden -/

namespace Sweep.Grid
noncomputable section
open Finset Real
open scoped Classical
variable {n D t : ℕ}

def H (t : ℕ) := t^10
def rad (D t : ℕ) := D*H t

def eligible (D t : ℕ) (v i j : Pt n) :=
  tri v i j = 0 ∨ ((tri v i j).natAbs ≤ D ∧
    rad D t < mag (xy i-xy v) ∧ rad D t < mag (xy j-xy v) ∧ rad D t < mag (xy j-xy i))

theorem elig_rev {i j v : Pt n} (h : eligible D t v i j) : eligible D t v j i := by
  unfold eligible
  rw [tri_swap,Int.natAbs_neg,neg_eq_zero,rev (xy i) (xy j)]
  unfold eligible at h
  tauto

def before (D t : ℕ) (v i : Pt n) :=
  univ.filter fun j ↦ j < i ∧ i < v ∧ eligible D t v i j

def pairs (D t : ℕ) (v : Pt n) :=
  univ.filter fun p : Pt n × Pt n ↦ p.2 ∈ before D t v p.1

theorem memB {v i j : Pt n} : j ∈ before D t v i ↔
    j < i ∧ i < v ∧ eligible D t v i j := by simp [before]

theorem memP {v : Pt n} {p : Pt n × Pt n} : p ∈ pairs D t v ↔
    p.2 < p.1 ∧ p.1 < v ∧ eligible D t v p.1 p.2 := by simp [pairs,memB]

theorem cardP (D t : ℕ) (v : Pt n) :
    ((pairs D t v).card:ℝ) ≤ (0.75*log n + 4 + 8*stripC D)*(n:ℝ)^2 := by
  let s := pairs D t v
  let p := fun x : Pt n × Pt n ↦ tri v x.1 x.2 = 0
  have h := collinear v (s.filter p) (fun x hx ↦
    ⟨(memP.mp (mem_filter.mp hx).1).1,(memP.mp (mem_filter.mp hx).1).2.1,(mem_filter.mp hx).2⟩)
  have b : (s.filter fun x ↦ ¬p x).card ≤ n * (8*stripC D*n) := by
    apply small_area_count v
    intro x hx
    have c := mem_filter.mp hx
    have u := memP.mp c.1
    exact ⟨u.2.1.ne',c.2,(u.2.2.resolve_left c.2).1⟩
  change (s.card:ℝ) ≤ _
  have e := card_filter_add_card_filter_not (s := s) p
  rw [← e,Nat.cast_add]
  have q := Nat.cast_le (α := ℝ) |>.mpr b
  push_cast at q
  linarith

theorem nsum (D t : ℕ) (v : Pt n) :
    ∑ i : Pt n, (before D t v i).card = (pairs D t v).card := by
  rw [card_eq_sum_card_fiberwise (s := pairs D t v) (f := Prod.fst) (t := univ)
    (fun _ _ ↦ mem_univ _)]
  apply sum_congr rfl
  intro i _
  apply card_bij (fun j _ ↦ (i,j))
  · intro j hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  · intro j _ k _ h
    exact congrArg Prod.snd h
  · intro p hp
    obtain ⟨a,rfl⟩ := mem_filter.mp hp
    exact ⟨p.2,(mem_filter.mp a).2,rfl⟩

structure Base (n t : ℕ) : Prop where
  ht : 2000 ≤ (t:ℝ)
  lower : (t:ℝ)^300 ≤ n
  upper : (n:ℝ) ≤ (t:ℝ)^301

namespace Base
variable (a : Base n t)
include a
theorem ht1 : 1 ≤ (t:ℝ) := by linarith [a.ht]
theorem tp : 0 < (t:ℝ) := by linarith [a.ht]
theorem leN (k : ℕ) (h : k ≤ 300) : (t:ℝ)^k ≤ n :=
  (pow_le_pow_right₀ a.ht1 h).trans a.lower
theorem tn : (t:ℝ) ≤ n := by simpa only [pow_one] using a.leN 1 (by decide)
theorem bn : 2000 ≤ (n:ℝ) := a.ht.trans a.tn
theorem np : 0 < (n:ℝ) := a.tp.trans_le a.tn
theorem hpn : 0 < H t := pow_pos (by exact_mod_cast a.tp) 10
theorem hn : H t ≤ n := by exact_mod_cast a.leN 10 (by decide)
theorem mbd : 1.02 / (n:ℝ) ≤ 1 / (t:ℝ)^30 := by
  have p := a.tp
  rw [div_le_div_iff₀ a.np (by positivity),one_mul]
  have u := a.leN 31 (by decide)
  rw [pow_succ] at u
  nlinarith [mul_le_mul_of_nonneg_right a.ht (pow_nonneg p.le 30)]
theorem bbd : 1 / (t:ℝ)^30 ≤ 1/200 := by
  exact one_div_le_one_div_of_le (by norm_num) ((show (200:ℝ) ≤ t by linarith [a.ht]).trans
    (le_self_pow₀ a.ht1 (by decide)))
end Base

def large (l : Finset (Pt n)) := n/2 + 1 < l.card

def allowance (t : ℕ) (l : Finset (Pt n)) : ℝ :=
  1.1*(min l.card n : ℕ) / (n:ℝ) + 1/(t:ℝ)

theorem allowance_bound (a : Base n t) (l : Finset (Pt n)) :
    allowance t l ≤ if large l then 1.2 else 0.6 := by
  unfold allowance
  have p := a.np
  have y : 1/(t:ℝ) ≤ 0.001 := by rw [div_le_iff₀ a.tp]; linarith [a.ht]
  have e : (↑(min l.card n):ℝ) ≤ n := Nat.cast_le.mpr (min_le_right _ _)
  split
  · have b : 1.1*(min l.card n : ℕ)/(n:ℝ) ≤ 1.1 := by rw [div_le_iff₀ p]; linarith
    linarith
  rename_i h
  unfold large at h
  have u : 2*(min l.card n:ℕ) ≤ n+2 := by omega
  have w : 2*(min l.card n:ℕ) ≤ (n:ℝ)+2 := by exact_mod_cast u
  have b : 1.1*(min l.card n : ℕ)/(n:ℝ) ≤ 0.59 := by
    rw [div_le_iff₀ p]; linarith [a.bn]
  linarith

def board (a : Base n t) (D : ℕ) : Space (Pt n) (Finset (Pt n)) where
  onL := incident
  line := line
  left := inc_left
  right := inc_right
  uniq := unique
  short := large
  near v i := mag (xy i-xy v) ≤ rad D t
  W := before D t
  early h := (memB.mp h).1
  incl x i h := memB.mpr ⟨x,i,.inl (member.mp h.1)⟩
  m := 1.02/n
  b := 1/(t:ℝ)^30
  d := 1/(t:ℝ)^3
  A := allowance t
  hm := by have := a.np;positivity
  mb := a.mbd
  bd := a.bbd
  dp := by positivity
  ap _ := by unfold allowance; positivity
  ab := allowance_bound a

theorem member_lineList {V L : Type} [Fintype V] [LinearOrder V] (G : Space V L) (v i : V)
    (l : L) (h : i ≠ v) (e : G.line v i = l) : l ∈ G.lineList v :=
  mem_image.mpr ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩,e⟩

theorem cover (a : Base n t) (D : ℕ) (l : Finset (Pt n)) (v : Pt n) (h : incident l v) :
    l ∈ (board a D).lineList v := by
  obtain ⟨hv,i,j,ne,rfl⟩ := h
  have c : incident (line i j) v := ⟨hv,i,j,ne,rfl⟩
  by_cases e : i = v
  · subst i
    exact member_lineList _ _ j _ ne.symm rfl
  exact member_lineList _ _ i _ e (unique (Ne.symm e) c (inc_left _ _ ne))

theorem large_low {v i : Pt n} (e : v ≠ i) (h : large (line v i)) : lowL v i 1 :=
  by_contra fun a ↦ (not_lt_of_ge (sparse e a)) h

end
end Sweep.Grid

/-! ## Individual constraints and short distances -/

namespace Sweep.Grid
noncomputable section
open Finset
open scoped Classical
variable {n t D H' : ℕ} {v i j w : Pt n}

theorem union_split {α : Type} (s : Finset α) (f : α → Prop) [DecidablePred f]
    {r : ℕ} {a b : ℕ} (u : (s.filter f).card*r ≤ a)
    (d : (s.filter (fun i ↦ ¬f i)).card*r ≤ b) : s.card*r ≤ a+b := by
  rw [← card_filter_add_card_filter_not (s := s) f,add_mul]
  exact Nat.add_le_add u d

theorem elig_size {s : Finset (Pt n)} (e : v ≠ i) (h : ∀ j ∈ s, eligible D t v i j) :
    s.card ≤ (2*D+1)*n := by
  refine strip_any s (xy i-xy v) v id (dv_ne e.symm) (fun _ _ _ _ eq ↦ eq) ?_
  intro j hj
  change (tri v i j).natAbs ≤ D
  rcases h _ hj with q|q
  · simp [q]
  · exact q.1

theorem elig_sparse {s : Finset (Pt n)} (a : Base n t) (hd : 1 ≤ D) (e : v ≠ i)
    (hi : ¬lowL v i (H t)) (h : ∀ j ∈ s, eligible D t v i j) :
    s.card*H t ≤ (2+stripC D)*n := by
  rw [add_mul]
  apply union_split _ (fun j ↦ tri v i j = 0)
  · have sub : (s.filter (fun j ↦ tri v i j = 0)) ⊆ line v i :=
      fun j hj ↦ member.mpr (mem_filter.mp hj).2
    have u := sparse e hi
    have w := Nat.mul_le_mul_right (H t) ((card_le_card sub).trans u)
    nlinarith [a.hn,Nat.div_mul_le_self n (H t+1)]
  · let y := s.filter (fun j ↦ ¬tri v i j = 0)
    by_cases emp : y.Nonempty
    · obtain ⟨j,hj⟩ := emp
      have j0 := mem_filter.mp hj
      have g : H t ≤ mag (xy i-xy v) :=
        (Nat.le_mul_of_pos_left _ hd).trans ((h _ j0.1).resolve_left j0.2).2.1.le
      refine (Nat.mul_le_mul_left _ g).trans (strip _ _ v id (dv_ne e.symm) (mb v i).le
        (fun _ _ _ _ e ↦ e) ?_)
      intro x hx
      have p := mem_filter.mp hx
      exact ⟨p.2,((h _ p.1).resolve_left p.2).1⟩
    · have q : y = ∅ := not_nonempty_iff_eq_empty.mp emp
      change y.card*_ ≤ _
      simp [q]

theorem elig_low (e : i ≠ v) (h : eligible D t v i j)
    (a : lowL v i H') (b : H' ≤ H t) : lowL v j H' := by
  rcases h with h|h
  · exact low_of_col e h a
  by_cases z : tri v i j = 0
  · exact low_of_col e z a
  exact False.elim (not_lt_of_ge (small z h.1 (low_mono a b)) h.2.1)

theorem near_card (v : Pt n) (s : Finset (Pt n)) (r : ℕ)
    (b : ∀ i ∈ s, mag (xy i-xy v) ≤ r) : s.card ≤ (2*r+1)^2 :=
  (card_le_card_of_injOn (fun i : Pt n ↦ xy i - xy v)
    (t := box r) (fun i hi ↦ box_mem.mpr (b i hi))
    (fun _ _ _ _ e ↦ xy_inj (sub_left_inj.mp e))).trans_eq (box_card r)

theorem special_card {s : Finset (Pt n)} (v w : Pt n)
    (h : ∀ i ∈ s, i ≠ v ∧ tri v w i = 0 ∧ ∃ j, tri v i j ≠ 0 ∧ (tri v i j).natAbs ≤ D)
    (e : v ≠ w) : s.card ≤ 2*D+1 := by
  by_cases ne : s.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨k,hk,m⟩ := exists_max_image s (fun i ↦ mag (xy i-xy v)) ne
  obtain ⟨kn,kv,j,a,b⟩ := h _ hk
  have eq (i) (hi : i ∈ s) : det (xy k-xy v) (xy i-xy v) = 0 :=
    det_trans (dv_ne e.symm) (det_rev kv) (h _ hi).2.1
  rw [← int_count D]
  apply card_le_card_of_injOn (fun i ↦ tri v i j)
  · intro i hi
    have r : (tri v i j).natAbs ≤ D := by
      apply le_of_mul_le_mul_left _ (mp (dv_ne kn))
      exact (parallel_bound (eq i hi) (xy j-xy v)).trans (Nat.mul_le_mul (m i hi) b)
    apply mem_Icc.mpr
    dsimp only;omega
  intro i hi p hp g
  by_contra u
  have a1 : det (xy k-xy v) (xy i-xy p) = 0 := by
    rw [← tri_sub]; exact sub_eq_zero.mpr ((eq i hi).trans (eq p hp).symm)
  have a2 : det (xy i-xy p) (xy j-xy v) = 0 := by
    rw [det_swap,← tri_sub,tri_swap v j i,tri_swap v j p]
    dsimp only at g
    rw [g,sub_self,neg_zero]
  exact a (det_trans (dv_ne u) a1 a2)

theorem tiny_card (a : Base n t) (D : ℕ) (e : v ≠ w) :
    ((board a D).tiny v w).card ≤ 2*(2*rad D t+1)^2+2*(2*D+1) := by
  let G := board a D
  let Q (u y : Pt n) := univ.filter fun i ↦
    G.onL (G.line u y) i ∧ G.special u i ∧ ¬G.near u i
  have b (u y : Pt n) (e : u ≠ y) : (Q u y).card ≤ 2*D+1 := by
    apply special_card u y _ e
    intro i hi
    have z := (mem_filter.mp hi).2
    have ni : i ≠ u := by
      rintro rfl
      exact z.2.2 (by change mag (xy i-xy i) ≤ _;simp [mag])
    obtain ⟨j,hj,nj⟩ := z.2.1.resolve_left z.2.2
    have nz : tri u i j ≠ 0 := fun n ↦ nj ((inc_iff ni.symm _).mpr n)
    have el : eligible D t u i j := (memB.mp hj).2.2
    exact ⟨ni,member.mp z.1.1,j,nz,(el.resolve_left nz).1⟩
  let A (u : Pt n) := univ.filter (G.near u)
  have c (u) : (A u).card ≤ (2*rad D t+1)^2 :=
    near_card u _ _ (fun i hi ↦ (mem_filter.mp hi).2)
  have sub : G.tiny v w ⊆ (A v ∪ A w) ∪ (Q v w ∪ Q w v) := by
    intro i hi
    have p := (mem_filter.mp hi).2
    by_cases nv : G.near v i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,nv⟩))
    by_cases nw : G.near w i
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,nw⟩))
    have g := (p.resolve_left nv).resolve_left nw
    rcases g.2 with k|k
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,g.1,k,nv⟩))
    have d : G.line w v = G.line v w := G.uniq e.symm (G.right _ _ e) (G.left _ _ e)
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,d.symm ▸ g.1,k,nw⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have x := (card_union_le _ _).trans (Nat.add_le_add (c v) (c w))
  have y := (card_union_le _ _).trans (Nat.add_le_add (b v w e) (b w v e.symm))
  exact (Nat.add_le_add x y).trans_eq (by ring)

end
end Sweep.Grid

/-! ## Common witnesses and intersecting strips -/

namespace Sweep.Grid
noncomputable section
open Finset
open scoped Classical

variable {n D t : ℕ} {v w : Pt n}

def diff (p : Pt n × Pt n) := xy p.2 - xy p.1

theorem diff_det (v : Pt n) (p : Pt n × Pt n) :
    det (diff p) (xy p.1-xy v) = -tri v p.1 p.2 := by
  simp [diff,det,tri]
  ring

theorem common_strip {s : Finset (Pt n × Pt n)} (v : Pt n) (z : Vec)
    (hd : 1 ≤ D)
    (h : ∀ p ∈ s, diff p = z ∧ tri v p.1 p.2 ≠ 0 ∧ eligible D t v p.1 p.2) :
    s.card * H t ≤ stripC D*n := by
  by_cases hs : s.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨p,hp⟩ := hs
  obtain ⟨rfl,nz,y⟩ := h p hp
  have b : H t < mag (diff p) := (Nat.le_mul_of_pos_left _ hd).trans_lt
    (y.resolve_left nz).2.2.2
  refine (Nat.mul_le_mul_left _ b.le).trans ?_
  have x : diff p ≠ 0 := by intro d; rw [d] at b; simp [mag] at b
  apply strip s _ v Prod.fst x (mb _ _).le
  · intro i hi j hj e
    apply Prod.ext e
    have q := (h _ hi).1.trans (h _ hj).1.symm
    unfold diff at q
    rw [e] at q
    exact xy_inj (sub_left_inj.mp q)
  intro i hi
  obtain ⟨k,u,g⟩ := h _ hi
  rw [← k,diff_det,Int.natAbs_neg]
  exact ⟨neg_ne_zero.mpr u,(g.resolve_left u).1⟩

def diagC (D : ℕ) := (4*D+1)*3*(2*stripC D)

theorem meet_count (e : v ≠ w) (hd : 1 ≤ D) (s : Finset (Pt n × Pt n))
    (h : ∀ p ∈ s, ¬incident (line v w) p.1 ∧
      p.2 ∈ before D t v p.1 ∧ p.2 ∈ before D t w p.1) :
    s.card*H t ≤ diagC D*n^2 := by
  have b (p) (hp : p ∈ s) : tri v p.1 p.2 ≠ 0 ∨ tri w p.1 p.2 ≠ 0 := by
    by_contra! k
    have f := h _ hp
    have ne := (memB.mp f.2.1).1.ne'
    have u := (inc_iff ne v).mpr ((tri_rot p.1 p.2 v).trans ((tri_rot p.2 v p.1).trans k.1))
    have j := (inc_iff ne w).mpr ((tri_rot p.1 p.2 w).trans ((tri_rot p.2 w p.1).trans k.2))
    have c := unique e u j
    exact f.1 (c.symm ▸ inc_left _ _ ne)
  have g : (s.image diff).card ≤ (2*(2*D)+1)*(2*n+1) := by
    refine strip_box _ (xy v-xy w) (dv_ne e) ?_
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    have a := h p hp
    have eq : det (xy v-xy w) (diff p) = tri w p.1 p.2 - tri v p.1 p.2 := by
      simp [diff,tri,det]; ring
    have f (v : Pt n) (a : p.2 ∈ before D t v p.1) : (tri v p.1 p.2).natAbs ≤ D := by
      rcases (memB.mp a).2.2 with j|j
      · simp [j]
      exact j.1
    rw [eq]
    exact ⟨(mb _ _).le,by have := f v a.2.1; have := f w a.2.2;omega⟩
  have f : s.card * H t ≤ (s.image diff).card * (stripC D*n + stripC D*n) := by
    refine fiber_weight s _ diff (fun _ h ↦ mem_image_of_mem _ h) ?_
    intro z _
    apply union_split _ (fun p ↦ tri v p.1 p.2 ≠ 0)
    · refine common_strip v z hd ?_
      intro p hp
      obtain ⟨q,r⟩ := mem_filter.mp hp
      obtain ⟨a,k⟩ := mem_filter.mp q
      exact ⟨k,r,(memB.mp (h p a).2.1).2.2⟩
    refine common_strip w z hd ?_
    intro p hp
    obtain ⟨q,r⟩ := mem_filter.mp hp
    obtain ⟨a,k⟩ := mem_filter.mp q
    exact ⟨k,(b _ a).resolve_left r,(memB.mp (h p a).2.2).2.2⟩
  have nn : 1 ≤ n := Nat.zero_lt_of_lt (ofLex v).1.isLt
  have q := Nat.mul_le_mul_left (2*(2*D)+1) (show 2*n+1 ≤ 3*n by omega)
  refine (f.trans (Nat.mul_le_mul_right _ (g.trans q))).trans_eq ?_
  unfold diagC
  ring

theorem diag_count (a : Base n t) (e : v ≠ w) (hd : 1 ≤ D) :
    (∑ i ∈ (board a D).off v w, (before D t v i ∩ before D t w i).card) * H t ≤
      diagC D*n^2 := by
  let u := (board a D).off v w
  let s := univ.filter (fun p : Pt n × Pt n ↦ p.1 ∈ u ∧ p.2 ∈ before D t v p.1 ∩ before D t w p.1)
  have c : (∑ i ∈ u, (before D t v i ∩ before D t w i).card) = s.card := by
    rw [card_eq_sum_card_fiberwise (s := s) (t := u) (f := Prod.fst) (fun p hp ↦ (mem_filter.mp hp).2.1)]
    refine sum_congr rfl ?_
    intro i hi
    apply card_bij (fun j _ ↦ (i,j))
    · intro j hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi,hj⟩,rfl⟩
    · intro j _ k _ h
      exact congrArg Prod.snd h
    · intro p hp
      obtain ⟨q,rfl⟩ := mem_filter.mp hp
      exact ⟨p.2,(mem_filter.mp q).2.2,rfl⟩
  rw [c]
  refine meet_count e hd _ ?_
  intro p hp
  have k := (mem_filter.mp hp).2
  exact ⟨(mem_filter.mp k.1).2.2.2,mem_inter.mp k.2⟩
end
end Sweep.Grid

/-! ## Quantitative hypotheses on n, t and the area threshold D -/

namespace Sweep.Grid
noncomputable section
open Finset Real
open scoped Classical

def cut : ℝ := 1/1000000000
def limit : ℕ := 10000000000
def excN (D : ℕ) := (1+2*513)*(2*limit+1)^2*(2*D+1)
def excC (D : ℕ) := 4*excN D + 4*513*(2*D+1)+513^2

structure Large (n t D : ℕ) : Prop extends Base n t where
  dp : 1 ≤ D
  Hbig : limit ≤ t
  width : 2*D+1 ≤ t
  stripe : 2+stripC D ≤ t
  diag : diagC D ≤ t
  logUpper : log n ≤ t
  logLower : 10000 ≤ log n
  rho : 4 + 8*(stripC D:ℝ) ≤ 0.01*log n
  excess : Space.top 513 * (excC D:ℝ) ≤ 0.01*log n
  lines : 3*(0.95:ℝ)^t ≤ 1/(t:ℝ)^610
  charge : Space.top 1501 * 2^500 ≤ (t:ℝ)^390

namespace Large
variable {n t D : ℕ} (b : Large n t D)
include b
theorem t1 : 1 ≤ (t:ℝ) := b.toBase.ht1
theorem t0 : 0 < (t:ℝ) := b.toBase.tp
theorem n0 : 0 < (n:ℝ) := b.toBase.np
theorem t2 : 2000 ≤ (t:ℝ) := b.ht
theorem tN : (t:ℝ) ≤ n := b.toBase.tn
theorem dN : (2*D+1:ℝ) ≤ t := by exact_mod_cast b.width
theorem tmax : 10000000000 ≤ (t:ℝ) := by exact_mod_cast b.Hbig
theorem lp : 0 < log n := by linarith [b.logLower]
theorem lowHT : limit ≤ H t := b.Hbig.trans (Nat.le_self_pow (by decide) t)
theorem nn : 1 ≤ n := by have := b.n0; exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne')
theorem tt : 2000 ≤ t := by exact_mod_cast b.ht

theorem est_T : (↑(H t):ℝ) = (t:ℝ)^10 := by simp [H]
theorem cap : 1/(t:ℝ)^30 ≤ 1/(t:ℝ)^3 :=
  one_div_le_one_div_of_le (by have := b.t0;positivity) (pow_le_pow_right₀ b.t1 (by decide))
theorem eta : 1/(t:ℝ)^3 ≤ 1/(t:ℝ) :=
  one_div_le_one_div_of_le b.t0 (le_self_pow₀ b.t1 (by decide))
theorem q : 1/(t:ℝ) ≤ 1/10000000000 :=
  one_div_le_one_div_of_le (by norm_num) b.tmax
theorem b0 : 0 < 1/(t:ℝ)^30 := by have := b.t0;positivity
theorem m : (board b.toBase D).m ≤ 2/(n:ℝ) := by
  change (1.02:ℝ)/n ≤ _
  gcongr
  norm_num

theorem scaled_tiny :
    (2*((2*(rad D t:ℝ)+1)^2)+2*(2*(D:ℝ)+1))*(1/(t:ℝ)^30) ≤ (1/(t:ℝ)^3)/2 := by
  have h := b.t0
  have q : 2*(rad D t:ℝ)+1 ≤ (t:ℝ)^11 := by
    unfold rad H
    push_cast
    have u : (1:ℝ) ≤ (t:ℝ)^10 := one_le_pow₀ b.t1
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right b.dN (pow_nonneg h.le 10)]
  have z : (t:ℝ) ≤ (t:ℝ)^22 := le_self_pow₀ b.t1 (by decide)
  have k : 2*((2*(rad D t:ℝ)+1)^2)+2*(2*(D:ℝ)+1) ≤ 4*(t:ℝ)^22 :=
    by nlinarith [b.dN,pow_le_pow_left₀ (by positivity) q 2]
  refine (mul_le_mul_of_nonneg_right k b.b0.le).trans ?_
  have u : 8 ≤ (t:ℝ)^5 := (show (8:ℝ) ≤ t by linarith [b.t2]).trans
    (le_self_pow₀ b.t1 (by decide))
  field_simp
  linarith

theorem tiny (v w : Pt n) (e : v ≠ w) :
    ((board b.toBase D).tiny v w).card * (board b.toBase D).b ≤
      (board b.toBase D).d/2 := by
  have c := Nat.cast_le (α := ℝ) |>.mpr (tiny_card b.toBase D e)
  push_cast at c
  exact (mul_le_mul_of_nonneg_right c b.b0.le).trans b.scaled_tiny

theorem near :
    (↑((2*rad D t+1)^2:ℕ):ℝ)*(1/(t:ℝ)^30) ≤ 1 := by
  push_cast
  have tinyb := b.scaled_tiny
  have m := b.b0
  have a : 1/(t:ℝ)^3 ≤ 1 := b.eta.trans (b.q.trans (by norm_num))
  nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2*(2*D+1)) m.le]

theorem height {v i : Pt n} (h : (board b.toBase D).low cut v i) :
    lowL v i limit := by
  by_contra p
  have z := Nat.cast_le (α := ℝ) |>.mpr (sparse h.1 p)
  rw [Nat.cast_add,Nat.cast_one] at z
  have g : ((line v i).card:ℝ) ≤ (n:ℝ)/10000000001+1 := by
    refine z.trans (add_le_add ?_ le_rfl)
    have q : (↑(n/(limit+1)):ℝ) ≤ (n:ℝ)/(limit+1:ℕ) := Nat.cast_div_le
    simpa [limit] using q
  have a := h.2
  change cut < allowance t (line v i) at a
  unfold allowance cut at a
  rw [min_eq_left (line_card h.1)] at a
  have c : 1/1000000000 - 1/10000000000 < 1.1*((line v i).card:ℝ)/n := by
    linarith [b.q]
  have m := (lt_div_iff₀ b.n0).mp c
  linarith [b.tN,b.tmax]

theorem pair_floor : Space.top 1501 * (1/(t:ℝ)^5)^500 ≤
    1/(t:ℝ)^610 * (1/(t:ℝ)^3/2)^500 := by
  have p := b.t0
  have e := b.charge
  field_simp
  exact_mod_cast e

theorem small_error :
    (Fintype.card (Pt n):ℝ)*(1/(t:ℝ)^610) ≤ 0.001 := by
  rw [pt_card,Nat.cast_pow]
  have p := b.t0
  have e : (1000:ℝ) ≤ (t:ℝ)^8 :=
    (show (1000:ℝ) ≤ t by linarith [b.t2]).trans (le_self_pow₀ b.t1 (by decide))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b.upper 2)
    (by positivity : 0 ≤ 1/(t:ℝ)^610)).trans ?_
  field_simp
  linarith

theorem scale : 1.02/(n:ℝ)*exp (1.01*(100+0.84*log n)) ≤ 1/(t:ℝ)^30 := by
  have p := b.t0
  have np := b.n0
  have z : 300*log (t:ℝ) ≤ log n := by
    have u := Real.log_le_log (by positivity) b.lower
    rwa [Real.log_pow,Nat.cast_ofNat] at u
  have k : 1.02 ≤ exp 1 := by linarith [add_one_le_exp 1]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ np (by positivity),one_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_right k (by positivity)).trans ?_
  rw [← exp_log (show 0 < (t:ℝ)^30 by positivity),←exp_add,←exp_add,
    show (n:ℝ) = exp (log n) from (exp_log np).symm]
  simp only [Real.log_exp,Real.log_pow,Nat.cast_ofNat]
  exact exp_le_exp.mpr (by linarith [b.logLower])
end Large
end
end Sweep.Grid

/-! ## Bounding the number of exceptional pairs -/

namespace Sweep.Grid
noncomputable section
open Finset Real
open scoped Classical
variable {n t D : ℕ} {v i j : Pt n}

theorem elig_rot (h : eligible D t v i j) : eligible D t i j v := by
  unfold eligible
  rw [←tri_rot,rev (xy v) (xy i),rev (xy v) (xy j)]
  unfold eligible at h
  tauto

theorem low_rev {h : ℕ} (a : lowL v i h) : lowL i v h := by
  obtain ⟨x,hx,nx,k⟩ := a
  refine ⟨x,hx,nx,?_⟩
  simp only [det,Prod.fst_sub,Prod.snd_sub] at k ⊢
  linear_combination -k

theorem fst_fiber {s : Finset (Pt n × Pt n)} (h : s ⊆ pairs D t v) (i : Pt n) :
    (s.filter fun p ↦ p.1 = i).card ≤ (2*D+1)*n := by
  let u := s.filter fun p ↦ p.1 = i
  by_cases a : v = i
  · have e : u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨x,k⟩ := mem_filter.mp hp
      exact (memP.mp (h x)).2.1.ne (k.trans a.symm)
    change u.card ≤ _
    simp [e]
  have inj : Set.InjOn (Prod.snd : Pt n × Pt n → Pt n) ↑u := by
    intro p hp q hq e
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  change u.card ≤ _
  rw [← card_image_of_injOn inj]
  refine elig_size (t := t) a ?_
  intro j hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
  obtain ⟨w,rfl⟩ := mem_filter.mp hp
  exact (memP.mp (h w)).2.2

theorem snd_fiber {s : Finset (Pt n × Pt n)} (h : s ⊆ pairs D t v) (i : Pt n) :
    (s.filter fun p ↦ p.2 = i).card ≤ (2*D+1)*n := by
  let u := s.filter fun p ↦ p.2 = i
  by_cases a : v = i
  · have e : u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨x,k⟩ := mem_filter.mp hp
      have m := memP.mp (h x)
      exact (m.1.trans m.2.1).ne (k.trans a.symm)
    change u.card ≤ _
    simp [e]
  have inj : Set.InjOn (Prod.fst : Pt n × Pt n → Pt n) ↑u := by
    intro p hp q hq e
    exact Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  change u.card ≤ _
  rw [← card_image_of_injOn inj]
  refine elig_size (t := t) a ?_
  intro j hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
  obtain ⟨w,rfl⟩ := mem_filter.mp hp
  exact elig_rev (memP.mp (h w)).2.2

theorem fst_lim (s : Finset (Pt n)) :
    ((pairs D t v).filter fun p ↦ p.1 ∈ s).card ≤ s.card*((2*D+1)*n) :=
  fibers _ _ Prod.fst _ (fun _ h ↦ (mem_filter.mp h).2)
    (fun i _ ↦ fst_fiber (filter_subset _ _) i)

theorem snd_lim (s : Finset (Pt n)) :
    ((pairs D t v).filter fun p ↦ p.2 ∈ s).card ≤ s.card*((2*D+1)*n) :=
  fibers _ _ Prod.snd _ (fun _ h ↦ (mem_filter.mp h).2)
    (fun i _ ↦ snd_fiber (filter_subset _ _) i)

def few (v : Pt n) := univ.filter fun i ↦ v ≠ i ∧ lowL v i limit
theorem few_card (v : Pt n) : (few v).card ≤ (2*limit+1)^2*n :=
  low_card (fun _ h ↦ (mem_filter.mp h).2)

namespace Large
variable (b : Large n t D)
include b
theorem exc_card (v : Pt n) (s : Finset (Pt n)) (c : s.card ≤ 513) :
    ((pairs D t v).filter ((board b.toBase D).exception cut s)).card ≤ excN D*n^2 := by
  let Z := s.biUnion few
  have z : Z.card ≤ 513*((2*limit+1)^2*n) :=
    (card_biUnion_le_card_mul s _ _ (fun x _ ↦ few_card x)).trans (Nat.mul_le_mul_right _ c)
  have sub : (pairs D t v).filter ((board b.toBase D).exception cut s) ⊆
     ((pairs D t v).filter fun p ↦ p.1 ∈ few v ∪ Z) ∪
      ((pairs D t v).filter fun p ↦ p.2 ∈ Z) := by
    intro p hp
    obtain ⟨x,q⟩ := mem_filter.mp hp
    have g := memP.mp x
    rcases q with q|⟨u,hu,e|e⟩
    · have a := elig_low g.1.ne (elig_rot g.2.2) (b.height q) b.lowHT
      have j : p.1 ∈ few v := mem_filter.mpr ⟨mem_univ _,g.2.1.ne',low_rev a⟩
      exact mem_union_left _ (mem_filter.mpr ⟨x,mem_union_left _ j⟩)
    · have j : p.1 ∈ Z := mem_biUnion.mpr
        ⟨u,hu,mem_filter.mpr ⟨mem_univ _,e.1.symm,low_rev (b.height e)⟩⟩
      exact mem_union_left _ (mem_filter.mpr ⟨x,mem_union_right _ j⟩)
    · have j : p.2 ∈ Z := mem_biUnion.mpr
        ⟨u,hu,mem_filter.mpr ⟨mem_univ _,e.1.symm,low_rev (b.height e)⟩⟩
      exact mem_union_right _ (mem_filter.mpr ⟨x,j⟩)
  have p := (card_union_le _ _).trans (Nat.add_le_add (few_card v) z)
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (fst_lim _) (snd_lim _)).trans ?_))
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ p) (Nat.mul_le_mul_right _ z)).trans_eq ?_
  unfold excN
  ring

theorem exc_est (v : Pt n) (s : Finset (Pt n)) (c : s.card ≤ 513) :
    (board b.toBase D).exc cut s (pairs D t v) ≤ excC D := by
  let M := (board b.toBase D).m
  have h : (n:ℝ)*M ≤ 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ b.n0).mp b.m
  have h0 : 0 ≤ (n:ℝ)*M := mul_nonneg (Nat.cast_nonneg _) (board b.toBase D).hm.le
  have mn : 0 ≤ M := (board b.toBase D).hm.le
  have q1 := Nat.cast_le (α := ℝ) |>.mpr (b.exc_card v s c)
  have q2 := Nat.cast_le (α := ℝ) |>.mpr (fst_lim (v := v) (t := t) (D := D) s)
  have q3 := Nat.cast_le (α := ℝ) |>.mpr (snd_lim (v := v) (t := t) (D := D) s)
  have q4 := Nat.cast_le (α := ℝ) |>.mpr c
  push_cast at q1 q2 q3 q4
  unfold Space.exc
  have d : (s.card:ℝ) * (2*D+1) * (n*M) ≤ 513*(2*D+1)*2 := by gcongr
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) (Nat.cast_nonneg (α := ℝ) (excN D))
  unfold excC
  push_cast
  linarith only [mul_le_mul_of_nonneg_right q1 (sq_nonneg M),
    mul_le_mul_of_nonneg_right q2 mn,mul_le_mul_of_nonneg_right q3 mn,
    pow_le_pow_left₀ (Nat.cast_nonneg _) q4 2,a,d]

end Large
end
end Sweep.Grid

/-! ## Risk, separation and line estimates -/

namespace Sweep.Grid
noncomputable section
open Finset Real
open scoped Classical
variable {n t D : ℕ}

theorem exp3 {a : ℝ} (h : a ≤ 1) : exp a ≤ 3 :=
  (exp_le_exp.mpr h).trans (by linarith [Real.exp_one_lt_d9])

theorem id_risk (a : Base n t) (D : ℕ) (v : Pt n) (x : (board a D).Sample) :
    (board a D).risk (pairs D t v) x =
      ∑ i, x.val.p i * ∑ j ∈ before D t v i, x.val.x j := by
  unfold Space.risk pairs
  rw [sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact (sum_filter (s := univ) (fun j ↦ j ∈ before D t v i)
    (fun j ↦ x.val.p i*x.val.x j)).symm.trans (by simp)

namespace Large
variable (b : Large n t D)
include b

theorem exposure (v : Pt n) (x : (board b.toBase D).Sample) :
    (board b.toBase D).I x.val v ≤ 100 + (board b.toBase D).risk (pairs D t v) x := by
  let G := board b.toBase D
  let N := univ.filter (G.near v)
  let A (i : Pt n) := if G.near v i then G.b else 0
  let B (i : Pt n) := ∑ l ∈ dirs v 1, 4 * x.val.o l i
  have s0 (v : Pt n) : 0 ≤ x.val.x v := x.property.proj0 .x v
  have o0 (l : Finset (Pt n)) (i) : 0 ≤ 4 * x.val.o l i :=
    mul_nonneg (by norm_num) (x.property.o _ _)
  have cA : ∑ i, A i ≤ 1 := by
    unfold A
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have h : N.card ≤ (2*rad D t +1)^2 := near_card _ _ _ (fun i hi ↦ (mem_filter.mp hi).2)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) G.bp.le).trans b.near
  have cB : ∑ i, B i ≤ 99 := by
    unfold B
    rw [sum_comm]
    have a (l) (_ : l ∈ dirs v 1) : ∑ i, 4 * x.val.o l i ≤ 10 := by
      rw [← mul_sum]
      have y := x.property.cap l
      have t := G.ab l
      change (∑ i, x.val.o l i) ≤ G.A l + 2*G.b at y
      split at t <;> linarith [G.bd]
    refine (sum_le_sum a).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have f : (dirs v 1).card ≤ 9 := dirs_card v 1
    have fw : ((dirs v 1).card : ℝ) ≤ 9 := by exact_mod_cast f
    linarith
  have bound (i : Pt n) (hi : i ∈ (univ : Finset (Pt n))) :
      (if i < v ∧ G.hit x.val v i then x.val.p i else 0) ≤
         A i + B i + x.val.p i * ∑ j ∈ before D t v i, x.val.x j := by
    have p := x.property.p i
    have r : 0 ≤ A i := by unfold A;split <;> first | exact G.bp.le | exact le_rfl
    have u : 0 ≤ B i := sum_nonneg fun l _ ↦ o0 l i
    have w : 0 ≤ x.val.p i * ∑ j ∈ before D t v i, x.val.x j :=
      mul_nonneg p (sum_nonneg fun j _ ↦ s0 j)
    split
    swap
    · exact add_nonneg (add_nonneg r u) w
    rename_i h
    rcases h.2 with (near|⟨j,hj,hx⟩)|L
    · have k : x.val.p i ≤ A i := by rw [show A i = G.b from if_pos near]; exact x.property.pb i
      linarith
    · have m : 1 ≤ ∑ j ∈ before D t v i, x.val.x j :=
        hx.symm.le.trans (single_le_sum (s := before D t v i) (fun j _ ↦ s0 j) hj)
      exact (le_mul_of_one_le_right p m).trans (le_add_of_nonneg_left (add_nonneg r u))
    · have z := has_dir h.1.ne' (large_low h.1.ne' L)
      have l : x.val.p i ≤ B i := (x.property.op (line v i) i (inc_right _ _ h.1.ne')).trans
        (single_le_sum (f := fun l ↦ 4*x.val.o l i) (fun l _ ↦ o0 l i) z)
      linarith
  have h := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib] at h
  rw [id_risk]
  change G.I x.val v ≤ _
  exact h.trans (add_le_add (by linarith) le_rfl)

theorem price (v : Pt n) :
    (board b.toBase D).side cut 513 *
      (((pairs D t v).card:ℝ)*(board b.toBase D).m^2 +
        Space.top 513*(excC D:ℝ))^256 ≤ 0.001*(0.84*log n)^256 := by
  let G := board b.toBase D
  have d : G.d ≤ 1/10000000000 := b.eta.trans b.q
  have u : G.b ≤ 1/10000000000 := b.cap.trans d
  have z : G.side cut 513 ≤ 3 := by
    apply exp3
    unfold cut
    push_cast
    linarith
  have q : ((pairs D t v).card:ℝ)*G.m^2 ≤ 0.80*log n := by
    have j := mul_le_mul_of_nonneg_right (cardP D t v) (sq_nonneg G.m)
    have m : (n:ℝ)*G.m = 1.02 := mul_div_cancel₀ _ b.n0.ne'
    refine j.trans ?_
    rw [mul_assoc,← mul_pow,m]
    linarith [b.rho,b.lp]
  have h : (pairs D t v).card*G.m^2 + Space.top 513*(excC D:ℝ) ≤ 0.81*log n := by
    linarith [b.excess]
  refine (mul_le_mul z (pow_le_pow_left₀ (by unfold Space.top;positivity) h 256)
    (by positivity) (by norm_num)).trans ?_
  rw [mul_pow,mul_pow (0.84:ℝ),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by have := b.lp;positivity)

theorem sep (l : Finset (Pt n)) : 2*(board b.toBase D).b < (board b.toBase D).A l := by
  change 2*(1/(t:ℝ)^30) < allowance t l
  have e : 2*(1/(t:ℝ)^3) < 1/(t:ℝ) := by
    have p := b.t0
    field_simp
    nlinarith [b.t2]
  unfold allowance
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left b.cap (by norm_num)) e).trans_le
    (le_add_of_nonneg_left (by positivity))

theorem line_pay (l : Finset (Pt n)) (v : Pt n) (g : incident l v) :
    let G := board b.toBase D
    exp ((t+1:ℝ)*((t+1:ℝ)*(2*(G.d+G.b)))) *
      ((G.sites v l).card*G.m + (t+1:ℝ)*(2*G.b)) ^ t ≤
      1/(t:ℝ)^610*(G.A l-2*G.b)^t := by
  let G := board b.toBase D
  have p := b.t0
  have np := b.n0
  have b3 : G.b ≤ 1/(t:ℝ)^3 := b.cap
  have d3 : G.d = 1/(t:ℝ)^3 := rfl
  have u : exp ((t+1:ℝ)*((t+1:ℝ)*(2*(G.d+G.b)))) ≤ 3 := by
    apply exp3
    rw [d3]
    refine le_trans (b := ((t+1:ℝ)*((t+1:ℝ)*(2*(1/(t:ℝ)^3+1/(t:ℝ)^3))))) (by gcongr) ?_
    have k : (2000:ℝ)*t^2 ≤ (t:ℝ)^3 := by
      rw [pow_succ _ 2,mul_comm]
      exact mul_le_mul_of_nonneg_left b.t2 (by positivity)
    field_simp
    nlinarith [b.t2]
  have a : (G.sites v l).card ≤ l.card :=
    card_le_card (fun i hi ↦ (mem_filter.mp hi).2.1.1)
  have e : l.card ≤ n := by
    obtain ⟨_,x,y,w,rfl⟩ := g
    exact line_card w
  have j : 2*((t:ℝ)+1)*(1/t^3) + 1.9*(1/t^3) ≤ 0.95*(1/t) := by
    field_simp
    nlinarith [b.t2]
  have f : ((G.sites v l).card:ℝ)*G.m ≤ 1.02*l.card/(n:ℝ) := by
    rw [show G.m = 1.02/n from rfl,← mul_div_assoc,mul_comm]
    gcongr
  have c : (G.sites v l).card*G.m + (t+1:ℝ)*(2*G.b) ≤ 0.95*(G.A l - 2*G.b) := by
    have z : G.A l = 1.1*l.card/(n:ℝ)+1/t := by
      change allowance t l = _
      rw [allowance,min_eq_left e]
    rw [z]
    simp only [div_eq_mul_inv] at f j b3 ⊢
    nlinarith [mul_le_mul_of_nonneg_left b3 p.le,
      (by positivity : 0 ≤ (l.card:ℝ)*(n:ℝ)⁻¹)]
  have h := G.hm
  have q := G.bp
  refine (mul_le_mul u (pow_le_pow_left₀ (by positivity) c t) (by positivity)
    (by norm_num)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right b.lines (pow_nonneg (sub_nonneg.mpr (b.sep l).le) _)

end Large
end
end Sweep.Grid

/-! ## Individual and total costs of earlier witnesses -/

namespace Sweep.Grid
noncomputable section
open Finset Real
open scoped Classical
variable {n t D : ℕ} {v i j : Pt n}

def touched (D t : ℕ) (s : Finset (Pt n)) (v : Pt n) :=
  s.biUnion fun j ↦ univ.filter (fun i ↦ ¬lowL v i (H t) ∧ j ∈ before D t v i)

theorem shadow (v j : Pt n) :
    (univ.filter fun i ↦ j ∈ before D t v i).card ≤ (2*D+1)*n := by
  let s := univ.filter fun i ↦ j ∈ before D t v i
  by_cases ne : s.Nonempty
  swap
  · change s.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨i,h⟩ := ne
  have a := memB.mp (mem_filter.mp h).2
  exact elig_size (D := D) (t := t) (a.1.trans a.2.1).ne'
    (fun _ g ↦ elig_rev (memB.mp (mem_filter.mp g).2).2.2)

namespace Large
variable (b : Large n t D)
include b

theorem old_count (s : Finset (Pt n)) (hs : s.card ≤ 1501) (v : Pt n) :
    (touched D t s v).card*H t ≤ t^2*n := by
  unfold touched
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  have est (j : Pt n) (hj : j ∈ s) :
      (univ.filter (fun i ↦ ¬lowL v i (H t) ∧ j ∈ before D t v i)).card*H t ≤ t*n := by
    let u := univ.filter (fun i ↦ ¬lowL v i (H t) ∧ j ∈ before D t v i)
    by_cases h : u.Nonempty
    swap
    · change u.card * _ ≤ _
      simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨i,h⟩ := h
    have d := (mem_filter.mp h).2
    have g := memB.mp d.2
    have k : ¬lowL v j (H t) :=
      fun q ↦ d.1 (elig_low (g.1.trans g.2.1).ne (elig_rev g.2.2) q le_rfl)
    exact (elig_sparse b.toBase b.dp (g.1.trans g.2.1).ne' k
      (fun j hj ↦ elig_rev (memB.mp (mem_filter.mp hj).2.2).2.2)).trans
        (Nat.mul_le_mul_right _ b.stripe)
  refine (sum_le_sum est).trans ?_
  rw [sum_const,smul_eq_mul,← mul_assoc,sq]
  gcongr
  exact hs.trans ((by decide : 1501 ≤ 2000).trans b.tt)

theorem before_bound (h : i < v) : (before D t v i).card ≤ t*n :=
  (elig_size (t := t) (D := D) h.ne' (fun _ j ↦ (memB.mp j).2.2)).trans
    (Nat.mul_le_mul_right _ b.width)

theorem before_sparse (h : i < v) (z : ¬lowL v i (H t)) :
    (before D t v i).card*H t ≤ t*n :=
  (elig_sparse b.toBase b.dp h.ne' z (fun _ j ↦ (memB.mp j).2.2)).trans
    (Nat.mul_le_mul_right _ b.stripe)

theorem fcard (h : i < v) :
    ((before D t v i).card:ℝ) * (board b.toBase D).m ≤ 2*t := by
  have u : ((before D t v i).card:ℝ) ≤ (t:ℝ)*n := by exact_mod_cast b.before_bound h
  refine (mul_le_mul u b.m (board b.toBase D).hm.le (by positivity)).trans ?_
  have p := b.n0
  field_simp
  exact le_rfl

theorem unit0 (s : Finset (Pt n)) (v i) : 0 ≤ (board b.toBase D).unitBill s v i :=
  (board b.toBase D).bill0 s _ ((board b.toBase D).shortC0 v i)

theorem unit_bound (s : Finset (Pt n)) (hs : s.card ≤ 1501) (h : i < v) :
    (board b.toBase D).unitBill s v i ≤ 4*t := by
  let G := board b.toBase D
  have k : G.shortC v i ≤ 1 := by unfold Space.shortC;split <;> norm_num
  have z : (s.card:ℝ) ≤ t := Nat.cast_le.mpr (hs.trans ((by decide : 1501 ≤ 2000).trans b.tt))
  have y := G.total_price s (before D t v i) zero_le_one
  change G.shortC v i + (∑ j ∈ before D t v i, G.repeatCost s j 1) ≤ _
  have u : ((before D t v i).card:ℝ) * G.m ≤ 2*t := b.fcard h
  linarith [b.t1]

theorem unit_small (s : Finset (Pt n)) (h : i < v) (lo : ¬lowL v i (H t))
    (st : i ∉ touched D t s v) :
    (board b.toBase D).unitBill s v i ≤ 2*t/(H t:ℝ) := by
  let G := board b.toBase D
  have q : G.shortC v i = 0 := if_neg
    (fun g ↦ lo (low_mono (large_low h.ne' g) b.toBase.hpn))
  have r : ∀ j ∈ before D t v i, G.repeatCost s j 1 = G.m :=
    fun j hj ↦ if_neg (fun m ↦ st (mem_biUnion.mpr ⟨j,m,mem_filter.mpr ⟨mem_univ _,lo,hj⟩⟩))
  change G.shortC v i + (∑ j ∈ before D t v i, G.repeatCost s j 1) ≤ _
  rw [q,zero_add,sum_congr rfl r,sum_const,nsmul_eq_mul]
  have p : 0 < (H t:ℝ) := by exact_mod_cast b.toBase.hpn
  rw [le_div_iff₀ p,mul_right_comm]
  have y : ((before D t v i).card:ℝ)*H t ≤ (t:ℝ)*n :=
    by exact_mod_cast b.before_sparse h lo
  refine (mul_le_mul y b.m G.hm.le (by positivity)).trans ?_
  have p := b.n0
  field_simp
  exact le_rfl

theorem sum_old (s u : Finset (Pt n)) (v : Pt n) (hs : s.card ≤ 1501) :
    ∑ i ∈ u, ∑ j ∈ s, (if j ∈ before D t v i then (1:ℝ) else 0) ≤ (t:ℝ)^2*n := by
  have a (j) (_ : j ∈ s) :
      ∑ i ∈ u, (if j ∈ before D t v i then (1:ℝ) else 0) ≤ (t:ℝ)*n := by
    rw [sum_boole]
    exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ u))).trans
      ((shadow (t := t) (D := D) v j).trans (Nat.mul_le_mul_right _ b.width))
  rw [sum_comm]
  refine (sum_le_sum a).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,sq]
  have h : (s.card:ℝ) ≤ t := Nat.cast_le.mpr (hs.trans ((by decide : 1501 ≤ 2000).trans b.tt))
  gcongr

theorem pair_total (v : Pt n) :
    ((pairs D t v).card:ℝ) ≤ t*(n:ℝ)^2 := by
  refine (cardP ..).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith [b.rho,b.logUpper,b.t0]

theorem sumB (s u : Finset (Pt n)) (v : Pt n) (hs : s.card ≤ 1501) (h : ∀ i ∈ u, i < v) :
    ∑ i ∈ u, (board b.toBase D).unitBill s v i ≤ 5*(t:ℝ)^2*n := by
  let G := board b.toBase D
  have first : ∑ i ∈ u, G.shortC v i ≤ 9*(n:ℝ) := by
    unfold Space.shortC
    rw [sum_boole]
    have f : (u.filter (fun i ↦ G.short (G.line v i))).card ≤ 9*n := by
      apply low_card (h := 1) (v := v)
      intro i hi
      have q := mem_filter.mp hi
      exact ⟨(h i q.1).ne',large_low (h i q.1).ne' q.2⟩
    exact_mod_cast f
  have middle : ∑ i ∈ u, ((before D t v i).card:ℝ)*G.m ≤ 2*t*(n:ℝ) := by
    have k : ∑ i ∈ u, ((before D t v i).card:ℝ) ≤ (t:ℝ)*(n:ℝ)^2 := by
      apply le_trans _ (b.pair_total v)
      rw [← nsum,Nat.cast_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
    rw [← sum_mul]
    refine (mul_le_mul k b.m G.hm.le (by positivity)).trans ?_
    have a := b.n0
    field_simp
    exact le_of_eq (by ring)
  have each (i : Pt n) (_ : i ∈ u) :
      G.unitBill s v i ≤ G.shortC v i + ((before D t v i).card:ℝ)*G.m +
      ∑ j ∈ s, if j ∈ before D t v i then (1:ℝ) else 0 := by
    let a := before D t v i
    have h (j) (_ : j ∈ a) : G.repeatCost s j 1 ≤ G.m + if j ∈ s then 1 else 0 := by
      unfold Space.repeatCost
      split <;> linarith [G.hm]
    have q := sum_le_sum h
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,filter_mem_eq_inter] at q
    rw [sum_boole,filter_mem_eq_inter,inter_comm,add_assoc]
    exact add_le_add le_rfl q
  have e := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib] at e
  have c : 9+2*(t:ℝ)+(t:ℝ)^2 ≤ 5*(t:ℝ)^2 := by nlinarith [b.t2]
  refine e.trans ?_
  linarith [b.sum_old s u v hs,mul_le_mul_of_nonneg_right c (Nat.cast_nonneg n)]
end Large
end
end Sweep.Grid

/-! ## Products of costs and the common witness contribution -/

namespace Sweep.Grid
noncomputable section
open Finset Real
open scoped Classical
variable {n t D : ℕ} {v i j w : Pt n}

def exceptional (v w : Pt n) (D t : ℕ) (s : Finset (Pt n)) (i : Pt n) :=
  (lowL v i (H t) ∧ lowL w i (H t)) ∨ i ∈ touched D t s v ∨ i ∈ touched D t s w

namespace Large
variable (b : Large n t D)
include b

theorem Hpos : (0:ℝ) < H t := by exact_mod_cast b.toBase.hpn

theorem old_real (s : Finset (Pt n)) (hs : s.card ≤ 1501) (v : Pt n) :
    ((touched D t s v).card:ℝ) ≤ (t:ℝ)^2*n/(H t:ℝ) := by
  rw [le_div_iff₀ b.Hpos]
  exact_mod_cast b.old_count s hs v

theorem rare (s : Finset (Pt n)) (hs : s.card ≤ 1501) (e : v ≠ w) :
    (↑(((board b.toBase D).off v w).filter (exceptional v w D t s)).card:ℝ) ≤
      81*(H t:ℝ)^4 + 2*((t:ℝ)^2*n/(H t:ℝ)) := by
  let u := (board b.toBase D).off v w
  let E := u.filter (exceptional v w D t s)
  let F := u.filter fun i ↦ lowL v i (H t) ∧ lowL w i (H t)
  have f : F.card ≤ ((2*H t+1)^2)^2 := by
    apply low_cross_card e
    intro i hi
    obtain ⟨h,g⟩ := mem_filter.mp hi
    have j := (mem_filter.mp h).2
    exact ⟨j.1.ne',j.2.1.ne',j.2.2,g⟩
  have k : (F.card:ℝ) ≤ 81*(H t:ℝ)^4 := by
    have p : (F.card:ℝ) ≤ ((2*(H t:ℝ)+1)^2)^2 := by exact_mod_cast f
    have q : 2*(H t:ℝ)+1 ≤ 3*H t := by
      have hg : (1:ℝ) ≤ H t := by exact_mod_cast b.toBase.hpn
      linarith
    refine p.trans ((pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) q 2) 2).trans_eq ?_)
    ring
  have sub : E ⊆ F ∪ (touched D t s v ∪ touched D t s w) := by
    intro i hi
    obtain ⟨h,g⟩ := mem_filter.mp hi
    rcases g with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨h,a⟩)
    · exact mem_union_right _ (mem_union.mpr a)
  have q := Nat.cast_le (α := ℝ) |>.mpr
    ((card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)))
  push_cast at q
  linarith [b.old_real s hs v,b.old_real s hs w]

theorem ub_prod (s : Finset (Pt n)) (hs : s.card ≤ 1501)
    (iv : i < v) (iw : i < w) :
    let G := board b.toBase D
    G.unitBill s v i * G.unitBill s w i ≤
      2*t/(H t:ℝ)*(G.unitBill s v i + G.unitBill s w i) +
        if exceptional v w D t s i then 16*(t:ℝ)^2 else 0 := by
  dsimp only
  have k := b.unit0 s v i
  have j := b.unit0 s w i
  have p : 0 ≤ 2*t/(H t:ℝ) := by positivity
  split
  · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg p (add_nonneg k j)))
    exact (mul_le_mul (b.unit_bound s hs iv) (b.unit_bound s hs iw) j (by positivity)).trans_eq
      (by ring)
  rename_i neg
  rw [add_zero,mul_add]
  by_cases lv : lowL v i (H t)
  · have a := b.unit_small s iw (fun g ↦ neg (.inl ⟨lv,g⟩)) (fun g ↦ neg (.inr (.inr g)))
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right a k).trans (le_add_of_nonneg_right (mul_nonneg p j))
  have a := b.unit_small s iv lv (fun g ↦ neg (.inr (.inl g)))
  exact (mul_le_mul_of_nonneg_right a j).trans (le_add_of_nonneg_left (mul_nonneg p k))

theorem pair_prod_sum (s : Finset (Pt n)) (hs : s.card ≤ 1501) (e : v ≠ w) :
    let G := board b.toBase D
    ∑ i ∈ G.off v w, G.unitBill s v i * G.unitBill s w i ≤
      2*t/(H t:ℝ)*(10*(t:ℝ)^2*n) +
        16*(t:ℝ)^2*(81*(H t:ℝ)^4+2*((t:ℝ)^2*n/(H t:ℝ))) := by
  let G := board b.toBase D
  let u := G.off v w
  have pv (i) (hi : i ∈ u) : i < v := (mem_filter.mp hi).2.1
  have pw (i) (hi : i ∈ u) : i < w := (mem_filter.mp hi).2.2.1
  refine (sum_le_sum (s := u) (fun i hi ↦ b.ub_prod s hs (pv i hi) (pw i hi))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [b.sumB s u v hs pv,b.sumB s u w hs pw]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (b.rare s hs e) (by positivity)

theorem common_product (e : v ≠ w) :
    let G := board b.toBase D
    ∑ i ∈ G.off v w, ((G.W v i ∩ G.W w i).card:ℝ)*G.m ≤ 2*t*n/(H t:ℝ) := by
  let G := board b.toBase D
  have q := diag_count b.toBase e b.dp
  have r := q.trans (Nat.mul_le_mul_right _ b.diag)
  have y : (∑ i ∈ G.off v w, ((G.W v i ∩ G.W w i).card:ℝ)) ≤ (t:ℝ)*n^2/(H t:ℝ) := by
    rw [le_div_iff₀ b.Hpos,← Nat.cast_sum]
    exact_mod_cast r
  dsimp only
  rw [← sum_mul]
  refine (mul_le_mul y b.m G.hm.le (by positivity)).trans_eq ?_
  have h := b.n0
  have j := b.Hpos
  field_simp

def capTerm (G : Space (Pt n) (Finset (Pt n))) (s : Finset (Pt n)) (v w i : Pt n) :=
  G.unitBill s v i * G.unitBill s w i + ((G.W v i ∩ G.W w i).card:ℝ)*G.m

theorem mass_unit (s : Finset (Pt n)) (hs : s.card ≤ 1501) (v w : Pt n) (i)
    (hi : i ∈ (board b.toBase D).off v w) :
    let G := board b.toBase D
    G.repeatCost s i G.b * capTerm G s v w i ≤
      G.m * capTerm G s v w i + if i ∈ s then (1/(t:ℝ)^30)*(20*(t:ℝ)^2) else 0 := by
  let G := board b.toBase D
  have a := (mem_filter.mp hi).2
  have p := b.unit0 s v i
  have q := b.unit0 s w i
  have m := G.hm
  have j : 0 ≤ G.m * capTerm G s v w i := by unfold capTerm; positivity
  dsimp only [Space.repeatCost]
  by_cases u : i ∈ s
  swap
  · simp [u]
  rw [if_pos u,if_pos u]
  refine le_trans ?_ (le_add_of_nonneg_left j)
  apply mul_le_mul_of_nonneg_left _ b.b0.le
  have c : ((G.W v i ∩ G.W w i).card:ℝ)*G.m ≤ 2*t :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left)) m.le).trans
      (b.fcard a.1)
  have g := mul_le_mul (b.unit_bound s hs a.1) (b.unit_bound s hs a.2.1) q (by positivity)
  unfold capTerm
  nlinarith [b.t2]
end Large
end
end Sweep.Grid

/-! ## Verification of all cost bounds and existence of a large sample -/

namespace Sweep.Grid
noncomputable section
open Finset Real
open scoped Classical

namespace Large
variable {n t D : ℕ} (b : Large n t D)
include b
theorem arith :
    2/(n:ℝ)*(2*t/(H t:ℝ)*(10*(t:ℝ)^2*n) +
        16*(t:ℝ)^2*(81*(H t:ℝ)^4+2*((t:ℝ)^2*n/(H t:ℝ))) + 2*t*n/(H t:ℝ)) +
      t*(1/(t:ℝ)^30*(20*(t:ℝ)^2)) ≤ 1/(t:ℝ)^5 := by
  have p := b.t0
  have q := b.n0
  have k : (t:ℝ)^3 ≤ (t:ℝ)^4 := pow_le_pow_right₀ b.t1 (by decide)
  have m : (t:ℝ) ≤ (t:ℝ)^4 := le_self_pow₀ b.t1 (by decide)
  have c1 : (40*(t:ℝ)^3+64*(t:ℝ)^4+4*t)/t^10 ≤ 108/(t:ℝ)^6 := by
    refine (div_le_div_of_nonneg_right (show 40*(t:ℝ)^3+64*(t:ℝ)^4+4*t ≤ 108*(t:ℝ)^4
      by linarith) (by positivity : 0 ≤ (t:ℝ)^10)).trans_eq ?_
    field_simp
  have c2 : 2592*(t:ℝ)^42/n ≤ 2592/(t:ℝ)^6 := by
    rw [div_le_div_iff₀ q (by positivity)]
    linarith [b.toBase.leN 48 (by decide)]
  have c3 : 20*(t:ℝ)^3/(t:ℝ)^30 ≤ 20/(t:ℝ)^6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_right₀ b.t1 (by decide : (9:ℕ) ≤ 30)]
  have c4 : 108/(t:ℝ)^6 + 2592/(t:ℝ)^6 + 20/(t:ℝ)^6 ≤ 1/(t:ℝ)^5 := by
    field_simp
    linarith [b.tmax]
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add c1 c2) c3).trans c4)
  rw [b.est_T]
  field_simp <;> ring

theorem crossCost (v w : Pt n) (e : v ≠ w) (s : Finset (Pt n)) (hs : s.card ≤ 1501) :
    (board b.toBase D).crossCost s v w ≤ 1/(t:ℝ)^5 := by
  let G := board b.toBase D
  let u := G.off v w
  have m : 0 ≤ ∑ i ∈ u, capTerm G s v w i := by
    have p := G.hm
    exact sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg (b.unit0 ..) (b.unit0 ..)) (by positivity)
  have a := sum_le_sum (s := u) (fun i hi ↦ b.mass_unit s hs v w i hi)
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at a
  have bnd : ∑ i ∈ u, capTerm G s v w i ≤
      2*t/(H t:ℝ)*(10*(t:ℝ)^2*n) +
        16*(t:ℝ)^2*(81*(H t:ℝ)^4+2*((t:ℝ)^2*n/(H t:ℝ))) + 2*t*n/(H t:ℝ) := by
    unfold capTerm
    rw [sum_add_distrib]
    exact add_le_add (b.pair_prod_sum s hs e) (b.common_product e)
  have sub : u.filter (· ∈ s) ⊆ s := fun i hi ↦ (mem_filter.mp hi).2
  have j : (↑(u.filter (· ∈ s)).card:ℝ) ≤ t :=
    Nat.cast_le.mpr ((card_le_card sub).trans (hs.trans ((by decide : 1501 ≤ 2000).trans b.tt)))
  exact a.trans ((add_le_add (mul_le_mul b.m bnd m (by positivity))
    (mul_le_mul_of_nonneg_right j (by positivity))).trans b.arith)

def cert : (board b.toBase D).Costs where
  a := cut
  C := excC D
  R := 0.84*log n
  T := 100
  pc := 1/(t:ℝ)^5
  err := 1/(t:ℝ)^610
  k := 256
  j := 500
  t := t
  P := pairs D t
  de := b.eta.trans (b.q.trans (by norm_num))
  dp := by change 0 < 1/(t:ℝ)^3;have := b.t0; positivity
  ap := by unfold cut;norm_num
  cp := Nat.cast_nonneg _
  rp := by have := b.lp; positivity
  pp := by positivity
  ep := by positivity
  error := b.small_error
  exposure := b.exposure
  scale := b.scale
  ne _ _ hp := (memP.mp hp).1.ne
  exc := b.exc_est
  price := b.price
  pair := b.crossCost
  tiny := b.tiny
  control := b.pair_floor
  cover := cover b.toBase D
  sep := b.sep
  line := b.line_pay

theorem found :
    ∃ x : (board b.toBase D).Sample, (n:ℝ) < ∑ v, x.val.x v := by
  apply b.cert.many
  rw [pt_card, Nat.cast_pow]
  change (n:ℝ) < (n:ℝ)^2 * (0.997*(1.02/(n:ℝ)))
  have h := b.n0
  field_simp
  linarith
end Large
end
end Sweep.Grid

/-! ## Existence of a suitable scale for every sufficiently large n -/

namespace Sweep.Grid
noncomputable section
open Filter Real

theorem log_control {n t : ℕ} (b : Base n t) (h : limit ≤ t) :
    log n ≤ t := by
  have z : (10000000000:ℝ) ≤ t := by exact_mod_cast h
  have h1 := log_le_log b.np b.upper
  rw [log_pow] at h1
  norm_num only [Nat.cast_ofNat] at h1
  have h2 := log_le_sub_one_of_pos (sqrt_pos_of_pos b.tp)
  rw [log_sqrt b.tp.le] at h2
  have h3 := sq_nonneg (√(t:ℝ) - 602)
  nlinarith only [h1,h2,h3,sq_sqrt b.tp.le,z]

theorem base_at {n t : ℕ} (e : t = Nat.findGreatest (fun k ↦ k^300 ≤ n) n)
    (hx : limit ≤ t) (hy : 2^300 ≤ t) : Base n t := by
  have h1 : (10000000000:ℝ) ≤ t := by exact_mod_cast hx
  have h2 : 1 ≤ t := (by decide : 1 ≤ limit).trans hx
  have h3 : t^300 ≤ n := by
    rw [e]
    exact Nat.findGreatest_spec (P := fun k ↦ k^300 ≤ n) (Nat.zero_le _) (by simp)
  have h4 : n < (t+1)^300 := by
    by_contra! l
    have h5 := Nat.le_findGreatest (P := fun k ↦ k^300 ≤ n)
      ((Nat.le_self_pow (by decide : (300:ℕ) ≠ 0) _).trans l) l
    rw [← e] at h5
    omega
  have h6 : n ≤ t^301 := by
    calc
      n ≤ (t+1)^300 := h4.le
      _ ≤ (2*t)^300 := Nat.pow_le_pow_left (by omega) 300
      _ = 2^300*t^300 := mul_pow _ _ _
      _ ≤ t*t^300 := Nat.mul_le_mul_right _ hy
      _ = t^301 := (pow_succ' t 300).symm
  exact ⟨by linarith,by exact_mod_cast h3,by exact_mod_cast h6⟩

theorem eventually_large (D : ℕ) (hD : 1 ≤ D) : ∀ᶠ n : ℕ in atTop, ∃ t, Large n t D := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have logs := tendsto_log_atTop.comp cast
  have lt := (tendsto_pow_const_mul_const_pow_of_lt_one 610
    (show 0 ≤ (0.95:ℝ) by norm_num) (by norm_num)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((eventually_ge_atTop limit).and ((eventually_ge_atTop (2^300)).and
      ((eventually_ge_atTop (2*D+1)).and ((eventually_ge_atTop (2+stripC D)).and
        ((eventually_ge_atTop (diagC D)).and (lt.and
          (cast.eventually (eventually_ge_atTop (Space.top 1501*2^500)))))))))
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (K^300),
    logs.eventually (eventually_ge_atTop 10000),
    logs.eventually (eventually_ge_atTop (100*(4+8*(stripC D:ℝ)))),
    logs.eventually (eventually_ge_atTop (100*(Space.top 513*(excC D:ℝ))))]
    with n hkn hk hlog hr he
  let t := Nat.findGreatest (fun k ↦ k^300 ≤ n) n
  have hkt : K ≤ t := Nat.le_findGreatest (P := fun k ↦ k^300 ≤ n) hkn hk
  obtain ⟨hx,hy,hw,hs,hd,hl,hc⟩ := hK t hkt
  have b : Base n t := base_at rfl hx hy
  change 100*(4+8*(stripC D:ℝ)) ≤ log n at hr
  change 100*(Space.top 513*(excC D:ℝ)) ≤ log n at he
  change (t:ℝ)^610*(0.95:ℝ)^t < 1/3 at hl
  refine ⟨t,b,hD,hx,hw,hs,hd,log_control b hx,hlog,?_,?_,?_,?_⟩
  · linarith only [hr]
  · linarith only [he]
  · rw [le_div_iff₀ (pow_pos b.tp _)]
    linarith only [hl]
  · exact hc.trans (le_self_pow₀ b.ht1 (by decide))

end
end Sweep.Grid

/-! ## Passing to the exact grid optimum and excluding recurrent values -/

namespace Sweep.Grid
open Finset Filter OMA.S_oeis_a248866
open scoped Classical

variable {n t D : ℕ}

theorem ordered (b : Large n t D) (x : (board b.toBase D).Sample)
    (v i j : Pt n) (hv : x.val.x v = 1) (hi : x.val.x i = 1) (hj : x.val.x j = 1)
    (h : i < v) (g : j < i) : D < (tri v i j).natAbs := by
  have vi := x.property.legal v (.inl hv) i h hi
  have vj := x.property.legal v (.inl hv) j (g.trans h) hj
  have ij := x.property.legal i (.inl hi) j g hj
  by_contra! y
  have el : eligible D t v i j := .inr ⟨y,lt_of_not_ge (fun p ↦ vi (.inl p)),
    lt_of_not_ge (fun p ↦ vj (.inl p)),lt_of_not_ge (fun p ↦ ij (.inl p))⟩
  exact vi (.inr ⟨j,memB.mpr ⟨g,h,el⟩,hj⟩)

theorem triple_bound (b : Large n t D) (x : (board b.toBase D).Sample)
    (v i j : Pt n) (hv : x.val.x v = 1) (hi : x.val.x i = 1) (hj : x.val.x j = 1)
    (e : v ≠ i) (f : v ≠ j) (g : i ≠ j) : D < (tri v i j).natAbs := by
  rcases lt_or_gt_of_ne e with h|h
  · rcases lt_or_gt_of_ne g with k|k
    · rw [tri_rot,tri_swap',Int.natAbs_neg]
      exact ordered b x j i v hj hi hv k h
    rcases lt_or_gt_of_ne f with l|l
    · rw [tri_rot]
      exact ordered b x i j v hi hj hv k l
    rw [tri_swap',Int.natAbs_neg]
    exact ordered b x i v j hi hv hj h l
  rcases lt_or_gt_of_ne g with k|k
  · rcases lt_or_gt_of_ne f with l|l
    · rw [tri_rot,tri_rot]
      exact ordered b x j v i hj hv hi l h
    rw [tri_swap,Int.natAbs_neg]
    exact ordered b x v j i hv hj hi l k
  exact ordered b x v i j hv hi hj h k

theorem best_gt (b : Large n t D) (hn : 3 ≤ n) : D < bestMinArea n := by
  obtain ⟨x,hx⟩ := b.found
  let u := univ.filter fun v : Pt n ↦ x.val.x v = 1
  have hs : ∑ v, x.val.x v = (u.card:ℝ) := by
    unfold u
    rw [← sum_boole]
    apply sum_congr rfl
    intro v _
    rcases x.property.x v with e|e <;> simp [e]
  have hu : n ≤ u.card := by exact_mod_cast (hx.trans_eq hs).le
  obtain ⟨s,hsu,hsize⟩ := Finset.exists_subset_card_eq hu
  have chosen (v : Pt n) (h : v ∈ s) : x.val.x v = 1 := (mem_filter.mp (hsu h)).2
  let area (p : GridPoint n × GridPoint n × GridPoint n) := twiceArea p.1 p.2.1 p.2.2
  change D + 1 ≤ sSup _
  apply le_csSup
  · refine ⟨Finset.univ.sup area, ?_⟩
    rintro d ⟨points, hcard, hpoints⟩
    obtain ⟨a,ha,c,hc,z,hz,hac,haz,hcz⟩ := Finset.two_lt_card.mp
      (show 2 < points.card by omega)
    exact (hpoints a ha c hc z hz hac haz hcz).trans
      (Finset.le_sup (f := area) (Finset.mem_univ (a,c,z)))
  · refine ⟨s.image ofLex, (card_image_of_injective _ ofLex.injective).trans hsize, ?_⟩
    intro a ha c hc z hz hac haz hcz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact triple_bound b x v i j (chosen v hv) (chosen i hi) (chosen j hj)
      (fun h ↦ hac (congrArg ofLex h)) (fun h ↦ haz (congrArg ofLex h))
      (fun h ↦ hcz (congrArg ofLex h))

theorem no_recurrence :
    {d : ℕ | ({n : ℕ | 3 ≤ n ∧ bestMinArea n = d} : Set ℕ).Infinite} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro d h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_large (d+1) (Nat.succ_pos _))
  apply h
  apply (Set.finite_Iio N).subset
  rintro n ⟨hn,he⟩
  exact lt_of_not_ge fun hn' ↦ by
    obtain ⟨t,b⟩ := hN n hn'
    have q := best_gt b hn
    omega

end Sweep.Grid

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a248866.main) := by
  rw [Sweep.Grid.no_recurrence,Set.encard_empty]
  norm_num
