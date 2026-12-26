import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1_H3_R1
import Mathlib.Combinatorics.Hall.Basic
-- Source: @wcwishson via https://github.com/lefttosolve2/open-math-agents/pull/324345
-- Adapted for a selectable batch of n/100000000 trees in the wider [n/8,7n/8] window.

/-
# Erdős 743, undirected almost-perfect packing in the leaf case
Credit: @wcwishson

The method is inspired by Allen, Böttcher, Clemens and Taraz,
arXiv:1906.11558. An ordered random forest walk controls single and
joint image probabilities. Pack the nonspanning rows before the largest
trees. For each large tree use a matching to place an independent
set of degree one or two. This order allows the final degree losses
to be small compared to the errors in the parent-count estimates.
-/
/- Finite probability laws on arbitrary sample spaces. The support can be
an overestimate, which allows restriction to a proved invariant. -/

namespace TreePacking743
open Finset
open scoped Classical

structure Law (Ω : Type) where
  supp : Finset Ω
  avg : (Ω → ℝ) → ℝ
  mono : ∀ {f g : Ω → ℝ}, (∀ x ∈ supp, f x ≤ g x) → avg f ≤ avg g
  const : ∀ c, avg (fun _ => c) = c
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  scale : ∀ c f, avg (fun x => c * f x) = c * avg f

namespace Law

variable {Ω Γ : Type} (μ : Law Ω) {f g : Ω → ℝ}

theorem congr (h : ∀ x ∈ μ.supp, f x = g x) : μ.avg f = μ.avg g :=
  le_antisymm (μ.mono fun x hx => (h x hx).le) (μ.mono fun x hx => (h x hx).ge)

theorem upper {c : ℝ} (h : ∀ x ∈ μ.supp, f x ≤ c) : μ.avg f ≤ c :=
  (μ.mono (g := fun _ => c) h).trans_eq (μ.const c)

theorem lower {c : ℝ} (h : ∀ x ∈ μ.supp, c ≤ f x) : c ≤ μ.avg f :=
  (μ.const c).symm.le.trans (μ.mono (f := fun _ => c) h)

theorem nonempty : μ.supp.Nonempty := by
  by_contra h
  have : (1:ℝ) ≤ 0 := by
    have e : μ.avg (fun _ => 1) ≤ μ.avg (fun _ => 0) :=
      μ.mono fun x hx => (h ⟨x,hx⟩).elim
    simpa only [μ.const] using e
  norm_num at this

theorem neg (f : Ω → ℝ) : μ.avg (fun x => -f x) = -μ.avg f := by
  simpa using μ.scale (-1) f

theorem sub (f g : Ω → ℝ) : μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp only [sub_eq_add_neg,μ.add,μ.neg]

theorem shift (f : Ω → ℝ) (c : ℝ) : μ.avg (fun x => f x * c) = μ.avg f * c := by
  simp only [mul_comm _ c,μ.scale]

theorem divide (f : Ω → ℝ) (c : ℝ) : μ.avg (fun x => f x / c) = μ.avg f / c := by
  simp only [div_eq_mul_inv,μ.shift]

theorem abs_le (h : ∀ x ∈ μ.supp, |f x| ≤ g x) : |μ.avg f| ≤ μ.avg g := by
  rw [_root_.abs_le]
  refine ⟨?_,μ.mono fun x hx => (le_abs_self _).trans (h x hx)⟩
  rw [← μ.neg]
  exact μ.mono fun x hx => (neg_le_neg (h x hx)).trans (neg_abs_le _)

theorem sum {ι : Type} (s : Finset ι) (u : ι → Ω → ℝ) :
    μ.avg (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, μ.avg (u i) := by
  induction s using Finset.induction_on with
  | empty => simp [μ.const]
  | @insert i s h ih => simp only [sum_insert h, μ.add,ih]

noncomputable def point (x : Ω) : Law Ω where
  supp := {x}
  avg := fun f => f x
  mono h := h _ (mem_singleton_self _)
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl

noncomputable def uniform (s : Finset Ω) (h : s.Nonempty) : Law Ω where
  supp := s
  avg := fun f => (∑ x ∈ s, f x) / s.card
  mono h := div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)
  const c := by
    have pos : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr h
    rw [sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ pos.ne']
  add f g := by rw [sum_add_distrib,add_div]
  scale c f := by rw [← mul_sum,mul_div_assoc]

noncomputable def bind (ν : Ω → Law Γ) : Law Γ where
  supp := μ.supp.biUnion fun x => (ν x).supp
  avg := fun f => μ.avg fun x => (ν x).avg f
  mono h := μ.mono fun x hx => (ν x).mono fun y hy => h y (mem_biUnion.mpr ⟨x,hx,hy⟩)
  const c := by simp only [Law.const]
  add f g := by simp only [Law.add]
  scale c f := by simp only [Law.scale]

noncomputable def map (u : Ω → Γ) : Law Γ where
  supp := μ.supp.image u
  avg := fun f => μ.avg fun x => f (u x)
  mono h := μ.mono fun x hx => h (u x) (mem_image_of_mem _ hx)
  const := μ.const
  add _ _ := μ.add _ _
  scale _ _ := μ.scale _ _

theorem mem_bind {ν : Ω → Law Γ} {y : Γ} :
    y ∈ (μ.bind ν).supp ↔ ∃ x ∈ μ.supp, y ∈ (ν x).supp := mem_biUnion

theorem mem_map {u : Ω → Γ} {y : Γ} :
    y ∈ (μ.map u).supp ↔ ∃ x ∈ μ.supp, u x = y := mem_image

end Law
end TreePacking743

/- Indicators, probabilities and restriction to a frequent success event. -/

namespace TreePacking743
open Finset
open scoped Classical

noncomputable def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem flag_true {p : Prop} (h : p) : flag p = 1 := if_pos h
@[simp] theorem flag_false {p : Prop} (h : ¬p) : flag p = 0 := if_neg h

theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num
theorem flag_le_one (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> norm_num

theorem flag_not (p : Prop) : flag (¬p) = 1 - flag p := by
  by_cases h : p <;> simp [h]

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases h : p <;> simp [h]

theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag_true hp,flag_true (h hp)]
  · rw [flag_false hp]; exact flag_nonneg _

theorem flag_sum {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ s, flag (p x) = ((s.filter p).card:ℝ) := by
  calc
    _ = ∑ x ∈ s, if p x then (1:ℝ) else 0 :=
      sum_congr rfl fun x _ => by by_cases h : p x <;> simp [h]
    _ = _ := by rw [← sum_filter]; simp

theorem filter_sum_flag {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    (∑ x ∈ s, flag (p x)*f x) = ∑ x ∈ s.filter p, f x := by
  rw [sum_filter]
  exact sum_congr rfl fun x _ => by by_cases h : p x <;> simp [h]

namespace Law
variable {Ω : Type} (μ : Law Ω)

noncomputable def pr (A : Ω → Prop) := μ.avg fun x => flag (A x)

theorem pr_nonneg (A : Ω → Prop) : 0 ≤ μ.pr A :=
  μ.lower fun _ _ => flag_nonneg _

theorem pr_le_one (A : Ω → Prop) : μ.pr A ≤ 1 :=
  μ.upper fun _ _ => flag_le_one _

theorem pr_mono {A B : Ω → Prop} (h : ∀ x ∈ μ.supp, A x → B x) : μ.pr A ≤ μ.pr B :=
  μ.mono fun x hx => flag_mono (h x hx)

theorem pr_compl (A : Ω → Prop) : μ.pr (fun x => ¬ A x) = 1 - μ.pr A := by
  simp only [pr,flag_not,μ.sub,μ.const]

theorem pr_union {I : Type} (s : Finset I) (A : I → Ω → Prop) :
    μ.pr (fun x => ∃ i ∈ s, A i x) ≤ ∑ i ∈ s, μ.pr (A i) := by
  unfold pr
  rw [← μ.sum s (fun i x => flag (A i x))]
  apply μ.mono
  intro x _
  by_cases h : ∃ i ∈ s, A i x
  · rw [flag_true h]
    obtain ⟨i,hi,e⟩ := h
    exact le_trans (flag_true e).ge
      (single_le_sum (f := fun j => flag (A j x)) (fun _ _ => flag_nonneg _) hi)
  · rw [flag_false h]
    exact sum_nonneg fun _ _ => flag_nonneg _

theorem uniform_pr {s : Finset Ω} (ne : s.Nonempty) (p : Ω → Prop) [DecidablePred p] :
    (uniform s ne).pr p = ((s.filter p).card:ℝ) / s.card :=
  congrArg (· / (s.card:ℝ)) (flag_sum s p)

noncomputable def cond (A : Ω → Prop) (ha : 0 < μ.pr A) : Law Ω where
  supp := μ.supp.filter A
  avg := fun f => μ.avg (fun x => flag (A x)*f x) / μ.pr A
  mono h := by
    apply div_le_div_of_nonneg_right _ ha.le
    apply μ.mono
    intro x hx
    by_cases e : A x
    · exact mul_le_mul_of_nonneg_left (h x (mem_filter.mpr ⟨hx,e⟩)) (flag_nonneg _)
    · simp [e]
  const c := by
    rw [μ.shift, ← show μ.pr A = μ.avg (fun x => flag (A x)) from rfl]
    exact mul_div_cancel_left₀ _ ha.ne'
  add f g := by simp only [mul_add,μ.add,add_div]
  scale c f := by
    simp only [mul_left_comm (flag _) c,μ.scale,mul_div_assoc]

theorem cond_avg {A : Ω → Prop} (ha : 0 < μ.pr A) (f : Ω → ℝ) :
    (μ.cond A ha).avg f * μ.pr A = μ.avg (fun x => flag (A x)*f x) :=
  div_mul_cancel₀ _ ha.ne'

theorem near_cond {A : Ω → Prop} (ha : 0 < μ.pr A) (f : Ω → ℝ)
    (hf : ∀ x ∈ μ.supp, 0 ≤ f x ∧ f x ≤ 1) :
    |(μ.cond A ha).avg f - μ.avg f| ≤ 1 - μ.pr A := by
  let ν := μ.cond A ha
  have lo : 0 ≤ ν.avg f := ν.lower fun x hx => (hf x (mem_filter.mp hx).1).1
  have hi : ν.avg f ≤ 1 := ν.upper fun x hx => (hf x (mem_filter.mp hx).1).2
  have orig : ν.avg f * μ.pr A ≤ μ.avg f := by
    rw [show ν.avg f * μ.pr A = _ from μ.cond_avg ha f]
    exact μ.mono fun x hx => mul_le_of_le_one_left (hf x hx).1 (flag_le_one _)
  have add : μ.avg f ≤ ν.avg f * μ.pr A + (1 - μ.pr A) := by
    rw [show ν.avg f * μ.pr A = _ from μ.cond_avg ha f, ← μ.pr_compl,pr, ← μ.add]
    apply μ.mono
    intro x hx
    by_cases h : A x
    · simp [h]
    · simpa [h] using (hf x hx).2
  have w := sub_nonneg.mpr (μ.pr_le_one A)
  change |ν.avg f - μ.avg f| ≤ _
  exact _root_.abs_le.mpr ⟨by linarith only [add,mul_nonneg lo w],
    by linarith only [orig,mul_le_mul_of_nonneg_right hi w]⟩

end Law
end TreePacking743

/-
# A finite sequence of adaptive choices

The law of the next choice depends only on the earlier coordinates.
The averaging identity below is the finite conditional expectation formula.
-/

namespace TreePacking743
open Finset
open scoped Classical

abbrev History (V : Type) := ℕ → V

def Agree {V : Type} (i : ℕ) (w z : History V) : Prop := ∀ j < i, w j = z j

def Known {V : Type} {α : Sort*} (i : ℕ) (f : History V → α) : Prop :=
  ∀ w z, Agree i w z → f w = f z

namespace Agree
variable {V : Type} {i j : ℕ} {w z : History V}

theorem mono (h : Agree i w z) (le : j ≤ i) : Agree j w z :=
  fun k hk => h k (lt_of_lt_of_le hk le)

theorem update (w : History V) (i : ℕ) (x : V) : Agree i (Function.update w i x) w :=
  fun _ k => Function.update_of_ne k.ne ..

theorem next (h : Agree i w z) (x : V) :
    Agree (i+1) (Function.update w i x) (Function.update z i x) := by
  intro k hk
  by_cases e : k = i
  · subst k; simp
  · rw [Function.update_of_ne e,Function.update_of_ne e,h k (by omega)]

theorem self (w : History V) (i : ℕ) : Agree (i+1) (Function.update w i (w i)) w := by
  rw [Function.update_eq_self]
  exact fun _ _ => rfl

end Agree

theorem Known.earlier {V : Type} {α : Sort*} {i j : ℕ} {f : History V → α}
    (h : Known i f) (le : i ≤ j) : Known j f :=
  fun w z e => h w z (e.mono le)

structure Kernel (V : Type) where
  law : ℕ → History V → Law V
  past : ∀ i, Known i (law i)

namespace Kernel

variable {V : Type} (K : Kernel V) {i j m : ℕ}

noncomputable def step (i : ℕ) (f : History V → ℝ) (w : History V) :=
  (K.law i w).avg fun x => f (Function.update w i x)

theorem known_step {f : History V → ℝ} (h : Known (i+1) f) :
    Known i (K.step i f) := by
  intro w z e
  unfold step
  rw [K.past i w z e]
  exact Law.congr _ fun x _ => h _ _ (e.next x)

theorem step_prior {f : History V → ℝ} (h : Known i f) (w : History V) :
    K.step i f w = f w := by
  unfold step
  simp only [fun x => h _ _ (Agree.update w i x),Law.const]

theorem step_scale {g : History V → ℝ} (h : Known i g) (f : History V → ℝ) (w : History V) :
    K.step i (fun z => g z * f z) w = g w * K.step i f w := by
  unfold step
  simp only [fun x => h _ _ (Agree.update w i x),Law.scale]

noncomputable def run (w : History V) : ℕ → Law (History V)
  | 0 => Law.point w
  | m+1 => (run w m).bind fun z => (K.law m z).map (Function.update z m)

theorem avg_succ (w : History V) (i : ℕ) (f : History V → ℝ) :
    (K.run w (i+1)).avg f = (K.run w i).avg (K.step i f) := by
  rw [run]; rfl

theorem avg_prior (w : History V) (h : i ≤ m) {f : History V → ℝ} (hf : Known i f) :
    (K.run w m).avg f = (K.run w i).avg f := by
  induction m,h using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    rw [avg_succ,← ih]
    exact Law.congr _ fun z _ => K.step_prior (hf.earlier le) z

theorem tower (w : History V) (h : i < m) {f : History V → ℝ} (hf : Known (i+1) f) :
    (K.run w m).avg f = (K.run w m).avg (K.step i f) := by
  rw [K.avg_prior w h hf,avg_succ,K.avg_prior w h.le (K.known_step hf)]

def Follows (m : ℕ) (w : History V) : Prop := ∀ i < m, w i ∈ (K.law i w).supp

theorem follows (w : History V) {z : History V} (h : z ∈ (K.run w m).supp) :
    K.Follows m z := by
  induction m generalizing z with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    rw [run,Law.mem_bind] at h
    obtain ⟨v,hv,hs⟩ := h
    obtain ⟨x,hx,rfl⟩ := (Law.mem_map _).mp hs
    intro i hi
    have eq := Agree.update v m x
    rw [K.past i _ v (eq.mono (by omega))]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · rw [eq _ lt]
      exact ih hv i lt
    · simpa using hx

end Kernel
end TreePacking743

/-
# Exponential moment of a bounded nonnegative observation

Use the mean in the variance bound. A rare event of large size can then
be treated at its actual frequency.
-/

namespace TreePacking743
open Real
open scoped Classical

namespace Law
variable {Ω : Type}

theorem moment (μ : Law Ω) (X : Ω → ℝ) {s R : ℝ} (hs : |s| * R ≤ 1)
    (bounds : ∀ w ∈ μ.supp, 0 ≤ X w ∧ X w ≤ R) :
    μ.avg (fun w => exp (s*(X w - μ.avg X))) ≤ exp (s^2*R*μ.avg X) := by
  let c := s + s^2*R
  have point (w) (hw : w ∈ μ.supp) : exp (s*X w) ≤ c*X w + 1 := by
    obtain ⟨lo,hi⟩ := bounds w hw
    have small : |s*X w| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg lo]
      exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans hs
    have quad : (s*X w)^2 ≤ s^2 * R * X w := by
      rw [mul_pow,mul_assoc,sq (X w)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi lo) (sq_nonneg _)
    dsimp [c]
    linarith only [(_root_.abs_le.mp (abs_exp_sub_one_sub_id_le small)).2,quad]
  have upper : μ.avg (fun w => exp (s*X w)) ≤ exp (c*μ.avg X) := by
    apply le_trans (μ.mono point)
    rw [μ.add,μ.scale,μ.const]
    exact add_one_le_exp _
  simp only [mul_sub,exp_sub,μ.divide]
  rw [div_le_iff₀ (exp_pos _),← exp_add]
  rw [show s^2*R*μ.avg X + s*μ.avg X = c*μ.avg X by dsimp [c]; ring]
  exact upper

end Law

namespace Kernel
variable {V : Type} (K : Kernel V)

noncomputable def noise (i : ℕ) (X : History V → ℝ) (w : History V) :=
  X w - K.step i X w

theorem noise_known {i : ℕ} {X : History V → ℝ} (h : Known (i+1) X) :
    Known (i+1) (K.noise i X) := by
  intro w z eq
  unfold noise
  rw [h w z eq,K.known_step h w z (eq.mono (by omega))]

theorem noise_moment {i : ℕ} {X : History V → ℝ} {s R M : ℝ}
    (hs : |s| * R ≤ 1) (hr : 0 ≤ R) (h : Known (i+1) X) (w : History V)
    (bounds : ∀ x ∈ (K.law i w).supp, 0 ≤ X (Function.update w i x) ∧
      X (Function.update w i x) ≤ R)
    (mean : K.step i X w ≤ M) :
    K.step i (fun v => exp (s*K.noise i X v)) w ≤ exp (s^2*R*M) := by
  have point := (K.law i w).moment (fun x => X (Function.update w i x)) hs bounds
  have same (x) : K.step i X (Function.update w i x) = K.step i X w :=
    K.known_step h _ _ (Agree.update w i x)
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left mean
    (show 0 ≤ s^2*R by positivity)))
  change (K.law i w).avg (fun x => exp (s*K.noise i X (Function.update w i x))) ≤ _
  simp only [noise,same]
  exact point

end Kernel
end TreePacking743

/- An exponential bound for a sum of observations centered at their
successive conditional means. The range and mean bounds may vary by step. -/

namespace TreePacking743
open Finset Real
open scoped Classical

namespace Kernel
variable {V : Type} (K : Kernel V) {m l : ℕ}

noncomputable def err (X : ℕ → History V → ℝ) (l : ℕ) (w : History V) :=
  ∑ i ∈ range l, K.noise i (X i) w

theorem err_known {X : ℕ → History V → ℝ} (h : ∀ i < l, Known (i+1) (X i)) :
    Known l (K.err X l) := by
  intro w z eq
  apply sum_congr rfl
  intro i hi
  exact (K.noise_known (h i (mem_range.mp hi))).earlier (mem_range.mp hi) w z eq

structure Bounded (X : ℕ → History V → ℝ) (R M : ℕ → ℝ) (l : ℕ) : Prop where
  known : ∀ i < l, Known (i+1) (X i)
  nonneg : ∀ i < l, 0 ≤ R i
  values : ∀ i < l, ∀ w x, x ∈ (K.law i w).supp →
    0 ≤ X i (Function.update w i x) ∧ X i (Function.update w i x) ≤ R i
  mean : ∀ i < l, ∀ w, K.step i (X i) w ≤ M i

variable {K} {X : ℕ → History V → ℝ} {R M : ℕ → ℝ}

theorem Bounded.initial (h : K.Bounded X R M m) (hl : l ≤ m) : K.Bounded X R M l where
  known i hi := h.known i (lt_of_lt_of_le hi hl)
  nonneg i hi := h.nonneg i (lt_of_lt_of_le hi hl)
  values i hi := h.values i (lt_of_lt_of_le hi hl)
  mean i hi := h.mean i (lt_of_lt_of_le hi hl)

theorem Bounded.moment (h : K.Bounded X R M l) (w : History V)
    {s : ℝ} (hs : ∀ i < l, |s| * R i ≤ 1) :
    (K.run w l).avg (fun z => exp (s * K.err X l z)) ≤
      exp (s^2 * ∑ i ∈ range l, R i * M i) := by
  induction l with
  | zero => simp only [err,range_zero,sum_empty,mul_zero,Law.const,le_refl]
  | succ l ih =>
    have g := h.initial (Nat.le_succ l)
    have known : Known l (fun z => exp (s * K.err X l z)) :=
      fun a b eq => by dsimp only; rw [K.err_known g.known a b eq]
    rw [K.avg_succ, sum_range_succ,mul_add,exp_add]
    have recu := ih g (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    apply le_trans _ (mul_le_mul_of_nonneg_right recu (exp_pos _).le)
    rw [← Law.shift]
    apply Law.mono
    intro z _
    have split (v : History V) : exp (s * K.err X (l+1) v) =
        exp (s * K.err X l v) * exp (s * K.noise l (X l) v) := by
      rw [err,sum_range_succ,mul_add,exp_add]; rfl
    simp only [split]
    rw [K.step_scale known, ← mul_assoc (s^2) (R l)]
    exact mul_le_mul_of_nonneg_left (K.noise_moment (hs l (Nat.lt_succ_self l)) (h.nonneg l (Nat.lt_succ_self l))
      (h.known l (Nat.lt_succ_self l)) z (h.values l (Nat.lt_succ_self l) z) (h.mean l (Nat.lt_succ_self l) z)) (exp_pos _).le

theorem Bounded.tail (h : K.Bounded X R M l) (w : History V) (hl : l ≤ m)
    {s : ℝ} (hs : ∀ i < l, |s| * R i ≤ 1) (sp : 0 ≤ s) (t : ℝ) :
    (K.run w m).pr (fun z => t < |K.err X l z|) ≤
      2 * exp (s^2 * (∑ i ∈ range l, R i * M i) - s*t) := by
  let a := exp (s^2 * ∑ i ∈ range l, R i * M i)
  have pos : (K.run w l).avg (fun z => exp (-s * K.err X l z)) ≤ a := by
    simpa only [neg_sq] using h.moment w (s := -s) (by simpa only [abs_neg])
  have hit (v : History V) : flag (t < |K.err X l v|) * exp (s*t) ≤
      exp (s * K.err X l v) + exp (-s * K.err X l v) := by
    by_cases e : t < |K.err X l v|
    · rw [flag_true e,one_mul]
      rcases lt_abs.mp e with lt|lt
      · exact le_add_of_le_of_nonneg
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left lt.le sp)) (exp_pos _).le
      · rw [neg_mul,← mul_neg]
        exact le_add_of_nonneg_of_le (exp_pos _).le
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left lt.le sp))
    · rw [flag_false e,zero_mul]; positivity
  have known : Known l (fun v => flag (t < |K.err X l v|)) :=
    fun b c eq => by dsimp only; rw [K.err_known h.known b c eq]
  rw [Law.pr,K.avg_prior w hl known,exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),
    ← Law.shift,two_mul]
  exact (Law.mono _ (fun v _ => hit v)).trans (by
    rw [Law.add]; exact add_le_add (h.moment w hs) pos)

end Kernel
end TreePacking743

/- Polynomial tails when a step has size O(n/log n) and the sum of
the conditional expectations is O(n). -/

namespace TreePacking743
open Real Finset
open scoped Classical

structure Budget (n ε C D : ℝ) : Prop where
  large : 1 < n
  pos : 0 < ε
  small : ε ≤ 1
  cost : 1 ≤ C
  unit : 1 ≤ D
  size : 160 * C * D * log n ≤ ε^2 * n

namespace Budget
variable {n ε C D : ℝ} (B : Budget n ε C D)
include B

theorem tilt :
    ∃ s : ℝ, 0 ≤ s ∧ s * D ≤ 1 ∧
      exp (s^2 * (D * (C*n)) - s*(ε*n)) ≤ 1/n^40 := by
  have hn := B.large
  have hn' : 0 < n := by linarith
  have he := B.pos
  have hc : 0 < C := by linarith [B.cost]
  have hd : 0 < D := by linarith [B.unit]
  have hp := log_pos hn
  let s := 80 * log n / (ε*n)
  have hs : 0 ≤ s := by unfold s; positivity
  have base : s*(ε*n) = 80*log n := div_mul_cancel₀ _ (by positivity)
  have cap : s*D*C ≤ ε/2 := by
    rw [show s = _ from (rfl : s = 80*log n / (ε*n)),
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < ε*n)]
    linarith only [B.size]
  have low : s*D ≤ 1 := by
    have := mul_le_mul_of_nonneg_left B.cost (mul_nonneg hs hd.le)
    linarith only [this,cap,B.small]
  refine ⟨s,hs,low,?_⟩
  rw [← exp_log (by positivity : 0 < n^40),one_div,← exp_neg,exp_le_exp,log_pow]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right cap (mul_nonneg hs hn'.le),base]

theorem reduce {C' D' : ℝ} (hc : C' ≤ C) (hc' : 1 ≤ C') (hd : D' ≤ D) (hd' : 1 ≤ D') :
    Budget n ε C' D' where
  large := B.large
  pos := B.pos
  small := B.small
  cost := hc'
  unit := hd'
  size := by
    apply le_trans _ B.size
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by gcongr : 160*C' ≤ 160*C) hd
      (by linarith) (by linarith [B.cost])) (log_pos B.large).le
end Budget

namespace Kernel
variable {V : Type} {K : Kernel V} {l m : ℕ}
  {R M : ℕ → ℝ} {X : ℕ → History V → ℝ}

theorem Bounded.poly {n ε C D : ℝ} (h : K.Bounded X R M l) (w : History V)
    (hl : l ≤ m) (b : Budget n ε C D) (r : ∀ i < l, R i ≤ D)
    (total : ∑ i ∈ range l, M i ≤ C * n) :
    (K.run w m).pr (fun z => ε*n < |K.err X l z|) ≤ 2 / n^40 := by
  have hd := b.unit
  obtain ⟨s,hs,sc,cap⟩ := b.tilt
  have small (i) (hi : i < l) : |s| * R i ≤ 1 := by
    rw [abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left (r i hi) hs).trans sc
  refine (h.tail w hl small hs _).trans ?_
  have var : (∑ i ∈ range l, R i * M i) ≤ D * (C*n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left total (by linarith : 0 ≤ D))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have le := mem_range.mp hi
    have pos : 0 ≤ M i := le_trans ((K.law i w).lower
      fun x hx => (h.values i le w x hx).1) (h.mean i le w)
    exact mul_le_mul_of_nonneg_right (r i le) pos
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (sub_le_sub
    (mul_le_mul_of_nonneg_left var (sq_nonneg s)) le_rfl)).trans cap) (by norm_num)

theorem bounded_of_range (K : Kernel V) (h : ∀ i < l, Known (i+1) (X i))
    (b : ∀ i < l, ∀ z, 0 ≤ X i z ∧ X i z ≤ R i) (w : History V) :
    K.Bounded X R R l where
  known := h
  nonneg i hi := (b i hi w).1.trans (b i hi w).2
  values i hi z x _ := b i hi (Function.update z i x)
  mean i hi z := (K.law i z).upper fun x _ => (b i hi (Function.update z i x)).2

end Kernel
end TreePacking743

/- Union bounds and approximate step averaging after excluding bad runs. -/

namespace TreePacking743
open Finset
open scoped Classical

namespace Law
variable {Ω : Type} {μ : Law Ω} {a b : ℝ} {A B : Ω → Prop}

def Likely (μ : Law Ω) (a : ℝ) (A : Ω → Prop) : Prop :=
  μ.pr (fun x => ¬ A x) ≤ a

theorem Likely.weaken (h : μ.Likely a A) (le : a ≤ b) (f : ∀ x ∈ μ.supp, A x → B x) :
    μ.Likely b B :=
  (μ.pr_mono (fun x hx => mt (f x hx))).trans (h.trans le)

theorem Likely.and (h : μ.Likely a A) (g : μ.Likely b B) :
    μ.Likely (a+b) (fun x => A x ∧ B x) := by
  apply le_trans _ (add_le_add h g)
  unfold pr
  rw [← μ.add]
  apply μ.mono
  intro x _
  by_cases hx : A x <;> by_cases hy : B x <;> simp [hx,hy]

theorem likely_all {I : Type} (s : Finset I) (F : I → Ω → Prop)
    (h : ∀ i ∈ s, μ.Likely a (F i)) :
    μ.Likely (s.card * a) (fun x => ∀ i ∈ s, F i x) := by
  have le := μ.pr_union s fun i x => ¬F i x
  apply le_trans _ ((le.trans (sum_le_sum h)).trans
    (show ∑ _i ∈ s, a ≤ (s.card:ℝ)*a by simp))
  apply μ.pr_mono
  intro x _ bad
  simpa only [not_forall,exists_prop] using bad

theorem likely_finite {I : Type} [Fintype I] (F : I → Ω → Prop)
    (h : ∀ i, μ.Likely a (F i)) :
    μ.Likely (Fintype.card I * a) (fun x => ∀ i, F i x) := by
  simpa using likely_all univ F fun i _ => h i

theorem Likely.bound (h : μ.Likely a A) : 1 - μ.pr A ≤ a := by
  rw [← pr_compl]; exact h

theorem Likely.positive (h : μ.Likely a A) (lt : a < 1) : 0 < μ.pr A := by
  linarith only [h.bound,lt]

theorem Likely.choose (h : μ.Likely a A) (lt : a < 1) : ∃ x ∈ μ.supp, A x :=
  nonempty_iff_ne_empty.mpr ((μ.cond A (h.positive lt)).nonempty.ne_empty) |>.elim
    fun x hx => ⟨x,mem_filter.mp hx⟩

end Law

namespace Kernel
variable {V : Type} {K : Kernel V} {m l : ℕ} {n ε C D : ℝ}

theorem Bounded.likely {R M : ℕ → ℝ} {X : ℕ → History V → ℝ}
    (h : K.Bounded X R M l) (w : History V)
    (hl : l ≤ m) (b : Budget n ε C D) (r : ∀ i < l, R i ≤ D)
    (total : ∑ i ∈ range l, M i ≤ C * n) :
    (K.run w m).Likely (2 / n^40) (fun z => |K.err X l z| ≤ ε*n) := by
  simpa only [Law.Likely,not_le] using h.poly w hl b r total

structure Approx (K : Kernel V) (m : ℕ) (ρ : ℝ) (ν : Law (History V)) : Prop where
  follows : ∀ w ∈ ν.supp, K.Follows m w
  step : ∀ i < m, ∀ f, Known (i+1) f → (∀ w, 0 ≤ f w ∧ f w ≤ 1) →
    |ν.avg f - ν.avg (K.step i f)| ≤ ρ

theorem restrict {A : History V → Prop} {a : ℝ} {w : History V}
    (h : (K.run w m).Likely a A) (lt : a < 1) :
    ∃ ν, K.Approx m (2*a) ν ∧ ∀ z ∈ ν.supp, A z := by
  let μ := K.run w m
  have pos : 0 < μ.pr A := h.positive lt
  refine ⟨μ.cond A pos,⟨fun _ hx => K.follows _ (mem_filter.mp hx).1,?_⟩,
    fun _ hx => (mem_filter.mp hx).2⟩
  intro i hi f known b
  have hit := (μ.near_cond pos f fun z _ => b z).trans h.bound
  have mean : ∀ z ∈ μ.supp, 0 ≤ K.step i f z ∧ K.step i f z ≤ 1 :=
    fun z _ => ⟨(K.law i z).lower fun _ _ => (b _).1,(K.law i z).upper fun _ _ => (b _).2⟩
  have other := (μ.near_cond pos _ mean).trans h.bound
  have eq : μ.avg f = μ.avg (K.step i f) := K.tower w hi known
  rw [eq] at hit
  rw [two_mul]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hit,abs_le.mp other]

end Kernel
end TreePacking743

/- Fractions of a candidate set inside a test set. -/

namespace TreePacking743
open Finset
open scoped Classical

theorem unscale_error {x t d K n : ℝ} (hn : 0 < n) (hk : 0 < K)
    (base : n ≤ K*d) (e : |x| * d ≤ t) : |x| ≤ K*t/n := by
  rw [le_div_iff₀ hn]
  calc
    _ ≤ |x| * (K*d) := mul_le_mul_of_nonneg_left base (abs_nonneg _)
    _ = K*(|x| * d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e hk.le

theorem unit_combine {x y q t u r : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1)
    (e : |x - q*r| ≤ t) (g : |y - r| ≤ u) : |x - q*y| ≤ t + u := by
  have mul : |q*(y-r)| ≤ u := by
    rw [abs_mul,abs_of_nonneg hq]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans g
  rw [show x-q*y = x-q*r-q*(y-r) by ring]
  exact (abs_sub _ _).trans (add_le_add e mul)

theorem Law.abs_bound {Ω : Type} (μ : Law Ω) {f : Ω → ℝ} {t : ℝ}
    (h : ∀ x ∈ μ.supp, |f x| ≤ t) : |μ.avg f| ≤ t :=
  (μ.abs_le (g := fun _ => t) h).trans (μ.const t).le

variable {V : Type} [DecidableEq V]

noncomputable def share (A T : Finset V) : ℝ := ((A ∩ T).card:ℝ) / A.card

namespace share
variable {A B T : Finset V}

theorem bounds (A T : Finset V) : 0 ≤ share A T ∧ share A T ≤ 1 := by
  unfold share
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast card_le_card (inter_subset_left (s₁ := A) (s₂ := T))

theorem scale (A T : Finset V) : share A T * A.card = ((A ∩ T).card:ℝ) := by
  rcases A.eq_empty_or_nonempty with he|ne
  · simp [he]
  · exact div_mul_cancel₀ _ (by exact_mod_cast (card_pos.mpr ne).ne')

theorem hit (ne : A.Nonempty) (T : Finset V) :
    (Law.uniform A ne).pr (· ∈ T) = share A T := by
  rw [Law.uniform_pr ne,share]
  congr 2

theorem close {q t n K : ℝ} (hn : 0 < n) (hk : 0 < K)
    (base : n ≤ K*A.card) (e : |((A ∩ T).card:ℝ) - q*A.card| ≤ t) :
    |share A T - q| ≤ K*t/n := by
  apply unscale_error hn hk base
  have eq : |(share A T - q) * (A.card:ℝ)| ≤ t := by rw [sub_mul,scale]; exact e
  rwa [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (A.card:ℝ))] at eq

theorem drift {n K r : ℝ} (hn : 0 < n) (hk : 0 < K)
    (base : n ≤ K*A.card) (sub : A ⊆ B)
    (gap : (B.card:ℝ) - A.card ≤ r) (T : Finset V) :
    |share A T - share B T| ≤ K*(r+r)/n := by
  apply close hn hk base
  have lo : ((A ∩ T).card:ℝ) ≤ (B ∩ T).card := by
    exact_mod_cast card_le_card (inter_subset_inter sub (Subset.refl T))
  have hi : ((B ∩ T).card:ℝ) - (A ∩ T).card ≤ r := by
    have ss : (B ∩ T) \ (A ∩ T) ⊆ B \ A := by
      intro x hx
      simp only [mem_sdiff,mem_inter] at hx ⊢
      exact ⟨hx.1.1,fun h => hx.2 ⟨h,hx.1.2⟩⟩
    have e := card_le_card ss
    rw [card_sdiff_of_subset (inter_subset_inter sub (Subset.refl T)),
      card_sdiff_of_subset sub] at e
    have a := card_le_card sub
    have b := card_le_card (inter_subset_inter sub (Subset.refl T))
    apply le_trans _ gap
    have f : (((B ∩ T).card:ℝ) + A.card) ≤ B.card + ((A ∩ T).card:ℝ) := by
      exact_mod_cast (show (B ∩ T).card + A.card ≤ B.card + (A ∩ T).card by omega)
    linarith only [f]
  apply unit_combine (bounds B T).1 (bounds B T).2 (r := (B.card:ℝ))
  · rw [scale,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr lo)]
    exact hi
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast card_le_card sub))]
    exact gap

end share
end TreePacking743

/-
# Orienting a tree away from a root

An initial numbering supplies an acyclic relation in which each vertex has
at most one predecessor. Restriction to any subset gives a rooted forest.
-/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V]

structure BranchOrder (T : SimpleGraph V) where
  rank : V → ℕ
  inj : Function.Injective rank
  bound : ∀ x, rank x < Fintype.card V
  unique : ∀ {x y z}, T.Adj x z → T.Adj y z →
    rank x < rank z → rank y < rank z → x = y

theorem tree_numbering (T : SimpleGraph V) (ht : T.IsTree) :
    Nonempty (BranchOrder T) := by
  suffices ∀ m : ℕ, ∀ {A : Type} [Fintype A] (G : SimpleGraph A),
      G.IsTree → Fintype.card A ≤ m → Nonempty (BranchOrder G) from
    this _ T ht le_rfl
  intro m
  induction m with
  | zero =>
    intro A _ G hg small
    have := Fintype.card_pos_iff.mpr hg.connected.nonempty
    omega
  | succ m ih =>
    intro A _ G hg small
    by_cases h : Fintype.card A ≤ 1
    · have := Fintype.card_le_one_iff_subsingleton.mp h
      exact ⟨⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,
        fun _ => Fintype.card_pos_iff.mpr hg.connected.nonempty,
        fun _ _ _ _ => Subsingleton.elim _ _⟩⟩
    have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v,hv⟩ := hg.exists_vert_degree_one_of_nontrivial
    let C := ({v}ᶜ : Set A)
    have tree : (G.induce C).IsTree :=
      ⟨hg.connected.induce_compl_singleton_of_degree_eq_one hv,hg.isAcyclic.induce _⟩
    have size : Fintype.card C = Fintype.card A - 1 := by
      unfold C
      rw [Fintype.card_compl_set]
      simp
    obtain ⟨o⟩ := ih (G.induce C) tree (by omega)
    let f (x : A) := if h : x = v then Fintype.card C else o.rank ⟨x,h⟩
    have top : f v = Fintype.card C := by simp [f]
    have lo (x : A) (hx : x ≠ v) : f x < Fintype.card C := by
      rw [show f x = o.rank ⟨x,hx⟩ from dif_neg hx]
      exact o.bound _
    have bound (x) : f x ≤ Fintype.card C := by
      by_cases hx : x = v
      · exact le_of_eq (hx ▸ top)
      · exact (lo x hx).le
    refine ⟨⟨f,?_,fun x => by have := bound x; omega,?_⟩⟩
    · intro x y eq
      by_cases hx : x = v <;> by_cases hy : y = v
      · exact hx.trans hy.symm
      · subst x; exact ((lo y hy).ne (eq.symm.trans top)).elim
      · subst y; exact ((lo x hx).ne (eq.trans top)).elim
      · simp only [f,dif_neg hx,dif_neg hy] at eq
        exact congrArg Subtype.val (o.inj eq)
    · intro x y z xz yz hx hy
      by_cases hz : z = v
      · subst z
        obtain ⟨_,_,un⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
        exact (un x xz.symm).trans (un y yz.symm).symm
      have nx : x ≠ v := fun e => (not_lt.mpr (bound z)) (by rwa [e,top] at hx)
      have ny : y ≠ v := fun e => (not_lt.mpr (bound z)) (by rwa [e,top] at hy)
      simp only [f,dif_neg nx,dif_neg ny,dif_neg hz] at hx hy
      exact congrArg Subtype.val (o.unique (x := ⟨x,nx⟩) (y := ⟨y,ny⟩)
        (z := ⟨z,hz⟩) xz yz hx hy)

namespace BranchOrder

variable {T : SimpleGraph V} (o : BranchOrder T)

def edge (x y : V) : Prop := T.Adj x y ∧ o.rank x < o.rank y

theorem parent_unique {x y z : V} (a : o.edge x z) (b : o.edge y z) : x = y :=
  o.unique a.1 b.1 a.2 b.2

theorem split_edge {x y : V} (e : T.Adj x y) : o.edge x y ∨ o.edge y x := by
  rcases lt_or_gt_of_ne (o.inj.ne e.ne) with h|h
  · exact Or.inl ⟨e,h⟩
  · exact Or.inr ⟨e.symm,h⟩

end BranchOrder
end TreePacking743

/- Concatenating two orders and recording the children whose edge
can span more than the prescribed distance. -/

namespace TreePacking743.BranchOrder
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {T : SimpleGraph V} (o : BranchOrder T)

structure Numbering (S : Finset V) (b : ℕ) (B : Finset V) where
  pos : V → ℕ
  inj : Set.InjOn pos (S : Set V)
  bound : ∀ x ∈ S, pos x < S.card
  prior : ∀ x ∈ S, ∀ y ∈ S, o.edge x y → pos x < pos y
  short : ∀ x ∈ S, ∀ y ∈ S, o.edge x y → y ∉ B → pos y ≤ pos x + b

variable {o} {S U W B : Finset V} {b : ℕ}

theorem concat (a : o.Numbering U b B) (c : o.Numbering W b ∅)
    (eq : S = U ∪ W) (dis : Disjoint U W) (back : ∀ x ∈ W, ∀ y ∈ U, ¬o.edge x y)
    (E : Finset V) (jump : ∀ x ∈ U, ∀ y ∈ W, o.edge x y → y ∈ E) :
    Nonempty (o.Numbering S b (B ∪ E)) := by
  let p x := if x ∈ U then a.pos x else U.card + c.pos x
  have fst {x} (hx : x ∈ U) : p x = a.pos x := if_pos hx
  have snd {x} (hx : x ∈ W) : p x = U.card + c.pos x :=
    if_neg (fun h => disjoint_left.mp dis h hx)
  have below {x} (hx : x ∈ U) : p x < U.card := by rw [fst hx]; exact a.bound x hx
  have above {x} (hx : x ∈ W) : U.card ≤ p x := by rw [snd hx]; omega
  have side {x} (hx : x ∈ S) : x ∈ U ∨ x ∈ W := mem_union.mp (eq ▸ hx)
  refine ⟨⟨p,?_,?_,?_,?_⟩⟩
  · intro x hx y hy e
    rcases side hx with hx|hx <;> rcases side hy with hy|hy
    · rw [fst hx,fst hy] at e
      exact a.inj hx hy e
    · exact ((lt_of_lt_of_le (below hx) (above hy)).ne e).elim
    · exact ((lt_of_lt_of_le (below hy) (above hx)).ne e.symm).elim
    · rw [snd hx,snd hy] at e
      exact c.inj hx hy (Nat.add_left_cancel e)
  · intro x hx
    rw [eq,card_union_of_disjoint dis]
    rcases side hx with hx|hx
    · exact lt_of_lt_of_le (below hx) (Nat.le_add_right ..)
    · rw [snd hx]
      exact Nat.add_lt_add_left (c.bound x hx) _
  · intro x hx y hy e
    rcases side hx with hx|hx <;> rcases side hy with hy|hy
    · rw [fst hx,fst hy]
      exact a.prior x hx y hy e
    · exact lt_of_lt_of_le (below hx) (above hy)
    · exact (back x hx y hy e).elim
    · rw [snd hx,snd hy]
      exact Nat.add_lt_add_left (c.prior x hx y hy e) _
  · intro x hx y hy e h
    rcases side hx with hx|hx <;> rcases side hy with hy|hy
    · rw [fst hx,fst hy]
      exact a.short x hx y hy e (fun k => h (mem_union_left _ k))
    · exact (h (mem_union_right _ (jump x hx y hy e))).elim
    · exact (back x hx y hy e).elim
    · rw [snd hx,snd hy]
      have := c.short x hx y hy e (notMem_empty _)
      omega

theorem small_numbering (o : BranchOrder T) (size : S.card ≤ b) :
    Nonempty (o.Numbering S b ∅) := by
  let pre (x) := S.filter fun y => o.rank y < o.rank x
  let q x := (pre x).card
  have mono {x y} (hx : x ∈ S) (lt : o.rank x < o.rank y) : q x < q y := by
    apply card_lt_card
    have sub : pre x ⊆ pre y := fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 lt⟩
    exact ⟨sub,fun h => (lt_irrefl _) (mem_filter.mp (h (mem_filter.mpr ⟨hx,lt⟩))).2⟩
  have bound (x) (hx : x ∈ S) : q x < S.card :=
    card_lt_card ⟨filter_subset _ _,fun h => (lt_irrefl _) (mem_filter.mp (h hx)).2⟩
  refine ⟨⟨q,?_,bound,fun _ hx _ _ e => mono hx e.2,?_⟩⟩
  · intro x hx y hy e
    rcases lt_trichotomy (o.rank x) (o.rank y) with h|h|h
    · exact ((mono hx h).ne e).elim
    · exact o.inj h
    · exact ((mono hy h).ne e.symm).elim
  · intro x _ y hy _ _
    exact (bound y hy).le.trans (size.trans (Nat.le_add_left ..))

end TreePacking743.BranchOrder

/- A descendant set is closed under children. Its only possible incoming
edge goes to its root. These statements hold on arbitrary restrictions. -/

namespace TreePacking743.BranchOrder
open Finset SimpleGraph Relation
open scoped Classical
variable {V : Type} [Fintype V] {T : SimpleGraph V} (o : BranchOrder T)

noncomputable def cone (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => ReflTransGen o.edge v w

noncomputable def below (S : Finset V) (v : V) : Finset V := (o.cone S v).erase v

variable {o} {S R : Finset V} {v x y : V}

theorem mem_cone (h : v ∈ S) : v ∈ o.cone S v := mem_filter.mpr ⟨h,.refl⟩

theorem cone_sub : o.cone S v ⊆ S := filter_subset _ _

theorem below_sub : o.below S v ⊆ S := (erase_subset ..).trans cone_sub

theorem below_mono (h : R ⊆ S) : o.below R v ⊆ o.below S v := by
  intro x hx
  obtain ⟨ne,hc⟩ := mem_erase.mp hx
  obtain ⟨hr,hx⟩ := mem_filter.mp hc
  exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨h hr,hx⟩⟩

theorem rank_le (h : ReflTransGen o.edge x y) : o.rank x ≤ o.rank y := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans e.2.le

theorem below_rank (h : x ∈ o.below S v) : o.rank v < o.rank x := by
  obtain ⟨ne,hx⟩ := mem_erase.mp h
  exact (rank_le (mem_filter.mp hx).2).lt_of_ne (o.inj.ne ne.symm)

theorem cone_forward (h : x ∈ o.cone S v) (hy : y ∈ S) (e : o.edge x y) :
    y ∈ o.cone S v := mem_filter.mpr ⟨hy,((mem_filter.mp h).2).tail e⟩

theorem cone_back (hx : x ∈ S) (h : y ∈ o.below S v) (e : o.edge x y) :
    x ∈ o.cone S v := by
  obtain ⟨ne,hy⟩ := mem_erase.mp h
  rcases (mem_filter.mp hy).2.cases_tail with eq | ⟨z,hz,zy⟩
  · exact (ne eq).elim
  · have eq := o.parent_unique e zy
    subst z
    exact mem_filter.mpr ⟨hx,hz⟩

theorem below_forward (h : x ∈ o.below S v) (hy : y ∈ S) (e : o.edge x y) :
    y ∈ o.below S v := by
  have ne : y ≠ v := fun eq => (lt_trans (below_rank h) e.2).ne (congrArg _ eq.symm)
  exact mem_erase.mpr ⟨ne,cone_forward (mem_erase.mp h).2 hy e⟩

theorem below_proper (hv : v ∈ S) : o.below S v ⊂ S :=
  ⟨below_sub,fun k => notMem_erase v _ (k hv)⟩

end TreePacking743.BranchOrder

/- Ordering a rooted forest so that few children are far from their
parent. A large descendant set can be removed at the cost of at most
one vertex degree in exceptional edges. -/

namespace TreePacking743.BranchOrder
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {T : SimpleGraph V} (o : BranchOrder T) {b : ℕ}

/-- When all subtrees are small, concatenate the components in any
topological order, without exceptional edges. -/
theorem small_components (S : Finset V)
    (small : ∀ v ∈ S, (o.below S v).card < b) : Nonempty (o.Numbering S b ∅) := by
  induction S using Finset.strongInductionOn with | _ S ih
  rcases S.eq_empty_or_nonempty with eq|ne
  · exact o.small_numbering (by simp [eq])
  obtain ⟨v,hv,least⟩ := exists_min_image S o.rank ne
  let A := o.cone S v
  have sub : A ⊆ S := cone_sub
  have root : v ∈ A := mem_cone hv
  have size : A.card ≤ b := by
    have k := small v hv
    change (A.erase v).card < b at k
    rw [card_erase_of_mem root] at k
    omega
  obtain ⟨a⟩ := o.small_numbering size
  obtain ⟨c⟩ := ih _ (sdiff_ssubset sub ⟨v,root⟩) (fun x hx =>
    lt_of_le_of_lt (card_le_card (below_mono sdiff_subset)) (small x (mem_sdiff.mp hx).1))
  have back : ∀ x ∈ S \ A, ∀ y ∈ A, ¬o.edge x y := by
    intro x hx y hy e
    have xS := (mem_sdiff.mp hx).1
    have yv : y ≠ v := by
      rintro rfl
      exact e.2.not_ge (least x xS)
    exact (mem_sdiff.mp hx).2 (cone_back xS (mem_erase.mpr ⟨yv,hy⟩) e)
  have jump : ∀ x ∈ A, ∀ y ∈ S \ A, o.edge x y → y ∈ (∅ : Finset V) := by
    intro x hx y hy e
    exact ((mem_sdiff.mp hy).2 (cone_forward hx (mem_sdiff.mp hy).1 e)).elim
  simpa only [union_empty] using concat a c (union_sdiff_of_subset sub).symm
    disjoint_sdiff_self_right back ∅ jump

/-- Order an arbitrary restriction of the forest. The number of edges
of length greater than b is at most Δ times the number of full b-blocks. -/
theorem few_long [DecidableRel T.Adj] (S : Finset V) (hb : 0 < b) :
    ∃ B : Finset V, B.card*b ≤ T.maxDegree*S.card ∧ Nonempty (o.Numbering S b B) := by
  induction S using Finset.strongInductionOn with | _ S ih
  let L := S.filter fun v => b ≤ (o.below S v).card
  rcases L.eq_empty_or_nonempty with empty|large
  · refine ⟨∅,by simp,o.small_components S ?_⟩
    intro v hv
    exact lt_of_not_ge fun h =>
      notMem_empty v (empty ▸ (show v ∈ L from mem_filter.mpr ⟨hv,h⟩))
  obtain ⟨v,hv,last⟩ := exists_max_image L o.rank large
  obtain ⟨_,k⟩ := mem_filter.mp hv
  let W := o.below S v
  have sub : W ⊆ S := below_sub
  have ne : W.Nonempty := card_pos.mp (lt_of_lt_of_le hb k)
  obtain ⟨B,cost,⟨a⟩⟩ := ih _ (sdiff_ssubset sub ne)
  have tiny : ∀ w ∈ W, (o.below W w).card < b := by
    intro w hw
    apply lt_of_not_ge
    intro h
    exact (below_rank hw).not_ge
      (last w (mem_filter.mpr ⟨sub hw,h.trans (card_le_card (below_mono sub))⟩))
  obtain ⟨c⟩ := o.small_components W tiny
  have back : ∀ x ∈ W, ∀ y ∈ S \ W, ¬o.edge x y := fun _ hx _ hy e =>
    (mem_sdiff.mp hy).2 (below_forward hx (mem_sdiff.mp hy).1 e)
  have jump : ∀ x ∈ S \ W, ∀ y ∈ W, o.edge x y → y ∈ T.neighborFinset v := by
    intro x hx y hy e
    have xv : x = v := by
      by_contra ne
      exact (mem_sdiff.mp hx).2 (mem_erase.mpr ⟨ne,cone_back (mem_sdiff.mp hx).1 hy e⟩)
    subst x
    simpa using e.1
  refine ⟨B ∪ T.neighborFinset v,?_,concat a c (sdiff_union_of_subset sub).symm
    disjoint_sdiff_self_left back _ jump⟩
  calc
    _ ≤ (B.card + (T.neighborFinset v).card)*b := Nat.mul_le_mul_right _ (card_union_le ..)
    _ ≤ T.maxDegree*(S \ W).card + T.maxDegree*W.card := by
      rw [Nat.add_mul,card_neighborFinset_eq_degree]
      exact Nat.add_le_add cost (Nat.mul_le_mul (T.degree_le_maxDegree v) k)
    _ = _ := by rw [← Nat.mul_add,card_sdiff_add_card_eq_card sub]

end TreePacking743.BranchOrder

/-
# Sequential description of an arbitrary pruned tree

A root at step i is recorded by prev i = i. Every other step needs a single
earlier label. Sets of steps are ordinary initial segments of the naturals.
-/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

structure Parents where
  prev : ℕ → ℕ
  le : ∀ i, prev i ≤ i

namespace Parents
variable (P : Parents)

def child (i j : ℕ) : Prop := i < j ∧ P.prev j = i

noncomputable def kids (m i : ℕ) : Finset ℕ := (range m).filter (P.child i)

def late (m b : ℕ) : Finset ℕ := (range m).filter fun i => P.prev i + b < i

@[simp] theorem mem_kids {i j m : ℕ} :
    j ∈ P.kids m i ↔ j < m ∧ i < j ∧ P.prev j = i := by simp [kids,child]

@[simp] theorem mem_late {i m b : ℕ} :
    i ∈ P.late m b ↔ i < m ∧ P.prev i + b < i := by simp [late]

theorem kids_mono {m r : ℕ} (mr : m ≤ r) (i : ℕ) : P.kids m i ⊆ P.kids r i := by
  intro j hj
  exact (P.mem_kids).mpr ⟨lt_of_lt_of_le (P.mem_kids.mp hj).1 mr,(P.mem_kids.mp hj).2⟩

theorem kids_disjoint {i j : ℕ} (ne : i ≠ j) (m : ℕ) :
    Disjoint (P.kids m i) (P.kids m j) :=
  disjoint_left.mpr fun _ ha hb =>
    ne ((P.mem_kids.mp ha).2.2.symm.trans (P.mem_kids.mp hb).2.2)

theorem kids_total (m : ℕ) : ∑ i ∈ range m, (P.kids m i).card ≤ m := by
  rw [← card_biUnion (fun _ _ _ _ ne => P.kids_disjoint ne m)]
  refine le_trans (card_le_card ?_) (card_range m).le
  intro j hj
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
  exact mem_range.mpr (P.mem_kids.mp hi).1

end Parents

variable {V : Type} [Fintype V]

structure Listing (T : SimpleGraph V) where
  order : Parents
  pos : V → ℕ
  inj : Function.Injective pos
  bound : ∀ v, pos v < Fintype.card V
  adj : ∀ v w, T.Adj v w ↔ order.child (pos v) (pos w) ∨ order.child (pos w) (pos v)

namespace Listing
variable {T : SimpleGraph V} (L : Listing T)

theorem full : univ.image L.pos = range (Fintype.card V) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (L.bound v)
  · rw [card_image_of_injective _ L.inj,card_univ,card_range]

theorem get {i : ℕ} (h : i < Fintype.card V) : ∃ v, L.pos v = i := by
  have hi : i ∈ univ.image L.pos := L.full.symm ▸ mem_range.mpr h
  obtain ⟨v,_,e⟩ := mem_image.mp hi
  exact ⟨v,e⟩

theorem forward {x y : V} (h : T.Adj x y) (lt : L.pos x < L.pos y) :
    L.order.prev (L.pos y) = L.pos x := by
  rcases (L.adj x y).mp h with e|e
  · exact e.2
  · exact (lt.asymm e.1).elim

theorem branching [DecidableRel T.Adj] (i : ℕ) :
    (L.order.kids (Fintype.card V) i).card ≤ T.maxDegree := by
  by_cases h : i < Fintype.card V
  · obtain ⟨x,rfl⟩ := L.get h
    have sub : L.order.kids (Fintype.card V) (L.pos x) ⊆ (T.neighborFinset x).image L.pos := by
      intro j hj
      obtain ⟨hj,h⟩ := L.order.mem_kids.mp hj
      obtain ⟨y,rfl⟩ := L.get hj
      exact mem_image.mpr ⟨y,by simpa using (L.adj x y).mpr (.inl h),rfl⟩
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_neighborFinset_eq_degree]
    exact T.degree_le_maxDegree _
  · have e : L.order.kids (Fintype.card V) i = ∅ := by
      ext j
      simp
      omega
    simp [e]

end Listing
end TreePacking743

/- Transfer the forest ordering to the actual indices of the sequential choices. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {T : SimpleGraph V} {b : ℕ}

theorem listing_of_numbering (S : Set V) [Fintype S] (o : BranchOrder T)
    {B : Finset V} (a : o.Numbering S.toFinset b B) :
    ∃ L : Listing (T.induce S), (L.order.late (Fintype.card S) b).card ≤ B.card := by
  let q (x : S) := a.pos x.val
  have mem (x : S) : x.val ∈ S.toFinset := Set.mem_toFinset.mpr x.property
  have inj : Function.Injective q := fun x y e => Subtype.ext (a.inj (mem x) (mem y) e)
  have bound (x : S) : q x < Fintype.card S := by
    simpa [q] using a.bound x.val (mem x)
  let E (i j : ℕ) := ∃ x y : S, q x = i ∧ q y = j ∧ o.edge x.val y.val
  have lt {i j} (h : E i j) : i < j := by
    obtain ⟨x,y,rfl,rfl,e⟩ := h
    exact a.prior _ (mem x) _ (mem y) e
  have uniq {i j k} (hi : E i k) (hj : E j k) : i = j := by
    obtain ⟨x,z,rfl,rfl,e⟩ := hi
    obtain ⟨y,w,rfl,eq,g⟩ := hj
    obtain rfl := inj eq
    exact congrArg a.pos (o.parent_unique e g)
  let p (j : ℕ) := if h : ∃ i, E i j then h.choose else j
  have pp (j) : p j ≤ j := by
    unfold p
    split
    · exact (lt (Exists.choose_spec ‹∃ i, E i j›)).le
    · exact le_rfl
  let P : Parents := ⟨p,pp⟩
  have child (i j : ℕ) : P.child i j ↔ E i j := by
    change (i < j ∧ p j = i) ↔ _
    unfold p
    split
    · rename_i h
      constructor
      · rintro ⟨_,rfl⟩
        exact h.choose_spec
      · exact fun h' => ⟨lt h',uniq h.choose_spec h'⟩
    · rename_i h
      exact ⟨fun k => (k.1.ne k.2.symm).elim,fun e => (h ⟨i,e⟩).elim⟩
  have edge (x y : S) : P.child (q x) (q y) ↔ o.edge x.val y.val := by
    rw [child]
    constructor
    · rintro ⟨u,v,ex,ey,h⟩
      obtain rfl := inj ex
      obtain rfl := inj ey
      exact h
    · exact fun h => ⟨x,y,rfl,rfl,h⟩
  have adj (x y : S) :
      (T.induce S).Adj x y ↔ P.child (q x) (q y) ∨ P.child (q y) (q x) := by
    rw [edge,edge]
    exact ⟨o.split_edge,fun h => h.elim (fun e => e.1) fun e => e.1.symm⟩
  let L : Listing (T.induce S) := ⟨P,q,inj,bound,adj⟩
  refine ⟨L,le_trans (card_le_card ?_) (card_image_le (f := a.pos) (s := B))⟩
  intro j hj
  obtain ⟨_,h⟩ := P.mem_late.mp hj
  obtain ⟨x,y,ex,ey,e⟩ := (child (P.prev j) j).mp ⟨by omega,rfl⟩
  refine mem_image.mpr ⟨y.val,?_,ey⟩
  by_contra hy
  have near : q y ≤ q x + b := a.short _ (mem x) _ (mem y) e hy
  omega

theorem tree_steps [DecidableRel T.Adj] (ht : T.IsTree)
    (S : Set V) [Fintype S] (hb : 0 < b) :
    ∃ L : Listing (T.induce S),
      (L.order.late (Fintype.card S) b).card*b ≤ T.maxDegree*Fintype.card S := by
  obtain ⟨o⟩ := tree_numbering _ ht
  obtain ⟨B,cost,⟨a⟩⟩ := o.few_long S.toFinset hb
  obtain ⟨L,hL⟩ := listing_of_numbering S o a
  exact ⟨L,(Nat.mul_le_mul_right b hL).trans (by simpa using cost)⟩

end TreePacking743

/- The sequential forest embedding. At a non-root use an unused
neighbor of the parent's image. The fallback makes this a total process. -/

namespace TreePacking743
open SimpleGraph Finset
open scoped Classical

structure Row (n : ℕ) where
  G : SimpleGraph (Fin n)
  U : Finset (Fin n)
  P : Parents
  start : Fin n

namespace Row
variable {n : ℕ} (X : Row n) {i j m : ℕ} {w z : History (Fin n)}

noncomputable def N (v : Fin n) := X.G.neighborFinset v

@[simp] theorem mem_N {u v : Fin n} : u ∈ X.N v ↔ X.G.Adj v u := by
  simp [N]

def avail (i : ℕ) (w : History (Fin n)) := X.U \ (range i).image w

@[simp] theorem mem_avail {v : Fin n} : v ∈ X.avail i w ↔ v ∈ X.U ∧ ∀ j < i, w j ≠ v := by
  simp [avail]

@[simp] theorem avail_zero (w : History (Fin n)) : X.avail 0 w = X.U := by
  simp [avail]

theorem avail_succ (w : History (Fin n)) (i : ℕ) :
    X.avail (i+1) w = (X.avail i w).erase (w i) := by
  ext x
  simp only [mem_avail, mem_erase]
  refine ⟨fun h => ⟨(h.2 i (by omega)).symm,h.1,fun j hj => h.2 j (by omega)⟩,?_⟩
  rintro ⟨ne,hu,g⟩
  exact ⟨hu,fun j hj => (Nat.lt_succ_iff.mp hj).eq_or_lt.elim
    (fun e => e.symm ▸ ne.symm) (g j)⟩

theorem past_avail (i : ℕ) : Known i (X.avail i) := by
  intro w z eq
  ext x
  simp only [mem_avail]
  exact and_congr Iff.rfl (forall_congr' fun k => forall_congr' fun hk => by rw [eq k hk])

theorem mono (h : j ≤ i) (w : History (Fin n)) : X.avail i w ⊆ X.avail j w := by
  intro x hx
  obtain ⟨mem,used_ne⟩ := X.mem_avail.mp hx
  exact X.mem_avail.mpr ⟨mem,fun t ht => used_ne t (by omega)⟩

theorem used_ne (h : j < i) (w : History (Fin n)) : w j ∉ X.avail i w :=
  fun he => (X.mem_avail.mp he).2 j h rfl

noncomputable def pool (i : ℕ) (w : History (Fin n)) :=
  if X.P.prev i = i then X.avail i w else X.avail i w ∩ X.N (w (X.P.prev i))

@[simp] theorem root (h : X.P.prev i = i) (w : History (Fin n)) :
    X.pool i w = X.avail i w := if_pos h

theorem branch (h : X.P.prev i < i) (w : History (Fin n)) :
    X.pool i w = X.avail i w ∩ X.N (w (X.P.prev i)) := if_neg h.ne

theorem pool_sub (i : ℕ) (w : History (Fin n)) : X.pool i w ⊆ X.avail i w := by
  unfold pool
  split
  · exact Subset.refl _
  · exact inter_subset_left

theorem past_pool (i : ℕ) : Known i (X.pool i) := by
  intro w z eq
  rcases (X.P.le i).eq_or_lt with h|h
  · rw [X.root h,X.root h,X.past_avail i w z eq]
  · rw [X.branch h,X.branch h,X.past_avail i w z eq,eq _ h]

noncomputable def process : Kernel (Fin n) where
  law i w := if ne : (X.pool i w).Nonempty then Law.uniform _ ne else Law.point X.start
  past i w z e := by dsimp only; rw [X.past_pool i w z e]

theorem uniform (h : (X.pool i w).Nonempty) :
    X.process.law i w = Law.uniform _ h := dif_pos h

noncomputable def path (m : ℕ) := X.process.run (fun _ => X.start) m

def Valid (m : ℕ) (w : History (Fin n)) : Prop := ∀ i < m, w i ∈ X.pool i w

variable {X}

theorem Valid.prior (h : X.Valid m w) (le : i ≤ m) : X.Valid i w :=
  fun j hj => h j (lt_of_lt_of_le hj le)

theorem Valid.mem (h : X.Valid m w) (lt : i < m) : w i ∈ X.avail i w :=
  X.pool_sub i w (h i lt)

theorem Valid.step (h : X.Valid i w) (go : w i ∈ X.pool i w) : X.Valid (i+1) w :=
  fun j hj => (Nat.lt_succ_iff.mp hj).eq_or_lt.elim (fun he => he.symm ▸ go) (h j)

theorem Valid.card (h : X.Valid i w) : (X.avail i w).card + i = X.U.card := by
  induction i with
  | zero => simp
  | succ i ih =>
    have prior := ih (h.prior (Nat.le_succ i))
    rw [avail_succ]
    have := card_erase_add_one (h.mem (Nat.lt_succ_self i))
    omega

theorem Valid.inj (h : X.Valid m w) : Set.InjOn w (Set.Iio m) := by
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt|e|gt
  · exact ((X.mem_avail.mp (h.mem hj)).2 _ lt eq).elim
  · exact e
  · exact ((X.mem_avail.mp (h.mem hi)).2 _ gt eq.symm).elim

end Row
end TreePacking743

/- A deterministic bound for accumulated errors in both sequential processes. -/

namespace TreePacking743
open Finset Real

noncomputable def curve (n a C : ℝ) (i : ℕ) := a * (1 + C/n)^i

namespace curve
variable {n a C : ℝ} {i j : ℕ}

@[simp] theorem zero : curve n a C 0 = a := by simp [curve]

theorem succ (i : ℕ) :
    curve n a C (i+1) = curve n a C i + C * curve n a C i / n := by
  unfold curve
  rw [pow_succ]
  ring

theorem sum (i : ℕ) :
    a + (∑ j ∈ range i, C * curve n a C j / n) = curve n a C i := by
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ,← add_assoc,ih,succ]

theorem nonneg (hn : 0 < n) (ha : 0 ≤ a) (hc : 0 ≤ C) : 0 ≤ curve n a C i := by
  unfold curve; positivity

theorem mono (hn : 0 < n) (ha : 0 ≤ a) (hc : 0 ≤ C) (h : i ≤ j) :
    curve n a C i ≤ curve n a C j :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (div_nonneg hc hn.le)) h) ha

theorem start (hn : 0 < n) (ha : 0 ≤ a) (hc : 0 ≤ C) : a ≤ curve n a C i := by
  simpa using mono hn ha hc (Nat.zero_le i)

theorem bound (hn : 0 < n) (ha : 0 ≤ a) (hc : 0 ≤ C) (hi : (i:ℝ) ≤ n) :
    curve n a C i ≤ a * exp C := by
  apply mul_le_mul_of_nonneg_left _ ha
  have low : 0 ≤ C/n := div_nonneg hc hn.le
  apply le_trans (pow_le_pow_left₀ (by positivity : 0 ≤ 1+C/n)
    (by simpa [add_comm] using add_one_le_exp (C/n) : 1+C/n ≤ exp (C/n)) i)
  rw [← exp_nat_mul,exp_le_exp,← mul_div_assoc,div_le_iff₀ hn,mul_comm _ n]
  exact mul_le_mul_of_nonneg_right hi hc

end curve
end TreePacking743

/- The diet condition measures degrees and codegrees into the unused labels.
Together with a reserve of labels it gives a uniform lower bound for each pool. -/

namespace TreePacking743
open SimpleGraph Finset
open scoped Classical

variable {n : ℕ}

structure Diet (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (p t : ℝ) : Prop where
  one : ∀ v, |((U ∩ G.neighborFinset v).card:ℝ) - p*U.card| ≤ t
  two : ∀ v u, v ≠ u →
    |((U ∩ (G.neighborFinset v ∩ G.neighborFinset u)).card:ℝ) - p^2*U.card| ≤ t

namespace Diet
variable {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {p t s : ℝ}

theorem relax (d : Diet G U p t) (le : t ≤ s) : Diet G U p s :=
  ⟨fun v => (d.one v).trans le,fun v u ne => (d.two v u ne).trans le⟩

end Diet

namespace Row
variable {X : Row n} {i j m : ℕ} {w : History (Fin n)} {p K t : ℝ}

structure Stable (X : Row n) (p K t : ℝ) (i : ℕ) (w : History (Fin n)) : Prop where
  valid : X.Valid i w
  food : Diet X.G (X.avail i w) p t
  large : 0 < (n:ℝ)
  pos : 0 < p
  cap : p ≤ 1
  unit : 1 ≤ K
  room : (n:ℝ) ≤ K * (p*(X.avail i w).card - t)

namespace Stable
variable (h : X.Stable p K t i w)
include h

theorem kpos : 0 < K := lt_of_lt_of_le zero_lt_one h.unit

theorem err : 0 ≤ t := (abs_nonneg _).trans (h.food.one X.start)

theorem mass : (n:ℝ) ≤ K*(p*(X.avail i w).card) :=
  h.room.trans (mul_le_mul_of_nonneg_left (sub_le_self _ h.err) h.kpos.le)

theorem base : (n:ℝ) ≤ K*(X.avail i w).card :=
  h.mass.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) h.cap) h.kpos.le)

theorem adj (v : Fin n) : (n:ℝ) ≤ K*(X.avail i w ∩ X.N v).card := by
  apply h.room.trans
  apply mul_le_mul_of_nonneg_left _ h.kpos.le
  have food : |((X.avail i w ∩ X.N v).card:ℝ) - p*(X.avail i w).card| ≤ t := h.food.one v
  linarith only [(abs_le.mp food).1]

theorem count : (n:ℝ) ≤ K*(X.pool i w).card := by
  rcases (X.P.le i).eq_or_lt with e|lt
  · rw [X.root e]; exact h.base
  · rw [X.branch lt]; exact h.adj _

theorem nonempty : (X.pool i w).Nonempty := by
  by_contra bad
  have := h.count
  rw [not_nonempty_iff_eq_empty.mp bad,card_empty,Nat.cast_zero,mul_zero] at this
  exact h.large.not_ge this

theorem uniform : X.process.law i w = Law.uniform (X.pool i w) h.nonempty :=
  X.uniform h.nonempty

theorem step (follow : w i ∈ (X.process.law i w).supp) : X.Valid (i+1) w := by
  rw [h.uniform] at follow
  exact h.valid.step follow

theorem hit {T : Finset (Fin n)} {q : ℝ}
    (test : |((X.avail i w ∩ T).card:ℝ) - q*(X.avail i w).card| ≤ t) :
    |share (X.avail i w) T - q| ≤ K*t/n := share.close h.large h.kpos h.base test

theorem neighbor (x : Fin n) (ne : X.P.prev i < i → w (X.P.prev i) ≠ x) :
    |share (X.pool i w) (X.N x) - p| ≤ K*(t+t)/n := by
  apply share.close h.large h.kpos h.count
  rcases (X.P.le i).eq_or_lt with e|lt
  · rw [X.root e]
    exact (h.food.one x).trans (le_add_of_nonneg_right h.err)
  · rw [X.branch lt,inter_assoc]
    apply unit_combine h.pos.le h.cap (r := p * (X.avail i w).card)
    · rw [← mul_assoc,← pow_two]
      exact h.food.two _ _ (ne lt)
    · exact h.food.one _

theorem unused {x : Fin n} (hx : x ∈ X.avail i w) :
    |share (X.pool i w) (X.N x) - p| ≤ K*(t+t)/n :=
  h.neighbor x fun lt => (X.mem_avail.mp hx).2 _ lt

theorem reciprocal : 1 / ((X.pool i w).card:ℝ) ≤ K / n := by
  have hp : 0 < ((X.pool i w).card:ℝ) := by exact_mod_cast card_pos.mpr h.nonempty
  rw [div_le_div_iff₀ hp h.large,one_mul]
  exact h.count

end Stable
end Row
end TreePacking743

/- A look ahead at a child's neighborhood. Averaging over the parent
makes the prediction close to the overall proportion, even when the parent
itself is restricted by an earlier choice. -/

namespace TreePacking743.Row
open Finset
open scoped Classical
variable {n : ℕ} (X : Row n) {i : ℕ} {w : History (Fin n)} {p K t q : ℝ}

noncomputable def observe (T : Finset (Fin n)) (i : ℕ) (w : History (Fin n)) := flag (w i ∈ T)

noncomputable def predict (T : Finset (Fin n)) (i : ℕ) (w : History (Fin n)) :=
  share (X.avail i w ∩ X.N (w i)) T

theorem obs_known (T : Finset (Fin n)) (i : ℕ) : Known (i+1) (observe T i) :=
  fun a b eq => by unfold observe; rw [eq i (Nat.lt_succ_self i)]

theorem pred_known (T : Finset (Fin n)) (i : ℕ) : Known (i+1) (X.predict T i) :=
  fun a b eq => by
    unfold predict
    rw [eq i (Nat.lt_succ_self i),X.past_avail i a b (eq.mono (by omega))]

theorem prediction (T : Finset (Fin n)) (i : ℕ) (w : History (Fin n)) :
    X.process.step i (X.predict T i) w =
      (X.process.law i w).avg (fun x => share (X.avail i w ∩ X.N x) T) := by
  simp only [Kernel.step,predict,Function.update_self,fun x => X.past_avail i _ _ (Agree.update w i x)]

theorem intersect_sum (A T : Finset (Fin n)) (x : Fin n) :
    ((A ∩ X.N x ∩ T).card:ℝ) = ∑ z ∈ A ∩ T, flag (x ∈ X.N z) := by
  rw [flag_sum]
  congr 2
  ext z
  simp only [mem_inter,mem_filter,mem_N]
  rw [SimpleGraph.adj_comm (u := z)]
  tauto

variable {X}
namespace Stable
variable (h : X.Stable p K t i w)
include h

theorem observation (T : Finset (Fin n)) :
    X.process.step i (observe T i) w = share (X.pool i w) T := by
  simp only [Kernel.step,observe,Function.update_self,h.uniform]
  exact share.hit h.nonempty T

theorem total (T : Finset (Fin n)) :
    |(X.process.law i w).avg (fun x => ((X.avail i w ∩ X.N x ∩ T).card:ℝ))
      - p*(X.avail i w ∩ T).card| ≤ K*(t+t) := by
  let A := X.avail i w ∩ T
  have point (x) (hx : x ∈ A) :
      |(X.process.law i w).pr (· ∈ X.N x) - p| ≤ K*(t+t)/n := by
    rw [h.uniform,share.hit h.nonempty]
    exact h.unused (mem_inter.mp hx).1
  simp only [X.intersect_sum]
  rw [Law.sum _ _ (fun z x => flag (x ∈ X.N z))]
  change |(∑ z ∈ A, (X.process.law i w).pr (· ∈ X.N z)) - p*A.card| ≤ _
  rw [mul_comm p,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum point).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have size : (A.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ A).trans (Fintype.card_fin n).le
  have hk := h.kpos
  have ht := h.err
  exact (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ K*(t+t)/n)).trans
    (mul_div_cancel₀ _ h.large.ne').le

theorem mix (T : Finset (Fin n))
    (test : |((X.avail i w ∩ T).card:ℝ) - q*(X.avail i w).card| ≤ t) :
    |X.process.step i (X.predict T i) w - q| ≤ (4*K^2)*t/n := by
  let A := X.avail i w
  let μ := X.process.law i w
  let Y (x : Fin n) := share (A ∩ X.N x) T
  let u : ℝ := p*A.card
  let Z (x : Fin n) : ℝ := (A ∩ X.N x ∩ T).card
  have first : |μ.avg Y * u - μ.avg Z| ≤ t := by
    rw [← μ.shift,← μ.sub]
    apply μ.abs_bound
    intro x _
    change |share (A ∩ X.N x) T * u - ((A ∩ X.N x ∩ T).card:ℝ)| ≤ _
    rw [← share.scale,← mul_sub,abs_mul,abs_of_nonneg (share.bounds _ _).1,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (share.bounds _ _).2).trans (h.food.one x)
  have second : |μ.avg Z - p*(A ∩ T).card| ≤ K*(t+t) := h.total T
  have third : |p*(A ∩ T).card - q*u| ≤ t := by
    change |p*(A ∩ T).card - q*(p*A.card)| ≤ t
    rw [mul_left_comm q,← mul_sub,abs_mul,abs_of_nonneg h.pos.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.cap).trans test
  have combined : |μ.avg Y - q| * u ≤ 4*K*t := by
    have upos : 0 ≤ u := mul_nonneg h.pos.le (by positivity)
    rw [← abs_of_nonneg upos,← abs_mul,sub_mul]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp first,abs_le.mp second,abs_le.mp third,
      mul_le_mul_of_nonneg_right h.unit h.err]
  rw [X.prediction,show (4*K^2)*t = K*(4*K*t) by ring]
  exact unscale_error h.large h.kpos h.mass combined

end Stable
end TreePacking743.Row

/- Counting actual removals and distributing the noise of a prediction
over its children in the tested prefix. -/

namespace TreePacking743
open Finset
open scoped Classical

namespace Kernel
variable {V : Type} (K : Kernel V)

noncomputable def scaled (W : ℕ → ℝ) (X : ℕ → History V → ℝ) (i : ℕ) (w : History V) :=
  W i * X i w

theorem scaled_err (W : ℕ → ℝ) (X : ℕ → History V → ℝ) (l : ℕ) (w : History V) :
    K.err (scaled W X) l w = ∑ i ∈ range l, W i * K.noise i (X i) w := by
  simp only [err,noise,scaled,step,Law.scale,mul_sub]

theorem scaled_bounded {W : ℕ → ℝ} {X : ℕ → History V → ℝ} {m : ℕ}
    (w : History V) (hw : ∀ i < m, 0 ≤ W i)
    (known : ∀ i < m, Known (i+1) (X i))
    (rangeX : ∀ i < m, ∀ z, 0 ≤ X i z ∧ X i z ≤ 1) :
    K.Bounded (scaled W X) W W m := by
  refine K.bounded_of_range ?_ ?_ w
  · intro i hi a b eq
    unfold scaled
    rw [known i hi a b eq]
  · intro i hi z
    exact ⟨mul_nonneg (hw i hi) (rangeX i hi z).1,
      mul_le_of_le_one_right (hw i hi) (rangeX i hi z).2⟩

end Kernel

namespace Parents

theorem collect (P : Parents) (l : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range l, ((P.kids l i).card:ℝ)*f i) =
      ∑ j ∈ range l, if P.prev j < j then f (P.prev j) else 0 := by
  have turn (i : ℕ) : ((P.kids l i).card:ℝ)*f i =
      ∑ j ∈ range l, if P.child i j then f i else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,kids]
  simp only [turn]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have mem : P.prev j ∈ range l :=
    mem_range.mpr ((P.le j).trans_lt (mem_range.mp hj))
  rw [sum_eq_single_of_mem _ mem]
  · simp [child]
  · intro i _ ne
    simp [child,ne.symm]

end Parents

namespace Row
variable {n i l : ℕ} {X : Row n} {w : History (Fin n)}

theorem Valid.tally (h : X.Valid l w) (T : Finset (Fin n)) :
    ((X.avail l w ∩ T).card:ℝ) + ∑ i ∈ range l, observe T i w = (X.U ∩ T).card := by
  induction l with
  | zero => simp
  | succ l ih =>
    have prior := ih (h.prior (Nat.le_succ l))
    rw [avail_succ,sum_range_succ]
    by_cases e : w l ∈ T
    · have eq : (X.avail l w).erase (w l) ∩ T = (X.avail l w ∩ T).erase (w l) := by
        ext x; simp [and_assoc]
      have lost : (((X.avail l w ∩ T).erase (w l)).card:ℝ) + 1 = (X.avail l w ∩ T).card := by
        exact_mod_cast card_erase_add_one (mem_inter.mpr ⟨h.mem (Nat.lt_succ_self l),e⟩)
      rw [eq,observe,flag_true e]
      linarith only [lost,prior]
    · have eq : (X.avail l w).erase (w l) ∩ T = X.avail l w ∩ T := by
        ext x
        rw [mem_inter,mem_inter,mem_erase]
        exact ⟨fun hx => ⟨hx.1.2,hx.2⟩,fun hx => ⟨⟨ne_of_mem_of_not_mem hx.2 e,hx.1⟩,hx.2⟩⟩
      rw [eq,observe,flag_false e,add_zero]
      exact prior

noncomputable def forecast (X : Row n) (T : Finset (Fin n)) (l : ℕ) :=
  Kernel.scaled (fun i => ((X.P.kids l i).card:ℝ)) (X.predict T)

noncomputable def drift (X : Row n) (T : Finset (Fin n)) (i : ℕ) (w : History (Fin n)) :=
  X.process.step i (observe T i) w - if X.P.prev i < i then
    X.process.noise (X.P.prev i) (X.predict T (X.P.prev i)) w else 0

theorem decomposition (X : Row n) (T : Finset (Fin n)) (l : ℕ) (w : History (Fin n)) (q : ℝ) :
    (∑ i ∈ range l, observe T i w) - q*l =
      X.process.err (observe T) l w + X.process.err (X.forecast T l) l w +
        ∑ i ∈ range l, (X.drift T i w - q) := by
  rw [forecast,Kernel.scaled_err,X.P.collect l
    (fun i => X.process.noise i (X.predict T i) w)]
  unfold drift Kernel.err Kernel.noise
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  ring

end Row
end TreePacking743

/- The expected hit, after removing parental noise, has small error.
Edges with a large gap between the two endpoints cost at most one extra unit. -/

namespace TreePacking743.Row
open Finset
open scoped Classical
variable {n i j b l m : ℕ} {X : Row n} {w : History (Fin n)} {p K t q : ℝ}

theorem Valid.gap (h : X.Valid i w) (le : j ≤ i) (B : Finset (Fin n)) :
    ((X.avail j w ∩ B).card:ℝ) - (X.avail i w ∩ B).card ≤ (i:ℝ) - j := by
  have ss : (X.avail j w ∩ B) \ (X.avail i w ∩ B) ⊆ X.avail j w \ X.avail i w := by
    intro x hx
    simp only [mem_sdiff,mem_inter] at hx ⊢
    exact ⟨hx.1.1,fun h => hx.2 ⟨h,hx.1.2⟩⟩
  have e := card_le_card ss
  rw [card_sdiff_of_subset (inter_subset_inter (X.mono le w) (Subset.refl B)),
    card_sdiff_of_subset (X.mono le w)] at e
  have a := card_le_card (X.mono le w)
  have b' := card_le_card (inter_subset_inter (X.mono le w) (Subset.refl B))
  have eq : (X.avail j w ∩ B).card + j ≤ (X.avail i w ∩ B).card + i := by
    have := h.card
    have := (h.prior le).card
    omega
  have e' : ((X.avail j w ∩ B).card:ℝ) + j ≤ (X.avail i w ∩ B).card + (i:ℝ) := by
    exact_mod_cast eq
  linarith only [e']

theorem Stable.short (h : X.Stable p K t i w) (lt : X.P.prev i < i)
    (small : (b:ℝ) ≤ t) (T : Finset (Fin n)) :
    |X.process.step i (observe T i) w - X.predict T (X.P.prev i) w| ≤
      K*(t+t)/n + flag (X.P.prev i + b < i) := by
  rw [h.observation,X.branch lt,predict]
  by_cases late : X.P.prev i + b < i
  · rw [flag_true late]
    have bound (A B : Finset (Fin n)) : |share A T - share B T| ≤ 1 := by
      have a := share.bounds A T
      have b' := share.bounds B T
      rw [abs_le]; constructor <;> linarith only [a,b']
    have hk := h.kpos
    have ht := h.err
    exact (bound _ _).trans (le_add_of_nonneg_left (by positivity))
  · rw [flag_false late,add_zero]
    apply share.drift h.large h.kpos (h.adj _) (inter_subset_inter
      (X.mono lt.le w) (Subset.refl _))
    refine (h.valid.gap lt.le _).trans (le_trans ?_ small)
    rw [sub_le_iff_le_add]
    exact_mod_cast (show i ≤ b + X.P.prev i by omega)

theorem estimate {f : ℕ → ℝ} (T : Finset (Fin n)) (mon : Monotone f)
    (small : (b:ℝ) ≤ f i)
    (h : ∀ j ≤ i, X.Stable p K (f j) j w)
    (test : ∀ j ≤ i, |((X.avail j w ∩ T).card:ℝ) - q*(X.avail j w).card| ≤ f j) :
    |X.drift T i w - q| ≤ (6*K^2)*f i/n + flag (X.P.prev i + b < i) := by
  have now := h i le_rfl
  have hk := now.kpos
  have ht := now.err
  have up : K*f i/n ≤ K^2*f i/n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ ht
    nlinarith only [now.unit]
  rw [drift]
  rcases (X.P.le i).eq_or_lt with e|lt
  · rw [if_neg e.not_lt,sub_zero,now.observation,X.root e]
    apply (now.hit (test i le_rfl)).trans
    apply le_add_of_le_of_nonneg _ (flag_nonneg _)
    exact up.trans (by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg K]) ht)
  · have s := now.short lt small T
    have mix := (h _ lt.le).mix T (test _ lt.le)
    have e : 4*K^2*f (X.P.prev i)/n ≤ 4*K^2*f i/n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mon lt.le) (by positivity))
        (by positivity)
    rw [if_pos lt, Kernel.noise]
    rw [show X.process.step i (observe T i) w -
      (X.predict T (X.P.prev i) w - X.process.step (X.P.prev i) (X.predict T (X.P.prev i)) w) - q =
      (X.process.step i (observe T i) w - X.predict T (X.P.prev i) w) +
      (X.process.step (X.P.prev i) (X.predict T (X.P.prev i)) w - q) by ring]
    exact (abs_add_le _ _).trans ((add_le_add s (mix.trans e)).trans (by
      simp only [div_eq_mul_inv] at up ⊢
      linarith only [up]))

end TreePacking743.Row

/- The deterministic part of the diet argument. Two noise bounds and
few long edges suffice for any fixed test. -/

namespace TreePacking743.Row
open Finset Real
open scoped Classical

variable {n m b l : ℕ} {X : Row n} {w : History (Fin n)} {p K ξ ε D q : ℝ}

noncomputable def tolerance (n : ℕ) (ξ ε K : ℝ) :=
  curve n (ξ*n + 3*(ε*n)) (6*K^2)

noncomputable def ceiling (ξ ε K : ℝ) := (ξ + 3*ε)*exp (6*K^2)

structure Setup (X : Row n) (m b : ℕ) (p K ξ ε D : ℝ) : Prop where
  budget : Budget n ε 1 D
  unit : 1 ≤ K
  pos : 0 < p
  cap : p ≤ 1
  err : 0 ≤ ξ
  length : m ≤ n
  slack : (n:ℝ) ≤ K*(p*((X.U.card:ℝ)-m) - ceiling ξ ε K*n)
  jump : (b:ℝ) ≤ ε*n
  late : ((X.P.late m b).card:ℝ) ≤ ε*n
  kids : ∀ i < m, ((X.P.kids m i).card:ℝ) ≤ D

def Quiet (X : Row n) (ε : ℝ) (l : ℕ) (T : Finset (Fin n)) (w : History (Fin n)) : Prop :=
  |X.process.err (observe T) l w| ≤ ε*n ∧ |X.process.err (X.forecast T l) l w| ≤ ε*n

namespace Setup
variable (s : X.Setup m b p K ξ ε D)
include s

theorem large : 0 < (n:ℝ) := lt_trans zero_lt_one s.budget.large

theorem initial : 0 ≤ ξ*n + 3*(ε*n) := by
  have := s.err
  have := s.budget.pos
  positivity

theorem mono : Monotone (tolerance n ξ ε K) :=
  fun _ _ le => curve.mono s.large s.initial (by positivity) le

theorem early (i : ℕ) : (b:ℝ) ≤ tolerance n ξ ε K i := by
  apply s.jump.trans
  apply le_trans _ (curve.start s.large s.initial (by positivity : 0 ≤ 6*K^2) (i := i))
  have he := s.budget.pos
  have hx := s.err
  linarith only [mul_nonneg hx s.large.le,mul_nonneg he.le s.large.le]

theorem tol (le : l ≤ m) : tolerance n ξ ε K l ≤ ceiling ξ ε K*n := by
  apply (curve.bound s.large s.initial (by positivity : 0 ≤ 6*K^2)
    (by exact_mod_cast le.trans s.length : (l:ℝ) ≤ n)).trans
  unfold ceiling
  exact le_of_eq (by ring)

theorem stable (le : l ≤ m) (v : X.Valid l w)
    (d : Diet X.G (X.avail l w) p (tolerance n ξ ε K l)) :
    X.Stable p K (tolerance n ξ ε K l) l w := by
  refine ⟨v,d,s.large,s.pos,s.cap,s.unit,s.slack.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans s.unit)
  apply sub_le_sub _ (s.tol le)
  apply mul_le_mul_of_nonneg_left _ s.pos.le
  rw [sub_le_iff_le_add]
  exact_mod_cast (show X.U.card ≤ (X.avail l w).card + m by have := v.card; omega)

theorem price (le : l ≤ m) :
    ∑ i ∈ range l, flag (X.P.prev i + b < i) ≤ ε*n := by
  rw [flag_sum]
  apply le_trans _ s.late
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨h,e⟩ := mem_filter.mp hi
  exact X.P.mem_late.mpr ⟨(mem_range.mp h).trans_le le,e⟩

theorem test (le : l ≤ m) (v : X.Valid l w)
    (prior : ∀ j < l, X.Stable p K (tolerance n ξ ε K j) j w)
    (T : Finset (Fin n)) (base : |((X.U ∩ T).card:ℝ) - q*X.U.card| ≤ ξ*n)
    (checked : ∀ j < l, |((X.avail j w ∩ T).card:ℝ) - q*(X.avail j w).card| ≤
      tolerance n ξ ε K j) (ok : X.Quiet ε l T w) :
    |((X.avail l w ∩ T).card:ℝ) - q*(X.avail l w).card| ≤ tolerance n ξ ε K l := by
  let F := tolerance n ξ ε K
  have cost : |∑ i ∈ range l, (X.drift T i w - q)| ≤
      (∑ i ∈ range l, 6*K^2*F i/n) + ε*n := by
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (add_le_add le_rfl (s.price le))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    exact estimate T s.mono (s.early i)
      (fun j hj => prior j (hj.trans_lt (mem_range.mp hi)))
      (fun j hj => checked j (hj.trans_lt (mem_range.mp hi)))
  have sum : ξ*n + 3*(ε*n) + (∑ i ∈ range l, 6*K^2*F i/n) = F l := curve.sum l
  have size : ((X.avail l w).card:ℝ) + l = X.U.card := by exact_mod_cast v.card
  have eq := congrArg (q * ·) size
  change |((X.avail l w ∩ T).card:ℝ) - q*(X.avail l w).card| ≤ F l
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp base, v.tally T, decomposition X T l w q, eq,
    abs_le.mp ok.1,abs_le.mp ok.2,abs_le.mp cost,sum]

end Setup
end TreePacking743.Row

/- Simultaneous control of all prefixes and degree and codegree tests. -/

namespace TreePacking743.Row
open Finset Real
open scoped Classical

variable {n m b l : ℕ} {X : Row n} {w : History (Fin n)} {p K ξ ε D : ℝ}

def Calm (X : Row n) (ε : ℝ) (m : ℕ) (w : History (Fin n)) : Prop :=
  ∀ l ≤ m, (∀ u, X.Quiet ε l (X.N u) w) ∧
    (∀ u v, X.Quiet ε l (X.N u ∩ X.N v) w)

namespace Setup
variable (s : X.Setup m b p K ξ ε D)
include s

theorem quiet (le : l ≤ m) (T : Finset (Fin n)) :
    (X.path m).Likely (2/n^40 + 2/n^40) (X.Quiet ε l T) := by
  let z := fun _ : ℕ => X.start
  have a : X.process.Bounded (observe T) (fun _ => 1) (fun _ => 1) l :=
    X.process.bounded_of_range (fun i _ => obs_known T i)
      (fun _ _ _ => ⟨flag_nonneg _,flag_le_one _⟩) z
  let W (i) : ℝ := (X.P.kids l i).card
  have h : X.process.Bounded (X.forecast T l) W W l := X.process.scaled_bounded z
    (fun i _ => Nat.cast_nonneg _) (fun i _ => X.pred_known T i) (fun _ _ _ => share.bounds _ _)
  have hw (i) (hi : i < l) : W i ≤ D :=
    le_trans (Nat.cast_le.mpr (card_le_card (X.P.kids_mono le i))) (s.kids i (hi.trans_le le))
  have total : ∑ i ∈ range l, W i ≤ 1*(n:ℝ) := by
    rw [one_mul]
    unfold W
    exact_mod_cast (X.P.kids_total l).trans (le.trans s.length)
  have cnt : (∑ _i ∈ range l, (1:ℝ)) ≤ 1*n := by
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,one_mul]
    exact_mod_cast le.trans s.length
  exact (a.likely z le s.budget (fun _ _ => s.budget.unit) cnt).and
    (h.likely z le s.budget hw total)

theorem calm : (X.path m).Likely (1/(n:ℝ)^25) (X.Calm ε m) := by
  let ρ := 2/(n:ℝ)^40 + 2/n^40
  have per (l : ℕ) (le : l ≤ m) :
      (X.path m).Likely (n*ρ + n*(n*ρ))
        (fun w => (∀ u, X.Quiet ε l (X.N u) w) ∧
          ∀ u v, X.Quiet ε l (X.N u ∩ X.N v) w) := by
    have a := Law.likely_finite (fun u => X.Quiet ε l (X.N u)) (fun _ => s.quiet le _)
    have c := Law.likely_finite (fun u w => ∀ v, X.Quiet ε l (X.N u ∩ X.N v) w)
      (fun u => Law.likely_finite _ (fun v => s.quiet le (X.N u ∩ X.N v)))
    simpa only [Fintype.card_fin,ρ] using a.and c
  have all := Law.likely_all (range (m+1)) _ (fun l hl => per l (Nat.lt_succ_iff.mp (mem_range.mp hl)))
  apply all.weaken _ (fun w _ h l le => h l (mem_range.mpr (by omega)))
  rw [card_range,Nat.cast_add,Nat.cast_one]
  have hn := s.large
  have h2 : (2:ℝ) ≤ n := by
    have e : 1 < n := by exact_mod_cast s.budget.large
    exact_mod_cast (show 2 ≤ n by omega)
  have hm : (m:ℝ)+1 ≤ 2*n := by have f : (m:ℝ) ≤ n := by exact_mod_cast s.length
                                linarith only [f,h2]
  apply (mul_le_mul_of_nonneg_right hm (by unfold ρ; positivity :
    0 ≤ (n:ℝ)*ρ + n*(n*ρ))).trans
  dsimp [ρ]
  field_simp
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 12
  have u := mul_le_mul_of_nonneg_right h3 hn.le
  linarith only [u,h2]

end Setup
end TreePacking743.Row

/- Induction maintains all the degree and codegree tests and prevents
fallbacks. The final law can also enforce additional high-probability tests. -/

namespace TreePacking743.Row
open Finset Real
open scoped Classical

variable {n m b l : ℕ} {X : Row n} {w : History (Fin n)} {p K ξ ε D t : ℝ}

structure Model (X : Row n) (m b : ℕ) (p K t : ℝ) (ν : Law (History (Fin n))) : Prop where
  precise : X.process.Approx m (t/n^5) ν
  stable : ∀ w ∈ ν.supp, ∀ i ≤ m, X.Stable p K t i w
  jump : (b:ℝ) ≤ t
  late : ((X.P.late m b).card:ℝ) ≤ t
  min : 1 ≤ t
  length : m ≤ n

namespace Setup
variable (s : X.Setup m b p K ξ ε D)
include s

theorem safe (d : Diet X.G X.U p (ξ*n)) (f : X.process.Follows m w)
    (h : X.Calm ε m w) (le : l ≤ m) : X.Stable p K (tolerance n ξ ε K l) l w := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    have prior (j) (hj : j < l) := ih j hj (hj.le.trans le)
    have valid : X.Valid l w := fun i hi =>
      (prior i hi).step (f i (hi.trans_le le)) i (Nat.lt_succ_self i)
    apply s.stable le valid
    constructor
    · intro x
      exact s.test le valid prior (X.N x) (d.one x)
        (fun j hj => (prior j hj).food.one x) ((h l le).1 x)
    · intro x y ne
      exact s.test le valid prior (X.N x ∩ X.N y) (d.two x y ne)
        (fun j hj => (prior j hj).food.two x y ne) ((h l le).2 x y)

theorem fixed (d : Diet X.G X.U p (ξ*n)) (f : X.process.Follows m w)
    (h : X.Calm ε m w) (le : l ≤ m) : X.Stable p K (ceiling ξ ε K*n) l w := by
  have u := s.safe d f h le
  refine ⟨u.valid,u.food.relax (s.tol le),s.large,s.pos,s.cap,s.unit,s.slack.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans s.unit)
  apply sub_le_sub _ le_rfl
  apply mul_le_mul_of_nonneg_left _ s.pos.le
  rw [sub_le_iff_le_add]
  exact_mod_cast (show X.U.card ≤ (X.avail l w).card + m by have := u.valid.card; omega)

theorem enough : ε*n ≤ ceiling ξ ε K*n := by
  apply le_trans _ (s.tol (Nat.zero_le m))
  rw [tolerance,curve.zero]
  linarith only [mul_nonneg s.err s.large.le,mul_nonneg s.budget.pos.le s.large.le]

theorem two : (2:ℝ) ≤ n := by
  have h : 1 < n := by exact_mod_cast s.budget.large
  exact_mod_cast (show 2 ≤ n by omega)

theorem model (d : Diet X.G X.U p (ξ*n)) (count : 1 ≤ ε*n)
    {A : History (Fin n) → Prop} (aux : (X.path m).Likely (1/(n:ℝ)^25) A) :
    ∃ ν, X.Model m b p K (ceiling ξ ε K*n) ν ∧ ∀ z ∈ ν.supp, A z := by
  have hi := s.two
  have hn := s.large
  have small : 1/(n:ℝ)^25 + 1/(n:ℝ)^25 < 1 := by
    rw [← add_div,div_lt_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hi 25]
  obtain ⟨ν,h,f⟩ := Kernel.restrict (s.calm.and aux) small
  have low := count.trans s.enough
  have cap : 2*(1/(n:ℝ)^25 + 1/(n:ℝ)^25) ≤ (ceiling ξ ε K*n)/n^5 := by
    apply le_trans _ (div_le_div_of_nonneg_right low (by positivity : (0:ℝ) ≤ n^5))
    rw [← add_div]
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hi 20]
  exact ⟨ν,⟨⟨h.follows,fun i lt g hg rangeG => (h.step i lt g hg rangeG).trans cap⟩,
    fun z hz _ le => s.fixed d (h.follows z hz) (f z hz).1 le,
    s.jump.trans s.enough,s.late.trans s.enough,low,s.length⟩,fun z hz => (f z hz).2⟩

end Setup
end TreePacking743.Row

/- Weighted tests against the neighborhoods of forbidden labels.
These weights may count the pruned leaves attached to each step. -/

namespace TreePacking743.Row
open Finset
open scoped Classical
variable {n m b : ℕ} {X : Row n} {p K ξ ε D t : ℝ}

def WeightTest (X : Row n) (m : ℕ) (ε : ℝ) (W : ℕ → ℝ) (w : History (Fin n)) : Prop :=
  ∀ y, |X.process.err (Kernel.scaled W (observe (X.N y))) m w| ≤ ε*n

theorem Setup.weights (s : X.Setup m b p K ξ ε D)
    {W : ℕ → ℝ} (hw : ∀ i < m, 0 ≤ W i) (hd : ∀ i < m, W i ≤ D)
    (sum : ∑ i ∈ range m, W i ≤ n) :
    (X.path m).Likely (1/(n:ℝ)^25) (X.WeightTest m ε W) := by
  let z := fun _ : ℕ => X.start
  have per (y : Fin n) : (X.path m).Likely (2/(n:ℝ)^40)
      (fun w => |X.process.err (Kernel.scaled W (observe (X.N y))) m w| ≤ ε*n) := by
    have a := X.process.scaled_bounded (X := observe (X.N y)) z hw
      (fun i _ => obs_known _ i) (fun _ _ _ => ⟨flag_nonneg _,flag_le_one _⟩)
    exact a.likely z le_rfl s.budget hd (by rwa [one_mul])
  apply (Law.likely_finite _ per).weaken _ (fun _ _ h => h)
  have hn := s.large
  rw [Fintype.card_fin]
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) s.two 14]

theorem weighted_bound {w : History (Fin n)} {W : ℕ → ℝ}
    (stable : ∀ i ≤ m, X.Stable p K t i w) (quiet : X.WeightTest m ε W w)
    (hw : ∀ i < m, 0 ≤ W i) (sum : ∑ i ∈ range m, W i ≤ n)
    (small : ε*n ≤ t) {y : Fin n} (out : y ∉ X.U) :
    (∑ i ∈ range m, W i * observe (X.N y) i w) ≤ p*(∑ i ∈ range m, W i) + 3*K*t := by
  let A := observe (X.N y)
  have safe := stable m le_rfl
  have point (i) (hi : i ∈ range m) :
      W i * X.process.step i (A i) w ≤ W i * (p + K*(t+t)/n) := by
    have ok := stable i (mem_range.mp hi).le
    have ne (lt : X.P.prev i < i) : w (X.P.prev i) ≠ y :=
      ne_of_mem_of_not_mem (X.mem_avail.mp (ok.valid.mem lt)).1 out
    apply mul_le_mul_of_nonneg_left _ (hw i (mem_range.mp hi))
    rw [show A i = observe (X.N y) i from rfl,ok.observation]
    linarith only [(abs_le.mp (ok.neighbor y ne)).2]
  have upper := sum_le_sum point
  rw [← sum_mul,mul_add] at upper
  have hk := safe.kpos
  have ht := safe.err
  have mean := mul_le_mul_of_nonneg_right sum (by positivity : 0 ≤ K*(t+t)/n)
  rw [mul_div_cancel₀ _ safe.large.ne'] at mean
  have e := (abs_le.mp (quiet y)).2.trans small
  rw [Kernel.scaled_err] at e
  simp only [Kernel.noise,mul_sub,sum_sub_distrib] at e
  unfold A at upper
  linarith only [upper,mean,e,mul_le_mul_of_nonneg_right safe.unit ht]

theorem Setup.weighted (s : X.Setup m b p K ξ ε D) (d : Diet X.G X.U p (ξ*n))
    (count : 1 ≤ ε*n) {W : ℕ → ℝ} (hw : ∀ i < m, 0 ≤ W i) (hd : ∀ i < m, W i ≤ D)
    (sum : ∑ i ∈ range m, W i ≤ n) :
    ∃ ν, X.Model m b p K (ceiling ξ ε K*n) ν ∧
      ∀ z ∈ ν.supp, ∀ y ∉ X.U,
        (∑ i ∈ range m, W i * observe (X.N y) i z) ≤
          p*(∑ i ∈ range m, W i) + 3*K*(ceiling ξ ε K*n) := by
  obtain ⟨ν,model,h⟩ := s.model d count (s.weights hw hd sum)
  exact ⟨ν,model,fun z hz _ hy => weighted_bound (model.stable z hz) (h z hz) hw sum s.enough hy⟩

end TreePacking743.Row

/- Probability comparisons localized to an event determined by prior choices. -/

namespace TreePacking743
open Finset
open scoped Classical

namespace Law
variable {Ω : Type} (μ : Law Ω) {E F : Ω → Prop}

theorem pr_congr (eq : ∀ x ∈ μ.supp, E x ↔ F x) : μ.pr E = μ.pr F :=
  μ.congr fun x hx => congrArg flag (propext (eq x hx))

theorem pr_and_left (E F : Ω → Prop) : μ.pr (fun x => E x ∧ F x) ≤ μ.pr E :=
  μ.pr_mono fun _ _ => And.left

theorem pr_and_right (E F : Ω → Prop) : μ.pr (fun x => E x ∧ F x) ≤ μ.pr F :=
  μ.pr_mono fun _ _ => And.right

@[simp] theorem pr_true : μ.pr (fun _ => True) = 1 := by simp [pr,μ.const]

theorem gap {A B C : Ω → Prop} (le : ∀ x ∈ μ.supp, B x → A x)
    (cov : ∀ x ∈ μ.supp, A x → ¬B x → C x) :
    |μ.pr A - μ.pr B| ≤ μ.pr C := by
  rw [abs_of_nonneg (sub_nonneg.mpr (μ.pr_mono le)),pr,pr,pr,← μ.sub]
  apply μ.mono
  intro x hx
  by_cases a : A x
  · by_cases b : B x
    · rw [flag_true a,flag_true b,sub_self]; exact flag_nonneg _
    · simp [a,b,cov x hx a b]
  · rw [flag_false a,flag_false (mt (le _ hx) a),sub_self]; exact flag_nonneg _

theorem localized {f : Ω → ℝ} {t : ℝ}
    (bound : ∀ x ∈ μ.supp, E x → |f x| ≤ t) :
    |μ.avg (fun x => flag (E x)*f x)| ≤ t*μ.pr E := by
  rw [mul_comm,pr,← μ.shift]
  apply μ.abs_le
  intro x hx
  by_cases he : E x
  · simpa only [flag_true he,one_mul] using bound x hx he
  · simp [he]

theorem compare {f g : Ω → ℝ} {t a : ℝ}
    (bound : ∀ x ∈ μ.supp, E x → |a*f x - g x| ≤ t) :
    |a*μ.avg (fun x => flag (E x)*f x) - μ.avg (fun x => flag (E x)*g x)| ≤ t*μ.pr E := by
  have h := μ.localized (f := fun x => a*f x - g x) bound
  simp only [mul_sub,mul_left_comm (flag _) a,μ.sub,μ.scale] at h
  exact h

end Law

variable {V : Type} {i : ℕ}

theorem Known.and {A B : History V → Prop} (a : Known i A) (b : Known i B) :
    Known i (fun w => A w ∧ B w) := by
  intro w z e
  simp only [a w z e,b w z e]

theorem known_true : Known i (fun _ : History V => True) := fun _ _ _ => rfl

theorem known_hit (i : ℕ) (f : V → Prop) : Known (i+1) (fun w => f (w i)) :=
  fun _ _ e => congrArg f (e i (Nat.lt_succ_self i))

namespace Kernel
variable {m : ℕ} {K : Kernel V} {ν : Law (History V)} {ρ : ℝ}

theorem Approx.event (a : K.Approx m ρ ν) (lt : i < m) {E : History V → Prop}
    (known : Known i E) (T : V → Prop) :
    |ν.pr (fun w => E w ∧ T (w i)) - ν.avg (fun w => flag (E w)*(K.law i w).pr T)| ≤ ρ := by
  let f (w : History V) := flag (E w ∧ T (w i))
  have k : Known (i+1) f := fun x y e =>
    congrArg flag (((known.earlier (Nat.le_succ i)).and (known_hit i T)) _ _ e)
  have hit := a.step i lt f k (fun w => ⟨flag_nonneg _,flag_le_one _⟩)
  have step : K.step i f = fun w => flag (E w)*(K.law i w).pr T := by
    funext w
    simp only [Kernel.step,f,flag_and,Function.update_self,Law.pr,
      fun x => known _ _ (Agree.update w i x),Law.scale]
  rw [step] at hit
  exact hit

end Kernel
end TreePacking743

/- Scales used in survival estimates. The additive term in price allows
conditioning on an event whose probability is of order 1/n. -/

namespace TreePacking743.Row
open Finset Real
open scoped Classical

variable {n m b i j : ℕ} (X : Row n) {p K t : ℝ}
  {w : History (Fin n)} {ν : Law (History (Fin n))} {E F : History (Fin n) → Prop}

noncomputable def size (i : ℕ) : ℝ := X.U.card - (i:ℝ)

theorem size_sub (i j : ℕ) : X.size i - X.size j = (j:ℝ) - i := by unfold size; ring

theorem size_succ (i : ℕ) : X.size (i+1) = X.size i - 1 := by
  unfold size
  push_cast
  ring

theorem size_mono (le : i ≤ j) : X.size j ≤ X.size i :=
  sub_le_sub_left (by exact_mod_cast le) _

theorem size_le (i : ℕ) : X.size i ≤ n := by
  apply (sub_le_self _ (Nat.cast_nonneg i)).trans
  exact_mod_cast (card_le_univ X.U).trans (Fintype.card_fin _).le

noncomputable def price (ν : Law (History (Fin n))) (t : ℝ) (E : History (Fin n) → Prop) :=
  t/n * ν.pr E + t/n^2

variable {X}
theorem Valid.size (v : X.Valid i w) : ((X.avail i w).card:ℝ) = X.size i := by
  rw [Row.size,eq_sub_iff_add_eq]
  exact_mod_cast v.card

namespace Model
variable (a : X.Model m b p K t ν)
include a

theorem witness (le : i ≤ m) : ∃ z, X.Stable p K t i z := by
  obtain ⟨z,hz⟩ := ν.nonempty
  exact ⟨z,a.stable z hz i le⟩

theorem facts : 0 < (n:ℝ) ∧ 1 ≤ (n:ℝ) ∧ 1 ≤ K ∧ 0 < p ∧ p ≤ 1 ∧ 0 < t := by
  obtain ⟨_,s⟩ := a.witness le_rfl
  refine ⟨s.large,?_,s.unit,s.pos,s.cap,zero_lt_one.trans_le a.min⟩
  have h : 0 < n := by exact_mod_cast s.large
  exact_mod_cast (show 1 ≤ n by omega)

theorem large : 0 < (n:ℝ) := a.facts.1
theorem one : 1 ≤ (n:ℝ) := a.facts.2.1
theorem unit : 1 ≤ K := a.facts.2.2.1
theorem kp : 0 < K := zero_lt_one.trans_le a.unit
theorem pos : 0 < p := a.facts.2.2.2.1
theorem cap : p ≤ 1 := a.facts.2.2.2.2.1
theorem tp : 0 < t := a.facts.2.2.2.2.2

theorem base (le : i ≤ m) : (n:ℝ) ≤ K*X.size i := by
  obtain ⟨_,s⟩ := a.witness le
  rw [← s.valid.size]
  exact s.base

theorem mass (le : i ≤ m) : (n:ℝ) ≤ K*(p*X.size i) := by
  obtain ⟨_,s⟩ := a.witness le
  rw [← s.valid.size]
  exact s.mass

theorem density : 1 ≤ K*p := by
  apply le_of_mul_le_mul_right _ a.large
  rw [one_mul,mul_assoc]
  exact (a.mass (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (X.size_le 0) a.pos.le) a.kp.le)

theorem size_pos (le : i ≤ m) : 0 < X.size i :=
  pos_of_mul_pos_right (a.large.trans_le (a.base le)) a.kp.le

theorem reciprocal (le : i ≤ m) : 1/X.size i ≤ K/n := by
  rw [div_le_div_iff₀ (a.size_pos le) a.large,one_mul]
  exact a.base le

theorem price_pos (E : History (Fin n) → Prop) : 0 ≤ price ν t E := by
  have := a.tp
  have := ν.pr_nonneg E
  unfold price
  positivity

theorem cost {F E : History (Fin n) → Prop} (le : ∀ w ∈ ν.supp, F w → E w) :
    price ν t F ≤ price ν t E :=
  add_le_add_left (mul_le_mul_of_nonneg_left (ν.pr_mono le)
    (div_nonneg a.tp.le a.large.le)) _

theorem budget (E : History (Fin n) → Prop) : t/n*ν.pr E ≤ price ν t E :=
  le_add_of_nonneg_right (div_nonneg a.tp.le (sq_nonneg _))

theorem floor (E : History (Fin n) → Prop) : t/n^2 ≤ price ν t E :=
  le_add_of_nonneg_left (mul_nonneg (div_nonneg a.tp.le a.large.le) (ν.pr_nonneg _))

theorem tiny (E : History (Fin n) → Prop) : n*(t/n^5) ≤ price ν t E := by
  apply le_trans _ (a.floor E)
  have hn := a.large
  have ht := a.tp
  field_simp
  exact one_le_pow₀ a.one

theorem small (E : History (Fin n) → Prop) : t/n^5 ≤ price ν t E :=
  (le_mul_of_one_le_left (div_nonneg a.tp.le (by positivity : (0:ℝ) ≤ n^5)) a.one).trans
    (a.tiny E)

theorem coarse (E : History (Fin n) → Prop) : price ν t E ≤ 2*t/n := by
  have tn := div_nonneg a.tp.le a.large.le
  have h1 := mul_le_of_le_one_right tn (ν.pr_le_one E)
  have h2 : t/n^2 ≤ t/n :=
    div_le_div_of_nonneg_left a.tp.le a.large (by nlinarith only [a.one])
  unfold price
  rw [mul_div_assoc]
  linarith only [h1,h2]

end Model
end TreePacking743.Row

/- One-step laws for the image of a vertex. -/

namespace TreePacking743.Row
open Finset
open scoped Classical
variable {n m b i : ℕ} {X : Row n} {p K t : ℝ}
  {w : History (Fin n)} {ν : Law (History (Fin n))} {E : History (Fin n) → Prop}

def active (X : Row n) (i : ℕ) (x : Fin n) (w : History (Fin n)) : Prop :=
  X.P.prev i < i → w (X.P.prev i) ∈ X.N x

noncomputable def rate (X : Row n) (p : ℝ) (i : ℕ) :=
  if X.P.prev i = i then 1 else p

theorem mem_pool {x : Fin n} :
    x ∈ X.pool i w ↔ x ∈ X.avail i w ∧ X.active i x w := by
  rcases (X.P.le i).eq_or_lt with h|h
  · rw [X.root h]; simp [active,h]
  · rw [X.branch h,mem_inter]
    simp only [active,h,forall_true_left,mem_N,SimpleGraph.adj_comm (u := x)]

namespace Stable
variable (s : X.Stable p K t i w)
include s

theorem point (x : Fin n) :
    (X.process.law i w).pr (· = x) = flag (x ∈ X.pool i w) / (X.pool i w).card := by
  rw [s.uniform,Law.uniform_pr]
  by_cases h : x ∈ X.pool i w <;> simp [filter_eq',h]

theorem point_le (x : Fin n) : (X.process.law i w).pr (· = x) ≤ K/n := by
  rw [s.point]
  exact (div_le_div_of_nonneg_right (flag_le_one _) (by positivity)).trans s.reciprocal

theorem approx_size :
    |X.rate p i * X.size i - ((X.pool i w).card:ℝ)| ≤ t := by
  rw [← s.valid.size,abs_sub_comm]
  rcases (X.P.le i).eq_or_lt with e|lt
  · rw [X.root e,rate,if_pos e,one_mul,sub_self,abs_zero]; exact s.err
  · rw [X.branch lt,rate,if_neg lt.ne]; exact s.food.one _

theorem point_error (x : Fin n) :
    |X.rate p i*X.size i * (X.process.law i w).pr (· = x) - flag (x ∈ X.pool i w)| ≤ K*(t/n) := by
  let P := (X.process.law i w).pr (· = x)
  have ne : 0 < ((X.pool i w).card:ℝ) := by exact_mod_cast card_pos.mpr s.nonempty
  have eq : flag (x ∈ X.pool i w) = (X.pool i w).card * P := by
    unfold P
    rw [s.point,mul_div_cancel₀ _ ne.ne']
  change |X.rate p i*X.size i * P - flag (x ∈ X.pool i w)| ≤ _
  rw [eq,← sub_mul]
  have nonneg : 0 ≤ P := Law.pr_nonneg _ _
  rw [abs_mul,abs_of_nonneg nonneg]
  apply (mul_le_mul s.approx_size (s.point_le x) (Law.pr_nonneg _ _) s.err).trans
  exact le_of_eq (by ring)

end Stable
namespace Model
variable (a : X.Model m b p K t ν)
include a

theorem rate_le (i : ℕ) : X.rate p i ≤ 1 := by
  unfold rate; split
  · exact le_rfl
  · exact a.cap

theorem rate_pos (i : ℕ) : 0 < X.rate p i := by
  unfold rate; split
  · exact zero_lt_one
  · exact a.pos

theorem rate_room (le : i ≤ m) : (n:ℝ) ≤ K*(X.rate p i*X.size i) := by
  unfold rate; split
  · rw [one_mul]; exact a.base le
  · exact a.mass le

theorem point_le (lt : i < m) (known : Known i E) (x : Fin n) :
    ν.pr (fun w => E w ∧ w i = x) ≤ K/n * ν.pr E + t/n^5 := by
  have h := (abs_le.mp (a.precise.event lt known (· = x))).2
  have u : ν.avg (fun w => flag (E w)*(X.process.law i w).pr (· = x)) ≤ K/n * ν.pr E := by
    rw [mul_comm,Law.pr,← ν.shift]
    exact ν.mono fun w hw => mul_le_mul_of_nonneg_left ((a.stable w hw i lt.le).point_le x)
      (flag_nonneg _)
  linarith only [h,u]

theorem point (lt : i < m) (known : Known i E) (x : Fin n)
    (unused : ∀ w ∈ ν.supp, E w → x ∈ X.avail i w) :
    |X.rate p i * X.size i * ν.pr (fun w => E w ∧ w i = x) -
      ν.pr (fun w => E w ∧ X.active i x w)| ≤ 2*K*price ν t E := by
  have h := a.precise.event lt known (· = x)
  have scale : |X.rate p i*X.size i| ≤ n := by
    rw [abs_of_pos (mul_pos (a.rate_pos i) (a.size_pos lt.le))]
    exact (mul_le_of_le_one_left (a.size_pos lt.le).le (a.rate_le i)).trans (X.size_le _)
  have he := (mul_le_mul scale h (abs_nonneg _)
    (Nat.cast_nonneg n)).trans (a.tiny E)
  rw [← abs_mul,mul_sub] at he
  have g (w) (hw : w ∈ ν.supp) (e : E w) :
      |X.rate p i*X.size i * (X.process.law i w).pr (· = x) -
        flag (X.active i x w)| ≤ K*(t/n) := by
    simpa only [mem_pool,unused w hw e,true_and] using (a.stable w hw i lt.le).point_error x
  have z := ν.compare (E := E) (f := fun w => (X.process.law i w).pr (· = x))
    (g := fun w => flag (X.active i x w)) (a := X.rate p i*X.size i) g
  rw [mul_assoc K] at z
  have v := z.trans (mul_le_mul_of_nonneg_left (a.budget E) a.kp.le)
  rw [show ν.pr (fun w => E w ∧ X.active i x w) =
    ν.avg (fun w => flag (E w)*flag (X.active i x w)) by simp only [Law.pr,flag_and]]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp v,abs_le.mp he,
    mul_le_mul_of_nonneg_right a.unit (a.price_pos E)]

end Model
end TreePacking743.Row

/- Survival events for a fixed set of one or two labels. Across a short
interval they can change only if the walk actually uses one of the labels. -/

namespace TreePacking743.Row
open Finset
open scoped Classical
variable {n m b r i j : ℕ} {X : Row n} {p K t : ℝ} {W : Finset (Fin n)}
  {w : History (Fin n)} {ν : Law (History (Fin n))} {E F : History (Fin n) → Prop}

def stay (X : Row n) (E : History (Fin n) → Prop) (W : Finset (Fin n)) (i : ℕ)
    (w : History (Fin n)) := E w ∧ W ⊆ X.avail i w

theorem known_stay (X : Row n) (W : Finset (Fin n)) (known : Known i E) :
    Known i (X.stay E W i) := by
  intro w z e
  unfold stay
  rw [known w z e,X.past_avail i w z e]

theorem stay_prior (h : X.stay E W i w) (le : j ≤ i) : X.stay E W j w :=
  ⟨h.1,h.2.trans (X.mono le w)⟩

theorem stay_next : X.stay E W (i+1) w ↔ X.stay E W i w ∧ w i ∉ W := by
  constructor
  · intro h
    exact ⟨stay_prior h (Nat.le_succ i),fun hw => X.used_ne (Nat.lt_succ_self i) w (h.2 hw)⟩
  · rintro ⟨h,out⟩
    refine ⟨h.1,?_⟩
    rw [avail_succ]
    exact fun x hx => mem_erase.mpr ⟨ne_of_mem_of_not_mem hx out,h.2 hx⟩

theorem lost (h : X.stay E W j w) (bad : ¬ X.stay E W i w) :
    ∃ k ∈ Ico j i, ∃ x ∈ W, E w ∧ w k = x := by
  by_contra! no
  apply bad
  refine ⟨h.1,fun x hx => ?_⟩
  obtain ⟨hu,ne⟩ := X.mem_avail.mp (h.2 hx)
  refine X.mem_avail.mpr ⟨hu,fun k hk => ?_⟩
  rcases lt_or_ge k j with l|le
  · exact ne k l
  · exact no k (mem_Ico.mpr ⟨le,hk⟩) x hx h.1

theorem stay_decrement (ν : Law (History (Fin n))) (X : Row n) (E : History (Fin n) → Prop)
    (W : Finset (Fin n)) (i : ℕ) :
    ν.pr (X.stay E W i) - ν.pr (X.stay E W (i+1)) =
      ∑ x ∈ W, ν.pr (fun w => X.stay E W i w ∧ w i = x) := by
  unfold Law.pr
  rw [← ν.sub,← ν.sum _ (fun x w => flag (X.stay E W i w ∧ w i = x))]
  apply ν.congr
  intro z _
  simp only [stay_next,flag_and,← mul_sum]
  rw [flag_sum]
  by_cases e : z i ∈ W <;> simp [filter_eq,e]

namespace Model
variable (a : X.Model m b p K t ν)
include a

theorem short_change (known : Known j E) (few : W.card ≤ 2)
    (le : j ≤ i) (endle : i ≤ m) (near : (i:ℝ)-j ≤ t) (F : History (Fin n) → Prop) :
    |ν.pr (fun w => X.stay E W j w ∧ F w) -
      ν.pr (fun w => X.stay E W i w ∧ F w)| ≤ 4*K*price ν t E := by
  let B := K/n*ν.pr E + t/n^5
  have pnon : 0 ≤ B := add_nonneg
    (mul_nonneg (div_nonneg a.kp.le a.large.le) (ν.pr_nonneg E)) (div_nonneg a.tp.le (by positivity))
  have per (k) (hk : k ∈ Ico j i) :
      ν.pr (fun w => ∃ x ∈ W, E w ∧ w k = x) ≤ 2*B := by
    obtain ⟨jk,ki⟩ := mem_Ico.mp hk
    apply (ν.pr_union W (fun x w => E w ∧ w k = x)).trans
    have bound (x) (_ : x ∈ W) : ν.pr (fun w => E w ∧ w k = x) ≤ B :=
      a.point_le (ki.trans_le endle) (known.earlier jk) x
    apply (sum_le_sum bound).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast few) pnon
  have change := ν.pr_union (Ico j i) (fun k w => ∃ x ∈ W, E w ∧ w k = x)
  apply le_trans _ (change.trans (sum_le_sum per) |>.trans
    (show ∑ _k ∈ Ico j i, 2*B ≤ 4*K*price ν t E from ?_))
  · apply ν.gap
    · exact fun _ _ h => ⟨stay_prior h.1 le,h.2⟩
    · exact fun _ _ h bad => lost h.1 (fun z => bad ⟨z,h.2⟩)
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub le]
    have long : (i:ℝ)-j ≤ n :=
      (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast endle.trans a.length)
    have u := mul_le_mul_of_nonneg_right near
      (mul_nonneg (div_nonneg a.kp.le a.large.le) (ν.pr_nonneg E))
    have v := (mul_le_mul_of_nonneg_right long
      (div_nonneg a.tp.le (by positivity : (0:ℝ) ≤ n^5))).trans (a.tiny E)
    have c := mul_le_mul_of_nonneg_left (a.budget E) a.kp.le
    have d := mul_le_mul_of_nonneg_right a.unit (a.price_pos E)
    dsimp [B]
    simp only [div_eq_mul_inv] at u v c ⊢
    linarith only [u,v,c,d]

theorem short_plain (known : Known j E) (few : W.card ≤ 2)
    (le : j ≤ i) (endle : i ≤ m) (near : (i:ℝ)-j ≤ t) :
    |ν.pr (X.stay E W j) - ν.pr (X.stay E W i)| ≤ 4*K*price ν t E := by
  simpa only [and_true] using a.short_change known few le endle near (fun _ => True)

end Model
end TreePacking743.Row

/- A parent's image is adjacent to a surviving label with conditional
probability close to the edge density. First prove this across a short gap. -/

namespace TreePacking743.Row
open Finset
open scoped Classical

variable {n m b i j : ℕ} {X : Row n} {p K t : ℝ} {W : Finset (Fin n)}
  {x : Fin n} {ν : Law (History (Fin n))} {E : History (Fin n) → Prop}

namespace Model
variable (a : X.Model m b p K t ν)
include a

theorem neighbor (lt : j < m) (known : Known j E) (hx : x ∈ W) :
    |ν.pr (fun w => X.stay E W j w ∧ w j ∈ X.N x) -
      p * ν.pr (X.stay E W j)| ≤ 3*K*price ν t E := by
  let F := X.stay E W j
  let g (w : History (Fin n)) := (X.process.law j w).pr (· ∈ X.N x)
  have h := (a.precise.event lt (X.known_stay W known) (· ∈ X.N x)).trans (a.small E)
  have est (w) (hw : w ∈ ν.supp) (e : F w) : |g w - p| ≤ K*(t+t)/n := by
    have s := a.stable w hw j lt.le
    rw [show g w = share (X.pool j w) (X.N x) by
      unfold g; rw [s.uniform,share.hit s.nonempty]]
    exact s.unused (e.2 hx)
  have u := ν.localized (f := fun w => g w - p) est
  simp only [mul_sub,ν.sub,ν.shift] at u
  have v : K*(t+t)/n * ν.pr F ≤ 2*K*price ν t E := by
    rw [show K*(t+t)/n * ν.pr F = (2*K)*(t/n*ν.pr F) by ring]
    have hk := a.kp
    exact mul_le_mul_of_nonneg_left ((a.budget F).trans (a.cost (fun _ _ e => e.1))) (by positivity)
  have food : |ν.avg (fun w => flag (F w)*g w) - p*ν.pr F| ≤ 2*K*price ν t E := by
    rw [mul_comm p]
    exact u.trans v
  have link := (abs_sub_le (ν.pr (fun w => F w ∧ w j ∈ X.N x))
    (ν.avg (fun w => flag (F w)*g w)) (p*ν.pr F)).trans (add_le_add h food)
  exact link.trans (by linarith only [mul_le_mul_of_nonneg_right a.unit (a.price_pos E)])

theorem neighbor_after (known : Known j E) (few : W.card ≤ 2) (hx : x ∈ W)
    (le : j < i) (endle : i ≤ m) (near : (i:ℝ)-j ≤ t) :
    |ν.pr (fun w => X.stay E W i w ∧ w j ∈ X.N x) -
      p * ν.pr (X.stay E W i)| ≤ 11*K*price ν t E := by
  have s := a.neighbor (le.trans_le endle) known hx
  have g := a.short_change known few le.le endle near (fun w => w j ∈ X.N x)
  have v := a.short_plain known few le.le endle near
  have u := (mul_le_of_le_one_left (abs_nonneg _) a.cap).trans v
  rw [← abs_of_pos a.pos,← abs_mul,mul_sub] at u
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp s,abs_le.mp g,abs_le.mp u]

theorem short_active (known : Known (X.P.prev i) E) (few : W.card ≤ 2) (hx : x ∈ W)
    (lt : i < m) (near : i ≤ X.P.prev i + b) :
    |ν.pr (fun w => X.stay E W i w ∧ X.active i x w) -
      X.rate p i * ν.pr (X.stay E W i)| ≤ 11*K*price ν t E := by
  rcases (X.P.le i).eq_or_lt with e|h
  · simp only [active,e,lt_self_iff_false,false_implies,and_true,rate,if_pos,one_mul,sub_self,
      abs_zero]
    have := a.kp
    have := a.price_pos E
    positivity
  · simp only [active,h,forall_true_left,rate,if_neg h.ne]
    apply a.neighbor_after known few hx h lt.le
    apply le_trans _ a.jump
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast near

theorem short_hit (known : Known (X.P.prev i) E) (few : W.card ≤ 2) (hx : x ∈ W)
    (lt : i < m) (near : i ≤ X.P.prev i + b) :
    |ν.pr (fun w => X.stay E W i w ∧ w i = x) - ν.pr (X.stay E W i) / X.size i| ≤
      13*K^2*price ν t E / n := by
  let A := X.stay E W i
  let H (w : History (Fin n)) := A w ∧ w i = x
  have h := a.point lt (X.known_stay W (known.earlier (X.P.le _))) x (fun _ _ e => e.2 hx)
  have hk := a.kp
  have cost : price ν t A ≤ price ν t E := a.cost (fun _ _ e => e.1)
  have u := h.trans (mul_le_mul_of_nonneg_left cost (by positivity))
  have v := a.short_active known few hx lt near
  have total : |X.rate p i * X.size i * ν.pr H - X.rate p i * ν.pr A| ≤
      13*K*price ν t E := by
    apply (abs_sub_le _ _ _).trans ((add_le_add u v).trans ?_)
    exact le_of_eq (by ring)
  have eq : (ν.pr H - ν.pr A / X.size i) * (X.rate p i * X.size i) =
      X.rate p i * X.size i * ν.pr H - X.rate p i * ν.pr A := by
    have := a.size_pos lt.le
    field_simp
  rw [← eq,abs_mul,abs_of_pos (mul_pos (a.rate_pos i) (a.size_pos lt.le))] at total
  rw [show 13*K^2*price ν t E = K*(13*K*price ν t E) by ring]
  exact unscale_error a.large a.kp (a.rate_room lt.le) total

end Model
end TreePacking743.Row

/- One-step hazards. A long parent edge or the first b positions
after conditioning can be charged at the crude pointwise rate. -/

namespace TreePacking743.Row
open Finset
open scoped Classical
variable {n m b r i l : ℕ} {X : Row n} {p K t : ℝ} {W : Finset (Fin n)}
  {x : Fin n} {ν : Law (History (Fin n))} {E : History (Fin n) → Prop}

noncomputable def fee (X : Row n) (r b i : ℕ) :=
  flag (i < r+b) + flag (X.P.prev i + b < i)

noncomputable def crude (ν : Law (History (Fin n))) (K t : ℝ) (E : History (Fin n) → Prop) :=
  K/n * ν.pr E + t/n^5

theorem fee_nonneg (X : Row n) (r b i : ℕ) : 0 ≤ X.fee r b i :=
  add_nonneg (flag_nonneg _) (flag_nonneg _)

namespace Model
variable (a : X.Model m b p K t ν)
include a

theorem fee_total (r : ℕ) (le : l ≤ m) : ∑ i ∈ Ico r l, X.fee r b i ≤ 2*t := by
  unfold fee
  rw [sum_add_distrib,flag_sum,flag_sum,two_mul]
  apply add_le_add _ _
  · apply le_trans _ a.jump
    have sub : (Ico r l).filter (fun i => i < r+b) ⊆ Ico r (r+b) := by
      intro i h
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    have c := card_le_card sub
    rw [Nat.card_Ico] at c
    exact_mod_cast (show ((Ico r l).filter (fun i => i < r+b)).card ≤ b by omega)
  · apply le_trans _ a.late
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨k,h⟩ := mem_filter.mp hi
    exact X.P.mem_late.mpr ⟨(mem_Ico.mp k).2.trans_le le,h⟩

theorem crude_nonneg (E : History (Fin n) → Prop) : 0 ≤ crude ν K t E :=
  add_nonneg (mul_nonneg (div_nonneg a.kp.le a.large.le) (ν.pr_nonneg _))
    (div_nonneg a.tp.le (by positivity))

theorem rough_hit (known : Known i E) (W : Finset (Fin n)) (x : Fin n) (lt : i < m) :
    |ν.pr (fun w => X.stay E W i w ∧ w i = x) - ν.pr (X.stay E W i) / X.size i| ≤
      crude ν K t E := by
  have h : ν.pr (fun w => X.stay E W i w ∧ w i = x) ≤ crude ν K t E :=
    (ν.pr_mono (fun _ _ g => ⟨g.1.1,g.2⟩)).trans (a.point_le lt known x)
  have v : ν.pr (X.stay E W i) / X.size i ≤ crude ν K t E := by
    rw [div_eq_mul_one_div,mul_comm]
    apply le_add_of_le_of_nonneg _ (div_nonneg a.tp.le (by positivity))
    exact mul_le_mul (a.reciprocal lt.le) (ν.pr_mono (fun _ _ e => e.1)) (ν.pr_nonneg _)
      (div_nonneg a.kp.le a.large.le)
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (div_nonneg (ν.pr_nonneg _) (a.size_pos lt.le).le)).trans h,
    (sub_le_self _ (ν.pr_nonneg _)).trans v⟩

theorem hazard (known : Known r E) (few : W.card ≤ 2) (hx : x ∈ W)
    (le : r ≤ i) (lt : i < m) :
    |ν.pr (fun w => X.stay E W i w ∧ w i = x) - ν.pr (X.stay E W i) / X.size i| ≤
      13*K^2*price ν t E / n + X.fee r b i * crude ν K t E := by
  by_cases ok : r+b ≤ i ∧ i ≤ X.P.prev i + b
  · exact (a.short_hit (known.earlier (by omega)) few hx lt ok.2).trans
      (le_add_of_nonneg_right (mul_nonneg (X.fee_nonneg ..) (a.crude_nonneg E)))
  · have ex : 1 ≤ X.fee r b i := by
      unfold fee
      by_cases e : i < r+b
      · rw [flag_true e]; exact le_add_of_nonneg_right (flag_nonneg _)
      · rw [flag_true (by omega : X.P.prev i + b < i)]
        exact le_add_of_nonneg_left (flag_nonneg _)
    have := a.price_pos E
    exact (a.rough_hit (known.earlier le) W x lt).trans
      (le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left (a.crude_nonneg E) ex))

theorem drop (known : Known r E) (few : W.card ≤ 2) (le : r ≤ i) (lt : i < m) :
    |ν.pr (X.stay E W i) - ν.pr (X.stay E W (i+1)) -
      W.card * (ν.pr (X.stay E W i) / X.size i)| ≤
      2 * (13*K^2*price ν t E / n + X.fee r b i * crude ν K t E) := by
  rw [stay_decrement,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun _ hx => a.hazard known few hx le lt)).trans
  rw [sum_const,nsmul_eq_mul]
  have := a.price_pos E
  have := a.crude_nonneg E
  have := X.fee_nonneg r b i
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by positivity)

end Model
end TreePacking743.Row

/- The survival probability tracks the first or second power of the
unused fraction. The quadratic correction for two labels has small total cost. -/

namespace TreePacking743.Row
open Finset
open scoped Classical

variable {n m b r i j : ℕ} {X : Row n} {p K t : ℝ} {W : Finset (Fin n)}
  {ν : Law (History (Fin n))} {E : History (Fin n) → Prop}

noncomputable def decay (X : Row n) (d r i : ℕ) := (X.size i / X.size r) ^ d

noncomputable def charge (X : Row n) (ν : Law (History (Fin n))) (K t : ℝ)
    (E : History (Fin n) → Prop) (b r i : ℕ) :=
  27*K^2 * price ν t E/n + 2*X.fee r b i*crude ν K t E

namespace Model
variable (a : X.Model m b p K t ν)
include a

theorem t_le : t ≤ n := by
  obtain ⟨_,s⟩ := a.witness (Nat.zero_le _)
  have h := pos_of_mul_pos_right (a.large.trans_le s.room) a.kp.le
  rw [s.valid.size] at h
  exact (sub_pos.mp h).le.trans ((mul_le_of_le_one_left (a.size_pos (Nat.zero_le m)).le
    a.cap).trans (X.size_le 0))

theorem crude_total (E : History (Fin n) → Prop) : t * crude ν K t E ≤ 2*K*price ν t E := by
  have := mul_le_mul_of_nonneg_left (a.budget E) a.kp.le
  have u := (mul_le_mul_of_nonneg_right a.t_le
    (div_nonneg a.tp.le (by positivity : (0:ℝ) ≤ n^5))).trans (a.tiny E)
  have v := mul_le_mul_of_nonneg_right a.unit (a.price_pos E)
  unfold crude
  simp only [div_eq_mul_inv] at this u ⊢
  linarith only [this,u,v]

theorem decay_unit (le : r ≤ i) (endle : i ≤ m) (d : ℕ) :
    0 ≤ X.decay d r i ∧ X.decay d r i ≤ 1 := by
  have h := a.size_pos (le.trans endle)
  have u := div_nonneg (a.size_pos endle).le h.le
  exact ⟨pow_nonneg u d,pow_le_one₀ u ((div_le_one h).mpr (X.size_mono le))⟩

theorem decay_mul (le : j ≤ m) (d r i : ℕ) :
    X.decay d r j * X.decay d j i = X.decay d r i := by
  rw [decay,decay,decay,← mul_pow]
  congr 1
  rw [div_mul_div_comm,mul_comm _ (X.size j)]
  exact mul_div_mul_left _ _ (a.size_pos le).ne'

theorem quadratic (lt : i < m) (E : History (Fin n) → Prop) (W : Finset (Fin n)) :
    ν.pr (X.stay E W i) * (1/X.size i)^2 ≤ K^2 * price ν t E/n := by
  have lo := a.size_pos lt.le
  have le : ν.pr (X.stay E W i) ≤ ν.pr E := ν.pr_mono (fun _ _ e => e.1)
  have scal := (mul_le_mul_of_nonneg_right a.min (ν.pr_nonneg E))
  rw [one_mul] at scal
  have upper := mul_le_mul (le.trans scal)
    (pow_le_pow_left₀ (by positivity) (a.reciprocal lt.le) 2) (sq_nonneg _)
      (mul_nonneg a.tp.le (ν.pr_nonneg _))
  apply upper.trans
  rw [show t*ν.pr E*(K/n)^2 = K^2*(t/n*ν.pr E)/n by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (a.budget E) (sq_nonneg _)) a.large.le

theorem correction (lt : i < m) (few : W.card ≤ 2) (E : History (Fin n) → Prop) :
    |ν.pr (X.stay E W i) * X.decay W.card i (i+1) -
      (ν.pr (X.stay E W i) - W.card*(ν.pr (X.stay E W i)/X.size i))| ≤
      K^2 * price ν t E/n := by
  apply le_trans _ (a.quadratic lt E W)
  let A := ν.pr (X.stay E W i)
  have h : 0 ≤ A*(1/X.size i)^2 := mul_nonneg (ν.pr_nonneg _) (sq_nonneg _)
  change |A*X.decay W.card i (i+1) - (A - W.card*(A/X.size i))| ≤ A*(1/X.size i)^2
  rw [decay,size_succ,sub_div,div_self (a.size_pos lt.le).ne']
  generalize W.card = k at few ⊢
  interval_cases k
  · simpa using h
  · simpa [div_eq_mul_inv,mul_sub] using h
  · rw [show A*(1-1/X.size i)^2 - (A - ((2:ℕ):ℝ)*(A/X.size i)) =
        A*(1/X.size i)^2 by push_cast; ring, abs_of_nonneg h]

theorem drift (known : Known r E) (few : W.card ≤ 2) (le : r ≤ i) (lt : i < m) :
    |ν.pr (X.stay E W (i+1)) - ν.pr (X.stay E W i) * X.decay W.card i (i+1)| ≤
      X.charge ν K t E b r i := by
  have u := a.correction lt few E
  have v := a.drop known few le lt
  unfold charge
  rw [abs_le]
  simp only [div_eq_mul_inv] at u v ⊢
  constructor <;> linarith only [abs_le.mp u,abs_le.mp v]

end Model
end TreePacking743.Row

/- Survival to any later step, including after a rare prior event. -/

namespace TreePacking743.Row.Model
open Finset
open scoped Classical
variable {n m b r l : ℕ} {X : Row n} {p K t : ℝ} {W : Finset (Fin n)}
  {ν : Law (History (Fin n))} {E : History (Fin n) → Prop}

variable (a : X.Model m b p K t ν)
include a

theorem accumulated (known : Known r E) (few : W.card ≤ 2) (le : r ≤ l) (endle : l ≤ m) :
    |ν.pr (X.stay E W l) - ν.pr (X.stay E W r)*X.decay W.card r l| ≤
      ∑ i ∈ Ico r l, X.charge ν K t E b r i := by
  induction l,le using Nat.le_induction with
  | base => simp [decay,div_self (a.size_pos endle).ne']
  | succ l rl ih =>
    have cost := ih ((Nat.le_succ l).trans endle)
    have next := a.drift known few rl endle
    obtain ⟨lo,hi⟩ := a.decay_unit (Nat.le_succ l) endle W.card
    have mul := (mul_le_of_le_one_right (abs_nonneg _) hi).trans cost
    rw [← abs_of_nonneg lo,← abs_mul,sub_mul,mul_assoc (ν.pr (X.stay E W r)),
      a.decay_mul ((Nat.le_succ l).trans endle)] at mul
    rw [sum_Ico_succ_top rl,add_comm _ (X.charge ν K t E b r l)]
    exact (abs_sub_le _ _ _).trans (add_le_add next mul)

theorem charges (le : l ≤ m) (r : ℕ) (E : History (Fin n) → Prop) :
    ∑ i ∈ Ico r l, X.charge ν K t E b r i ≤ 35*K^2*price ν t E := by
  unfold charge
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,← sum_mul,← mul_sum]
  have len : ((l-r:ℕ):ℝ) ≤ n := by
    exact_mod_cast (Nat.sub_le l r).trans (le.trans a.length)
  have hn := a.large
  have hp := a.price_pos E
  have u := mul_le_mul_of_nonneg_right len
    (by positivity : 0 ≤ 27*K^2*price ν t E/n)
  rw [mul_div_cancel₀ _ hn.ne'] at u
  have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a.fee_total r le)
    (by norm_num : (0:ℝ) ≤ 2)) (a.crude_nonneg E)
  have g := mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith only [a.unit]) hp
  linarith only [u,v,g,a.crude_total E]

theorem survival (known : Known r E) (few : W.card ≤ 2) (le : r ≤ l) (endle : l ≤ m) :
    |ν.pr (X.stay E W l) - ν.pr (X.stay E W r)*X.decay W.card r l| ≤
      35*K^2*price ν t E :=
  (a.accumulated known few le endle).trans (a.charges endle r E)

theorem survive (few : W.card ≤ 2) (sub : W ⊆ X.U) (le : l ≤ m) :
    |ν.pr (X.stay (fun _ => True) W l) - (X.size l / X.size 0)^W.card| ≤
      70*K^2*t/n := by
  have start : ν.pr (X.stay (fun _ => True) W 0) = 1 := by
    unfold stay
    simp only [avail_zero,sub,and_true,Law.pr_true]
  have h := a.survival known_true few (Nat.zero_le l) le
  rw [start,one_mul] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (a.coarse _) (by positivity : 0 ≤ 35*K^2)).trans
  exact le_of_eq (by ring)

end TreePacking743.Row.Model

/- Remove the distance restriction in the activation estimate by applying
survival twice, once with the event specified by the parent and once without. -/

namespace TreePacking743.Row
open Finset
open scoped Classical
variable {n m b i j r : ℕ} {X : Row n} {p K t : ℝ} {W : Finset (Fin n)}
  {x : Fin n} {ν : Law (History (Fin n))}

def live (X : Row n) (W : Finset (Fin n)) := X.stay (fun _ => True) W

theorem live_iff (w : History (Fin n)) : X.live W i w ↔ W ⊆ X.avail i w :=
  and_iff_right trivial

theorem stay_conj (F : History (Fin n) → Prop) (X : Row n) (W : Finset (Fin n)) (i : ℕ) :
    X.stay F W i = fun w => X.live W i w ∧ F w := by
  funext w
  simp only [stay,live,true_and,and_comm]

namespace Model
variable (a : X.Model m b p K t ν)
include a

theorem survive_event {F : History (Fin n) → Prop} (known : Known r F)
    (few : W.card ≤ 2) (le : r ≤ i) (endle : i ≤ m) :
    |ν.pr (fun w => X.live W i w ∧ F w) -
      ν.pr (fun w => X.live W r w ∧ F w)*X.decay W.card r i| ≤
      35*K^2 * price ν t (fun _ => True) := by
  rw [← stay_conj,← stay_conj]
  exact (a.survival known few le endle).trans
    (mul_le_mul_of_nonneg_left (a.cost (fun _ _ _ => trivial)) (by positivity))

theorem neighbor_long (few : W.card ≤ 2) (hx : x ∈ W) (lt : j < i) (endle : i ≤ m) :
    |ν.pr (fun w => X.live W i w ∧ w j ∈ X.N x) - p*ν.pr (X.live W i)| ≤
      81*K^2 * price ν t (fun _ => True) := by
  have near : ((j+1:ℕ):ℝ) - j ≤ t := by simpa using a.min
  have first := a.neighbor_after known_true few hx (Nat.lt_succ_self j)
    (le_trans lt endle) near
  have cond := a.survive_event (known_hit j (· ∈ X.N x)) few lt endle
  have base := a.survival known_true few lt endle
  obtain ⟨l,h⟩ := a.decay_unit lt endle W.card
  have z := (mul_le_of_le_one_right (abs_nonneg _) h).trans first
  rw [← abs_of_nonneg l,← abs_mul,sub_mul] at z
  have u := (mul_le_of_le_one_left (abs_nonneg _) a.cap).trans base
  rw [← abs_of_pos a.pos,← abs_mul,mul_sub] at u
  have cost := mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith only [a.unit])
    (a.price_pos (fun _ => True))
  unfold live at cond ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp cond,abs_le.mp z,abs_le.mp u,cost]

theorem activation (few : W.card ≤ 2) (hx : x ∈ W) (lt : i < m) :
    |ν.pr (fun w => X.live W i w ∧ X.active i x w) - X.rate p i * ν.pr (X.live W i)| ≤
      81*K^2 * price ν t (fun _ => True) := by
  rcases (X.P.le i).eq_or_lt with e|h
  · simp only [active,e,lt_self_iff_false,false_implies,and_true,rate,if_pos,one_mul,sub_self,
      abs_zero]
    have := a.price_pos (fun _ => True)
    positivity
  · simp only [active,h,forall_true_left,rate,if_neg h.ne]
    exact a.neighbor_long few hx h lt.le

theorem mark (few : W.card ≤ 2) (hx : x ∈ W) (lt : i < m) :
    |ν.pr (fun w => X.live W i w ∧ w i = x) - ν.pr (X.live W i) / X.size i| ≤
      166*K^3*t/n^2 := by
  let E := fun _ : History (Fin n) => True
  let H := fun w => X.live W i w ∧ w i = x
  have hk := a.kp
  have s := a.point lt (X.known_stay W known_true) x (fun _ _ e => e.2 hx)
  have v := a.activation few hx lt
  have u := s.trans <| mul_le_mul_of_nonneg_left (a.cost (E := E)
    (fun _ _ _ => trivial)) (by positivity)
  have combine : |X.rate p i * X.size i * ν.pr H - X.rate p i * ν.pr (X.live W i)| ≤
      83*K^2*price ν t E := by
    apply (abs_sub_le _ _ _).trans ((add_le_add u v).trans ?_)
    have le := mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith only [a.unit]) (a.price_pos E)
    unfold E at *
    linarith only [le]
  have eq : (ν.pr H - ν.pr (X.live W i)/X.size i)*(X.rate p i*X.size i) =
      X.rate p i*X.size i * ν.pr H - X.rate p i*ν.pr (X.live W i) := by
    have := a.size_pos lt.le
    field_simp
  rw [← eq,abs_mul,abs_of_pos (mul_pos (a.rate_pos i) (a.size_pos lt.le))] at combine
  have cost := (unscale_error a.large a.kp (a.rate_room lt.le) combine)
  apply cost.trans
  apply le_trans _ (le_of_eq (show K*(83*K^2*(2*t/n))/n = 166*K^3*t/n^2 by ring))
  have := a.large
  gcongr
  exact a.coarse E

end Model
end TreePacking743.Row

/- Uniform one-vertex marginals, with or without a second label reserved. -/

namespace TreePacking743.Row
open Finset
open scoped Classical

variable {n m b i j : ℕ} {X : Row n} {p K t : ℝ} {W : Finset (Fin n)}
  {x y : Fin n} {ν : Law (History (Fin n))}

namespace Model
variable (a : X.Model m b p K t ν)
include a

theorem with_reserve (few : W.card ≤ 2) (sub : W ⊆ X.U) (hx : x ∈ W) (lt : i < m) :
    |ν.pr (fun w => X.live W i w ∧ w i = x) - X.decay W.card 0 i / X.size i| ≤
      236*K^3*t/n^2 := by
  have hit := a.mark few hx lt
  have left : |ν.pr (X.live W i) - X.decay W.card 0 i| ≤ 70*K^2*t/n :=
    a.survive few sub lt.le
  have rem : |ν.pr (X.live W i) / X.size i - X.decay W.card 0 i / X.size i| ≤
      70*K^3*t/n^2 := by
    rw [← sub_div,abs_div,abs_of_pos (a.size_pos lt.le),div_eq_mul_one_div]
    have := a.tp
    have := a.size_pos lt.le
    exact (mul_le_mul left (a.reciprocal lt.le) (by positivity) (by positivity)).trans
      (le_of_eq (by ring))
  apply (abs_sub_le _ _ _).trans ((add_le_add hit rem).trans ?_)
  exact le_of_eq (by ring)

theorem vertex (lt : i < m) (hx : x ∈ X.U) :
    |ν.pr (fun w => w i = x) - 1/X.size 0| ≤ 236*K^3*t/n^2 := by
  have eq : ν.pr (fun w => X.live {x} i w ∧ w i = x) = ν.pr (fun w => w i = x) := by
    apply ν.pr_congr
    intro w hw
    refine ⟨And.right,fun e => ⟨(live_iff w).mpr (singleton_subset_iff.mpr ?_),e⟩⟩
    rw [← e]
    exact (a.stable w hw m le_rfl).valid.mem lt
  have h := a.with_reserve (show ({x} : Finset _).card ≤ 2 by simp)
    (singleton_subset_iff.mpr hx) (mem_singleton_self x) lt
  rw [eq,decay,card_singleton,pow_one,div_right_comm,div_self (a.size_pos lt.le).ne'] at h
  exact h

theorem reserved (lt : i < m) (hx : x ∈ X.U) (hy : y ∈ X.U) (ne : x ≠ y) :
    |ν.pr (X.stay (fun w => w i = x) {y} (i+1)) - X.size i/(X.size 0)^2| ≤
      236*K^3*t/n^2 := by
  have eq : ν.pr (fun w => X.live {x,y} i w ∧ w i = x) =
      ν.pr (X.stay (fun w => w i = x) {y} (i+1)) := by
    apply ν.pr_congr
    intro w hw
    rw [stay_next]
    simp only [live_iff,stay,insert_subset_iff,singleton_subset_iff,mem_singleton]
    have legal := (a.stable w hw m le_rfl).valid.mem lt
    constructor
    · rintro ⟨⟨_,h⟩,e⟩
      exact ⟨⟨e,h⟩,e.symm ▸ ne⟩
    · rintro ⟨⟨e,h⟩,_⟩
      exact ⟨⟨e ▸ legal,h⟩,e⟩
  have card : ({x,y} : Finset _).card = 2 := by simp [ne]
  have sub : ({x,y} : Finset _) ⊆ X.U := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have h := a.with_reserve card.le sub (mem_insert_self x {y}) lt
  rw [eq,decay,card,div_pow,div_right_comm, sq (X.size i),
    mul_div_cancel_right₀ _ (a.size_pos lt.le).ne'] at h
  exact h

theorem tiny_pair : t/(n:ℝ)^5 ≤ 1/(n:ℝ)^2 := by
  apply (div_le_div_of_nonneg_right a.t_le (by positivity : (0:ℝ) ≤ n^5)).trans
  have hn := a.large
  field_simp
  exact one_le_pow₀ a.one

theorem single (lt : i < m) (x : Fin n) : ν.pr (fun w => w i = x) ≤ 2*K/n := by
  have hit := a.point_le lt known_true x
  simp only [true_and,Law.pr_true,mul_one] at hit
  have tiny : t/(n:ℝ)^5 ≤ K/n := by
    apply a.tiny_pair.trans
    apply le_trans _ (div_le_div_of_nonneg_right a.unit a.large.le)
    exact div_le_div_of_nonneg_left zero_le_one a.large (by nlinarith only [a.one])
  apply hit.trans
  rw [mul_div_assoc]
  linarith only [tiny]

theorem rare (lt : i < m) (x : Fin n) :
    price ν t (fun w => w i = x) ≤ 3*K*t/n^2 := by
  have h := mul_le_mul_of_nonneg_left (a.single lt x) (div_nonneg a.tp.le a.large.le)
  have h' := mul_le_mul_of_nonneg_right a.unit (div_nonneg a.tp.le (sq_nonneg (n:ℝ)))
  unfold price
  apply (add_le_add h (by simpa only [one_mul] using h')).trans
  exact le_of_eq (by ring)

theorem pair (lt : j < i) (endlt : i < m) (x y : Fin n) :
    ν.pr (fun w => w j = x ∧ w i = y) ≤ 3*K^2/n^2 := by
  have h := a.point_le endlt ((known_hit j (· = x)).earlier lt) y
  have e := mul_le_mul_of_nonneg_left (a.single (lt.trans endlt) x) (div_nonneg a.kp.le a.large.le)
  have f : t/(n:ℝ)^5 ≤ K^2/n^2 :=
    a.tiny_pair.trans (div_le_div_of_nonneg_right (one_le_pow₀ a.unit) (by positivity))
  exact (h.trans (add_le_add e f)).trans (le_of_eq (by ring))

end Model
end TreePacking743.Row

/- Near-uniform probabilities for the two ordered endpoints of every
forest edge, with no restriction on the gap in the step order. -/

namespace TreePacking743.Row.Model
open Finset
open scoped Classical

variable {n m b i j : ℕ} {X : Row n} {p K t : ℝ} {x y : Fin n}
  {ν : Law (History (Fin n))} (a : X.Model m b p K t ν)
include a

theorem saved (lt : j < m) (hx : x ∈ X.U) (hy : y ∈ X.U) (ne : x ≠ y) :
    |ν.pr (X.stay (fun w => w j = x) {y} (j+1)) - X.size (j+1)/(X.size 0)^2| ≤
      237*K^3*t/n^2 := by
  have difference : |X.size j/(X.size 0)^2 - X.size (j+1)/(X.size 0)^2| ≤ K^3*t/n^2 := by
    rw [← sub_div,X.size_succ,sub_sub_cancel,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(X.size 0)^2),
      ← one_pow 2,← div_pow]
    apply (pow_le_pow_left₀ (by have := a.size_pos (Nat.zero_le _); positivity)
      (a.reciprocal (Nat.zero_le _)) 2).trans
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_right₀ a.unit (by decide : 2 ≤ 3)).trans
      (le_mul_of_one_le_right (pow_nonneg a.kp.le _) a.min)
  apply (abs_sub_le _ _ _).trans ((add_le_add (a.reserved lt hx hy ne) difference).trans ?_)
  exact le_of_eq (by ring)

theorem kept (lt : j < i) (endle : i ≤ m) (hx : x ∈ X.U) (hy : y ∈ X.U) (ne : x ≠ y) :
    |ν.pr (X.stay (fun w => w j = x) {y} i) - X.size i/(X.size 0)^2| ≤ 342*K^3*t/n^2 := by
  have h := a.survival (known_hit j (· = x)) (show ({y} : Finset _).card ≤ 2 by simp) lt endle
  have u := h.trans (mul_le_mul_of_nonneg_left (a.rare (lt.trans_le endle) x) (by positivity))
  obtain ⟨lo,hi⟩ := a.decay_unit lt endle ({y} : Finset _).card
  have v := (mul_le_of_le_one_right (abs_nonneg _) hi).trans
    (a.saved (lt.trans_le endle) hx hy ne)
  rw [← abs_of_nonneg lo,← abs_mul,sub_mul] at v
  have cancel : X.size (j+1)/(X.size 0)^2 * X.decay ({y} : Finset _).card (j+1) i =
      X.size i/(X.size 0)^2 := by
    rw [decay,card_singleton,pow_one]
    have := a.size_pos (le_trans lt endle)
    field_simp
  rw [cancel] at v
  apply (abs_sub_le _ _ _).trans ((add_le_add u v).trans ?_)
  exact le_of_eq (by ring)

theorem edge (parent : X.P.child j i) (endlt : i < m) (hx : x ∈ X.U)
    (hy : y ∈ X.U) (adj : X.G.Adj x y) :
    |ν.pr (fun w => w j = x ∧ w i = y) - 1/(p*(X.size 0)^2)| ≤ 348*K^4*t/n^3 := by
  obtain ⟨lt,eq⟩ := parent
  let E := X.stay (fun w => w j = x) {y} i
  let H := fun w : History (Fin n) => w j = x ∧ w i = y
  have known : Known i E := X.known_stay {y} ((known_hit j (· = x)).earlier lt)
  have legal : ν.pr (fun w => E w ∧ w i = y) = ν.pr H := by
    apply ν.pr_congr
    intro w hw
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,singleton_subset_iff.mpr ?_⟩,h.2⟩⟩
    rw [← h.2]
    exact (a.stable w hw m le_rfl).valid.mem endlt
  have active : ν.pr (fun w => E w ∧ X.active i y w) = ν.pr E := by
    apply ν.pr_congr
    intro w _
    refine ⟨And.left,fun h => ⟨h,fun _ => ?_⟩⟩
    rw [eq,h.1,mem_N]; exact adj.symm
  have point := a.point endlt known y (fun _ _ h => h.2 (mem_singleton_self _))
  rw [active,legal,rate,eq,if_neg lt.ne] at point
  have hk := a.kp
  have pc : price ν t E ≤ 3*K*t/n^2 :=
    (a.cost (E := fun w => w j = x) (fun _ _ h => h.1)).trans (a.rare (lt.trans endlt) x)
  have u : |p*X.size i*ν.pr H - ν.pr E| ≤ 6*K^3*t/n^2 := by
    apply point.trans
    apply (mul_le_mul_of_nonneg_left pc (by positivity : 0 ≤ 2*K)).trans
    rw [show 2*K*(3*K*t/n^2) = 6*K^2*t/n^2 by ring]
    have := a.tp
    gcongr
    · exact a.unit
    · decide
  have v := a.kept lt endlt.le hx hy adj.ne
  have comb : |p*X.size i * ν.pr H - X.size i/(X.size 0)^2| ≤ 348*K^3*t/n^2 := by
    apply (abs_sub_le _ _ _).trans ((add_le_add u v).trans ?_)
    exact le_of_eq (by ring)
  have id : p*X.size i * ν.pr H - X.size i/(X.size 0)^2 =
      (ν.pr H - 1/(p*(X.size 0)^2)) * (p*X.size i) := by
    have := a.pos
    have := a.size_pos (Nat.zero_le m)
    field_simp
  rw [id,abs_mul,abs_of_pos (mul_pos a.pos (a.size_pos endlt.le))] at comb
  apply (unscale_error a.large hk (a.mass endlt.le) comb).trans
  exact le_of_eq (by ring)

end TreePacking743.Row.Model

/- A joint upper bound for three specified vertex images. -/

namespace TreePacking743.Row.Model
open Finset
open scoped Classical

variable {n m b i j k : ℕ} {X : Row n} {p K t : ℝ} {ν : Law (History (Fin n))}
  (a : X.Model m b p K t ν)
include a

theorem two (hi : i < m) (hj : j < m) (ne : i ≠ j) (x y : Fin n) :
    ν.pr (fun w => w i = x ∧ w j = y) ≤ 3*K^2/n^2 := by
  rcases ne.lt_or_gt with h|h
  · exact a.pair h hj x y
  · simpa only [and_comm] using a.pair h hi y x

theorem last (lt : i < k) (jt : j < k) (ne : i ≠ j) (hk : k < m) (x y z : Fin n) :
    ν.pr (fun w => (w i = x ∧ w j = y) ∧ w k = z) ≤ 4*K^3/n^3 := by
  have h := a.point_le hk (((known_hit i (· = x)).earlier lt).and
    ((known_hit j (· = y)).earlier jt)) z
  have e := mul_le_mul_of_nonneg_left (a.two (lt.trans hk) (jt.trans hk) ne x y)
    (div_nonneg a.kp.le a.large.le)
  have f : t/(n:ℝ)^5 ≤ K^3/n^3 := by
    apply (div_le_div_of_nonneg_right a.t_le (by positivity : (0:ℝ) ≤ n^5)).trans
    apply le_trans _ (div_le_div_of_nonneg_right (one_le_pow₀ a.unit) (by positivity : 0 ≤ (n:ℝ)^3))
    have hn := a.large
    field_simp
    exact a.one
  exact (h.trans (add_le_add e f)).trans (le_of_eq (by ring))

theorem triple (hi : i < m) (hj : j < m) (hk : k < m) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x y z : Fin n) :
    ν.pr (fun w => w i = x ∧ w j = y ∧ w k = z) ≤ 4*K^3/n^3 := by
  rcases lt_trichotomy (max i j) k with h|h|h
  · simpa only [and_assoc] using a.last (by omega) (by omega) ij hk x y z
  · omega
  · rcases lt_or_gt_of_ne ij with lt|lt
    · simpa only [and_assoc,and_left_comm,and_comm] using a.last lt (by omega) ik hj x z y
    · simpa only [and_assoc,and_left_comm,and_comm] using a.last lt (by omega) jk hi y z x

end TreePacking743.Row.Model

/- Testing the final unused set against many fixed sets and the weighted
neighborhoods of all its members. -/

namespace TreePacking743.Row
open Finset
open scoped Classical

variable {n m b i : ℕ} {X : Row n} {p K ξ ε D : ℝ} {W : ℕ → ℝ}
  {w : History (Fin n)} {ν : Law (History (Fin n))}

def Accurate (X : Row n) (m : ℕ) (t : ℝ) (S : Finset (Finset (Fin n)))
    (w : History (Fin n)) : Prop :=
  ∀ T ∈ S, |((X.avail m w ∩ T).card:ℝ) - share X.U T * X.size m| ≤ t

def Light (X : Row n) (m : ℕ) (W : ℕ → ℝ) (p K t : ℝ)
    (w : History (Fin n)) : Prop :=
  ∀ y ∈ X.avail m w, (∑ i ∈ range m, W i * observe (X.N y) i w) ≤
    p*(∑ i ∈ range m, W i) + 3*K*t

namespace Setup
variable (s : X.Setup m b p K ξ ε D)
include s

theorem test_all {T : Finset (Fin n)}
    (prior : ∀ j ≤ m, X.Stable p K (tolerance n ξ ε K j) j w)
    (ok : ∀ j ≤ m, X.Quiet ε j T w) (le : i ≤ m) :
    |((X.avail i w ∩ T).card:ℝ) - share X.U T*(X.avail i w).card| ≤ tolerance n ξ ε K i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    refine s.test le (prior i le).valid (fun j hj => prior j (hj.le.trans le))
      T ?_ (fun j hj => ih j hj (hj.le.trans le)) (ok i le)
    rw [share.scale,sub_self,abs_zero]
    exact mul_nonneg s.err s.large.le

theorem test_family {S : Finset (Finset (Fin n))} (small : S.card ≤ n^6) :
    (X.path m).Likely (1/(n:ℝ)^26) (fun w => ∀ T ∈ S, ∀ j ≤ m, X.Quiet ε j T w) := by
  have h := Law.likely_all S (fun T w => ∀ j ∈ range (m+1), X.Quiet ε j T w)
    (fun T _ => Law.likely_all (range (m+1)) (fun j => X.Quiet ε j T)
      (fun j hj => s.quiet (Nat.lt_succ_iff.mp (mem_range.mp hj)) T))
  apply h.weaken _ (fun _ _ e T ht j hj => e T ht j (mem_range.mpr (by omega)))
  have hn := s.large
  have hm : ((range (m+1)).card:ℝ) ≤ 2*n := by
    rw [card_range,Nat.cast_add,Nat.cast_one]
    have u : (m:ℝ) ≤ n := by exact_mod_cast s.length
    linarith only [u,s.two]
  have sc : (S.card:ℝ) ≤ (n:ℝ)^6 := by exact_mod_cast small
  apply (mul_le_mul sc (mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ 2/(n:ℝ)^40 + 2/n^40)) (by positivity) (by positivity)).trans
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) s.two 7]

theorem light (stable : ∀ j ≤ m, X.Stable p K (ceiling ξ ε K*n) j w)
    (quiet : X.WeightTest m ε W w) (hw : ∀ i < m, 0 ≤ W i)
    (sum : ∑ i ∈ range m, W i ≤ n) : X.Light m W p K (ceiling ξ ε K*n) w := by
  intro y hy
  let t := ceiling ξ ε K*n
  have point (i) (hi : i ∈ range m) :
      W i * X.process.step i (observe (X.N y) i) w ≤ W i * (p + K*(t+t)/n) := by
    have ok := stable i (mem_range.mp hi).le
    apply mul_le_mul_of_nonneg_left _ (hw i (mem_range.mp hi))
    rw [ok.observation]
    exact sub_le_iff_le_add'.mp
      (abs_le.mp (ok.unused (X.mono (mem_range.mp hi).le w hy))).2
  have upper := sum_le_sum point
  rw [← sum_mul,mul_add] at upper
  have hk : 0 < K := zero_lt_one.trans_le s.unit
  have ht : 0 ≤ t := (stable m le_rfl).err
  have mean := mul_le_mul_of_nonneg_right sum (by positivity : 0 ≤ K*(t+t)/n)
  rw [mul_div_cancel₀ _ s.large.ne'] at mean
  have e := (abs_le.mp (quiet y)).2.trans s.enough
  rw [Kernel.scaled_err] at e
  simp only [Kernel.noise,mul_sub,sum_sub_distrib] at e
  unfold t at mean upper ht
  linarith only [upper,mean,e,mul_le_mul_of_nonneg_right s.unit ht]

end Setup
end TreePacking743.Row

/- A single law giving all the tests and marginals for a row.
Additional events of sufficiently high probability can be imposed. -/

namespace TreePacking743.Row.Setup
open Finset
open scoped Classical

variable {n m b : ℕ} {X : Row n} {p K ξ ε D : ℝ} {W : ℕ → ℝ}
  {S : Finset (Finset (Fin n))} (s : X.Setup m b p K ξ ε D)
include s

theorem extra (hi : 3 ≤ (n:ℝ)) (hw : ∀ i < m, 0 ≤ W i) (hd : ∀ i < m, W i ≤ D)
    (sum : ∑ i ∈ range m, W i ≤ n) (small : S.card ≤ n^6)
    {A : History (Fin n) → Prop} (aux : (X.path m).Likely (1/(n:ℝ)^26) A) :
    (X.path m).Likely (1/(n:ℝ)^25) (fun w => (∀ T ∈ S, ∀ j ≤ m, X.Quiet ε j T w) ∧
      X.WeightTest m ε W w ∧ A w) := by
  let z := fun _ : ℕ => X.start
  have per (y : Fin n) : (X.path m).Likely (2/(n:ℝ)^40)
      (fun w => |X.process.err (Kernel.scaled W (observe (X.N y))) m w| ≤ ε*n) := by
    have a := X.process.scaled_bounded (X := observe (X.N y)) z hw
      (fun i _ => obs_known _ i) (fun _ _ _ => ⟨flag_nonneg _,flag_le_one _⟩)
    exact a.likely z le_rfl s.budget hd (by rwa [one_mul])
  have h := (s.test_family small).and ((Law.likely_finite _ per).and aux)
  apply h.weaken _ (fun _ _ g => g)
  have hn := s.large
  rw [Fintype.card_fin]
  field_simp
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hi 13
  linarith only [g,mul_le_mul_of_nonneg_right hi (pow_nonneg hn.le 13)]

theorem sample (large : 3 ≤ (n:ℝ)) (d : Diet X.G X.U p (ξ*n)) (count : 1 ≤ ε*n)
    (hw : ∀ i < m, 0 ≤ W i) (hd : ∀ i < m, W i ≤ D)
    (sum : ∑ i ∈ range m, W i ≤ n) (small : S.card ≤ n^6)
    {A : History (Fin n) → Prop} (aux : (X.path m).Likely (1/(n:ℝ)^26) A) :
    ∃ ν, X.Model m b p K (ceiling ξ ε K*n) ν ∧ ∀ w ∈ ν.supp,
      X.Accurate m (ceiling ξ ε K*n) S w ∧ X.Light m W p K (ceiling ξ ε K*n) w ∧ A w := by
  have hn := s.large
  have hi := s.two
  have less : 1/(n:ℝ)^25 + 1/(n:ℝ)^25 < 1 := by
    rw [← add_div,div_lt_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hi 25]
  obtain ⟨ν,h,f⟩ := Kernel.restrict (s.calm.and (s.extra large hw hd sum small aux)) less
  have low := count.trans s.enough
  have cap : 2*(1/(n:ℝ)^25 + 1/(n:ℝ)^25) ≤ (ceiling ξ ε K*n)/n^5 := by
    apply le_trans _ (div_le_div_of_nonneg_right low (by positivity : (0:ℝ) ≤ n^5))
    rw [← add_div]
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hi 20]
  have fixed (z) (hz : z ∈ ν.supp) := fun j (le : j ≤ m) =>
    s.fixed d (h.follows z hz) (f z hz).1 le
  refine ⟨ν,⟨⟨h.follows,fun i lt g hg rangeG => (h.step i lt g hg rangeG).trans cap⟩,
    fixed,s.jump.trans s.enough,s.late.trans s.enough,low,s.length⟩,?_⟩
  intro w hw'
  obtain ⟨calm,ok,light,hit⟩ := f w hw'
  refine ⟨?_,s.light (fixed w hw') light hw sum,hit⟩
  intro T ht
  rw [← (fixed w hw' m le_rfl).valid.size]
  exact (s.test_all (fun _ => s.safe d (h.follows w hw') calm) (ok T ht) le_rfl).trans (s.tol le_rfl)

end TreePacking743.Row.Setup

/- Pad a listing by isolated vertices. This permits a prescribed number
of labels to remain unused without changing the embedded edges. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

namespace Parents
variable (P : Parents) {i m r b : ℕ}

def pad (r : ℕ) : Parents where
  prev j := if j < r then P.prev j else j
  le j := by split; exact P.le _; exact le_rfl

theorem pad_early (lt : i < r) : (P.pad r).prev i = P.prev i := if_pos lt

theorem pad_late (le : r ≤ i) : (P.pad r).prev i = i := if_neg le.not_gt

theorem pad_kids (le : r ≤ m) (i : ℕ) :
    (P.pad r).kids m i = P.kids r i := by
  ext j
  by_cases lt : j < r
  · simp only [mem_kids,P.pad_early lt,lt,lt.trans_le le]
  · rw [mem_kids,mem_kids,P.pad_late (le_of_not_gt lt)]
    exact ⟨fun h => (h.2.1.ne h.2.2.symm).elim,fun h => (lt h.1).elim⟩

theorem pad_jump (le : r ≤ m) (b : ℕ) : (P.pad r).late m b = P.late r b := by
  ext j
  by_cases lt : j < r
  · simp only [mem_late,P.pad_early lt,lt,lt.trans_le le]
  · rw [mem_late,mem_late,P.pad_late (le_of_not_gt lt)]
    exact ⟨fun h => (Nat.not_lt_of_le (Nat.le_add_right j b) h.2).elim,
      fun h => (lt h.1).elim⟩

end Parents

namespace Listing
variable {n m : ℕ} {V : Type} [Fintype V] {T : SimpleGraph V}
  (L : Listing T) {G : SimpleGraph (Fin n)} {x : Fin n} {w : History (Fin n)}

noncomputable def walk (G : SimpleGraph (Fin n)) (x : Fin n) : Row n where
  G := G
  U := univ
  P := L.order.pad (Fintype.card V)
  start := x

def image (z : History (Fin n)) (u : V) : Fin n := z (L.pos u)

theorem child {a b : V} (e : L.order.child (L.pos a) (L.pos b)) :
    (L.walk G x).P.child (L.pos a) (L.pos b) :=
  ⟨e.1,(L.order.pad_early (L.bound _)).trans e.2⟩

theorem injective (size : Fintype.card V ≤ m) (h : (L.walk G x).Valid m w) :
    Function.Injective (L.image w) :=
  fun u v eq => L.inj (h.inj (show L.pos u < m from (L.bound u).trans_le size)
    (show L.pos v < m from (L.bound v).trans_le size) eq)

theorem old (size : Fintype.card V ≤ m) (u : V) : L.image w u ∉ (L.walk G x).avail m w :=
  (L.walk G x).used_ne ((L.bound u).trans_le size) w

theorem mapped (size : Fintype.card V ≤ m) (h : (L.walk G x).Valid m w) :
    T.map (L.image w) ≤ G := by
  have good (a b) (e : L.order.child (L.pos a) (L.pos b)) :
      G.Adj (L.image w a) (L.image w b) := by
    let X := L.walk G x
    have c : X.P.child (L.pos a) (L.pos b) := L.child e
    have hit := h _ ((L.bound b).trans_le size)
    rw [Row.mem_pool] at hit
    have ne : X.P.prev (L.pos b) < L.pos b := c.2.symm ▸ c.1
    have go := hit.2 ne
    rw [c.2,X.mem_N] at go
    exact go.symm
  intro u v edge
  obtain ⟨_,a,b,e,rfl,rfl⟩ := (map_adj' _ _ _ _).mp edge
  exact ((L.adj a b).mp e).elim (good a b) fun z => (good b a z).symm

@[simp] theorem start_size (G : SimpleGraph (Fin n)) (x : Fin n) :
    (L.walk G x).size 0 = n := by simp [Row.size,walk]

end Listing
end TreePacking743

/- Count the image of an injective graph placement using ordered edges. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

namespace Image
variable {V : Type} [Fintype V] {n : ℕ} {T : SimpleGraph V} [DecidableRel T.Adj]

theorem degree (f : V ↪ Fin n) (v : V) :
    ((T.map f).degree (f v)) = T.degree v := by
  have eq : (T.map f).neighborFinset (f v) = (T.neighborFinset v).image f := by
    ext x
    rw [mem_neighborFinset,map_adj,mem_image]
    constructor
    · rintro ⟨a,b,h,e,hb⟩
      obtain rfl := f.injective e
      exact ⟨b,by simpa using h,hb⟩
    · rintro ⟨b,h,e⟩
      exact ⟨v,b,by simpa using h,rfl,e⟩
  rw [← card_neighborFinset_eq_degree,eq,card_image_of_injective _ f.injective,
    card_neighborFinset_eq_degree]

theorem isolated {f : V → Fin n} {x : Fin n} (h : ∀ v, f v ≠ x) :
    (T.map f).degree x = 0 := by
  rw [← card_neighborFinset_eq_degree,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨_,v,_,_,e,_⟩ := (map_adj' f T x y).mp (by simpa using hy)
  exact h v e

theorem max_degree (f : V ↪ Fin n) (x : Fin n) :
    (T.map f).degree x ≤ T.maxDegree := by
  by_cases h : ∃ v, f v = x
  · obtain ⟨v,rfl⟩ := h
    rw [degree]
    exact T.degree_le_maxDegree v
  · rw [isolated (not_exists.mp h)]; exact Nat.zero_le _

theorem dart (T : SimpleGraph V) [DecidableRel T.Adj] (f : V ↪ Fin n) (x y : Fin n) :
    flag ((T.map f).Adj x y) = ∑ d : T.Dart, flag (f d.fst = x ∧ f d.snd = y) := by
  by_cases h : (T.map f).Adj x y
  · rw [flag_true h]
    obtain ⟨a,b,e,rfl,rfl⟩ := (map_adj f T x y).mp h
    let d : T.Dart := ⟨(a,b),e⟩
    rw [sum_eq_single d]
    · exact (flag_true ⟨rfl,rfl⟩).symm
    · intro u _ ne
      apply flag_false
      rintro ⟨eq,eq'⟩
      apply ne
      exact Dart.ext _ _ (Prod.ext (f.injective eq) (f.injective eq'))
    · simp
  · rw [flag_false h]
    symm
    apply sum_eq_zero
    intro d _
    exact flag_false fun e => h ((map_adj f T x y).mpr ⟨_,_,d.adj,e.1,e.2⟩)

theorem wedge {f : V ↪ Fin n} {x y z : Fin n} (ne : y ≠ z)
    (a : (T.map f).Adj x y) (b : (T.map f).Adj x z) :
    ∃ d : T.Dart, ∃ v ∈ T.neighborFinset d.fst, d.snd ≠ v ∧
      f d.fst = x ∧ f d.snd = y ∧ f v = z := by
  obtain ⟨u,v,h,rfl,rfl⟩ := (map_adj f T x y).mp a
  obtain ⟨s,t,g,e,rfl⟩ := (map_adj f T _ z).mp b
  obtain rfl := f.injective e
  exact ⟨⟨(s,v),h⟩,t,by simpa using g,fun q => ne (congrArg f q),rfl,rfl,rfl⟩

end Image
end TreePacking743

/- Edge marginals and double incidences of a random injective image. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

theorem sum_tolerance {I : Type} {s : Finset I} {f : I → ℝ} {q t : ℝ}
    (h : ∀ i ∈ s, |f i - q| ≤ t) : |∑ i ∈ s, f i - s.card*q| ≤ s.card*t := by
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  exact (sum_le_sum h).trans (by rw [sum_const,nsmul_eq_mul])

namespace Law
variable {V Ω : Type} [Fintype V] {n : ℕ} {T : SimpleGraph V} [DecidableRel T.Adj]
  {μ : Law Ω} {f : Ω → V → Fin n} {x y z : Fin n} {q t D : ℝ}

theorem edge_image (inj : ∀ w ∈ μ.supp, Function.Injective (f w))
    (edge : ∀ a b, T.Adj a b → |μ.pr (fun w => f w a = x ∧ f w b = y) - q| ≤ t) :
    |μ.pr (fun w => (T.map (f w)).Adj x y) - Fintype.card T.Dart * q| ≤
      Fintype.card T.Dart * t := by
  have id : μ.pr (fun w => (T.map (f w)).Adj x y) =
      ∑ d : T.Dart, μ.pr (fun w => f w d.fst = x ∧ f w d.snd = y) := by
    unfold pr
    rw [← μ.sum _ (fun (d : T.Dart) w => flag (f w d.fst = x ∧ f w d.snd = y))]
    exact μ.congr fun w hw => Image.dart T ⟨f w,inj w hw⟩ x y
  rw [id,← card_univ]
  exact sum_tolerance fun d _ => edge _ _ d.adj

theorem wedge_image (T : SimpleGraph V) [DecidableRel T.Adj]
    (inj : ∀ w ∈ μ.supp, Function.Injective (f w)) (ne : y ≠ z)
    (deg : (T.maxDegree:ℝ) ≤ D) (pos : 0 ≤ t)
    (triple : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      μ.pr (fun w => f w a = x ∧ f w b = y ∧ f w c = z) ≤ t) :
    μ.pr (fun w => (T.map (f w)).Adj x y ∧ (T.map (f w)).Adj x z) ≤
      Fintype.card T.Dart * (D*t) := by
  let A (d : T.Dart) (c : V) (w : Ω) := d.snd ≠ c ∧
    f w d.fst = x ∧ f w d.snd = y ∧ f w c = z
  have per (d : T.Dart) (_ : d ∈ univ) :
      μ.pr (fun w => ∃ c ∈ T.neighborFinset d.fst, A d c w) ≤ D*t := by
    apply (μ.pr_union _ (A d)).trans
    have hi : ((T.neighborFinset d.fst).card:ℝ) ≤ D := by
      rw [card_neighborFinset_eq_degree]
      exact le_trans (Nat.cast_le.mpr (T.degree_le_maxDegree _)) deg
    apply le_trans _ (mul_le_mul_of_nonneg_right hi pos)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro c hc
    by_cases e : d.snd = c
    · simpa [A,e,pr,μ.const] using pos
    · have h : T.Adj d.fst c := by simpa using hc
      apply le_trans _ (triple _ _ _ d.adj.ne h.ne e)
      exact μ.pr_mono fun _ _ u => u.2
  have all := μ.pr_union univ (fun d w => ∃ c ∈ T.neighborFinset d.fst, A d c w)
  have bound := all.trans (sum_le_sum per)
  rw [sum_const,nsmul_eq_mul,card_univ] at bound
  apply le_trans _ bound
  apply μ.pr_mono
  intro w hw e
  let g : V ↪ Fin n := ⟨f w,inj w hw⟩
  obtain ⟨d,c,hc,hit⟩ := Image.wedge (T := T) (f := g) ne e.1 e.2
  exact ⟨d,mem_univ _,c,hc,hit⟩

end Law
end TreePacking743

/- Transfer the step-indexed marginals to edges and wedges of the guest graph. -/

namespace TreePacking743.Listing
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] {T : SimpleGraph V} {n m b : ℕ}
  {G : SimpleGraph (Fin n)} {x : Fin n} {L : Listing T} {p K t D : ℝ}
  {ν : Law (History (Fin n))} (size : Fintype.card V ≤ m)
  (a : (L.walk G x).Model m b p K t ν)

include size a

theorem support {w : History (Fin n)} (h : w ∈ ν.supp) : Function.Injective (L.image w) :=
  L.injective size (a.stable w h m le_rfl).valid

theorem ordered {u v : Fin n} (e : G.Adj u v) (s r : V) (adj : T.Adj s r) :
    |ν.pr (fun w => L.image w s = u ∧ L.image w r = v) - 1/(p*n^2)| ≤ 348*K^4*t/n^3 := by
  rcases (L.adj s r).mp adj with h|h
  · simpa only [start_size,image] using a.edge (L.child h) ((L.bound _).trans_le size)
      (mem_univ u) (mem_univ v) e
  · have z := a.edge (L.child h) ((L.bound _).trans_le size) (mem_univ v) (mem_univ u) e.symm
    rw [start_size] at z
    simpa only [image,and_comm] using z

theorem edge [DecidableRel T.Adj] {u v : Fin n} (e : G.Adj u v) :
    |ν.pr (fun w => (T.map (L.image w)).Adj u v) -
      Fintype.card T.Dart * (1/(p*n^2))| ≤ Fintype.card T.Dart * (348*K^4*t/n^3) :=
  Law.edge_image (fun _ h => support size a h) (ordered size a e)

theorem wedge [DecidableRel T.Adj] {u v z : Fin n} (ne : v ≠ z)
    (deg : (T.maxDegree:ℝ) ≤ D) :
    ν.pr (fun w => (T.map (L.image w)).Adj u v ∧ (T.map (L.image w)).Adj u z) ≤
      Fintype.card T.Dart * (D*(4*K^3/n^3)) := by
  have := a.kp
  apply Law.wedge_image T (fun _ h => support size a h) ne deg (by positivity)
  intro s r l sr sl rl
  exact a.triple ((L.bound s).trans_le size) ((L.bound r).trans_le size)
    ((L.bound l).trans_le size) (L.inj.ne sr) (L.inj.ne sl) (L.inj.ne rl) u v z

theorem at_vertex (u : Fin n) (s : V) :
    |ν.pr (fun w => L.image w s = u) - 1/(n:ℝ)| ≤ 236*K^3*t/n^2 := by
  simpa only [start_size,image] using a.vertex ((L.bound s).trans_le size) (mem_univ u)

theorem with_palette {u v : Fin n} (ne : u ≠ v) (s : V) :
    |ν.pr (fun w => L.image w s = u ∧ v ∈ (L.walk G x).avail m w) -
      ((n:ℝ)-m)/n^2| ≤ 342*K^3*t/n^2 := by
  have h := a.kept ((L.bound s).trans_le size) le_rfl (mem_univ u) (mem_univ v) ne
  rw [start_size] at h
  have len : (L.walk G x).size m = (n:ℝ)-m := by simp [Row.size,walk]
  rw [len] at h
  unfold Row.stay at h
  simpa only [image,singleton_subset_iff] using h

end TreePacking743.Listing

/- Weights transported by a placement, including the listing of a guest. -/

namespace TreePacking743
open Finset
open scoped Classical

noncomputable def pushed {V Y : Type} [Fintype V] (W : V → ℝ) (f : V → Y) (y : Y) :=
  ∑ x, W x * flag (f x = y)

namespace pushed
variable {V Y : Type} [Fintype V] {W : V → ℝ} {f : V → Y} {D : ℝ}

theorem nonneg (h : ∀ x, 0 ≤ W x) (f : V → Y) (y : Y) : 0 ≤ pushed W f y :=
  sum_nonneg fun x _ => mul_nonneg (h x) (flag_nonneg _)

theorem at_image (inj : Function.Injective f) (W : V → ℝ) (v : V) :
    pushed W f (f v) = W v := by
  rw [pushed,sum_eq_single v]
  · simp
  · intro x _ ne
    simp [inj.ne ne]
  · simp

theorem zero (W : V → ℝ) {y : Y} (out : ∀ v, f v ≠ y) : pushed W f y = 0 :=
  sum_eq_zero fun v _ => by simp [out v]

theorem cap (inj : Function.Injective f) (hd : 0 ≤ D)
    (le : ∀ v, W v ≤ D) (y : Y) : pushed W f y ≤ D := by
  by_cases h : ∃ v, f v = y
  · obtain ⟨v,rfl⟩ := h
    rw [at_image inj]
    exact le _
  · rw [zero _ (not_exists.mp h)]
    exact hd

theorem test (W : V → ℝ) {s : Finset Y} (cover : ∀ v, f v ∈ s) (g : Y → ℝ) :
    ∑ y ∈ s, pushed W f y * g y = ∑ v, W v * g (f v) := by
  simp only [pushed,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single_of_mem _ (cover v)]
  · simp
  · intro y _ ne
    simp [ne.symm]

theorem total (W : V → ℝ) {s : Finset Y} (cover : ∀ v, f v ∈ s) :
    ∑ y ∈ s, pushed W f y = ∑ v, W v := by
  simpa using test W cover (fun _ => 1)

theorem sum_all [Fintype Y] (W : V → ℝ) (f : V → Y) :
    ∑ y, pushed W f y = ∑ v, W v := total W (fun v => mem_univ (f v))

theorem restricted [Fintype Y] (W : V → ℝ) (f : V → Y) (p : Y → Prop) :
    ∑ y, pushed W f y * flag (p y) = ∑ v, W v * flag (p (f v)) :=
  test W (fun v => mem_univ (f v)) (fun y => flag (p y))

variable {Ω : Type} {μ : Law Ω} {F : Ω → V → Y} {y : Y} {E : Ω → Prop} {q t : ℝ}

theorem average (hw : ∀ x, 0 ≤ W x)
    (h : ∀ x, |μ.pr (fun w => F w x = y ∧ E w) - q| ≤ t) :
    |μ.avg (fun w => pushed W (F w) y * flag (E w)) - (∑ x, W x)*q| ≤
      (∑ x, W x)*t := by
  have eq : μ.avg (fun w => pushed W (F w) y * flag (E w)) =
      ∑ x, W x * μ.pr (fun w => F w x = y ∧ E w) := by
    simp only [pushed,sum_mul,mul_assoc,Law.pr,flag_and]
    rw [μ.sum _ (fun x w => W x * (flag (F w x = y)*flag (E w)))]
    simp only [μ.scale]
  rw [eq,sum_mul,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro x _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw x)]
  exact mul_le_mul_of_nonneg_left (h x) (hw x)

end pushed
end TreePacking743

/- Uniform description of a forest row. The certificate records which
placements realize a given graph, set of unused labels, and parent weights. -/

namespace TreePacking743
open SimpleGraph Finset
open scoped Classical

structure Packet (n : ℕ) where
  cut : SimpleGraph (Fin n)
  palette : Finset (Fin n)
  weight : Fin n → ℝ

structure Job (n : ℕ) where
  darts : ℝ
  mass : ℝ
  steps : ℕ
  cert : Packet n → Prop

namespace Packet
variable {n : ℕ}

def empty (n : ℕ) : Packet n := ⟨⊥,∅,fun _ => 0⟩

noncomputable def load (P : Packet n) (x y : Fin n) :=
  P.weight x * flag (x = y ∨ y ∈ P.palette)

noncomputable def count (G : SimpleGraph (Fin n)) (W : Fin n → ℝ) (y : Fin n) :=
  ∑ u, W u * flag (G.Adj y u)

end Packet

namespace Job
variable {n : ℕ}

noncomputable def fraction (J : Job n) := ((n:ℝ) - J.steps)/n

noncomputable def goal (J : Job n) (x y : Fin n) :=
  J.mass * (if x = y then 1/(n:ℝ) else ((n:ℝ)-J.steps)/n^2)

structure Proper (J : Job n) : Prop where
  darts0 : 0 ≤ J.darts
  darts1 : J.darts ≤ 2*n
  mass0 : 0 ≤ J.mass
  mass1 : J.mass ≤ n
  steps : J.steps ≤ n

structure Sound (J : Job n) (D K p t : ℝ) (G : SimpleGraph (Fin n))
    (S : Finset (Finset (Fin n))) (P : Packet n) : Prop where
  cert : J.cert P
  cut : P.cut ≤ G
  deg : ∀ x, (P.cut.degree x : ℝ) ≤ D
  nonneg : ∀ x, 0 ≤ P.weight x
  cap : ∀ x, P.weight x ≤ D
  total : ∑ x, P.weight x = J.mass
  accuracy : ∀ T ∈ S, |((P.palette ∩ T).card:ℝ) - J.fraction*T.card| ≤ t
  bound : ∀ y ∈ P.palette, Packet.count G P.weight y ≤ p*J.mass + 3*K*t

structure Trial (J : Job n) (D K p t : ℝ) (G : SimpleGraph (Fin n))
    (S : Finset (Finset (Fin n))) (μ : Law (Packet n)) : Prop where
  sound : ∀ P ∈ μ.supp, J.Sound D K p t G S P
  edge : ∀ x y, G.Adj x y →
    |μ.pr (fun P => P.cut.Adj x y) - J.darts*(1/(p*n^2))| ≤ J.darts*(348*K^4*t/n^3)
  wedge : ∀ x y z, y ≠ z →
    μ.pr (fun P => P.cut.Adj x y ∧ P.cut.Adj x z) ≤ J.darts*(D*(4*K^3/n^3))
  load : ∀ x y, |μ.avg (fun P => P.load x y) - J.goal x y| ≤ J.mass*(342*K^3*t/n^2)

def Ready (J : Job n) (D K ε : ℝ) : Prop :=
  ∀ (p ξ : ℝ) (G : SimpleGraph (Fin n)) (S : Finset (Finset (Fin n))),
    let t := Row.ceiling ξ ε K*n
    0 < p → p ≤ 1 → 0 ≤ ξ → (n:ℝ) ≤ K*(p*((n:ℝ)-J.steps)-t) →
      S.card ≤ n^6 → Diet G univ p (ξ*n) → ∃ μ, J.Trial D K p t G S μ

end Job

noncomputable def forestJob {n : ℕ} {V : Type} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (W : V → ℝ) (m : ℕ) : Job n where
  darts := Fintype.card T.Dart
  mass := ∑ x, W x
  steps := m
  cert P := ∃ f : V ↪ Fin n, P.cut = T.map f ∧ P.weight = pushed W f ∧ ∀ x, f x ∉ P.palette

end TreePacking743

/- The outcome of a successful padded walk realizes a forest job. -/

namespace TreePacking743.Listing
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {T : SimpleGraph V}
  {n m b : ℕ} {X : SimpleGraph (Fin n)} {x : Fin n} {L : Listing T} {W : V → ℝ}
  {p K t D : ℝ} {ν : Law (History (Fin n))} {S : Finset (Finset (Fin n))}
  {w : History (Fin n)}

noncomputable def packet (L : Listing T) (W : V → ℝ) (X : SimpleGraph (Fin n)) (x : Fin n)
    (m : ℕ) (w : History (Fin n)) : Packet n where
  cut := T.map (L.image w)
  palette := (L.walk X x).avail m w
  weight := pushed W (L.image w)

theorem step_sum (L : Listing T) (W : V → ℝ) (size : Fintype.card V ≤ m) :
    ∑ i ∈ range m, pushed W L.pos i = ∑ v, W v :=
  pushed.total W fun v => mem_range.mpr ((L.bound v).trans_le size)

theorem packet_count (L : Listing T) (W : V → ℝ) (X : SimpleGraph (Fin n))
    (x : Fin n) (size : Fintype.card V ≤ m) (y : Fin n) (w : History (Fin n)) :
    Packet.count X (L.packet W X x m w).weight y =
      ∑ i ∈ range m, pushed W L.pos i * Row.observe ((L.walk X x).N y) i w := by
  change ∑ u, pushed W (L.image w) u * flag (X.Adj y u) = _
  rw [pushed.restricted W (L.image w) (X.Adj y),
    pushed.test W (fun v => mem_range.mpr ((L.bound v).trans_le size))
      (fun i => Row.observe ((L.walk X x).N y) i w)]
  simp only [Row.observe,Row.mem_N,image,walk]

variable [DecidableRel T.Adj]

theorem packet_sound (size : Fintype.card V ≤ m) (deg : (T.maxDegree:ℝ) ≤ D)
    (hw : ∀ v, 0 ≤ W v) (hd : ∀ v, W v ≤ D)
    (a : (L.walk X x).Model m b p K t ν) (h : w ∈ ν.supp)
    (accuracy : (L.walk X x).Accurate m t S w)
    (light : (L.walk X x).Light m (pushed W L.pos) p K t w) :
    (forestJob T W m).Sound D K p t X S (L.packet W X x m w) := by
  let f : V ↪ Fin n := ⟨L.image w,support size a h⟩
  have valid := (a.stable w h m le_rfl).valid
  refine ⟨⟨f,rfl,rfl,L.old size⟩,L.mapped size valid,
    ?_,
    pushed.nonneg hw _,pushed.cap f.injective ((Nat.cast_nonneg _).trans deg) hd,
    pushed.sum_all W _,?_,?_⟩
  · intro u
    have eq : (L.packet W X x m w).cut.degree u = (T.map f).degree u := by
      rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree,
        ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
      rfl
    rw [eq]
    exact (Nat.cast_le.mpr (Image.max_degree (T := T) f u)).trans deg
  · intro A hA
    have eq : share (L.walk X x).U A * (L.walk X x).size m =
        (forestJob (n := n) T W m).fraction * A.card := by
      simp only [share,walk,univ_inter,card_univ,Fintype.card_fin,Row.size,Job.fraction,forestJob]
      ring
    rw [← eq]
    exact accuracy A hA
  · intro y hy
    rw [packet_count L W X x size]
    have bound := light y hy
    rw [L.step_sum W size] at bound
    exact bound

theorem packet_load (size : Fintype.card V ≤ m) (hw : ∀ v, 0 ≤ W v)
    (a : (L.walk X x).Model m b p K t ν) (u v : Fin n) :
    |ν.avg (fun w => (L.packet W X x m w).load u v) - (forestJob T W m).goal u v| ≤
      (forestJob (n := n) T W m).mass * (342*K^3*t/n^2) := by
  apply pushed.average (F := L.image) (E := fun w => u = v ∨ v ∈ (L.walk X x).avail m w)
    (q := if u = v then 1/(n:ℝ) else ((n:ℝ)-m)/n^2) hw
  intro s
  by_cases ne : u = v
  · simp only [ne,true_or,and_true,if_true]
    apply (at_vertex size a v s).trans
    have hk := a.kp
    have ht := a.tp
    gcongr
    norm_num
  · simp only [ne,false_or,if_false]
    exact with_palette size a ne s

end TreePacking743.Listing

/- Nonspanning forest rows can be sampled in every admissible residual host. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

structure RowBudget (n b : ℕ) (D ε : ℝ) : Prop where
  large : 3 ≤ (n:ℝ)
  cost : Budget n ε 1 D
  pos : 0 < b
  upper : (b:ℝ) ≤ ε*n
  degree : D ≤ ε*b

namespace RowBudget
variable {n b : ℕ} {D ε : ℝ} (r : RowBudget n b D ε)
include r

theorem one : 1 ≤ ε*n := le_trans (by exact_mod_cast r.pos : (1:ℝ) ≤ b) r.upper

theorem late {l k : ℕ} {d : ℝ} (cost : (l:ℝ)*b ≤ d*k)
    (deg : d ≤ D) (size : k ≤ n) : (l:ℝ) ≤ ε*n := by
  have ep := r.cost.pos
  apply le_of_mul_le_mul_right _ (by exact_mod_cast r.pos : (0:ℝ) < b)
  apply cost.trans
  exact (mul_le_mul (deg.trans r.degree) (Nat.cast_le.mpr size)
    (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq (by ring))

end RowBudget

namespace Listing
variable {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {n m b : ℕ} {L : Listing T} {W : V → ℝ} {D K p t ε : ℝ}

theorem trial {X : SimpleGraph (Fin n)} {x : Fin n} {S : Finset (Finset (Fin n))}
    {ν : Law (History (Fin n))} (size : Fintype.card V ≤ m) (deg : (T.maxDegree:ℝ) ≤ D)
    (hw : ∀ v, 0 ≤ W v) (hd : ∀ v, W v ≤ D)
    (a : (L.walk X x).Model m b p K t ν)
    (good : ∀ z ∈ ν.supp, (L.walk X x).Accurate m t S z ∧
      (L.walk X x).Light m (pushed W L.pos) p K t z) :
    (forestJob T W m).Trial D K p t X S (ν.map (L.packet W X x m)) := by
  refine ⟨?_,fun _ _ e => edge size a e,fun _ _ _ ne => wedge size a ne deg,
    packet_load size hw a⟩
  intro P hp
  obtain ⟨w,h,rfl⟩ := (ν.mem_map).mp hp
  exact packet_sound size deg hw hd a h (good w h).1 (good w h).2

theorem ready (r : RowBudget n b D ε) (hk : 1 ≤ K)
    (size : Fintype.card V ≤ m) (mn : m ≤ n) (deg : (T.maxDegree:ℝ) ≤ D)
    (late : ((L.order.late (Fintype.card V) b).card:ℝ) ≤ ε*n)
    (hw : ∀ v, 0 ≤ W v) (hd : ∀ v, W v ≤ D) (mass : ∑ v, W v ≤ n) :
    (forestJob (n := n) T W m).Ready D K ε := by
  intro p ξ G S t hp hp1 hξ slack sc diet
  have nn : 0 < n := by
    have hn : 3 ≤ n := by exact_mod_cast r.large
    omega
  let x : Fin n := ⟨0,nn⟩
  let X := L.walk G x
  have setup : X.Setup m b p K ξ ε D := by
    refine ⟨r.cost,hk,hp,hp1,hξ,mn,?_,r.upper,?_,?_⟩
    · simpa only [X,walk,card_univ,Fintype.card_fin] using
        (show (n:ℝ) ≤ K*(p*((n:ℝ)-m)-Row.ceiling ξ ε K*n) from slack)
    · simpa only [X,walk,Parents.pad_jump _ size] using late
    · intro i _
      change (((L.order.pad (Fintype.card V)).kids m i).card:ℝ) ≤ D
      rw [L.order.pad_kids size]
      exact (Nat.cast_le.mpr (L.branching i)).trans deg
  have count : ∑ i ∈ range m, pushed W L.pos i ≤ n := (L.step_sum W size).le.trans mass
  have all : (X.path m).Likely (1/(n:ℝ)^26) (fun _ => True) := by
    simp only [Law.Likely,Law.pr_compl,Law.pr_true,sub_self]
    positivity
  obtain ⟨ν,a,g⟩ := setup.sample r.large diet r.one
    (fun i _ => pushed.nonneg hw L.pos i)
    (fun i _ => pushed.cap L.inj (zero_le_one.trans r.cost.unit) hd i) count sc all
  exact ⟨_,trial size deg hw hd a (fun z hz => ⟨(g z hz).1,(g z hz).2.1⟩)⟩

end Listing
end TreePacking743

/- A union estimate from individual probabilities and pairwise intersections. -/

namespace TreePacking743.Law
open Finset
open scoped Classical
variable {Ω I : Type} (μ : Law Ω)

theorem pr_or (A B : Ω → Prop) :
    μ.pr (fun w => A w ∨ B w) = μ.pr A + μ.pr B - μ.pr (fun w => A w ∧ B w) := by
  unfold pr
  rw [← μ.add,← μ.sub]
  apply μ.congr
  intro w _
  by_cases a : A w <;> by_cases b : B w <;> norm_num [a,b]

theorem union_estimate {s : Finset I} {A : I → Ω → Prop} {p t u : ℝ}
    (size : s.card ≤ 4) (u0 : 0 ≤ u)
    (one : ∀ i ∈ s, |μ.pr (A i) - p| ≤ t)
    (two : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ.pr (fun w => A i w ∧ A j w) ≤ u) :
    |μ.pr (fun w => ∃ i ∈ s, A i w) - s.card*p| ≤ s.card*(t+4*u) := by
  induction s using Finset.induction_on with
  | empty => simp [pr,μ.const]
  | @insert i s out ih =>
    rw [card_insert_of_notMem out] at size
    have sub := subset_insert i s
    have v := ih (by omega) (fun j hj => one j (sub hj))
      (fun j hj k hk => two j (sub hj) k (sub hk))
    let B (w : Ω) := ∃ j ∈ s, A j w
    have e : μ.pr (fun w => A i w ∧ B w) ≤ 4*u := by
      have both (j) (hj : j ∈ s) := two i (mem_insert_self ..) j (sub hj) (ne_of_mem_of_not_mem hj out).symm
      have total := (μ.pr_union s (fun j w => A i w ∧ A j w)).trans (sum_le_sum both)
      rw [sum_const,nsmul_eq_mul] at total
      apply le_trans _ (total.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.card ≤ 4 by omega)) u0))
      apply μ.pr_mono
      rintro w _ ⟨h,j,hj,a⟩
      exact ⟨j,hj,h,a⟩
    have eq : (fun w => ∃ j ∈ insert i s, A j w) = fun w => A i w ∨ B w := by
      funext w
      simp [B]
    rw [eq,μ.pr_or,card_insert_of_notMem out,Nat.cast_add,Nat.cast_one,_root_.abs_le]
    change |μ.pr B - s.card*p| ≤ _ at v
    constructor <;> linarith only [e,μ.pr_nonneg (fun w => A i w ∧ B w),_root_.abs_le.mp v,
      _root_.abs_le.mp (one i (mem_insert_self ..)),u0]

end TreePacking743.Law

/- Weighted common-neighbor counts and their exact change under edge removal. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

noncomputable def bundle (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  univ.filter fun x => ∀ y ∈ R, G.Adj y x

noncomputable def ink (A : Finset (Fin n)) (x : Fin n) := flag (x ∈ A)

noncomputable def tally (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (W : Fin n → ℝ) :=
  ∑ x ∈ bundle G R, W x

def Four (G : SimpleGraph (Fin n)) (p t : ℝ) : Prop :=
  ∀ R : Finset (Fin n), R.card ≤ 4 → |((bundle G R).card:ℝ) - p^R.card*n| ≤ t

namespace Survey
variable {G H : SimpleGraph (Fin n)} {W : Fin n → ℝ} {R : Finset (Fin n)}
  {x y z : Fin n} {p t : ℝ}

@[simp] theorem mem : x ∈ bundle G R ↔ ∀ y ∈ R, G.Adj y x := by simp [bundle]

@[simp] theorem empty (G : SimpleGraph (Fin n)) : bundle G ∅ = univ := by ext; simp

@[simp] theorem one (G : SimpleGraph (Fin n)) (x : Fin n) :
    bundle G {x} = G.neighborFinset x := by ext; simp

@[simp] theorem two (G : SimpleGraph (Fin n)) (x y : Fin n) :
    bundle G {x,y} = G.neighborFinset x ∩ G.neighborFinset y := by ext; simp

theorem top (R : Finset (Fin n)) : bundle ⊤ R = univ \ R := by
  ext u
  simp [ne_comm]

theorem full (R : Finset (Fin n)) : ((bundle ⊤ R).card:ℝ) = (n:ℝ) - R.card := by
  rw [top,card_sdiff_of_subset (subset_univ _),card_univ,
    Nat.cast_sub (card_le_univ _),Fintype.card_fin]

theorem diet (h : Four G p t) : Diet G univ p t := by
  constructor
  · intro v
    simpa using h {v} (by simp)
  · intro v u ne
    simpa [ne] using h {v,u} (by simp [ne])

theorem ink_tally (G : SimpleGraph (Fin n)) (R A : Finset (Fin n)) :
    tally G R (ink A) = ((bundle G R ∩ A).card:ℝ) := by
  unfold tally ink
  rw [flag_sum]
  congr 2

@[simp] theorem plain (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) :
    tally G R (ink univ) = ((bundle G R).card:ℝ) := by simp [ink_tally]

theorem single (G : SimpleGraph (Fin n)) (x : Fin n) (W : Fin n → ℝ) :
    tally G {x} W = Packet.count G W x := by
  unfold Packet.count
  simp only [tally,one,mul_comm _ (flag _)]
  rw [filter_sum_flag]
  congr 1
  ext; simp

theorem monotone (le : G ≤ H) (R : Finset (Fin n)) : bundle G R ⊆ bundle H R :=
  fun _ h => mem.mpr fun _ hy => le (mem.mp h _ hy)

theorem tally_mono (le : G ≤ H) (R : Finset (Fin n)) (h : ∀ x, 0 ≤ W x) :
    tally G R W ≤ tally H R W :=
  sum_le_sum_of_subset_of_nonneg (monotone le R) fun _ _ _ => h _

theorem tally_bound (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (h : ∀ x, 0 ≤ W x)
    (total : ∑ x, W x ≤ n) : tally G R W ≤ n :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => h x)).trans total

def hit (H : SimpleGraph (Fin n)) (R : Finset (Fin n)) (x : Fin n) :=
  ∃ y ∈ R, H.Adj x y

noncomputable def loss (G H : SimpleGraph (Fin n)) (R : Finset (Fin n)) (W : Fin n → ℝ) :=
  ∑ x ∈ bundle G R, W x * flag (hit H R x)

theorem lost (G H : SimpleGraph (Fin n)) (R : Finset (Fin n)) (W : Fin n → ℝ) :
    tally G R W - tally (G \ H) R W = loss G H R W := by
  have eq : bundle (G \ H) R = (bundle G R).filter fun x => ¬ hit H R x := by
    ext x
    simp only [mem,mem_filter,sdiff_adj,hit,not_exists,not_and,forall_and]
    simp only [adj_comm (G := H) (v := x)]
  rw [tally,tally,eq,← filter_sum_flag,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [flag_not]
  ring

theorem loss_nonneg (G H : SimpleGraph (Fin n)) (R : Finset (Fin n)) (h : ∀ x, 0 ≤ W x) :
    0 ≤ loss G H R W :=
  sum_nonneg fun _ _ => mul_nonneg (h _) (flag_nonneg _)

end Survey
end TreePacking743

/- Common scale bounds for one guest. The parameter t is an absolute
error in counts, so it is divided by n in bounds for the mean loss. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {J : Job n} {D K p t : ℝ}

structure Rates (J : Job n) (D K p t : ℝ) : Prop where
  proper : J.Proper
  pos : 0 < (n:ℝ)
  unit : 1 ≤ K
  dense : 1 ≤ K*p
  one : 1 ≤ D
  deg : D ≤ t
  cap : t ≤ n

namespace Job
noncomputable def chance (J : Job n) (p : ℝ) := J.darts*(1/(p*n^2))
noncomputable def shift (J : Job n) := J.darts/n^2
end Job

namespace Rates
variable (a : Rates J D K p t)
include a

theorem kp : 0 < K := zero_lt_one.trans_le a.unit
theorem dp : 0 < D := zero_lt_one.trans_le a.one
theorem tp : 0 < t := a.dp.trans_le a.deg
theorem pp : 0 < p := pos_of_mul_pos_right (zero_lt_one.trans_le a.dense) a.kp.le
theorem target : 1 ≤ t := a.one.trans a.deg

theorem prob : 0 ≤ J.chance p ∧ J.chance p ≤ 2*K/n := by
  have hn := a.pos
  have hp := a.pp
  unfold Job.chance
  refine ⟨mul_nonneg a.proper.darts0 (by positivity),?_⟩
  apply (mul_le_mul_of_nonneg_right a.proper.darts1 (by positivity : 0 ≤ 1/(p*n^2))).trans
  field_simp
  linarith only [a.dense]

theorem edge_err :
    J.darts*(348*K^4*t/n^3) ≤ 696*K^4*t/n^2 := by
  have ht := a.tp
  have hn := a.pos
  apply (mul_le_mul_of_nonneg_right a.proper.darts1 (by positivity : 0 ≤ 348*K^4*t/n^3)).trans
  exact le_of_eq (by field_simp; ring)

theorem wedge_err :
    J.darts*(D*(4*K^3/n^3)) ≤ 8*K^3*D/n^2 := by
  have hd := a.dp
  have hk := a.kp
  have hn := a.pos
  apply (mul_le_mul_of_nonneg_right a.proper.darts1 (by positivity : 0 ≤ D*(4*K^3/n^3))).trans
  exact le_of_eq (by field_simp; ring)

theorem incident {d : ℕ} (size : d ≤ 4) :
    (d:ℝ)*(J.darts*(348*K^4*t/n^3) + 4*(J.darts*(D*(4*K^3/n^3)))) ≤ 3000*K^4*t/n^2 := by
  have hd := a.dp
  have hk := a.kp
  have hn := a.pos
  have ht := a.tp
  have cost : J.darts*(D*(4*K^3/n^3)) ≤ 8*K^4*t/n^2 := by
    apply a.wedge_err.trans
    exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.unit (by decide : 3 ≤ 4)) (by norm_num))
      a.deg hd.le (by positivity)) (by positivity)
  have h := mul_le_mul_of_nonneg_left (add_le_add a.edge_err
    (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 4))) (Nat.cast_nonneg (α := ℝ) d)
  apply h.trans
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast size : (d:ℝ) ≤ 4)
    (by positivity : 0 ≤ 696*K^4*t/n^2 + 4*(8*K^4*t/n^2))).trans
  have pos : 0 ≤ K^4*t/(n:ℝ)^2 := by positivity
  simp only [div_eq_mul_inv] at pos ⊢
  linarith only [pos]

theorem load_err : J.mass*(342*K^3*t/n^2) ≤ 342*K^3*t/n := by
  have ht := a.tp
  have hn := a.pos
  have hk := a.kp
  apply (mul_le_mul_of_nonneg_right a.proper.mass1 (by positivity : 0 ≤ 342*K^3*t/n^2)).trans
  exact le_of_eq (by field_simp)

theorem goal (x y : Fin n) : 0 ≤ J.goal x y ∧ J.goal x y ≤ 1 := by
  have hn := a.pos
  have hm : (J.steps:ℝ) ≤ n := by exact_mod_cast a.proper.steps
  have h : 0 ≤ (n:ℝ)-J.steps := sub_nonneg.mpr hm
  unfold Job.goal
  constructor
  · apply mul_nonneg a.proper.mass0
    split <;> positivity
  apply le_trans _ (mul_div_cancel₀ 1 hn.ne').le
  apply mul_le_mul a.proper.mass1 _ _ hn.le
  · split
    · exact le_rfl
    · field_simp
      linarith only [Nat.cast_nonneg (α := ℝ) J.steps]
  · split <;> positivity

end Rates
end TreePacking743

/- Expected damage to common neighborhoods in a single round. -/

namespace TreePacking743
open Finset SimpleGraph Survey
open scoped Classical

variable {n : ℕ} {J : Job n} {D K p t : ℝ} {G : SimpleGraph (Fin n)}
  {W : Fin n → ℝ} {R : Finset (Fin n)} {S : Finset (Finset (Fin n))} {μ : Law (Packet n)}

namespace Job.Trial
variable (a : Rates J D K p t) (h : J.Trial D K p t G S μ)
include a h

theorem incidence (few : R.card ≤ 4) (x : Fin n) (hx : x ∈ bundle G R) :
    |μ.pr (fun P => hit P.cut R x) - R.card*J.chance p| ≤ 3000*K^4*t/n^2 := by
  have hk := a.kp
  have hd := a.dp
  have hj := a.proper.darts0
  apply le_trans _ (a.incident few)
  apply μ.union_estimate (A := fun y P => P.cut.Adj x y) few (by positivity)
  · exact fun y hy => h.edge x y (mem.mp hx y hy).symm
  · exact fun y _ z _ e => h.wedge x y z e

theorem expected (few : R.card ≤ 4) (hw : ∀ x, 0 ≤ W x) (total : ∑ x, W x ≤ n) :
    |μ.avg (fun P => loss G P.cut R W) - R.card*J.chance p*tally G R W| ≤
      3000*K^4*t/n := by
  have hn := a.pos
  have ht := a.tp
  unfold loss tally
  rw [μ.sum _ (fun x P => W x*flag (hit P.cut R x)),mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (le_of_eq (show (n:ℝ) * (3000*K^4*t/n^2) = 3000*K^4*t/n by field_simp))
  apply le_trans _ (mul_le_mul_of_nonneg_right (tally_bound G R hw total) (by positivity))
  rw [tally,sum_mul]
  apply sum_le_sum
  intro x hx
  rw [μ.scale,mul_comm _ (W x),← mul_sub,abs_mul,abs_of_nonneg (hw x)]
  exact mul_le_mul_of_nonneg_left (incidence a h few x hx) (hw x)

theorem rough (few : R.card ≤ 4) (hw : ∀ x, 0 ≤ W x) (total : ∑ x, W x ≤ n) :
    μ.avg (fun P => loss G P.cut R W) ≤ 3008*K^4 := by
  have hk := a.kp
  have hn := a.pos
  have lo := (abs_le.mp (expected a h few hw total)).2
  have le0 : 0 ≤ tally G R W := sum_nonneg fun _ _ => hw _
  have main : R.card*J.chance p*tally G R W ≤ 8*K^4 := by
    apply (mul_le_mul (mul_le_mul (by exact_mod_cast few : (R.card:ℝ) ≤ 4) a.prob.2
      a.prob.1 (by norm_num)) (tally_bound G R hw total) le0 (by positivity)).trans
    rw [show 4*(2*K/n)*n = 8*K by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ a.unit (by decide : (4:ℕ) ≠ 0)) (by norm_num)
  have e : 3000*K^4*t/n ≤ 3000*K^4 :=
    (div_le_iff₀ hn).mpr (mul_le_mul_of_nonneg_left a.cap (by positivity))
  linarith only [lo,main,e]

theorem load_mean (x y : Fin n) : μ.avg (fun P => P.load x y) ≤ 343*K^4 := by
  have hk := a.kp
  have u := (abs_le.mp ((h.load x y).trans a.load_err)).2
  have v : 342*K^3*t/n ≤ 342*K^3 :=
    (div_le_iff₀ a.pos).mpr (mul_le_mul_of_nonneg_left a.cap (by positivity))
  linarith only [u,v,(a.goal x y).2,one_le_pow₀ (n := 4) a.unit,
    pow_le_pow_right₀ a.unit (by decide : 3 ≤ 4)]

end Job.Trial
end TreePacking743

/- A second moment bound for weighted neighborhood losses. A collision
at one endpoint is paid for with the largest weight, and distinct endpoints
are controlled by the two-edge probability. -/

namespace TreePacking743
open Finset SimpleGraph Survey
open scoped Classical

variable {n : ℕ} {J : Job n} {D K p t : ℝ} {G : SimpleGraph (Fin n)}
  {W : Fin n → ℝ} {S : Finset (Finset (Fin n))} {μ : Law (Packet n)}

namespace Job.Trial
variable (a : Rates J D K p t) (h : J.Trial D K p t G S μ)
include a h

theorem product_loss (v x y : Fin n) (hw : ∀ x, 0 ≤ W x) (hd : ∀ x, W x ≤ D) :
    μ.avg (fun P => (W x*flag (hit P.cut {v} x))*(W y*flag (hit P.cut {v} y))) ≤
      (if x = y then D * μ.avg (fun P => W x*flag (hit P.cut {v} x)) else 0) +
      W x*W y*(8*K^3*D/n^2) := by
  have hk := a.kp
  have d := a.dp
  have wx := hw x
  have wy := hw y
  by_cases e : x = y
  · subst y
    rw [if_pos rfl,← μ.scale]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply μ.mono
    intro P _
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right wx (flag_le_one _)).trans (hd x)) (mul_nonneg wx (flag_nonneg _))
  · rw [if_neg e,zero_add]
    have point (P : Packet n) :
        (W x*flag (hit P.cut {v} x))*(W y*flag (hit P.cut {v} y)) =
          W x*W y*flag (P.cut.Adj v x ∧ P.cut.Adj v y) := by
      simp only [hit,mem_singleton,exists_eq_left,adj_comm (G := P.cut) (v := v),flag_and]
      ring
    simp only [point,μ.scale]
    exact mul_le_mul_of_nonneg_left ((h.wedge v x y e).trans a.wedge_err) (mul_nonneg wx wy)

theorem second (v : Fin n) (hw : ∀ x, 0 ≤ W x) (hd : ∀ x, W x ≤ D)
    (total : ∑ x, W x ≤ n) :
    μ.avg (fun P => (loss G P.cut {v} W)^2) ≤ 4000*K^4*D := by
  let B := bundle G {v}
  let C := 8*K^3*D/n^2
  let X (x : Fin n) (P : Packet n) := W x*flag (hit P.cut {v} x)
  have hk := a.kp
  have hn := a.pos
  have dp := a.dp
  have cp : 0 ≤ C := by unfold C; positivity
  have sum : ∑ x ∈ B, μ.avg (X x) ≤ 3008*K^4 := by
    rw [← μ.sum]
    exact rough a h (by simp : ({v} : Finset _).card ≤ 4) hw total
  have point (x) (hx : x ∈ B) :
      ∑ y ∈ B, μ.avg (fun P => X x P * X y P) ≤ D * μ.avg (X x) + W x*n*C := by
    apply (sum_le_sum (fun y _ => product_loss a h v x y hw hd)).trans
    rw [sum_add_distrib,← sum_mul,← mul_sum]
    rw [sum_ite_eq_of_mem B x _ hx]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tally_bound G {v} hw total) (hw x)) cp)
  have high := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_mul] at high
  have calc_sum : μ.avg (fun P => (loss G P.cut {v} W)^2) =
      ∑ x ∈ B, ∑ y ∈ B, μ.avg (fun P => X x P * X y P) := by
    change μ.avg (fun P => (∑ x ∈ B, X x P)^2) = _
    simp only [sq,sum_mul]
    simp only [mul_sum]
    rw [μ.sum _ (fun x P => ∑ y ∈ B, X x P*X y P)]
    exact sum_congr rfl fun x _ => μ.sum _ (fun y P => X x P*X y P)
  rw [calc_sum]
  apply high.trans
  have top := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (tally_bound G {v} hw total) hn.le) cp
  have eq : (n:ℝ)*n*C = 8*K^3*D := by unfold C; field_simp
  rw [eq] at top
  have cap := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a.unit (by decide : 3 ≤ 4)) dp.le
  have pos : 0 ≤ K^4*D := by positivity
  change (∑ x ∈ B, W x)*n*C ≤ _ at top
  linarith only [top,cap,pos,mul_le_mul_of_nonneg_left sum dp.le]

end Job.Trial
end TreePacking743

/- Bounded observations. Ordinary losses fit below the threshold.
Truncating a weighted loss costs little in expectation. -/

namespace TreePacking743
open Finset SimpleGraph Survey
open scoped Classical
variable {n : ℕ} {J : Job n} {D K p t ε : ℝ} {G H : SimpleGraph (Fin n)}
  {W : Fin n → ℝ} {R : Finset (Fin n)} {S : Finset (Finset (Fin n))} {μ : Law (Packet n)}

noncomputable def threshold (D K ε : ℝ) := 4000*K^4*D/ε

namespace Survey

theorem loss_bound (G : SimpleGraph (Fin n)) (few : R.card ≤ 4)
    (hw : ∀ x, W x ≤ 1) (deg : ∀ x, (H.degree x:ℝ) ≤ D) (hd : 0 ≤ D) :
    loss G H R W ≤ 4*D := by
  have u : (bundle G R).filter (hit H R) ⊆ R.biUnion (fun y => H.neighborFinset y) := by
    intro x hx
    obtain ⟨y,hy,e⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,hy,by simpa using e.symm⟩
  have high : ((R.biUnion (fun y => H.neighborFinset y)).card:ℝ) ≤ R.card*D := by
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    rw [card_neighborFinset_eq_degree]; exact deg _
  unfold loss
  apply le_trans (sum_le_sum (fun x (_ : x ∈ bundle G R) =>
    mul_le_of_le_one_left (flag_nonneg (hit H R x)) (hw x)))
  rw [flag_sum]
  exact (Nat.cast_le.mpr (card_le_card u)).trans (high.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast few) hd))

theorem threshold_ge (hk : 1 ≤ K) (hd : 0 ≤ D) (he : 0 < ε) (h1 : ε ≤ 1) :
    4*D ≤ threshold D K ε := by
  rw [threshold,le_div_iff₀ he]
  apply (mul_le_of_le_one_right (by positivity : 0 ≤ 4*D) h1).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [one_le_pow₀ (n := 4) hk]) hd

theorem threshold_pos (hk : 1 ≤ K) (hd : 0 < D) (he : 0 < ε) :
    0 < threshold D K ε := by
  unfold threshold; positivity

noncomputable def clip (D K ε : ℝ) (G H : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (W : Fin n → ℝ) := min (loss G H R W) (threshold D K ε)

theorem clip_eq (G : SimpleGraph (Fin n)) (few : R.card ≤ 4) (hw : ∀ x, W x ≤ 1)
    (deg : ∀ x, (H.degree x:ℝ) ≤ D) (hk : 1 ≤ K) (hd : 0 ≤ D)
    (he : 0 < ε) (h1 : ε ≤ 1) : clip D K ε G H R W = loss G H R W :=
  min_eq_left ((loss_bound G few hw deg hd).trans (threshold_ge hk hd he h1))

structure Probe (R : Finset (Fin n)) (W : Fin n → ℝ) (D : ℝ) : Prop where
  few : R.card ≤ 4
  nonneg : ∀ x, 0 ≤ W x
  cap : ∀ x, W x ≤ D
  total : ∑ x, W x ≤ n
  kind : (∀ x, W x ≤ 1) ∨ ∃ v, R = {v}

end Survey

theorem Law.clip_error {Ω : Type} (μ : Law Ω) {L : Ω → ℝ} {T : ℝ}
    (pos : 0 < T) (second : μ.avg (fun w => (L w)^2) ≤ ε*T) :
    |μ.avg (fun w => min (L w) T) - μ.avg L| ≤ ε := by
  rw [abs_sub_comm,← μ.sub]
  rw [abs_of_nonneg (μ.lower (fun _ _ => sub_nonneg.mpr (min_le_left ..)))]
  apply le_of_mul_le_mul_left _ pos
  rw [mul_comm T ε]
  rw [← μ.scale]
  apply le_trans _ second
  apply μ.mono
  intro w _
  rcases le_total (L w) T with h|h
  · rw [min_eq_left h,sub_self,mul_zero]; exact sq_nonneg _
  · rw [min_eq_right h]
    nlinarith only [sq_nonneg (L w - T),mul_nonneg pos.le (sub_nonneg.mpr h),sq_nonneg T]

theorem Job.Trial.clipped (a : Rates J D K p t) (h : J.Trial D K p t G S μ)
    (he : 0 < ε) (h1 : ε ≤ 1) (probe : Probe R W D) :
    |μ.avg (fun P => clip D K ε G P.cut R W) - μ.avg (fun P => loss G P.cut R W)| ≤ ε := by
  rcases probe.kind with binary|⟨v,rfl⟩
  · have eq := μ.congr (f := fun P => clip D K ε G P.cut R W)
      (g := fun P => loss G P.cut R W) fun P hp =>
        clip_eq G probe.few binary (h.sound P hp).deg a.unit a.dp.le he h1
    rw [eq,sub_self,abs_zero]; exact he.le
  · apply μ.clip_error (threshold_pos a.unit a.dp he)
    rw [threshold,mul_div_cancel₀ _ he.ne']
    exact second a h v probe.nonneg probe.cap probe.total

end TreePacking743

/- Compare the removal probability with the exact ratio between successive
target densities. -/

namespace TreePacking743
open Finset SimpleGraph Survey Real
open scoped Classical

variable {n : ℕ} {J : Job n} {D K p t ε : ℝ} {G : SimpleGraph (Fin n)}
  {W : Fin n → ℝ} {R : Finset (Fin n)} {S : Finset (Finset (Fin n))} {μ : Law (Packet n)}

theorem fourth_remainder {d : ℕ} {x : ℝ} (few : d ≤ 4) (lo : 0 ≤ x) (hi : x ≤ 1) :
    |d*x - (1 - (1-x)^d)| ≤ 10*x^2 := by
  have nn := sq_nonneg x
  have a := mul_nonneg nn lo
  have b := mul_le_of_le_one_right nn hi
  have c := mul_nonneg a lo
  have e := mul_le_of_le_one_right a hi
  interval_cases d <;> rw [abs_le] <;> push_cast <;>
    constructor <;> linarith only [nn,a,b,c,e]

theorem Rates.ratio (a : Rates J D K p t) (le : J.shift ≤ p) (few : R.card ≤ 4)
    (hw : ∀ x, 0 ≤ W x) (total : ∑ x, W x ≤ n) (G : SimpleGraph (Fin n)) :
    |R.card*J.chance p*tally G R W - (1-((p-J.shift)/p)^R.card)*tally G R W| ≤
      40*K^4*t/n := by
  have hn := a.pos
  have hp := a.pp
  have hk := a.kp
  have shift : J.chance p = J.shift/p := by unfold Job.chance Job.shift; ring
  have high : J.chance p ≤ 1 := by rw [shift]; exact (div_le_one hp).mpr le
  have rem := fourth_remainder few a.prob.1 high
  rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ tally G R W from sum_nonneg fun _ _ => hw _),
    sub_div,div_self hp.ne',← shift]
  have h := mul_le_mul rem (tally_bound G R hw total) (sum_nonneg fun _ _ => hw _)
    (by positivity)
  apply h.trans
  have small := pow_le_pow_left₀ a.prob.1 a.prob.2 2
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small
    (by norm_num : (0:ℝ) ≤ 10)) hn.le).trans
  rw [show 10*(2*K/n)^2*n = 40*K^2/n by field_simp; ring]
  apply div_le_div_of_nonneg_right _ hn.le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.unit (by decide : 2 ≤ 4))
    (by norm_num : (0:ℝ) ≤ 40)).trans (le_mul_of_one_le_right (by positivity) a.target)

theorem Job.Trial.ratio (a : Rates J D K p t) (h : J.Trial D K p t G S μ)
    (he : 0 < ε) (h1 : ε ≤ 1) (small : ε*n ≤ t) (le : J.shift ≤ p)
    (probe : Probe R W D) :
    |μ.avg (fun P => clip D K ε G P.cut R W) - (1-((p-J.shift)/p)^R.card)*tally G R W| ≤
      4000*K^4*t/n := by
  have u := clipped a h he h1 probe
  have v := expected a h probe.few probe.nonneg probe.total
  have z := a.ratio le probe.few probe.nonneg probe.total G
  have eps : ε ≤ K^4*t/n := by
    rw [le_div_iff₀ a.pos]
    exact small.trans (le_mul_of_one_le_left a.tp.le (one_le_pow₀ a.unit))
  rw [abs_le]
  simp only [div_eq_mul_inv] at v z eps ⊢
  constructor <;> linarith only [abs_le.mp u,abs_le.mp v,abs_le.mp z,eps,he]

end TreePacking743

/- A sequence of forest jobs, the density profile, and the deterministic
error curve. Each random choice in this process is a whole forest placement. -/

namespace TreePacking743
open Real Finset SimpleGraph
open scoped Classical

structure Book (n : ℕ) where
  m : ℕ
  job : ℕ → Job n

namespace Book
variable {n : ℕ} (B : Book n) {D K ε : ℝ} {i j : ℕ}

noncomputable def density (i : ℕ) : ℝ := 1 - ∑ j ∈ range i, (B.job j).shift

noncomputable def factor (K : ℝ) := 16000*K^4*exp (6*K^2)

noncomputable def allowance (n : ℕ) (K ε : ℝ) := curve n (2*ε) (factor K)

noncomputable def amount (n : ℕ) (K ε : ℝ) (i : ℕ) :=
  Row.ceiling (allowance n K ε i) ε K*n

noncomputable def maximum (K ε : ℝ) := 2*ε*exp (factor K)

structure Admissible (D K ε : ℝ) : Prop where
  large : 4 ≤ ε*n
  unit : 1 ≤ K
  degree : 1 ≤ D
  cap : D ≤ ε*n
  length : B.m ≤ n
  proper : ∀ i < B.m, (B.job i).Proper
  ready : ∀ i < B.m, (B.job i).Ready D K ε
  dense : 1 ≤ K*B.density B.m
  room : ∀ i < B.m,
    (n:ℝ) ≤ K * (B.density i*((n:ℝ) - (B.job i).steps) - amount n K ε i)
  budget : Budget n ε (4000*K^4) (threshold D K ε)

@[simp] theorem density_zero : B.density 0 = 1 := by simp [density]

theorem density_step (i : ℕ) :
    B.density (i+1) = B.density i - (B.job i).shift := by
  rw [density,density,sum_range_succ,sub_add_eq_sub_sub]

namespace Admissible
variable {B} (a : B.Admissible D K ε)
include a

theorem kp : 0 < K := zero_lt_one.trans_le a.unit
theorem dp : 0 < D := zero_lt_one.trans_le a.degree
theorem ep : 0 < ε := a.budget.pos
theorem nn : 0 < (n:ℝ) := zero_lt_one.trans a.budget.large
theorem four : (4:ℝ) ≤ n := a.large.trans (mul_le_of_le_one_left a.nn.le a.budget.small)

theorem monotone (ij : i ≤ j) (jm : j ≤ B.m) : B.density j ≤ B.density i := by
  unfold density
  apply sub_le_sub_left
  apply sum_le_sum_of_subset_of_nonneg (range_mono ij)
  intro l hl _
  exact div_nonneg (a.proper l ((mem_range.mp hl).trans_le jm)).darts0 (by positivity)

theorem dense_at (le : i ≤ B.m) : 1 ≤ K*B.density i :=
  a.dense.trans (mul_le_mul_of_nonneg_left (a.monotone le le_rfl) a.kp.le)

theorem pos (le : i ≤ B.m) : 0 < B.density i :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (a.dense_at le)) a.kp.le

theorem bound (le : i ≤ B.m) : B.density i ≤ 1 := by
  simpa using a.monotone (Nat.zero_le i) le

theorem shift (lt : i < B.m) : (B.job i).shift ≤ B.density i := by
  have h := a.pos lt
  rw [B.density_step] at h
  exact (sub_pos.mp h).le

theorem low (i : ℕ) : 2*ε ≤ allowance n K ε i :=
  curve.start a.nn (mul_nonneg (by norm_num) a.ep.le) (by unfold factor; positivity)

theorem positive (i : ℕ) : 0 ≤ allowance n K ε i :=
  (mul_nonneg (by norm_num) a.ep.le).trans (a.low i)

theorem high (le : i ≤ B.m) : allowance n K ε i ≤ maximum K ε :=
  curve.bound a.nn (mul_nonneg (by norm_num) a.ep.le) (by unfold factor; positivity)
    (by exact_mod_cast le.trans a.length)

theorem enough (i : ℕ) : ε*n ≤ amount n K ε i := by
  have ep := a.ep
  have e := a.positive i
  apply mul_le_mul_of_nonneg_right _ a.nn.le
  exact (show ε ≤ allowance n K ε i + 3*ε by linarith only [e,ep]).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))

theorem limit_cost (i : ℕ) : 4000*K^4*amount n K ε i/n ≤ factor K*allowance n K ε i := by
  have hn := a.nn
  unfold factor amount Row.ceiling
  rw [← mul_assoc, mul_div_cancel_right₀ _ hn.ne']
  have v := mul_le_mul_of_nonneg_right (show allowance n K ε i + 3*ε ≤ 4*allowance n K ε i
    by linarith only [a.low i,a.ep]) (by positivity : 0 ≤ K^4 * exp (6*K^2))
  linarith only [v]

theorem rates (lt : i < B.m) : Rates (B.job i) D K (B.density i) (amount n K ε i) := by
  refine ⟨a.proper i lt,a.nn,a.unit,a.dense_at lt.le,a.degree,a.cap.trans (a.enough i),?_⟩
  have h := pos_of_mul_pos_right (a.nn.trans_le (a.room i lt)) a.kp.le
  have u : 0 ≤ (n:ℝ) - (B.job i).steps := sub_nonneg.mpr (by exact_mod_cast (a.proper i lt).steps)
  exact (sub_pos.mp h).le.trans ((mul_le_of_le_one_left u (a.bound lt.le)).trans
    (sub_le_self _ (by positivity)))

end Admissible
end Book
end TreePacking743

/- The residual graph and the tests requested from the next row depend
only on earlier placements. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

namespace Book
variable {n i j : ℕ} {w z : History (Packet n)} {x y : Fin n}

noncomputable def host : ℕ → History (Packet n) → SimpleGraph (Fin n)
  | 0, _ => ⊤
  | i+1, w => host i w \ (w i).cut

@[simp] theorem full (w : History (Packet n)) : host 0 w = ⊤ := by rw [host]

theorem step (i : ℕ) (w : History (Packet n)) :
    host (i+1) w = host i w \ (w i).cut := by rw [host]

theorem known_host (i : ℕ) : Known i (host (n := n) i) := by
  induction i with
  | zero => intro w z _; simp
  | succ i ih =>
    intro w z e
    rw [step,step,ih w z (e.mono (by omega)),e i (Nat.lt_succ_self i)]

theorem remaining : (host i w).Adj x y ↔ x ≠ y ∧ ∀ j < i, ¬ (w j).cut.Adj x y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [step,sdiff_adj,ih]
    constructor
    · rintro ⟨⟨ne,h⟩,e⟩
      exact ⟨ne,fun j hj => (Nat.lt_succ_iff.mp hj).eq_or_lt.elim (fun u => u.symm ▸ e) (h j)⟩
    · rintro ⟨ne,g⟩
      exact ⟨⟨ne,fun j hj => g j (by omega)⟩,g i (by omega)⟩

theorem earlier (le : i ≤ j) (w : History (Packet n)) : host j w ≤ host i w := by
  intro _ _ e
  obtain ⟨ne,h⟩ := remaining.mp e
  exact remaining.mpr ⟨ne,fun _ lt => h _ (lt.trans_le le)⟩

noncomputable def tests (i : ℕ) (w : History (Packet n)) :=
  univ.image (fun x => (host i w).neighborFinset x) ∪
  (univ ×ˢ range i).image fun a : Fin n × ℕ =>
    (host i w).neighborFinset a.1 ∩ (w a.2).palette

theorem known_tests (i : ℕ) : Known i (tests (n := n) i) := by
  intro w z e
  unfold tests
  rw [known_host i w z e]
  congr 1
  apply image_congr
  intro a ha
  simp only [e _ (mem_range.mp (mem_product.mp ha).2)]

theorem tests_size (le : i ≤ n) (large : (4:ℝ) ≤ n) (w : History (Packet n)) :
    (tests i w).card ≤ n^6 := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_product,card_univ,Fintype.card_fin,card_range]
  have hn : 4 ≤ n := by exact_mod_cast large
  have g : n + n*i ≤ n^3 := by
    have u := Nat.mul_le_mul_left n le
    have v := Nat.mul_le_mul_right (n^2) hn
    nlinarith
  exact g.trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem test_one (i : ℕ) (w : History (Packet n)) (x : Fin n) :
    (host i w).neighborFinset x ∈ tests i w :=
  mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩)

theorem test_pair (lt : j < i) (w : History (Packet n)) (x : Fin n) :
    (host i w).neighborFinset x ∩ (w j).palette ∈ tests i w :=
  mem_union_right _ (mem_image.mpr ⟨(x,j),mem_product.mpr ⟨mem_univ _,mem_range.mpr lt⟩,rfl⟩)

end Book
end TreePacking743

/- A kernel of whole rows. Outside the admissible region the empty packet
provides a total choice. It will not occur on the selected history. -/

namespace TreePacking743.Book
open Finset SimpleGraph
open scoped Classical
variable {n i : ℕ} (B : Book n) (D K ε : ℝ)

noncomputable def select (i : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Finset (Fin n))) :=
  if h : ∃ μ, (B.job i).Trial D K (B.density i) (amount n K ε i) G S μ
  then h.choose else Law.point (Packet.empty n)

noncomputable def process : Kernel (Packet n) where
  law i w := B.select D K ε i (host i w) (tests i w)
  past i w z e := by simp only [known_host i w z e,known_tests i w z e]

noncomputable def run := (B.process D K ε).run (fun _ => Packet.empty n) B.m

def Safe (i : ℕ) (w : History (Packet n)) : Prop :=
  Diet (host i w) univ (B.density i) (allowance n K ε i*n)

def Actual (i : ℕ) (w : History (Packet n)) : Prop :=
  (B.job i).Trial D K (B.density i) (amount n K ε i) (host i w) (tests i w)
    ((B.process D K ε).law i w)

def Placed (i : ℕ) (w : History (Packet n)) : Prop :=
  (B.job i).Sound D K (B.density i) (amount n K ε i) (host i w) (tests i w) (w i)

def Successful (w : History (Packet n)) : Prop :=
  ∀ i < B.m, B.Placed D K ε i w

theorem either (i : ℕ) (w : History (Packet n)) :
    B.Actual D K ε i w ∨ (B.process D K ε).law i w = Law.point (Packet.empty n) := by
  unfold Actual
  simp only [process,select]
  split
  · rename_i h; exact .inl h.choose_spec
  · exact .inr rfl

variable {B D K ε} {w : History (Packet n)}

theorem success_pair (s : B.Successful D K ε w) {j : ℕ} (ij : i < j) (lt : j < B.m) :
    Disjoint (w i).cut.edgeSet (w j).cut.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e he ge
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at he ge
    exact (remaining.mp ((s j lt).cut ge)).2 _ ij he

theorem Admissible.actual (a : B.Admissible D K ε) (lt : i < B.m)
    (h : B.Safe K ε i w) : B.Actual D K ε i w := by
  have go := a.ready i lt (B.density i) (allowance n K ε i) (host i w) (tests i w)
    (a.pos lt.le) (a.bound lt.le) (a.positive i) (a.room i lt)
    (tests_size (lt.le.trans a.length) a.four w) h
  unfold Actual
  simp only [process,select]
  split
  · rename_i yes; exact yes.choose_spec
  · rename_i no; exact (no go).elim

theorem Admissible.placed (a : B.Admissible D K ε) (lt : i < B.m)
    (h : B.Safe K ε i w) (follow : (B.process D K ε).Follows B.m w) :
    B.Placed D K ε i w := (a.actual lt h).sound _ (follow i lt)

end TreePacking743.Book

/- A test may be chosen adaptively at a specified prefix. At each
later round discount a loss by the density ratio from then to the end. -/

namespace TreePacking743.Book
open Finset Survey SimpleGraph
open scoped Classical

variable {n i j r l : ℕ} {B : Book n} {D K ε : ℝ} {R : Finset (Fin n)}
  {w : History (Packet n)} {Z : History (Packet n) → Fin n → ℝ}

noncomputable def discount (B : Book n) (R : Finset (Fin n)) (l i : ℕ) :=
  (B.density l / B.density i)^R.card

noncomputable def measure (B : Book n) (D K ε : ℝ) (r l : ℕ) (R : Finset (Fin n))
    (Z : History (Packet n) → Fin n → ℝ) (i : ℕ) (w : History (Packet n)) :=
  if r ≤ i ∧ Probe R (Z w) D then
    B.discount R l (i+1) * clip D K ε (host i w) (w i).cut R (Z w)
  else 0

theorem eval_measure (k : Known r Z) (B : Book n) (D K ε : ℝ) (l i : ℕ)
    (R : Finset (Fin n)) (w : History (Packet n)) (P : Packet n) :
    B.measure D K ε r l R Z i (Function.update w i P) =
      if r ≤ i ∧ Probe R (Z w) D then
        B.discount R l (i+1)*clip D K ε (host i w) P.cut R (Z w) else 0 := by
  by_cases le : r ≤ i
  · rw [measure,k _ _ ((Agree.update w i P).mono le),known_host i _ _ (Agree.update w i P),
      Function.update_self]
  · simp [measure,le]

theorem known_measure (k : Known r Z) (B : Book n) (D K ε : ℝ) (l i : ℕ)
    (R : Finset (Fin n)) : Known (i+1) (B.measure D K ε r l R Z i) := by
  intro w z e
  by_cases le : r ≤ i
  · rw [measure,measure,k _ _ (e.mono (by omega)),known_host i _ _ (e.mono (by omega)),
      e i (by omega)]
  · simp [measure,le]

namespace Admissible
variable (a : B.Admissible D K ε)
include a

theorem discount_bounds (le : i ≤ l) (endle : l ≤ B.m) (R : Finset (Fin n)) :
    0 ≤ B.discount R l i ∧ B.discount R l i ≤ 1 := by
  have hp := a.pos (le.trans endle)
  have v := div_nonneg (a.pos endle).le hp.le
  exact ⟨pow_nonneg v _,pow_le_one₀ v ((div_le_one hp).mpr (a.monotone le endle))⟩

theorem expected (lt : i < B.m) (w : History (Packet n)) {W : Fin n → ℝ}
    (h : Probe R W D) :
    ((B.process D K ε).law i w).avg (fun P =>
      clip D K ε (host i w) P.cut R W) ≤ 4000*K^4 := by
  rcases B.either D K ε i w with yes|no
  · have v := Job.Trial.rough (a.rates lt) yes h.few h.nonneg h.total
    exact le_trans (Law.mono _ (fun _ _ => min_le_left _ _))
      (v.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  · rw [no]
    change clip D K ε (host i w) (Packet.empty n).cut R W ≤ _
    apply (min_le_left _ _).trans
    have eq : (Packet.empty n).cut = ⊥ := rfl
    rw [eq,← lost,sdiff_bot,sub_self]
    positivity

theorem bounded_measure (k : Known r Z) (endle : l ≤ B.m) (R : Finset (Fin n)) :
    (B.process D K ε).Bounded (B.measure D K ε r l R Z) (fun _ => threshold D K ε)
      (fun _ => 4000*K^4) l := by
  have th := threshold_pos a.unit a.dp a.ep
  refine ⟨fun i _ => known_measure k B D K ε l i R,fun _ _ => th.le,?_,?_⟩
  · intro i hi w P _
    rw [eval_measure k]
    split
    · rename_i h
      obtain ⟨lo,up⟩ := a.discount_bounds hi endle R
      have nonneg := le_min (loss_nonneg (host i w) P.cut R h.2.nonneg) th.le
      exact ⟨mul_nonneg lo nonneg,(mul_le_of_le_one_left nonneg up).trans (min_le_right ..)⟩
    · exact ⟨le_rfl,th.le⟩
  · intro i hi w
    unfold Kernel.step
    simp only [eval_measure k]
    by_cases h : r ≤ i ∧ Probe R (Z w) D
    · simp only [if_pos h,Law.scale]
      obtain ⟨lo,up⟩ := a.discount_bounds hi endle R
      have u := mul_le_mul_of_nonneg_left (a.expected (hi.trans_le endle) w h.2) lo
      exact u.trans (mul_le_of_le_one_left (by positivity) up)
    · simp only [if_neg h,Law.const]
      positivity

end Admissible
end TreePacking743.Book

/- Compare the discounted increment in an observation with the noise
of the corresponding clipped loss. -/

namespace TreePacking743.Book
open Finset Survey
open scoped Classical

variable {n i r l : ℕ} {B : Book n} {D K ε : ℝ} {R : Finset (Fin n)}
  {w : History (Packet n)} {Z : History (Packet n) → Fin n → ℝ}

noncomputable def value (B : Book n) (w : History (Packet n)) (Z : History (Packet n) → Fin n → ℝ)
    (R : Finset (Fin n)) (l i : ℕ) :=
  B.discount R l i * tally (host i w) R (Z w)

noncomputable def noise (B : Book n) (D K ε : ℝ) (r l : ℕ) (R : Finset (Fin n))
    (Z : History (Packet n) → Fin n → ℝ) (i : ℕ) :=
  (B.process D K ε).noise i (B.measure D K ε r l R Z i)

namespace Admissible
variable (a : B.Admissible D K ε)
include a

theorem change_mean (k : Known r Z) (le : r ≤ i) (lt : i < l) (endle : l ≤ B.m)
    (q : Probe R (Z w) D) (h : B.Safe K ε i w) :
    |(B.process D K ε).step i (B.measure D K ε r l R Z i) w -
      (B.discount R l (i+1) - B.discount R l i)*tally (host i w) R (Z w)| ≤
      factor K*allowance n K ε i := by
  have im := lt.trans_le endle
  have v := (Job.Trial.ratio (a.rates im) (a.actual im h) a.ep a.budget.small
    (a.enough i) (a.shift im) q).trans (a.limit_cost i)
  rw [← B.density_step] at v
  have eq : B.discount R l (i+1) * (B.density (i+1)/B.density i)^R.card = B.discount R l i := by
    unfold discount
    rw [← mul_pow,div_mul_div_cancel₀ (a.pos im).ne']
  unfold Kernel.step
  simp only [eval_measure k,if_pos (And.intro le q),Law.scale]
  rw [← eq,← mul_one_sub, mul_assoc,← mul_sub,abs_mul]
  obtain ⟨lo,up⟩ := a.discount_bounds lt endle R
  rw [abs_of_nonneg lo]
  exact (mul_le_of_le_one_left (abs_nonneg _) up).trans v

theorem change (k : Known r Z) (le : r ≤ i) (lt : i < l) (endle : l ≤ B.m)
    (q : Probe R (Z w) D) (h : B.Safe K ε i w)
    (f : (B.process D K ε).Follows B.m w) :
    let e := B.value w Z R l (i+1) - B.value w Z R l i + B.noise D K ε r l R Z i w
    e ≤ factor K*allowance n K ε i ∧
      ((∀ x, Z w x ≤ 1) → -(factor K*allowance n K ε i) ≤ e) := by
  have u := a.change_mean k le lt endle q h
  obtain ⟨lo,_⟩ := a.discount_bounds lt endle R
  have exact_change : B.value w Z R l (i+1) - B.value w Z R l i +
      B.discount R l (i+1)*loss (host i w) (w i).cut R (Z w) =
      (B.discount R l (i+1)-B.discount R l i)*tally (host i w) R (Z w) := by
    rw [value,value,step,← lost]
    ring
  have bd : B.measure D K ε r l R Z i w ≤
      B.discount R l (i+1)*loss (host i w) (w i).cut R (Z w) := by
    rw [measure,if_pos ⟨le,q⟩]
    exact mul_le_mul_of_nonneg_left (min_le_left ..) lo
  dsimp only [noise,Kernel.noise]
  refine ⟨by linarith only [bd,exact_change,(abs_le.mp u).1],fun light => ?_⟩
  have id : B.measure D K ε r l R Z i w =
      B.discount R l (i+1)*loss (host i w) (w i).cut R (Z w) := by
    rw [measure,if_pos ⟨le,q⟩,clip_eq _ q.few light
      (a.placed (lt.trans_le endle) h f).deg a.unit a.dp.le a.ep a.budget.small]
  linarith only [id,exact_change,(abs_le.mp u).2]

end Admissible
end TreePacking743.Book

/- Telescope the discounted errors and supply the probability bound for each test. -/

namespace TreePacking743.Book
open Finset Survey
open scoped Classical

variable {n i r j l : ℕ} {B : Book n} {D K ε : ℝ} {R : Finset (Fin n)}
  {w : History (Packet n)} {Z : History (Packet n) → Fin n → ℝ}

def Quiet (B : Book n) (D K ε : ℝ) (r l : ℕ) (R : Finset (Fin n))
    (Z : History (Packet n) → Fin n → ℝ) (w : History (Packet n)) : Prop :=
  |∑ i ∈ Ico r l, B.noise D K ε r l R Z i w| ≤ ε*n

theorem noise_sum (B : Book n) (D K ε : ℝ) (r l : ℕ) (R : Finset (Fin n))
    (Z : History (Packet n) → Fin n → ℝ) (w : History (Packet n)) :
    ∑ i ∈ Ico r l, B.noise D K ε r l R Z i w =
      (B.process D K ε).err (B.measure D K ε r l R Z) l w := by
  apply sum_subset (show Ico r l ⊆ range l from fun _ h => mem_range.mpr (mem_Ico.mp h).2)
  intro i hi out
  have lt : ¬r ≤ i := fun le => out (mem_Ico.mpr ⟨le,mem_range.mp hi⟩)
  simp [noise,Kernel.noise,Kernel.step,measure,lt,Law.const]

namespace Admissible
variable (a : B.Admissible D K ε)
include a

theorem quiet (k : Known r Z) (endle : l ≤ B.m) (R : Finset (Fin n)) :
    (B.run D K ε).Likely (2/(n:ℝ)^40) (B.Quiet D K ε r l R Z) := by
  have total : ∑ _i ∈ range l, 4000*K^4 ≤ 4000*K^4*n := by
    rw [sum_const,nsmul_eq_mul,card_range,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast endle.trans a.length) (by positivity)
  unfold Quiet
  simp only [noise_sum]
  exact (a.bounded_measure k endle R).likely _ endle a.budget (fun _ _ => le_rfl) total

theorem interval (k : Known r Z) (rj : r ≤ j) (jl : j ≤ l) (endle : l ≤ B.m)
    (q : Probe R (Z w) D) (h : ∀ i < l, B.Safe K ε i w)
    (f : (B.process D K ε).Follows B.m w) :
    let e := B.value w Z R l j - B.value w Z R l r +
      ∑ i ∈ Ico r j, B.noise D K ε r l R Z i w
    let cost := ∑ i ∈ Ico r j, factor K*allowance n K ε i
    e ≤ cost ∧ ((∀ x, Z w x ≤ 1) → -cost ≤ e) := by
  induction j,rj using Nat.le_induction with
  | base => simp
  | succ j rj ih =>
    have step := a.change k rj jl endle q (h j jl) f
    have past := ih ((Nat.le_succ j).trans jl)
    dsimp only at step past ⊢
    rw [sum_Ico_succ_top rj,sum_Ico_succ_top rj]
    exact ⟨by linarith only [past.1,step.1],fun light => by
      linarith only [past.2 light,step.2 light]⟩

theorem charges (l r : ℕ) :
    ε*n + ∑ i ∈ Ico r l, factor K*allowance n K ε i ≤ allowance n K ε l*n - ε*n := by
  have pos : 0 ≤ factor K := by unfold factor; positivity
  have sub : Ico r l ⊆ range l := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have v := sum_le_sum_of_subset_of_nonneg (f := fun i => factor K*allowance n K ε i) sub
    (fun i _ _ => mul_nonneg pos (a.positive i))
  have eq : 2*ε + ∑ i ∈ range l, factor K*allowance n K ε i/n = allowance n K ε l := curve.sum l
  rw [← sum_div] at eq
  have e := congrArg (· * (n:ℝ)) eq
  rw [add_mul,div_mul_cancel₀ _ a.nn.ne'] at e
  linarith only [v,e]

theorem track (k : Known r Z) (le : r ≤ l) (endle : l ≤ B.m)
    (q : Probe R (Z w) D) (h : ∀ i < l, B.Safe K ε i w)
    (f : (B.process D K ε).Follows B.m w) (ok : B.Quiet D K ε r l R Z w) :
    let diff := tally (host l w) R (Z w) - B.discount R l r * tally (host r w) R (Z w)
    let err := allowance n K ε l*n - ε*n
    diff ≤ err ∧ ((∀ x, Z w x ≤ 1) → -err ≤ diff) := by
  have z := a.interval k le le_rfl endle q h f
  have d : B.discount R l l = 1 := by rw [discount,div_self (a.pos endle).ne',one_pow]
  simp only [value,d,one_mul] at z
  have e := abs_le.mp ok
  dsimp only
  exact ⟨by linarith only [z.1,e,a.charges l r],fun light => by
    linarith only [z.2 light,e,a.charges l r]⟩

end Admissible
end TreePacking743.Book

/- Counting the subsets of bounded size used in simultaneous tests. -/

namespace Bare743
open Finset
open scoped Classical

variable {α : Type} [Fintype α]

noncomputable def shortSets (α : Type) [Fintype α] (h : ℕ) : Finset (Finset α) :=
  univ.filter fun B => B.card ≤ h

@[simp] theorem mem_shortSets {B : Finset α} {h : ℕ} :
    B ∈ shortSets α h ↔ B.card ≤ h := by simp [shortSets]

theorem card_shortSets (α : Type) [Fintype α] (h : ℕ) :
    (shortSets α h).card ≤ (Fintype.card α + 1)^h := by
  let decode (f : Fin h → Option α) := univ.filter fun x => ∃ i, f i = some x
  have sub : shortSets α h ⊆ univ.image decode := by
    intro B hB
    have size : Fintype.card B ≤ h := by
      rw [Fintype.card_coe]
      exact mem_shortSets.mp hB
    let f (i : Fin h) := if hi : i.val < Fintype.card B then
      some ((Fintype.equivFin B).symm ⟨i.val,hi⟩).val else none
    refine mem_image.mpr ⟨f,mem_univ _,?_⟩
    ext x
    simp only [decode, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i,hi⟩
      unfold f at hi
      split at hi
      · exact (Option.some.inj hi) ▸ (Subtype.property _)
      · contradiction
    · intro hx
      let j := Fintype.equivFin B ⟨x,hx⟩
      refine ⟨Fin.castLE size j,?_⟩
      simp [f, j]
      simpa only [Fintype.card_coe] using j.isLt
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp

theorem card_shortSets_le {m : ℕ} (h : ℕ) (hm : 3 ≤ m)
    (size : Fintype.card α ≤ 2*m) : (shortSets α h).card ≤ m^(2*h) := by
  refine (card_shortSets α h).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) h

end Bare743

/- Induction over the whole packing. Controlling the unconditional tests
at each prefix suffices to maintain all the host density hypotheses. -/

namespace TreePacking743
open Finset Survey Bare743
open scoped Classical

theorem Survey.indicator {n : ℕ} {R : Finset (Fin n)} {D : ℝ} (few : R.card ≤ 4)
    (hd : 1 ≤ D) (A : Finset (Fin n)) : Probe R (ink A) D where
  few := few
  nonneg _ := flag_nonneg _
  cap _ := (flag_le_one _).trans hd
  total := by
    apply le_trans (sum_le_sum (s := univ) (fun x _ => flag_le_one (x ∈ A)))
    simp
  kind := .inl fun _ => flag_le_one _

namespace Book
variable {n i l : ℕ} {B : Book n} {D K ε : ℝ} {R : Finset (Fin n)}
  {w : History (Packet n)}

def Control (B : Book n) (D K ε : ℝ) (w : History (Packet n)) : Prop :=
  ∀ l ≤ B.m, ∀ R : Finset (Fin n), R.card ≤ 4 →
    B.Quiet D K ε 0 l R (fun _ => ink univ) w

def Regular (B : Book n) (K ε : ℝ) (w : History (Packet n)) : Prop :=
  ∀ i ≤ B.m, Four (host i w) (B.density i) (allowance n K ε i*n)

namespace Admissible
variable (a : B.Admissible D K ε)
include a

theorem regular (ok : B.Control D K ε w) (f : (B.process D K ε).Follows B.m w) :
    B.Regular K ε w := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro le R few
    have prev (i) (lt : i < l) : B.Safe K ε i w := diet (ih i lt (lt.le.trans le))
    have tr := a.track (r := 0) (Z := fun _ => ink univ) (fun _ _ _ => rfl)
      (Nat.zero_le l) le (indicator few a.degree univ) prev f (ok l le R few)
    have dis : B.discount R l 0 = B.density l ^ R.card := by
      rw [discount,density_zero,div_one]
    have lo := (a.discount_bounds (Nat.zero_le l) le R).1
    have hi := (a.discount_bounds (Nat.zero_le l) le R).2
    rw [dis] at lo hi
    simp only [plain,Book.full,Survey.full,dis] at tr
    have cost : B.density l ^ R.card * R.card ≤ ε*n :=
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hi).trans
        (le_trans (by exact_mod_cast few : (R.card:ℝ) ≤ 4) a.large)
    rw [abs_le]
    constructor <;> linarith only [tr.1,tr.2 (fun _ => flag_le_one _),
      mul_nonneg lo (Nat.cast_nonneg (α := ℝ) R.card),cost,a.large]

theorem successful (ok : B.Control D K ε w) (f : (B.process D K ε).Follows B.m w) :
    B.Successful D K ε w :=
  fun i hi => a.placed hi (diet (a.regular ok f i hi.le)) f

theorem control :
    (B.run D K ε).Likely (1/(n:ℝ)^20) (B.Control D K ε) := by
  have h := Law.likely_all (range (B.m+1))
    (fun l w => ∀ R ∈ shortSets (Fin n) 4, B.Quiet D K ε 0 l R (fun _ => ink univ) w)
    (fun l hl => Law.likely_all (shortSets (Fin n) 4) _
      (fun R _ => a.quiet (Z := fun _ => ink univ) (r := 0)
        (fun _ _ _ => rfl) (Nat.lt_succ_iff.mp (mem_range.mp hl)) R))
  apply h.weaken _ (fun _ _ e l le R few => e l (mem_range.mpr (by omega)) R
    (mem_shortSets.mpr few))
  have hn := a.nn
  have four : 4 ≤ n := by exact_mod_cast a.four
  have rows : ((range (B.m+1)).card:ℝ) ≤ 2*n := by
    rw [card_range]
    exact_mod_cast (show B.m+1 ≤ 2*n by have := a.length; omega)
  have card : ((shortSets (Fin n) 4).card:ℝ) ≤ (n:ℝ)^8 := by
    exact_mod_cast card_shortSets_le 4 (by omega : 3 ≤ n)
      (by rw [Fintype.card_fin]; omega : Fintype.card (Fin n) ≤ 2*n)
  apply (mul_le_mul rows (mul_le_mul_of_nonneg_right card
    (by positivity : 0 ≤ 2/(n:ℝ)^40)) (by positivity) (by positivity)).trans
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 11]

end Admissible
end Book
end TreePacking743

/- Simultaneous concentration of accumulated parent weights for every
pair of host labels. Equal labels encode the unrestricted weight. -/

namespace TreePacking743.Book
open Finset Survey
open scoped Classical
variable {n i : ℕ} {B : Book n} {D K ε : ℝ} {w : History (Packet n)}

noncomputable def deposit (x y : Fin n) (i : ℕ) (z : History (Packet n)) :=
  (z i).load x y

def Balanced (B : Book n) (D K ε : ℝ) (w : History (Packet n)) : Prop :=
  ∀ x y, |(B.process D K ε).err (deposit x y) B.m w| ≤ ε*n

theorem step_deposit (B : Book n) (D K ε : ℝ) (i : ℕ) (w : History (Packet n)) (x y : Fin n) :
    (B.process D K ε).step i (deposit x y i) w =
      ((B.process D K ε).law i w).avg (fun P => P.load x y) := by
  simp only [Kernel.step,deposit,Function.update_self]

namespace Admissible
variable (a : B.Admissible D K ε)
include a

theorem deposit_bounds (x y : Fin n) :
    (B.process D K ε).Bounded (deposit x y) (fun _ => threshold D K ε)
      (fun _ => 4000*K^4) B.m := by
  have ht := threshold_pos a.unit a.dp a.ep
  refine ⟨?_,fun _ _ => ht.le,?_,?_⟩
  · intro i _ w z e
    unfold deposit
    rw [e i (by omega)]
  · intro i hi w P hp
    simp only [deposit,Function.update_self]
    rcases B.either D K ε i w with yes|no
    · have v := yes.sound P hp
      have bound := threshold_ge a.unit a.dp.le a.ep a.budget.small
      exact ⟨mul_nonneg (v.nonneg x) (flag_nonneg _),
        (mul_le_of_le_one_right (v.nonneg x) (flag_le_one _)).trans
          ((v.cap x).trans (by linarith only [bound,a.dp]))⟩
    · rw [no] at hp
      have e : P = Packet.empty n := mem_singleton.mp hp
      simp only [e,Packet.load,Packet.empty,zero_mul]
      exact ⟨le_rfl,ht.le⟩
  · intro i hi w
    rw [step_deposit]
    rcases B.either D K ε i w with yes|no
    · exact (Job.Trial.load_mean (a.rates hi) yes x y).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    · rw [no]
      change (Packet.empty n).load x y ≤ _
      simp only [Packet.load,Packet.empty,zero_mul]
      positivity

theorem balanced :
    (B.run D K ε).Likely (1/(n:ℝ)^20) (B.Balanced D K ε) := by
  have total : ∑ _i ∈ range B.m, 4000*K^4 ≤ 4000*K^4*n := by
    rw [sum_const,nsmul_eq_mul,card_range,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast a.length) (by positivity)
  have h := Law.likely_finite (fun x w => ∀ y : Fin n,
    |(B.process D K ε).err (deposit x y) B.m w| ≤ ε*n)
    (fun x => Law.likely_finite _ (fun y => (a.deposit_bounds x y).likely
      (fun _ => Packet.empty n) le_rfl a.budget (fun _ _ => le_rfl) total))
  apply h.weaken _ (fun _ _ e => e)
  rw [Fintype.card_fin]
  have := a.nn
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 18]

theorem loads (ok : B.Balanced D K ε w) (reg : B.Regular K ε w) (x y : Fin n) :
    |(∑ i ∈ range B.m, (w i).load x y) - ∑ i ∈ range B.m, (B.job i).goal x y| ≤
      allowance n K ε B.m*n := by
  let F (i) := (B.process D K ε).step i (deposit x y i) w
  have noise : |(∑ i ∈ range B.m, (w i).load x y) - ∑ i ∈ range B.m, F i| ≤ ε*n := by
    have h := ok x y
    unfold Kernel.err Kernel.noise at h
    rw [sum_sub_distrib] at h
    exact h
  have h (i) (hi : i ∈ range B.m) : |F i - (B.job i).goal x y| ≤ factor K*allowance n K ε i := by
    have lt := mem_range.mp hi
    have q := a.actual lt (diet (reg i lt.le))
    have u := a.rates lt
    unfold F
    rw [step_deposit]
    apply ((q.load x y).trans u.load_err).trans
    apply le_trans _ (a.limit_cost i)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num) (pow_le_pow_right₀ a.unit (by decide : 3 ≤ 4))
        (pow_nonneg a.kp.le _) (by norm_num)) u.tp.le) a.nn.le
  have bias : |(∑ i ∈ range B.m, F i) - ∑ i ∈ range B.m, (B.job i).goal x y| ≤
      ∑ i ∈ range B.m, factor K*allowance n K ε i := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum h)
  apply (abs_sub_le _ _ _).trans ((add_le_add noise bias).trans ?_)
  have e := a.charges B.m 0
  rw [Nat.Ico_zero_eq_range] at e
  linarith only [e,a.large]

end Admissible
end TreePacking743.Book

/- Simultaneous tests created by preceding rows. The two palette indices
may be equal, so single-palette tests are included as well. -/

namespace TreePacking743.Book
open Finset Survey
open scoped Classical
variable {n i j l : ℕ} {B : Book n} {D K ε : ℝ} {w : History (Packet n)}

noncomputable def colors (i j : ℕ) (w : History (Packet n)) :=
  ink ((w i).palette ∩ (w j).palette)

def weights (i : ℕ) (w : History (Packet n)) := (w i).weight

theorem colors_known (i j : ℕ) : Known (max i j+1) (colors (n := n) i j) := by
  intro w z h
  unfold colors
  rw [h i (by omega),h j (by omega)]

theorem weights_known (i : ℕ) : Known (i+1) (weights (n := n) i) := by
  intro w z h
  unfold weights
  rw [h i (by omega)]

def Watch (B : Book n) (D K ε : ℝ) (i j l : ℕ) (x : Fin n) (w : History (Packet n)) :=
  B.Quiet D K ε (max i j+1) l {x} (colors i j) w ∧
    B.Quiet D K ε (i+1) B.m {x} (weights i) w

def Watched (B : Book n) (D K ε : ℝ) (w : History (Packet n)) :=
  ∀ i < B.m, ∀ j < B.m, ∀ l ≤ B.m, ∀ x, B.Watch D K ε i j l x w

structure Good (B : Book n) (D K ε : ℝ) (w : History (Packet n)) : Prop where
  follows : (B.process D K ε).Follows B.m w
  regular : B.Regular K ε w
  placed : B.Successful D K ε w
  watched : B.Watched D K ε w
  balanced : B.Balanced D K ε w

namespace Admissible
variable (a : B.Admissible D K ε)
include a

theorem watched :
    (B.run D K ε).Likely (1/(n:ℝ)^20) (B.Watched D K ε) := by
  have per (i j l : ℕ) (le : l ≤ B.m) (x : Fin n) :
      (B.run D K ε).Likely (2/(n:ℝ)^40 + 2/(n:ℝ)^40) (B.Watch D K ε i j l x) :=
    (a.quiet (colors_known i j) le {x}).and (a.quiet (weights_known i) le_rfl {x})
  let R := range B.m
  let L := range (B.m+1)
  have h := Law.likely_all R
    (fun i z => ∀ j ∈ R, ∀ l ∈ L, ∀ x, B.Watch D K ε i j l x z)
    (fun i _ => Law.likely_all R _
      (fun j _ => Law.likely_all L _ (fun l hl => Law.likely_finite _
        (per i j l (Nat.lt_succ_iff.mp (mem_range.mp hl))))))
  apply h.weaken _ (fun _ _ g i hi j hj l le =>
    g i (mem_range.mpr hi) j (mem_range.mpr hj) l (mem_range.mpr (by omega)))
  have hn := a.nn
  have rows : (R.card:ℝ) ≤ n := by rw [show R = range B.m from rfl,card_range]; exact_mod_cast a.length
  have len : (L.card:ℝ) ≤ 2*n := by
    unfold L
    rw [card_range]
    have := a.length
    have big : 4 ≤ n := by exact_mod_cast a.four
    exact_mod_cast (show B.m+1 ≤ 2*n by omega)
  rw [Fintype.card_fin]
  apply le_trans _ (show (n:ℝ)*(n*(2*n*(n*(2/n^40+2/n^40)))) ≤ 1/n^20 from ?_)
  · gcongr
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 16]

theorem good : ∃ w, B.Good D K ε w := by
  have h := a.control.and (a.watched.and a.balanced)
  have hn := a.nn
  have small : 1/(n:ℝ)^20 + (1/(n:ℝ)^20 + 1/(n:ℝ)^20) < 1 := by
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) a.four 20]
  obtain ⟨z,hz,ctl,b,c⟩ := h.choose small
  have f : (B.process D K ε).Follows B.m z := Kernel.follows _ (fun _ => Packet.empty n) hz
  exact ⟨z,f,a.regular ctl f,a.successful ctl f,b,c⟩

end Admissible
end TreePacking743.Book

/- A single absolute error bound valid throughout the placement. -/

namespace TreePacking743.Book
open Real Finset Survey
open scoped Classical
variable {n i : ℕ} {B : Book n} {D K ε : ℝ}

noncomputable def band (n : ℕ) (K ε : ℝ) := factor K*maximum K ε*n

namespace Admissible
variable (a : B.Admissible D K ε)
include a

theorem factor_one : 1 ≤ factor K := by
  unfold factor
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ a.unit))
    (one_le_exp (by positivity))

theorem band_allow (le : i ≤ B.m) : allowance n K ε i*n ≤ band n K ε := by
  apply mul_le_mul_of_nonneg_right _ a.nn.le
  exact (a.high le).trans (le_mul_of_one_le_left
    ((a.positive i).trans (a.high le)) a.factor_one)

theorem band_eps : ε*n ≤ band n K ε :=
  le_trans (mul_le_mul_of_nonneg_right
    (by linarith only [a.low B.m,a.ep] : ε ≤ allowance n K ε B.m) a.nn.le)
    (a.band_allow le_rfl)

theorem band_four : 4 ≤ band n K ε := a.large.trans a.band_eps
theorem band_deg : D ≤ band n K ε := a.cap.trans a.band_eps
theorem band_nonneg : 0 ≤ band n K ε := (by norm_num : (0:ℝ) ≤ 4).trans a.band_four

theorem band_scale (lt : i < B.m) : 3*K*amount n K ε i ≤ band n K ε := by
  have rate := a.rates lt
  have hi := mul_le_mul_of_nonneg_left (a.high lt.le)
    ((by norm_num : (0:ℝ) ≤ 1).trans a.factor_one)
  have c := (div_le_iff₀ a.nn).mp ((a.limit_cost i).trans hi)
  have u : 3*K ≤ 4000*K^4 :=
    mul_le_mul (by norm_num) (le_self_pow₀ a.unit (by decide : (4:ℕ) ≠ 0)) a.kp.le (by norm_num)
  exact (mul_le_mul_of_nonneg_right u rate.tp.le).trans c

theorem band_amount (lt : i < B.m) : amount n K ε i ≤ band n K ε :=
  (le_mul_of_one_le_left (a.rates lt).tp.le
    (by linarith only [a.unit] : 1 ≤ 3*K)).trans (a.band_scale lt)

theorem fraction (lt : i < B.m) :
    0 ≤ (B.job i).fraction ∧ (B.job i).fraction ≤ 1 := by
  have h : ((B.job i).steps:ℝ) ≤ n := by exact_mod_cast (a.proper i lt).steps
  exact ⟨div_nonneg (sub_nonneg.mpr h) a.nn.le,
    (div_le_one a.nn).mpr (sub_le_self _ (by positivity))⟩

theorem shift_small (lt : i < B.m) :
    |B.density (i+1)-B.density i| * n ≤ 2 := by
  have hn := a.nn
  rw [density_step,sub_right_comm,sub_self,zero_sub,abs_neg,Job.shift,
    abs_of_nonneg (div_nonneg (a.proper i lt).darts0 (by positivity))]
  field_simp
  linarith only [(a.proper i lt).darts1]

end Admissible
end TreePacking743.Book

/- Propagate tests created during the process to a later residual graph. -/

namespace TreePacking743.Book
open Finset Survey SimpleGraph
open scoped Classical
variable {n i j l r : ℕ} {B : Book n} {D K ε : ℝ} {w : History (Packet n)}

noncomputable def sectionSize (w : History (Packet n)) (l : ℕ) (x : Fin n)
    (A : Finset (Fin n)) : ℝ := ((host l w).neighborFinset x ∩ A).card

theorem section_tally (w : History (Packet n)) (l : ℕ) (x : Fin n) (A : Finset (Fin n)) :
    tally (host l w) {x} (ink A) = sectionSize w l x A := by
  rw [ink_tally,one]; rfl

namespace Admissible
variable (a : B.Admissible D K ε) (g : B.Good D K ε w)
include a g

theorem transport {Z : History (Packet n) → Fin n → ℝ} {x : Fin n} {q u : ℝ}
    (k : Known r Z) (le : r ≤ l) (endle : l ≤ B.m)
    (h : Probe {x} (Z w) D) (test : B.Quiet D K ε r l {x} Z w)
    (base : tally (host r w) {x} (Z w) - B.density r*q ≤ u)
    (lo : 0 ≤ u) :
    tally (host l w) {x} (Z w) - B.density l*q ≤ u + band n K ε ∧
      (∀ _ : ∀ v, Z w v ≤ 1,
      -(tally (host r w) {x} (Z w) - B.density r*q) ≤ u →
      -(tally (host l w) {x} (Z w) - B.density l*q) ≤ u + band n K ε) := by
  have z := a.track k le endle h (fun i hi => diet (g.regular i (hi.le.trans endle)))
    g.follows test
  have id : B.discount {x} l r * (B.density r*q) = B.density l*q := by
    rw [discount,card_singleton,pow_one,← mul_assoc,div_mul_cancel₀ _ (a.pos (le.trans endle)).ne']
  obtain ⟨pos,upper⟩ := a.discount_bounds le endle {x}
  have bound : allowance n K ε l*n - ε*n ≤ band n K ε :=
    (sub_le_self _ (mul_nonneg a.ep.le a.nn.le)).trans (a.band_allow endle)
  have mul := (mul_le_mul_of_nonneg_left base pos).trans (mul_le_of_le_one_left lo upper)
  rw [mul_sub,id] at mul
  refine ⟨by linarith only [z.1,mul,bound],fun light low => ?_⟩
  have second := (mul_le_mul_of_nonneg_left low pos).trans (mul_le_of_le_one_left lo upper)
  rw [mul_neg,mul_sub,id] at second
  linarith only [second,z.2 light,bound]

theorem propagate {A : Finset (Fin n)} {x : Fin n} {q u : ℝ}
    (le : i ≤ j) (jl : j < l) (endle : l ≤ B.m) (eq : A = (w i).palette ∩ (w j).palette)
    (base : |sectionSize w (j+1) x A - B.density (j+1)*q| ≤ u) :
    |sectionSize w l x A - B.density l*q| ≤ u + band n K ε := by
  subst A
  have seen := (g.watched i (le.trans_lt (jl.trans_le endle)) j (jl.trans_le endle) l endle x).1
  rw [max_eq_right le] at seen
  have known := colors_known (n := n) i j
  rw [max_eq_right le] at known
  rw [← section_tally] at base ⊢
  have b := abs_le.mp base
  have result := a.transport g known jl endle (indicator (by simp) a.degree _) seen
    b.2 ((abs_nonneg _).trans base)
  rw [abs_le]
  exact ⟨neg_le.mp (result.2 (fun _ => flag_le_one _) (neg_le.mp b.1)),result.1⟩

theorem changed (lt : i < B.m) (x : Fin n) (A : Finset (Fin n)) :
    |sectionSize w (i+1) x A - sectionSize w i x A| ≤ 4*band n K ε := by
  have q := g.placed i lt
  rw [← section_tally,← section_tally,abs_sub_comm,step,lost]
  rw [abs_of_nonneg (loss_nonneg (W := ink A) _ _ _ (fun _ => flag_nonneg _))]
  exact (loss_bound (W := ink A) (R := {x}) (host i w) (by simp) (fun _ => flag_le_one _) q.deg a.dp.le).trans
    (mul_le_mul_of_nonneg_left a.band_deg (by norm_num))

end Admissible
end TreePacking743.Book

/- A newly created palette samples each earlier palette inside each
neighborhood. Its correlation bound then persists under all later cuts. -/

namespace TreePacking743.Book
open Finset Survey
open scoped Classical
variable {n i j l : ℕ} {B : Book n} {D K ε : ℝ} {w : History (Packet n)}

namespace Admissible
variable (a : B.Admissible D K ε) (g : B.Good D K ε w)
include a

theorem price_step (lt : i < B.m) {q : ℝ} (q0 : 0 ≤ q) (qn : q ≤ n) :
    |B.density (i+1)*q - B.density i*q| ≤ band n K ε := by
  rw [← sub_mul,abs_mul,abs_of_nonneg q0]
  apply (mul_le_mul_of_nonneg_left qn (abs_nonneg _)).trans
  exact (a.shift_small lt).trans (by linarith only [a.band_four])

include g

theorem add_palette (lt : i < B.m) (x : Fin n) (A : Finset (Fin n))
    (test : (host i w).neighborFinset x ∩ A ∈ tests i w)
    {q u : ℝ} (q0 : 0 ≤ q) (qn : q ≤ n)
    (initial : |sectionSize w i x A - B.density i*q| ≤ u) :
    |sectionSize w (i+1) x (A ∩ (w i).palette) - B.density (i+1)*(q*(B.job i).fraction)| ≤
      u + 6*band n K ε := by
  let r := (B.job i).fraction
  obtain ⟨r0,r1⟩ := a.fraction lt
  have cost := a.price_step lt (mul_nonneg q0 r0) ((mul_le_of_le_one_right q0 r1).trans qn)
  have mixed := ((g.placed i lt).accuracy _ test).trans (a.band_amount lt)
  rw [inter_comm (w i).palette,inter_assoc] at mixed
  have e : |sectionSize w i x (A ∩ (w i).palette) - r*sectionSize w i x A| ≤ band n K ε := mixed
  have scaled := (mul_le_of_le_one_left (abs_nonneg _) r1).trans initial
  rw [← abs_of_nonneg r0,← abs_mul,mul_sub] at scaled
  unfold r at e
  have change := a.changed g lt x (A ∩ (w i).palette)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp cost,abs_le.mp e,abs_le.mp scaled,abs_le.mp change]

theorem palette (lt : i < l) (le : l ≤ B.m) (x : Fin n) :
    |sectionSize w l x (w i).palette - B.density l*((n:ℝ)*(B.job i).fraction)| ≤
      8*band n K ε := by
  have initial : |sectionSize w i x univ - B.density i*(n:ℝ)| ≤ band n K ε := by
    have u := (g.regular i (lt.le.trans le) {x} (by simp)).trans (a.band_allow (lt.le.trans le))
    simpa [sectionSize] using u
  have z := a.add_palette g (lt.trans_le le) x univ (by rw [inter_univ]; exact test_one i w x)
    a.nn.le le_rfl initial
  rw [univ_inter] at z
  have next := a.propagate g (i := i) (j := i) le_rfl lt le (by rw [inter_self]) z
  exact next.trans (le_of_eq (by ring))

theorem both (ij : i < j) (jl : j < l) (le : l ≤ B.m) (x : Fin n) :
    |sectionSize w l x ((w i).palette ∩ (w j).palette) -
      B.density l*((n:ℝ)*(B.job i).fraction*(B.job j).fraction)| ≤ 15*band n K ε := by
  have initial := a.palette g ij (jl.le.trans le) x
  obtain ⟨lo,hi⟩ := a.fraction (ij.trans (jl.trans_le le))
  have z := a.add_palette g (jl.trans_le le) x (w i).palette (test_pair ij w x)
    (mul_nonneg a.nn.le lo) (mul_le_of_le_one_right a.nn.le hi) initial
  exact (a.propagate g ij.le jl le rfl z).trans (le_of_eq (by ring))

end Admissible
end TreePacking743.Book

/- Simultaneous packing theorem for a sequence with unused labels in
every row. The palette sizes may depend on the row. -/

namespace TreePacking743.Book
open Finset SimpleGraph Survey
open scoped Classical
variable {n i j : ℕ} {B : Book n} {D K ε : ℝ} {w : History (Packet n)}

structure Packed (B : Book n) (t : ℝ) (w : History (Packet n)) : Prop where
  cert : ∀ i < B.m, (B.job i).cert (w i)
  disjoint : ∀ i < B.m, ∀ j < B.m, i ≠ j → Disjoint (w i).cut.edgeSet (w j).cut.edgeSet
  regular : Four (host B.m w) (B.density B.m) t
  loads : ∀ x y, |(∑ i ∈ range B.m, (w i).load x y) - ∑ i ∈ range B.m, (B.job i).goal x y| ≤ t
  palette : ∀ i < B.m, ∀ x,
    |sectionSize w B.m x (w i).palette - B.density B.m*((n:ℝ)*(B.job i).fraction)| ≤ t
  both : ∀ i < B.m, ∀ j < B.m, i ≠ j → ∀ x,
    |sectionSize w B.m x ((w i).palette ∩ (w j).palette) -
      B.density B.m*((n:ℝ)*(B.job i).fraction*(B.job j).fraction)| ≤ t
  weight : ∀ i < B.m, ∀ y ∈ (w i).palette,
    Packet.count (host B.m w) (w i).weight y ≤ B.density B.m*(B.job i).mass + t

namespace Admissible
variable (a : B.Admissible D K ε)
include a

theorem weight (g : B.Good D K ε w) (lt : i < B.m) (y : Fin n) (hy : y ∈ (w i).palette) :
    Packet.count (host B.m w) (w i).weight y ≤
      B.density B.m*(B.job i).mass + 3*band n K ε := by
  have p := g.placed i lt
  have m := a.proper i lt
  have q : Probe {y} (weights i w) D :=
    ⟨by simp,p.nonneg,p.cap,p.total.le.trans m.mass1,.inr ⟨y,rfl⟩⟩
  have init : tally (host (i+1) w) {y} (weights i w) - B.density (i+1)*(B.job i).mass ≤
      2*band n K ε := by
    have u := tally_mono (earlier (Nat.le_succ i) w) {y} p.nonneg
    rw [Survey.single (host i w)] at u
    unfold weights
    linarith only [u,p.bound y hy,a.band_scale lt,abs_le.mp (a.price_step lt m.mass0 m.mass1)]
  have v := (a.transport g (weights_known i) lt le_rfl q (g.watched i lt i lt B.m le_rfl y).2
    init (mul_nonneg (by norm_num) a.band_nonneg)).1
  rw [Survey.single,weights] at v
  linarith only [v]

theorem packed {t : ℝ} (cost : 15*band n K ε ≤ t) :
    ∃ w, B.Packed t w := by
  obtain ⟨w,g⟩ := a.good
  have hn := a.band_nonneg
  have one : band n K ε ≤ t := by linarith only [cost,hn]
  refine ⟨w,fun i hi => (g.placed i hi).cert,?_,?_,?_,?_,?_,?_⟩
  · intro i hi j hj ne
    rcases ne.lt_or_gt with u|u
    · exact success_pair g.placed u hj
    · exact (success_pair g.placed u hi).symm
  · intro R hr
    exact (g.regular B.m le_rfl R hr).trans ((a.band_allow le_rfl).trans one)
  · exact fun x y => (a.loads g.balanced g.regular x y).trans ((a.band_allow le_rfl).trans one)
  · exact fun i hi x => (a.palette g hi le_rfl x).trans (by linarith only [cost,hn])
  · intro i hi j hj ne x
    rcases ne.lt_or_gt with u|u
    · exact (a.both g u hj le_rfl x).trans cost
    · rw [inter_comm,mul_right_comm (n:ℝ)]
      exact (a.both g u hi le_rfl x).trans cost
  · exact fun _ lt y hy => (a.weight g lt y hy).trans
      (by linarith only [cost,hn])

end Admissible
end TreePacking743.Book

/- The logarithmic maximum degree suffices for both concentration bounds.
A smaller positive choice of the same constant also works. -/

namespace TreePacking743
open Real Filter

theorem eventual_degree {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ log n ∧ 1 ≤ c*n/log n := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(tendsto_log_atTop.comp cast).eventually (eventually_ge_atTop 1),
    cast.eventually (isLittleO_log_id_atTop.def hc)] with n large small
  change 1 ≤ log n at large
  change ‖log (n:ℝ)‖ ≤ c*‖(n:ℝ)‖ at small
  have pos := zero_lt_one.trans_le large
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos pos,abs_of_nonneg (Nat.cast_nonneg _)] at small
  exact ⟨large,(le_div_iff₀ pos).mpr (by simpa using small)⟩

theorem eventual_budget {C R ε : ℝ} (hc : 1 ≤ C) (hr : 1 ≤ R)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ᶠ n : ℕ in atTop,
      let D := c*n/log n
      4 ≤ ε*n ∧ D ≤ ε*n ∧ RowBudget n ⌊ε*n⌋₊ D ε ∧ Budget n ε C (R*D) := by
  have cp := zero_lt_one.trans_le hc
  have rp := zero_lt_one.trans_le hr
  refine ⟨ε^2/(160*C*R),by positivity,fun c pos h => ?_⟩
  have small := (le_div_iff₀ (by positivity : 0 < 160*C*R)).mp h
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop he
  filter_upwards [eventual_degree pos,grow.eventually (eventually_ge_atTop 4)] with n log high
  change 4 ≤ ε*n at high
  let D := c*n/Real.log n
  have hn : (4:ℝ) ≤ n := high.trans (mul_le_of_le_one_left (by positivity) he1)
  have ln := zero_lt_one.trans_le log.1
  have unit : 1 ≤ D := log.2
  have step : 160*C*(R*D)*Real.log n ≤ ε^2*n := by
    rw [show 160*C*(R*D)*Real.log n = c*(160*C*R)*n by unfold D; field_simp]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n)
  have main : Budget n ε C (R*D) :=
    ⟨by linarith only [hn],he,he1,hc,one_le_mul_of_one_le_of_one_le hr unit,step⟩
  have row := main.reduce hc le_rfl
    (le_mul_of_one_le_left (zero_le_one.trans unit) hr) unit
  have bound : 160*D ≤ ε^2*n := by
    apply le_trans _ row.size
    rw [mul_one]
    exact le_mul_of_one_le_right (by linarith only [unit]) log.1
  have en : D ≤ ε*n := by
    have e := mul_le_mul_of_nonneg_right (pow_le_of_le_one he.le he1 (by decide : (2:ℕ) ≠ 0))
      (Nat.cast_nonneg (α := ℝ) n)
    linarith only [bound,unit,e]
  have round := Nat.lt_floor_add_one (ε*n)
  have bpos : 0 < ⌊ε*n⌋₊ := Nat.floor_pos.mpr (by linarith only [high])
  have b : ε*n/2 ≤ (⌊ε*n⌋₊:ℝ) := by linarith only [round,high]
  exact ⟨high,en,⟨by linarith only [hn],row,bpos,Nat.floor_le (by positivity),
    by linarith only [unit,bound,mul_le_mul_of_nonneg_left b he.le]⟩,main⟩

end TreePacking743

/- Choose the numerical parameters from the final density, the minimum
fraction of unused labels per row, and the requested error. -/

namespace TreePacking743.Book
open Real Filter Finset
open scoped Classical

variable {n i : ℕ} {B : Book n} {d α δ K ε D : ℝ}

structure Scale (d α δ K ε : ℝ) : Prop where
  density : 0 < d
  slack : 0 < α
  unit : 1 ≤ K
  reserve : 1 ≤ K*d
  room : 1 ≤ K*(d*α/2)
  pos : 0 < ε
  cap : ε ≤ 1
  inner : Row.ceiling (maximum K ε) ε K ≤ d*α/2
  outer : 15*(factor K*maximum K ε) ≤ δ

theorem scale_exists (hd : 0 < d) (ha : 0 < α) (ht : 0 < δ) :
    ∃ K ε : ℝ, Scale d α δ K ε := by
  let K := max 1 (max (1/d) (1/(d*α/2)))
  have hk : 1 ≤ K := le_max_left ..
  have h1 : 1 ≤ K*d := (div_le_iff₀ hd).mp ((le_max_left ..).trans (le_max_right ..))
  have h2 : 1 ≤ K*(d*α/2) := (div_le_iff₀ (by positivity : 0 < d*α/2)).mp
    ((le_max_right ..).trans (le_max_right ..))
  let u := (2*exp (factor K) + 3)*exp (6*K^2)
  let v := 30*factor K*exp (factor K)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v factor; have := zero_lt_one.trans_le hk; positivity
  let ε := min 1 (min ((d*α/2)/u) (δ/v))
  have he : 0 < ε := by unfold ε; positivity
  have x : ε ≤ (d*α/2)/u := (min_le_right ..).trans (min_le_left ..)
  have y : ε ≤ δ/v := (min_le_right ..).trans (min_le_right ..)
  refine ⟨K,ε,hd,ha,hk,h1,h2,he,min_le_left ..,?_,?_⟩
  · apply le_trans _ ((le_div_iff₀ hu).mp x)
    exact le_of_eq (by unfold Row.ceiling maximum u; ring)
  · apply le_trans _ ((le_div_iff₀ hv).mp y)
    exact le_of_eq (by unfold maximum v; ring)

theorem final_le (proper : ∀ j < B.m, (B.job j).Proper) (le : i ≤ B.m) :
    B.density B.m ≤ B.density i := by
  unfold density
  apply sub_le_sub_left
  apply sum_le_sum_of_subset_of_nonneg (range_mono le)
  intro j hj _
  exact div_nonneg (proper j (mem_range.mp hj)).darts0 (by positivity)

namespace Scale
variable (s : Scale d α δ K ε)
include s

theorem kp : 0 < K := zero_lt_one.trans_le s.unit

theorem enough (size : i ≤ n) (hn : 0 < (n:ℝ)) : amount n K ε i ≤ d*α/2*n := by
  have hi : allowance n K ε i ≤ maximum K ε :=
    curve.bound hn (mul_nonneg (by norm_num) s.pos.le)
      (by unfold factor; positivity) (by exact_mod_cast size)
  apply mul_le_mul_of_nonneg_right _ hn.le
  apply le_trans _ s.inner
  unfold Row.ceiling
  exact mul_le_mul_of_nonneg_right (add_le_add hi le_rfl) (exp_pos _).le

theorem make (large : 4 ≤ ε*n) (row : RowBudget n ⌊ε*n⌋₊ D ε) (cap : D ≤ ε*n)
    (budget : Budget n ε (4000*K^4) ((4000*K^4/ε)*D))
    (len : B.m ≤ n) (proper : ∀ j < B.m, (B.job j).Proper)
    (ready : ∀ j < B.m, (B.job j).Ready D K ε)
    (space : ∀ j < B.m, α*n ≤ (n:ℝ)-(B.job j).steps) (full : d ≤ B.density B.m) :
    B.Admissible D K ε := by
  refine ⟨large,s.unit,row.cost.unit,cap,len,proper,ready,
    s.reserve.trans (mul_le_mul_of_nonneg_left full s.kp.le),?_,?_⟩
  · intro i hi
    have lo := full.trans (final_le proper hi.le)
    have slack := mul_le_mul lo (space i hi) (mul_nonneg s.slack.le (by positivity))
      (s.density.trans_le lo).le
    have hn := zero_lt_one.trans row.cost.large
    have room := s.enough (hi.le.trans len) hn
    apply le_trans (le_mul_of_one_le_left hn.le s.room)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [slack,room]) s.kp.le
  · rw [threshold,← div_mul_eq_mul_div]
    exact budget

end Scale
end TreePacking743.Book

/- Almost-perfect packing of nonspanning induced forests. Each guest may
carry parent weights and request extra unused-label tests. -/

namespace TreePacking743
open Real Filter Finset SimpleGraph
open scoped Classical

variable {n b m : ℕ} {D K ε d α δ : ℝ}

def Job.Eligible (J : Job n) (D : ℝ) : Prop :=
  J.Proper ∧ ∀ (b : ℕ) (K ε : ℝ), RowBudget n b D ε → 1 ≤ K → J.Ready D K ε

theorem induced_degree {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Set V) [Fintype S] (v : S) :
    (T.induce S).degree v ≤ T.degree v := by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro x hx
  simpa using (show T.Adj v.val x.val from (by simpa using hx : (T.induce S).Adj v x))

theorem induced_max {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Set V) [Fintype S] : (T.induce S).maxDegree ≤ T.maxDegree :=
  (T.induce S).maxDegree_le_of_forall_degree_le _
    fun v => (induced_degree T S v).trans (T.degree_le_maxDegree _)

theorem induced_listing {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (ht : T.IsTree) (S : Set V) [Fintype S] (size : Fintype.card S ≤ n)
    (degree : (T.maxDegree:ℝ) ≤ D) (r : RowBudget n b D ε) :
    ∃ L : Listing (T.induce S),
      ((L.order.late (Fintype.card S) b).card:ℝ) ≤ ε*n := by
  obtain ⟨L,cost⟩ := tree_steps ht S r.pos
  exact ⟨L,r.late (by exact_mod_cast cost) degree size⟩

theorem induced_eligible {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (ht : T.IsTree) (S : Set V) [Fintype S] (W : S → ℝ)
    (deg : (T.maxDegree:ℝ) ≤ D) (size : Fintype.card S ≤ m) (mn : m ≤ n)
    (arcs : (Fintype.card (T.induce S).Dart:ℝ) ≤ 2*n)
    (lo : ∀ x, 0 ≤ W x) (hi : ∀ x, W x ≤ D) (total : ∑ x, W x ≤ n) :
    (forestJob (n := n) (T.induce S) W m).Eligible D := by
  refine ⟨⟨Nat.cast_nonneg _,arcs,sum_nonneg fun _ _ => lo _,total,mn⟩,?_⟩
  intro b K ε r hk
  obtain ⟨L,late⟩ := induced_listing ht S (size.trans mn) deg r
  exact L.ready r hk size mn ((Nat.cast_le.mpr (induced_max T S)).trans deg) late lo hi total

theorem nonspanning (hd : 0 < d) (ha : 0 < α) (ht : 0 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ᶠ n : ℕ in atTop,
    ∀ B : Book n, B.m ≤ n →
      (∀ i < B.m, (B.job i).Eligible (c*n/log n)) →
      (∀ i < B.m, α*n ≤ (n:ℝ)-(B.job i).steps) → d ≤ B.density B.m →
      ∃ w, B.Packed (δ*n) w := by
  obtain ⟨K,ε,s⟩ := Book.scale_exists hd ha ht
  have cost : 1 ≤ 4000*K^4 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ s.unit)
  have rate : 1 ≤ 4000*K^4/ε := (one_le_div s.pos).mpr (s.cap.trans cost)
  obtain ⟨c₀,hc,large⟩ := eventual_budget cost rate s.pos s.cap
  refine ⟨c₀,hc,fun c hc le => ?_⟩
  filter_upwards [large c hc le] with n h
  intro B len ok space endd
  obtain ⟨high,rowD,row,budget⟩ := h
  have admissible := s.make high row rowD budget (B := B) len (fun i hi => (ok i hi).1)
    (fun i hi => (ok i hi).2 _ _ _ row s.unit) space endd
  apply admissible.packed
  rw [Book.band,← mul_assoc]
  exact mul_le_mul_of_nonneg_right s.outer (Nat.cast_nonneg _)

end TreePacking743

/- Density and tolerance scales for the deferred matching. -/

namespace TreePacking743.Reserve
open Real

structure Scale (a K γ ε : ℝ) : Prop where
  density : 0 < a
  unit : 1 ≤ K
  room : 1 ≤ K*(a/72)
  nonneg : 0 ≤ γ
  thin : 100*γ ≤ (a^2)^4
  pos : 0 < ε
  cap : ε ≤ 1
  error : Row.ceiling ε ε K ≤ a/72
  small : 20*K*Row.ceiling ε ε K ≤ a
  slack : 360*ε ≤ a^2
  enough : (Row.ceiling ε ε K + ε)*36 ≤ γ*(a^2)^2
  low : 72*ε ≤ γ

variable {a K γ ε : ℝ}

theorem scale_exists (ha : 0 < a) : ∃ K γ ε : ℝ, Scale a K γ ε := by
  let K := max 1 (1/(a/72))
  have hk : 1 ≤ K := le_max_left ..
  have kp := zero_lt_one.trans_le hk
  let γ := (a^2)^4/100
  have hg : 0 < γ := by unfold γ; positivity
  let u := 4*exp (6*K^2)
  have hu : 0 < u := by unfold u; positivity
  let ε := min 1 (min ((a/72)/u) (min (a/(20*K*u))
    (min (a^2/360) (min (γ*(a^2)^2/((u+1)*36)) (γ/72)))))
  have he : 0 < ε := by unfold ε; positivity
  have h : ε ≤ 1 ∧ ε ≤ (a/72)/u ∧ ε ≤ a/(20*K*u) ∧ ε ≤ a^2/360 ∧
      ε ≤ γ*(a^2)^2/((u+1)*36) ∧ ε ≤ γ/72 := by
    simp only [← le_min_iff]
    exact le_rfl
  obtain ⟨h1,er,sm,sl,en,lo⟩ := h
  have eq : Row.ceiling ε ε K = ε*u := by unfold Row.ceiling u; ring
  refine ⟨K,γ,ε,ha,hk,(div_le_iff₀ (by positivity : 0 < a/72)).mp
    (le_max_right ..),hg.le,le_of_eq (by unfold γ; ring),he,h1,?_,?_,?_,?_,?_⟩
  · rw [eq]
    exact (le_div_iff₀ hu).mp er
  · rw [eq]
    apply le_trans _ ((le_div_iff₀ (by positivity : 0 < 20*K*u)).mp sm)
    exact le_of_eq (by ring)
  · rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 360)).mp sl
  · rw [eq]
    apply le_trans _ ((le_div_iff₀ (by positivity : 0 < (u+1)*36)).mp en)
    exact le_of_eq (by ring)
  · rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 72)).mp lo

end TreePacking743.Reserve

/- Every tree has a linear-sized independent set of vertices, all of
the same degree, with that degree equal to one or two. -/

namespace TreePacking743
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

def Free (T : SimpleGraph V) (Z : Finset V) := ∀ x ∈ Z, ∀ y ∈ Z, ¬ T.Adj x y

theorem free_third (A : Finset V) (low : ∀ v ∈ A, T.degree v ≤ 2) :
    ∃ Z ⊆ A, Free T Z ∧ A.card ≤ 3 * Z.card := by
  let choices := A.powerset.filter (Free T)
  have ne : choices.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨Z,hz,maxi⟩ := exists_max_image choices card ne
  obtain ⟨sub,free⟩ := mem_filter.mp hz
  have inc := mem_powerset.mp sub
  let B (x : V) := insert x (T.neighborFinset x)
  have cover : A ⊆ Z.biUnion B := by
    intro v hv
    by_contra out
    have miss (x) (hx : x ∈ Z) : v ∉ B x :=
      fun h => out (mem_biUnion.mpr ⟨x,hx,h⟩)
    have nv : v ∉ Z := fun h => miss v h (mem_insert_self ..)
    have bad (x) (hx : x ∈ Z) : ¬ T.Adj x v :=
      fun e => miss x hx (mem_insert_of_mem (by simpa using e))
    have more : Free T (insert v Z) := by
      intro x hx y hy e
      rcases mem_insert.mp hx with rfl|hxZ <;> rcases mem_insert.mp hy with rfl|hyZ
      · exact e.ne rfl
      · exact bad y hyZ e.symm
      · exact bad x hxZ e
      · exact free x hxZ y hyZ e
    have larger := maxi (insert v Z) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hv,inc⟩),more⟩)
    rw [card_insert_of_notMem nv] at larger
    omega
  refine ⟨Z,inc,free,(card_le_card cover).trans (card_biUnion_le.trans ?_)⟩
  have small (v) (hv : v ∈ Z) : (B v).card ≤ 3 := by
    apply (card_insert_le ..).trans
    rw [card_neighborFinset_eq_degree]
    exact Nat.succ_le_succ (low v (inc hv))
  exact (sum_le_sum small).trans (by simp [mul_comm])

theorem many_equal [Nontrivial V] (ht : T.IsTree) :
    ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ ∃ A : Finset V,
      (∀ v ∈ A, T.degree v = d) ∧ Fintype.card V ≤ 6*A.card := by
  let A := univ.filter fun v => T.degree v = 1
  let B := univ.filter fun v => T.degree v = 2
  let C := univ.filter fun v => 3 ≤ T.degree v
  have cover : univ ⊆ A ∪ B ∪ C := by
    intro v _
    have pos := ht.connected.preconnected.degree_pos_of_nontrivial v
    simp only [A,B,C,mem_union,mem_filter,mem_univ,true_and]
    omega
  have size := card_le_card cover
  rw [card_univ] at size
  have count : 3*C.card ≤ 2*Fintype.card V := by
    have le := sum_le_sum (s := C) (f := fun _ => 3) (g := fun v => T.degree v)
      (fun _ h => (mem_filter.mp h).2)
    have large := le.trans (sum_le_sum_of_subset (subset_univ C))
    rw [sum_const,smul_eq_mul,T.sum_degrees_eq_twice_card_edges] at large
    have := ht.card_edgeFinset
    omega
  have l := card_union_le A B
  have r := card_union_le (A ∪ B) C
  rcases le_total B.card A.card with e|e
  · exact ⟨1,.inl rfl,A,fun _ h => (mem_filter.mp h).2,by omega⟩
  · exact ⟨2,.inr rfl,B,fun _ h => (mem_filter.mp h).2,by omega⟩

theorem independent_tail [Nontrivial V] (ht : T.IsTree) :
    ∃ Z : Finset V, Free T Z ∧ Fintype.card V ≤ 18*Z.card ∧
      ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ ∀ v ∈ Z, T.degree v = d := by
  obtain ⟨d,hd,A,hA,c⟩ := many_equal ht
  obtain ⟨Z,hZ,f,k⟩ := free_third (T := T) A (fun v hv => by rw [hA v hv]; omega)
  exact ⟨Z,f,by omega,d,hd,fun v hv => hA v (hZ hv)⟩

end TreePacking743

/- Observe the same choice on behalf of several members of a finite family.
Each member can be given a weight known just before its test. -/

namespace TreePacking743
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {V : Type} {e : A → ℕ} {m n : ℕ} {D : ℝ}

structure Timed (e : A → ℕ) (m : ℕ) (D : ℝ) : Prop where
  lt : ∀ a, e a < m
  size : ∀ i, ((univ.filter fun a => e a = i).card:ℝ) ≤ D

namespace Timed

noncomputable def count (e : A → ℕ) (i : ℕ) : ℝ := (univ.filter fun a => e a = i).card

theorem collect (ht : Timed e m D) (f : A → ℝ) :
    (∑ i ∈ range m, ∑ a ∈ univ.filter (fun a => e a = i), f a) = ∑ a, f a := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ht.lt a]

theorem total (ht : Timed e m D) :
    ∑ i ∈ range m, count e i = Fintype.card A := by
  simpa [count] using ht.collect (fun _ => 1)

noncomputable def mass (e : A → ℕ) (W : A → History V → ℝ) (i : ℕ) (w : History V) :=
  ∑ a ∈ univ.filter (fun a => e a = i), W a w

structure Predictable (e : A → ℕ) (W : A → History V → ℝ) : Prop where
  prior : ∀ a, Known (e a) (W a)
  unit : ∀ a w, 0 ≤ W a w ∧ W a w ≤ 1

namespace Predictable
variable {W : A → History V → ℝ} (g : Predictable e W)
include g

theorem known (i : ℕ) : Known i (mass e W i) := by
  intro w z eq
  apply sum_congr rfl
  intro a ha
  exact g.prior a w z (eq.mono (mem_filter.mp ha).2.le)

theorem bounds (i : ℕ) (w : History V) : 0 ≤ mass e W i w ∧ mass e W i w ≤ count e i := by
  refine ⟨sum_nonneg (fun a _ => (g.unit a w).1),?_⟩
  exact (sum_le_sum (s := univ.filter (fun a => e a = i))
    (fun a _ => (g.unit a w).2)).trans (by simp [count])

end Predictable

noncomputable def hits (e : A → ℕ) (W : A → History (Fin n) → ℝ) (T : Finset (Fin n))
    (i : ℕ) (w : History (Fin n)) := mass e W i w * Row.observe T i w

variable {W : A → History (Fin n) → ℝ} {X : Row n} {T : Finset (Fin n)}
  {w : History (Fin n)} {ε p K ξ : ℝ} {b : ℕ}

theorem hit_sum (ht : Timed e m D) (T : Finset (Fin n)) (w : History (Fin n))
    (W : A → History (Fin n) → ℝ) :
    ∑ i ∈ range m, hits e W T i w = ∑ a, W a w * Row.observe T (e a) w := by
  rw [← ht.collect (fun a => W a w * Row.observe T (e a) w)]
  apply sum_congr rfl
  intro i _
  rw [hits,mass,sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

theorem bounded (g : Predictable e W) (X : Row n) (T : Finset (Fin n)) (m : ℕ) :
    X.process.Bounded (hits e W T) (count e) (count e) m := by
  refine X.process.bounded_of_range ?_ ?_ (fun _ => X.start)
  · intro i _ w z h
    rw [hits,hits,g.known i _ _ (h.mono (Nat.le_succ i)),Row.obs_known T i w z h]
  · intro i _ w
    obtain ⟨lo,hi⟩ := g.bounds i w
    exact ⟨mul_nonneg lo (flag_nonneg _),(mul_le_of_le_one_right lo (flag_le_one _)).trans hi⟩

theorem likely (s : X.Setup m b p K ξ ε D) (ht : Timed e m D) (size : Fintype.card A ≤ n)
    (g : Predictable e W) (T : Finset (Fin n)) :
    (X.path m).Likely (2/(n:ℝ)^40)
      (fun z => |X.process.err (hits e W T) m z| ≤ ε*n) := by
  apply (bounded g X T m).likely _ le_rfl s.budget (fun i _ => ht.size i)
  rw [ht.total,one_mul]
  exact_mod_cast size

end Timed
end TreePacking743

/- For a label still unused at the end, every step had conditional
probability close to p of landing next to that label. -/

namespace TreePacking743.Timed
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {n m : ℕ} {K p D t ε : ℝ} {e f : A → ℕ}
  {X : Row n} {W : A → History (Fin n) → ℝ} {w : History (Fin n)} {y : Fin n}

theorem lower (ht : Timed e m D) (g : Predictable e W)
    (safe : ∀ i ≤ m, X.Stable p K t i w) (small : K*(t+t)/n ≤ p/10)
    (hy : y ∈ X.avail m w)
    (ok : |X.process.err (hits e W (X.N y)) m w| ≤ ε*n) :
    (9*p/10)*(∑ a, W a w) - ε*n ≤ ∑ a, W a w * Row.observe (X.N y) (e a) w := by
  let T := X.N y
  have per (i) (hi : i ∈ range m) :
      9*p/10 * mass e W i w ≤ X.process.step i (hits e W T i) w := by
    have le := (mem_range.mp hi).le
    have now := safe i le
    have hit := now.unused (X.mono le w hy)
    rw [show hits e W T i = fun z => mass e W i z * Row.observe T i z from rfl,
      X.process.step_scale (g.known i),now.observation,mul_comm]
    exact mul_le_mul_of_nonneg_left (by unfold T; linarith only [(abs_le.mp hit).1,small])
      (g.bounds i w).1
  have h := sum_le_sum per
  rw [← mul_sum,show (∑ i ∈ range m, mass e W i w) = ∑ a, W a w from ht.collect (fun a => W a w)] at h
  rw [Kernel.err] at ok
  simp only [Kernel.noise,sum_sub_distrib,ht.hit_sum] at ok
  unfold T at h
  linarith only [h,(abs_le.mp ok).1]

noncomputable def first (A : Type) (n : ℕ) (_ : A) (_ : History (Fin n)) : ℝ := 1

omit [Fintype A] in
theorem first_predictable (e : A → ℕ) (n : ℕ) : Predictable e (first A n) :=
  ⟨fun _ _ _ _ => rfl,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩

noncomputable def retain (e f : A → ℕ) (T : Finset (Fin n)) (a : A)
    (w : History (Fin n)) := if e a < f a then Row.observe T (e a) w else 1

omit [Fintype A] in
theorem retain_predictable (e f : A → ℕ) (T : Finset (Fin n)) :
    Predictable f (retain e f T) := by
  constructor
  · intro a w z eq
    by_cases lt : e a < f a
    · simp only [retain,lt,if_true,Row.obs_known T (e a) w z (eq.mono lt)]
    · simp [retain,lt]
  · intro a w
    unfold retain
    split
    · exact ⟨flag_nonneg _,flag_le_one _⟩
    · exact ⟨zero_le_one,le_rfl⟩

def Tested (X : Row n) (m : ℕ) (ε : ℝ) (e f : A → ℕ) (w : History (Fin n)) :=
  ∀ y, |X.process.err (hits e (first A n) (X.N y)) m w| ≤ ε*n ∧
    |X.process.err (hits f (retain e f (X.N y)) (X.N y)) m w| ≤ ε*n

theorem tested {b : ℕ} {ξ : ℝ} (s : X.Setup m b p K ξ ε D)
    (he : Timed e m D) (hf : Timed f m D) (size : Fintype.card A ≤ n) :
    (X.path m).Likely (1/(n:ℝ)^26) (Tested X m ε e f) := by
  have both (y) := (likely s he size (first_predictable e n) (X.N y)).and
    (likely s hf size (retain_predictable e f (X.N y)) (X.N y))
  apply (Law.likely_finite _ both).weaken _ (fun _ _ h => h)
  rw [Fintype.card_fin]
  have := s.large
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) s.two 13]

end TreePacking743.Timed

/- A surviving label can complete many of the reserved positions.
For a degree-two position test its two endpoints in chronological order. -/

namespace TreePacking743.Timed
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {n m d : ℕ} {K p D t ε : ℝ} {e f : A → ℕ}
  {X : Row n} {w : History (Fin n)} {y : Fin n}

def ends (e f : A → ℕ) (w : History (Fin n)) (a : A) : Finset (Fin n) := {w (e a),w (f a)}

omit [Fintype A] in
theorem retain_eq (le : ∀ a, e a ≤ f a) (X : Row n) (w : History (Fin n)) (y : Fin n) (a : A) :
    retain e f (X.N y) a w * Row.observe (X.N y) (f a) w =
      flag (y ∈ bundle X.G (ends e f w a)) := by
  rcases (le a).eq_or_lt with eq|lt
  · simp [ends,retain,Row.observe,eq,SimpleGraph.adj_comm (u := y)]
  · simp [ends,retain,Row.observe,lt,SimpleGraph.adj_comm (u := y),flag_and]

theorem Tested.many (ok : Tested X m ε e f w)
    (he : Timed e m D) (hf : Timed f m D) (le : ∀ a, e a ≤ f a)
    (shape : (d = 1 ∧ ∀ a, e a = f a) ∨ d = 2)
    (safe : ∀ i ≤ m, X.Stable p K t i w) (small : K*(t+t)/n ≤ p/10)
    (slack : 10*(ε*n) ≤ p^2*Fintype.card A) (hy : y ∈ X.avail m w) :
    p^d*Fintype.card A/2 ≤
      ((univ.filter (fun a => y ∈ bundle X.G (ends e f w a))).card:ℝ) := by
  let M : ℝ := Fintype.card A
  have safe' := safe m le_rfl
  have hp := safe'.pos
  have c := safe'.cap
  have mn : 0 ≤ M := Nat.cast_nonneg _
  have lo : 0 ≤ p^2*M := by positivity
  have p2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le c) mn
  rw [← sq] at p2
  have first := he.lower (first_predictable e n) safe small hy (ok y).1
  simp only [Timed.first,sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul] at first
  have last := hf.lower (retain_predictable e f (X.N y)) safe small hy (ok y).2
  simp only [retain_eq le X w y,flag_sum] at last
  rcases shape with ⟨rfl,eq⟩|rfl
  · have id (a : A) : retain e f (X.N y) a w = 1 := by simp [retain,eq a]
    simp only [id,sum_const,card_univ,nsmul_eq_mul,mul_one] at last
    unfold M at *
    rw [pow_one]
    linarith only [last,slack,p2,lo]
  · have cmp (a) (_ : a ∈ univ) :
        Row.observe (X.N y) (e a) w ≤ retain e f (X.N y) a w := by
      unfold retain
      split
      · exact le_rfl
      · exact flag_le_one _
    have prior := first.trans (sum_le_sum cmp)
    have u := mul_le_mul_of_nonneg_left prior (by positivity : 0 ≤ 9*p/10)
    have v := mul_le_mul_of_nonneg_left slack hp.le
    have u2 := mul_le_mul_of_nonneg_left c lo
    unfold M at *
    linarith only [lo,last,u,v,u2,slack]

end TreePacking743.Timed

/-
# A perfect matching from degree and typical codegree bounds

A deficient set misses a right vertex, so the right degree bound limits its size.
Summing squared deviations of the column counts from the target degree over the
neighborhood gives a contradiction, even allowing exceptional pairs of rows.
-/

namespace Bare743
open Finset

theorem column_moments {X Y : Type*} [DecidableEq Y]
    (A : X → Finset Y) (S : Finset X) (t : ℝ) :
    2 * t * (∑ i ∈ S, ((A i).card : ℝ)) ≤
      (∑ i ∈ S, ∑ j ∈ S, ((A i ∩ A j).card : ℝ)) + (S.biUnion A).card * t ^ 2 := by
  let U := S.biUnion A
  let a : X → Y → ℝ := fun i y => if y ∈ A i then 1 else 0
  let d (y : Y) := ∑ i ∈ S, a i y
  have cnt (B : Finset Y) (hB : B ⊆ U) :
      (∑ y ∈ U, if y ∈ B then (1 : ℝ) else 0) = B.card := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hB]
    simp
  have first : ∑ y ∈ U, d y = ∑ i ∈ S, ((A i).card : ℝ) := by
    unfold d
    rw [sum_comm]
    exact sum_congr rfl fun i hi => cnt (A i) (subset_biUnion_of_mem A hi)
  have second : (∑ y ∈ U, d y ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, ((A i ∩ A j).card : ℝ) := by
    unfold d
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← cnt (A i ∩ A j) (inter_subset_left.trans (subset_biUnion_of_mem A hi))]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : y ∈ A i <;> simp [a, h]
  have h := sum_le_sum (s := U) (f := fun y => 2 * t * d y)
    (g := fun y => d y ^ 2 + t ^ 2) fun y _ => by nlinarith [sq_nonneg (d y - t)]
  rw [← mul_sum, first, sum_add_distrib, second, sum_const, nsmul_eq_mul] at h
  exact h

theorem typical_row {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : X → Finset Y) (S : Finset X) (i : X) (M C E : ℝ)
    (hM : (Fintype.card Y : ℝ) = M) (hC : 0 ≤ C)
    (bad : ((univ.filter fun j => C < ((A i ∩ A j).card : ℝ)).card : ℝ) ≤ E) :
    (∑ j ∈ S, ((A i ∩ A j).card : ℝ)) ≤ S.card * C + E * M := by
  let b (j : X) := C < ((A i ∩ A j).card : ℝ)
  have hn : 0 ≤ M := hM ▸ Nat.cast_nonneg _
  have hf : ((S.filter b).card : ℝ) ≤ E := by
    apply le_trans _ bad
    exact_mod_cast card_le_card (filter_subset_filter b (subset_univ S))
  calc
    _ ≤ ∑ j ∈ S, (C + if b j then M else 0) := by
      refine sum_le_sum fun j _ => ?_
      split
      · have h : ((A i ∩ A j).card : ℝ) ≤ Fintype.card Y := by
          exact_mod_cast card_le_univ (A i ∩ A j)
        linarith
      · next h => simpa using le_of_not_gt h
    _ = S.card * C + ((S.filter b).card : ℝ) * M := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hf hn) _

private theorem typical_numeric {p ε M D : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ ε) (hsmall : 100 * ε ≤ p ^ 4)
    (hM : 0 ≤ M) (hD : D ≤ M - p * M / 2) :
    D * ((1 + ε) * p ^ 2 * M) + ε * M * M + (p * M) ^ 2 ≤
      2 * (p * M) * ((1 - ε) * p * M) := by
  have h₁ : 100 * ε ≤ p ^ 3 :=
    hsmall.trans (pow_le_pow_of_le_one hp.le hp1 (by decide))
  have h₂ : ε * p ^ 2 ≤ ε := mul_le_of_le_one_right he (pow_le_one₀ hp.le hp1)
  have h₃ : (1 - p / 2) * ((1 + ε) * p ^ 2) + ε + p ^ 2 ≤ 2 * p * ((1 - ε) * p) := by
    linarith only [h₁, h₂, he, show 0 ≤ ε * p ^ 3 by positivity]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg M)
  have h₅ := mul_le_mul_of_nonneg_right hD (show 0 ≤ (1 + ε) * p ^ 2 * M by positivity)
  linarith only [h₄, h₅]

/-- A balanced bipartite graph with high degrees and few excessive codegrees
at each left vertex admits a perfect matching. The exceptional row count includes
the diagonal whenever its codegree exceeds the stated bound. -/
theorem typicalHall {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : X → Finset Y) (p ε : ℝ) (hcard : Fintype.card X = Fintype.card Y)
    (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ ε) (hsmall : 100 * ε ≤ p ^ 4)
    (hleft : ∀ x, (1 - ε) * p * (Fintype.card X : ℝ) ≤ (A x).card)
    (hright : ∀ y, p * (Fintype.card X : ℝ) / 2 ≤ (univ.filter fun x => y ∈ A x).card)
    (hcode : ∀ x, ((univ.filter fun x' => (1 + ε) * p ^ 2 * (Fintype.card X : ℝ) <
        (A x ∩ A x').card).card : ℝ) ≤ ε * (Fintype.card X : ℝ)) :
    ∃ f : X ≃ Y, ∀ x, f x ∈ A x := by
  suffices hall : ∀ S : Finset X, S.card ≤ (S.biUnion A).card by
    obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_exists_injective A).mp hall
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩), h⟩
  intro S
  by_contra! bad
  let M : ℝ := Fintype.card X
  let C := (1 + ε) * p ^ 2 * M
  have hM : 0 < M := by
    unfold M
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) bad).trans_le (card_le_univ S)
  have missing : (S.biUnion A).card < (univ : Finset Y).card := by
    rw [card_univ, ← hcard]
    exact bad.trans_le (card_le_univ S)
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card missing
  have dis : Disjoint S (univ.filter fun i => y ∈ A i) :=
    disjoint_left.mpr fun i hi h => hy (mem_biUnion.mpr ⟨i, hi, (mem_filter.mp h).2⟩)
  have size : (S.card : ℝ) ≤ M - p * M / 2 := by
    have h := card_le_univ (S ∪ univ.filter fun i => y ∈ A i)
    rw [card_union_of_disjoint dis] at h
    have h' : (S.card : ℝ) + (univ.filter fun i => y ∈ A i).card ≤ M := by unfold M; exact_mod_cast h
    linarith only [h', hright y]
  have upper : (∑ i ∈ S, ∑ j ∈ S, ((A i ∩ A j).card : ℝ)) ≤
      (S.card : ℝ) * (S.card * C + ε * M * M) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => typical_row A S i M C _ (by unfold M; exact_mod_cast hcard.symm)
      (by unfold C; positivity) (hcode i)
  have lower : (S.card : ℝ) * ((1 - ε) * p * M) ≤ ∑ i ∈ S, ((A i).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => hleft i
  have strict := mul_lt_mul_of_pos_right (show ((S.biUnion A).card : ℝ) < S.card by
    exact_mod_cast bad) (show 0 < (p * M) ^ 2 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left lower (show 0 ≤ 2 * (p * M) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (typical_numeric hp hp1 he hsmall hM.le size)
    (Nat.cast_nonneg S.card)
  unfold C at upper
  linarith only [column_moments A S (p * M), upper, strict, h₁, h₂]

end Bare743

/- Candidate sets for the final matching. Two rows have the expected
intersection unless their endpoint sets overlap. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

namespace Reserve
variable {n d : ℕ} {A : Type} [Fintype A]
  {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {F : A → Finset (Fin n)}
  {p t D : ℝ}

noncomputable def options (G : SimpleGraph (Fin n)) (U R : Finset (Fin n)) :
    Finset (↥U) := univ.filter (fun y : ↥U => y.val ∈ bundle G R)

@[simp] theorem mem_options {R : Finset (Fin n)} {y : ↥U} :
    y ∈ options G U R ↔ y.val ∈ bundle G R := by simp [options]

theorem options_count (G : SimpleGraph (Fin n)) (U R : Finset (Fin n)) :
    (options G U R).card = (U ∩ bundle G R).card := by
  rw [← card_image_of_injective (options G U R) Subtype.val_injective]
  congr 1
  ext x
  simp [eq_comm,and_comm]

theorem options_inter (G : SimpleGraph (Fin n)) (U R S : Finset (Fin n)) :
    options G U R ∩ options G U S = options G U (R ∪ S) := by
  ext
  simp only [mem_inter,mem_options,Survey.mem,mem_union]
  exact ⟨fun h _ m => m.elim (h.1 _) (h.2 _),
    fun h => ⟨fun _ m => h _ (.inl m),fun _ m => h _ (.inr m)⟩⟩

structure Sites (F : A → Finset (Fin n)) (d : ℕ) (D : ℝ) : Prop where
  size : ∀ x, (F x).card = d
  degree : d ≤ 2
  load : ∀ v, ((univ.filter fun a => v ∈ F a).card:ℝ) ≤ D

theorem Sites.exceptional (s : Sites F d D) (hd : 0 ≤ D) (x : A) :
    ((univ.filter fun a => ¬ Disjoint (F x) (F a)).card:ℝ) ≤ 2*D := by
  let group (v : Fin n) := univ.filter (fun a => v ∈ F a)
  have sub : univ.filter (fun a => ¬ Disjoint (F x) (F a)) ⊆ (F x).biUnion group := by
    intro a ha
    obtain ⟨v,xv,av⟩ := not_disjoint_iff.mp (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨v,xv,mem_filter.mpr ⟨mem_univ _,av⟩⟩
  have h := (card_le_card sub).trans card_biUnion_le
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun v _ => s.load v)).trans
  rw [sum_const,nsmul_eq_mul,s.size]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.degree) hd

structure Common (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (p t : ℝ) : Prop where
  close : ∀ R : Finset (Fin n), R.card ≤ 4 →
    |((U ∩ bundle G R).card:ℝ) - p^R.card*U.card| ≤ t

theorem Common.rows (h : Common G U p t) (s : Sites F d D) (x : A) :
    |((options G U (F x)).card:ℝ) - p^d*U.card| ≤ t := by
  rw [options_count,← s.size x]
  exact h.close _ (by rw [s.size]; have := s.degree; omega)

theorem Common.pairs (h : Common G U p t) (s : Sites F d D) {x y : A}
    (ne : Disjoint (F x) (F y)) :
    ((options G U (F x) ∩ options G U (F y)).card:ℝ) ≤ (p^d)^2*U.card + t := by
  have c : (F x ∪ F y).card = d*2 := by
    rw [card_union_of_disjoint ne,s.size,s.size,mul_two]
  have q := h.close (F x ∪ F y) (by rw [c]; have := s.degree; omega)
  rw [options_inter,options_count]
  rw [c,pow_mul] at q
  exact sub_le_iff_le_add'.mp (abs_le.mp q).2

end Reserve
end TreePacking743

/- A perfect matching from reserved positions to unused host labels. -/

namespace TreePacking743.Reserve
open Finset SimpleGraph
open scoped Classical

variable {n d : ℕ} {A : Type} [Fintype A]
  {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {F : A → Finset (Fin n)}
  {p t D γ : ℝ}

theorem matching (s : Sites F d D) (h : Common G U p t)
    (size : Fintype.card A = U.card) (hp : 0 < p) (hp1 : p ≤ 1) (hd : 0 ≤ D)
    (hg : 0 ≤ γ) (thin : 100*γ ≤ (p^d)^4)
    (eps : t ≤ γ*(p^d)^2*U.card) (low : 2*D ≤ γ*U.card)
    (col : ∀ y ∈ U, p^d*Fintype.card A/2 ≤
      ((univ.filter (fun a => y ∈ bundle G (F a))).card:ℝ)) :
    ∃ f : A ≃ ↥U, ∀ a, (f a).val ∈ bundle G (F a) := by
  let M (a : A) := options G U (F a)
  have pp : 0 < p^d := pow_pos hp _
  have one := pow_le_one₀ hp.le hp1 (n := d)
  have left (x) : (1-γ)*p^d*Fintype.card A ≤ ((M x).card:ℝ) := by
    have hi : t ≤ γ*p^d*U.card := eps.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith only [pp,one]) hg) (by positivity))
    rw [size]
    unfold M
    linarith only [(abs_le.mp (h.rows s x)).1,hi]
  have right (y : ↥U) : p^d*Fintype.card A/2 ≤ ((univ.filter fun a => y ∈ M a).card:ℝ) := by
    have eq : univ.filter (fun a => y ∈ M a) =
        univ.filter (fun a => y.val ∈ bundle G (F a)) := by
      ext; simp only [M,mem_filter,mem_options]
    rw [eq]
    exact col y.val y.prop
  have code (x) :
      ((univ.filter fun z => (1+γ)*(p^d)^2*Fintype.card A <
        ((M x ∩ M z).card:ℝ)).card:ℝ) ≤ γ*Fintype.card A := by
    rw [size]
    apply le_trans _ ((s.exceptional hd x).trans low)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,fun e => ?_⟩
    have bad := (mem_filter.mp hz).2
    unfold M at bad
    linarith only [h.pairs s e,bad,eps]
  obtain ⟨f,legal⟩ := Bare743.typicalHall M (p^d) γ (by simpa using size)
    pp one hg thin left right code
  exact ⟨f,fun a => mem_options.mp (legal a)⟩

end TreePacking743.Reserve

/- Represent the neighborhood of each deferred vertex by one or two
retained vertices. The smaller listing position is recorded first. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

abbrev Outside {V : Type} (S : Set V) := {x : V // x ∉ S}

variable {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S : Set V} {d : ℕ}

structure Detached (T : SimpleGraph V) [DecidableRel T.Adj] (S : Set V) (d : ℕ) : Prop where
  hd : d = 1 ∨ d = 2
  degree : ∀ v : Outside S, T.degree v.val = d
  into : ∀ v : Outside S, ∀ y, T.Adj v.val y → y ∈ S

theorem detachable [Nontrivial V] (ht : T.IsTree) :
    ∃ S : Set V, ∃ d : ℕ, Detached T S d ∧
      Fintype.card V ≤ 18*Fintype.card (Outside S) := by
  obtain ⟨Z,free,large,d,hd,h⟩ := independent_tail ht
  obtain ⟨S,hS⟩ : ∃ S : Set V, ∀ x, x ∈ S ↔ x ∉ Z := ⟨{x | x ∉ Z},fun _ => Iff.rfl⟩
  have mem (v : Outside S) : v.val ∈ Z := not_not.mp (mt (hS _).mpr v.prop)
  have count : Fintype.card (Outside S) = Z.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [hS]
  refine ⟨S,d,⟨hd,fun v => h _ (mem v),?_⟩,by rwa [count]⟩
  exact fun v y e => (hS _).mpr fun hy => free _ (mem v) y hy e

structure Anchors (T : SimpleGraph V) (S : Set V) [Fintype S] (d : ℕ)
    (L : Listing (T.induce S)) where
  left : Outside S → S
  right : Outside S → S
  le : ∀ v, L.pos (left v) ≤ L.pos (right v)
  adj : ∀ v : Outside S, ∀ y, T.Adj v.val y ↔ y = (left v).val ∨ y = (right v).val
  size : ∀ v, (#({left v,right v} : Finset S)) = d

namespace Detached

theorem pair (h : Detached T S d) (v : Outside S) :
    ∃ a b : S, (∀ y, T.Adj v.val y ↔ y = a.val ∨ y = b.val) ∧
      (#({a,b} : Finset S)) = d := by
  have size : (T.neighborFinset v.val).card = d := by rw [card_neighborFinset_eq_degree,h.degree]
  rcases h.hd with rfl|rfl
  · obtain ⟨a,e⟩ := card_eq_one.mp size
    have mem : a ∈ S := h.into v a (by rw [← mem_neighborFinset,e]; simp)
    refine ⟨⟨a,mem⟩,⟨a,mem⟩,?_,by simp⟩
    intro y
    rw [← mem_neighborFinset,e]
    simp
  · obtain ⟨a,b,ne,e⟩ := card_eq_two.mp size
    have ma : a ∈ S := h.into v a (by rw [← mem_neighborFinset,e]; simp)
    have mb : b ∈ S := h.into v b (by rw [← mem_neighborFinset,e]; simp)
    have diff : (⟨a,ma⟩ : S) ≠ ⟨b,mb⟩ := fun eq => ne (congrArg Subtype.val eq)
    refine ⟨⟨a,ma⟩,⟨b,mb⟩,?_,by simp [diff]⟩
    intro y
    rw [← mem_neighborFinset,e]
    simp

theorem anchors [Fintype S] (h : Detached T S d) (L : Listing (T.induce S)) :
    Nonempty (Anchors T S d L) := by
  have choose_pair (v : Outside S) :
      ∃ a b : S, L.pos a ≤ L.pos b ∧ (∀ y, T.Adj v.val y ↔ y = a.val ∨ y = b.val) ∧
        (#({a,b} : Finset S)) = d := by
    obtain ⟨a,b,ad,k⟩ := h.pair v
    rcases le_total (L.pos a) (L.pos b) with l|l
    · exact ⟨a,b,l,ad,k⟩
    · exact ⟨b,a,l,fun y => (ad y).trans or_comm,by rw [pair_comm]; exact k⟩
  choose a b le adj size using choose_pair
  exact ⟨⟨a,b,le,adj,size⟩⟩

end Detached
end TreePacking743

/- Anchor positions satisfy both the multiplicity condition for the walk
and the exception bound for the matching. -/

namespace TreePacking743.Anchors
open Finset SimpleGraph
open scoped Classical

variable {V : Type} {T : SimpleGraph V} {S : Set V} [Fintype S]
  {d m n : ℕ} {L : Listing (T.induce S)} (H : Anchors T S d L)
  {D : ℝ} {w : History (Fin n)}

def first (v : Outside S) := L.pos (H.left v)
def last (v : Outside S) := L.pos (H.right v)

theorem order (v : Outside S) : H.first v ≤ H.last v := H.le v

theorem shape (hd : d = 1 ∨ d = 2) :
    (d = 1 ∧ ∀ v, H.first v = H.last v) ∨ d = 2 := by
  rcases hd with rfl|h
  · refine .inl ⟨rfl,fun v => ?_⟩
    have eq : H.left v = H.right v := by
      by_contra ne
      have h := H.size v
      simp [ne] at h
    exact congrArg L.pos eq
  · exact .inr h

variable [Fintype V]

theorem degree_count [DecidableRel T.Adj] (g : S → ℕ) (inj : Function.Injective g)
    {P : Outside S → Prop} [DecidablePred P] (i : ℕ)
    (h : ∀ v, P v → g (H.left v) = i ∨ g (H.right v) = i) :
    (univ.filter P).card ≤ T.maxDegree := by
  by_cases exists_pos : ∃ a, g a = i
  · obtain ⟨a,rfl⟩ := exists_pos
    apply le_trans _ (T.degree_le_maxDegree a.val)
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro v hv
    have e := h v (mem_filter.mp hv).2
    have ad : T.Adj v.val a.val := (H.adj v a.val).mpr
      (e.imp (fun eq => congrArg Subtype.val (inj eq).symm)
        (fun eq => congrArg Subtype.val (inj eq).symm))
    simpa using ad.symm
  · have eq : univ.filter P = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      apply exists_pos
      exact (h v (mem_filter.mp hv).2).elim (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
    rw [eq,card_empty]
    exact Nat.zero_le _

theorem timed [DecidableRel T.Adj] (size : Fintype.card S ≤ m) (deg : (T.maxDegree:ℝ) ≤ D) :
    Timed H.first m D ∧ Timed H.last m D := by
  refine ⟨⟨fun v => (L.bound (H.left v)).trans_le size,?_⟩,
    ⟨fun v => (L.bound (H.right v)).trans_le size,?_⟩⟩
  · intro i
    apply le_trans _ deg
    exact Nat.cast_le.mpr (H.degree_count L.pos L.inj i (fun _ h => .inl h))
  · intro i
    apply le_trans _ deg
    exact Nat.cast_le.mpr (H.degree_count L.pos L.inj i (fun _ h => .inr h))

theorem sites [DecidableRel T.Adj] (hd : d ≤ 2) (deg : (T.maxDegree:ℝ) ≤ D)
    (inj : Function.Injective (L.image w)) :
    Reserve.Sites (Timed.ends H.first H.last w) d D := by
  refine ⟨?_,hd,?_⟩
  · intro v
    have eq : Timed.ends H.first H.last w v =
        ({H.left v,H.right v} : Finset S).image (L.image w) := by
      rw [image_insert,image_singleton]; rfl
    rw [eq,card_image_of_injective _ inj,H.size]
  · intro u
    apply le_trans _ deg
    apply Nat.cast_le.mpr
    let g (a : S) := (L.image w a).val
    have hg : Function.Injective g := Fin.val_injective.comp inj
    apply H.degree_count g hg u.val
    intro v hv
    simp only [Timed.ends,mem_insert,mem_singleton] at hv
    exact hv.imp (fun e => congrArg Fin.val e.symm) (fun e => congrArg Fin.val e.symm)

end TreePacking743.Anchors

/- Extend an injective core placement by a matching into unused labels. -/

namespace TreePacking743
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {T : SimpleGraph V} {S : Set V} [Fintype S]
  {d n m : ℕ} {L : Listing (T.induce S)} {G : SimpleGraph (Fin n)}
  {x : Fin n} {w : History (Fin n)}

theorem glue_embeddings {Y : Type} (S : Set V) (u : S → Y) (v : Outside S → Y)
    (iu : Function.Injective u) (iv : Function.Injective v) (sep : ∀ a b, u a ≠ v b) :
    ∃ f : V ↪ Y, (∀ a : S, f a.val = u a) ∧ ∀ b : Outside S, f b.val = v b := by
  let f (z : V) := if h : z ∈ S then u ⟨z,h⟩ else v ⟨z,h⟩
  have a (s : S) : f s.val = u s := dif_pos s.property
  have b (r : Outside S) : f r.val = v r := dif_neg r.property
  have inj : Function.Injective f := by
    intro z y e
    by_cases hz : z ∈ S <;> by_cases hy : y ∈ S
    · rw [a ⟨z,hz⟩,a ⟨y,hy⟩] at e
      exact congrArg Subtype.val (iu e)
    · rw [a ⟨z,hz⟩,b ⟨y,hy⟩] at e
      exact (sep _ _ e).elim
    · rw [b ⟨z,hz⟩,a ⟨y,hy⟩] at e
      exact (sep _ _ e.symm).elim
    · rw [b ⟨z,hz⟩,b ⟨y,hy⟩] at e
      exact congrArg Subtype.val (iv e)
  exact ⟨⟨f,inj⟩,a,b⟩

namespace Anchors
variable (H : Anchors T S d L)

theorem finish (size : Fintype.card S ≤ m) (valid : (L.walk G x).Valid m w)
    (M : Outside S ≃ ↥((L.walk G x).avail m w))
    (fits : ∀ z, (M z).val ∈ bundle G (Timed.ends H.first H.last w z)) :
    ∃ f : V ↪ Fin n, T.map f ≤ G ∧ ∀ a : S, f a.val = L.image w a := by
  obtain ⟨f,hcore,htail⟩ := glue_embeddings S (L.image w) (fun v => (M v).val)
    (L.injective size valid) (Subtype.val_injective.comp M.injective)
    (fun u v => (ne_of_mem_of_not_mem (M v).property (L.old size u)).symm)
  have attach (z : Outside S) (a : V) (e : T.Adj z.val a) : G.Adj (f z.val) (f a) := by
    rw [htail,adj_comm]
    apply Survey.mem.mp (fits z)
    rcases (H.adj z a).mp e with rfl|rfl
    · rw [hcore]
      exact mem_insert_self ..
    · rw [hcore]
      exact mem_insert_of_mem (mem_singleton_self _)
  refine ⟨f,?_,hcore⟩
  intro y u e
  obtain ⟨a,b,adj,rfl,rfl⟩ := (map_adj f _ _ _).mp e
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · rw [hcore ⟨a,ha⟩,hcore ⟨b,hb⟩]
      let v : S := ⟨a,ha⟩
      let z : S := ⟨b,hb⟩
      have g : (T.induce S).Adj v z := adj
      exact L.mapped size valid (map_adj_apply' g ((L.injective size valid).ne g.ne))
    · exact (attach ⟨b,hb⟩ a adj.symm).symm
  · exact attach ⟨a,ha⟩ b adj

end Anchors
end TreePacking743

/- The unused labels inherit common-neighbor estimates through order four. -/

namespace TreePacking743.Reserve
open SimpleGraph Finset
open scoped Classical
variable {n m : ℕ} {p t u : ℝ} {X : Row n} {w : History (Fin n)}

noncomputable def tests (G : SimpleGraph (Fin n)) :=
  (Bare743.shortSets (Fin n) 4).image (bundle G)

theorem tests_card (G : SimpleGraph (Fin n)) (large : 4 ≤ n) :
    (tests G).card ≤ n^6 := by
  refine card_image_le.trans ((Bare743.card_shortSets _ _).trans ?_)
  rw [Fintype.card_fin]
  calc
    _ ≤ (2*n)^4 := Nat.pow_le_pow_left (by omega) _
    _ = 4^2*n^4 := by ring
    _ ≤ n^2*n^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left large _)
    _ = _ := by ring

theorem common (full : X.U = univ) (four : Four X.G p u) (valid : X.Valid m w)
    (test : X.Accurate m t (tests X.G) w) :
    Common X.G (X.avail m w) p (t+u) := by
  constructor
  intro R hR
  let q := share X.U (bundle X.G R)
  have e : |((X.avail m w ∩ bundle X.G R).card:ℝ) - q*(X.avail m w).card| ≤ t := by
    rw [valid.size]
    exact test _ (mem_image.mpr ⟨R,Bare743.mem_shortSets.mpr hR,rfl⟩)
  have big : |q - p^R.card| * X.U.card ≤ u := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X.U.card),← abs_mul,sub_mul]
    unfold q
    rw [share.scale,full,univ_inter,card_univ,Fintype.card_fin]
    exact four R hR
  have small : |q*(X.avail m w).card - p^R.card*(X.avail m w).card| ≤ u := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (X.avail m w).card)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by have := valid.card; omega))
      (abs_nonneg _)).trans big
  exact (abs_sub_le _ _ _).trans (add_le_add e small)

end TreePacking743.Reserve

/- Turn the deferred proportion and density floor into pointwise
hypotheses for the random walk and for Hall's theorem. -/

namespace TreePacking743.Reserve.Scale
open Finset SimpleGraph
open scoped Classical
variable {n m d : ℕ} {p D a K γ ε : ℝ} {A : Type} [Fintype A]
  {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {F : A → Finset (Fin n)}
  (s : Scale a K γ ε)
include s

theorem space (hp : a ≤ p) (large : n ≤ 36*(n-m)) (mn : m ≤ n) :
    (n:ℝ) ≤ K*(p*((n:ℝ)-m) - Row.ceiling ε ε K*n) := by
  have room : (n:ℝ) ≤ 36*((n:ℝ)-m) := by
    rw [← Nat.cast_sub mn]
    exact_mod_cast large
  have slack := mul_le_mul hp room (Nat.cast_nonneg _) (s.density.trans_le hp).le
  apply le_trans (le_mul_of_one_le_left (Nat.cast_nonneg n) s.room)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans s.unit)
  linarith only [slack,mul_le_mul_of_nonneg_right s.error (Nat.cast_nonneg (α := ℝ) n)]

theorem bias (hp : a ≤ p) (hn : 0 < (n:ℝ)) :
    K*(Row.ceiling ε ε K*n + Row.ceiling ε ε K*n)/n ≤ p/10 := by
  rw [div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_right (s.small.trans hp) hn.le]

theorem count (hp : a ≤ p) (large : n ≤ 36*Fintype.card A) :
    10*(ε*n) ≤ p^2*Fintype.card A := by
  have big : (n:ℝ) ≤ 36*(Fintype.card A:ℝ) := by exact_mod_cast large
  have e := s.slack.trans (pow_le_pow_left₀ s.density.le hp 2)
  linarith only [mul_le_mul_of_nonneg_left big s.pos.le,
    mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]

theorem match_all (hp : a ≤ p) (one : p ≤ 1) (low : 0 ≤ D) (deg : D ≤ ε*n)
    (sites : Sites F d D) (size : Fintype.card A = U.card) (large : n ≤ 36*Fintype.card A)
    (common : Common G U p (Row.ceiling ε ε K*n + ε*n))
    (many : ∀ y ∈ U, p^d*Fintype.card A/2 ≤
      ((univ.filter (fun x => y ∈ bundle G (F x))).card:ℝ)) :
    ∃ f : A ≃ ↥U, ∀ x, (f x).val ∈ bundle G (F x) := by
  have pos := s.density.trans_le hp
  have cmp : a^2 ≤ p^d := (pow_le_pow_left₀ s.density.le hp 2).trans
    (pow_le_pow_of_le_one pos.le one sites.degree)
  have big : (n:ℝ) ≤ 36*(U.card:ℝ) := by rw [size] at large; exact_mod_cast large
  refine matching sites common size pos one low s.nonneg
    (s.thin.trans (pow_le_pow_left₀ (by positivity) cmp 4)) ?_ ?_ many
  · have e := s.enough.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) cmp 2) s.nonneg)
    have h : 0 ≤ Row.ceiling ε ε K + ε := by
      have := s.pos
      unfold Row.ceiling
      positivity
    linarith only [mul_le_mul_of_nonneg_left big h,
      mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) U.card)]
  · linarith only [deg,mul_le_mul_of_nonneg_left big s.pos.le,
      mul_le_mul_of_nonneg_right s.low (Nat.cast_nonneg (α := ℝ) U.card)]

end TreePacking743.Reserve.Scale

/- Sample a partial embedding and certify that every history in its
support admits an injective completion inside the current host. -/

namespace TreePacking743
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S : Set V} [Fintype S] {n m b d : ℕ} {L : Listing (T.induce S)}
  {D K a γ ε p : ℝ} {G : SimpleGraph (Fin n)}

theorem Anchors.sample (H : Anchors T S d L) (h : Detached T S d) (s : Reserve.Scale a K γ ε)
    (hp : a ≤ p) (hp1 : p ≤ 1) (four : Four G p (ε*n))
    (hn : 4 ≤ n) (r : RowBudget n b D ε) (cap : D ≤ ε*n)
    (size : Fintype.card S ≤ m) (fill : m + Fintype.card (Outside S) = n)
    (large : n ≤ 36*Fintype.card (Outside S)) (deg : (T.maxDegree:ℝ) ≤ D)
    (late : ((L.order.late (Fintype.card S) b).card:ℝ) ≤ ε*n) (x : Fin n) :
    ∃ ν, (L.walk G x).Model m b p K (Row.ceiling ε ε K*n) ν ∧
      ∀ w ∈ ν.supp, ∃ f : V ↪ Fin n, T.map f ≤ G ∧ ∀ v : S, f v.val = L.image w v := by
  let X := L.walk G x
  have setup : X.Setup m b p K ε ε D := by
    refine ⟨r.cost,s.unit,s.density.trans_le hp,hp1,s.pos.le,by omega,?_,r.upper,?_,?_⟩
    · simpa only [X,Listing.walk,card_univ,Fintype.card_fin] using
        s.space (n := n) (m := m) hp (by omega) (by omega)
    · simpa only [X,Listing.walk,Parents.pad_jump _ size] using late
    · intro i _
      change (((L.order.pad (Fintype.card S)).kids m i).card:ℝ) ≤ D
      rw [L.order.pad_kids size]
      exact (Nat.cast_le.mpr ((L.branching i).trans (induced_max T S))).trans deg
  obtain ⟨he,hf⟩ := H.timed size deg
  have aux := Timed.tested setup he hf (by omega)
  have hd := zero_le_one.trans r.cost.unit
  obtain ⟨ν,model,good⟩ := setup.sample (W := fun _ => 0) r.large (Survey.diet four)
    r.one (fun _ _ => le_rfl) (fun _ _ => hd) (by simp) (Reserve.tests_card G hn) aux
  refine ⟨ν,model,fun w hw => ?_⟩
  have valid := (model.stable w hw m le_rfl).valid
  have eq : Fintype.card (Outside S) = (X.avail m w).card := by
    have := valid.card
    simp only [X,Listing.walk,card_univ,Fintype.card_fin] at this ⊢
    omega
  have com := Reserve.common (X := X) rfl four valid (good w hw).1
  have sites := H.sites (by have := h.hd; omega) deg (L.injective size valid)
  have many := fun y hy => (good w hw).2.2.many he hf H.order (H.shape h.hd)
    (model.stable w hw) (s.bias hp setup.large) (s.count hp large) (y := y) hy
  obtain ⟨M,fits⟩ := s.match_all hp hp1 hd cap sites eq large com many
  exact H.finish size valid M fits

end TreePacking743

/- A vertex placed by the matching incurs degree at most two. All higher
costs are paid at positions with a bounded one-label marginal. -/

namespace TreePacking743.Detached
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S : Set V} [Fintype S] {d n m b : ℕ} {L : Listing (T.induce S)}
  {w : History (Fin n)} {x : Fin n} {G : SimpleGraph (Fin n)}
  {K p t : ℝ} {ν : Law (History (Fin n))}

theorem mass (ht : T.IsTree) (size : Fintype.card V ≤ n) (S : Set V) [Fintype S] :
    ∑ a : S, (T.degree a.val:ℝ) ≤ 2*n := by
  rw [← Nat.cast_sum]
  have eq : ∑ a : S, T.degree a.val = ∑ v ∈ univ.image (Subtype.val : S → V), T.degree v :=
    by rw [sum_image Subtype.val_injective.injOn]
  rw [eq]
  have hi := sum_le_sum_of_subset (f := fun v => T.degree v) (subset_univ (univ.image (Subtype.val : S → V)))
  rw [T.sum_degrees_eq_twice_card_edges] at hi
  have := ht.card_edgeFinset
  exact_mod_cast (show ∑ v ∈ univ.image (Subtype.val : S → V), T.degree v ≤ 2*n by omega)

theorem bill (h : Detached T S d) (f : V ↪ Fin n) (ok : ∀ a : S, f a.val = L.image w a)
    (y : Fin n) :
    ((T.map f).degree y:ℝ) ≤ 2 + ∑ a : S, (T.degree a.val:ℝ)*flag (L.image w a = y) := by
  have lo (a : S) (_ : a ∈ univ) : 0 ≤ (T.degree a.val:ℝ)*flag (L.image w a = y) :=
    mul_nonneg (Nat.cast_nonneg _) (flag_nonneg _)
  by_cases e : ∃ v, f v = y
  · obtain ⟨v,hv⟩ := e
    have eq : (T.map f).degree y = T.degree v := hv ▸ Image.degree f v
    rw [eq]
    by_cases mem : v ∈ S
    · let a : S := ⟨v,mem⟩
      apply le_add_of_nonneg_of_le (by norm_num)
      apply le_trans _ (single_le_sum lo (mem_univ a))
      rw [← ok,show f a.val = y from hv]
      simp [a]
    · have hh := h.degree ⟨v,mem⟩
      change T.degree v = d at hh
      rw [hh]
      apply le_add_of_le_of_nonneg _ (sum_nonneg lo)
      exact_mod_cast (show d ≤ 2 by have := h.hd; omega)
  · rw [Image.isolated (not_exists.mp e),Nat.cast_zero]
    exact add_nonneg (by norm_num) (sum_nonneg lo)

theorem average (h : Detached T S d) (ht : T.IsTree) (size : Fintype.card V ≤ n)
    (steps : Fintype.card S ≤ m) (model : (L.walk G x).Model m b p K t ν)
    (f : History (Fin n) → V ↪ Fin n)
    (ok : ∀ w ∈ ν.supp, ∀ a : S, f w a.val = L.image w a) (y : Fin n) :
    ν.avg (fun w => ((T.map (f w)).degree y:ℝ)) ≤ 2 + 4*K := by
  apply (ν.mono (fun w hw => h.bill (f w) (ok w hw) y)).trans
  rw [ν.add,ν.const,ν.sum _ (fun a : S => fun w =>
    (T.degree a.val:ℝ)*flag (L.image w a = y))]
  apply add_le_add le_rfl
  have kp := model.kp
  have hn := model.large
  have per (a : S) (_ : a ∈ univ) :
      ν.avg (fun w => (T.degree a.val:ℝ)*flag (L.image w a = y)) ≤ (T.degree a.val:ℝ)*(2*K/n) := by
    rw [ν.scale]
    exact mul_le_mul_of_nonneg_left (model.single ((L.bound a).trans_le steps) y)
      (Nat.cast_nonneg _)
  apply (sum_le_sum per).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (mass ht size S) (by positivity : 0 ≤ 2*K/n)).trans
  exact le_of_eq (by field_simp; ring)

end TreePacking743.Detached

/- A law on cuts for a tree that can have as many vertices as the host. -/

namespace TreePacking743.Near
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {n b : ℕ} {G : SimpleGraph (Fin n)} {a D K γ ε p : ℝ}

noncomputable def cost (P : Packet n) (y : Fin n) : ℝ := P.cut.degree y

theorem cost_eq (P : Packet n) (f : V ↪ Fin n) (h : P.cut = T.map f) (y : Fin n) :
    cost P y = ((T.map f).degree y:ℝ) := by
  unfold cost
  rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,h]

structure Trial (J : SimpleGraph (Fin n) → Prop) (G : SimpleGraph (Fin n))
    (D C : ℝ) (μ : Law (Packet n)) : Prop where
  good : ∀ P ∈ μ.supp, J P.cut ∧ P.cut ≤ G ∧ ∀ y, cost P y ≤ D
  mean : ∀ y, μ.avg (fun P => cost P y) ≤ C

def realizes (T : SimpleGraph V) (F : SimpleGraph (Fin n)) :=
  ∃ f : V ↪ Fin n, F = T.map f

theorem sample (ht : T.IsTree) (size : Fintype.card V ≤ n) (big : n ≤ 2*Fintype.card V)
    (deg : (T.maxDegree:ℝ) ≤ D) (s : Reserve.Scale a K γ ε)
    (hp : a ≤ p) (hp1 : p ≤ 1) (four : Four G p (ε*n))
    (hn : 4 ≤ n) (r : RowBudget n b D ε) (cap : D ≤ ε*n) :
    ∃ μ, Trial (realizes T) G D (2 + 4*K) μ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S,d,h,large⟩ := detachable ht
  have eq : Fintype.card (Outside S) = Fintype.card V - Fintype.card S :=
    Fintype.card_subtype_compl (fun v => v ∈ S)
  have sub : Fintype.card S ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  let m := n - Fintype.card (Outside S)
  have steps : Fintype.card S ≤ m := by unfold m; omega
  obtain ⟨L,late⟩ := induced_listing ht S (sub.trans size) deg r
  obtain ⟨H⟩ := h.anchors L
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨ν,model,sound⟩ := H.sample h s hp hp1 four hn r cap steps
    (by unfold m; omega) (by omega) deg late x
  obtain ⟨w,hw⟩ := ν.nonempty
  obtain ⟨f₀,_⟩ := sound w hw
  let f (z) := if hz : z ∈ ν.supp then (sound z hz).choose else f₀
  have ok (z) (hz : z ∈ ν.supp) : T.map (f z) ≤ G ∧ ∀ v : S, f z v.val = L.image z v := by
    simpa only [f,dif_pos hz] using (sound z hz).choose_spec
  let place (z) : Packet n := ⟨T.map (f z),∅,fun _ => 0⟩
  have eqd (z y) := cost_eq (T := T) (place z) (f z) rfl y
  refine ⟨ν.map place,?_,?_⟩
  · intro P hP
    obtain ⟨z,hz,rfl⟩ := ν.mem_map.mp hP
    refine ⟨⟨f z,rfl⟩,(ok z hz).1,fun y => ?_⟩
    rw [eqd]
    exact (Nat.cast_le.mpr (Image.max_degree (T := T) (f z) y)).trans deg
  · intro y
    change ν.avg (fun z => cost (place z) y) ≤ _
    simp only [eqd]
    exact h.average ht size steps model f (fun z hz => (ok z hz).2) y

end TreePacking743.Near

/- Deterministic stability of common-neighbor counts under a short
sequence of cuts with a bounded total load at each host vertex. -/

namespace TreePacking743
open SimpleGraph Finset
open scoped Classical

variable {n i m : ℕ} {G H : SimpleGraph (Fin n)} {p t u u' : ℝ}

structure Thinning (G H : SimpleGraph (Fin n)) (t : ℝ) : Prop where
  le : H ≤ G
  loss : ∀ x, (((G.neighborFinset x \ H.neighborFinset x).card):ℝ) ≤ t

namespace Thinning
variable (h : Thinning G H t)
include h

theorem test (R A : Finset (Fin n)) :
    |((bundle H R ∩ A).card:ℝ) - (bundle G R ∩ A).card| ≤ R.card*t := by
  let B := fun x => G.neighborFinset x \ H.neighborFinset x
  have le := card_le_card (inter_subset_inter_right (u := A) (Survey.monotone h.le R))
  have sub : bundle G R ∩ A ⊆ (bundle H R ∩ A) ∪ R.biUnion B := by
    intro x hx
    obtain ⟨hx,hA⟩ := mem_inter.mp hx
    by_cases e : x ∈ bundle H R
    · exact mem_union_left _ (mem_inter.mpr ⟨e,hA⟩)
    · rw [Survey.mem] at e
      push Not at e
      obtain ⟨y,hy,ne⟩ := e
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,
        mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (Survey.mem.mp hx y hy),mt (mem_neighborFinset _ _ _).mp ne⟩⟩)
  have b := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr le)),sub_le_iff_le_add']
  apply (Nat.cast_le.mpr b).trans
  rw [Nat.cast_add,Nat.cast_sum]
  exact add_le_add le_rfl ((sum_le_sum (s := R) (fun x _ => h.loss x)).trans (by simp))

theorem four (old : Four G p u) (ht : 0 ≤ t) (e : 4*t+u ≤ u') : Four H p u' := by
  intro R hR
  have step := h.test R univ
  simp only [inter_univ] at step
  have r : (R.card:ℝ) ≤ 4 := by exact_mod_cast hR
  exact (abs_sub_le _ _ _).trans ((add_le_add
    (step.trans (mul_le_mul_of_nonneg_right r ht)) (old R hR)).trans e)

end Thinning

namespace Near
variable {w : History (Packet n)}

noncomputable def left (G : SimpleGraph (Fin n)) (i : ℕ) (w : History (Packet n)) :=
  G ⊓ Book.host i w

theorem thin (G : SimpleGraph (Fin n)) (le : i ≤ m)
    (bill : ∀ x, ∑ j ∈ range m, cost (w j) x ≤ t) :
    Thinning G (left G i w) t := by
  refine ⟨inf_le_left,fun x => ?_⟩
  let B := fun j => (w j).cut.neighborFinset x
  have sub : G.neighborFinset x \ (left G i w).neighborFinset x ⊆ (range m).biUnion B := by
    intro y hy
    obtain ⟨hy,ne⟩ := mem_sdiff.mp hy
    have e := (mem_neighborFinset _ _ _).mp hy
    have bad : ¬∀ j < i, ¬(w j).cut.Adj x y :=
      fun h => ne ((mem_neighborFinset _ _ _).mpr ⟨e,Book.remaining.mpr ⟨e.ne,h⟩⟩)
    push Not at bad
    obtain ⟨j,hj,g⟩ := bad
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (hj.trans_le le),(mem_neighborFinset _ _ _).mpr g⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  simpa only [Nat.cast_sum,B,card_neighborFinset_eq_degree,cost] using bill x

end Near
end TreePacking743

/- Select the next cut from a certified law whenever one exists. -/

namespace TreePacking743.Near
open Finset SimpleGraph
open scoped Classical
variable {n m : ℕ} (J : ℕ → SimpleGraph (Fin n) → Prop) (G : SimpleGraph (Fin n))
  (D C : ℝ)

noncomputable def select (i : ℕ) (H : SimpleGraph (Fin n)) :=
  if h : ∃ μ, Trial (J i) H D C μ then h.choose else Law.point (Packet.empty n)

noncomputable def process : Kernel (Packet n) where
  law i w := select J D C i (left G i w)
  past i w z e := by simp only [left,Book.known_host i w z e]

theorem either (i : ℕ) (w : History (Packet n)) :
    Trial (J i) (left G i w) D C ((process J G D C).law i w) ∨
    (process J G D C).law i w = Law.point (Packet.empty n) := by
  simp only [process,select]
  split
  · rename_i h; exact .inl h.choose_spec
  · exact .inr rfl

noncomputable def charge (y : Fin n) (i : ℕ) (w : History (Packet n)) := cost (w i) y

theorem bounded (hd : 0 ≤ D) (hc : 0 ≤ C) (y : Fin n) :
    (process J G D C).Bounded (charge y) (fun _ => D) (fun _ => C) m := by
  have zero : cost (Packet.empty n) y = 0 := by
    unfold cost
    rw [← card_neighborFinset_eq_degree]
    rw [Nat.cast_eq_zero,card_eq_zero]
    exact eq_empty_of_forall_notMem fun _ h => (mem_neighborFinset _ _ _).mp h
  refine ⟨fun i _ w z e => by simp only [charge,e i (Nat.lt_succ_self i)],fun _ _ => hd,?_,?_⟩
  · intro i _ w x hx
    simp only [charge,Function.update_self]
    refine ⟨Nat.cast_nonneg _,?_⟩
    rcases either J G D C i w with h|h
    · exact (h.good x hx).2.2 y
    · rw [h] at hx
      obtain rfl := mem_singleton.mp hx
      exact zero.le.trans hd
  · intro i _ w
    simp only [Kernel.step,charge,Function.update_self]
    rcases either J G D C i w with h|h
    · exact h.mean y
    · rw [h]
      exact zero.le.trans hc

theorem works {i : ℕ} {w : History (Packet n)}
    (ok : ∃ μ, Trial (J i) (left G i w) D C μ)
    (h : w i ∈ ((process J G D C).law i w).supp) :
    J i (w i).cut ∧ (w i).cut ≤ left G i w := by
  have real : Trial (J i) (left G i w) D C ((process J G D C).law i w) := by
    simp only [process,select,dif_pos ok]
    exact ok.choose_spec
  exact ⟨(real.good _ h).1,(real.good _ h).2.1⟩

end TreePacking743.Near

/- Control the total cost at every vertex, then rule out unsuccessful
steps using the four-neighborhood condition. -/

namespace TreePacking743.Near
open SimpleGraph Finset
open scoped Classical
variable {n m : ℕ} (J : ℕ → SimpleGraph (Fin n) → Prop) (G : SimpleGraph (Fin n))
  {D C η ε p : ℝ}

theorem run (hn : 4 ≤ n) (len : m ≤ n) (budget : Budget n η C D)
    (few : (m:ℝ)*C ≤ η*n) :
    ∃ w, (process J G D C).Follows m w ∧ ∀ x, ∑ i ∈ range m, cost (w i) x ≤ 2*(η*n) := by
  let P := process J G D C
  let z := fun _ : ℕ => Packet.empty n
  have large : (4:ℝ) ≤ n := by exact_mod_cast hn
  have pos := zero_lt_one.trans budget.large
  have hc := zero_le_one.trans budget.cost
  have bound (x) := bounded (m := m) J G D C (zero_le_one.trans budget.unit) hc x
  have total : ∑ _i ∈ range m, C ≤ C*n := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast len) hc
  have good (x) := (bound x).likely z le_rfl budget (fun _ _ => le_rfl) total
  have low : (Fintype.card (Fin n):ℝ) * (2/(n:ℝ)^40) < 1 := by
    rw [Fintype.card_fin]
    field_simp
    have e := pow_le_pow_right₀ budget.large.le (by decide : 1 ≤ (39:ℕ))
    rw [pow_one] at e
    linarith only [e,large]
  obtain ⟨w,hw,h⟩ := (Law.likely_finite _ good).choose low
  refine ⟨w,P.follows _ hw,fun x => ?_⟩
  have e := (abs_le.mp (h x)).2
  simp only [Kernel.err,Kernel.noise,sum_sub_distrib] at e
  have t := sum_le_sum (s := range m) (fun i hi => (bound x).mean i (mem_range.mp hi) w)
  rw [sum_const,card_range,nsmul_eq_mul] at t
  change ∑ i ∈ range m, charge x i w ≤ _
  linarith only [t,few,e]

theorem pack (hn : 4 ≤ n) (len : m ≤ n) (budget : Budget n η C D)
    (few : (m:ℝ)*C ≤ η*n) (small : 9*η ≤ ε) (init : Four G p (η*n))
    (ready : ∀ i < m, ∀ H, Four H p (ε*n) → ∃ μ, Trial (J i) H D C μ) :
    ∃ w : History (Packet n), Thinning G (left G m w) (2*(η*n)) ∧
      ∀ i < m, J i (w i).cut ∧ (w i).cut ≤ left G i w := by
  obtain ⟨w,h,bill⟩ := run J G hn len budget few
  refine ⟨w,thin G le_rfl bill,fun i hi => ?_⟩
  have hp := budget.pos
  have stable := (thin G hi.le bill).four init (by positivity)
    (show 4*(2*(η*n)) + η*n ≤ ε*n by
      linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) n)])
  exact works J G D C (ready i hi _ stable) (h i hi)

end TreePacking743.Near

/- Convert between an arbitrary finite family and the natural-number
indices of an ordered sampling process, including the empty family. -/

namespace TreePacking743.Index
open Finset
open scoped Classical

variable {I X : Type} [Fintype I]

noncomputable def time (i : I) : ℕ := (Fintype.equivFin I i).val

theorem lt (i : I) : time i < Fintype.card I := (Fintype.equivFin I i).isLt

theorem inj : Function.Injective (time (I := I)) :=
  Fin.val_injective.comp (Fintype.equivFin I).injective

theorem covers {j : ℕ} (h : j < Fintype.card I) : ∃ i : I, time i = j := by
  refine ⟨(Fintype.equivFin I).symm ⟨j,h⟩,?_⟩
  simp [time]

noncomputable def extend (f : I → X) (x : X) (j : ℕ) :=
  if h : j < Fintype.card I then f ((Fintype.equivFin I).symm ⟨j,h⟩) else x

@[simp] theorem eval (f : I → X) (x : X) (i : I) : extend f x (time i) = f i := by
  simp [extend,time]

theorem total {R : Type} [AddCommMonoid R] (f : ℕ → R) :
    ∑ j ∈ range (Fintype.card I), f j = ∑ i : I, f (time i) := by
  symm
  refine sum_bij (fun i _ => time i) (fun i _ => mem_range.mpr (lt i))
    (fun _ _ _ _ e => inj e) ?_ (fun i _ => rfl)
  intro j hj
  obtain ⟨i,hi⟩ := covers (I := I) (mem_range.mp hj)
  exact ⟨i,mem_univ _,hi⟩

end TreePacking743.Index

/- Removing rows one by one realizes a simultaneous packing of a
finite family of graphs. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical
variable {I : Type} [Fintype I] {n : ℕ} {G : SimpleGraph (Fin n)} {D C η ε p : ℝ}

structure Removed (G H : SimpleGraph (Fin n)) (F : I → SimpleGraph (Fin n)) : Prop where
  sub : ∀ i, F i ≤ G
  separate : ∀ i j, i ≠ j → Disjoint (F i).edgeSet (F j).edgeSet
  left : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ ∀ i, ¬(F i).Adj x y

namespace Near
open Index

theorem unroll {w : History (Packet n)}
    (fits : ∀ i : I, (w (time i)).cut ≤ left G (time i) w) :
    Removed G (left G (Fintype.card I) w) (fun i : I => (w (time i)).cut) := by
  have pair (i j : I) (lt : time i < time j) :
      Disjoint (w (time i)).cut.edgeSet (w (time j)).cut.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he ge
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at he ge
      exact (Book.remaining.mp ((fits j ge).2)).2 _ lt he
  refine ⟨fun i => (fits i).trans inf_le_left,?_,?_⟩
  · intro i j ne
    rcases (inj.ne ne).lt_or_gt with a|a
    · exact pair i j a
    · exact (pair j i a).symm
  · intro x y
    constructor
    · intro h
      exact ⟨h.1,fun i => (Book.remaining.mp h.2).2 _ (lt i)⟩
    · rintro ⟨g,h⟩
      refine ⟨g,Book.remaining.mpr ⟨g.ne,?_⟩⟩
      intro j hj
      obtain ⟨i,rfl⟩ := covers hj
      exact h i

theorem family (J : I → SimpleGraph (Fin n) → Prop) (hn : 4 ≤ n)
    (len : Fintype.card I ≤ n) (budget : Budget n η C D)
    (few : (Fintype.card I:ℝ)*C ≤ η*n) (small : 9*η ≤ ε) (init : Four G p (η*n))
    (ready : ∀ i, ∀ H, Four H p (ε*n) → ∃ μ, Trial (J i) H D C μ) :
    ∃ H F, Removed G H F ∧ Thinning G H (2*(η*n)) ∧ ∀ i, J i (F i) := by
  let work := extend J (fun _ => True)
  have go : ∀ j < Fintype.card I, ∀ H, Four H p (ε*n) → ∃ μ, Trial (work j) H D C μ := by
    intro j hj
    obtain ⟨i,rfl⟩ := covers hj
    simpa only [work,eval] using ready i
  obtain ⟨w,thin',good⟩ := pack work G hn len budget few small init go
  refine ⟨_,_,unroll (G := G) (w := w) (fun i : I => (good _ (lt i)).2),thin',fun i => ?_⟩
  simpa only [work,eval] using (good _ (lt i)).1

end Near
end TreePacking743

/- Pack a short sequence of large trees. The family may include
spanning trees. The remaining graph has small degree loss everywhere. -/

namespace TreePacking743
open SimpleGraph Filter Real
open scoped Classical

def NearPack (n : ℕ) (a α η D : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (k : I → ℕ) (T : (i : I) → SimpleGraph (Fin (k i))),
    (Fintype.card I:ℝ) ≤ α*n →
    (∀ i, k i ≤ n ∧ n ≤ 2*k i ∧ (T i).IsTree ∧ ((T i).maxDegree:ℝ) ≤ D) →
    ∀ p : ℝ, a ≤ p → p ≤ 1 → ∀ G : SimpleGraph (Fin n), Four G p (η*n) →
    ∃ H : SimpleGraph (Fin n), ∃ (f : (i : I) → Fin (k i) ↪ Fin n),
      Removed G H (fun i => (T i).map (f i)) ∧ Thinning G H (2*(η*n))

theorem nearly_spanning {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    ∃ η α c₀ : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ 1 ∧ 0 < α ∧ α ≤ η ∧ 0 < c₀ ∧
      ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ᶠ n : ℕ in atTop, NearPack n a α η (c*n/log n) := by
  obtain ⟨K,γ,ε,s⟩ := Reserve.scale_exists ha
  let C := 2+4*K
  have hc : 1 ≤ C := by unfold C; linarith only [s.unit]
  have cp := zero_lt_one.trans_le hc
  let η := min δ (ε/9)
  have hη : 0 < η := by have := s.pos; unfold η; positivity
  have small : 9*η ≤ ε := by linarith only [show η ≤ ε/9 from min_le_right ..]
  have hi : η ≤ 1 := by linarith only [small,s.cap]
  let α := η/C
  have hα : α ≤ η := div_le_self hη.le hc
  obtain ⟨c₁,h₁,r⟩ := eventual_budget (C := 1) (R := 1) le_rfl le_rfl s.pos s.cap
  obtain ⟨c₂,h₂,b⟩ := eventual_budget (R := 1) hc le_rfl hη hi
  refine ⟨η,α,min c₁ c₂,hη,min_le_left ..,hi,by unfold α; positivity,hα,
    lt_min h₁ h₂,fun c pos h => ?_⟩
  filter_upwards [r c pos (le_min_iff.mp h).1,b c pos (le_min_iff.mp h).2] with n hr hb
  intro I _ k T count trees p hp hp1 G four
  have hn : 4 ≤ n := by
    exact_mod_cast hr.1.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) s.cap)
  have len : Fintype.card I ≤ n := by
    exact_mod_cast count.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (hα.trans hi))
  have few : (Fintype.card I:ℝ)*C ≤ η*n := by
    apply (mul_le_mul_of_nonneg_right count cp.le).trans
    exact le_of_eq (by unfold α; field_simp)
  have budget : Budget n η C (c*n/log n) := by simpa using hb.2.2.2
  have ready (i : I) (H : SimpleGraph (Fin n)) (ok : Four H p (ε*n)) :
      ∃ μ, Near.Trial (Near.realizes (T i)) H (c*n/log n) C μ := by
    obtain ⟨size,big,ht,deg⟩ := trees i
    exact Near.sample ht (by simpa using size : Fintype.card (Fin (k i)) ≤ n)
      (by simpa using big) deg s hp hp1 ok hn hr.2.2.1 hr.2.1
  obtain ⟨H,F,placed,thin,cert⟩ := Near.family (fun i => Near.realizes (T i))
    hn len budget few small four ready
  unfold Near.realizes at cert
  choose f eq using cert
  exact ⟨H,f,(funext eq : F = fun i => (T i).map (f i)) ▸ placed,thin⟩

end TreePacking743

/- An order-independent form of the packing certificate, indexed by
the original family of trees. -/

namespace TreePacking743
open Finset SimpleGraph Index
open scoped Classical

variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def predicted (J : I → Job n) := 1 - ∑ i, (J i).shift

structure Portfolio (J : I → Job n) (t : ℝ) (H : SimpleGraph (Fin n)) (P : I → Packet n) : Prop where
  cert : ∀ i, (J i).cert (P i)
  removed : Removed ⊤ H (fun i => (P i).cut)
  regular : Four H (predicted J) t
  loads : ∀ x y, |(∑ i, (P i).load x y) - ∑ i, (J i).goal x y| ≤ t
  palette : ∀ i x,
    |((H.neighborFinset x ∩ (P i).palette).card:ℝ) - predicted J*((n:ℝ)*(J i).fraction)| ≤ t
  both : ∀ i j, i ≠ j → ∀ x,
    |((H.neighborFinset x ∩ ((P i).palette ∩ (P j).palette)).card:ℝ) -
      predicted J*((n:ℝ)*(J i).fraction*(J j).fraction)| ≤ t
  weight : ∀ i, ∀ y ∈ (P i).palette, Packet.count H (P i).weight y ≤ predicted J*(J i).mass + t

namespace Portfolio

def fallback (n : ℕ) : Job n := ⟨0,0,0,fun _ => True⟩

noncomputable def book (J : I → Job n) : Book n := ⟨Fintype.card I, extend J (fallback n)⟩

@[simp] theorem row (J : I → Job n) (i : I) : (book J).job (time i) = J i :=
  Index.eval J _ _

theorem density (J : I → Job n) : (book J).density (book J).m = predicted J := by
  rw [Book.density,show (book J).m = Fintype.card I from rfl,Index.total]
  simp only [row,predicted]

theorem unpack {J : I → Job n} {t : ℝ} {w : History (Packet n)}
    (h : (book J).Packed t w) :
    Portfolio J t (Book.host (book J).m w) (fun i => w (time i)) := by
  have fit (i : I) : time i < (book J).m := lt i
  refine ⟨fun i => by simpa only [row] using h.cert _ (fit i),
    ⟨fun _ => le_top,fun i j ne => h.disjoint _ (fit i) _ (fit j) (inj.ne ne),?_⟩,
    by rw [← density]; exact h.regular,?_,?_,?_,?_⟩
  · intro x y
    rw [Book.remaining,top_adj]
    constructor
    · exact fun h => ⟨h.1,fun i => h.2 _ (fit i)⟩
    · rintro ⟨e,g⟩
      refine ⟨e,fun j hj => ?_⟩
      obtain ⟨i,rfl⟩ := covers (I := I) hj
      exact g i
  · intro x y
    have z := h.loads x y
    rw [show (book J).m = Fintype.card I from rfl,Index.total,Index.total] at z
    simpa only [row] using z
  · intro i x
    simpa only [Book.sectionSize,row,density] using h.palette _ (fit i) x
  · intro i j ne x
    simpa only [Book.sectionSize,row,density] using
      h.both _ (fit i) _ (fit j) (inj.ne ne) x
  · intro i y hy
    simpa only [row,density] using h.weight _ (fit i) y hy

end Portfolio
end TreePacking743

/- A zero-edge job for an order handled by the second phase. It does
not affect the residual graph or the parent counts. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical
variable {n k : ℕ} {D : ℝ} {T : SimpleGraph (Fin k)}

noncomputable def idle (n : ℕ) (T : SimpleGraph (Fin k)) : Job n :=
  forestJob (T.induce (∅ : Set (Fin k))) (fun _ => 0) 0

namespace idle

@[simp] theorem steps (n : ℕ) (T : SimpleGraph (Fin k)) : (idle n T).steps = 0 := rfl

@[simp] theorem mass (n : ℕ) (T : SimpleGraph (Fin k)) : (idle n T).mass = 0 := by
  simp [idle,forestJob]

@[simp] theorem darts (n : ℕ) (T : SimpleGraph (Fin k)) : (idle n T).darts = 0 := by
  simp [idle,forestJob,dart_card_eq_sum_degrees]

theorem eligible (ht : T.IsTree) (d : (T.maxDegree:ℝ) ≤ D) :
    (idle n T).Eligible D := by
  refine induced_eligible ht _ _ d (by simp) (Nat.zero_le _) ?_ (by simp) ?_ (by simp)
  · change (idle n T).darts ≤ _
    rw [darts]
    positivity
  · exact fun _ => (Nat.cast_nonneg _).trans d

theorem data {P : Packet n} (h : (idle n T).cert P) :
    P.cut = ⊥ ∧ ∀ x, P.weight x = 0 := by
  obtain ⟨f,e,w,_⟩ := h
  constructor
  · rw [e]
    ext x y
    rw [map_adj]
    simp
  · simp [w,pushed]

end idle
end TreePacking743

/-
# Deterministic preparation for the almost linear degree tree packing problem

Select equal batches of leaves. For any embedding of the surviving cores, compute
the precise number of leftover edges and bound the load contributed by each tree.
Then reserve enough slack for concentration and outdegree correction.
-/

namespace TreePacking743
open Filter Finset SimpleGraph Real
open scoped Classical

/-- A leaf's neighbor still has a neighbor after the leaf is removed. -/
theorem leaf_neighbor_not_leaf {k : ℕ} (T : SimpleGraph (Fin k)) (hT : T.IsTree) (hk : 3 ≤ k)
    {x y : Fin k} (hx : T.degree x = 1) (hxy : T.Adj x y) : T.degree y ≠ 1 := by
  let S := ({x}ᶜ : Set (Fin k))
  have : Nontrivial S := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    change 1 < Fintype.card {z : Fin k // ¬ z = x}
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp
    omega
  let t : S := ⟨y, hxy.ne.symm⟩
  obtain ⟨z,hz⟩ :=
    (hT.connected.induce_compl_singleton_of_degree_eq_one hx).preconnected.exists_adj_of_nontrivial t
  intro hy
  obtain ⟨v,_,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hy
  exact z.property ((uniq _ (show T.Adj y z.val from hz)).trans (uniq _ hxy.symm).symm)

/-- Prescribe the number of discarded leaves before choosing the embedding. -/
theorem prune_exactly {k r : ℕ} (T : SimpleGraph (Fin k)) (hT : T.IsTree)
    (hkr : 0 < r → 3 ≤ k) (hr : r ≤ (univ.filter fun x => T.degree x = 1).card) :
    ∃ (C : Set (Fin k)) (par : {v // v ∉ C} → C),
      (∀ (x : {v // v ∉ C}) y, T.Adj x.val y → y = (par x).val) ∧
      Nat.card {v // v ∉ C} = r := by
  obtain ⟨L,hL,hsize⟩ := Finset.exists_subset_card_eq hr
  let C : Set (Fin k) := (L : Set (Fin k))ᶜ
  have removed (x : {v // v ∉ C}) : x.val ∈ L := by simpa [C] using x.property
  have hparent (x : {v // v ∉ C}) : ∃ u : C, ∀ y, T.Adj x.val y → y = u.val := by
    have hx := (mem_filter.mp (hL (removed x))).2
    obtain ⟨y,hxy,hy⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    have hk := hkr (hsize ▸ card_pos.mpr ⟨x.val,removed x⟩)
    refine ⟨⟨y, ?_⟩, hy⟩
    exact fun h => leaf_neighbor_not_leaf T hT hk hx hxy (mem_filter.mp (hL h)).2
  choose par hp using hparent
  refine ⟨C,par,hp,?_⟩
  simpa [C] using hsize

/-- Prune the selected trees uniformly and leave all other trees intact. -/
theorem prune {n r : ℕ} (hn : 24 ≤ n) (hr : r ≤ n/100000000)
    (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ)
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hJ : J ⊆ Icc ((n+7)/8) (7*n/8))
    (hleaf : ∀ k ∈ J, n/100000000 ≤ (univ.filter fun x => (T k).degree x = 1).card) :
    let S := Set.Icc 2 n
    ∃ (C : (k:S) → Set (Fin k)) (par : (k:S) → {v // v ∉ C k} → C k),
      (∀ k x y,(T (k:S)).Adj x.val y → y=(par k x).val) ∧
      (∀ k:S, Nat.card {v // v ∉ C k} = if k.val ∈ J then r else 0) := by
  let S := Set.Icc 2 n
  let R (k : S) := if k.val ∈ J then r else 0
  have hkr (k : S) : 0 < R k → 3 ≤ k.val := by
    by_cases h : k.val ∈ J
    · have lower := (mem_Icc.mp (hJ h)).1
      omega
    · simp [R,h]
  have hsize (k : S) : R k ≤ (univ.filter fun x => (T k).degree x = 1).card := by
    unfold R
    split
    · exact hr.trans (hleaf _ ‹_›)
    · exact Nat.zero_le _
  choose C par hp hc using fun k : S =>
    prune_exactly (T k) (hT k k.property) (hkr k) (hsize k)
  exact ⟨C,par,hp,hc⟩

theorem sum_parent_weights {V W : Type*} [Fintype V] [Fintype W] (g : V → W) :
    ∑ u, Nat.card {x : V // g x = u} = Fintype.card V := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := g)
    (fun _ _ => mem_univ _)).symm.trans card_univ

theorem core_size {k n : ℕ} (T : SimpleGraph (Fin k)) (C : Set (Fin k))
    (par : {v // v ∉ C} → C) (f : C ↪ Fin n)
    (htree : T.IsTree) (hp : ∀ x y, T.Adj x.val y → y = (par x).val) :
    ((T.induce C).map f).edgeFinset.card +
      (∑ u, Nat.card {x : {v // v ∉ C} // f (par x) = u}) = k - 1 := by
  classical
  have : Nonempty C := by
    obtain ⟨v⟩ := htree.connected.nonempty
    by_cases hv : v ∈ C
    · exact ⟨⟨v, hv⟩⟩
    · exact ⟨par ⟨v, hv⟩⟩
  have hC : (T.induce C).IsTree := by
    refine ⟨⟨htree.connected.preconnected.induce_of_degree_eq_one ?_⟩,
      htree.isAcyclic.induce C⟩
    intro v hv x hx y hy
    exact (hp ⟨v, hv⟩ x hx).trans (hp ⟨v, hv⟩ y hy).symm
  rw [card_edgeFinset_map, sum_parent_weights (fun x => f (par x)),
    Fintype.card_subtype_compl, Fintype.card_fin]
  have hle : Fintype.card C ≤ k := by
    simpa using Fintype.card_le_of_injective (Subtype.val : C → Fin k) Subtype.val_injective
  change (T.induce C).edgeFinset.card + (k - Fintype.card C) = k - 1
  have he : (T.induce C).edgeFinset.card + 1 = Fintype.card C := hC.card_edgeFinset
  omega

theorem core_mass {n : ℕ} (T : (k : ℕ) → SimpleGraph (Fin k))
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (par : (k : Set.Icc 2 n) → {v // v ∉ C k} → C k)
    (f : (k : Set.Icc 2 n) → C k ↪ Fin n) (H : SimpleGraph (Fin n))
    (htree : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hp : ∀ k x y, (T (k : Set.Icc 2 n)).Adj x.val y → y = (par k x).val) :
    let G (k : Set.Icc 2 n) := ((T k).induce (C k)).map (f k)
    let w (u : Fin n) (k : Set.Icc 2 n) := Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
    (∀ k l : Set.Icc 2 n, k.val < l.val → Disjoint (G k).edgeSet (G l).edgeSet) →
    (∀ u v, H.Adj u v ↔ u ≠ v ∧ ∀ k, ¬(G k).Adj u v) →
    H.edgeFinset.card = ∑ u, ∑ k, w u k := by
  classical
  intro G w hd hH
  let E := univ.biUnion fun k => (G k).edgeFinset
  have hE : E.card = ∑ k, (G k).edgeFinset.card := by
    apply card_biUnion
    intro k _ l _ hkl
    have hdis : Disjoint (G k).edgeSet (G l).edgeSet := by
      rcases lt_or_gt_of_ne (show k.val ≠ l.val from fun e => hkl (Subtype.ext e)) with h | h
      · exact hd k l h
      · exact (hd l k h).symm
    exact Finset.disjoint_left.mpr fun _ he he' =>
      Set.disjoint_left.mp hdis (mem_edgeFinset.mp he) (mem_edgeFinset.mp he')
  have free : H.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset \ E := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v => simp [E, mem_edgeSet, hH]
  have sub : E ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    intro e he
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp he
    exact edgeFinset_mono (show G k ≤ ⊤ from le_top) hk
  have total : E.card + (∑ k, ∑ u, w u k) = n.choose 2 := by
    rw [hE, ← sum_add_distrib, ← Erdos743.sum_Icc_two_sub_one,
      sum_subtype (Icc 2 n) (p := fun k => k ∈ Set.Icc 2 n) (fun _ => mem_Icc)]
    exact sum_congr rfl fun k _ => core_size (T k) (C k) (par k) (f k) (htree _ k.prop) (hp k)
  rw [free, card_sdiff_of_subset sub, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, sum_comm, ← total, Nat.add_sub_cancel_left]

/-- All discarded vertices sent to the same host parent are adjacent to the same
core vertex, because the core map is injective. -/
theorem leaf_weight_le {k n : ℕ} (T : SimpleGraph (Fin k)) (C : Set (Fin k))
    (par : {v // v ∉ C} → C) (f : C ↪ Fin n) (hT : T.IsTree)
    (hp : ∀ (x : {v // v ∉ C}) y, T.Adj x.val y → y = (par x).val) (u : Fin n) :
    Nat.card {x : {v // v ∉ C} // f (par x) = u} ≤ T.maxDegree := by
  let X := {x : {v // v ∉ C} // f (par x) = u}
  rcases Nat.eq_zero_or_pos (Nat.card X) with h | h
  · exact h.le.trans (Nat.zero_le _)
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp h).1
  let z := par x.val
  have adj (y : X) : T.Adj z.val y.val.val := by
    have ne : y.val.val ≠ z.val := fun e => y.val.property (e.symm ▸ z.property)
    obtain ⟨v,hv⟩ := (hT.connected y.val.val z.val).nonempty_neighborSet_left ne
    have he : v = z.val := (hp y.val v hv).trans
      (congrArg Subtype.val (f.injective (y.property.trans x.property.symm)))
    exact (he ▸ (show T.Adj y.val.val v from hv)).symm
  let g : X → T.neighborSet z.val := fun y => ⟨y.val.val, adj y⟩
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun v : T.neighborSet z.val => v.val) h))
  apply (Nat.card_le_card_of_injective g hg).trans
  rw [Nat.card_eq_fintype_card, T.card_neighborSet_eq_degree]
  exact T.degree_le_maxDegree _

/-- Summing over the fibers counts each removed vertex exactly once. -/
theorem leaf_weight_sum {k n : ℕ} (C : Set (Fin k))
    (par : {v // v ∉ C} → C) (f : C ↪ Fin n) :
    (∑ u : Fin n, (Nat.card {x : {v // v ∉ C} // f (par x) = u} : ℝ)) =
    (Nat.card {v // v ∉ C} : ℝ) := by
  rw [← Nat.cast_sum, ← Nat.card_sigma]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.sigmaFiberEquiv fun x => f (par x)))

private theorem sampling_tail {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let S := Set.Icc 2 n
      let sets := Fintype.card (Unit ⊕ (S ⊕ S × S))
      ((n * sets + n * n : ℕ) : ℝ) * 2 * exp (-(ε^2 * n)^2 / ((n : ℝ) / 2)) < 1 := by
  have lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (↑(3 : ℕ)) (2 * ε^4) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, lim.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / 8 by norm_num))] with n hn hlim
  dsimp only [Function.comp_apply] at hlim
  rw [Real.rpow_natCast] at hlim
  let S := Set.Icc 2 n
  let sets := Fintype.card (Unit ⊕ (S ⊕ S × S))
  have hs : Fintype.card S ≤ n := by
    rw [← Set.toFinset_card]
    simp only [S, Set.toFinset_Icc, Nat.card_Icc]
    omega
  have hn2 : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  have hsets : sets ≤ 3 * (n * n) := by
    simp only [sets, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod]
    have hmul := Nat.mul_le_mul hs hs
    omega
  have hcount : n * sets + n * n ≤ 4 * n^3 := by
    calc
      _ ≤ n * (3 * (n * n)) + n * (n * n) := Nat.add_le_add
        (Nat.mul_le_mul_left _ hsets) (Nat.mul_le_mul_left _ hn2)
      _ = _ := by ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : -(ε ^ 2 * (n : ℝ)) ^ 2 / ((n : ℝ) / 2) = -(2 * ε^4) * n := by
    field_simp
  dsimp only
  rw [hh]
  calc
    _ ≤ 4 * (n : ℝ)^3 * 2 * exp (-(2 * ε^4) * n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hcount) (by norm_num)) (by positivity)
    _ < 1 := by linarith only [hlim]

theorem budget {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      let S := Set.Icc 2 n
      let sets := Fintype.card (Unit ⊕ (S ⊕ S × S))
      ∃ (b M : ℕ) (t : ℝ),
        let B := b + 2*M
        0 < M ∧ 0 ≤ t ∧
        ((n*sets+n*n:ℕ):ℝ)*2*exp (-t^2/((n:ℝ)/2)) < 1 ∧
        2*ε^2*n+t ≤ b ∧ ((2*B+n*b/M:ℕ):ℝ)+t ≤ 20*ε*n ∧ t+(B:ℝ) ≤ 10*ε*n := by
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (show 0 < ε^2 by positivity)
  filter_upwards [sampling_tail hε, grow.eventually (eventually_ge_atTop 2)] with n htail hlarge
  change 2 ≤ ε^2 * (n : ℝ) at hlarge
  let b := ⌈3 * ε^2 * n⌉₊
  let M := ⌈ε * n⌉₊
  have ht : ε^2 * (n : ℝ) ≤ ε * n :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hlo : 2 ≤ ε * (n : ℝ) := hlarge.trans ht
  have hMlo : ε * (n : ℝ) ≤ M := Nat.le_ceil _
  have hM : 0 < M := Nat.ceil_pos.mpr (by linarith only [hlo])
  have hMhi : (M : ℝ) ≤ 3/2 * ε * n := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ ε * (n : ℝ) by positivity)
    dsimp [M]
    linarith only [h, hlo]
  have hblo : 3 * ε^2 * (n : ℝ) ≤ b := Nat.le_ceil _
  have hbhi : (b : ℝ) ≤ 4 * ε^2 * n := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 3 * ε^2 * (n : ℝ) by positivity)
    dsimp [b]
    linarith only [h, hlarge]
  have hB : ((b + 2 * M : ℕ) : ℝ) ≤ 7 * ε * n := by
    push_cast
    linarith only [hbhi, ht, hMhi]
  have hdiv : ((n * b / M : ℕ) : ℝ) ≤ 4 * ε * n := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < M by exact_mod_cast hM)
    calc
      _ ≤ (n : ℝ) * b := by exact_mod_cast Nat.div_mul_le_self (n*b) M
      _ ≤ (n : ℝ) * (4 * ε^2 * n) := mul_le_mul_of_nonneg_left hbhi (by positivity)
      _ = 4 * ε * n * (ε * n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMlo (by positivity)
  refine ⟨b, M, ε^2 * n, hM, by positivity, htail, ?_, ?_, ?_⟩
  · linarith only [hblo]
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [ht, hlo, hB, hdiv]
  · linarith only [ht, hlo, hB]

end TreePacking743

/-
# Reduction of the leaf case to undirected almost perfect packing

The one geometric input below is modeled on Lemma 18 of Allen, Böttcher,
Clemens and Taraz, arXiv:1906.11558. The density parameter here is the limiting
density 2μν. We use absolute errors δn and only the first two orders of
quasirandomness. The allowed sets A are complements of the padded core images.
Only the special trees need estimates involving their own allowed sets.
-/

namespace TreePacking743
open Filter Finset SimpleGraph Real
open scoped Classical

/-- Remaining embedding problem, stated for the prescribed guest sizes.
The omitted leaves and their parents are fixed *before* the embedding is chosen. -/
def CoreEmbedding : Prop :=
  let μ : ℝ := 1 / 100000000
  ∀ q : ℝ, 0 < q → ∃ ν ∈ Set.Ioo 0 μ, 2 * μ * ν < q ∧
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
  ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c*n/log n) →
    J ⊆ Icc ((n+7)/8) (7*n/8) → J.card = n/100000000 →
    let S := Set.Icc 2 n
    let p := 2 * μ * ν
    let m := p * n / 2
    ∀ (C : (k : S) → Set (Fin k)) (par : (k : S) → {v // v ∉ C k} → C k),
    (∀ k x y, (T (k : S)).Adj x.val y → y = (par k x).val) →
    (∀ k : S, Nat.card {v // v ∉ C k} = if k.val ∈ J then ⌊ν * n⌋₊ else 0) →
    ∃ (f : (k : S) → C k ↪ Fin n) (H : SimpleGraph (Fin n)) (A : S → Finset (Fin n)),
    let G (k : S) := ((T k).induce (C k)).map (f k)
    let w (u : Fin n) (k : S) := Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
    let N := H.neighborFinset
    (∀ k l : S, k.val < l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
    (∀ u v, H.Adj u v ↔ u ≠ v ∧ ∀ k, ¬(G k).Adj u v) ∧
    (∀ k y, f k y ∉ A k) ∧
    (∀ u, |(H.degree u : ℝ) - p*n| ≤ δ*n) ∧
    (∀ u v, u ≠ v → |((N u ∩ N v).card : ℝ) - p^2*n| ≤ δ*n) ∧
    (∀ u, |((∑ k, w u k : ℕ) : ℝ) - m| ≤ δ*n) ∧
    (∀ u (k : S), k.val ∈ J → |((N u ∩ A k).card : ℝ) - μ*p*n| ≤ δ*n) ∧
    (∀ u (k l : S), k ≠ l → k.val ∈ J → l.val ∈ J →
      |((N u ∩ (A k ∩ A l)).card : ℝ) - μ^2*p*n| ≤ δ*n) ∧
    (∀ u y, u ≠ y → |(∑ k, if y ∈ A k then (w u k : ℝ) else 0) - μ*m| ≤ δ*n) ∧
    (∀ k : S, k.val ∈ J → ∀ y ∈ A k,
      (∑ u, if u ∈ N y then (w u k : ℝ) else 0) ≤ 10*p^2*n/μ)

private theorem half_error {x y e : ℝ} (h : |x - y| ≤ e) :
    |x / 2 - y / 2| ≤ e := by
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_nonneg (x-y)]

private theorem choose_tolerance {μ p : ℝ} (hm : 0 < μ) (hm1 : μ ≤ 1) (hp : 0 < p) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ n : ℕ, 0 < n →
      let m := p * n / 2
      100*ε*n < p^2*n ∧ ε^2*n ≤ ε*n ∧
      11*ε*n ≤ p*m ∧ 11*ε*n ≤ p*(μ*m) ∧ 11*ε*n ≤ p*(μ^2*m) := by
  let ε := min 1 (μ^2 * p^2 / 1000)
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := min_le_left ..
  refine ⟨ε, he, he1, ?_⟩
  intro n hn m
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have h0 : ε ≤ μ^2 * p^2 / 1000 := min_le_right ..
  have h1 := mul_le_mul_of_nonneg_right h0 hpos.le
  have h2 := mul_le_mul_of_nonneg_right (show μ^2 ≤ 1 by nlinarith)
    (show 0 ≤ p^2 * (n:ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show μ^2 ≤ μ by nlinarith)
    (show 0 ≤ p^2 * (n:ℝ) by positivity)
  have h4 := mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith) hpos.le
  have hepos : 0 < ε * (n:ℝ) := by positivity
  dsimp only [m]
  exact ⟨by linarith, h4, by linarith, by linarith, by linarith⟩

private theorem floor_bound {ν : ℝ} (h : ν ≤ 1 / 100000000) (n : ℕ) :
    ⌊ν * n⌋₊ ≤ n / 100000000 := by
  by_cases hν : 0 ≤ ν
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 100000000)).mpr
    have h1 := Nat.floor_le (show 0 ≤ ν * (n:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast (show (⌊ν * n⌋₊:ℝ) * 100000000 ≤ n by linarith)
  · rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hν) (by positivity))]
    exact Nat.zero_le _

set_option maxHeartbeats 2000000 in
/-- Convert accurate undirected statistics into the finite hypotheses needed for
orientation, without any assumptions on total mass or individual parent loads. -/
theorem prepare (pack : CoreEmbedding) :
    OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1_H3_R1.H1 := by
  let μ : ℝ := 1 / 100000000
  have hμ : 0 < μ := by norm_num [μ]
  have hm1 : μ ≤ 1 := by norm_num [μ]
  refine ⟨μ,hμ,hm1,?_⟩
  intro q hq
  obtain ⟨ν, hν, hqν, packν⟩ := pack q hq
  let p := 2 * μ * ν
  have hp : 0 < p := mul_pos (by positivity) hν.1
  refine ⟨p, ⟨hp, hqν⟩, ?_⟩
  intro d hd
  obtain ⟨ε, he, he1, bounds⟩ := choose_tolerance hμ hm1 hp
  obtain ⟨c, hc, embed⟩ := packν (ε^2) (by positivity)
  refine ⟨min c d, lt_min hc hd, ?_⟩
  filter_upwards [embed, budget he he1, eventually_ge_atTop 24] with n hn hb hn12
  intro T hT r hmany
  obtain ⟨J, hsub, hcard⟩ := Finset.exists_subset_card_eq hmany
  have hJ : J ⊆ Icc ((n+7)/8) (7*n/8) := fun k hk => (mem_filter.mp (hsub hk)).1
  have hleaf : ∀ k ∈ J, r ≤ (univ.filter fun x => (T k).degree x = 1).card :=
    fun k hk => (mem_filter.mp (hsub hk)).2
  let S := Set.Icc 2 n
  have htree : ∀ k ∈ Set.Icc 2 n, (T k).IsTree := fun k hk => (hT k hk).1
  have hlog : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have cap (x : ℝ) (hx : min c d ≤ x) (k : S) :
      ((T k).maxDegree : ℝ) ≤ x*n/log n :=
    (hT k k.prop).2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx (by positivity)) hlog)
  obtain ⟨C, par, hpar, hsize⟩ := prune hn12 (floor_bound hν.2.le n) T J htree hJ hleaf
  obtain ⟨f,H,A,dis,free,fresh,deg,codeg,parent,one,two,row,incoming⟩ :=
    hn T J (fun k hk => ⟨htree k hk, cap c (min_le_left ..) ⟨k,hk⟩⟩) hJ hcard C par hpar hsize
  obtain ⟨b,M,t,hM,ht,tail,hb',paths,slack⟩ := hb
  obtain ⟨small,sq,s0,s1,s2⟩ := bounds n (by omega)
  let w (u : Fin n) (k : S) := Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
  have zero (k : S) (hk : k.val ∉ J) (u : Fin n) : w u k = 0 := by
    have empty : IsEmpty {v // v ∉ C k} := by
      apply Fintype.card_eq_zero_iff.mp
      rw [← Nat.card_eq_fintype_card, hsize, if_neg hk]
    simp [w, Nat.card_eq_fintype_card]
  have active (u : Fin n) (k : S) (hw : 0 < w u k) : k.val ∈ J := by
    by_contra hx
    exact (Nat.ne_of_gt hw) (zero k hx u)
  have dhalf (u : Fin n) : |(H.degree u : ℝ)/2 - p*n/2| ≤ ε^2*n :=
    half_error (deg u)
  refine ⟨C, par, f, H, A, b, M, t, hpar, dis, fun k u v h => ((free u v).mp h).2 k,
    fresh, hM, core_mass T C par f H htree hpar dis free, ht, tail,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have h := abs_sub_le ((H.degree u:ℝ)/2) (p*n/2) ((∑ k, w u k : ℕ):ℝ)
    rw [abs_sub_comm (p*n/2) _] at h
    have ha : |((∑ k, w u k : ℕ):ℝ) - p*n/2| ≤ ε^2*n := parent u
    change |(H.degree u : ℝ)/2 - ((∑ k, w u k : ℕ):ℝ)| + t ≤ b
    linarith only [dhalf u, h, ha, hb']
  · intro x y hxy
    have h : |((H.neighborFinset x ∩ H.neighborFinset y).card:ℝ) - p^2*n| ≤ ε^2*n :=
      codeg x y hxy
    linarith only [(abs_le.mp h).1, paths, sq, small, abs_nonneg
      (((H.neighborFinset x ∩ H.neighborFinset y).card:ℝ) - p^2*n)]
  · intro u
    linarith only [dhalf u, sq, slack, s0]
  · intro u k
    have hw := leaf_weight_le (T k) (C k) (par k) (f k) (htree _ k.prop) (hpar k) u
    exact (Nat.cast_le.mpr hw).trans (cap d (min_le_right ..) k)
  · intro u k hk
    have h : |((H.neighborFinset u ∩ A k).card:ℝ) - μ*p*n| ≤ ε^2*n :=
      one u k (active u k hk)
    have hh := half_error h
    rw [show μ*p*(n:ℝ)/2 = μ*(p*n/2) by ring] at hh
    linarith only [hh, sq, slack, s1]
  · intro u y hy
    have h := row u y ((H.mem_neighborFinset u y).mp hy).ne
    apply h.trans
    change ε^2*n ≤ p * (μ * (p*n/2))
    linarith only [sq, s1, show 0 ≤ ε*(n:ℝ) by positivity]
  · intro u k l hkl hk hl
    have h : |((H.neighborFinset u ∩ (A k ∩ A l)).card:ℝ) - μ^2*p*n| ≤ ε^2*n :=
      two u k l hkl (active u k hk) (active u l hl)
    have hh := half_error h
    rw [show μ^2*p*(n:ℝ)/2 = μ^2*(p*n/2) by ring] at hh
    linarith only [hh, sq, slack, s2]
  · intro u v huv
    have h : |((H.neighborFinset u ∩ H.neighborFinset v).card:ℝ) - p^2*n| ≤ ε^2*n :=
      codeg u v huv
    linarith only [(abs_le.mp h).2, small, sq, show 0 ≤ ε*(n:ℝ) by positivity]
  · intro k
    rw [leaf_weight_sum, hsize]
    have hnν : 0 ≤ ν*(n:ℝ) := mul_nonneg hν.1.le (by positivity)
    have hs : ((if k.val ∈ J then ⌊ν*n⌋₊ else 0 : ℕ):ℝ) ≤ ν*n := by
      split
      · exact Nat.floor_le hnν
      · simpa using hnν
    refine hs.trans ?_
    rw [le_div_iff₀ hμ]
    dsimp only [p]
    nlinarith only [mul_nonneg hμ.le hnν]
  · intro k y hy
    by_cases hk : k.val ∈ J
    · exact incoming k hk y hy
    · change (∑ u, if u ∈ H.neighborFinset y then (w u k:ℝ) else 0) ≤ 10*p^2*n/μ
      simp only [zero k hk, Nat.cast_zero, ite_self, sum_const_zero]
      positivity

end TreePacking743

/- Total number of removed vertices in the designated batch. -/

namespace TreePacking743
open Finset SimpleGraph Real Filter
open scoped Classical

theorem batch_total {n r : ℕ} (hn : 12 ≤ n) (J : Finset ℕ)
    (hJ : J ⊆ Icc ((n+7)/8) (7*n/8)) (hsize : J.card = n/100000000)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (hr : ∀ k : Set.Icc 2 n, Nat.card {v // v ∉ C k} = if k.val ∈ J then r else 0) :
    (∑ k : Set.Icc 2 n, Nat.card {v // v ∉ C k}) = (n/100000000)*r := by
  have batch : (Icc 2 n).filter (fun k => k ∈ J) = J := by
    ext k
    rw [mem_filter, and_iff_right_iff_imp]
    intro hk
    have hm := mem_Icc.mp (hJ hk)
    exact mem_Icc.mpr (by omega)
  simp_rw [hr]
  rw [← sum_subtype (Icc 2 n) (p := fun k => k ∈ Set.Icc 2 n) (fun _ => mem_Icc)
    (fun k => if k ∈ J then r else 0), ← sum_filter, batch, sum_const, hsize, smul_eq_mul]


private theorem double_floor_error {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(⌊x⌋₊ : ℝ) * (⌊y⌋₊ : ℝ) - x*y| ≤ x+y := by
  have hx' := Nat.floor_le hx
  have hy' := Nat.floor_le hy
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul hx' hy' (by positivity) hx))]
  have h₁ := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le hy
  have h₂ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one y).le
    (show 0 ≤ (⌊x⌋₊ : ℝ) by positivity)
  linarith only [h₁,h₂,hx']

/-- The integer pruning count gives the same relative error for every nonnegative weight. -/
theorem count_scaled {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) :
    let μ : ℝ := 1/100000000
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, 0 ≤ z →
      |((↑(n/100000000 : ℕ) : ℝ) * (⌊ν*n⌋₊ : ℝ)) * (z/n) - z*(2*μ*ν*n/2)| ≤
        η * (z*(2*μ*ν*n/2)) := by
  intro μ
  have hμ : 0 < μ := by unfold μ; positivity
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (show 0 < η * μ * ν by positivity)
  filter_upwards [eventually_gt_atTop 0, grow.eventually (eventually_ge_atTop (μ + ν))]
    with n hn hlarge
  change μ + ν ≤ η * μ * ν * (n : ℝ) at hlarge
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : ⌊μ * (n : ℝ)⌋₊ = n / 100000000 := by
    rw [show μ * (n : ℝ) = n / (100000000 : ℝ) by unfold μ; ring,
      Nat.floor_div_ofNat, Nat.floor_natCast]
  intro z hz
  have hmass : z*(2*μ*ν*n/2) = (μ*n)*(ν*n)*(z/n) := by field_simp
  rw [← he, hmass, ← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ z / n by positivity)]
  calc
    _ ≤ (μ*n + ν*n) * (z / n) := mul_le_mul_of_nonneg_right
      (double_floor_error (by positivity) (by positivity)) (by positivity)
    _ = (μ+ν)*n*(z/n) := by ring
    _ ≤ η*μ*ν*n*n*(z/n) := by gcongr
    _ = _ := by ring

end TreePacking743

/-
# A one-tree extension criterion for the leaf case

Labels outside the prefix are ignored. Any auxiliary regularity invariant
can be used. It must hold initially and imply the required residual graph
estimates when all rows are placed. The single-tree step must preserve it,
use only unused edges, avoid its own palette and have the prescribed
per-parent frequencies. Earlier placements never change.
-/

namespace TreePacking743
open Real Finset SimpleGraph Filter
open scoped Classical

abbrev Rows (n : ℕ) := ↥(Set.Icc 2 n)

variable {n : ℕ} {C : (k : Rows n) → Set (Fin k)}

structure Placement {n : ℕ} (C : (k : Rows n) → Set (Fin k)) where
  f : (k : Rows n) → C k ↪ Fin n
  A : Rows n → Finset (Fin n)

namespace Placement

variable (T : (k : ℕ) → SimpleGraph (Fin k))
  (par : (k : Rows n) → {v // v ∉ C k} → C k)

def placed (g : Placement C) (k : Rows n) : SimpleGraph (Fin n) :=
  ((T k).induce (C k)).map (g.f k)

end Placement
end TreePacking743

/- Pruned tree families and the rows delayed until the spanning phase. -/

namespace TreePacking743
open SimpleGraph Finset
open scoped Classical

structure Pruning (n : ℕ) (D : ℝ) (r l : ℕ) where
  T : (k : ℕ) → SimpleGraph (Fin k)
  J : Finset ℕ
  C : (k : Rows n) → Set (Fin k)
  par : (k : Rows n) → Outside (C k) → C k
  trees : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ D
  group : J ⊆ Icc ((n+7)/8) (7*n/8)
  size : J.card = n/100000000
  adj : ∀ k x y, (T (k : Rows n)).Adj x.val y → y = (par k x).val
  omitted : ∀ k : Rows n, Nat.card (Outside (C k)) = if k.val ∈ J then l else 0
  short : r ≤ n/100000000

namespace Pruning
variable {n r l : ℕ} {D : ℝ} (X : Pruning n D r l)

def tail (n r : ℕ) : Finset (Rows n) := univ.filter fun k => n-r < k.val

@[simp] theorem mem_tail {k : Rows n} : k ∈ tail n r ↔ n-r < k.val := by simp [tail]

theorem tail_card (n r : ℕ) : (tail n r).card ≤ r := by
  have h : (tail n r).card ≤ (Ioc (n-r) n).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    exact fun k hk => mem_Ioc.mpr ⟨mem_tail.mp hk,k.prop.2⟩
  rw [Nat.card_Ioc] at h
  omega

theorem rows_card (n : ℕ) : Fintype.card (Rows n) ≤ n := by
  rw [← Set.toFinset_card,Set.toFinset_Icc,Nat.card_Icc]
  omega

theorem early {k : Rows n} (hk : k.val ∈ X.J) : k ∉ tail n r := by
  have hi := (mem_Icc.mp (X.group hk)).2
  have lo := X.short
  rw [mem_tail]
  omega

theorem full {k : Rows n} (hk : k ∈ tail n r) : ∀ v, v ∈ X.C k := by
  have z := X.omitted k
  rw [if_neg (fun h => X.early h hk)] at z
  intro v
  by_contra hv
  exact (Nat.card_pos_iff.mpr ⟨⟨⟨v,hv⟩⟩,inferInstance⟩ : 0 < Nat.card (Outside (X.C k))).ne' z

def steps (k : Rows n) := if k.val ∈ X.J then n-n/100000000 else k.val

noncomputable def weight (k : Rows n) (v : X.C k) : ℝ :=
  Nat.card {x : Outside (X.C k) // X.par k x = v}

noncomputable def work (k : Rows n) : Job n :=
  if k ∈ tail n r then idle n (X.T k) else
    forestJob ((X.T k).induce (X.C k)) (X.weight k) (X.steps k)

theorem small (k : Rows n) : Fintype.card (X.C k) ≤ k.val := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (Subtype.val : X.C k → Fin k) Subtype.val_injective

theorem steps_lower (k : Rows n) : Fintype.card (X.C k) ≤ X.steps k := by
  apply (X.small k).trans
  unfold steps
  split
  · rename_i h
    have := (mem_Icc.mp (X.group h)).2
    omega
  · exact le_rfl

theorem room (k : Rows n) : (X.work k).steps ≤ n-r := by
  have := X.short
  unfold work
  split
  · rw [idle.steps]; exact Nat.zero_le _
  · rename_i h
    rw [mem_tail] at h
    change X.steps k ≤ n-r
    unfold steps
    split <;> omega

end Pruning
end TreePacking743

/- Dimensions and degree bounds for each pruned row. -/

namespace TreePacking743.Pruning
open Finset SimpleGraph
open scoped Classical
variable {n r l : ℕ} {D : ℝ} (X : Pruning n D r l)

theorem total (k : Rows n) : ∑ v, X.weight k v = (Nat.card (Outside (X.C k)):ℝ) := by
  unfold weight
  rw [← Nat.cast_sum,sum_parent_weights (X.par k),Nat.card_eq_fintype_card]

theorem mass (k : Rows n) : (X.work k).mass = (Nat.card (Outside (X.C k)):ℝ) := by
  unfold work
  split
  · rename_i hk
    rw [idle.mass,X.omitted,if_neg (fun h => X.early h hk),Nat.cast_zero]
  · exact X.total k

theorem weight_cap (k : Rows n) (v : X.C k) : X.weight k v ≤ D := by
  let f : X.C k ↪ Fin k := ⟨Subtype.val,Subtype.val_injective⟩
  have tree := X.trees k k.prop
  have b := leaf_weight_le (X.T k) (X.C k) (X.par k) f tree.1 (X.adj k) (f v)
  simpa only [f.injective.eq_iff,weight] using (Nat.cast_le.mpr b).trans tree.2

theorem edges (k : Rows n) :
    ((X.T k).induce (X.C k)).edgeFinset.card + Nat.card (Outside (X.C k)) = k.val-1 := by
  let f : X.C k ↪ Fin k := ⟨Subtype.val,Subtype.val_injective⟩
  have e := core_size (X.T k) (X.C k) (X.par k) f (X.trees k k.prop).1 (X.adj k)
  rw [card_edgeFinset_map,sum_parent_weights (fun x => f (X.par k x))] at e
  rw [Nat.card_eq_fintype_card]
  exact e

theorem eligible (k : Rows n) : (X.work k).Eligible D := by
  have tree := X.trees k k.prop
  have top := k.prop.2
  unfold work
  split
  · exact idle.eligible tree.1 tree.2
  have size : X.steps k ≤ n := by unfold steps; split <;> omega
  have e := X.edges k
  refine induced_eligible tree.1 _ _ tree.2 (X.steps_lower k) size ?_
    (fun _ => Nat.cast_nonneg _) (X.weight_cap k) ?_
  · rw [dart_card_eq_twice_card_edges]
    exact_mod_cast (show 2*((X.T k).induce (X.C k)).edgeFinset.card ≤ 2*n by omega)
  · rw [X.total]
    exact Nat.cast_le.mpr (by omega)

theorem darts (k : Rows n) :
    (X.work k).darts + 2*(X.work k).mass +
      (if k ∈ tail n r then 2*((k.val-1:ℕ):ℝ) else 0) = 2*((k.val-1:ℕ):ℝ) := by
  have e := X.edges k
  rw [X.mass]
  unfold work
  split
  · rename_i h
    rw [idle.darts,X.omitted,if_neg (fun g => X.early g h)]
    simp
  · simp only [forestJob,dart_card_eq_twice_card_edges]
    exact_mod_cast (show 2*((X.T k).induce (X.C k)).edgeFinset.card +
      2*Nat.card (Outside (X.C k)) + 0 = 2*(k.val-1) by omega)

end TreePacking743.Pruning

/- The residual density before the spanning phase is determined by
the removed leaves and the delayed rows. -/

namespace TreePacking743.Pruning
open Finset SimpleGraph
open scoped Classical
variable {n r l : ℕ} {D : ℝ} (X : Pruning n D r l)

noncomputable def mean (n l : ℕ) := ((n/100000000:ℕ):ℝ)*l/n

noncomputable def delayed (n r : ℕ) := ∑ k ∈ tail n r, 2*((k.val-1:ℕ):ℝ)

theorem total_mass (hn : 12 ≤ n) :
    ∑ k, (X.work k).mass = ((n/100000000:ℕ):ℝ)*l := by
  simp only [X.mass,← Nat.cast_sum]
  rw [batch_total hn X.J X.group X.size X.C X.omitted,Nat.cast_mul]

theorem total_darts (n : ℕ) :
    ∑ k : Rows n, 2*((k.val-1:ℕ):ℝ) = (n:ℝ)*(n-1) := by
  have h : ∑ k : Rows n, (k.val-1) = n.choose 2 := by
    rw [← Erdos743.sum_Icc_two_sub_one,
      sum_subtype (Icc 2 n) (p := fun k => k ∈ Set.Icc 2 n) (fun _ => mem_Icc)]
  rw [← mul_sum,← Nat.cast_sum,h,Nat.cast_choose_two]
  ring

theorem delayed_bounds (n r : ℕ) : 0 ≤ delayed n r ∧ delayed n r ≤ (r:ℝ)*(2*n) := by
  unfold delayed
  refine ⟨sum_nonneg (fun _ _ => by positivity),?_⟩
  have le (k : Rows n) (_ : k ∈ tail n r) : 2*((k.val-1:ℕ):ℝ) ≤ 2*n := by
    have := k.prop.2
    exact_mod_cast (show 2*(k.val-1) ≤ 2*n by omega)
  apply (sum_le_sum le).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tail_card n r)) (by positivity)

theorem prediction (hn : 12 ≤ n) :
    predicted X.work*n = 1 + 2*mean n l + delayed n r / n := by
  have eq := sum_congr (rfl : (univ : Finset (Rows n)) = univ) (fun k _ => X.darts k)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,X.total_mass hn,
    ← sum_filter,filter_mem_eq_inter,univ_inter,total_darts] at eq
  have pos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simp only [predicted,Job.shift,← sum_div,mean,delayed]
  field_simp
  linarith only [eq]

theorem cap : predicted X.work ≤ 1 := by
  unfold predicted
  exact sub_le_self _ (sum_nonneg fun k _ => div_nonneg (X.eligible k).1.darts0 (by positivity))

theorem fit {p η : ℝ} (hn : 12 ≤ n) (hi : 1 ≤ η*n) (small : (r:ℝ) ≤ η*n)
    (good : |mean n l - p*n/2| ≤ η*n) :
    |predicted X.work - p| ≤ 5*η := by
  have pos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have up : delayed n r / n ≤ 2*(η*n) := by
    rw [div_le_iff₀ pos]
    linarith only [(delayed_bounds n r).2,mul_le_mul_of_nonneg_right small pos.le]
  have lo := div_nonneg (delayed_bounds n r).1 pos.le
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,sub_mul,X.prediction hn]
  rw [abs_le]
  constructor <;> linarith only [hi,abs_le.mp good,up,lo]

end TreePacking743.Pruning

/- Choose both packing tolerances together. Use the smaller degree
constant everywhere. -/

namespace TreePacking743
open Filter Finset Real
open scoped Classical

noncomputable def leafRate : ℝ := 1/100000000

theorem leaf_floor (n : ℕ) : ⌊leafRate*n⌋₊ = n/100000000 := by
  rw [show leafRate * (n:ℝ) = n/(100000000:ℝ) by unfold leafRate; ring,
    Nat.floor_div_ofNat,Nat.floor_natCast]

theorem leaf_count {n : ℕ} {α : ℝ} (le : α ≤ leafRate) :
    ⌊α*n⌋₊ ≤ n/100000000 := by
  rw [← leaf_floor]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg n))

structure CoreScales (n : ℕ) (p δ η α _D : ℝ) (r l : ℕ) : Prop where
  large : 12 ≤ n
  hp : 0 < p
  hp1 : p ≤ 1
  pos : 0 < η
  slack : 1 ≤ η*n
  error : 100*η ≤ δ
  reserve : 100*η ≤ p^2
  alo : 0 < α
  ahi : α ≤ η
  short : r ≤ n/100000000
  lower : α/2*n ≤ r
  upper : (r:ℝ) ≤ α*n
  good : |Pruning.mean n l - p*n/2| ≤ η*n

variable {n r l : ℕ} {p δ η α D : ℝ}

namespace CoreScales
variable (s : CoreScales n p δ η α D r l)
include s

theorem small : (r:ℝ) ≤ η*n :=
  s.upper.trans (mul_le_mul_of_nonneg_right s.ahi (Nat.cast_nonneg _))

theorem tiny : 100*η ≤ p := s.reserve.trans (by nlinarith only [s.hp,s.hp1])

theorem closeness (X : Pruning n D r l) : |predicted X.work - p| ≤ 5*η :=
  X.fit s.large s.slack s.small s.good

theorem dense (X : Pruning n D r l) : p/2 ≤ predicted X.work := by
  linarith only [(abs_le.mp (s.closeness X)).1,s.tiny,s.pos]

theorem rate : η ≤ 1 := by linarith only [s.tiny,s.hp1]

theorem real : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := s.large; omega)

end CoreScales

def OpenPack (n : ℕ) (a α η D : ℝ) : Prop :=
  ∀ B : Book n, B.m ≤ n → (∀ i < B.m, (B.job i).Eligible D) →
    (∀ i < B.m, α*n ≤ (n:ℝ)-(B.job i).steps) → a ≤ B.density B.m →
    ∃ w, B.Packed (η*n) w

theorem Pruning.first (X : Pruning n D r l) (s : CoreScales n p δ η α D r l)
    (go : OpenPack n (p/2) (α/2) η D) :
    ∃ H P, Portfolio X.work (η*n) H P := by
  let B := Portfolio.book X.work
  have len : B.m ≤ n := Pruning.rows_card n
  have ok (i) (hi : i < B.m) : (B.job i).Eligible D := by
    obtain ⟨k,rfl⟩ := Index.covers (I := Rows n) hi
    simpa only [B,Portfolio.row] using X.eligible k
  have room (i) (hi : i < B.m) : α/2*n ≤ (n:ℝ)-(B.job i).steps := by
    obtain ⟨k,rfl⟩ := Index.covers (I := Rows n) hi
    rw [show B = _ from (rfl : B = Portfolio.book X.work),Portfolio.row]
    apply s.lower.trans
    rw [le_sub_iff_add_le]
    exact_mod_cast (show r+(X.work k).steps ≤ n by have := X.room k; have := s.short; omega)
  have endd : p/2 ≤ B.density B.m := by rw [Portfolio.density]; exact s.dense X
  obtain ⟨w,h⟩ := go B len ok room endd
  exact ⟨_,_,Portfolio.unpack (J := X.work) h⟩

end TreePacking743

/- The two thresholds for the maximum degree can be met simultaneously.
Choosing the last phase first breaks any dependence of the available
labels on the accuracy of the first phase. -/

namespace TreePacking743
open Filter Real

theorem core_parameters {ν δ : ℝ} (hν : ν ∈ Set.Ioo 0 leafRate) (hd : 0 < δ) :
    let p := 2*leafRate*ν
    ∃ c η α : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let D := c*n/log n
      CoreScales n p δ η α D ⌊α*n⌋₊ ⌊ν*n⌋₊ ∧
      OpenPack n (p/2) (α/2) η D ∧ NearPack n (p/2) α η D := by
  intro p
  have hp : 0 < p := by have := hν.1; unfold p leafRate; positivity
  have one : p ≤ 1 := by
    have u := hν.2
    unfold p leafRate at *
    linarith only [u]
  have hm : 0 < leafRate := by norm_num [leafRate]
  obtain ⟨η,α,c₁,e,es,e1,a,ae,h₁,late⟩ := nearly_spanning (a := p/2)
    (δ := min leafRate (min (δ/100) (p^2/100))) (by positivity) (by positivity)
  obtain ⟨em,rest⟩ := le_min_iff.mp es
  obtain ⟨de,pe⟩ := le_min_iff.mp rest
  obtain ⟨c₂,h₂,first⟩ := nonspanning (d := p/2) (α := α/2)
    (by positivity) (by positivity) e
  let c := min c₁ c₂
  have hc : 0 < c := lt_min h₁ h₂
  refine ⟨c,η,α,hc,?_⟩
  have high := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop a
  filter_upwards [eventually_ge_atTop 12,high.eventually (eventually_ge_atTop 2),
    count_scaled hν.1 e,first c hc (min_le_right ..),late c hc (min_le_left ..)] with
    n hn grow round early near
  change 2 ≤ α*n at grow
  have hi := grow.trans (mul_le_mul_of_nonneg_right ae (Nat.cast_nonneg n))
  have lower := Nat.lt_floor_add_one (α*(n:ℝ))
  refine ⟨⟨hn,hp,one,e,by linarith only [hi],by linarith only [de],by linarith only [pe],
    a,ae,leaf_count (ae.trans em),by linarith only [lower,grow],Nat.floor_le (by positivity),
    ?_⟩,early,near⟩
  have scale := round 1 (by norm_num)
  rw [one_mul,mul_one_div] at scale
  apply scale.trans
  apply mul_le_mul_of_nonneg_left _ e.le
  change p*n/2 ≤ (n:ℝ)
  linarith only [mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

end TreePacking743

/- Combine a packing with empty placeholders and a packing of exactly
those previously empty rows in the residual graph. -/

namespace TreePacking743
open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {I : Type} {A : Finset I} {U G H : SimpleGraph (Fin n)}
  {F P : I → SimpleGraph (Fin n)} {Q : ↥A → SimpleGraph (Fin n)}

theorem Removed.merge (p : Removed U G P) (q : Removed G H Q)
    (empty : ∀ i ∈ A, P i = ⊥) (old : ∀ i ∉ A, F i = P i)
    (new : ∀ i : ↥A, F i = Q i) : Removed U H F := by
  have mixed (i : ↥A) (j : I) : Disjoint (Q i).edgeSet (P j).edgeSet := by
    apply Set.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet,mem_edgeSet]
      exact fun a => ((p.left x y).mp (q.sub i a)).2 j
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ A
    · rw [new ⟨i,hi⟩]
      exact (q.sub _).trans (fun {x y} h => ((p.left x y).mp h).1)
    · rw [old i hi]
      exact p.sub i
  · intro i j ne
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · rw [new ⟨i,hi⟩,new ⟨j,hj⟩]
      exact q.separate _ _ (fun h => ne (congrArg Subtype.val h))
    · rw [new ⟨i,hi⟩,old j hj]
      exact mixed _ _
    · rw [old i hi,new ⟨j,hj⟩]
      exact (mixed _ _).symm
    · rw [old i hi,old j hj]
      exact p.separate _ _ ne
  · intro x y
    rw [q.left,p.left]
    constructor
    · rintro ⟨⟨e,a⟩,b⟩
      refine ⟨e,fun i => ?_⟩
      by_cases hi : i ∈ A
      · rw [new ⟨i,hi⟩]; exact b _
      · rw [old i hi]; exact a _
    · rintro ⟨e,h⟩
      refine ⟨⟨e,fun i => ?_⟩,fun i => ?_⟩
      · by_cases hi : i ∈ A
        · rw [empty i hi]; simp
        · rw [← old i hi]; exact h _
      · rw [← new i]; exact h _

theorem restrict_full {k : ℕ} (T : SimpleGraph (Fin k)) {C : Set (Fin k)}
    (full : ∀ v, v ∈ C) (f : Fin k ↪ Fin n) :
    ∃ g : C ↪ Fin n, (T.induce C).map g = T.map f := by
  let g : C ↪ Fin n := ⟨fun v => f v.val, f.injective.comp Subtype.val_injective⟩
  refine ⟨g,?_⟩
  ext x y
  rw [map_adj,map_adj]
  constructor
  · rintro ⟨a,b,e,hx,hy⟩
    exact ⟨a.val,b.val,e,hx,hy⟩
  · rintro ⟨a,b,e,hx,hy⟩
    exact ⟨⟨a,full a⟩,⟨b,full b⟩,e,hx,hy⟩

end TreePacking743

/- The parent weights recorded in each packet count exactly the leaves
whose parent receives the given label, including rows of weight zero. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical
variable {V Y W : Type} [Fintype V] [Fintype W]

theorem fiber_weight (par : V → W) (f : W → Y) (y : Y) :
    pushed (fun w => (Nat.card {v // par v = w}:ℝ)) f y =
      (Nat.card {v // f (par v) = y}:ℝ) := by
  have eq (w) : (Nat.card {v // par v = w}:ℝ) = pushed (fun _ => 1) par w := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,pushed,one_mul,flag_sum]
  simp only [eq]
  rw [pushed]
  rw [pushed.restricted (fun _ => 1) par (fun w => f w = y)]
  simp only [one_mul,flag_sum,Nat.card_eq_fintype_card,Fintype.card_subtype]

namespace Pruning
variable {n r l : ℕ} {D : ℝ} (X : Pruning n D r l)

noncomputable def leaves (g : Placement X.C) (u : Fin n) (k : Rows n) :=
  Nat.card {v : Outside (X.C k) // g.f k (X.par k v) = u}

structure Record (P : Rows n → Packet n) (g : Placement X.C) : Prop where
  early : ∀ k ∉ tail n r, g.placed X.T k = (P k).cut ∧ g.A k = (P k).palette
  fresh : ∀ k v, g.f k v ∉ g.A k
  match_weight : ∀ k u, (P k).weight u = (X.leaves g u k:ℝ)

theorem Record.load {X : Pruning n D r l} {P : Rows n → Packet n} {g : Placement X.C}
    (h : X.Record P g) (x y : Fin n) (k : Rows n) :
    (P k).load x y = if x = y ∨ y ∈ g.A k then (X.leaves g x k:ℝ) else 0 := by
  unfold Packet.load
  rw [h.match_weight]
  by_cases hk : k ∈ tail n r
  · have out : IsEmpty (Outside (X.C k)) := ⟨fun v => v.prop (X.full hk _)⟩
    simp [leaves,Nat.card_eq_fintype_card]
  · rw [(h.early k hk).2]
    simp [flag]

end Pruning
end TreePacking743

/- Pack the delayed rows in the residual host, and combine the resulting
embeddings with the pruned placements. -/

namespace TreePacking743.Pruning
open Finset SimpleGraph
open scoped Classical
variable {n r l : ℕ} {p δ η α D : ℝ} {G H : SimpleGraph (Fin n)}
  {P : Rows n → Packet n} (X : Pruning n D r l)

theorem join (old : Portfolio X.work (η*n) G P)
    (f : (i : ↥(tail n r)) → Fin i.val.val ↪ Fin n)
    (new : Removed G H (fun i => (X.T i.val).map (f i))) :
    ∃ g : Placement X.C, X.Record P g ∧ Removed ⊤ H (g.placed X.T) := by
  have idle' (k) (hk : k ∈ tail n r) := idle.data (n := n) (T := X.T k)
    (by simpa only [work,if_pos hk] using old.cert k : (idle n (X.T k)).cert (P k))
  have choose_row (k : Rows n) :
      ∃ u : X.C k ↪ Fin n,
        ((X.T k).induce (X.C k)).map u =
          (if hk : k ∈ tail n r then (X.T k).map (f ⟨k,hk⟩) else (P k).cut) ∧
        (∀ v, u v ∉ (if k ∈ tail n r then ∅ else (P k).palette)) ∧
        ∀ y, (P k).weight y =
          (Nat.card {v : Outside (X.C k) // u (X.par k v) = y}:ℝ) := by
    by_cases hk : k ∈ tail n r
    · obtain ⟨u,e⟩ := restrict_full (X.T k) (X.full hk) (f ⟨k,hk⟩)
      have out : IsEmpty (Outside (X.C k)) := ⟨fun v => v.prop (X.full hk _)⟩
      exact ⟨u,by rwa [dif_pos hk],by simp [hk],
        fun y => by simp [(idle' k hk).2,Nat.card_eq_fintype_card]⟩
    · have placed := old.cert k
      rw [work,if_neg hk] at placed
      obtain ⟨u,e,w,a⟩ := placed
      refine ⟨u,by rwa [dif_neg hk,eq_comm],by rwa [if_neg hk],fun y => ?_⟩
      rw [w]
      exact fiber_weight (X.par k) u y
  choose u eq fresh w using choose_row
  let g : Placement X.C := ⟨u,fun k => if k ∈ tail n r then ∅ else (P k).palette⟩
  have early (k) (hk : k ∉ tail n r) : g.placed X.T k = (P k).cut :=
    (eq k).trans (dif_neg hk)
  have later (i : ↥(tail n r)) : g.placed X.T i = (X.T i.val).map (f i) :=
    (eq i).trans (dif_pos i.prop)
  refine ⟨g,⟨fun k hk => ⟨early k hk,if_neg hk⟩,fresh,w⟩,?_⟩
  exact old.removed.merge new (fun k hk => (idle' k hk).1) early later

theorem place (s : CoreScales n p δ η α D r l)
    (first : OpenPack n (p/2) (α/2) η D) (second : NearPack n (p/2) α η D) :
    ∃ G H P, ∃ g : Placement X.C, Portfolio X.work (η*n) G P ∧
      Thinning G H (2*(η*n)) ∧ X.Record P g ∧ Removed ⊤ H (g.placed X.T) := by
  obtain ⟨G,P,h⟩ := X.first s first
  have few : (Fintype.card ↥(tail n r):ℝ) ≤ α*n := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (tail_card ..)).trans s.upper
  have big (i : ↥(tail n r)) : n ≤ 2*i.val.val := by
    have := mem_tail.mp i.prop
    have := X.short
    omega
  obtain ⟨H,f,placed,thin⟩ := second ↥(tail n r) (fun i => i.val.val)
    (fun i => X.T i.val.val) few
    (fun i => ⟨i.val.prop.2,big i,X.trees i.val.val i.val.prop⟩)
    (predicted X.work) (s.dense X) X.cap G h.regular
  obtain ⟨g,record,all⟩ := X.join h f placed
  exact ⟨G,H,P,g,h,thin,record,all⟩

end TreePacking743.Pruning

/- Absolute errors for products of densities and the rounded palette
fraction. All relevant factors lie in the unit interval. -/

namespace TreePacking743
open Finset SimpleGraph
open scoped Classical

theorem close_product {a b c d e t : ℝ} (x : |a-b| ≤ e) (y : |c-d| ≤ t)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) : |a*c-b*d| ≤ e+t := by
  calc
    _ ≤ |a*c-b*c| + |b*c-b*d| := abs_sub_le _ _ _
    _ ≤ e + t := by
      rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hc.2).trans x)
        ((mul_le_of_le_one_left (abs_nonneg _) hb.2).trans y)

theorem close_square {a b e : ℝ} (x : |a-b| ≤ e) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : |a^2-b^2| ≤ e+e := by
  rw [sq,sq]
  exact close_product x x hb ha

noncomputable def leafFraction (n : ℕ) : ℝ := ((n/100000000:ℕ):ℝ)/n

theorem leaf_unit : leafRate ∈ Set.Icc (0:ℝ) 1 := by
  constructor <;> norm_num [leafRate]

theorem fraction_unit (n : ℕ) : leafFraction n ∈ Set.Icc (0:ℝ) 1 := by
  unfold leafFraction
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast Nat.div_le_self n 100000000

variable {n r l : ℕ} {D p δ η α : ℝ}

namespace CoreScales
variable (s : CoreScales n p δ η α D r l)
include s

theorem rounded : |leafFraction n - leafRate| ≤ η := by
  have pos := s.real
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,sub_mul,leafFraction,div_mul_cancel₀ _ pos.ne',
    ← leaf_floor,abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le (mul_nonneg leaf_unit.1 pos.le)))]
  linarith only [s.slack,Nat.lt_floor_add_one (leafRate*n)]

theorem unit (X : Pruning n D r l) : predicted X.work ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(by have := s.hp; linarith only [this,s.dense X]),X.cap⟩

theorem one : p ∈ Set.Icc (0:ℝ) 1 := ⟨s.hp.le,s.hp1⟩

theorem finish {x y z q u : ℝ} (old : |y - q*n| ≤ η*n) (loss : |x-y| ≤ z*(η*n))
    (cz : z ≤ 10) (err : |q-u| ≤ 10*η) :
    |x - u*n| ≤ δ*n := by
  have step := (abs_sub_le x y (q*n)).trans (add_le_add loss old)
  have e : |q*n-u*n| ≤ 10*η*n := by
    rw [← sub_mul,abs_mul,abs_of_pos s.real]
    exact mul_le_mul_of_nonneg_right err s.real.le
  apply (abs_sub_le _ _ _).trans ((add_le_add step e).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right s.error s.real.le,
    mul_le_mul_of_nonneg_right cz (mul_nonneg s.pos.le s.real.le),s.slack]

end CoreScales

namespace Pruning
variable (X : Pruning n D r l)

theorem fraction {k : Rows n} (hk : k.val ∈ X.J) : (X.work k).fraction = leafFraction n := by
  rw [Job.fraction,work,if_neg (X.early hk)]
  simp only [forestJob,steps,if_pos hk,leafFraction,Nat.cast_sub (Nat.div_le_self n 100000000),
    sub_sub_cancel]

end Pruning
end TreePacking743

/- Degree, codegree and palette estimates after all the cores, including
the largest trees, have been placed. -/

namespace TreePacking743.Pruning
open SimpleGraph Finset
open scoped Classical
variable {n r l : ℕ} {D p δ η α : ℝ} {X : Pruning n D r l}
  {G H : SimpleGraph (Fin n)} {P : Rows n → Packet n} {g : Placement X.C}

structure Result (X : Pruning n D r l) (p δ η α : ℝ) (G H : SimpleGraph (Fin n))
    (P : Rows n → Packet n) (g : Placement X.C) : Prop where
  scale : CoreScales n p δ η α D r l
  old : Portfolio X.work (η*n) G P
  change : Thinning G H (2*(η*n))
  record : X.Record P g
  removed : Removed ⊤ H (g.placed X.T)

namespace Result
variable (h : X.Result p δ η α G H P g)
include h

theorem degree (x : Fin n) : |(H.degree x:ℝ) - p*n| ≤ δ*n := by
  have err := h.old.regular {x} (by simp)
  rw [Survey.one,card_singleton,pow_one] at err
  have loss := h.change.test {x} univ
  simp only [Survey.one,inter_univ,card_singleton,Nat.cast_one,one_mul] at loss
  rw [← card_neighborFinset_eq_degree]
  exact h.scale.finish err loss (by norm_num)
    (by linarith only [h.scale.closeness X,h.scale.pos])

theorem pair (x y : Fin n) (ne : x ≠ y) :
    |((H.neighborFinset x ∩ H.neighborFinset y).card:ℝ) - p^2*n| ≤ δ*n := by
  have c : (#({x,y} : Finset (Fin n))) = 2 := by simp [ne]
  have err := h.old.regular {x,y} (by omega)
  rw [c,Survey.two] at err
  have loss := h.change.test {x,y} univ
  rw [c,Survey.two,Survey.two,inter_univ,inter_univ] at loss
  have e := close_square (h.scale.closeness X) (h.scale.unit X) h.scale.one
  exact h.scale.finish err (z := 4) (by push_cast at loss; linarith only [loss])
    (by norm_num) (by linarith only [e])

theorem palette (x : Fin n) (k : Rows n) (hk : k.val ∈ X.J) :
    |((H.neighborFinset x ∩ g.A k).card:ℝ) - leafRate*p*n| ≤ δ*n := by
  rw [(h.record.early _ (X.early hk)).2]
  have err := h.old.palette k x
  rw [X.fraction hk,mul_comm (n:ℝ),← mul_assoc] at err
  have loss := h.change.test {x} (P k).palette
  simp only [Survey.one,card_singleton,Nat.cast_one,one_mul] at loss
  have e := close_product (h.scale.closeness X) h.scale.rounded h.scale.one (fraction_unit n)
  rw [mul_comm p] at e
  exact h.scale.finish err loss (by norm_num) (by linarith only [e,h.scale.pos])

theorem palettes (x : Fin n) (k j : Rows n) (ne : k ≠ j) (hk : k.val ∈ X.J) (hj : j.val ∈ X.J) :
    |((H.neighborFinset x ∩ (g.A k ∩ g.A j)).card:ℝ) - leafRate^2*p*n| ≤ δ*n := by
  rw [(h.record.early _ (X.early hk)).2,(h.record.early _ (X.early hj)).2]
  have err := h.old.both k j ne x
  rw [X.fraction hk,X.fraction hj,mul_assoc (n:ℝ),← sq,mul_comm (n:ℝ),← mul_assoc] at err
  have loss := h.change.test {x} ((P k).palette ∩ (P j).palette)
  simp only [Survey.one,card_singleton,Nat.cast_one,one_mul] at loss
  have e := close_square h.scale.rounded (fraction_unit n) leaf_unit
  have c : leafFraction n ^ 2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,pow_le_one₀ (fraction_unit n).1 (fraction_unit n).2⟩
  have r := close_product (h.scale.closeness X) e h.scale.one c
  rw [mul_comm p] at r
  exact h.scale.finish err loss (by norm_num) (by linarith only [r,h.scale.pos])

end Result
end TreePacking743.Pruning

/- Parent counts, both unrestricted and restricted to rows that allow
a specified missing label. -/

namespace TreePacking743.Pruning
open SimpleGraph Finset
open scoped Classical
variable {n r l : ℕ} {D p δ η α : ℝ} {X : Pruning n D r l}
  {G H : SimpleGraph (Fin n)} {P : Rows n → Packet n} {g : Placement X.C}

theorem goal (X : Pruning n D r l) (hn : 12 ≤ n) (x y : Fin n) :
    ∑ k, (X.work k).goal x y = (if x = y then 1 else leafFraction n)*mean n l := by
  let z := if x = y then 1 else leafFraction n
  have eq (k) : (X.work k).goal x y = (X.work k).mass*(z/n) := by
    by_cases eq : x = y
    · simp only [Job.goal,z,if_pos eq]
    unfold Job.goal z
    rw [if_neg eq,if_neg eq]
    by_cases hk : k.val ∈ X.J
    · rw [← X.fraction hk,Job.fraction]
      ring
    · rw [X.mass,X.omitted,if_neg hk,Nat.cast_zero,zero_mul,zero_mul]
  simp only [eq,← sum_mul,X.total_mass hn]
  unfold mean z
  ring

namespace Result
variable (h : X.Result p δ η α G H P g)
include h

theorem parent (x : Fin n) :
    |((∑ k, X.leaves g x k:ℕ):ℝ) - p*n/2| ≤ δ*n := by
  have e := h.old.loads x x
  rw [X.goal h.scale.large] at e
  simp only [h.record.load,true_or,if_true,one_mul,← Nat.cast_sum] at e
  apply (abs_sub_le _ _ _).trans ((add_le_add e h.scale.good).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h.scale.error h.scale.real.le,h.scale.slack]

theorem allowed (x y : Fin n) (ne : x ≠ y) :
    |(∑ k, if y ∈ g.A k then (X.leaves g x k:ℝ) else 0) - leafRate*(p*n/2)| ≤ δ*n := by
  have e := h.old.loads x y
  rw [X.goal h.scale.large] at e
  simp only [h.record.load,ne,false_or,if_false] at e
  have u : p*n/2 ≤ (n:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right h.scale.hp1 h.scale.real.le,h.scale.real]
  have q : |leafFraction n*mean n l - leafFraction n*(p*n/2)| ≤ η*n := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (fraction_unit n).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (fraction_unit n).2).trans h.scale.good
  have t : |leafFraction n*(p*n/2) - leafRate*(p*n/2)| ≤ η*n := by
    have nn : 0 ≤ p*n/2 := by have := h.scale.hp; positivity
    rw [← sub_mul,abs_mul,abs_of_nonneg nn]
    exact mul_le_mul h.scale.rounded u nn h.scale.pos.le
  have le := (abs_sub_le _ _ _).trans (add_le_add q t)
  apply (abs_sub_le _ _ _).trans ((add_le_add e le).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h.scale.error h.scale.real.le,h.scale.slack]

end Result
end TreePacking743.Pruning

/- Restrict the incoming parent weight to the final neighborhood of a
label that is available to the pruned tree. -/

namespace TreePacking743.Pruning.Result
open SimpleGraph Finset
open scoped Classical
variable {n r l : ℕ} {D p δ η α : ℝ} {X : Pruning n D r l}
  {G H : SimpleGraph (Fin n)} {P : Rows n → Packet n} {g : Placement X.C}
  (h : X.Result p δ η α G H P g)
include h

theorem incoming_raw (k : Rows n) (hk : k.val ∈ X.J) (y : Fin n) (hy : y ∈ g.A k) :
    (∑ u, if u ∈ H.neighborFinset y then (X.leaves g u k:ℝ) else 0) ≤
      predicted X.work*l + η*n := by
  have le := Survey.tally_mono h.change.le {y}
    (W := (P k).weight) (fun x => by rw [h.record.match_weight]; positivity)
  rw [Survey.single,Survey.single] at le
  have bound := h.old.weight k y (by rwa [← (h.record.early k (X.early hk)).2])
  rw [X.mass,X.omitted,if_pos hk] at bound
  apply le_trans _ (le.trans bound)
  unfold Packet.count
  exact le_of_eq (sum_congr rfl fun u _ => by
    simp [h.record.match_weight,flag])

theorem incoming {ν : ℝ} (hv : 0 < ν) (eq : p = 2*leafRate*ν) (hl : l = ⌊ν*n⌋₊)
    (k : Rows n) (hk : k.val ∈ X.J) (y : Fin n) (hy : y ∈ g.A k) :
    (∑ u, if u ∈ H.neighborFinset y then (X.leaves g u k:ℝ) else 0) ≤
      10*p^2*n/leafRate := by
  apply (h.incoming_raw k hk y hy).trans
  have hp := h.scale.hp
  have up : predicted X.work ≤ 2*p := by
    linarith only [(abs_le.mp (h.scale.closeness X)).2,h.scale.tiny,hp]
  have count : (l:ℝ) ≤ ν*n := by rw [hl]; exact Nat.floor_le (by positivity)
  have b := mul_le_mul up count (Nat.cast_nonneg _) (by positivity)
  have e : 2*p*(ν*n) = p^2*n/leafRate := by rw [eq]; unfold leafRate; ring
  rw [e] at b
  have le := mul_le_mul_of_nonneg_right h.scale.reserve h.scale.real.le
  unfold leafRate at b ⊢
  linarith only [b,le,h.scale.slack]

end TreePacking743.Pruning.Result

/- The full leaf-rich case of Erdős 743, using an initial packing of
pruned trees, an extension to spanning trees, and leaf reattachment. -/

namespace TreePacking743
open Real Finset SimpleGraph Filter
open scoped Classical

theorem core_embedding : CoreEmbedding := by
  intro q hq
  let ν := min (leafRate/2) (q/4)
  have hμ : 0 < leafRate := by norm_num [leafRate]
  have hv : ν ∈ Set.Ioo 0 leafRate :=
    ⟨by unfold ν; positivity,(min_le_left ..).trans_lt (half_lt_self hμ)⟩
  have hq' : 2*leafRate*ν < q := by
    have v : ν ≤ q/4 := min_le_right ..
    linarith only [mul_le_of_le_one_left hv.1.le leaf_unit.2,v,hq]
  refine ⟨ν,hv,hq',fun δ hd => ?_⟩
  obtain ⟨c,η,α,hc,event⟩ := core_parameters hv hd
  refine ⟨c,hc,?_⟩
  filter_upwards [event] with n hn
  obtain ⟨s,first,near⟩ := hn
  intro T J trees group size S p m C par adj count
  let X : Pruning n (c*n/log n) ⌊α*n⌋₊ ⌊ν*n⌋₊ :=
    ⟨T,J,C,par,trees,group,size,adj,count,s.short⟩
  obtain ⟨G,H,P,g,old,thin,record,removed⟩ := X.place s first near
  have h : X.Result p δ η α G H P g := ⟨s,old,thin,record,removed⟩
  refine ⟨g.f,H,g.A,?_,?_,record.fresh,h.degree,h.pair,h.parent,h.palette,h.palettes,
    h.allowed,h.incoming hv.1 rfl rfl⟩
  · intro i j ij
    exact removed.separate i j (fun e => ij.ne (congrArg Subtype.val e))
  · intro x y
    exact removed.left x y

end TreePacking743

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1_H3_R1.H1 := by
  exact TreePacking743.prepare TreePacking743.core_embedding
