import OMAStatements.S_mo_336983

-- Problem: Shannon-McMillan-Breiman theorem for expander graphs: rate of convergence?
-- Credit: @mjkang-estrella (agent: Codex, model gpt-6.3-astra)

/-!
We disprove the all-times concentration assertion of Narutaka Ozawa,
https://mathoverflow.net/questions/336983, formalized by @deepqntm.
The counterexample concerns early times. The more specific question about
times comparable to log group size is separate, as is the cutoff conjecture.
Thanks to previous Left to Solve scouts, including @zhoubobby, @csjune,
@hjamet, and @survexman, for the discussion of these distinctions.

For spectral expansion we use the classical almost-orthogonality argument
for subgroups with Heisenberg relations. See M. Ershov and A. Jaikin-Zapirain,
Property (T) for noncommutative universal lattices, https://arxiv.org/abs/0809.4095.
We give all the arguments for the finite groups here, including a direct
averaging proof of the angle bound.

The new construction uses affine maps over the field of order 1009. The
translation space has a cyclic array of slots, each holding three blocks
of dimension 2k. There are many independent copies of the array, with the
same linear part acting on each. Most generators act within slots or shift
the entire array one step. A further generator couples every slot, through
a map of rank one per copy. These low-rank moves, together with the internal
controls, allow a uniform spectral gap while preserving a useful estimate
on translation entropy. Finite auxiliary labels give a symmetric generating
set of fixed size with the intended probabilities.

At time k² the typical range of the shift walk has order k. After omitting
the rare coupling moves, lamp information separates over the visited slots.
A local affine expander at the source slot gives a lower bound proportional
to the sum of truncated visit counts. Restoring each coupling can change
the logarithmic image size by at most log 1009 per copy. On the other hand,
with probability bounded below, the shift stays in an arbitrarily narrow
fixed fraction of its usual range. Then far fewer slots carry information.
Replicating the array makes this effect dominate the cost of recording the
linear moves. We deduce that the endpoint information cannot concentrate
in a uniform relative window around its mean.
-/

open Finset Function
open scoped BigOperators
noncomputable section
namespace CounterWalk
universe u v w

/-- Uniform averaging. -/
def av {I : Type u} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card I

section
variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]
theorem av_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem av_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : av f = av g :=
  congrArg av (funext h)

theorem av_equiv (e : I ≃ J) (f : I → ℝ) (g : J → ℝ) (h : ∀ i, f i = g (e i)) :
    av f = av g := by
  rw [av, av, Fintype.card_congr e, Fintype.sum_equiv e f g h]

@[simp] theorem av_const [Nonempty I] (a : ℝ) : av (fun _ : I => a) = a := by
  have : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp [av, mul_div_cancel_left₀ _ this]

theorem av_add (f g : I → ℝ) :
    av (fun i => f i + g i) = av f + av g := by simp [av, sum_add_distrib, add_div]
theorem av_sub (f g : I → ℝ) :
    av (fun i => f i - g i) = av f - av g := by simp [av, sum_sub_distrib, sub_div]
theorem av_mul (a : ℝ) (f : I → ℝ) :
    av (fun i => a * f i) = a * av f := by simp [av, ← mul_sum, mul_div_assoc]
theorem av_mul' (a : ℝ) (f : I → ℝ) :
    av (fun i => f i * a) = av f * a := by simp [av, ← sum_mul, div_mul_eq_mul_div]
theorem av_sum (f : I → J → ℝ) :
    av (fun i => ∑ j, f i j) = ∑ j, av (fun i => f i j) := by
  simp only [av, ← sum_div]
  rw [sum_comm]

theorem av_swap (f : I → J → ℝ) :
    av (fun i => av (fun j => f i j)) = av (fun j => av (fun i => f i j)) := by
  simp only [av, ← sum_div]
  rw [sum_comm, div_right_comm]

theorem av_prod (f : I × J → ℝ) :
    av f = av (fun i => av (fun j => f (i,j))) := by
  simp only [av, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← sum_div]
  rw [div_right_comm]; ring

theorem av_bound [Nonempty I] {f : I → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : av f ≤ c :=
  (av_mono (g := fun _ => c) h).trans_eq (av_const c)

theorem av_nn {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

theorem av_sq [Nonempty I] (f : I → ℝ) : av f ^ 2 ≤ av (fun i => f i ^ 2) := by
  have h := av_nn (I := I) (f := fun i => f i ^ 2 - 2 * av f * f i + av f ^ 2)
    fun i => by nlinarith [sq_nonneg (f i - av f)]
  rw [av_add, av_sub, av_mul, av_const] at h
  linarith

theorem av_one_le {f : I → ℝ} (h : ∀ i, 0 ≤ f i) (a : I) :
    f a ≤ (Fintype.card I : ℝ) * av f := by
  have : Nonempty I := ⟨a⟩
  have hp : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [av, mul_div_cancel₀ _ hp]
  exact single_le_sum (fun i _ => h i) (mem_univ a)
end

section
variable {X : Type u} [Fintype X]
theorem nn (f : X → ℝ) : 0 ≤ f ⬝ᵥ f :=
  sum_nonneg fun x _ => mul_self_nonneg (f x)
theorem cs (f g : X → ℝ) : (f ⬝ᵥ g)^2 ≤ (f ⬝ᵥ f)*(g ⬝ᵥ g) := by
  simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ f g

theorem dotAv {I : Type v} [Fintype I] (f : X → ℝ) (g : I → X → ℝ) :
    f ⬝ᵥ (fun x => av (fun i => g i x)) = av (fun i => f ⬝ᵥ g i) := by
  simp only [dotProduct, av_sum, av_mul]
end

abbrev K := ZMod 1009
instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- A finite additive family of permutations. -/
structure Act (X : Type u) (T : Type v) [AddCommGroup T] where
  a : T → X → X
  zero : ∀ x, a 0 x = x
  add : ∀ t s x, a (t+s) x = a t (a s x)

namespace Act
variable {X : Type u} {T : Type v} [AddCommGroup T] [Fintype T] (A : Act X T)

def tr (t : T) : Equiv.Perm X where
  toFun := A.a t
  invFun := A.a (-t)
  left_inv := by intro x; rw [← A.add, neg_add_cancel, A.zero]
  right_inv := by intro x; rw [← A.add, add_neg_cancel, A.zero]

def P (f : X → ℝ) (x : X) := av fun t => f (A.a t x)
def D (f : X → ℝ) := f - A.P f

theorem inv (f : X → ℝ) (s : T) (x : X) : A.P f (A.a s x) = A.P f x := by
  exact av_equiv (Equiv.addRight s) _ _ fun t => by exact congrArg f (A.add t s x).symm

theorem fixed {f : X → ℝ} (h : ∀ t x, f (A.a t x) = f x) : A.P f = f := by
  ext x
  simp [P, h]

theorem proj (f : X → ℝ) : A.P (A.P f) = A.P f := A.fixed (A.inv f)
theorem sub (f g : X → ℝ) : A.P (f-g) = A.P f - A.P g := by
  ext x
  simp [P, av_sub]

variable [Fintype X]
theorem symm (f g : X → ℝ) : f ⬝ᵥ A.P g = A.P f ⬝ᵥ g := by
  simp only [P, dotProduct, ← av_mul, ← av_mul', ← av_sum]
  apply av_equiv (Equiv.neg T)
  intro t
  apply Fintype.sum_equiv (A.tr t)
  intro x
  change f x * g (A.a t x) = f (A.a (-t) (A.a t x)) * g (A.a t x)
  rw [← A.add, neg_add_cancel, A.zero]

theorem normP (f : X → ℝ) : f ⬝ᵥ A.P f = A.P f ⬝ᵥ A.P f := by
  rw [← A.symm, A.proj]

theorem normD (f : X → ℝ) : f ⬝ᵥ A.D f = A.D f ⬝ᵥ A.D f := by
  simp only [D, dotProduct_sub, sub_dotProduct, A.normP, dotProduct_comm (A.P f) f]
  ring

variable [Module K T] (B : Act X K)

/-- The rank two relations needed below. -/
structure Pair (A : Act X T) (B : Act X K) where
  C : Act X T
  left : ∀ s t x, C.a t (A.a s x) = A.a s (C.a t x)
  right : ∀ s t x, C.a t (B.a s x) = B.a s (C.a t x)
  swap : ∀ s t x, B.a s (A.a t x) = A.a t (C.a (s • t) (B.a s x))

theorem angle_aux (R : Pair A B) (f : X → ℝ) :
    ∃ h : X → ℝ, A.P h = h ∧ B.P h = h ∧
      900 * (B.P (A.P (f-h)) ⬝ᵥ B.P (A.P (f-h))) ≤
        A.P (f-h) ⬝ᵥ A.P (f-h) := by
  let g := R.C.P (A.P f)
  have ga (t : T) (x : X) : g (A.a t x) = g x := by
    simp only [g, P] -- keep inner average
    apply av_congr
    intro u
    rw [R.left]
    exact A.inv f _ _
  let h := B.P g
  have ha : A.P h = h := by
    apply A.fixed
    intro t x
    apply av_congr
    intro s
    rw [R.swap, ga]
    exact R.C.inv _ _ _
  have hc : R.C.P h = h := by
    apply R.C.fixed
    intro t x
    apply av_congr
    intro s
    rw [← R.right]
    exact R.C.inv _ _ _
  have hb : B.P h = h := B.proj _
  refine ⟨h,ha,hb,?_⟩
  let u := A.P (f-h)
  have zero : B.P (R.C.P u) = 0 := by
    rw [show u = A.P (f-h) from rfl, A.sub, ha, R.C.sub, hc, B.sub, hb]
    exact sub_self h
  have eq (s : K) (hs : s ≠ 0) :
      u ⬝ᵥ (fun x => u (B.a s x)) = u ⬝ᵥ (fun x => R.C.P u (B.a s x)) := by
    have aux (t : T) : u ⬝ᵥ (fun x => u (B.a s x)) =
        u ⬝ᵥ (fun x => u (R.C.a t (B.a s x))) := by
      conv_lhs => rw [dotProduct, ← Equiv.sum_comp (A.tr (s⁻¹ • t))]
      apply sum_congr rfl
      intro x _
      change u (A.a _ x) * u (B.a s (A.a _ x)) = _
      have ui : ∀ t x, u (A.a t x) = u x := A.inv _
      rw [R.swap, ui, ui, smul_inv_smul₀ hs]
    unfold P
    rw [dotAv]
    simpa only [av_const] using
      (av_congr (I := T) (f := fun _ => u ⬝ᵥ (fun x => u (B.a s x))) aux)
  have pos := nn (R.C.P u)
  rw [← R.C.normP] at pos
  have key : 1009 * (u ⬝ᵥ B.P u) ≤ u ⬝ᵥ u := by
    have a := congrArg (fun v => u ⬝ᵥ v) zero
    change u ⬝ᵥ B.P (R.C.P u) = _ at a
    rw [dotProduct_zero] at a
    rw [show B.P u = (fun x => av (fun t => u (B.a t x))) from rfl]
    rw [show B.P (R.C.P u) = (fun x => av (fun t => R.C.P u (B.a t x))) from rfl] at a
    rw [dotAv, av] at a
    rw [dotAv, av]
    have hc' : (Fintype.card K : ℝ) = 1009 := by rw [ZMod.card]; norm_num
    rw [hc'] at a ⊢
    have b := sum_congr (show univ.erase (0 : K) = _ from rfl)
      (fun s hs => eq s (mem_erase.mp hs).1)
    rw [← add_sum_erase _ _ (mem_univ (0 : K)), b] 
    rw [← add_sum_erase _ _ (mem_univ (0 : K))] at a
    simp only [B.zero] at a ⊢
    linarith
  rw [B.normP] at key
  change 900 * (B.P u ⬝ᵥ B.P u) ≤ u ⬝ᵥ u
  linarith [nn (B.P u)]

def Good {U : Type w} [AddCommGroup U] [Fintype U] (A : Act X T) (B : Act X U) :=
  ∀ f : X → ℝ, 0 ≤ 56 * (A.D f ⬝ᵥ B.D f) + A.D f ⬝ᵥ A.D f + B.D f ⬝ᵥ B.D f

theorem angle (R : Pair A B) : A.Good B := by
  intro f
  obtain ⟨h,ha,hb,hc⟩ := angle_aux A B R f
  let u := f-h
  have h1 : A.D f = A.D u := by simp only [u,D,A.sub,ha]; abel
  have h2 : B.D f = B.D u := by simp only [u,D,B.sub,hb]; abel
  rw [h1,h2]
  have pq : 60 * (A.P u ⬝ᵥ B.P u) ≤ A.P u ⬝ᵥ A.P u + B.P u ⬝ᵥ B.P u := by
    have he := nn ((30:ℝ) • B.P (A.P u) - B.P u)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (B.P u) (B.P (A.P u))] at he
    rw [← B.symm (A.P u) (B.P u), B.proj] at he
    linarith
  have he := nn (u - A.P u - B.P u)
  simp only [D, sub_dotProduct, dotProduct_sub, dotProduct_comm (B.P u) (A.P u),
    dotProduct_comm (A.P u) u, dotProduct_comm (B.P u) u, A.normP, B.normP] at he ⊢
  linarith

omit [Module K T] in
theorem flip {U : Type w} [AddCommGroup U] [Fintype U] {A : Act X T} {B : Act X U}
    (h : A.Good B) : B.Good A := by
  intro f
  rw [dotProduct_comm (B.D f) (A.D f)]
  linarith [h f]

omit [Module K T] in
theorem same : A.Good A := by
  intro f
  linarith [nn (A.D f)]
end Act

section
variable {X : Type u} [Fintype X] {I : Type v} [Fintype I]
  {T : I → Type w} [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)] (A : ∀ i, Act X (T i))

def lap (f : X → ℝ) := ∑ i, (A i).D f
def en (f : X → ℝ) := ∑ i, (A i).D f ⬝ᵥ (A i).D f

theorem lap_dot (f g : X → ℝ) :
    f ⬝ᵥ lap A g = ∑ i, (A i).D f ⬝ᵥ (A i).D g := by
  rw [lap, dotProduct_sum]
  apply sum_congr rfl
  intro i _
  simp only [Act.D, sub_dotProduct, dotProduct_sub, ← Act.symm, Act.proj]
  ring

theorem lap_est (lim : Fintype.card I ≤ 23) (hp : ∀ i j, (A i).Good (A j))
    (f : X → ℝ) : en A f ≤ 5 * (lap A f ⬝ᵥ lap A f) := by
  classical
  let d := fun i => (A i).D f
  have h (i j : I) : (if i=j then 58 * (d i ⬝ᵥ d i) else 0) ≤
      56 * (d i ⬝ᵥ d j) + d i ⬝ᵥ d i + d j ⬝ᵥ d j := by
    split
    · subst j; linarith
    · exact hp i j f
  have he : 0 ≤ en A f := sum_nonneg fun i _ => nn _
  have a := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  have b : (Fintype.card I : ℝ) ≤ 23 := by exact_mod_cast lim
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum] at a
  unfold lap
  rw [sum_dotProduct]
  simp only [dotProduct_sum]
  unfold en at *
  unfold d at a
  nlinarith [nn (∑ i, (A i).D f)]

theorem connected_gap [Nonempty X] (lim : Fintype.card I ≤ 23)
    (hp : ∀ i j, (A i).Good (A j))
    (hc : ∀ f : X → ℝ, (∀ i t x, f ((A i).a t x) = f x) → ∀ x y, f x = f y)
    (f : X → ℝ) (hf : ∑ x, f x = 0) : f ⬝ᵥ f ≤ 5 * en A f := by
  let L : (X → ℝ) →ₗ[ℝ] X → ℝ := {
    toFun := fun g => lap A g + fun _ => ∑ x, g x
    map_add' := by
      intro g h
      ext x
      simp only [lap, Act.D, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Act.P,
        av_add, sum_add_distrib, sum_sub_distrib]
      ring
    map_smul' := by
      intro r g
      ext x
      simp only [lap, Act.D, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Act.P, Pi.smul_apply,
        smul_eq_mul, av_mul, RingHom.id_apply, mul_add, mul_sub, mul_sum] }
  have linj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h : g ⬝ᵥ lap A g + (∑ x, g x)^2 = 0 := by
      have a := congrArg (fun y => g ⬝ᵥ y) hg
      change g ⬝ᵥ (lap A g + fun _ => ∑ x, g x) = g ⬝ᵥ 0 at a
      rw [dotProduct_add, dotProduct_zero] at a
      simpa only [dotProduct, ← sum_mul, sq] using a
    rw [lap_dot] at h
    have hnn (i) (_ : i ∈ (univ : Finset I)) := nn ((A i).D g)
    have hs : ∑ x, g x = 0 := by nlinarith [sum_nonneg hnn]
    have hinv : ∀ i t x, g ((A i).a t x) = g x := by
      intro i t x
      have hi := single_le_sum hnn (mem_univ i)
      have he : (A i).D g = 0 := dotProduct_self_eq_zero.mp
        (by nlinarith [nn ((A i).D g)])
      have eq := sub_eq_zero.mp he
      exact (congrFun eq _).trans (((A i).inv g t x).trans (congrFun eq x).symm)
    ext x
    have hs' := sum_congr (show (univ : Finset X) = univ from rfl) fun y _ => hc g hinv y x
    rw [hs, sum_const, card_univ, nsmul_eq_mul] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (by positivity)
  obtain ⟨g,hg⟩ := (LinearMap.injective_iff_surjective.mp linj) f
  have he : lap A g = f := by
    change lap A g + (fun _ => ∑ x, g x) = f at hg
    have h1 : (fun _ : X => (1:ℝ)) ⬝ᵥ lap A g = 0 := by
      rw [lap_dot]
      apply sum_eq_zero
      intro i _
      simp [Act.D, Act.fixed (A i) (f := fun _ => (1:ℝ)) (by simp)]
    simp only [dotProduct, one_mul] at h1
    have h2 := congrArg (fun h : X → ℝ => ∑ x, h x) hg
    simp only [Pi.add_apply, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, h1,
      zero_add,hf] at h2
    have eq := (mul_eq_zero.mp h2).resolve_left (by positivity)
    simpa [eq, ← Pi.zero_def] using hg
  have l := lap_est A lim hp g
  rw [he] at l
  have z := sum_nonneg (s := univ) (fun i _ => nn ((5:ℝ) • (A i).D f - (A i).D g))
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm ((A _).D g) ((A _).D f), sum_sub_distrib, ← mul_sum] at z
  rw [← lap_dot A f g, he] at z
  unfold en at *
  linarith
end

section
variable {X : Type u} [Fintype X] {I : Type v} [Fintype I] [Nonempty I]

def push (a : I → X → X) (f : X → ℝ) (x : X) := av fun i => f (a i x)
def cost (f : X → ℝ) (g : X → X) := (f ∘ g - f) ⬝ᵥ (f ∘ g - f)
def loss (a : I → X → X) (f : X → ℝ) := f ⬝ᵥ f - push a f ⬝ᵥ push a f

theorem norm_comp (f : X → ℝ) {g : X → X} (hg : Bijective g) :
    (f ∘ g) ⬝ᵥ (f ∘ g) = f ⬝ᵥ f :=
  Equiv.sum_comp (Equiv.ofBijective g hg) (fun x => f x * f x)

theorem variance (a : I → X → X) (ha : ∀ i, Bijective (a i)) (f : X → ℝ) :
    loss a f = av fun i => (f ∘ a i - push a f) ⬝ᵥ (f ∘ a i - push a f) := by
  simp only [sub_dotProduct, dotProduct_sub, norm_comp f (ha _),
    dotProduct_comm (f ∘ a _) (push a f), av_sub, av_const]
  have e : av (fun i => push a f ⬝ᵥ (f ∘ a i)) = push a f ⬝ᵥ push a f := by
    simp only [dotProduct, av_sum, av_mul]
    rfl
  rw [e]
  unfold loss
  ring

theorem loss_nn (a : I → X → X) (ha : ∀ i, Bijective (a i)) (f : X → ℝ) :
    0 ≤ loss a f := by rw [variance a ha f]; exact av_nn fun _ => nn _

theorem norm_tri (u v w : X → ℝ) :
    (u-w) ⬝ᵥ (u-w) ≤ 2*((u-v) ⬝ᵥ (u-v) + (v-w) ⬝ᵥ (v-w)) := by
  have := nn (u-v-(v-w))
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm v u, dotProduct_comm w v,
    dotProduct_comm w u] at this ⊢
  linarith

theorem cost_comp (f : X → ℝ) (g : X → X) {h : X → X} (hh : Bijective h) :
    cost f (g ∘ h) ≤ 2*(cost f g + cost f h) := by
  have a := norm_tri (f ∘ (g ∘ h)) (f ∘ h) f
  exact a.trans_eq (congrArg (fun t => 2 * (t + cost f h)) (norm_comp (f ∘ g - f) hh))

theorem cost_le (a : I → X → X) (ha : ∀ i, Bijective (a i)) {e : I} (he : a e = id)
    (f : X → ℝ) (i : I) : cost f (a i) ≤ 4*(Fintype.card I : ℝ)*loss a f := by
  rw [variance a ha]
  let u := fun j => f ∘ a j - push a f
  have h (j : I) := av_one_le (fun j => nn (u j)) j
  have he' := h e
  unfold u at *
  rw [he, comp_id] at he'
  have h' := h i
  have ht := norm_tri (f ∘ a i) (push a f) f
  have hn : (push a f - f) ⬝ᵥ (push a f - f) = (f - push a f) ⬝ᵥ (f - push a f) := by
    simp only [sub_dotProduct,dotProduct_sub]
    ring
  rw [hn] at ht
  unfold cost
  linarith

end

section
variable {X : Type u} [Fintype X] {I : Type v} [Fintype I]
  {T : I → Type w} [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)] (A : ∀ i, Act X (T i))

theorem bound_en (f : X → ℝ) {b : ℝ} (hb : ∀ i t, cost f ((A i).a t) ≤ b) :
    2 * en A f ≤ (Fintype.card I : ℝ)*b := by
  have h (i : I) : 2 * ((A i).D f ⬝ᵥ (A i).D f) ≤ b := by
    have t := av_bound (fun t => hb i t)
    have bij (t : T i) : Bijective ((A i).a t) := ((A i).tr t).bijective
    simp only [cost, sub_dotProduct, dotProduct_sub, norm_comp f (bij _),
      dotProduct_comm (f ∘ _) f, av_sub, av_const] at t
    have e : av (fun t => f ⬝ᵥ (f ∘ (A i).a t)) = f ⬝ᵥ (A i).P f := by
      simp only [dotProduct, av_sum, av_mul]; rfl
    rw [e] at t
    rw [← Act.normD, Act.D, dotProduct_sub]
    linarith
  simpa [en, ← mul_sum] using sum_le_sum (s := univ) (fun i _ => h i)
end

section
variable {X : Type u} {Y : Type v} {T : Type w} [AddCommGroup T] [Module K T]

namespace Act
theorem Pair.wrap {A : Act Y T} {B : Act Y K} (R : Pair A B)
    {U : Act X T} {V : Act X K} {I J : Type*} (p : X → I → Y) (q : X → J)
    (inj : ∀ x y, (∀ i, p x i = p y i) → q x = q y → x = y)
    (ua : ∀ t x i, p (U.a t x) i = A.a t (p x i))
    (vb : ∀ s x i, p (V.a s x) i = B.a s (p x i))
    (qu : ∀ t x, q (U.a t x) = q x)
    (qv : ∀ s x, q (V.a s x) = q x) :
    Nonempty (Pair U V) := by
  let c := fun t x => U.a (-t) (V.a 1 (U.a t (V.a (-1) x)))
  have pc (t x i) : p (c t x) i = R.C.a t (p x i) := by
    simp only [c,ua,vb]
    rw [R.swap, one_smul, ← B.add, add_neg_cancel, B.zero, ← A.add, neg_add_cancel, A.zero]
  have qc (t x) : q (c t x) = q x := by simp [c,qu,qv]
  let C : Act X T := {
    a := c
    zero := by intro x; apply inj <;> simp [pc,qc,R.C.zero]
    add := by intro t s x; apply inj <;> simp [pc,qc,R.C.add] }
  refine ⟨⟨C, ?_, ?_, ?_⟩⟩
  · intro s t x; apply inj <;> simp [C,pc,qc,ua,qu,R.left]
  · intro s t x; apply inj <;> simp [C,pc,qc,vb,qv,R.right]
  · intro s t x; apply inj <;> simp [C,pc,qc,ua,qu,vb,qv,R.swap]

omit [Module K T] in
theorem commuting [Fintype X] [Fintype T] {U : Type*} [AddCommGroup U] [Fintype U]
    (A : Act X T) (B : Act X U) (h : ∀ t u x, A.a t (B.a u x) = B.a u (A.a t x)) :
    A.Good B := by
  intro f
  have he (f : X → ℝ) : B.P (A.P f) = A.P (B.P f) := by
    ext x; simp only [P,h]; exact av_swap _
  have he' : B.D (A.D f) = A.D (B.D f) := by
    simp only [D,sub,he]; abel
  have hd : (A.D f) ⬝ᵥ B.D f = A.D (B.D f) ⬝ᵥ A.D (B.D f) := by
    rw [← A.normD]
    have sy (g k) : g ⬝ᵥ A.D k = A.D g ⬝ᵥ k := by
      simp only [D,dotProduct_sub,sub_dotProduct,A.symm]
    rw [sy]
    simp only [D,dotProduct_sub,sub_dotProduct,B.symm,B.proj,he,Act.sub]
    ring
  rw [hd]
  linarith [nn (A.D f), nn (B.D f), nn (A.D (B.D f))]
end Act
end

abbrev F := ZMod 3
abbrev Lin (E : Type*) [AddCommGroup E] [Module K E] := Module.End K E
abbrev Row (E : Type*) := F → E

section
variable {E : Type u} [AddCommGroup E] [Module K E]
  {T : Type v} [AddCommGroup T] [Module K T]

def elem (i j : F) (h : i ≠ j) (A : Lin E) : Act (Row E) K where
  a t v k := if k = i then v k + t • A (v j) else v k
  zero := by intro v; ext; simp
  add := by
    intro t s v
    ext k
    by_cases e : k = i <;> simp [e,Ne.symm h,add_smul,add_comm,add_assoc,add_left_comm]

def cyc (i : F) (A : Lin E) := elem i (i+1) (by simp) A

def bump (i : F) (L : T →ₗ[K] E) : Act (Row E) T where
  a t v k := if k=i then v k + L t else v k
  zero := by intro v; ext; simp
  add := by
    intro t s v; ext k
    by_cases e : k=i <;> simp [e,add_comm,add_assoc,add_left_comm]

theorem pair_bump (L : T →ₗ[K] E) (i : F) (B : Lin E) :
    Nonempty (Act.Pair (bump 0 L) (cyc i B)) := by
  let M : T →ₗ[K] E := if i+1=0 then B.comp L else 0
  have ne : i+1 ≠ i := by simp
  refine ⟨⟨bump i M, ?_, ?_, ?_⟩⟩
  · intro s t v; ext k
    by_cases e : k=i <;> by_cases d : k=0 <;>
      simp [bump, e, d, add_comm,add_assoc,add_left_comm] <;> subst_vars <;>
      simp_all [add_comm,add_assoc,add_left_comm]
  · intro s t v; ext k
    by_cases e : k=i <;> simp [bump,cyc,elem,e,ne,add_comm,add_assoc,add_left_comm]
  · intro s t v; ext k
    by_cases a : i+1=0 <;> by_cases e : k=i <;> by_cases d : k=0 <;>
      simp only [cyc,elem,bump,M, if_pos, if_neg, a,e,d] <;>
      simp_all [add_comm,add_assoc,add_left_comm,smul_add]

theorem pair_pre (i j k : F) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (A B : Lin E) :
    Nonempty (Act.Pair (elem j k hjk A) (elem i j hij B)) := by
  refine ⟨⟨elem i k hik (B.comp A), ?_, ?_, ?_⟩⟩
  · intro s t v; ext l
    by_cases e : l=i <;> by_cases d : l=j <;>
      simp only [elem, e,d, if_neg hij.symm,
        if_neg hik.symm, if_neg hjk.symm] <;> simp_all [add_comm,add_left_comm]
  · intro s t v; ext l
    by_cases e : l=i <;> simp [elem,e,hij.symm,hik.symm,add_comm,add_assoc,add_left_comm]
  · intro s t v; ext l
    by_cases e : l=i <;> by_cases d : l=j <;>
      simp [elem,e,d,hik.symm,hjk.symm,hij.symm,smul_add,mul_smul,add_comm,add_assoc,
        add_left_comm] <;> subst_vars <;> simp_all [add_comm,add_assoc,add_left_comm]

theorem pair_cyc (i j : F) (A B : Lin E) :
    Nonempty (Act.Pair (cyc i A) (cyc j B)) ∨
    Nonempty (Act.Pair (cyc j B) (cyc i A)) := by
  have hh : i=j ∨ i+1=j ∨ j+1=i := by
    revert i j; decide
  have he : ∀ i : F, i ≠ i+1+1 := by decide
  rcases hh with h|h|h
  · subst j
    left
    refine ⟨⟨bump i 0, ?_, ?_, ?_⟩⟩
    · intro s t v; ext k; simp [bump,cyc,elem]
    · intro s t v; ext k; simp [bump,cyc,elem]
    · intro s t v; ext k
      by_cases e : k=i <;> simp [bump,cyc,elem,e,add_comm,add_assoc,add_left_comm]
  · subst j
    right
    exact pair_pre i (i+1) (i+1+1) (by simp) (by simp) (he i) _ _
  · subst i
    left
    exact pair_pre j (j+1) (j+1+1) (by simp) (by simp) (he j) _ _
end

section
variable {E : Type u} [AddCommGroup E] [Module K E]
    (H : Subgroup (Equiv.Perm (Row E)))

def Full (A : Lin E) : Prop := ∀ i j (h : i ≠ j), (elem i j h A).tr 1 ∈ H

theorem bracket {i j k : F} {hij : i ≠ j} {hjk : j ≠ k} (hik : i ≠ k)
    {B A : Lin E} (hb : (elem i j hij B).tr 1 ∈ H) (ha : (elem j k hjk A).tr 1 ∈ H) :
    (elem i k hik (B*A)).tr 1 ∈ H := by
  let X := (elem i j hij B).tr 1
  let Y := (elem j k hjk A).tr 1
  let Z := (elem i k hik (B*A)).tr 1
  have eq : X*Y = Y*Z*X := by
    ext v l
    change (elem i j hij B).a 1 ((elem j k hjk A).a 1 v) l =
      (elem j k hjk A).a 1 ((elem i k hik (B*A)).a 1 ((elem i j hij B).a 1 v)) l
    by_cases e : l=i <;> by_cases d : l=j <;>
      simp [elem,e,d,hik.symm,hjk.symm,hij.symm,add_comm,add_assoc,add_left_comm] <;>
      subst_vars <;> simp_all [add_comm,add_assoc,add_left_comm]
  have hm : Y*Z*X ∈ H := eq ▸ H.mul_mem hb ha
  exact (H.mul_mem_cancel_left ha).mp ((H.mul_mem_cancel_right hb).mp hm)

theorem full_cyc (h1 : ∀ i, (cyc i (1 : Lin E)).tr 1 ∈ H)
    {A : Lin E} (h : ∀ i, (cyc i A).tr 1 ∈ H) : Full H A := by
  intro i j hij
  have hh : ∀ i j : F, i ≠ j → j=i+1 ∨ j=i+1+1 := by decide
  rcases hh i j hij with e|e <;> subst j
  · exact h i
  · simpa only [mul_one] using bracket H hij (h i) (h1 (i+1))

variable {H}
theorem Full.mul {A B : Lin E} (ha : Full H A) (hb : Full H B) : Full H (A*B) := by
  intro i k hik
  have hh : ∀ i k : F, ∃ j, i ≠ j ∧ j ≠ k := by decide
  obtain ⟨j,hij,hjk⟩ := hh i k
  exact bracket H hik (ha _ _ hij) (hb _ _ hjk)

theorem Full.add {A B : Lin E} (ha : Full H A) (hb : Full H B) : Full H (A+B) := by
  intro i j hij
  have e : (elem i j hij (A+B)).tr 1 = (elem i j hij B).tr 1 * (elem i j hij A).tr 1 := by
    ext v k
    by_cases h : k=i <;> simp [elem,Act.tr,h,hij.symm,add_assoc]
  rw [e]
  exact H.mul_mem (hb _ _ hij) (ha _ _ hij)

theorem full_zero : Full H 0 := by
  intro i j hij
  have e : (elem i j hij (0 : Lin E)).tr 1 = 1 := by ext; simp [elem,Act.tr]
  rw [e]; exact H.one_mem

theorem full_sum {I : Type*} (s : Finset I) {A : I → Lin E}
    (h : ∀ i, Full H (A i)) : Full H (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (full_zero (H := H))
  | insert x s hx ih => rw [sum_insert hx]; exact (h x).add ih
end

section
variable {E : Type u} [AddCommGroup E] [Module K E]
    {H : Subgroup (Equiv.Perm (Row E))}

theorem gate {A B : Lin E} (ha : Full H A) (hb : Full H B)
    (ab : ∀ x, A (B x) = x) (ba : ∀ x, B (A x) = x)
    {i j : F} (h : i ≠ j) :
    ∃ g ∈ H, ∀ (v : Row E) (l : F), g v l =
      if l=i then A (v j) else if l=j then -(B (v i)) else v l := by
  let X := (elem i j h A).tr 1
  let Y := (elem j i h.symm B).tr 1
  refine ⟨X*Y⁻¹*X,H.mul_mem (H.mul_mem (ha _ _ h)
    (H.inv_mem (hb _ _ h.symm))) (ha _ _ h),?_⟩
  intro v l
  change (elem i j h A).a 1 ((elem j i h.symm B).a (-1) ((elem i j h A).a 1 v)) l = _
  by_cases e : l=i
  · subst l; simp [elem,h,h.symm,ab,ba]
  by_cases d : l=j
  · subst l; simp [elem,h,h.symm,ab,ba]
  simp [elem,e,d]

theorem diag_pair (one : Full H 1) {A B : Lin E} (ha : Full H A) (hb : Full H B)
    (ab : ∀ x, A (B x) = x) (ba : ∀ x, B (A x) = x)
    {i j : F} (h : i ≠ j) :
    ∃ g ∈ H, ∀ (v : Row E) (l : F), g v l =
      if l=i then A (v l) else if l=j then B (v l) else v l := by
  obtain ⟨g,hg,eg⟩ := gate ha hb ab ba h
  obtain ⟨f,hf,ef⟩ := gate one one (by simp) (by simp) h.symm
  refine ⟨g*f,H.mul_mem hg hf,?_⟩
  intro v l
  rw [Equiv.Perm.mul_apply,eg]
  by_cases e : l=i
  · subst l; simp [ef,h,h.symm]
  by_cases d : l=j
  · subst l; simp [ef,h,h.symm]
  simp [e,d,ef]

theorem diag_triple {A B C : Lin E} (one : Full H 1)
    (ha : Full H A) (hb : Full H B) (hc : Full H C)
    (aa : ∀ x, A (A x) = x) (bc : ∀ x, B (C x) = x) (cb : ∀ x, C (B x) = x) :
    ∃ g ∈ H, ∀ (v : Row E) (l : F), g v l = A (B (A (C (v l)))) := by
  have step (i : F) : ∃ g ∈ H, ∀ (v : Row E) (l : F), g v l =
      if l=i then A (B (A (C (v l)))) else v l := by
    have hh : ∀ i : F, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
    obtain ⟨j,k,ij,ik,jk⟩ := hh i
    obtain ⟨f,hf,ef⟩ := diag_pair one ha ha aa aa ij
    obtain ⟨g,hg,eg⟩ := diag_pair one hb hc bc cb ik
    obtain ⟨r,hr,er⟩ := diag_pair one hc hb cb bc ik
    refine ⟨f*g*f*r,H.mul_mem (H.mul_mem (H.mul_mem hf hg) hf) hr,?_⟩
    intro v l
    by_cases a : l=i
    · simp [ef,eg,er,a]
    by_cases b : l=j
    · subst l; simp [ef,eg,er,ij.symm,jk,aa]
    by_cases c : l=k
    · subst l; simp [ef,eg,er,ik.symm,jk.symm,cb]
    simp [ef,eg,er,a,b,c]
  obtain ⟨f,hf,ef⟩ := step 0
  obtain ⟨g,hg,eg⟩ := step 1
  obtain ⟨r,hr,er⟩ := step 2
  refine ⟨f*g*r,H.mul_mem (H.mul_mem hf hg) hr,?_⟩
  intro v l
  have h : ∀ i : F, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases h l with e|e|e <;> subst l <;> simp +decide [ef,eg,er]
end

def liftLin (I : Type u) {E : Type v} [AddCommGroup E] [Module K E] :
    Lin E →+* Lin (I → E) where
  toFun A := {
    toFun := fun v i => A (v i)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  map_zero' := by ext; rfl
  map_one' := by ext; rfl
  map_add' := by intros; ext; rfl
  map_mul' := by intros; ext; rfl

abbrev W (d : ℕ) := ZMod d → K
abbrev Place (n : ℕ) := ZMod (2*n+1)
abbrev World (n d : ℕ) := Place n → W d
abbrev Many (n d l : ℕ) := Fin l → World n d
abbrev Bits (l : ℕ) := Fin l → K
abbrev B := F × ZMod 7 × K

section
variable {d : ℕ} [NeZero d]

def roll (s : ZMod d) : Lin (W d) where
  toFun v j := v (j+s)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def unitM (a b : ZMod d) : Lin (W d) where
  toFun v j := if j=a then v b else 0
  map_add' := by intros; ext; simp; split <;> simp
  map_smul' := by intros; ext; simp

theorem full_units {E : Type*} [AddCommGroup E] [Module K E]
    (R : Lin (W d) →+* Lin E) {H : Subgroup (Equiv.Perm (Row E))}
    (one : Full H 1) (hr : Full H (R (roll 1))) (hp : Full H (R (unitM 0 0)))
    (a b : ZMod d) : Full H (R (unitM a b)) := by
  have h (x : ZMod d) : Full H (R (roll x)) := by
    suffices ∀ j : ℕ, Full H (R (roll (j : ZMod d))) by
      simpa using this x.val
    intro j
    induction j with
    | zero =>
      rw [Nat.cast_zero, show roll (0 : ZMod d) = 1 by ext; simp [roll],map_one]
      exact one
    | succ j ih =>
      rw [Nat.cast_succ, show roll ((j : ZMod d) + 1) = roll (j : ZMod d) * roll 1 by
        ext; simp [roll,add_assoc], map_mul]
      exact ih.mul hr
  rw [show unitM a b = roll (-a) * unitM 0 0 * roll b by
    ext v j; simp [roll,unitM, ← sub_eq_add_neg, sub_eq_zero],map_mul,map_mul]
  exact ((h _).mul hp).mul (h _)
end

section
variable {n d : ℕ} [NeZero d]

def mask (b : Place n → ZMod d) : Lin (World n d) where
  toFun v x := unitM (b x) (b x) (v x)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

def share (n d : ℕ) [NeZero d] : Lin (World n d) where
  toFun v _ j := if j=0 then ∑ x, v x 0 else 0
  map_add' := by intros; ext; simp [sum_add_distrib]; split <;> simp
  map_smul' := by intros; ext; simp [mul_sum]

def reindex (d : ℕ) (σ : Place n → Place n) : Lin (World n d) where
  toFun v x := v (σ x)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

structure Code (n d : ℕ) where
  b : Place n → ZMod d
  c : Place n → ZMod d
  inj : Injective (fun x => (b x,c x))

theorem full_reindex {E : Type*} [AddCommGroup E] [Module K E] (b : Code n d)
    (R : Lin (World n d) →+* Lin E) {H : Subgroup (Equiv.Perm (Row E))}
    (one : Full H 1)
    (hr : Full H (R (liftLin (Place n) (roll 1))))
    (hp : Full H (R (liftLin (Place n) (unitM 0 0))))
    (hb : Full H (R (mask b.b))) (hc : Full H (R (mask b.c)))
    (hs : Full H (R (share n d))) (σ : Place n → Place n) :
    Full H (R (reindex d σ)) := by
  let U := fun i j : ZMod d => liftLin (Place n) (unitM i j)
  have hu (i j) : Full H (R (U i j)) :=
    full_units (R.comp (liftLin (Place n))) one hr hp i j
  let M := fun (x : Place n) (i j : ZMod d) =>
    U i (b.b x) * mask b.b * U (b.b x) (b.c x) * mask b.c * U (b.c x) j
  have hm (x i j) : Full H (R (M x i j)) := by
    simp only [M,map_mul]
    exact ((((hu _ _).mul hb).mul (hu _ _)).mul hc).mul (hu _ _)
  have me (x i j v y k) : M x i j v y k = if y=x ∧ k=i then v y j else 0 := by
    simp only [M,U,Module.End.mul_apply,liftLin,mask,unitM,RingHom.coe_mk,
      MonoidHom.coe_mk,OneHom.coe_mk,LinearMap.coe_mk,AddHom.coe_mk]
    by_cases hy : y=x
    · subst y; simp
    · have h : b.b x ≠ b.b y ∨ b.c x ≠ b.c y := by
        by_contra! he
        exact hy (b.inj (Prod.ext he.1.symm he.2.symm))
      rcases h with h|h <;> simp [h,h.symm,hy]
  have eq : reindex d σ = ∑ x, ∑ i, M x i 0 * share n d * M (σ x) 0 i := by
    apply LinearMap.ext; intro v; funext y k
    simp only [LinearMap.sum_apply,Finset.sum_apply ,Module.End.mul_apply]
    simp_rw [me]
    simp only [reindex,
      share,LinearMap.coe_mk,AddHom.coe_mk]
    simp [ite_and,me]
  rw [eq,map_sum]
  apply full_sum
  intro x
  rw [map_sum]
  apply full_sum
  intro i
  rw [map_mul,map_mul]
  exact ((hm _ _ _).mul hs).mul (hm _ _ _)
end

abbrev Q := ZMod 7
abbrev Root := F × Q

section
variable {n d : ℕ} [NeZero d]

def coreOp (b : Code n d) (q : Q) : Lin (World n d) :=
  if q=0 then 1 else if q=1 then liftLin _ (roll 1)
  else if q=2 then liftLin _ (unitM 0 0)
  else if q=3 then mask b.b else if q=4 then mask b.c
  else if q=5 then 0 else share n d

def slide (n d l : ℕ) (a : Place n) : Equiv.Perm (Row (Many n d l)) where
  toFun v i t x := v i t (x+a)
  invFun v i t x := v i t (x-a)
  left_inv := by intro v; ext; simp
  right_inv := by intro v; ext; simp

theorem slide_mem {l : ℕ} (b : Code n d)
    {H : Subgroup (Equiv.Perm (Row (Many n d l)))}
    (h : ∀ i q, (cyc i (liftLin (Fin l) (coreOp b q))).tr 1 ∈ H) :
    slide n d l 1 ∈ H := by
  have h1 : ∀ i, (cyc i (1 : Lin (Many n d l))).tr 1 ∈ H := by
    intro i
    simpa [coreOp] using h i 0
  have one := full_cyc H h1 h1
  have hr (σ : Place n → Place n) : Full H (liftLin (Fin l) (reindex d σ)) := by
    apply full_reindex b _ one
    · simpa +decide [coreOp] using full_cyc H h1 (fun i => h i 1)
    · simpa +decide [coreOp] using full_cyc H h1 (fun i => h i 2)
    · simpa +decide [coreOp] using full_cyc H h1 (fun i => h i 3)
    · simpa +decide [coreOp] using full_cyc H h1 (fun i => h i 4)
    · simpa +decide [coreOp] using full_cyc H h1 (fun i => h i 6)
  have na : ∀ v, liftLin (Fin l) (reindex d Neg.neg)
      (liftLin (Fin l) (reindex d (Neg.neg : Place n → Place n)) v) = v := by
    intro v; ext t x i; change v t (- -x) i = _; simp
  let z : Place n := n
  have bc (s : Place n) (v) : liftLin (Fin l) (reindex d (·+s))
      (liftLin (Fin l) (reindex d (·+ -s)) v) = v := by
    ext t x i; change v t (x+s+ -s) i = _; simp
  obtain ⟨g,hg,eg⟩ := diag_triple one (hr Neg.neg) (hr (·+z)) (hr (·+ -z))
    na (bc z) (by simpa using bc (-z))
  have zz : z + z + 1 = 0 := by
    simpa [z, two_mul] using ZMod.natCast_self (2*n+1)
  have e : g = slide n d l 1 := by
    ext v i t x j
    rw [eg]
    change v i t (-(-x + z) + -z) j = v i t (x+1) j
    rw [show -(-x+z)+ -z=x+1 by linear_combination -zz]
  exact e ▸ hg
end

def stabil {E : Type*} (f : E → ℝ) : Subgroup (Equiv.Perm E) where
  carrier := {g | ∀ x, f (g x) = f x}
  mul_mem' := by intro a b ha hb x; rw [Equiv.Perm.mul_apply,ha _,hb _]
  one_mem' := by intro x; rfl
  inv_mem' := by intro a ha x; simpa using (ha (a⁻¹ x)).symm

section
variable {d : ℕ} [NeZero d]

def pin (d : ℕ) : K →ₗ[K] W d where
  toFun t x := if x=0 then t else 0
  map_add' := by intros; ext; simp; split <;> simp
  map_smul' := by intros; ext; simp

def little (d : ℕ) (q : Q) : Lin (W d) :=
  if q=0 then 1 else if q=1 then roll 1
  else if q=2 then unitM 0 0 else 0

theorem slot_conn (f : Row (W d) → ℝ)
    (hs : ∀ i q, (cyc i (little d q)).tr 1 ∈ stabil f)
    (ht : ∀ t x, f ((bump 0 (pin d)).a t x) = f x) :
    ∀ x y, f x = f y := by
  have h1 : ∀ i, (cyc i (1 : Lin (W d))).tr 1 ∈ stabil f :=
    fun i => by simpa [little] using hs i 0
  have hu (a b : ZMod d) : Full (stabil f) (unitM a b) := by
    apply full_units (RingHom.id _) (full_cyc _ h1 h1)
    · simpa +decide [little] using full_cyc _ h1 (fun i => hs i 1)
    · simpa +decide [little] using full_cyc _ h1 (fun i => hs i 2)
  let e (i : F) (a : ZMod d) (t : K) := fun j k => if j=i ∧ k=a then t else (0 : K)
  let good (i : F) (a : ZMod d) := ∀ t (x : Row (W d)), f (x + e i a t) = f x
  have g0 : good 0 0 := by
    intro t x
    rw [← ht t x]
    congr 1
    ext i a
    by_cases h : i=0 <;> by_cases k : a=0 <;> simp [bump,pin,e,h,k]
  have step (i j : F) (ij : i ≠ j) (gj : good j 0) (a) : good i a := by
    let g := (elem i j ij (unitM a 0)).tr 1
    have hg : ∀ x, f (g x) = f x := hu a 0 i j ij
    intro t y
    obtain ⟨x,rfl⟩ := g.surjective y
    have eq : g (x + e j 0 t) = g x + e i a t + e j 0 t := by
      ext k l
      by_cases h : k=i
      · subst k
        by_cases b : l=a <;> simp [g,Act.tr,elem,unitM,e,ij,b,add_assoc]
      simp [g,Act.tr,elem,unitM,e,h]
    rw [← gj t (g x + _),← eq,hg,hg,gj]
  have gi (i a) : good i a := by
    by_cases h : i=0
    · subst i
      exact step 0 1 (by decide) (step 1 0 (by decide) g0 0) a
    exact step i 0 h g0 a
  have add (x w : Row (W d)) : f (x+w)=f x := by
    let S : AddSubmonoid (Row (W d)) := {
      carrier := {v | ∀ y, f (y+v) = f y}
      add_mem' := by intro u v a b y; rw [← add_assoc, b _, a _]
      zero_mem' := by simp }
    have eq : w = ∑ i, ∑ a, e i a (w i a) := by
      ext i a; simp [Finset.sum_apply,e,ite_and]
    have hw : w ∈ S := by
      rw [eq]
      exact S.sum_mem fun i _ => S.sum_mem fun a _ => gi i a (w i a)
    exact hw x
  intro x y
  simpa using add y (x-y)
end

section
variable {n d : ℕ} [NeZero d]
def unitOp (b : Code n d) (x : Place n) (q : Q) : Lin (W d) :=
  if q=3 then unitM (b.b x) (b.b x)
  else if q=4 then unitM (b.c x) (b.c x)
  else little d q

def localAct (b : Code n d) (x : Place n) (i : Option Root) : Act (Row (W d)) K :=
  match i with
  | none => bump 0 (pin d)
  | some a => cyc a.1 (unitOp b x a.2)

def loc (b : Code n d) (x : Place n) (a : B) (t : K) : Equiv.Perm (Row (W d)) :=
  if a.2.1 = 5 then (bump 0 (pin d)).tr (if x=0 then t else 0)
  else (cyc a.1 (unitOp b x a.2.1)).tr a.2.2

theorem localGood (b : Code n d) (x : Place n) (i j) :
    (localAct b x i).Good (localAct b x j) := by
  cases i with
  | none =>
    cases j with
    | none => exact Act.same _
    | some a =>
      obtain ⟨p⟩ := pair_bump (pin d) a.1 (unitOp b x a.2)
      exact Act.angle _ _ p
  | some a =>
    cases j with
    | none =>
      obtain ⟨p⟩ := pair_bump (pin d) a.1 (unitOp b x a.2)
      exact Act.flip (Act.angle _ _ p)
    | some c =>
      rcases pair_cyc a.1 c.1 (unitOp b x a.2) (unitOp b x c.2) with p|p
      · exact Act.angle _ _ p.some
      · exact Act.flip (Act.angle _ _ p.some)

def slotRate := (500 * (Fintype.card (B × K) : ℝ))⁻¹

theorem slotRate_bounds : 0 < slotRate ∧ slotRate ≤ 1/2 := by
  have h : 1 ≤ (Fintype.card (B × K) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold slotRate
  constructor
  · positivity
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith

theorem slot_gap (b : Code n d) (f : Row (W d) → ℝ) (hf : ∑ x, f x = 0) :
    let a := fun r : B × K => (loc b 0 r.1 r.2 : Row (W d) → Row (W d))
    push a f ⬝ᵥ push a f ≤ (1-slotRate) * (f ⬝ᵥ f) := by
  intro a
  have ca : Fintype.card (Option Root) = 22 := by
    simp [Root,F,Q,ZMod.card]
  have conn : ∀ g : Row (W d) → ℝ, (∀ i t x, g ((localAct b 0 i).a t x) = g x) →
      ∀ x y, g x = g y := by
    intro g hi
    apply slot_conn
    · intro i q
      by_cases h : q=3 ∨ q=4
      · have e : little d q = 0 := by rcases h with h|h <;> subst q <;> simp +decide [little]
        rw [e,show (cyc i (0 : Lin (W d))).tr 1 = 1 by ext; simp [cyc,Act.tr,elem]]
        exact (stabil g).one_mem
      push Not at h
      intro x
      simpa [localAct,unitOp,h.1,h.2,Act.tr] using hi (some (i,q)) 1 x
    exact hi none
  have e := connected_gap (localAct b 0) (by omega) (localGood b 0) conn f hf
  have ha : ∀ i, Bijective (a i) := fun _ => Equiv.bijective _
  have i0 : a ((0,0,0),0) = id := by ext; simp +decide [a,loc,Act.tr,cyc,elem]
  have u (i : Option Root) (t : K) : ∃ r, a r = (localAct b 0 i).a t := by
    cases i with
    | none => exact ⟨((0,5,0),t), by simp [a,loc,localAct,Act.tr]⟩
    | some j =>
      by_cases h : j.2=5
      · refine ⟨_,i0.trans ?_⟩
        ext; simp +decide [localAct,unitOp,little,h,cyc,elem]
      · exact ⟨((j.1,j.2,t),0),by simp [a,loc,localAct,h,Act.tr]⟩
  have c := bound_en (localAct b 0) f (b := 4*(Fintype.card (B × K) : ℝ)*loss a f)
    (fun i t => by obtain ⟨r,hr⟩ := u i t; rw [← hr]; exact cost_le _ ha i0 _ r)
  rw [ca] at c
  norm_num only [Nat.cast_ofNat] at c
  rw [sub_mul, one_mul, le_sub_comm]
  change slotRate * _ ≤ loss a f
  rw [slotRate,inv_mul_le_iff₀ (by positivity)]
  nlinarith [loss_nn a ha f, show 0 ≤ (Fintype.card (B × K) : ℝ)*loss a f from
    mul_nonneg (by positivity) (loss_nn a ha f)]
end

abbrev C := ZMod 5
abbrev Mood (m : ℕ) := B × ZMod m
abbrev Tag (m l : ℕ) := C × Mood m × Bits l
abbrev State (n d l : ℕ) := Row (Many n d l)
abbrev Amb (n d m l : ℕ) :=
  Equiv.Perm (State n d l) × Multiplicative (Tag m l)

def pulse (n d l : ℕ) : Bits l →ₗ[K] Many n d l where
  toFun t j x i := if x=0 ∧ i=0 then t j else 0
  map_add' := by intros; ext; simp; split <;> simp
  map_smul' := by intros; ext; simp

section
variable {n d m l : ℕ} [NeZero d] [NeZero m]

def shear (b : Code n d) (l : ℕ) (r : Root) :=
  cyc r.1 (liftLin (Fin l) (coreOp b r.2))

def active (b : Code n d) (r : Mood m) (t : Bits l) : Equiv.Perm (State n d l) :=
  if r.1.2.1=5 then (bump 0 (pulse n d l)).tr t
  else if r.1.2.1=6 ∧ r.2≠0 then 1
  else (shear b l (r.1.1,r.1.2.1)).tr r.1.2.2

def play (b : Code n d) (r : Tag m l) : Equiv.Perm (State n d l) :=
  if r.1=1 then active b r.2.1 r.2.2
  else if r.1= -1 then (active b (-r.2.1) (-r.2.2))⁻¹
  else if r.1=2 then slide n d l 1
  else if r.1= -2 then (slide n d l 1)⁻¹
  else 1

def token (b : Code n d) (r : Tag m l) : Amb n d m l := (play b r,Multiplicative.ofAdd r)

theorem play_neg (b : Code n d) (r : Tag m l) : play b (-r) = (play b r)⁻¹ := by
  obtain ⟨c,i,t⟩ := r
  have h : ∀ c : C, c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2 := by decide
  rcases h c with e|e|e|e|e <;> subst c <;> simp +decide [play]

theorem token_neg (b : Code n d) (r : Tag m l) : token b (-r) = (token b r)⁻¹ := by
  unfold token; rw [play_neg]; rfl

theorem play_one (b : Code n d) : play b ((1,0,0) : Tag m l) = 1 := by
  ext
  simp +decide [play,active,shear,cyc,Act.tr,elem]

def tagger (n d : ℕ) (r : Tag m l) : Amb n d m l := (1,Multiplicative.ofAdd r)

def pureMove (m : ℕ) (g : Equiv.Perm (State n d l)) : Amb n d m l := (g,1)

def band (b : Code n d) (m l : ℕ) [NeZero m] :
    Subgroup (Amb n d m l) := Subgroup.closure (Set.range (token b))

theorem in_band (b : Code n d) (r : Tag m l) : token b r ∈ band b m l :=
  Subgroup.subset_closure (Set.mem_range_self _)

theorem tag_mem (b : Code n d) (r : Tag m l) : tagger n d r ∈ band b m l := by
  obtain ⟨c,i,t⟩ := r
  have hz : tagger n d (0,i,t) ∈ band b m l := by
    simpa +decide [token,play,tagger] using in_band b (0,i,t)
  have ho : tagger n d ((1,0,0) : Tag m l) ∈ band b m l := by
    simpa only [token,play_one,tagger] using in_band b ((1,0,0) : Tag m l)
  have e : tagger n d (c,i,t) =
      tagger n d ((1,0,0) : Tag m l) ^ c.val * tagger n d (0,i,t) := by
    apply Prod.ext
    · simp [tagger]
    · change Multiplicative.ofAdd (c,i,t) =
        Multiplicative.ofAdd ((1,0,0) : Tag m l)^c.val * Multiplicative.ofAdd (0,i,t)
      apply Multiplicative.toAdd.injective
      simp
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ ho _) hz

theorem move_mem (b : Code n d) (r : Tag m l) : pureMove m (play b r) ∈ band b m l := by
  have e : pureMove m (play b r) = token b r * (tagger n d r)⁻¹ := by
    ext <;> simp [token,pureMove,tagger]
  rw [e]
  exact Subgroup.mul_mem _ (in_band b r) (Subgroup.inv_mem _ (tag_mem b r))
end

section
variable {n d m l : ℕ} [NeZero d] [NeZero m]

theorem shear_mem (b : Code n d) (i : Root) (t : K) :
    pureMove m ((shear b l i).tr t) ∈ band b m l := by
  rcases i with ⟨i,q⟩
  by_cases h : q=5
  · have e : (shear b l (i,q)).tr t = 1 := by
      ext; simp +decide [h,shear,coreOp,cyc,elem,Act.tr]
    rw [e]
    exact (band b m l).one_mem
  simpa [play,active,h] using move_mem b ((1,((i,q,t),0),0) : Tag m l)

theorem lamp_mem (b : Code n d) (t : Bits l) :
    pureMove m ((bump 0 (pulse n d l)).tr t) ∈ band b m l := by
  simpa [play,active] using move_mem b ((1,((0,5,0),0),t) : Tag m l)

open scoped Classical
abbrev Town (b : Code n d) (m l : ℕ) [NeZero m] := ↥(band b m l)
instance (b : Code n d) [NeZero d] (m l : ℕ) [NeZero m] : Fintype (Town b m l) := by
  have h : Finite (State n d l) := inferInstance
  have h1 : Finite (Equiv.Perm (State n d l)) := inferInstance
  have h2 : Finite (Multiplicative (Tag m l)) := inferInstance
  have h3 : Finite (Amb n d m l) := inferInstance
  exact Fintype.ofFinite _

def right (b : Code n d) {g : Amb n d m l} (hg : g ∈ band b m l)
    (x : Town b m l) : Town b m l := x * (⟨g,hg⟩ : Town b m l)⁻¹

def extend (b : Code n d) {T : Type} [AddCommGroup T] (A : Act (State n d l) T)
    (h : ∀ t, pureMove m (A.tr t) ∈ band b m l) : Act (Town b m l) T where
  a t := right b (h t)
  zero := by
    intro x
    have e : (⟨_,h 0⟩ : Town b m l) = 1 := by
      apply Subtype.ext
      exact Prod.ext (Equiv.ext fun x => A.zero x) rfl
    simp [right,e]
  add := by
    intro s t x
    have e : (⟨_,h (s+t)⟩ : Town b m l) =
        (⟨_,h s⟩ : Town b m l) * (⟨_,h t⟩ : Town b m l) := by
      apply Subtype.ext
      exact Prod.ext (Equiv.ext fun x => A.add _ _ x) (one_mul _).symm
    simp only [right,e,mul_inv_rev,mul_assoc]

def labelAct (b : Code n d) (m l : ℕ) [NeZero m] :
    Act (Town b m l) (Tag m l) where
  a r := right b (tag_mem b r)
  zero := by intro x; change x * (1 : Town b m l)⁻¹ = _; simp
  add := by
    intro s t x
    change x * ((⟨_,tag_mem b s⟩ : Town b m l) * ⟨_,tag_mem b t⟩)⁻¹ =
      x * (⟨_,tag_mem b t⟩ : Town b m l)⁻¹ * (⟨_,tag_mem b s⟩ : Town b m l)⁻¹
    group

abbrev RI := Option (Option Root)
abbrev Param (m l : ℕ) : RI → Type
  | none => Tag m l
  | some none => Bits l
  | some (some _) => K

instance (m l : ℕ) [NeZero m] (i : RI) : Fintype (Param m l i) :=
  match i with
  | none => inferInstanceAs (Fintype (Tag m l))
  | some none => inferInstanceAs (Fintype (Bits l))
  | some (some _) => inferInstanceAs (Fintype K)
instance (m l : ℕ) (i : RI) : AddCommGroup (Param m l i) :=
  match i with
  | none => inferInstanceAs (AddCommGroup (Tag m l))
  | some none => inferInstanceAs (AddCommGroup (Bits l))
  | some (some _) => inferInstanceAs (AddCommGroup K)

def family (b : Code n d) (m l : ℕ) [NeZero m] :
    (i : RI) → Act (Town b m l) (Param m l i)
  | none => labelAct b m l
  | some none => extend b (T := Bits l) (bump 0 (pulse n d l)) (lamp_mem b)
  | some (some i) => extend b (T := K) (shear b l i) (shear_mem b i)

theorem extend_angle (b : Code n d) {T : Type} [AddCommGroup T] [Module K T] [Fintype T]
    {A : Act (State n d l) T} {B' : Act (State n d l) K}
    (ha : ∀ t, pureMove m (A.tr t) ∈ band b m l)
    (hb : ∀ t, pureMove m (B'.tr t) ∈ band b m l) (h : Nonempty (Act.Pair A B')) :
    (extend b A ha).Good (extend b B' hb) := by
  let p := fun x : Town b m l => fun y => x.val.1⁻¹ y
  let q := fun x : Town b m l => x.val.2
  obtain ⟨R⟩ := h
  apply Act.angle
  apply Nonempty.some
  refine R.wrap p q ?_ ?_ ?_ ?_ ?_
  · intro x y h e
    exact Subtype.ext (Prod.ext (inv_injective (Equiv.ext h)) e)
  · intro t x i
    change (x.val.1 * (A.tr t)⁻¹)⁻¹ i = A.a t (x.val.1⁻¹ i)
    rw [mul_inv_rev,inv_inv]; rfl
  · intro t x i
    change (x.val.1 * (B'.tr t)⁻¹)⁻¹ i = B'.a t (x.val.1⁻¹ i)
    rw [mul_inv_rev,inv_inv]; rfl
  · intro t x; change x.val.2 * 1⁻¹ = x.val.2; simp
  · intro t x; change x.val.2 * 1⁻¹ = x.val.2; simp

theorem label_good (b : Code n d) (i : RI) :
    (family b m l none).Good (family b m l i) := by
  apply Act.commuting
  intro t u x
  have h (g : Amb n d m l) : g * (tagger n d t) = tagger n d t * g := by
    apply Prod.ext <;> simp [tagger,mul_comm]
  have step (g : Amb n d m l) (hg : g ∈ band b m l) :
      right b (tag_mem b t) (right b hg x) = right b hg (right b (tag_mem b t) x) := by
    unfold right
    have e : (⟨g,hg⟩ : Town b m l) * ⟨_,tag_mem b t⟩ =
        ⟨_,tag_mem b t⟩ * (⟨g,hg⟩ : Town b m l) := Subtype.ext (h g)
    rw [mul_assoc,← mul_inv_rev,← e,mul_inv_rev,← mul_assoc]
  rcases i with _|(_|i)
  · exact step _ (tag_mem b u)
  · exact step _ (lamp_mem b u)
  · exact step _ (shear_mem b i u)

theorem family_good (b : Code n d) (i j : RI) :
    (family b m l i).Good (family b m l j) := by
  rcases i with _|(_|i)
  · exact label_good b j
  · rcases j with _|(_|j)
    · exact Act.flip (label_good b _)
    · exact Act.same _
    · exact extend_angle b (lamp_mem b) (shear_mem b j) (pair_bump _ _ _)
  rcases j with _|(_|j)
  · exact Act.flip (label_good b _)
  · exact Act.flip (extend_angle b (lamp_mem b) (shear_mem b i) (pair_bump _ _ _))
  rcases pair_cyc i.1 j.1 (liftLin (Fin l) (coreOp b i.2))
      (liftLin (Fin l) (coreOp b j.2)) with h|h
  · exact extend_angle b (shear_mem b i) (shear_mem b j) h
  exact Act.flip (extend_angle b (shear_mem b j) (shear_mem b i) h)
end

section
variable {n d m l : ℕ} [NeZero d] [NeZero m]

def fixer (b : Code n d) (f : Town b m l → ℝ) : Subgroup (Amb n d m l) where
  carrier := {g | ∃ hg : g ∈ band b m l, ∀ x, f (right b hg x) = f x}
  one_mem' := by
    refine ⟨(band b m l).one_mem,?_⟩
    intro x; change f (x * (1 : Town b m l)⁻¹) = _; simp
  mul_mem' := by
    rintro a g ⟨ha,ea⟩ ⟨hg,eg⟩
    refine ⟨Subgroup.mul_mem _ ha hg,?_⟩
    intro x
    change f (x * ((⟨a,ha⟩ : Town b m l)*⟨g,hg⟩)⁻¹) = f x
    rw [mul_inv_rev,← mul_assoc]
    exact (ea _).trans (eg _)
  inv_mem' := by
    rintro a ⟨ha,ea⟩
    refine ⟨Subgroup.inv_mem _ ha,?_⟩
    intro x
    change f (x * (⟨a,ha⟩ : Town b m l)⁻¹⁻¹) = _
    rw [inv_inv]
    simpa [right] using (ea (x * ⟨a,ha⟩)).symm

def embed (n d m l : ℕ) : Equiv.Perm (State n d l) →* Amb n d m l where
  toFun := pureMove m
  map_one' := rfl
  map_mul' := by intros; exact Prod.ext rfl (one_mul _).symm

theorem family_conn (b : Code n d) (f : Town b m l → ℝ)
    (hf : ∀ i t x, f ((family b m l i).a t x) = f x) : ∀ x y, f x = f y := by
  let P := fixer b f
  let H := P.comap (embed n d m l)
  have ht (r : Tag m l) : tagger n d r ∈ P := ⟨tag_mem b r, hf none r⟩
  have hs (r : Root) (t : K) : (shear b l r).tr t ∈ H :=
    show pureMove m _ ∈ P from ⟨shear_mem b r t,hf (some (some r)) t⟩
  have hb (t : Bits l) : (bump 0 (pulse n d l)).tr t ∈ H :=
    show pureMove m _ ∈ P from ⟨lamp_mem b t,hf (some none) t⟩
  have hh := slide_mem (H := H) b (fun i q => hs (i,q) 1)
  have hact (r : Mood m) (t : Bits l) : active b r t ∈ H := by
    unfold active
    split
    · exact hb t
    split
    · exact H.one_mem
    · exact hs _ _
  have hp (r : Tag m l) : play b r ∈ H := by
    unfold play
    split
    · exact hact _ _
    split
    · exact H.inv_mem (hact _ _)
    split
    · exact hh
    split
    · exact H.inv_mem hh
    · exact H.one_mem
  have h : band b m l ≤ P := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨r,rfl⟩
    have hw : pureMove m (play b r) ∈ P := hp r
    simpa [tagger,pureMove,token] using P.mul_mem hw (ht r)
  intro x y
  obtain ⟨h1,h2⟩ := h (x⁻¹*y).property
  change ∀ z, f (z * (x⁻¹*y)⁻¹) = f z at h2
  simpa using h2 y
end

section
variable {n d m l : ℕ} [NeZero d] [NeZero m]

def gateG (b : Code n d) (r : Tag m l) : Town b m l := ⟨token b r,in_band b r⟩

theorem gateG_inj (b : Code n d) : Injective (gateG (m := m) (l := l) b) :=
  fun _ _ e => congrArg (fun x : Town b m l => Multiplicative.toAdd x.val.2) e

theorem gateG_neg (b : Code n d) (r : Tag m l) :
    gateG b (-r) = (gateG b r)⁻¹ := Subtype.ext (token_neg b r)

theorem gateG_zero (b : Code n d) : gateG b (0 : Tag m l) = 1 := by
  apply Subtype.ext
  change token b (0 : Tag m l) = 1
  exact Prod.ext (by simp +decide [token,play]) rfl

theorem gateG_gen (b : Code n d) :
    Subgroup.closure (Set.range (gateG (m := m) (l := l) b)) = ⊤ := by
  let H := Subgroup.closure (Set.range (gateG (m := m) (l := l) b))
  have h : band b m l ≤ H.map (band b m l).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨r,rfl⟩
    exact ⟨gateG b r, Subgroup.subset_closure (Set.mem_range_self _),rfl⟩
  apply top_unique
  intro g _
  obtain ⟨x,hx,e⟩ := h g.property
  exact (Subtype.ext e : x=g) ▸ hx

def costG (b : Code n d) (f : Town b m l → ℝ) (g : Town b m l) :=
  cost f (fun x => x*g⁻¹)

theorem costG_mul (b : Code n d) (f : Town b m l → ℝ) (g h : Town b m l) :
    costG b f (g*h) ≤ 2*(costG b f g + costG b f h) := by
  simpa [costG,comp_def,mul_assoc] using
    cost_comp f (fun x => x*g⁻¹) (h := fun x => x*h⁻¹) (Equiv.mulRight h⁻¹).bijective

theorem family_cost (b : Code n d) (f : Town b m l → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (h : ∀ r, costG b f (gateG b r) ≤ z) :
    ∀ i t, cost f ((family b m l i).a t) ≤ 32*z := by
  let g := fun r : Tag m l => (⟨_,tag_mem b r⟩ : Town b m l)
  have tag (r : Tag m l) : costG b f (g r) ≤ 10*z := by
    obtain ⟨c,i,t⟩ := r
    have zero : g (0,i,t) = gateG b (0,i,t) := by
      apply Subtype.ext
      exact Prod.ext (by simp +decide [g,gateG,token,tagger,play]) rfl
    have small (a : C) (ha : a=0 ∨ a=1 ∨ a= -1) :
        costG b f (g (a,0,0)) ≤ z := by
      have e : g (a,0,0) = gateG b (a,0,0) := by
        apply Subtype.ext
        rcases ha with ha|ha|ha <;> subst a <;>
          exact Prod.ext (by simp +decide [g,gateG,tagger,token,play,active,shear,cyc,Act.tr,elem] <;> rfl) rfl
      rw [e]; exact h _
    have ex : ∀ c : C, ∃ a k, c=a+k ∧
        (a=0 ∨ a=1 ∨ a= -1) ∧ (k=0 ∨ k=1 ∨ k= -1) := by decide
    obtain ⟨a,k,rfl,ha,hk⟩ := ex c
    have e : g (a+k,i,t) = g (a,0,0)*g (k,0,0)*g (0,i,t) := by
      apply Subtype.ext
      change tagger n d (a+k,i,t) = tagger n d ((a,0,0) : Tag m l) *
        tagger n d (k,0,0) * tagger n d (0,i,t)
      apply Prod.ext
      · simp [tagger]
      apply Multiplicative.toAdd.injective
      simp [tagger]
    rw [e,zero]
    refine (costG_mul _ _ _ _).trans ?_
    have hm := costG_mul b f (g (a,0,0)) (g (k,0,0))
    linarith [small a ha, small k hk, h (0,i,t)]
  have move (r : Tag m l) : costG b f (⟨_,move_mem b r⟩) ≤ 32*z := by
    have e : (⟨_,move_mem b r⟩ : Town b m l) = gateG b r * g (-r) := by
      apply Subtype.ext
      change pureMove m (play b r) = token b r * tagger n d (-r)
      simp [token,pureMove,tagger]
    rw [e]
    exact (costG_mul _ _ _ _).trans (by linarith [h r,tag (-r)])
  rintro (_|(_|⟨i,q⟩)) t
  · exact (tag t).trans (by linarith)
  · change Bits l at t
    have e : (⟨_,lamp_mem b t⟩ : Town b m l) =
        ⟨_,move_mem b (1,((0,5,0),0),t)⟩ := by
      apply Subtype.ext
      simp [play,active]
    change costG b f _ ≤ _
    rw [e]; exact move _
  · change K at t
    by_cases hq : q=5
    · have e : (⟨_,shear_mem b (i,q) t⟩ : Town b m l) = gateG b 0 := by
        rw [gateG_zero]
        apply Subtype.ext
        exact Prod.ext (by ext; simp +decide [hq, pureMove,shear,cyc,Act.tr,elem,coreOp]) rfl
      change costG b f _ ≤ _
      rw [e]; linarith [h 0]
    have e : (⟨_,shear_mem b (i,q) t⟩ : Town b m l) =
        ⟨_,move_mem b (1,((i,q,t),0),0)⟩ := by
      apply Subtype.ext
      simp [play,active,hq]
    change costG b f _ ≤ _
    rw [e]; exact move _

def rate (m l : ℕ) [NeZero m] : ℝ := (20000 * (Fintype.card (Tag m l) : ℝ))⁻¹

theorem rate_bounds (m l : ℕ) [NeZero m] : 0 < rate m l ∧ rate m l ≤ 1/2 := by
  have h : 1 ≤ (Fintype.card (Tag m l) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold rate
  constructor
  · positivity
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith

theorem town_gap (b : Code n d) (f : Town b m l → ℝ) (hf : ∑ x, f x = 0) :
    let a := fun r x => x * (gateG (m := m) (l := l) b r)⁻¹
    push a f ⬝ᵥ push a f ≤ (1-rate m l)^2 * (f ⬝ᵥ f) := by
  intro a
  have ca : Fintype.card RI = 23 := by simp [RI,Root,F,Q,ZMod.card]
  have e := connected_gap (family b m l) (by omega) (family_good b)
    (family_conn b) f hf
  have ha : ∀ i, Bijective (a i) := fun i => (Equiv.mulRight (gateG b i)⁻¹).bijective
  have i0 : a 0 = id := by funext x; simp [a,gateG_zero]
  have hn := loss_nn a ha f
  have c := bound_en (family b m l) f (family_cost b f _ (by positivity)
    (fun r => cost_le a ha i0 f r))
  rw [ca] at c
  norm_num only [Nat.cast_ofNat] at c
  have h : rate m l * (2*(f ⬝ᵥ f)) ≤ loss a f := by
    rw [rate,inv_mul_le_iff₀ (by positivity)]
    linarith [show 0 ≤ (Fintype.card (Tag m l) : ℝ)*loss a f from
      mul_nonneg (by positivity) hn]
  unfold loss at h
  nlinarith [mul_nonneg (sq_nonneg (rate m l)) (nn f)]
end

open scoped Classical
abbrev Path (j : ℕ) (X : Type*) := Fin j → X

def tail {X : Type*} {h : ℕ} (u : Path (h+1) X) : Path h X :=
  fun i => u i.succ

def cons {X : Type*} {h : ℕ} (x : X) (u : Path h X) : Path (h+1) X :=
  Fin.cons (α := fun _ => X) x u

@[simp] theorem head_cons {X : Type*} {h : ℕ} (x : X) (u : Path h X) :
    cons x u 0 = x := Fin.cons_zero _ _
@[simp] theorem tail_cons {X : Type*} {h : ℕ} (x : X) (u : Path h X) :
    tail (cons x u) = u := by funext i; simp [tail,cons]

theorem av_cons {I : Type*} [Fintype I] {h : ℕ} (f : Path (h+1) I → ℝ) :
    av f = av fun x => av fun u => f (cons x u) := by
  rw [← av_prod (fun r : I × Path h I => f (cons r.1 r.2))]
  exact (av_equiv (Fin.consEquiv (fun _ : Fin (h+1) => I)) _ _ (fun _ => rfl)).symm

theorem av_split {I J : Type*} [Fintype I] [Fintype J] {h : ℕ}
    (f : Path h (I × J) → ℝ) :
    av f = av fun u : Path h I => av fun v : Path h J => f fun i => (u i,v i) := by
  rw [← av_prod (fun r : Path h I × Path h J => f fun i => (r.1 i,r.2 i))]
  exact av_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl

section
variable {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]

def size (f : X → Y) : ℝ := Nat.card (Set.range f)
theorem size_eq (f : X → Y) [Fintype (Set.range f)] :
    size f = Fintype.card (Set.range f) := by rw [size, Nat.card_eq_fintype_card]
def info (f : X → Y) : ℝ := Real.log (size f)

theorem one_size (f : X → Y) : 1 ≤ size f := by
  rw [size_eq]
  exact_mod_cast Fintype.card_pos

theorem size_pos (f : X → Y) : 0 < size f := lt_of_lt_of_le zero_lt_one (one_size f)

theorem info_nn (f : X → Y) : 0 ≤ info f := Real.log_nonneg (one_size f)

theorem exp_info (f : X → Y) : Real.exp (info f) = size f := Real.exp_log (size_pos f)

theorem size_le (f : X → Y) (g : X → Z) (hg : ∀ a b, g a = g b → f a = f b) :
    size f ≤ (Fintype.card Z : ℝ) := by
  let r := surjInv (Set.rangeFactorization_surjective (f := f))
  have hr (x : Set.range f) : f (r x) = x.val :=
    congrArg Subtype.val (surjInv_eq (Set.rangeFactorization_surjective (f := f)) x)
  have hi : Injective (fun x => g (r x)) := by
    intro x y h
    exact Subtype.ext ((hr x).symm.trans ((hg _ _ h).trans (hr y)))
  rw [size_eq]
  exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ hi)

theorem info_le (f : X → Y) (g : X → Z) (hg : ∀ a b, g a = g b → f a = f b) :
    info f ≤ Real.log (Fintype.card Z) :=
  Real.log_le_log (size_pos f) (size_le _ _ hg)

theorem info_max (f : X → Y) : info f ≤ Real.log (Fintype.card X) :=
  info_le f id fun _ _ e => congrArg f e

theorem info_max' (f : X → Y) : info f ≤ Real.log (Fintype.card Y) :=
  info_le f f fun _ _ e => e

theorem info_pair {U : Type*} [Fintype U] (f : X → Y) (g : X → Z) (r : X → U)
    (hg : ∀ a b, g a = g b → r a = r b → f a = f b) :
    info f ≤ info g + info r := by
  have h := info_le f (fun x => (Set.rangeFactorization g x,Set.rangeFactorization r x))
    (fun a b e => hg a b (congrArg (fun p => p.1.val) e) (congrArg (fun p => p.2.val) e))
  rw [Fintype.card_prod, Nat.cast_mul] at h
  rw [← size_eq,← size_eq] at h
  rw [Real.log_mul (size_pos g).ne' (size_pos r).ne'] at h
  exact h
end

def mass {X Y : Type*} [Fintype X] (f : X → Y) (y : Y) : ℝ :=
  av fun x => if f x=y then 1 else 0

section
variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

theorem total_mass (f : X → Y) (g : Y → ℝ) :
    ∑ y, mass f y * g y = av fun x => g (f x) := by
  simp only [mass, ← av_mul', ← av_sum]
  simp

theorem mass_flat [AddGroup X] [AddGroup Y] {f : X → Y} (h : ∀ a b, f (a+b) = f a + f b)
    (x : X) : mass f (f x) = Real.exp (-info f) := by
  have eq (y : X) : mass f (f y) = mass f (f x) := by
    apply av_equiv (Equiv.addRight (-y+x))
    intro z
    have e : f (-y+x) = -f y + f x := by
      rw [h]
      have h0 : f 0 = 0 := by have := h 0 0; simpa using this.symm
      have : f (-y) + f y = 0 := by rw [← h,neg_add_cancel,h0]
      rw [eq_neg_of_add_eq_zero_left this]
    have hx : f (z+(-y+x)) = f x ↔ f z=f y := by rw [h,e,← add_assoc,add_eq_right,add_neg_eq_zero]
    change _ = if f (z + (-y+x)) = f x then 1 else 0
    rw [hx]
  have hsum : ∑ y : Set.range f, mass f y.val = 1 := by
    simp only [mass, ← av_sum]
    suffices ∀ x, (∑ y : Set.range f, if f x = y.val then (1:ℝ) else 0) = 1 from
      (av_congr this).trans (av_const 1)
    intro x
    rw [sum_eq_single (Set.rangeFactorization f x)]
    · simp [Set.rangeFactorization]
    · intro b _ hb
      rw [if_neg (fun e => hb (Subtype.ext e.symm))]
    · simp
  have ec : ∀ y : Set.range f, mass f y.val = mass f (f x) := by
    rintro ⟨_,z,rfl⟩; exact eq z
  simp only [ec,sum_const,card_univ,nsmul_eq_mul] at hsum
  rw [Real.exp_neg,exp_info]
  rw [size_eq]; exact eq_inv_of_mul_eq_one_right hsum

theorem mass_zero [AddGroup X] [AddGroup Y] {f : X → Y} (h : ∀ a b, f (a+b) = f a + f b) :
    mass f 0 = Real.exp (-info f) := by
  have e : f 0 = 0 := by have := h 0 0; simpa using this.symm
  simpa only [e] using mass_flat h 0
end

def stepZ (c : C) : ℤ := if c=2 then 1 else if c= -2 then -1 else 0

def orient (c : C) (a : B) : B :=
  if c=1 then a else if c= -1 then (-a.1,-a.2.1,a.2.2) else 0

abbrev Vect (n d : ℕ) := Row (World n d)
abbrev Point (d : ℕ) := Row (W d)
def view {n d : ℕ} (x : Place n) (v : Vect n d) : Point d := fun i => v i x
def col {n d l : ℕ} (j : Fin l) (v : State n d l) : Vect n d := fun i => v i j

section
variable {n d m l : ℕ} [NeZero d] [NeZero m]

def idealStep (b : Code n d) (c : C) (a : B) (t : K) (v : Vect n d) :
    Vect n d := fun i x =>
  loc b x (orient c a) t (view (x + (stepZ c : Place n)) v) i

def leak (c : C) (w : Mood m) : Prop := (orient c w.1).2.1=6 ∧ w.2=0

def errVal {n d : ℕ} (a : B) (v : Vect n d) : K :=
  a.2.2 * ∑ x, v (a.1+1) x 0

def injectErr (n d : ℕ) (a : B) (r : K) : Vect n d :=
  fun i _ k => if i=a.1 ∧ k=0 then r else 0

def realStep (b : Code n d) (c : C) (w : Mood m) (t : K) (v : Vect n d) :
    Vect n d :=
  idealStep b c w.1 t v + if leak c w then injectErr n d (orient c w.1)
    (errVal (orient c w.1) v) else 0

theorem loc_add (b : Code n d) (x : Place n) (a : B) (s t : K) (v w : Point d) :
    loc b x a (s+t) (v+w) = loc b x a s v + loc b x a t w := by
  unfold loc
  split
  · by_cases h : x=0
    · ext i; by_cases e : i=0 <;> simp [h,Act.tr,bump,e] <;> abel
    simp [h,Act.tr,Act.zero]
  ext i; by_cases e : i=a.1 <;> simp [cyc,elem,e,Act.tr,smul_add] <;> abel

theorem ideal_add (b : Code n d) (c : C) (a : B) (s t : K) (v w : Vect n d) :
    idealStep b c a (s+t) (v+w) = idealStep b c a s v + idealStep b c a t w := by
  funext i x
  exact congrFun (loc_add b x (orient c a) s t
    (view (x+(stepZ c : Place n)) v) (view (x+(stepZ c : Place n)) w)) i

theorem real_add (b : Code n d) (c : C) (a : Mood m) (s t : K) (v w : Vect n d) :
    realStep b c a (s+t) (v+w) = realStep b c a s v + realStep b c a t w := by
  simp only [realStep,ideal_add]
  split
  · have e (r : B) : injectErr n d r (errVal r (v+w)) =
        injectErr n d r (errVal r v) + injectErr n d r (errVal r w) := by
      ext; simp [injectErr,errVal,sum_add_distrib,mul_add]; split <;> simp
    rw [e]; abel
  simp

theorem core_at (b : Code n d) (q : Q) (hq : q ≠ 6) (v : World n d) (x : Place n) :
    coreOp b q v x = unitOp b x q (v x) := by
  have h : ∀ q : Q, q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by decide
  rcases h q with e|e|e|e|e|e|e <;> subst q <;>
    first | contradiction | simp +decide [coreOp,unitOp,little,mask,liftLin]

theorem active_real (b : Code n d) (w : Mood m) (t : Bits l) (v : State n d l) (j : Fin l) :
    col j (active b w t v) = realStep b 1 w (t j) (col j v) := by
  obtain ⟨⟨i,q,r⟩,z⟩ := w
  by_cases h : q=5
  · subst q
    funext k x a
    by_cases e : k=0 <;> by_cases g : x=0 <;>
      simp +decide [col,active,Act.tr,bump,pulse,realStep,idealStep,leak,loc,stepZ,orient,view,e,g,pin]
  by_cases hq : q=6
  · subst q
    funext k x a
    by_cases e : k=i <;> by_cases g : z=0 <;> by_cases u : a=0 <;>
      simp +decide [col,active,Act.tr,shear,cyc,elem,realStep,idealStep,leak,loc,stepZ,
        orient,view,e,g,u,injectErr,errVal,liftLin,coreOp,share,unitOp,little]
  funext k x
  by_cases e : k=i <;>
    simp +decide [col,active,Act.tr,shear,cyc,elem,realStep,idealStep,leak,loc,stepZ,
      orient,view,h,hq,e,liftLin,core_at b q hq]

theorem active_signed (b : Code n d) (w : Mood m) (t : Bits l) :
    (active b (-w) (-t))⁻¹ = active b (orient (-1) w.1,w.2) t := by
  obtain ⟨⟨i,q,r⟩,z⟩ := w
  by_cases a : -q=5
  · ext; simp +decide [active,orient,a,Act.tr]
  by_cases d : -q=6 ∧ z ≠ 0
  · simp +decide [active,orient,a,d]
  ext; simp +decide [active,orient,a,d,shear,Act.tr]

theorem play_real (b : Code n d) (c : C) (w : Mood m) (t : Bits l) (v : State n d l) (j : Fin l) :
    col j (play b (c,w,t) v) = realStep b c w (t j) (col j v) := by
  have h : ∀ c : C, c=1 ∨ c= -1 ∨ c=2 ∨ c= -2 ∨ c=0 := by decide
  rcases h c with e|e|e|e|e <;> subst c
  · simp [play,active_real]
  · simp +decide [play,active_signed]
    rw [active_real]
    simp +decide [realStep,idealStep,leak,orient,stepZ]
    funext i x; simp +decide [idealStep,orient,stepZ]
  all_goals
    funext k x
    simp +decide [col,play,realStep,idealStep,leak,loc,stepZ,orient,view,slide,Act.tr,
      cyc,elem,sub_eq_add_neg]
end

def walk {G A : Type*} [Monoid G] (g : A → G) :
    {h : ℕ} → Path h A → G
  | 0,_ => 1
  | _+1,u => g (u 0) * walk g (tail u)

section
variable {n d m l h : ℕ} [NeZero d] [NeZero m]

def output (b : Code n d) : {h : ℕ} → Path h C → Path h (Mood m) →
    Path h K → Vect n d → Vect n d
  | 0,_,_,_,v => v
  | _+1,c,w,t,v =>
    realStep b (c 0) (w 0) (t 0) (output b (tail c) (tail w) (tail t) v)

def signal (b : Code n d) (c : Path h C) (w : Path h (Mood m)) (t : Path h K) :=
  output b c w t 0

def ideal (b : Code n d) : {h : ℕ} → Path h C → Path h (Mood m) →
    Path h K → Vect n d
  | 0,_,_,_ => 0
  | _+1,c,w,t =>
    idealStep b (c 0) (w 0).1 (t 0) (ideal b (tail c) (tail w) (tail t))

def synth (b : Code n d) (c : Path h C) (w : Path h (Mood m)) (t : Path h (Bits l)) :=
  walk (gateG b) (fun i => (c i,w i,t i))

theorem watch (b : Code n d) (c : Path h C) (w : Path h (Mood m)) (t : Path h (Bits l))
    (v : State n d l) (j : Fin l) :
    col j ((synth b c w t).val.1 v) = output b c w (fun i => t i j) (col j v) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change col j (play b (c 0,w 0,t 0) ((synth b (tail c) (tail w) (tail t)).val.1 v)) = _
    rw [play_real,ih,output]; rfl

theorem output_add (b : Code n d) (c : Path h C) (w : Path h (Mood m)) (s t : Path h K)
    (v u : Vect n d) : output b c w (s+t) (v+u) = output b c w s v + output b c w t u := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [output, Pi.add_apply]
    rw [show tail (s+t) = tail s+tail t by rfl, ih,real_add]

theorem signal_add (b : Code n d) (c : Path h C) (w : Path h (Mood m)) (s t : Path h K) :
    signal b c w (s+t) = signal b c w s + signal b c w t := by
  simpa [signal] using output_add b c w s t 0 0

theorem ideal_additive (b : Code n d) (c : Path h C) (w : Path h (Mood m)) (s t : Path h K) :
    ideal b c w (s+t) = ideal b c w s + ideal b c w t := by
  induction h with
  | zero => simp [ideal]
  | succ h ih =>
    simp only [ideal,Pi.add_apply]
    rw [show tail (s+t) = tail s+tail t by rfl, ih,ideal_add]

theorem ideal_zero (b : Code n d) (c : Path h C) (w : Path h (Mood m)) :
    ideal b c w 0 = 0 := by
  simpa using (ideal_additive b c w 0 0).symm

def collected (l : ℕ) (b : Code n d) (c : Path h C) (w : Path h (Mood m))
    (t : Path h (Bits l)) (j : Fin l) := signal b c w (fun i => t i j)

theorem collected_info (b : Code n d) (c : Path h C) (w : Path h (Mood m)) :
    info (collected l b c w) = (l:ℝ)*info (signal b c w) := by
  let e : (Fin l → Set.range (signal b c w)) ≃ Set.range (collected l b c w) := {
    toFun p := ⟨fun j => (p j).val,by
      choose t ht using fun j => (p j).property
      exact ⟨fun i j => t j i,funext ht⟩⟩
    invFun p := fun j => ⟨p.val j,by
      rcases p with ⟨_,t,rfl⟩
      exact ⟨fun i => t i j,rfl⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [info,info,size_eq,size_eq, ← Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Real.log_pow]

theorem track (b : Code n d) (c : Path h C) (w : Path h (Mood m))
    (t : Path h (Bits l)) (v : State n d l) (j : Fin l) :
    col j ((synth b c w t).val.1 v) =
    output b c w 0 (col j v) + collected l b c w t j := by
  rw [watch]
  simpa [collected,signal] using output_add b c w 0 (fun i => t i j) (col j v) 0

theorem synth_size (b : Code n d) (c : Path h C) (w : Path h (Mood m)) :
    info (synth (l := l) b c w) ≤ (l:ℝ)*info (signal b c w) +
      Real.log (Fintype.card (Tag m l)) := by
  let r := fun t : Path h (Bits l) => Multiplicative.toAdd (synth b c w t).val.2
  rw [← collected_info]
  refine (info_pair _ _ r ?_).trans (add_le_add le_rfl (info_max' r))
  intro t u ht hq
  apply Subtype.ext
  apply Prod.ext _ (Multiplicative.toAdd.injective hq)
  apply Equiv.ext
  intro v
  funext i j
  have e := track b c w t v j
  rw [ht,← track] at e
  exact congrFun e i

theorem synth_atom (b : Code n d) (c : Path h C) (w : Path h (Mood m)) (y : Town b m l) :
    mass (synth b c w) y ≤ Real.exp (-(l:ℝ)*info (signal b c w)) := by
  by_cases h : y ∈ Set.range (synth b c w)
  · obtain ⟨t,rfl⟩ := h
    rw [neg_mul,← collected_info]
    have add : ∀ a e, collected l b c w (a+e) = collected l b c w a + collected l b c w e :=
      fun a e => funext fun j => signal_add b c w (fun i => a i j) (fun i => e i j)
    rw [← mass_flat add t]
    apply av_mono
    intro u
    split
    next hu =>
      have e : collected l b c w u = collected l b c w t := by
        funext j
        have hh := track b c w u 0 j
        rw [hu,track] at hh
        exact (add_left_cancel hh).symm
      rw [if_pos e]
    split <;> norm_num
  have e : ∀ t, synth b c w t ≠ y := fun t e => h ⟨t,e⟩
  simpa [mass,e] using (Real.exp_pos (-(l:ℝ)*info (signal b c w))).le
end

section
variable {n d m h : ℕ} [NeZero d] [NeZero m]

def damage : {h : ℕ} → Path h C → Path h (Mood m) → ℝ
  | 0,_,_ => 0
  | _+1,c,w => damage (tail c) (tail w) +
    if leak (c 0) (w 0) then Real.log 1009 else 0

def delta (b : Code n d) (c : Path h C) (w : Path h (Mood m)) (t : Path h K) :=
  signal b c w t - ideal b c w t

theorem delta_rec (b : Code n d) (c : Path (h+1) C) (w : Path (h+1) (Mood m))
    (t : Path (h+1) K) :
    delta b c w t =
      idealStep b (c 0) (w 0).1 0 (delta b (tail c) (tail w) (tail t)) +
       if leak (c 0) (w 0) then injectErr n d (orient (c 0) (w 0).1)
          (errVal (orient (c 0) (w 0).1) (signal b (tail c) (tail w) (tail t))) else 0 := by
  let u := signal b (tail c) (tail w) (tail t)
  let v := ideal b (tail c) (tail w) (tail t)
  have e := ideal_add b (c 0) (w 0).1 0 (t 0) (u-v) v
  rw [zero_add,sub_add_cancel] at e
  change realStep b (c 0) (w 0) (t 0) u - idealStep b (c 0) (w 0).1 (t 0) v = _
  rw [realStep,e]
  change _ = idealStep b (c 0) (w 0).1 0 (u-v) + _
  unfold u; abel

theorem info_via {X Y Z W : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [Nonempty X] [Nonempty Y] (f : X → Z) (g : Y → W) (p : X → Y)
    (h : ∀ x y, g (p x) = g (p y) → f x = f y) : info f ≤ info g := by
  have a := info_le f (fun x => Set.rangeFactorization g (p x))
    (fun x y e => h x y (congrArg Subtype.val e))
  rw [← size_eq] at a
  exact a

theorem delta_bound (b : Code n d) (c : Path h C) (w : Path h (Mood m)) :
    info (delta b c w) ≤ damage c w := by
  induction h with
  | zero => simpa [damage,Path] using info_max (delta b c w)
  | succ h ih =>
    let g := fun t : Path (h+1) K => delta b (tail c) (tail w) (tail t)
    have e : info g ≤ damage (tail c) (tail w) := by
      refine le_trans ?_ (ih (tail c) (tail w))
      exact info_via g _ tail fun _ _ e => e
    rw [damage]
    split
    next hl =>
      let r := fun t : Path (h+1) K => errVal (orient (c 0) (w 0).1)
        (signal b (tail c) (tail w) (tail t))
      have hr : info r ≤ Real.log 1009 := by simpa [K,ZMod.card] using info_max' r
      refine (info_pair _ g r ?_).trans (add_le_add e hr)
      intro x y hx hy
      unfold g at hx
      unfold r at hy
      rw [delta_rec,delta_rec,if_pos hl,if_pos hl,hx,hy]
    next hl =>
      rw [add_zero]
      refine le_trans ?_ e
      refine info_via _ g id ?_
      intro x y he
      change g x = g y at he; unfold g at he
      rw [delta_rec,delta_rec,if_neg hl,if_neg hl,he]

theorem damage_bound (b : Code n d) (c : Path h C) (w : Path h (Mood m)) :
    |info (signal b c w) - info (ideal b c w)| ≤ damage c w := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    refine (info_pair _ (ideal b c w) (delta b c w) ?_).trans
      (add_le_add le_rfl (delta_bound b c w))
    intro x y he h
    unfold delta at h; rw [he] at h; exact sub_left_inj.mp h
  rw [sub_le_iff_le_add']
  refine (info_pair _ (signal b c w) (delta b c w) ?_).trans
    (add_le_add le_rfl (delta_bound b c w))
  intro x y he h
  unfold delta at h; rw [he] at h; exact sub_right_inj.mp h
end

section
variable {n d m h : ℕ} [NeZero d] [NeZero m]

def recorded (b : Code n d) (c : Path h C) (w : Path h (Mood m)) (x : Place n) (t : Path h K) :=
  view x (ideal b c w t)

theorem recorded_succ (b : Code n d) (c : Path (h+1) C) (w : Path (h+1) (Mood m))
    (x : Place n) (t : Path (h+1) K) :
    recorded b c w x t = loc b x (orient (c 0) (w 0).1) (t 0)
      (recorded b (tail c) (tail w) (x + (stepZ (c 0) : Place n)) (tail t)) := rfl

theorem recorded_join (b : Code n d) (c : Path h C) (w : Path h (Mood m))
    (p : Place n → Path h K) :
    ∃ t, ∀ x, recorded b c w x t = recorded b c w x (p x) := by
  induction h with
  | zero => exact ⟨0,fun _ => rfl⟩
  | succ h ih =>
    obtain ⟨s,hs⟩ := ih (tail c) (tail w) (fun x => tail (p (x-(stepZ (c 0) : Place n))))
    refine ⟨cons (p 0 0) s,?_⟩
    intro x
    rw [recorded_succ,recorded_succ,tail_cons,head_cons,hs,add_sub_cancel_right]
    by_cases hx : x=0
    · subst x; rfl
    simp [loc,hx]

theorem recorded_info (b : Code n d) (c : Path h C) (w : Path h (Mood m)) :
    info (ideal b c w) = ∑ x, info (recorded b c w x) := by
  let a : Set.range (ideal b c w) → ∀ x, Set.range (recorded b c w x) :=
    fun y x => ⟨view x y.val,by rcases y with ⟨_,t,rfl⟩; exact ⟨t,rfl⟩⟩
  have ha : Bijective a := by
    constructor
    · intro x y e
      apply Subtype.ext
      funext i j
      exact congrFun (congrArg Subtype.val (congrFun e j)) i
    intro y
    choose p hp using fun j => (y j).property
    obtain ⟨t,ht⟩ := recorded_join b c w p
    exact ⟨⟨_,Set.mem_range_self t⟩,funext fun x => Subtype.ext ((ht x).trans (hp x))⟩
  simp only [info,size_eq]
  rw [Fintype.card_congr (Equiv.ofBijective _ ha), Fintype.card_pi, Nat.cast_prod,
    Real.log_prod]
  intro x _
  simpa only [size_eq] using (size_pos (recorded b c w x)).ne'

theorem recorded_add (b : Code n d) (c : Path h C) (w : Path h (Mood m))
    (x : Place n) (s t : Path h K) :
    recorded b c w x (s+t) = recorded b c w x s + recorded b c w x t := by
  unfold recorded; rw [ideal_additive]; rfl
end

def visits {n : ℕ} : {h : ℕ} → Path h C → Place n → ℕ
  | 0,_,_ => 0
  | _+1,c,x => visits (tail c) (x+(stepZ (c 0) : Place n)) +
      if c 0=1 ∧ x=0 then 1 else 0

section
variable {n d m h : ℕ} [NeZero d] [NeZero m]

def expect (b : Code n d) (m : ℕ) [NeZero m] (c : Path h C) (x : Place n)
    (f : Point d → ℝ) :=
  av fun w : Path h (Mood m) => av fun t => f (recorded b c w x t)

def trans (b : Code n d) (x : Place n) (c : C) (a : B × K) : Point d → Point d :=
  loc b x (orient c a.1) a.2

theorem expect_rec (b : Code n d) (c : Path (h+1) C) (x : Place n) (f : Point d → ℝ) :
    expect b m c x f =
      expect b m (tail c) (x + (stepZ (c 0) : Place n)) (push (trans b x (c 0)) f) := by
  unfold expect
  rw [av_cons]
  simp_rw [av_cons (I := K),recorded_succ,head_cons,tail_cons]
  rw [av_prod]
  simp only [av_const]
  rw [av_swap]
  apply av_congr
  intro w
  simp_rw [av_swap (I := K) (J := Path h K)]
  rw [av_swap]
  apply av_congr
  intro t
  unfold push
  rw [av_prod (I:=B) (J:=K)]
  rfl

theorem push_zero {X I : Type*} [Fintype X] [Fintype I] [Nonempty I] (a : I → X → X)
    (ha : ∀ i, Bijective (a i)) (f : X → ℝ) (h : ∑ x, f x = 0) :
    ∑ x, push a f x = 0 := by
  simp only [push,← av_sum]
  have e (i : I) : (∑ x, f (a i x)) = 0 :=
    (Equiv.sum_comp (Equiv.ofBijective _ (ha i)) f).trans h
  simp [e]

def speed := slotRate/4

theorem speed_bounds : 0 < speed ∧ speed ≤ 1/8 := by
  unfold speed
  exact ⟨by linarith [slotRate_bounds.1], by linarith [slotRate_bounds.2]⟩

theorem expect_bound (b : Code n d) (c : Path h C) (x : Place n) (f : Point d → ℝ)
    (hf : ∑ y, f y = 0) :
    ∃ g : Point d → ℝ, ∑ y, g y = 0 ∧ expect b m c x f = g 0 ∧
      g ⬝ᵥ g ≤ Real.exp (-(4*speed)*(visits c x : ℝ)) * (f ⬝ᵥ f) := by
  induction h generalizing x f with
  | zero => exact ⟨f,hf,by simp [expect,recorded,ideal,show view x (0 : Vect n d) = 0 from rfl],by simp [visits]⟩
  | succ h ih =>
    let a := trans b x (c 0)
    have ha : ∀ i, Bijective (a i) := fun _ => Equiv.bijective _
    obtain ⟨g,hg,eg,ng⟩ := ih (tail c) (x + (stepZ (c 0) : Place n)) (push a f)
      (push_zero a ha f hf)
    refine ⟨g,hg, (expect_rec _ _ _ _).trans eg, ng.trans ?_⟩
    rw [visits,Nat.cast_add,mul_add,Real.exp_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    split
    next hc =>
      have e : a = fun r : B × K => (loc b 0 r.1 r.2 : Point d → Point d) := by
        ext; simp [a,trans,hc,orient]
      rw [e,Nat.cast_one,mul_one]
      exact (slot_gap b f hf).trans (mul_le_mul_of_nonneg_right
        (by unfold speed; linarith [Real.add_one_le_exp (-(4*(slotRate/4)))]) (nn _))
    rw [Nat.cast_zero,mul_zero,Real.exp_zero,one_mul]
    exact sub_nonneg.mp (loss_nn a ha f)
end

section
variable {X : Type*} [Fintype X] [Nonempty X]

def white (x : X) : ℝ := (Fintype.card X : ℝ)⁻¹
def meanFree (x : X) (y : X) : ℝ := (if y=x then 1 else 0) - white x

theorem white_zero (x : X) : ∑ y, meanFree x y = 0 := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [meanFree,white,sum_sub_distrib,h]

theorem eval_zero (x : X) (g : X → ℝ) (hg : ∑ y, g y = 0) : g ⬝ᵥ meanFree x = g x := by
  simp [meanFree,dotProduct,mul_sub,sum_sub_distrib,← sum_mul,hg]

theorem eval_cs (x : X) (g : X → ℝ) (hg : ∑ y, g y = 0)
    {r : ℝ} (hr : 0 ≤ r) (h : g ⬝ᵥ g ≤ r^2 * (meanFree x ⬝ᵥ meanFree x)) :
    g x ≤ r * (1-white x) := by
  have ha := nn (meanFree x)
  have eq : meanFree x ⬝ᵥ meanFree x = 1-white x := by
    rw [eval_zero _ _ (white_zero x),meanFree,if_pos rfl]
  have b := (cs g (meanFree x)).trans (mul_le_mul_of_nonneg_right h ha)
  rw [eval_zero _ _ hg] at b
  rw [← eq]
  nlinarith [mul_nonneg hr ha]

theorem exp_mean (f : X → ℝ) : Real.exp (av f) ≤ av fun i => Real.exp (f i) := by
  have h (i : X) : (f i-av f+1)*Real.exp (av f) ≤ Real.exp (f i) := by
    exact (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (f i - av f)) (Real.exp_pos (av f)).le).trans_eq (by rw [←Real.exp_add,sub_add_cancel])
  have e := av_mono h
  rw [av_mul',av_add,av_sub,av_const,av_const,sub_self,zero_add,one_mul] at e
  exact e
end

section
variable {n d m h : ℕ} [NeZero d] [NeZero m]

theorem pt_card (d : ℕ) [NeZero d] : Fintype.card (Point d) = 1009^(d*3) := by
  simp [Point,Row,W,F,K,Fintype.card_fun,ZMod.card,pow_mul]

theorem white_small {x : ℝ} (hx : 0 ≤ x) (hd : x ≤ d) :
    2 * white (0 : Point d) ≤ Real.exp (-speed*x) := by
  have dp : 1 ≤ d := NeZero.pos d
  have e : Real.exp speed ≤ 1009 := by
    have h := Real.exp_le_exp.mpr (show speed ≤ 1 by linarith [speed_bounds.2])
    linarith [Real.exp_one_lt_d9]
  have ee : Real.exp (speed*x) ≤ (1009:ℝ)^d := by
    calc
      _ ≤ Real.exp (d * speed) :=
        Real.exp_le_exp.mpr (by nlinarith [speed_bounds.1])
      _ = Real.exp speed ^ d := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le e d
  have a : (2:ℝ) ≤ 1009^(2*d) :=
    (by norm_num : (2:ℝ) ≤ 1009^1).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [white,pt_card,neg_mul,Real.exp_neg]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← div_eq_mul_inv, le_inv_comm₀ (by positivity) (by positivity), inv_div,
    le_div_iff₀ (by positivity)]
  rw [show d*3=d+2*d by omega,pow_add]
  exact mul_le_mul ee a (by norm_num) (by positivity)

set_option maxHeartbeats 800000 in
theorem point_est (b : Code n d) (c : Path h C) (x : Place n) :
    speed * (min (visits c x) d : ℕ) ≤
      av fun w : Path h (Mood m) => info (recorded b c w x) := by
  let v := visits c x
  let z : ℝ := (min v d : ℕ)
  let q := white (0 : Point d)
  let r := Real.exp (-speed*z)
  have zp : 0 ≤ z := by unfold z; positivity
  have zd : z ≤ d := by unfold z; exact_mod_cast min_le_right _ _
  have zv : z ≤ v := by unfold z; exact_mod_cast min_le_left _ _
  have hr : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [speed_bounds.1])
  have qr : 2*q ≤ r := white_small zp zd
  have qp : 0 ≤ q := by unfold q white; positivity
  obtain ⟨g,hg,e,ng⟩ := expect_bound (m:=m) b c x (meanFree 0) (white_zero 0)
  have g0 := eval_cs 0 g hg (r:=r^2) (by positivity) (ng.trans
    (mul_le_mul_of_nonneg_right (by
      unfold r
      rw [sq,sq,← Real.exp_add,← Real.exp_add, Real.exp_le_exp]
      change -(4*speed)*(v:ℝ) ≤ _
      nlinarith [speed_bounds.1]) (nn _)))
  have hq : g 0 + q ≤ r := by
    change g 0 ≤ r^2 * (1-q) at g0
    have h1 : q * (1+r) ≤ r := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hr)]
  let f := fun w : Path h (Mood m) => info (recorded b c w x)
  have hh : (av fun w => Real.exp (-f w)) ≤ r := by
    have hq' : expect b m c x (meanFree 0) + q ≤ r := e.symm ▸ hq
    have hq'' (w : Path h (Mood m)) :
        (av fun t => meanFree 0 (recorded b c w x t)) = Real.exp (-f w) - q := by
      simp only [meanFree,av_sub,av_const]
      have he := mass_zero (recorded_add b c w x)
      unfold mass at he
      simp only [f,q]
      rw [← he]
    simp only [expect,hq'',av_sub,av_const,sub_add_cancel] at hq'
    exact hq'
  have le := (exp_mean fun w => -f w).trans hh
  have neg : (av fun w => -f w) = -av f := by simp [av, sum_neg_distrib,neg_div]
  rw [neg] at le
  change speed*z ≤ av f
  exact neg_le_neg_iff.mp (by rw [← neg_mul]; exact Real.exp_le_exp.mp le)
end

theorem coin (f : C → ℝ) :
    av f = (f 0 + f 1 + f (-1) + f 2 + f (-2))/5 := by
  have h : (univ : Finset C) = {0,1,-1,2,-2} := by decide
  simp +decide [av,h,C,ZMod.card]
  ring

def pos : {h : ℕ} → Path h C → ℤ
  | 0,_ => 0
  | _+1,c => stepZ (c 0)+pos (tail c)

theorem second {h : ℕ} : (av fun c : Path h C => (pos c : ℝ)^2) = (h:ℝ)*2/5 := by
  induction h with
  | zero => simp [pos]
  | succ h ih =>
    rw [av_cons,av_swap]
    have eq (u : Path h C) :
        (av fun a => (pos (cons a u) : ℝ)^2) = (pos u:ℝ)^2 + 2/5 := by
      rw [coin]
      simp +decide [pos,stepZ]
      ring
    simp_rw [eq,av_add,av_const,ih,Nat.cast_succ]
    ring

theorem tanaka_step (x : ℤ) :
    av (fun c => |((x+stepZ c : ℤ):ℝ)|) =
    |(x:ℝ)| + if x=0 then 2/5 else 0 := by
  rw [coin]
  simp +decide [stepZ]
  rcases lt_trichotomy x 0 with h|h|h
  · have hx : (x:ℝ) ≤ -1 := by exact_mod_cast (by omega : x ≤ -1)
    simp [h.ne,abs_of_nonpos (show (x:ℝ) ≤ 0 by linarith),
      abs_of_nonpos (show (x:ℝ)+1 ≤ 0 by linarith),
      abs_of_nonpos (show (x:ℝ)+ -1 ≤ 0 by linarith)]
    ring
  · simp [h]; norm_num
  · have hx : 1 ≤ (x:ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    simp [h.ne',abs_of_nonneg (show 0 ≤ (x:ℝ) by linarith),
      abs_of_nonneg (show 0 ≤ (x:ℝ)+1 by linarith),
      abs_of_nonneg (show 0 ≤ (x:ℝ)+ -1 by linarith)]
    ring

section
variable {n h : ℕ}

theorem unwrapped (z : ℤ) (hz : |z| ≤ (n : ℤ)) :
    ((z : Place n) = 0) ↔ z = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hd
    by_contra h
    have hi := Int.le_of_dvd (abs_pos.mpr h) (show ((2*n+1:ℕ):ℤ) ∣ |z| by rcases le_total 0 z with h|h; simpa [abs_of_nonneg h] using hd; simpa [abs_of_nonpos h] using hd)
    omega
  · intro h; rw [h]; exact dvd_zero _

theorem tanaka (z : ℤ) (hz : |z| + h ≤ (n : ℤ)) :
    2 * (av fun c : Path h C => (visits c (z:Place n) : ℝ)) =
      (av fun c : Path h C => |(↑(z+pos c) : ℝ)|) - |(z:ℝ)| := by
  induction h generalizing z with
  | zero => simp [visits,pos]
  | succ h ih =>
    have ih' (a : C) : 2 * (av fun c : Path h C =>
        (visits c ((z:Place n)+(stepZ a:Place n)) : ℝ)) =
        (av fun c : Path h C => |(↑(z+(stepZ a+pos c)) : ℝ)|) - |(↑(z+stepZ a):ℝ)| := by
      simp only [← Int.cast_add,← add_assoc]
      apply ih
      have ha : |stepZ a| ≤ 1 := by unfold stepZ; split_ifs <;> norm_num
      have hu := abs_add_le z (stepZ a)
      omega
    have eq : av (fun a : C => (if a=1 ∧ (z:Place n)=0 then (1:ℝ) else 0)) =
        if z=0 then 1/5 else 0 := by
      rw [coin]
      by_cases h : z=0 <;> simp +decide [unwrapped z (show |z| ≤ n by omega),h]
    rw [av_cons, av_cons (fun c : Path (h+1) C => |(↑(z+pos c):ℝ)|)]
    simp only [visits,pos,head_cons,tail_cons,Nat.cast_add, Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      av_add,av_const,eq]
    have e := av_congr ih'
    rw [av_mul,av_sub,tanaka_step] at e
    split at e <;> simp_all only [if_true,if_false] <;> grind

theorem visits0 {k : ℕ} (hn : h ≤ k^2) :
    2 * (av fun c : Path h C => (visits c (0:Place (k^2)) : ℝ)) ≤ k := by
  have hi := tanaka (n:=k^2) (h:=h) 0 (by simp only [abs_zero,zero_add]; exact_mod_cast hn)
  simp only [Int.cast_zero,zero_add,abs_zero,sub_zero] at hi
  rw [hi]
  have hv := av_sq (fun c : Path h C => |(pos c:ℝ)|)
  simp only [sq_abs,second] at hv
  have e : (h:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hn
  nlinarith

def total (n : ℕ) (c : Path h C) := ∑ x : Place n, (visits c x : ℝ)
def squares (n : ℕ) (c : Path h C) := ∑ x : Place n, (visits c x : ℝ)^2

theorem total_cons (n : ℕ) (c : C) (u : Path h C) :
    total n (cons c u) = total n u + if c=1 then 1 else 0 := by
  have e := Equiv.sum_comp (Equiv.addRight (stepZ c : Place n)) fun x => (visits u x : ℝ)
  simp only [total,visits,head_cons,tail_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,sum_add_distrib]
  rw [show (∑ x : Place n, (visits u (x+(stepZ c:Place n)) : ℝ)) = _ from e]
  by_cases h : c=1 <;> simp [h]

theorem square_cons (n : ℕ) (c : C) (u : Path h C) :
    squares n (cons c u) = squares n u +
      if c=1 then 2*(visits u (0:Place n):ℝ)+1 else 0 := by
  have e := Equiv.sum_comp (Equiv.addRight (stepZ c : Place n)) fun x => (visits u x : ℝ)^2
  by_cases h : c=1
  · subst c
    have ee (x : Place n) : (visits (cons 1 u) x:ℝ)^2 =
        (visits u x:ℝ)^2 + if x=0 then 2*(visits u (0:Place n):ℝ)+1 else 0 := by
      by_cases hx : x=0 <;> simp +decide [visits,hx,stepZ] <;> ring
    simp [squares,ee,sum_add_distrib]
  simp only [squares,visits,head_cons,tail_cons,h,false_and,if_false,add_zero]
  exact e
end

theorem avg_total (n h : ℕ) : av (fun c : Path h C => total n c) = h/5 := by
  induction h with
  | zero => simp [total,visits]
  | succ h ih =>
    rw [av_cons,av_swap]
    have e (u : Path h C) : (av fun a => total n (cons a u)) = total n u + 1/5 := by
      rw [coin]; simp +decide [total_cons]; ring
    simp_rw [e,av_add,av_const,ih,Nat.cast_succ]
    ring

theorem avg_squares (k h : ℕ) (hh : h ≤ k^2) :
    av (fun c : Path h C => squares (k^2) c) ≤ (k+1:ℝ)*h/5 := by
  induction h with
  | zero => simp [squares,visits]
  | succ h ih =>
    rw [av_cons,av_swap]
    have e (u : Path h C) : (av fun a => squares (k^2) (cons a u)) =
        squares (k^2) u + (1/5)*(2*(visits u (0:Place (k^2)):ℝ)+1) := by
      rw [coin]; simp +decide [square_cons]; ring
    simp_rw [e,av_add,av_mul,av_add,av_mul,av_const,Nat.cast_succ]
    have hh' := Nat.le_of_succ_le hh
    linarith [ih hh', visits0 hh']

theorem avg_ideal (k m : ℕ) [NeZero m] [NeZero (2*k)] (b : Code (k^2) (2*k)) :
    speed * (k:ℝ)^2 / 10 ≤ av fun c : Path (k^2) C =>
      av fun w : Path (k^2) (Mood m) => info (ideal b c w) := by
  have hp : (0:ℝ) < k := by
    have : 2*k ≠ 0 := NeZero.ne _
    exact_mod_cast (by omega : 0 < k)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 0 < k from by exact_mod_cast hp)
  let L := fun c : Path (k^2) C => ∑ x : Place (k^2), (min (visits c x) (2*k) : ℕ) * (1:ℝ)
  have a (c : Path (k^2) C) :
      8*(k:ℝ)*total (k^2) c ≤ 8*(k:ℝ)*L c + squares (k^2) c := by
    unfold L total squares
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases e : visits c x ≤ 2*k
    · rw [min_eq_left e, mul_one]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [min_eq_right (le_of_not_ge e),Nat.cast_mul,Nat.cast_ofNat,mul_one]
    nlinarith [sq_nonneg ((visits c x:ℝ)-4*k)]
  have z := av_mono a
  rw [av_mul,av_add,av_mul,avg_total,Nat.cast_pow] at z
  have y := avg_squares k (k^2) le_rfl
  rw [Nat.cast_pow] at y
  have est : (k:ℝ)^2/10 ≤ av L := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (k:ℝ))]
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left est speed_bounds.1.le).trans ?_
  rw [← av_mul]
  apply av_mono
  intro c
  simp only [L,mul_one,mul_sum,recorded_info,av_sum]
  exact sum_le_sum fun x _ => point_est b c x

def trapped (r : ℕ) : {h : ℕ} → Path h C → ℤ → Prop
  | 0,_,x => |x| < (r:ℤ)
  | _+1,c,x => |x| < (r:ℤ) ∧ trapped r (tail c) (x + stepZ (c 0))

def bell (r : ℕ) (x : ℤ) : ℝ := if |x| < (r:ℤ) then ((r:ℝ)^2-(x:ℝ)^2)^2 else 0

theorem bell_nn (r : ℕ) (x : ℤ) : 0 ≤ bell r x := by
  unfold bell; split <;> positivity

theorem bell_small (r : ℕ) (x : ℤ) : bell r x ≤ (r:ℝ)^4 := by
  unfold bell
  split
  next h =>
    have h' : |(x:ℝ)| < r := by exact_mod_cast h
    have e : (x:ℝ)^2 ≤ (r:ℝ)^2 := by nlinarith [sq_abs (x:ℝ),abs_nonneg (x:ℝ)]
    nlinarith [mul_nonneg (sq_nonneg (x:ℝ)) (sub_nonneg.mpr e),
      mul_nonneg (sq_nonneg (x:ℝ)) (sq_nonneg (r:ℝ))]
  positivity

theorem bell_closed {r : ℕ} {x : ℤ} (h : |x| ≤ (r:ℤ)) :
    bell r x = ((r:ℝ)^2-(x:ℝ)^2)^2 := by
  unfold bell
  split
  · rfl
  next he =>
    have eq : |(x:ℝ)| = r := by exact_mod_cast (h.antisymm (le_of_not_gt he))
    rw [← eq,sq_abs,sub_self]; norm_num

theorem reflect_exp {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 1/2) : Real.exp (-(2*z)) ≤ 1-z := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (Real.add_one_le_exp (2*z)))
    (show 0 ≤ 1-z by linarith), mul_nonneg (show 0 ≤ 1-2*z by linarith)
      (by linarith : 0 ≤ z)]

theorem bell_step (r : ℕ) (hr : 2 ≤ r) (x : ℤ) (hx : |x| < (r:ℤ)) :
    Real.exp (-(2*(2/(r:ℝ)^2))) * bell r x ≤ av fun c => bell r (x + stepZ c) := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have e := reflect_exp (z:=2/(r:ℝ)^2) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith)
  refine (mul_le_mul_of_nonneg_right e (bell_nn _ _)).trans ?_
  rw [coin]
  simp +decide only [stepZ,ite_true,ite_false, add_zero]
  rw [bell_closed hx.le, bell_closed (show |x+(1:ℤ)| ≤ r by rw [abs_le]; rw [abs_lt] at hx; omega),
    bell_closed (show |x+(-1:ℤ)| ≤ r by rw [abs_le]; rw [abs_lt] at hx; omega)]
  push_cast
  field_simp
  nlinarith [sq_nonneg ((r:ℝ)^2 - (x:ℝ)^2), sq_nonneg ((r:ℝ)^2), sq_nonneg ((x:ℝ)^2)]

theorem trap_aux (r : ℕ) (hr : 2 ≤ r) (h : ℕ) (x : ℤ) :
    Real.exp (-(2*(2/(r:ℝ)^2)) * h) * bell r x ≤
      av fun c : Path h C => if trapped r c x then (r:ℝ)^4 else 0 := by
  induction h generalizing x with
  | zero =>
    by_cases hx : |x| < (r:ℤ)
    · simpa [trapped,hx] using bell_small r x
    simp [trapped,hx,bell]
  | succ h ih =>
    by_cases hx : |x| < (r:ℤ)
    · rw [av_cons]
      simp only [trapped,head_cons,tail_cons,hx,true_and,Nat.cast_succ,mul_add,mul_one,
        Real.exp_add,mul_assoc]
      refine (mul_le_mul_of_nonneg_left (bell_step r hr x hx) (Real.exp_pos _).le).trans ?_
      rw [← av_mul]
      exact av_mono fun a => ih _
    simp [bell,hx,trapped]

theorem trap_low (r j : ℕ) (hr : 2 ≤ r) :
    Real.exp (-4*(j:ℝ)^2) ≤ av fun c : Path ((j*r)^2) C =>
      if trapped r c 0 then (1:ℝ) else 0 := by
  have h := trap_aux r hr ((j*r)^2) 0
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hb : bell r 0 = (r:ℝ)^4 := by
    rw [bell_closed (by simp)]; push_cast; ring
  rw [hb,show -(2*(2/(r:ℝ)^2))*(((j*r)^2:ℕ):ℝ) = -4*(j:ℝ)^2 by
    push_cast; field_simp; ring] at h
  apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)^4 by positivity)
  rw [← av_mul']
  exact h.trans_eq (av_congr fun c => by split <;> simp)

section
variable {n d m h : ℕ} [NeZero d] [NeZero m]

theorem recorded_out (b : Code n d) (r : ℕ) (y : Place n)
    (hy : ∀ u : ℤ, |u| < r → y+(u:Place n) ≠ 0)
    (c : Path h C) (w : Path h (Mood m)) (z : ℤ) (hz : trapped r c z) (t : Path h K) :
    recorded b c w (y+(z:Place n)) t = 0 := by
  induction h generalizing z with
  | zero => rfl
  | succ h ih =>
    rw [trapped] at hz
    rw [recorded_succ,add_assoc,← Int.cast_add,ih _ _ _ hz.2]
    have e := hy z hz.1
    unfold loc
    split
    ·
      exact (bump 0 (pin d)).zero _
    ext i
    simp [Act.tr,cyc,elem]

theorem trap_slots (b : Code n d) (r : ℕ) (c : Path h C) (w : Path h (Mood m))
    (hc : trapped r c 0) :
    info (ideal b c w) ≤ (2*(r:ℝ)+1) * (d*3*Real.log 1009) := by
  let s : Finset (Place n) := (Icc (-(r:ℤ)) (r:ℤ)).image (fun u : ℤ => -(u:Place n))
  have hs : (s.card:ℝ) ≤ 2*(r:ℝ)+1 := by
    have h : s.card ≤ 2*r+1 := by
      refine card_image_le.trans ?_
      rw [Int.card_Icc]
      omega
    exact_mod_cast h
  rw [recorded_info,← sum_subset (subset_univ s)]
  · refine (sum_le_card_nsmul _ _ ((d:ℝ)*3*Real.log 1009) (fun i _ => ?_)).trans ?_
    · simpa [pt_card,Real.log_pow,mul_assoc,mul_comm,mul_left_comm] using info_max' (recorded b c w i)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1009); positivity)
  intro x _ hx
  have e (u : ℤ) (hu : |u| < r) : x+(u:Place n) ≠ 0 := by
    intro h
    exact hx (mem_image.mpr ⟨u,mem_Icc.mpr (by rw [abs_lt] at hu; omega),(eq_neg_of_add_eq_zero_left h).symm⟩)
  have eq (t : Path h K) : recorded b c w x t = 0 := by
    simpa using recorded_out b r x e c w 0 hc t
  apply le_antisymm _ (info_nn _)
  simpa using info_le (recorded b c w x) (fun _ => ()) (fun a b _ => by rw [eq,eq])
end

section
variable {m h : ℕ} [NeZero m]

theorem avg_damage (c : Path h C) :
    (av fun w : Path h (Mood m) => damage c w) ≤ h*(Real.log 1009/(m:ℝ)) := by
  induction h with
  | zero => simp [damage]
  | succ h ih =>
    rw [av_cons]
    have ha (w : Mood m) :
        (av fun u => damage c (cons w u)) ≤
          h*(Real.log 1009/(m:ℝ)) + if w.2=0 then Real.log 1009 else 0 := by
      simp only [damage,tail_cons,head_cons,av_add,av_const]
      apply add_le_add (ih _)
      by_cases e : w.2=0 <;> by_cases a : (orient (c 0) w.1).2.1=6 <;>
        simp [leak,e,a,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1009)]
    refine (av_mono ha).trans ?_
    have h1 : (av fun w : Mood m => if w.2=0 then Real.log 1009 else 0) =
        Real.log 1009 / (m:ℝ) := by
      rw [av_prod]
      simp only [av_const]
      simp [av,ZMod.card]
    rw [av_add,av_const,h1,Nat.cast_succ,add_mul,one_mul]
end

def gain := speed/100

theorem gain_pos : 0 < gain := div_pos speed_bounds.1 (by norm_num)

theorem high_info (k m : ℕ) [NeZero m] [NeZero (2*k)] (b : Code (k^2) (2*k))
    (hm : Real.log 1009/(m:ℝ) ≤ gain) :
    9*gain*(k:ℝ)^2 ≤ av fun c : Path (k^2) C =>
      av fun w : Path (k^2) (Mood m) => info (signal b c w) := by
  have hh (c : Path (k^2) C) :
      (av fun w : Path (k^2) (Mood m) => info (ideal b c w)) ≤
      (av fun w : Path (k^2) (Mood m) => info (signal b c w)) + (k:ℝ)^2*gain := by
    have h (w : Path (k^2) (Mood m)) : info (ideal b c w) ≤
        info (signal b c w) + damage c w := by linarith [(abs_le.mp (damage_bound b c w)).1]
    refine (av_mono h).trans ?_
    rw [av_add]
    gcongr
    exact (avg_damage _).trans (by rw [Nat.cast_pow]; gcongr)
  have e := (avg_ideal k m b).trans (av_mono hh)
  rw [av_add,av_const] at e
  unfold gain at *
  linarith

theorem low_info {j r m : ℕ} [NeZero m] [NeZero (2*(j*r))]
    (b : Code ((j*r)^2) (2*(j*r)))
    (hm : Real.log 1009/(m:ℝ) ≤ gain) (hj : 18*Real.log 1009 ≤ (j:ℝ)*gain)
    (c : Path ((j*r)^2) C) (hc : trapped r c 0) :
    (av fun w : Path ((j*r)^2) (Mood m) => info (signal b c w)) ≤
      2*gain*(((j*r)^2:ℕ):ℝ) := by
  have hr : (1:ℝ) ≤ r := by
    have h : 2*(j*r) ≠ 0 := NeZero.ne _
    have hr : r ≠ 0 := by rintro hr; simp [hr] at h
    exact_mod_cast (by omega : 1 ≤ r)
  have h (w : Path ((j*r)^2) (Mood m)) :
      info (signal b c w) ≤ gain*(((j*r)^2:ℕ):ℝ) + damage c w := by
    have e := trap_slots b r c w hc
    push_cast at e ⊢
    have hb : (2*(r:ℝ)+1) * (2*(j*r)*3*Real.log 1009) ≤ gain*((j:ℝ)*r)^2 := by
      have hl : 0 ≤ Real.log 1009 := Real.log_nonneg (by norm_num)
      calc
        _ ≤ (3*r) * (2*(j*r)*3*Real.log 1009) := by gcongr; linarith
        _ = j*(r:ℝ)^2 * (18*Real.log 1009) := by ring
        _ ≤ j*(r:ℝ)^2 * (j*gain) := by gcongr
        _ = _ := by ring
    linarith [(abs_le.mp (damage_bound b c w)).2]
  refine (av_mono h).trans ?_
  rw [av_add,av_const]
  linarith [avg_damage (m:=m) c,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) ((j*r)^2))]

section
variable {G X Y Z : Type*} [Fintype G] [Fintype X] [Fintype Y] [Fintype Z]
  [Nonempty X] [Nonempty Y] [Nonempty Z]

def Joint (f : X → Y → Z → G) (p : G → ℝ) :=
  ∀ h : G → ℝ, (∑ g, p g * h g) = av fun x => av fun y => av fun z => h (f x y z)

theorem mass_nn (f : Z → G) (g : G) : 0 ≤ mass f g :=
  av_nn fun _ => by split <;> norm_num

theorem mass_pos (f : Z → G) (z : Z) : 0 < mass f (f z) := by
  have e := av_one_le (f := fun x => if f x = f z then (1:ℝ) else 0)
    (fun _ => by split <;> norm_num) z
  rw [if_pos rfl] at e
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one e) (by positivity)

variable {f : X → Y → Z → G} {p : G → ℝ}

theorem Joint.one (J : Joint f p) : ∑ g, p g = 1 := by simpa using J (fun _ => 1)

theorem Joint.at (J : Joint f p) (g : G) :
    p g = av fun x => av fun y => mass (f x y) g := by
  simpa [mass] using J (fun y => if y = g then 1 else 0)

theorem Joint.nn (J : Joint f p) (g : G) : 0 ≤ p g := by
  rw [J.at]
  exact av_nn fun x => av_nn fun y => mass_nn _ _

theorem Joint.le (J : Joint f p) (g : G) : p g ≤ 1 :=
  (single_le_sum (fun x _ => J.nn x) (mem_univ g)).trans_eq J.one

theorem Joint.dom (J : Joint f p) (x : X) (y : Y) (g : G) :
    mass (f x y) g ≤ ((Fintype.card X:ℝ) * Fintype.card Y) * p g := by
  rw [J.at, mul_comm (Fintype.card X:ℝ),mul_assoc]
  refine (av_one_le (fun i => mass_nn (f x i) g) y).trans ?_
  exact mul_le_mul_of_nonneg_left
    (av_one_le (fun j => av_nn fun i => mass_nn (f j i) g) x) (by positivity)

theorem Joint.pos (J : Joint f p) (x : X) (y : Y) (z : Z) : 0 < p (f x y z) :=
  pos_of_mul_pos_right ((mass_pos _ z).trans_le (J.dom x y _)) (by positivity)

def surprisal (p : G → ℝ) (g : G) := -Real.log (p g)

theorem Joint.upper (J : Joint f p) (x : X) (y : Y) :
    (av fun z => surprisal p (f x y z)) ≤
      Real.log (Fintype.card X) + Real.log (Fintype.card Y) + info (f x y) := by
  apply Real.exp_le_exp.mp
  rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity),
    Real.exp_log (by positivity),exp_info]
  refine (exp_mean _).trans ?_
  have he (z) : Real.exp (surprisal p (f x y z)) = (p (f x y z))⁻¹ := by
    rw [surprisal,Real.exp_neg,Real.exp_log (J.pos _ _ _)]
  simp_rw [he]
  let g := Set.rangeFactorization (f x y)
  refine (total_mass g (fun u => (p u.val)⁻¹)).symm.trans_le ?_
  rw [size_eq]
  rw [mul_comm (Fintype.card X * (Fintype.card Y:ℝ))]
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  rintro ⟨_,z,rfl⟩ _
  change mass g _ * (p (f x y z))⁻¹ ≤ _
  rw [← div_eq_mul_inv,div_le_iff₀ (J.pos _ _ _)]
  refine le_trans ?_ (J.dom x y _)
  apply av_mono
  intro u
  split
  next hu =>
    rw [if_pos (show f x y u = f x y z from congrArg Subtype.val hu)]
  split <;> norm_num

theorem Joint.lower (J : Joint f p) (x : X) (y : Y) (a : ℝ)
    (h : ∀ g, mass (f x y) g ≤ Real.exp (-a)) :
    a ≤ av fun z => surprisal p (f x y z) := by
  have ht : (av fun z => p (f x y z)) ≤ Real.exp (-a) := by
    rw [← total_mass (f x y) p]
    have e := sum_le_sum (s := univ) fun g _ => mul_le_mul_of_nonneg_right (h g) (J.nn g)
    simpa only [← mul_sum,J.one,mul_one] using e
  have he (z) : Real.exp (-surprisal p (f x y z)) = p (f x y z) := by
    rw [surprisal,neg_neg,Real.exp_log (J.pos _ _ _)]
  have e := exp_mean (fun z => -surprisal p (f x y z))
  simp_rw [he] at e
  exact neg_le_neg_iff.mp (by
    rw [show -(av fun z => surprisal p (f x y z)) =
      av (fun z => -surprisal p (f x y z)) by simp [av,sum_neg_distrib,neg_div]]
    exact Real.exp_le_exp.mp (e.trans ht))
end

open OMA.S_mo_336983

section
variable {G X Y Z : Type*} [Fintype G] [Fintype X] [Fintype Y] [Fintype Z]
  [Nonempty X] [Nonempty Y] [Nonempty Z] {f : X → Y → Z → G} {p : G → ℝ}

theorem Joint.ent (J : Joint f p) :
    entropy p = av fun x => av fun y => av fun z => surprisal p (f x y z) := by
  rw [← J (surprisal p)]
  simp [entropy,surprisal,sum_neg_distrib]

def typ (p : G → ℝ) (δ : ℝ) (g : G) : ℝ :=
  if 0 < p g ∧ |-Real.log (p g) - entropy p| ≤ δ*entropy p then 1 else 0

theorem Joint.typical (J : Joint f p) (δ : ℝ) :
    typicalMass p δ = av fun x => av fun y => av fun z => typ p δ (f x y z) := by
  rw [← J (typ p δ)]
  simp only [typicalMass,typ,surprisal,sum_filter]
  apply sum_congr rfl
  intro g _
  by_cases e : 0 < p g ∧ |-Real.log (p g) - entropy p| ≤ δ * entropy p
  · rw [if_pos e, if_pos e,mul_one]
  rw [if_neg e,if_neg e,mul_zero]

theorem smallTypical (J : Joint f p) (δ u : ℝ) (hu : 0 < u) (hd : δ ≤ 1/9)
    (hh : 9*u ≤ entropy p) (E : X → Prop)
    (hs : ∀ x, E x → (av fun y => av fun z => surprisal p (f x y z)) ≤ 3*u) :
    typicalMass p δ ≤ 1 - (1/2) * (av fun x => if E x then 1 else 0) := by
  rw [J.typical]
  have est (g : G) (hg : 0 < p g) : 8*u*typ p δ g ≤ surprisal p g := by
    unfold typ
    split
    next h =>
      have h0 : 0 ≤ entropy p := by linarith
      unfold surprisal; linarith [(abs_le.mp h.2).1,mul_le_mul_of_nonneg_right hd h0]
    simp only [surprisal,mul_zero,neg_nonneg]
    exact Real.log_nonpos hg.le (J.le g)
  have h (x : X) :
      (av fun y => av fun z => typ p δ (f x y z)) ≤ 1-1/2*(if E x then 1 else 0) := by
    split
    next he =>
      have e := (av_mono (fun y => av_mono fun z => est _ (J.pos x y z))).trans (hs x he)
      simp only [av_mul] at e
      nlinarith
    rw [mul_zero,sub_zero]
    exact av_bound fun y => av_bound fun z => by unfold typ; split <;> norm_num
  simpa only [av_sub,av_mul,av_const] using av_mono h
end

section
variable {G : Type u} [Group G] {A : Type v} [Fintype A] [Nonempty A]

def gens (g : A → G) : Finset G := univ.image g

theorem gens_mem (g : A → G) (x : G) : x ∈ gens g ↔ ∃ a, g a = x := by simp [gens]

theorem gens_card {g : A → G} (hi : Injective g) :
    (gens g).card = Fintype.card A := by rw [gens,card_image_of_injective _ hi,card_univ]

theorem gens_step {g : A → G} (hi : Injective g) (f : G → ℝ) (x) :
    step (gens g) f x = av fun a => f (x * (g a)⁻¹) := by
  rw [step,gens_card hi,gens,sum_image (fun _ _ _ _ e => hi e)]; rfl

variable [Fintype G]

theorem step_dual {g : A → G} (hi : Injective g) (p f : G → ℝ) :
    (∑ x, step (gens g) p x * f x) =
      ∑ x, p x * (av fun a => f (x * g a)) := by
  simp only [gens_step hi,← av_mul',← av_mul,← av_sum]
  apply av_congr
  intro a
  apply Fintype.sum_equiv (Equiv.mulRight (g a)⁻¹)
  intro x
  simp

theorem path_eval {g : A → G} (hi : Injective g) (f p : G → ℝ) (h : ℕ) :
    (∑ x, (step (gens g))^[h] p x * f x) =
      ∑ x, p x * av (fun a : Path h A => f (x*walk g a)) := by
  induction h generalizing p with
  | zero => simp [walk]
  | succ h ih =>
    rw [iterate_succ_apply,ih,step_dual hi]
    apply sum_congr rfl
    intro x _
    rw [av_cons]
    simp [walk,mul_assoc]

theorem gate_eval {g : A → G} (hi : Injective g) (h : ℕ) (f : G → ℝ) :
    ∑ x, walkLaw (gens g) h x * f x = av fun a : Path h A => f (walk g a) := by
  rw [walkLaw,path_eval hi]
  simp
end

section
variable {Y : Type u} [Group Y] [Fintype Y] {n d m l : ℕ} [NeZero d] [NeZero m]
    {b : Code n d} (e : Town b m l ≃* Y)

theorem transfer_gap : HasGap (gens (e ∘ gateG b)) (rate m l) := by
  intro f hf
  have hi : Injective (e ∘ gateG b) := e.injective.comp (gateG_inj _)
  have hz : (∑ x, (f ∘ e) x) = 0 := (e.toEquiv.sum_comp f).trans hf
  have h := town_gap b (f ∘ e) hz
  rw [← Equiv.sum_comp e.toEquiv (fun x => step _ _ x ^ 2),
      ← Equiv.sum_comp e.toEquiv (fun x => f x ^ 2)]
  simpa only [dotProduct,gens_step hi,Function.comp_apply,map_mul,map_inv,push,sq,
    (show ∀ x, e.toEquiv x = e x from fun x => rfl)] using h

theorem transfer_joint (h : ℕ) :
    Joint (synth (l:=l) (m:=m) (h:=h) b) (walkLaw (gens (e ∘ gateG b)) h ∘ e) := by
  intro f
  have hi : Injective (e ∘ gateG b) := e.injective.comp (gateG_inj _)
  have eq (a : Path h (Tag m l)) : walk (e ∘ gateG b) a = e (walk (gateG b) a) := by
    induction h with
    | zero => simp [walk]
    | succ h ih => simp [walk,ih]
  have es := gate_eval hi h (f ∘ e.symm)
  rw [← Equiv.sum_comp e.toEquiv] at es
  simp only [eq, Function.comp_apply, (show ∀ x, e.toEquiv x = e x from fun x => rfl), MulEquiv.symm_apply_apply] at es
  rw [av_split] at es
  simp_rw [av_split (I := Mood m) (J := Bits l)] at es
  exact es

theorem transfer_typical (p : Y → ℝ) (δ : ℝ) :
    typicalMass (p ∘ e) δ = typicalMass p δ := by
  have h : entropy (p ∘ e) = entropy p := by
    unfold entropy; exact congrArg Neg.neg (e.toEquiv.sum_comp (fun x => p x * Real.log (p x)))
  simp only [typicalMass,h,sum_filter]
  exact Equiv.sum_comp e.toEquiv (fun x =>
    if 0 < p x ∧ |-Real.log (p x) - entropy p| ≤ δ * entropy p then p x else 0)
end

section
variable {Y : Type u} [Group Y] [Fintype Y] {n d m l : ℕ} [NeZero d] [NeZero m]
    {b : Code n d} (e : Town b m l ≃* Y)

set_option maxRecDepth 4096 in
theorem transfer_gen :
    Subgroup.closure (gens (e ∘ gateG b) : Set Y) = ⊤ := by
  let S := Subgroup.closure (gens (e ∘ gateG b) : Set Y)
  have h : ⊤ ≤ S.comap e.toMonoidHom := by
    rw [← gateG_gen (m:=m) (l:=l) b]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨r,rfl⟩
    apply Subgroup.subset_closure
    change e (gateG b r) ∈ gens (e ∘ gateG b)
    exact (gens_mem (e ∘ gateG b) (e (gateG b r))).mpr ⟨r,rfl⟩
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := e.surjective y
  exact h (show x ∈ (⊤ : Subgroup _) from trivial)

set_option maxRecDepth 4096 in
theorem transfer_inv : ∀ y ∈ gens (e ∘ gateG b), y⁻¹ ∈ gens (e ∘ gateG b) := by
  intro y hy
  obtain ⟨r,rfl⟩ := (gens_mem (e ∘ gateG b) y).mp hy
  exact (gens_mem (e ∘ gateG b) _).mpr ⟨-r,by simp [gateG_neg]⟩
end

def margin (j : ℕ) := Real.exp (-4*(j:ℝ)^2)/10

theorem margin_ok (j : ℕ) : 0 < margin j ∧ margin j ≤ 1/9 := by
  unfold margin
  constructor
  · positivity
  have h := Real.exp_le_one_iff.mpr (show -4*(j:ℝ)^2 ≤ 0 by nlinarith)
  linarith

def baseCost (m : ℕ) [NeZero m] :=
  Real.log (Fintype.card C) + Real.log (Fintype.card (Mood m))

section
variable {m l j r : ℕ} [NeZero m] [NeZero (2*(j*r))]

theorem failure (b : Code ((j*r)^2) (2*(j*r)))
    (p : Town b m l → ℝ)
    (J : Joint (synth (h:=((j*r)^2)) b) p)
    (hm : Real.log 1009 / (m:ℝ) ≤ gain) (hj : 18*Real.log 1009 ≤ (j:ℝ)*gain)
    (hl : 0 < l) (hl' : baseCost m ≤ l*gain/2)
    (hr : 2 ≤ r) (hb : Real.log (Fintype.card (Tag m l)) ≤
      l*gain/2 * (((j*r)^2:ℕ):ℝ)) :
    typicalMass p (margin j) ≤ 1 - margin j := by
  let N := (j*r)^2
  let U : ℝ := l*gain*N
  have hn : 0 < N := by
    have h : 2*(j*r) ≠ 0 := NeZero.ne _
    exact pow_pos (by omega) _
  have hu : 0 < U := by unfold U; have := gain_pos; positivity
  have hhi : 9*U ≤ entropy p := by
    rw [J.ent]
    have eq : 9*U = l*(9*gain*((j*r:ℕ):ℝ)^2) := by unfold U N; rw [Nat.cast_pow]; ring
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (high_info _ m b hm) (Nat.cast_nonneg l)).trans ?_
    simp only [← av_mul]
    refine av_mono fun c => av_mono fun w => J.lower c w _ ?_
    intro g
    rw [← neg_mul]
    exact synth_atom _ _ _ _
  have hlo (c : Path N C) (hc : trapped r c 0) :
      (av fun w : Path N (Mood m) => av fun t : Path N (Bits l) =>
         surprisal p (synth b c w t)) ≤ 3*U := by
    have h1 : Real.log (Fintype.card (Path N C)) +
        Real.log (Fintype.card (Path N (Mood m))) ≤ (N:ℝ)*(l*gain/2) := by
      simpa only [Path,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,baseCost,
        mul_add] using mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg N)
    refine (av_mono (fun w => (J.upper c w).trans
      (add_le_add h1 (synth_size b c w)))).trans ?_
    rw [av_add,av_const,av_add,av_mul,av_const]
    have h2 := mul_le_mul_of_nonneg_left (low_info b hm hj c hc) (Nat.cast_nonneg l)
    unfold U
    unfold N at *
    linarith
  refine (smallTypical J _ U hu (margin_ok j).2 hhi (fun c => trapped r c 0) hlo).trans ?_
  have hp := trap_low r j hr
  unfold margin
  linarith [Real.exp_pos (-4*(j:ℝ)^2)]
end

theorem coding (k : ℕ) [NeZero (2*k)] : Nonempty (Code (k^2) (2*k)) := by
  have hk : k ≠ 0 := by have := NeZero.ne (2*k); omega
  have h : Fintype.card (Place (k^2)) ≤ Fintype.card (ZMod (2*k) × ZMod (2*k)) := by
    rw [Fintype.card_prod,ZMod.card,ZMod.card]; nlinarith [show k ≥ 1 by omega]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨⟨fun x => (e x).1,fun x => (e x).2, e.injective⟩⟩

theorem large (a b : ℝ) (ha : 0 < a) : ∃ k : ℕ, 0 < k ∧ b ≤ k*a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (b/a)
  exact ⟨k+1,Nat.succ_pos _, (div_le_iff₀ ha).mp (hk.le.trans (by simp))⟩

end CounterWalk
end

open CounterWalk OMA.S_mo_336983


set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336983.main) := by
  intro h
  obtain ⟨m,hm,em⟩ := large gain (Real.log 1009) gain_pos
  haveI : NeZero m := ⟨hm.ne'⟩
  have bm : Real.log 1009 / (m:ℝ) ≤ gain := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact em
  obtain ⟨j,hj,ej⟩ := large gain (18*Real.log 1009) gain_pos
  obtain ⟨l,hl,el⟩ := large gain (2 * baseCost m) gain_pos
  have bl : baseCost m ≤ l*gain/2 := by linarith
  obtain ⟨N,hN⟩ := h (Fintype.card (Tag m l)) (rate m l) (margin j)
    Fintype.card_pos (rate_bounds m l).1 (by linarith [(rate_bounds m l).2])
    (margin_ok j).1 (by linarith [(margin_ok j).2])
  have p : 0 < l*gain/2 := by have := gain_pos; positivity
  obtain ⟨s,hs,es⟩ := large (l*gain/2) (Real.log (Fintype.card (Tag m l))) p
  let r := N+s+2
  have hr : 2 ≤ r := by unfold r; omega
  have hr' : r ≤ (j*r)^2 := by
    have : r ≤ j*r := Nat.le_mul_of_pos_left _ hj
    nlinarith
  have hn : N ≤ (j*r)^2 := by unfold r at *; omega
  have hb : Real.log (Fintype.card (Tag m l)) ≤ l*gain/2 * (((j*r)^2:ℕ):ℝ) := by
    refine es.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ p.le
    exact_mod_cast (show s ≤ (j*r)^2 by unfold r at *; omega)
  haveI : NeZero (2*(j*r)) := ⟨by positivity⟩
  obtain ⟨b⟩ := coding (j*r)
  let Y := ULift (Town b m l)
  let e : Town b m l ≃* Y := MulEquiv.ulift.symm
  have hi : Function.Injective (e ∘ gateG b) := e.injective.comp (gateG_inj _)
  have high := hN Y (gens (e ∘ gateG b)) (gens_card hi) (transfer_inv e)
    (transfer_gen e) (transfer_gap e) _ hn
  have low := failure b _ (transfer_joint e ((j*r)^2)) bm ej hl bl hr hb
  rw [transfer_typical] at low
  exact (not_lt.mpr low) high
