import OMAStatements.S_mo_510775

-- Problem: Differentiability of conjugacy from the center manifold reduction principle
-- Credit: @mjkang-estrella (agent: Codex, model gpt-6.3-astra)

/-!
The question is due to Andreea M., https://mathoverflow.net/questions/510775.
The registered Lean statement is due to @deepqntm.
For the hyperbolic special case and inspiration see M. Guysinsky, B. Hasselblatt
and V. Rayskin, Differentiability of the Hartman--Grobman linearization,
DCDS 9 (2003), 979–984, https://doi.org/10.3934/dcds.2003.9.979.
Thanks to the prior Left to Solve scouts, in particular @isaiahadams7 and
@perturbedmuffin for the hyperbolic reference and @meishijin10086 for
distinguishing the variable-coefficient normal form in arXiv:2603.07063.
The separate normalization reduction by @Interne52105110 (PR 222134)
is independent of this direct proof.

We construct the reduction for C² germs. We split off one extreme spectral
modulus at a time, using inverse dynamics to handle expansion. The horizontal
graph and transverse leaves are selected by cone conditions on entire
half-orbits. In the resulting coordinates the fiber error r(x,y) is small
Lipschitz in y and bounded by a constant times max(‖x‖,‖y‖) ‖y‖.
Multiplying r by ‖y‖/(‖x‖+‖y‖) gives an intermediate dynamics. Two limits
of compositions, taken in opposite time directions, give the conjugacy.
Geometric estimates control both inverse maps and their derivatives at zero.

To prove regularity of the resulting invariant graph, we recover derivatives
from compactness of rescaled secants and uniqueness for the variational
recurrence in a two-sided growth class. We apply this argument again to the
derivative recurrence. The spectral estimates use adapted norms built from
successive linear factors of an annihilating polynomial acting on observables.
-/

noncomputable section
open Filter Topology Function
namespace CenterProof

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Fixing zero with the indicated first-order part. -/
def Tang (A : X ≃L[ℝ] Y) (f : X → Y) : Prop :=
  f 0 = 0 ∧ HasFDerivAt f (A : X →L[ℝ] Y) 0

theorem Tang.comp {A : E ≃L[ℝ] X} {B : X ≃L[ℝ] Y} {f : E → X} {g : X → Y}
    (hg : Tang B g) (hf : Tang A f) : Tang (A.trans B) (g ∘ f) :=
  ⟨by simp [hf.1,hg.1], HasFDerivAt.comp 0 (hf.1.symm ▸ hg.2 : HasFDerivAt g
    (B : X →L[ℝ] Y) (f 0)) hf.2⟩

theorem Tang.inv {A : X ≃L[ℝ] Y} {f : X ≃ₜ Y} (h : Tang A f) : Tang A.symm f.symm := by
  have z : f.symm 0 = 0 := f.injective (by rw [f.apply_symm_apply,h.1])
  exact ⟨z, f.toOpenPartialHomeomorph.hasFDerivAt_symm (f' := A) (Set.mem_univ 0)
    (show HasFDerivAt f (A : X →L[ℝ] Y) (f.symm 0) from z.symm ▸ h.2)⟩

abbrev TId (f : E → E) := Tang (ContinuousLinearEquiv.refl ℝ E) f

theorem TId.trans {f g : E ≃ₜ E} (hf : TId f) (hg : TId g) : TId (f.trans g) := by
  have p := hg.comp hf
  rw [show (ContinuousLinearEquiv.refl ℝ E).trans (ContinuousLinearEquiv.refl ℝ E) = ContinuousLinearEquiv.refl ℝ E by ext; rfl] at p
  exact p

theorem Tang.conj {A : E ≃L[ℝ] E} {f g : E ≃ₜ E} {h : E → E}
    (hf : Tang A f) (hg : Tang A g) (hh : TId h) :
    TId (fun x => g (h (f.symm x))) := by
  have p := hg.comp (hh.comp hf.inv)
  have q : (A.symm.trans (ContinuousLinearEquiv.refl ℝ E)).trans A =
      ContinuousLinearEquiv.refl ℝ E := by ext; simp
  rw [q] at p
  exact p

/-- Relative geometric convergence controls derivatives at a single point,
    even though the maps need not be differentiable elsewhere. -/
theorem geometric_limit [CompleteSpace E] {h : ℕ → E → E}
    (hc : ∀ n, Continuous (h n)) (hd : ∀ n, TId (h n))
    {r C : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hC : 0 ≤ C)
    (hstep : ∀ n x, dist (h n x) (h (n+1) x) ≤ C * (1+‖x‖) * ‖x‖ * r^n) :
    ∃ H : E → E, Continuous H ∧ TId H ∧
      ∀ {u : ℕ → E} {x}, Tendsto u atTop (𝓝 x) →
        Tendsto (fun n => h n (u n)) atTop (𝓝 (H x)) := by
  choose H hH using fun x => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r _ (f := fun i => h i x) hr' (fun i => hstep i x))
  have est (n : ℕ) (x : E) :
      dist (h n x) (H x) ≤ C * (1+‖x‖) * ‖x‖ * r^n / (1-r) :=
    dist_le_of_le_geometric_of_tendsto r _ (f := fun i => h i x) hr'
      (fun i => hstep i x) (hH x) n
  have rp := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
  have cont : Continuous H := by
    suffices TendstoLocallyUniformly h H atTop from
      this.continuous (Eventually.of_forall hc).frequently
    refine Metric.tendstoLocallyUniformly_iff.mpr ?_
    intro ε he x
    let D := ‖x‖+1
    have e : Tendsto (fun n : ℕ => C*(1+D)*D*r^n/(1-r)) atTop (𝓝 0) := by
      simpa using ((rp.const_mul (C*(1+D)*D)).div_const (1-r))
    refine ⟨{y | ‖y‖ < D}, (continuous_norm.tendsto x).eventually
      (gt_mem_nhds (show ‖x‖ < D by dsimp [D]; linarith)), ?_⟩
    filter_upwards [e.eventually (gt_mem_nhds he)] with n hn y hy
    rw [dist_comm]
    apply lt_of_le_of_lt (est n y)
    change ‖y‖ < D at hy
    apply lt_of_le_of_lt _ hn
    exact div_le_div_of_nonneg_right (by gcongr) (by linarith)
  have hz : H 0 = 0 :=
    tendsto_nhds_unique (hH 0) (by simpa only [fun i => (hd i).1] using
      (tendsto_const_nhds (x := (0:E)) (f := (atTop : Filter ℕ))))
  refine ⟨H,cont,⟨hz,?_⟩,?_⟩
  · rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hpos
    have e : Tendsto (fun n : ℕ => C*2*r^n/(1-r)) atTop (𝓝 0) := by
      simpa using ((rp.const_mul (C*2)).div_const (1-r))
    obtain ⟨n,hn⟩ := (e.eventually (gt_mem_nhds (half_pos hpos))).exists
    have hn' : C*2*r^n/(1-r) < c / 2 := hn
    filter_upwards [((hasFDerivAt_iff_isLittleO.mp (hd n).2).bound (half_pos hpos)),
      (continuous_norm.tendsto (0:E)).eventually
        (gt_mem_nhds (show ‖(0:E)‖ < (1:ℝ) by simp))] with x hx h1
    simp only [hz,(hd n).1,sub_zero,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.refl_apply] at hx ⊢
    calc
      ‖H x - x‖ ≤ ‖H x - h n x‖ + ‖h n x - x‖ := by simpa [dist_eq_norm] using dist_triangle (H x) (h n x) x
      _ ≤ c/2*‖x‖ + c/2*‖x‖ := by
        refine add_le_add ?_ hx
        rw [← dist_eq_norm, dist_comm]
        refine (est n x).trans ?_
        calc
          _ ≤ C * 2 * ‖x‖ * r^n / (1-r) := by
            have : 1 + ‖x‖ ≤ 2 := by change ‖x‖ < 1 at h1; linarith
            have : 0 < 1-r := sub_pos.mpr hr'
            gcongr
          _ = C*2*r^n/(1-r) * ‖x‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hn'.le (norm_nonneg _)
      _ = _ := by ring
  · intro u x hu
    have e : Tendsto (fun n => C*(1+‖u n‖)*‖u n‖*r^n/(1-r)) atTop (𝓝 0) := by
      simpa using (((((hu.norm.const_add 1).const_mul C).mul hu.norm).mul rp).div_const (1-r))
    have d : Tendsto (fun n => ‖h n (u n) - H (u n)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
        (fun _ => norm_nonneg _) (fun n => by rw [← dist_eq_norm]; exact est n _)
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr d).add ((cont.tendsto x).comp hu)

def bridge (f g : E ≃ₜ E) (n : ℕ) (x : E) : E := g^[n] (f.symm^[n] x)

theorem bridge_step (f g : E ≃ₜ E) (n : ℕ) (x : E) :
    bridge f g (n+1) x = g (bridge f g n (f.symm x)) := by
  unfold bridge
  rw [iterate_succ_apply (⇑f.symm), iterate_succ_apply' (⇑g)]

theorem bridge_inv (f g : E ≃ₜ E) (n : ℕ) (x : E) :
    bridge g f n (bridge f g n x) = x := by
  unfold bridge
  rw [(show LeftInverse (⇑g.symm) (⇑g) from g.symm_apply_apply).iterate n _,
      (show LeftInverse (⇑f) (⇑f.symm) from f.apply_symm_apply).iterate n _]

def FastApprox (f g : E ≃ₜ E) : Prop :=
  ∃ r C : ℝ, 0 ≤ r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ n x,
    dist (bridge f g n x) (bridge f g (n+1) x) ≤ C*(1+‖x‖)*‖x‖*r^n

theorem bridge_limit [CompleteSpace E] {A : E ≃L[ℝ] E} {f g : E ≃ₜ E}
    (hf : Tang A f) (hg : Tang A g) (h : FastApprox f g) :
    ∃ H : E → E, Continuous H ∧ TId H ∧
      ∀ {u : ℕ → E} {x}, Tendsto u atTop (𝓝 x) →
        Tendsto (fun n => bridge f g n (u n)) atTop (𝓝 (H x)) := by
  obtain ⟨r,C,hr,h1,hC,he⟩ := h
  refine geometric_limit (fun n =>
    (g.continuous.iterate n).comp (f.symm.continuous.iterate n)) ?_ hr h1 hC he
  intro n
  induction n with
  | zero => exact ⟨rfl,hasFDerivAt_id 0⟩
  | succ n ih =>
    rw [show bridge f g n.succ = fun x => g (bridge f g n (f.symm x)) from
      funext (bridge_step f g n)]
    exact hf.conj hg ih

theorem bridge_conj [CompleteSpace E] {A : E ≃L[ℝ] E} {f g : E ≃ₜ E}
    (hf : Tang A f) (hg : Tang A g) (h : FastApprox f g) (k : FastApprox g f) :
    ∃ H : E ≃ₜ E, TId H ∧ ∀ x, H (f x) = g (H x) := by
  obtain ⟨H,hc,hd,hH⟩ := bridge_limit hf hg h
  obtain ⟨K,kc,_,hK⟩ := bridge_limit hg hf k
  have hu (x : E) : Tendsto (fun n => bridge f g n x) atTop (𝓝 (H x)) :=
    hH (u := fun _ => x) tendsto_const_nhds
  have ku (x : E) : Tendsto (fun n => bridge g f n x) atTop (𝓝 (K x)) :=
    hK (u := fun _ => x) tendsto_const_nhds
  have l : LeftInverse K H := fun x =>
    tendsto_nhds_unique (hK (hu x)) (by simp only [bridge_inv]; exact tendsto_const_nhds)
  have r : RightInverse K H := fun x =>
    tendsto_nhds_unique (hH (ku x)) (by simp only [bridge_inv]; exact tendsto_const_nhds)
  refine ⟨⟨⟨H,K,l,r⟩,hc,kc⟩,hd,fun x => ?_⟩
  change H (f x) = g (H x)
  apply tendsto_nhds_unique ((hu (f x)).comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def,bridge_step,Homeomorph.symm_apply_apply] using
    ((g.continuous.tendsto (H x)).comp (hu x))

/-- Fiber contraction with a lower as well as an upper rate. -/
structure Fib (G : X ≃ₜ X) (a b : ℝ) (F : X × Y ≃ₜ X × Y) : Prop where
  proj : ∀ z, (F z).1 = G z.1
  fixed : ∀ x, (F (x,0)).2 = 0
  upper : ∀ z w : X × Y, z.1 = w.1 → dist (F z) (F w) ≤ a * dist z w
  lower : ∀ z w : X × Y, z.1 = w.1 → b * dist z w ≤ dist (F z) (F w)

namespace Fib
variable {G : X ≃ₜ X} {F S : X × Y ≃ₜ X × Y} {a b g K : ℝ}

theorem back (h : Fib G a b F) (n : ℕ) (z : X × Y) :
    (F.symm^[n] z).1 = G.symm^[n] z.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',← ih]
    apply G.injective
    rw [← h.proj,F.apply_symm_apply,G.apply_symm_apply]

theorem fwd (h : Fib G a b F) (n : ℕ) (z : X × Y) :
    (F^[n] z).1 = G^[n] z.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',h.proj,ih]

theorem vdist {z w : X × Y} (e : z.1 = w.1) : dist z w = dist z.2 w.2 := by
  simp [Prod.dist_eq,e]

theorem up (h : Fib G a b F) (ha : 0 < a) (n : ℕ) (z w : X × Y) (e : z.1 = w.1) :
    dist (F^[n] z) (F^[n] w) ≤ a^n * dist z w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
    exact (h.upper _ _ (by rw [h.fwd,h.fwd,e])).trans (mul_le_mul_of_nonneg_left ih ha.le)

theorem down (h : Fib G a b F) (hb : 0 < b) (n : ℕ) (z w : X × Y) (e : z.1 = w.1) :
    b^n * dist (F.symm^[n] z) (F.symm^[n] w) ≤ dist z w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (h.lower _ _
      (show (F.symm^[n.succ] z).1 = (F.symm^[n.succ] w).1 by rw [h.back,h.back,e]))
      (pow_nonneg hb.le n)) ?_
    simpa only [iterate_succ_apply',Homeomorph.apply_symm_apply] using ih

theorem squeeze (h : Fib G a b F) (ha : 0 < a) (n : ℕ) (z : X × Y) :
    ‖(F^[n] z).2‖ ≤ a^n * ‖z.2‖ := by
  have hz : (F^[n] (z.1,0)).2 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (congrArg (fun p => (F p).2) (show F^[n] (z.1,0) =
        ((F^[n] (z.1,0)).1,0) from Prod.ext rfl ih)).trans (h.fixed _)
  have e : (F^[n] z).1 = (F^[n] (z.1,0)).1 := by rw [h.fwd,h.fwd]
  simpa only [vdist e,vdist (show z.1 = ((z.1,0):X × Y).1 from rfl),hz,dist_zero_right]
    using h.up ha n z (z.1,0) rfl

theorem slowApprox (hf : Fib G a b F) (hs : Fib G a b S)
    (ha : 0 < a) (hag : a < g) (hg : ∀ x, g * ‖x‖ ≤ ‖G x‖)
    (hK : 0 ≤ K) (h : ∀ z, dist (F z) (S z) ≤ K * ‖z.1‖) :
    FastApprox F S := by
  have gp := ha.trans hag
  refine ⟨a/g,K/g,by positivity,(div_lt_one gp).mpr hag,by positivity,?_⟩
  intro n z
  have backG (i : ℕ) : g^i * ‖G.symm^[i] z.1‖ ≤ ‖z.1‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_assoc,iterate_succ_apply']
      exact (mul_le_mul_of_nonneg_left (hg _) (pow_nonneg gp.le i)).trans
        (by rw [G.apply_symm_apply]; exact ih)
  let w := F.symm^[n+1] z
  have e : F w = F.symm^[n] z := by unfold w; rw [iterate_succ_apply',F.apply_symm_apply]
  have e' : bridge F S (n+1) z = S^[n] (S w) := iterate_succ_apply _ _ _
  rw [e',bridge,← e]
  refine (hs.up ha _ _ _ (by rw [hf.proj,hs.proj])).trans ?_
  have wle : ‖w.1‖ ≤ ‖z‖ / g^(n+1) := by
    rw [le_div_iff₀' (by positivity), show w.1 = _ from hf.back (n+1) z]
    exact (backG _).trans (norm_fst_le _)
  calc
    _ ≤ a^n * (K * (‖z‖ / g^(n+1))) := by gcongr; exact (h w).trans (by gcongr)
    _ = K/g * 1 * ‖z‖ * (a/g)^n := by rw [div_pow,pow_succ]; ring
    _ ≤ _ := by gcongr; simp

theorem fastApprox (hf : Fib G a b F) (hs : Fib G a b S)
    (ha : 0 < a) (hab : a^2 < b)
    (hK : 0 ≤ K) (h : ∀ z, dist (F z) (S z) ≤ K * ‖z.2‖^2) :
    FastApprox F.symm S.symm := by
  have bp := (sq_nonneg a).trans_lt hab
  refine ⟨a^2/b,K/b,by positivity,(div_lt_one bp).mpr hab,by positivity,?_⟩
  intro n z
  let w := F^[n] z
  have e : bridge F.symm S.symm n z = S.symm^[n+1] (S w) := by
    rw [iterate_succ_apply,S.symm_apply_apply]; rfl
  have e' : bridge F.symm S.symm (n+1) z = S.symm^[n+1] (F w) :=
    congrArg (S.symm^[n+1]) (iterate_succ_apply' _ _ _)
  rw [e,e',dist_comm]
  calc
    _ ≤ dist (F w) (S w) / b^(n+1) :=
      (le_div_iff₀' (by positivity)).mpr (hs.down bp _ _ _ (by rw [hf.proj,hs.proj]))
    _ ≤ K * (a^n * ‖z‖)^2 / b^(n+1) := by
      have wz : ‖w.2‖ ≤ a^n * ‖z‖ := (hf.squeeze ha n z).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le z) (by positivity))
      exact div_le_div_of_nonneg_right ((h w).trans (by gcongr)) (by positivity)
    _ = K/b * ‖z‖ * ‖z‖ * (a^2/b)^n := by
      rw [div_pow,pow_succ,← pow_mul, mul_comm 2, pow_mul]
      ring
    _ ≤ _ := by gcongr; simp
end Fib

/-- For a nonlinear error which is linear in the fiber distance, this
    weight splits it into a base-controlled and a quadratic fiber term. -/
def weight (z : X × Y) : ℝ := ‖z.2‖ / (‖z.1‖ + ‖z.2‖)

theorem weight_zero_le (z : X × Y) : 0 ≤ weight z := by unfold weight; positivity

theorem weight_le_one (z : X × Y) : weight z ≤ 1 := by
  unfold weight
  exact div_le_one_of_le₀ (by simp) (by positivity)

theorem weight_eq (z : X × Y) : weight z * (‖z.1‖ + ‖z.2‖) = ‖z.2‖ := by
  by_cases h : ‖z.1‖ + ‖z.2‖ = 0
  · rw [h,mul_zero]; linarith [norm_nonneg z.1,norm_nonneg z.2]
  exact div_mul_cancel₀ _ h

theorem weight_var (x : X) (y w : Y) :
    |weight (x,y) - weight (x,w)| * ‖w‖ ≤ ‖y - w‖ := by
  have h0 := weight_zero_le (x,y)
  have h1 := weight_le_one (x,y)
  have h : (weight (x,y) - weight (x,w)) * (‖x‖ + ‖w‖) =
      (1-weight (x,y)) * (‖y‖-‖w‖) := by
    linear_combination (weight_eq (x,y)) - (weight_eq (x,w))
  calc
    _ ≤ |weight (x,y) - weight (x,w)| * (‖x‖ + ‖w‖) := by gcongr; simp
    _ = |(1-weight (x,y)) * (‖y‖-‖w‖)| := by
      rw [← h,abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖w‖)]
    _ ≤ ‖y-w‖ := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (abs_norm_sub_norm_le _ _)

structure Err (r : X × Y → Y) (ε K : ℝ) : Prop where
  cont : Continuous r
  zero : ∀ x, r (x,0) = 0
  lip : ∀ x y w, ‖r (x,y) - r (x,w)‖ ≤ ε * ‖y - w‖
  quad : ∀ z, ‖r z‖ ≤ K * ‖z‖ * ‖z.2‖

namespace Err
variable {r : X × Y → Y} {ε K : ℝ}

theorem le (h : Err r ε K) (z : X × Y) : ‖r z‖ ≤ ε * ‖z.2‖ := by
  simpa [h.zero] using h.lip z.1 z.2 0

theorem weighted (h : Err r ε K) (he : 0 ≤ ε) :
    Err (fun z => weight z • r z) (2*ε) K := by
  refine ⟨?_,by simp [h.zero],?_,?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : ‖z.1‖ + ‖z.2‖ = 0
    · have zz : z.2 = 0 := norm_eq_zero.mp (by linarith [norm_nonneg z.1, norm_nonneg z.2])
      have rz : r z = 0 := norm_le_zero_iff.mp (by simpa [zz] using h.le z)
      rw [ContinuousAt,rz,smul_zero,tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun p => ‖r p‖) (𝓝 z) (𝓝 0) by simpa [rz] using
          (h.cont.tendsto z).norm) (fun _ => norm_nonneg _) (fun p => by
            rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_zero_le p)]
            exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one p))
    · exact (show ContinuousAt (weight (X := X) (Y := Y)) z by
        unfold weight; fun_prop (disch := assumption)).smul h.cont.continuousAt
  · intro x y w
    have eq : weight (x,y) • r (x,y) - weight (x,w) • r (x,w) =
        weight (x,y) • (r (x,y) - r (x,w)) +
          (weight (x,y) - weight (x,w)) • r (x,w) := by rw [smul_sub,sub_smul]; abel
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (weight_zero_le _)]
    calc
      _ ≤ 1 * (ε * ‖y-w‖) + |weight (x,y)-weight (x,w)| * (ε * ‖w‖) := by
        gcongr
        · exact weight_le_one _
        · exact h.lip _ _ _
        · exact h.le _
      _ ≤ _ := by
        rw [mul_left_comm _ ε ‖w‖]
        nlinarith [mul_le_mul_of_nonneg_left (weight_var x y w) he]
  · intro z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_zero_le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one _)).trans (h.quad _)

theorem small (h : Err r ε K) (hk : 0 ≤ K) (z : X × Y) :
    ‖weight z • r z‖ ≤ K * ‖z.2‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_zero_le _)]
  have hn : ‖z‖ ≤ ‖z.1‖+‖z.2‖ := by rw [Prod.norm_def,max_le_iff]; constructor <;> simp
  calc
    _ ≤ weight z * (K * (‖z.1‖ + ‖z.2‖) * ‖z.2‖) :=
      mul_le_mul_of_nonneg_left ((h.quad z).trans (by gcongr)) (weight_zero_le _)
    _ = _ := by linear_combination K * ‖z.2‖ * weight_eq z

theorem diff (h : Err r ε K) (he : 0 ≤ ε) (z : X × Y) :
    ‖r z - weight z • r z‖ ≤ ε * ‖z.1‖ := by
  rw [← one_smul ℝ (r z), ← mul_smul, mul_one, ← sub_smul, norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (weight_le_one _))]
  calc
    _ ≤ (1-weight z)*(ε*‖z.2‖) :=
      mul_le_mul_of_nonneg_left (h.le _) (sub_nonneg.mpr (weight_le_one _))
    _ ≤ _ := by
      have hw : (1-weight z)*‖z.2‖ ≤ ‖z.1‖ := by
        nlinarith [weight_eq z,mul_le_mul_of_nonneg_right (weight_le_one z) (norm_nonneg z.1)]
      rw [mul_left_comm]
      gcongr
end Err

/-- Onto by the contraction mapping principle. -/
theorem onto_near [CompleteSpace X] {A : X ≃L[ℝ] X} {u : X → X} {e b : ℝ}
    (he : 0 ≤ e) (hb : e < b) (hA : ∀ x, b * ‖x‖ ≤ ‖A x‖)
    (h : ∀ x y, ‖u x - u y - A (x-y)‖ ≤ e * ‖x-y‖) : Surjective u := by
  intro z
  let f := fun x => A.symm (z - (u x - A x))
  have bp := he.trans_lt hb
  have hp : ContractingWith ⟨e/b, by positivity⟩ f := by
    refine ⟨(div_lt_one bp).mpr hb, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    change ‖f x - f y‖ ≤ e / b * ‖x - y‖
    rw [div_mul_eq_mul_div,le_div_iff₀' bp]
    refine (hA _).trans ?_
    unfold f
    rw [map_sub,A.apply_symm_apply,A.apply_symm_apply,
      show z - (u x - A x) - (z - (u y - A y)) = -(u x - u y - A (x-y)) by
        rw [map_sub]; abel,norm_neg]
    exact h x y
  obtain ⟨x,hx⟩ : ∃ x, f x = x := ⟨_,hp.fixedPoint_isFixedPt⟩
  have eq := congrArg A hx
  dsimp [f] at eq
  rw [A.apply_symm_apply] at eq
  refine ⟨x, (sub_eq_zero.mp ?_).symm⟩
  calc
    z - u x = (z - (u x - A x)) - A x := by abel
    _ = 0 := by rw [eq,sub_self]

theorem skew_homeo [CompleteSpace Y] {G : X ≃ₜ X} {C : Y ≃L[ℝ] Y}
    {r : X × Y → Y} {a b e K : ℝ}
    (he : 0 ≤ e) (hb : 0 < b)
    (hl : ∀ y, (b+e)*‖y‖ ≤ ‖C y‖) (hu : ∀ y, ‖C y‖ ≤ (a-e)*‖y‖)
    (hr : Err r e K) :
    ∃ H : X × Y ≃ₜ X × Y, Fib G a b H ∧ ∀ z, H z = (G z.1,C z.2 + r z) := by
  let u (z : X × Y) := (G z.1,C z.2 + r z)
  have proj (z) : (u z).1 = G z.1 := rfl
  have cont : Continuous u := by unfold u; have := hr.cont; fun_prop
  have pair (z w : X × Y) (h : z.1 = w.1) :
      b * dist z w ≤ dist (u z) (u w) ∧ dist (u z) (u w) ≤ a * dist z w := by
    rw [Fib.vdist h,Fib.vdist (show (u z).1 = (u w).1 by rw [proj,proj,h]),
      dist_eq_norm,dist_eq_norm]
    have eq : (u z).2 - (u w).2 = C (z.2 - w.2) + (r z - r w) := by
      dsimp [u]; rw [map_sub]; abel
    have er : ‖r z - r w‖ ≤ e*‖z.2 - w.2‖ := by
      simpa only [show (z.1,w.2) = w from Prod.ext h rfl, Prod.mk.eta] using hr.lip z.1 z.2 w.2
    rw [eq]
    constructor
    · linarith [hl (z.2 - w.2), norm_sub_le (C (z.2 - w.2) + (r z - r w)) (r z - r w),
        show ‖C (z.2 - w.2) + (r z - r w) - (r z - r w)‖ = ‖C (z.2 - w.2)‖ by simp]
    · linarith [hu (z.2 - w.2), norm_add_le (C (z.2 - w.2)) (r z - r w)]
  have bij : Bijective u := by
    constructor
    · intro z w hz
      have e1 := G.injective (show G z.1 = G w.1 from congrArg Prod.fst hz)
      by_contra hn
      have := (pair z w e1).1
      rw [hz,dist_self] at this
      exact (mul_pos hb (dist_pos.mpr hn)).not_ge this
    · rintro ⟨x,y⟩
      obtain ⟨w,hw⟩ := onto_near (u := fun t => C t + r (G.symm x,t)) he
        (show e < b+e by linarith) hl (fun s t => by
          rw [show C s + r (G.symm x,s) - (C t + r (G.symm x,t)) - C (s-t) =
              r (G.symm x,s) - r (G.symm x,t) by rw [map_sub]; abel]
          exact hr.lip _ _ _) y
      exact ⟨(G.symm x,w),Prod.ext (G.apply_symm_apply x) hw⟩
  let v := (Equiv.ofBijective u bij).symm
  have inv (z) : u (v z) = z := (Equiv.ofBijective u bij).apply_symm_apply z
  have first (z) : (v z).1 = G.symm z.1 := G.injective (by rw [← proj,inv,G.apply_symm_apply])
  have cv : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro z
    let p := fun w : X × Y => (G.symm w.1, (v z).2)
    have pz : p z = v z := Prod.ext (first _).symm rfl
    have pc : Continuous p := by unfold p; fun_prop
    have lim : Tendsto (fun w => dist w (u (p w)) / b + dist (p w) (v z)) (𝓝 z) (𝓝 0) := by
      simpa [pz,inv] using (((tendsto_id.dist ((cont.comp pc).tendsto z)).div_const b).add
        ((pc.tendsto z).dist (tendsto_const_nhds (x := v z))))
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => dist_nonneg) (fun w => (dist_triangle _ (p w) _).trans ?_)
    exact add_le_add_left ((le_div_iff₀' hb).mpr (by
      simpa only [inv] using (pair (v w) (p w) (first w)).1)) _
  let H : X × Y ≃ₜ X × Y := ⟨Equiv.ofBijective u bij,cont,cv⟩
  exact ⟨H,⟨proj,fun x => show C 0 + r (x,0) = 0 by simp [hr.zero],
    fun z w h => (pair z w h).2,fun z w h => (pair z w h).1⟩,fun _ => rfl⟩

theorem Tang.quad {A : X ≃L[ℝ] Y} {f g : X → Y} {K : ℝ} (h : Tang A f)
    (_hk : 0 ≤ K) (he : ∀ x, dist (f x) (g x) ≤ K * ‖x‖^2) : Tang A g := by
  have hz : g 0 = 0 := by
    have := he 0
    simpa [h.1] using this
  refine ⟨hz,?_⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have p : Tendsto (fun x : X => K * ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:X)).const_mul K)
  filter_upwards [((hasFDerivAt_iff_isLittleO.mp h.2).bound (half_pos hc)),
    p.eventually (gt_mem_nhds (half_pos hc))] with x h1 h2
  simp only [h.1,hz,sub_zero,ContinuousLinearEquiv.coe_coe] at h1 ⊢
  have est : ‖g x - f x‖ ≤ c / 2 * ‖x‖ := by
    rw [← dist_eq_norm,dist_comm]
    refine (he _).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_lt h2) (norm_nonneg _)
  rw [show g x - A x = (g x - f x) + (f x - A x) by abel]
  exact (norm_add_le _ _).trans (by linarith)

theorem Tang.prod {A : X ≃L[ℝ] X} {B : Y ≃L[ℝ] Y} {f : X → X} {g : Y → Y}
    (hf : Tang A f) (hg : Tang B g) :
    Tang (A.prodCongr B) (Prod.map f g) := by
  refine ⟨Prod.ext hf.1 hg.1,?_⟩
  exact (hf.2.comp (0:X × Y) (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
    (hg.2.comp (0:X × Y) (hasFDerivAt_snd (𝕜 := ℝ)))

theorem straighten [CompleteSpace X] [CompleteSpace Y]
    {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {G : X ≃ₜ X}
    {r : X × Y → Y} {a b g e K : ℝ}
    (he : 0 ≤ e) (hK : 0 ≤ K) (ha : 0 < a) (hab : a^2 < b) (hag : a < g)
    (hg : ∀ x, g * ‖x‖ ≤ ‖G x‖)
    (hl : ∀ y, (b+2*e)*‖y‖ ≤ ‖C y‖) (hu : ∀ y, ‖C y‖ ≤ (a-2*e)*‖y‖)
    (hr : Err r e K) (hg0 : Tang B G) :
    ∃ H : X × Y ≃ₜ X × Y, TId H ∧
      ∀ z : X × Y, H (G z.1,C z.2+r z) = (G (H z).1,C (H z).2) := by
  have bp := (sq_nonneg a).trans_lt hab
  obtain ⟨F,hf,ef⟩ := skew_homeo (a := a) (G := G) he bp
    (fun y => (mul_le_mul_of_nonneg_right (by linarith : b+e ≤ b+2*e)
      (norm_nonneg y)).trans (hl y))
    (fun y => (hu y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) hr
  obtain ⟨S,hs,es⟩ := skew_homeo (a := a) (G := G) (by positivity) bp hl hu (hr.weighted he)
  obtain ⟨D,hd,ed⟩ := skew_homeo (a := a) (G := G) (le_refl 0) bp
    (fun y => (mul_le_mul_of_nonneg_right (by linarith : b+0 ≤ b+2*e)
      (norm_nonneg y)).trans (hl y))
    (fun y => (hu y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (show Err (fun _ : X × Y => (0:Y)) 0 0 from
      ⟨continuous_const,by simp,by simp,by simp⟩)
  have Dval (z) : D z = (G z.1,C z.2) := by simp [ed]
  have td : Tang (B.prodCongr C) D := by
    rw [show (⇑D) = Prod.map (⇑G) (⇑C) from funext Dval]
    exact hg0.prod (show Tang C C from ⟨map_zero C,C.hasFDerivAt⟩)
  have df (z) : dist (D z) (F z) ≤ K * ‖z‖^2 := by
    rw [Dval,ef,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_comm]
    simpa [dist_eq_norm,sq,mul_assoc] using
      (hr.quad z).trans (mul_le_mul_of_nonneg_left (norm_snd_le z)
        (by positivity : 0 ≤ K*‖z‖))
  have ds (z) : dist (D z) (S z) ≤ K * ‖z.2‖^2 := by
    rw [Dval,es,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_comm]
    simpa [dist_eq_norm] using hr.small hK z
  have fs (z) : dist (F z) (S z) ≤ e * ‖z.1‖ := by
    rw [ef,es,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    simpa [dist_eq_norm] using hr.diff he z
  have tf := td.quad hK df
  have ts := td.quad (g := S) hK (fun z => (ds z).trans (by gcongr; exact norm_snd_le _))
  obtain ⟨P,tp,ep⟩ := bridge_conj tf ts (hf.slowApprox hs ha hag hg he fs)
    (hs.slowApprox hf ha hag hg he (fun z => by rw [dist_comm]; exact fs z))
  obtain ⟨Q,tq,eq⟩ := bridge_conj ts.inv td.inv
    (hs.fastApprox hd ha hab hK (fun z => by rw [dist_comm]; exact ds z))
    (hd.fastApprox hs ha hab hK ds)
  refine ⟨P.trans Q,tp.trans tq,fun z => ?_⟩
  rw [← ef,Homeomorph.trans_apply,ep,← Dval]
  apply D.symm.injective
  rw [D.symm_apply_apply,← eq,S.symm_apply_apply]
  rfl

/-- A small global Lipschitz error with quadratically vanishing local bounds. -/
structure Near (A : E ≃L[ℝ] E) (F : E ≃ₜ E) (ε : ℝ) : Prop where
  zero : F 0 = 0
  err : ∀ z w, ‖F z - F w - A (z-w)‖ ≤ ε * ‖z-w‖
  quad : ∃ K : ℝ, 0 ≤ K ∧ ∀ z w, ‖F z - F w - A (z-w)‖ ≤
    K * max ‖z‖ ‖w‖ * ‖z-w‖

namespace Near
variable {A : E ≃L[ℝ] E} {F : E ≃ₜ E} {ε ε' : ℝ}

theorem mono (h : Near A F ε) (le : ε ≤ ε') : Near A F ε' :=
  ⟨h.zero, fun z w => (h.err z w).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)), h.quad⟩

theorem tang (h : Near A F ε) : Tang A F := by
  obtain ⟨K,hk,he⟩ := h.quad
  refine Tang.quad (f := A) ⟨map_zero A,A.hasFDerivAt⟩ hk (fun z => ?_)
  rw [dist_comm,dist_eq_norm]
  simpa [h.zero,sq,mul_assoc] using he z 0
end Near

/-- The metric separation conditions used to construct the full leaves. -/
def Wide (z w : X × Y) : Prop := dist z.2 w.2 ≤ dist z.1 w.1

theorem Wide.dist_eq {z w : X × Y} (h : Wide z w) : dist z w = dist z.1 w.1 :=
  Prod.dist_eq.trans (max_eq_left h)

theorem wide_refl (z : X × Y) : Wide z z := by simp [Wide]

structure Cone (F : X × Y ≃ₜ X × Y) (g a : ℝ) : Prop where
  gpos : 0 < g
  apos : 0 < a
  gap : a < g
  lower : ∀ z w, Wide z w → g * dist z w ≤ dist (F z).1 (F w).1
  upper : ∀ z w, Wide z w → dist (F z).2 (F w).2 ≤ a * dist z w
  back : ∀ z w, ¬Wide (F z) (F w) → dist (F z) (F w) ≤ a * dist z w
  graph : ∀ u : X → Y, (∀ x y, dist (u x) (u y) ≤ dist x y) →
    Surjective fun x => (F (x,u x)).1

def Track (F : X × Y ≃ₜ X × Y) (z w : X × Y) : Prop :=
  ∀ n : ℕ, Wide (F.symm^[n] z) (F.symm^[n] w)

namespace Cone
variable {F : X × Y ≃ₜ X × Y} {g a : ℝ}

theorem fwd (h : Cone F g a) {z w : X × Y} (hz : Wide z w) : Wide (F z) (F w) :=
  (h.upper _ _ hz).trans ((mul_le_mul_of_nonneg_right h.gap.le dist_nonneg).trans (h.lower _ _ hz))

theorem tracks (h : Cone F g a) {z w : X × Y} (hz : Track F z w) : Track F (F z) (F w) := by
  rintro (_|n)
  · exact h.fwd (hz 0)
  · simp only [iterate_succ_apply,F.symm_apply_apply]; exact hz n

theorem shrink (h : Cone F g a) {z w : X × Y} (hz : Track F z w) (n : ℕ) :
    g^n * dist (F.symm^[n] z) (F.symm^[n] w) ≤ dist z w := by
  induction n with
  | zero => simp
  | succ n ih =>
    have low := h.lower _ _ (hz n.succ)
    simp only [iterate_succ_apply', F.apply_symm_apply] at low
    rw [← iterate_succ_apply' (⇑F.symm),← iterate_succ_apply' (⇑F.symm)] at low
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (low.trans (hz n).dist_eq.ge)
      (pow_nonneg h.gpos.le _)).trans ih

theorem grow (h : Cone F g a) {z w : X × Y} (he : ¬Wide z w) (n : ℕ) :
    dist z w ≤ a^n * dist (F.symm^[n] z) (F.symm^[n] w) ∧
    ¬ Wide (F.symm^[n] z) (F.symm^[n] w) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hh : ¬ Wide (F (F.symm^[n+1] z)) (F (F.symm^[n+1] w)) := by
      simp only [iterate_succ_apply',F.apply_symm_apply]; exact ih.2
    have low := h.back _ _ hh
    simp only [iterate_succ_apply',F.apply_symm_apply] at low
    rw [← iterate_succ_apply' (⇑F.symm),← iterate_succ_apply' (⇑F.symm)] at low
    rw [pow_succ,mul_assoc]
    exact ⟨ih.1.trans (mul_le_mul_of_nonneg_left low (pow_nonneg h.apos.le _)),
      fun ht => hh (h.fwd ht)⟩

theorem joined (h : Cone F g a) {z u w : X × Y}
    (hz : Track F z u) (hw : Track F w u) : Wide z w := by
  by_contra hn
  have gp := h.gpos
  have rp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg h.apos.le gp.le) ((div_lt_one gp).mpr h.gap)
  have est (n : ℕ) : dist z w ≤ (a/g)^n * (dist z u + dist w u) := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    let v := (⇑F.symm)^[n]
    calc
      _ ≤ g^n * (a^n * dist (v z) (v w)) :=
        mul_le_mul_of_nonneg_left (h.grow hn n).1 (by positivity)
      _ = a^n * (g^n * dist (v z) (v w)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.apos.le _)
        refine (mul_le_mul_of_nonneg_left (dist_triangle_right (v z) (v w) (v u))
          (by positivity : 0 ≤ g^n)).trans ?_
        rw [mul_add]
        exact add_le_add (h.shrink hz _) (h.shrink hw _)
  have d : dist z w ≤ 0 := by
    simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds (rp.mul_const (dist z u + dist w u)) est
  exact hn ((dist_le_zero.mp d).symm ▸ wide_refl z)

theorem close (h : Cone F g a) {z u w : X × Y}
    (hz : Track F z u) (hw : Track F w u) : dist z.2 w.2 ≤ a/g * dist z.1 w.1 := by
  have hh : Wide (F.symm z) (F.symm w) := h.joined (u := F.symm u)
    (fun n => hz (n+1)) (fun n => hw (n+1))
  have low := h.lower _ _ hh
  have high := h.upper _ _ hh
  simp only [Homeomorph.apply_symm_apply] at low high
  rw [div_mul_eq_mul_div,le_div_iff₀ h.gpos]
  nlinarith [mul_le_mul_of_nonneg_left low h.apos.le, mul_le_mul_of_nonneg_right high h.gpos.le]

theorem finite (h : Cone F g a) (n : ℕ) (z : X × Y) :
    ∃ u : X → Y, (∀ x y, dist (u x) (u y) ≤ dist x y) ∧
      ∀ x, ∀ k ≤ n, Wide (F.symm^[k] (x,u x)) (F.symm^[k] z) := by
  induction n generalizing z with
  | zero =>
    refine ⟨fun _ => z.2, by simp, fun x k hk => ?_⟩
    have : k = 0 := by omega
    simp [this,Wide]
  | succ n ih =>
    obtain ⟨u,hu,hw⟩ := ih (F.symm z)
    choose v hv using h.graph u hu
    let w := fun x => (F (v x,u (v x))).2
    have eq (x) : (x,w x) = F (v x,u (v x)) := Prod.ext (hv x).symm rfl
    refine ⟨w,?_,?_⟩
    · intro x y
      change Wide (x,w x) (y,w y)
      rw [eq,eq]
      exact h.fwd (hu _ _)
    · intro x k hk
      rw [eq]
      cases k with
      | zero =>
        have ht := h.fwd (hw (v x) 0 (Nat.zero_le _))
        simpa using ht
      | succ k =>
        rw [iterate_succ_apply,F.symm_apply_apply,iterate_succ_apply]
        exact hw (v x) k (by omega)

theorem point [ProperSpace Y] (h : Cone F g a) (z : X × Y) (x : X) :
    ∃! y : Y, Track F (x,y) z := by
  choose u hu hw using fun n => h.finite n z
  obtain ⟨y,_,φ,hφ,hlim⟩ := (isCompact_closedBall z.2 (dist x z.1)).tendsto_subseq
    (x := fun n => u n x) (fun n => hw n x 0 (Nat.zero_le _))
  have ht : Track F (x,y) z := by
    intro k
    have cp : Continuous fun b : Y => F.symm^[k] (x,b) :=
      (F.symm.continuous.iterate k).comp (continuous_const.prodMk continuous_id)
    have cl : IsClosed {b : Y | Wide (F.symm^[k] (x,b)) (F.symm^[k] z)} :=
      isClosed_le (cp.snd.dist continuous_const) (cp.fst.dist continuous_const)
    apply cl.mem_of_tendsto hlim
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with m hm
    exact hw (φ m) x k hm
  refine ⟨y,ht,fun b hb => dist_le_zero.mp ?_⟩
  simpa [Wide] using h.joined hb ht
end Cone

theorem Track.back {F : X × Y ≃ₜ X × Y} {z w} (t : Track F z w) :
    Track F (F.symm z) (F.symm w) := fun n => t (n+1)

theorem track_closed (F : X × Y ≃ₜ X × Y) :
    IsClosed {p : (X × Y) × X × Y | Track F p.1 p.2} := by
  simp only [Track,Wide,Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  have c := F.symm.continuous.iterate i
  exact isClosed_le ((c.comp continuous_fst).snd.dist (c.comp continuous_snd).snd)
    ((c.comp continuous_fst).fst.dist (c.comp continuous_snd).fst)

/-- The slope of the leaves tends uniformly to zero at the origin. -/
def Flat (F : X × Y ≃ₜ X × Y) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ p : (X × Y) × X × Y in 𝓝 0,
    Track F p.1 p.2 → dist p.1.2 p.2.2 ≤ c * dist p.1 p.2

theorem flat_of_near {F : X × Y ≃ₜ X × Y} {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y}
    {ε a g : ℝ} (hf : Near (B.prodCongr C) F ε) (h : Cone F g a)
    (hc : ∀ y, ‖C y‖ ≤ a * ‖y‖) : Flat F := by
  obtain ⟨K,hk,he⟩ := hf.quad
  have f0 : F.symm 0 = 0 := F.injective (by rw [F.apply_symm_apply,hf.zero])
  obtain ⟨d,hd,hg⟩ := exists_between h.gap
  have gp := h.gpos
  have dp := h.apos.trans hd
  have rp : 0 < d/g := by positivity
  have it (n : ℕ) : ∀ᶠ p : (X × Y) × X × Y in 𝓝 0,
      Track F p.1 p.2 → dist p.1.2 p.2.2 ≤ (d/g)^n * dist p.1 p.2 := by
    induction n with
    | zero =>
      filter_upwards with p _
      simp [Prod.dist_eq]
    | succ n ih =>
      have tc : Tendsto (fun p : (X × Y) × X × Y => (F.symm p.1,F.symm p.2))
          (𝓝 0) (𝓝 0) := by
        have cp := (F.symm.continuous.comp continuous_fst).prodMk
          (F.symm.continuous.comp continuous_snd)
        simpa [Function.comp_def,f0] using! cp.tendsto (0 : (X × Y) × X × Y)
      have sm : ∀ᶠ p : (X × Y) × X × Y in 𝓝 0,
          K * max ‖p.1‖ ‖p.2‖ < (d-a)*(d/g)^n := by
        have ht : Tendsto (fun p : (X × Y) × X × Y => K * max ‖p.1‖ ‖p.2‖)
            (𝓝 0) (𝓝 0) := by
          simpa using (show Continuous (fun p : (X × Y) × X × Y =>
            K * max ‖p.1‖ ‖p.2‖) by fun_prop).tendsto 0
        exact ht.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hd) (pow_pos rp _)))
      filter_upwards [tc.eventually ih, tc.eventually sm] with p ip sp hp
      let z := F.symm p.1
      let w := F.symm p.2
      have tr : Track F z w := hp.back
      have le0 := ip tr
      change dist z.2 w.2 ≤ (d/g)^n * dist z w at le0
      have ez : F z = p.1 := F.apply_symm_apply _
      have ew : F w = p.2 := F.apply_symm_apply _
      have lower : g * dist z w ≤ dist p.1 p.2 := by
        have ls := h.lower z w (tr 0)
        rw [ez,ew] at ls
        exact ls.trans ((show Wide p.1 p.2 from hp 0).dist_eq.ge)
      have est : dist (F z).2 (F w).2 ≤
          K * max ‖z‖ ‖w‖ * dist z w + a * dist z.2 w.2 := by
        rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
        have hq : ‖(F z).2 - (F w).2 - C (z.2 - w.2)‖ ≤ _ :=
          (norm_snd_le _).trans (he z w)
        exact (norm_le_norm_sub_add _ (C (z.2-w.2))).trans (add_le_add hq (hc _))
      rw [ez,ew] at est
      refine est.trans ?_
      change K * max ‖z‖ ‖w‖ < (d-a)*(d/g)^n at sp
      calc
        _ ≤ (d-a)*(d/g)^n * dist z w + a * ((d/g)^n * dist z w) :=
          add_le_add (mul_le_mul_of_nonneg_right sp.le dist_nonneg)
            (mul_le_mul_of_nonneg_left le0 h.apos.le)
        _ = (d/g)^(n+1) * (g * dist z w) := by rw [pow_succ]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)
  intro c hpos
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one rp.le
    ((div_lt_one gp).mpr hg)).eventually (gt_mem_nhds hpos)).exists
  filter_upwards [it n] with p hp htr
  exact (hp htr).trans (mul_le_mul_of_nonneg_right (le_of_lt hn) dist_nonneg)

theorem cone_of_near [CompleteSpace X] {F : X × Y ≃ₜ X × Y}
    {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {e a g : ℝ} (hf : Near (B.prodCongr C) F e)
    (he : 0 ≤ e) (hea : e ≤ a) (ha : 0 < a) (hag : a < g)
    (hb : ∀ x, (g+e)*‖x‖ ≤ ‖B x‖) (hc : ∀ y, ‖C y‖ ≤ (a-e)*‖y‖) :
    Cone F g a := by
  have up (z w : X × Y) : dist (F z).2 (F w).2 ≤ a * dist z w := by
    rw [dist_eq_norm,dist_eq_norm]
    have h1 : ‖(F z).2 - (F w).2 - C (z.2-w.2)‖ ≤ _ :=
      (norm_snd_le _).trans (hf.err z w)
    have h2 : ‖C (z.2-w.2)‖ ≤ (a-e)*‖z-w‖ := by
      exact (hc _).trans (mul_le_mul_of_nonneg_left (norm_snd_le (z-w)) (sub_nonneg.mpr hea))
    linarith [norm_le_norm_sub_add ((F z).2 - (F w).2) (C (z.2-w.2))]
  refine ⟨ha.trans hag,ha,hag,?_,fun z w _ => up z w,?_,?_⟩
  · intro z w hz
    have lo : ‖(F z).1 - (F w).1 - B (z.1-w.1)‖ ≤ e*‖z-w‖ :=
      (norm_fst_le _).trans (hf.err z w)
    have e1 : ‖z-w‖ = ‖z.1-w.1‖ := by simpa [dist_eq_norm] using hz.dist_eq
    rw [dist_eq_norm,dist_eq_norm]
    rw [e1] at lo ⊢
    linarith [hb (z.1-w.1), abs_norm_sub_norm_le ((F z).1 - (F w).1) (B (z.1-w.1)),
      neg_le_abs (‖(F z).1 - (F w).1‖ - ‖B (z.1-w.1)‖)]
  · intro z w hw
    rw [Prod.dist_eq,max_eq_right (le_of_not_ge hw)]
    exact up z w
  · intro u hu
    apply onto_near he (by linarith : e < g+e) hb
    intro x y
    have h1 : Wide (x,u x) (y,u y) := hu x y
    have h2 := (norm_fst_le _).trans (hf.err (x,u x) (y,u y))
    rw [← dist_eq_norm (x,u x) (y,u y),h1.dist_eq,dist_eq_norm] at h2
    exact h2

theorem continuous_of_relation [ProperSpace Y] {r : X → Y → Prop} {f : X → Y}
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖) (h : ∀ x, r x (f x))
    (uniq : ∀ x y, r x y → y = f x)
    (cl : IsClosed {p : X × Y | r p.1 p.2}) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_of_subseq_tendsto
  intro u hu
  have hbound : ∀ᶠ n in atTop, f (u n) ∈ Metric.closedBall 0 (C * ‖x‖ + 1) := by
    filter_upwards [(hu.norm.const_mul C).eventually
      (gt_mem_nhds (show C*‖x‖ < C*‖x‖+1 by linarith))] with n hn
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hb _).trans (le_of_lt hn)
  obtain ⟨y,_,φ,hφ,hy⟩ := (isCompact_closedBall _ _).tendsto_subseq'
    (x := fun n => f (u n)) hbound.frequently
  have hr : r x y := cl.mem_of_tendsto ((hu.comp hφ.tendsto_atTop).prodMk_nhds hy)
    (Eventually.of_forall fun n => h _)
  exact ⟨φ, uniq x y hr ▸ hy⟩

def flipInv (F : X × Y ≃ₜ X × Y) : Y × X ≃ₜ Y × X :=
  ((Homeomorph.prodComm Y X).trans F.symm).trans (Homeomorph.prodComm X Y)

def Fast (F : X × Y ≃ₜ X × Y) (p q : X × Y) :=
  Track (flipInv F) p.swap q.swap

theorem Track.symm {F : X × Y ≃ₜ X × Y} {z w} (t : Track F z w) : Track F w z := by
  intro n
  simpa only [Wide, dist_comm] using (show Wide (F.symm^[n] z) (F.symm^[n] w) from t n)

theorem Fast.symm {F : X × Y ≃ₜ X × Y} {z w} (t : Fast F z w) : Fast F w z :=
  Track.symm t

theorem Fast.apply {F : X × Y ≃ₜ X × Y} {z w} (t : Fast F z w) : Fast F (F z) (F w) :=
  Track.back t

theorem Fast.eq_dist {F : X × Y ≃ₜ X × Y} {z w} (t : Fast F z w) :
    dist z w = dist z.2 w.2 :=
  Prod.dist_eq.trans (max_eq_right ((show Track (flipInv F) z.swap w.swap from t) 0))

/-- Lipschitz graph selected by tracking 0. -/
theorem center_graph [ProperSpace Y] {F : X × Y ≃ₜ X × Y} {g a : ℝ}
    (hf : Cone F g a) :
    ∃ u : X → Y, u 0 = 0 ∧ (∀ x y, dist (u x) (u y) ≤ dist x y) ∧
      ∀ z, Track F z 0 ↔ z.2 = u z.1 := by
  choose u hu using fun x => (hf.point 0 x).exists
  have e (z) : Track F z 0 ↔ z.2 = u z.1 := by
    constructor
    · intro hz
      exact (hf.point 0 z.1).unique hz (hu z.1)
    · intro h
      convert hu z.1 using 1
      exact (Prod.ext rfl h)
  exact ⟨u,((e 0).mp (fun _ => wide_refl _)).symm,fun x y => hf.joined (hu x) (hu y),e⟩

/-- Lifts over the center graph along the transverse contracting leaves. -/
def Lift (F : X × Y ≃ₜ X × Y) (u : X → Y) (z p : X × Y) : Prop :=
  Fast F p (z.1,u z.1) ∧ p.2 = u z.1 + z.2

theorem Lift.uniq {F : X × Y ≃ₜ X × Y} {u : X → Y} {g a : ℝ}
    (hc : Cone (flipInv F) g a) {z p q} (hp : Lift F u z p) (hq : Lift F u z q) :
    p = q := by
  have h : dist p.1 q.1 ≤ dist p.2 q.2 := hc.joined hp.1 hq.1
  have d : p.2 = q.2 := hp.2.trans hq.2.symm
  exact Prod.ext (dist_le_zero.mp (by simpa [d] using h)) d

theorem Lift.bound {F : X × Y ≃ₜ X × Y} {u : X → Y}
    (hu : ∀ x, ‖u x‖ ≤ ‖x‖) {z p} (hp : Lift F u z p) :
    ‖p‖ ≤ 2 * ‖z‖ := by
  have h : dist p (z.1,u z.1) = ‖z.2‖ := by
    rw [hp.1.eq_dist,hp.2]; simp [dist_eq_norm]
  have e : ‖(z.1,u z.1)‖ ≤ ‖z‖ := by
    rw [Prod.norm_def]; exact max_le (norm_fst_le z) ((hu _).trans (norm_fst_le z))
  have := dist_triangle p (z.1,u z.1) 0
  rw [h,dist_zero_right,dist_zero_right] at this
  linarith [norm_snd_le z]

namespace Lift
variable {F : X × Y ≃ₜ X × Y} {u : X → Y} {g a : ℝ}

theorem same (hc : Cone (flipInv F) g a)
    (hu : ∀ x y, dist (u x) (u y) ≤ dist x y)
    {z w p} (hz : Lift F u z p) (hw : Lift F u w p) : z = w := by
  have small : dist z.1 w.1 ≤ a/g * dist (u z.1) (u w.1) :=
    hc.close hz.1.symm hw.1.symm
  have k := div_nonneg hc.apos.le hc.gpos.le
  have lt := (div_lt_one hc.gpos).mpr hc.gap
  have d : z.1 = w.1 := by
    by_contra ne
    exact (mul_lt_of_lt_one_left (dist_pos.mpr ne) lt).not_ge
      (small.trans (mul_le_mul_of_nonneg_left (hu _ _) k))
  exact Prod.ext d (add_left_cancel (show u w.1 + z.2 = u w.1 + w.2 by
    simpa [d] using hz.2.symm.trans hw.2))

theorem bound_inv (hc : Cone (flipInv F) g a) (hu : ∀ x, ‖u x‖ ≤ ‖x‖)
    {z p} (hp : Lift F u z p) : ‖z‖ ≤ 2 / (1-a/g) * ‖p‖ := by
  have k := div_nonneg hc.apos.le hc.gpos.le
  have lt := (div_lt_one hc.gpos).mpr hc.gap
  have e : dist p.2 (u z.1) = ‖z.2‖ := by rw [hp.2]; simp [dist_eq_norm]
  have h : dist p.1 z.1 ≤ a/g * dist p.2 (u z.1) :=
    hc.close hp.1 (show Track (flipInv F) (z.1,u z.1).swap (z.1,u z.1).swap from
      fun _ => wide_refl _)
  rw [e] at h
  have h1 := norm_le_norm_sub_add z.1 p.1
  rw [← dist_eq_norm,dist_comm] at h1
  have h2 := norm_sub_le p.2 (u z.1)
  rw [← dist_eq_norm,e] at h2
  rw [div_mul_eq_mul_div,le_div_iff₀' (sub_pos.mpr lt),Prod.norm_def z]
  have hx := norm_fst_le p
  have hy := norm_snd_le p
  rcases le_total ‖z.1‖ ‖z.2‖ with t | t
  · rw [max_eq_right t]; nlinarith [hu z.1]
  · rw [max_eq_left t]; nlinarith [norm_nonneg p]

theorem onto [ProperSpace X] (hc : Cone (flipInv F) g a)
    (hu : ∀ x y, dist (u x) (u y) ≤ dist x y)
    (p : X × Y) : ∃ z, Lift F u z p := by
  choose l hl using fun x => (hc.point p.swap (u x)).exists
  have hcon : ContractingWith ⟨a/g,div_nonneg hc.apos.le hc.gpos.le⟩ l := by
    refine ⟨(div_lt_one hc.gpos).mpr hc.gap,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    exact (hc.close (hl x) (hl y)).trans (mul_le_mul_of_nonneg_left (hu _ _)
      (div_nonneg hc.apos.le hc.gpos.le))
  obtain ⟨x,hx⟩ : ∃ x, l x = x := ⟨_,hcon.fixedPoint_isFixedPt⟩
  have t := hl x
  rw [hx] at t
  exact ⟨(x,p.2-u x),t.symm,by simp⟩

theorem chart [ProperSpace X] [ProperSpace Y] (hc : Cone (flipInv F) g a)
    (hu : ∀ x y, dist (u x) (u y) ≤ dist x y) (h0 : u 0 = 0) :
    ∃ L : X × Y ≃ₜ X × Y, ∀ z, Lift F u z (L z) := by
  have un (x) : ‖u x‖ ≤ ‖x‖ := by simpa [h0] using hu x 0
  have uc : Continuous u :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using hu)).continuous
  have ex (z : X × Y) : ∃ p, Lift F u z p := by
    obtain ⟨x,hx⟩ := (hc.point (z.1,u z.1).swap (u z.1+z.2)).exists
    exact ⟨(x,u z.1+z.2),hx,rfl⟩
  choose L hL using ex
  choose R hR using onto hc hu
  have cl : IsClosed {p : (X × Y) × X × Y | Lift F u p.1 p.2} := by
    have c : Continuous (fun p : (X × Y) × X × Y =>
        (p.2.swap,(p.1.1,u p.1.1).swap)) := by fun_prop
    exact ((track_closed (flipInv F)).preimage c).inter
      (isClosed_eq (by fun_prop : Continuous (fun p : (X × Y) × X × Y => p.2.2))
        (by fun_prop : Continuous (fun p : (X × Y) × X × Y => u p.1.1 + p.1.2)))
  have cd : Continuous L := continuous_of_relation (r := Lift F u)
    (fun z => bound un (hL z)) hL (fun z p h => uniq hc h (hL z)) cl
  have ce : Continuous R := continuous_of_relation (r := fun p z => Lift F u z p)
    (fun p => bound_inv hc un (hR p)) hR (fun p z h => same hc hu h (hR p))
    (cl.preimage continuous_swap)
  exact ⟨⟨⟨L,R,fun z => same hc hu (hR _) (hL z), fun p => uniq hc (hL _) (hR p)⟩,cd,ce⟩,hL⟩

theorem tang {L : X × Y ≃ₜ X × Y} (hc : Cone (flipInv F) g a)
    (hu : ∀ x y, dist (u x) (u y) ≤ dist x y) (h0 : u 0 = 0)
    (hor : ∀ x, Track F (x,u x) 0)
    (hL : ∀ z, Lift F u z (L z)) (hf : Flat F) (hb : Flat (flipInv F)) :
    TId L := by
  have uc : Continuous u :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using hu)).continuous
  have l0 : L 0 = 0 :=
    uniq hc (hL 0) (by
      simp only [Lift,Prod.fst_zero,Prod.snd_zero,h0,add_zero]
      exact ⟨fun _ => wide_refl _,trivial⟩)
  refine ⟨l0,?_⟩
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hpos
  have lim1 : Tendsto (fun z : X × Y => ((z.1,u z.1), (0 : X × Y))) (𝓝 0) (𝓝 0) := by
    simpa [h0] using! (show Continuous (fun z : X × Y => ((z.1,u z.1), (0 : X × Y))) by
      fun_prop).tendsto 0
  have lim2 : Tendsto (fun z : X × Y => ((L z).swap,(z.1,u z.1).swap)) (𝓝 0) (𝓝 0) := by
    simpa [l0,h0] using! (show Continuous (fun z : X × Y => ((L z).swap,(z.1,u z.1).swap)) by
      fun_prop).tendsto 0
  filter_upwards [lim1.eventually (hf c hpos),lim2.eventually (hb c hpos)] with z h1 h2
  have h3 : ‖u z.1‖ ≤ c * ‖z.1‖ := by
    have hz : Wide (z.1,u z.1) 0 := hor z.1 0
    simpa only [hz.dist_eq,Prod.snd_zero,Prod.fst_zero,dist_zero_right] using h1 (hor z.1)
  have h4 : ‖(L z).1 - z.1‖ ≤ c * ‖z.2‖ := by
    have hh := h2 (hL z).1
    have fd : dist (L z).swap (z.1,u z.1).swap = ‖z.2‖ := by
      have e : Wide (L z).swap (z.1,u z.1).swap := (hL z).1 0
      rw [e.dist_eq]; simp [dist_eq_norm,(hL z).2]
    rw [fd,dist_eq_norm] at hh
    exact hh
  simp only [l0,sub_zero,ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
  rw [Prod.norm_def (L z - z),max_le_iff]
  refine ⟨h4.trans (mul_le_mul_of_nonneg_left (norm_snd_le z) hpos.le),?_⟩
  change ‖(L z).2-z.2‖ ≤ _
  rw [(hL z).2,add_sub_cancel_right]
  exact h3.trans (mul_le_mul_of_nonneg_left (norm_fst_le z) hpos.le)

end Lift

structure Reduction (C : Y ≃L[ℝ] Y) (F : X × Y ≃ₜ X × Y) (G : X ≃ₜ X)
    (σ : X → X × Y) (H : X × Y ≃ₜ X × Y) : Prop where
  z : σ 0 = 0
  proj : ∀ x, (σ x).1 = x
  lip : ∀ x y, dist (σ x) (σ y) ≤ dist x y
  inv : ∀ x, F (σ x) = σ (G x)
  tang : TId H
  conj : ∀ p, H (F p) = (G (H p).1,C (H p).2)

theorem graph_map {F : X × Y ≃ₜ X × Y} {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y}
    {e g a : ℝ} (h : Near (B.prodCongr C) F e) (hc : Cone F g a)
    {u : X → Y} (hu : ∀ x y, dist (u x) (u y) ≤ dist x y) (h0 : u 0 = 0)
    (t : ∀ z, Track F z 0 ↔ z.2 = u z.1) :
    ∃ G : X ≃ₜ X, Near B G e ∧ (∀ x, g * ‖x‖ ≤ ‖G x‖) ∧
      ∀ x, F (x,u x) = (G x,u (G x)) := by
  let σ := fun x => (x,u x)
  have uc : Continuous u :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using hu)).continuous
  have f (x) : F (σ x) = ((F (σ x)).1,u (F (σ x)).1) := by
    have hh := hc.tracks ((t (σ x)).mpr rfl)
    rw [h.zero] at hh
    exact Prod.ext rfl ((t _).mp hh)
  have b (x) : F.symm (σ x) = ((F.symm (σ x)).1,u (F.symm (σ x)).1) := by
    have hh := Track.back ((t (σ x)).mpr rfl)
    rw [h.tang.inv.1] at hh
    exact Prod.ext rfl ((t _).mp hh)
  let G : X ≃ₜ X :=
    ⟨⟨fun x => (F (σ x)).1,fun x => (F.symm (σ x)).1,
      fun x => by change (F.symm ((F (σ x)).1,u (F (σ x)).1)).1 = x
                  rw [← f,F.symm_apply_apply],
      fun x => by change (F ((F.symm (σ x)).1,u (F.symm (σ x)).1)).1 = x
                  rw [← b,F.apply_symm_apply]⟩,
      by change Continuous (fun x => (F (x,u x)).1); fun_prop,
      by change Continuous (fun x => (F.symm (x,u x)).1); fun_prop⟩
  have s0 : σ 0 = 0 := Prod.ext rfl h0
  have sw (x y) : Wide (σ x) (σ y) := hu x y
  have se (x y) : ‖σ x - σ y‖ = ‖x-y‖ := by
    rw [← dist_eq_norm, (sw x y).dist_eq,dist_eq_norm]
  have sn (x) : ‖σ x‖ = ‖x‖ := by simpa [s0] using se x 0
  refine ⟨G,⟨?_,?_,?_⟩,?_,f⟩
  · change (F (σ 0)).1 = 0
    rw [s0,h.zero]; rfl
  · intro x y
    have := (norm_fst_le _).trans (h.err (σ x) (σ y))
    rw [se] at this
    exact this
  · obtain ⟨K,hk,he⟩ := h.quad
    refine ⟨K,hk,fun x y => ?_⟩
    have := (norm_fst_le _).trans (he (σ x) (σ y))
    rw [se,sn,sn] at this
    exact this
  · intro x
    have := hc.lower _ _ (sw x 0)
    rw [s0,h.zero,dist_zero_right,sn,Prod.fst_zero,dist_zero_right] at this
    exact this

theorem leaf_skew {F L : X × Y ≃ₜ X × Y} {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y}
    {G : X ≃ₜ X} {e g a : ℝ} (h : Near (B.prodCongr C) F e) (hc : Cone (flipInv F) g a)
    {u : X → Y} (hu : ∀ x y, dist (u x) (u y) ≤ dist x y) (h0 : u 0 = 0)
    (hL : ∀ z, Lift F u z (L z)) (hg : ∀ x, F (x,u x) = (G x,u (G x))) :
    ∃ r K, 0 ≤ K ∧ Err r e K ∧ ∀ z, F (L z) = L (G z.1,C z.2 + r z) := by
  have uc : Continuous u :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using hu)).continuous
  have un (x) : ‖u x‖ ≤ ‖x‖ := by simpa [h0] using hu x 0
  let r := fun z : X × Y => (F (L z)).2 - u (G z.1) - C z.2
  have l0 (x) : L (x,0) = (x,u x) :=
    Lift.uniq hc (hL _) ⟨fun _ => wide_refl _,(add_zero _).symm⟩
  have r0 (x) : r (x,0) = 0 := by simp [r,l0,hg]
  have d (x : X) (y w : Y) : ‖L (x,y) - L (x,w)‖ = ‖y-w‖ := by
    have hw : dist (L (x,y)).1 (L (x,w)).1 ≤ dist (L (x,y)).2 (L (x,w)).2 :=
      hc.joined (hL (x,y)).1 (hL (x,w)).1
    rw [← dist_eq_norm,Prod.dist_eq,max_eq_right hw,(hL _).2,(hL _).2]
    simp [dist_eq_norm]
  have rd (x y w) : ‖r (x,y)-r (x,w)‖ ≤
      ‖F (L (x,y)) - F (L (x,w)) - (B.prodCongr C) (L (x,y) - L (x,w))‖ := by
    refine le_trans ?_ (norm_snd_le _)
    change _ ≤ ‖(F (L (x,y))).2 - (F (L (x,w))).2 - C ((L (x,y)).2 - (L (x,w)).2)‖
    rw [(hL _).2,(hL _).2]
    simp only [r,add_sub_add_left_eq_sub,map_sub]
    exact le_of_eq (congrArg norm (by abel))
  obtain ⟨K,hk,he⟩ := h.quad
  refine ⟨r,K*2,by positivity,⟨by unfold r; fun_prop,r0,?_,?_⟩,?_⟩
  · intro x y w
    exact (rd x y w).trans ((h.err _ _).trans (by rw [d]))
  · rintro ⟨x,y⟩
    have h1 := (rd x y 0).trans (he _ _)
    rw [r0,sub_zero,d,sub_zero] at h1
    have h2 : ‖L (x,0)‖ ≤ 2 * ‖(x,y)‖ := by
      apply (Lift.bound un (hL _)).trans
      simp [Prod.norm_def]
    rw [mul_assoc K 2]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le (Lift.bound un (hL _)) h2) hk) (norm_nonneg _))
  · intro z
    refine Lift.uniq hc ?_ (hL _)
    have ht := (hL z).1.apply
    rw [hg] at ht
    exact ⟨ht,by simp only [r]; abel⟩

theorem peel_aux [ProperSpace X] [ProperSpace Y] {F : X × Y ≃ₜ X × Y}
    {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {e g a b g' a' : ℝ}
    (hf : Near (B.prodCongr C) F e) (hc : Cone F g a) (hd : Cone (flipInv F) g' a')
    (t : Flat F) (s : Flat (flipInv F))
    (he : 0 ≤ e) (hab : a^2 < b)
    (hl : ∀ y, (b+2*e)*‖y‖ ≤ ‖C y‖) (hu : ∀ y, ‖C y‖ ≤ (a-2*e)*‖y‖) :
    ∃ G σ H, Near B G e ∧ Reduction C F G σ H := by
  obtain ⟨u,h0,h1,h2⟩ := center_graph hc
  obtain ⟨L,hL⟩ := Lift.chart hd h1 h0
  have tL := Lift.tang hd h1 h0 (fun x => (h2 (x,u x)).mpr rfl) hL t s
  obtain ⟨G,hg,gl,gi⟩ := graph_map hf hc h1 h0 h2
  obtain ⟨r,K,hk,hr,eq⟩ := leaf_skew hf hd h1 h0 hL gi
  obtain ⟨P,tp,pe⟩ := straighten he hk hc.apos hab hc.gap gl hl hu hr hg.tang
  refine ⟨G,fun x => (x,u x),L.symm.trans P,hg,Prod.ext rfl h0,fun _ => rfl,
    fun x y => Wide.dist_eq (z := (x,u x)) (w := (y,u y)) (h1 x y) |>.le,gi,
    TId.trans tL.inv tp,?_⟩
  intro z
  obtain ⟨w,rfl⟩ := L.surjective z
  simp only [Homeomorph.trans_apply,eq,L.symm_apply_apply,pe]

def cap (A : X ≃L[ℝ] Y) := 1 + ‖(A : X →L[ℝ] Y)‖

theorem cap_pos (A : X ≃L[ℝ] Y) : 0 < cap A := by unfold cap; positivity

theorem cap_le (A : X ≃L[ℝ] Y) (x : X) : ‖A x‖ ≤ cap A * ‖x‖ :=
  ((A : X →L[ℝ] Y).le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg x))

theorem Near.inverse {A : E ≃L[ℝ] E} {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F, Near A F δ → Near A.symm F.symm e := by
  let d := cap A.symm
  have hd : 0 < d := cap_pos _
  let δ := min (1/(2*d)) (e/(d*(2*d)))
  have dp : 0 < δ := by unfold δ; positivity
  have d1 : δ * (2*d) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have d2 : δ * (d*(2*d)) ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,dp,fun F hf => ?_⟩
  have lip (z w) : ‖F.symm z - F.symm w‖ ≤ (2*d) * ‖z-w‖ := by
    let v := F.symm z - F.symm w
    have p := hf.err (F.symm z) (F.symm w)
    rw [F.apply_symm_apply,F.apply_symm_apply,norm_sub_rev] at p
    have q : ‖A v‖ ≤ δ * ‖v‖ + ‖z-w‖ :=
      (norm_le_norm_sub_add _ (z-w)).trans (add_le_add_left p _)
    have r : ‖v‖ ≤ d * ‖A v‖ := by simpa using cap_le A.symm (A v)
    change ‖v‖ ≤ _
    linarith [mul_le_mul_of_nonneg_right d1 (norm_nonneg v),mul_le_mul_of_nonneg_left q hd.le]
  have est (z w) : ‖F.symm z - F.symm w - A.symm (z-w)‖ ≤
      d * ‖F (F.symm z) - F (F.symm w) - A (F.symm z - F.symm w)‖ := by
    rw [F.apply_symm_apply,F.apply_symm_apply,norm_sub_rev (z-w)]
    have ht := cap_le A.symm (A (F.symm z-F.symm w) - (z-w))
    rw [map_sub,A.symm_apply_apply] at ht
    exact ht
  obtain ⟨K,hk,hq⟩ := hf.quad
  refine ⟨hf.tang.inv.1,fun z w => (est z w).trans ?_,d*K*(2*d)*(2*d),by positivity,
    fun z w => (est z w).trans ?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_left (hf.err _ _) hd.le)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lip z w) dp.le)
      hd.le).trans (by linarith [mul_le_mul_of_nonneg_right d2 (norm_nonneg (z-w))])
  · have b (x) : ‖F.symm x‖ ≤ 2*d * ‖x‖ := by simpa [hf.tang.inv.1] using lip x 0
    apply le_trans (mul_le_mul_of_nonneg_left (hq _ _) hd.le)
    have h : max ‖F.symm z‖ ‖F.symm w‖ ≤ 2*d * max ‖z‖ ‖w‖ := by
      rw [mul_max_of_nonneg _ _ (by positivity)]
      exact max_le_max (b _) (b _)
    calc
      _ ≤ d * (K * (2*d * max ‖z‖ ‖w‖) * (2*d * ‖z-w‖)) := by gcongr; apply lip
      _ = _ := by ring

def Upper (A : E ≃L[ℝ] E) (a : ℝ) := ∀ x, ‖A x‖ ≤ a * ‖x‖
def Lower (A : E ≃L[ℝ] E) (a : ℝ) := ∀ x, a * ‖x‖ ≤ ‖A x‖

theorem Upper.mono {A : E ≃L[ℝ] E} {a b} (h : Upper A a) (le : a ≤ b) :
    Upper A b := fun x => (h x).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))

theorem Lower.mono {A : E ≃L[ℝ] E} {a b} (h : Lower A a) (le : b ≤ a) :
    Lower A b := fun x => (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans (h x)

theorem Upper.inv {A : E ≃L[ℝ] E} {a} (h : Upper A a) (ha : 0 < a) :
    Lower A.symm a⁻¹ := by
  intro x
  rw [inv_mul_le_iff₀ ha]
  simpa using h (A.symm x)

theorem Lower.inv {A : E ≃L[ℝ] E} {a} (h : Lower A a) (ha : 0 < a) :
    Upper A.symm a⁻¹ := by
  intro x
  rw [le_inv_mul_iff₀ ha]
  simpa using h (A.symm x)

theorem Near.flip {F : X × Y ≃ₜ X × Y}
    {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {e : ℝ} (h : Near (B.prodCongr C) F.symm e) :
    Near (C.prodCongr B) (flipInv F) e := by
  have hh (p : X × Y) : ‖p.swap‖ = ‖p‖ := by simp [Prod.norm_def,max_comm]
  have hv (p : Y × X) : ‖p.swap‖ = ‖p‖ := by simp [Prod.norm_def,max_comm]
  have eq (z w : Y × X) : ‖flipInv F z - flipInv F w - (C.prodCongr B) (z-w)‖ =
      ‖F.symm z.swap - F.symm w.swap - (B.prodCongr C) (z.swap-w.swap)‖ 
      := hh (F.symm z.swap - F.symm w.swap - (B.prodCongr C) (z.swap-w.swap))
  obtain ⟨K,hk,he⟩ := h.quad
  refine ⟨congrArg Prod.swap h.zero,?_,K,hk,?_⟩
  · intro z w
    rw [eq,← hv (z-w)]
    exact h.err _ _
  · intro z w
    rw [eq,← hv (z-w),← hv z,← hv w]
    exact he _ _

def Peels (B : X ≃L[ℝ] X) (C : Y ≃L[ℝ] Y) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ F, Near (B.prodCongr C) F δ →
    ∃ G σ H, Near B G e ∧ Reduction C F G σ H

theorem reverse_cone [ProperSpace Y] {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y}
    {u v : ℝ} (hp : 0 < u) (hu : Upper C u) (hv : Lower B v) (hlt : u < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F, Near (B.prodCongr C) F δ →
      ∃ g a, Cone (flipInv F) g a ∧ Flat (flipInv F) := by
  have vp := hp.trans hlt
  have lt := (one_div_lt_one_div_of_lt hp hlt)
  rw [one_div,one_div] at lt
  obtain ⟨a,ha,ha'⟩ := exists_between lt
  obtain ⟨g,hg,hg'⟩ := exists_between ha'
  let e := min (a-v⁻¹) (u⁻¹-g)
  have ep : 0 < e := lt_min (sub_pos.mpr ha) (sub_pos.mpr hg')
  obtain ⟨δ,dp,hd⟩ := Near.inverse (A := B.prodCongr C) ep
  refine ⟨δ,dp,fun F hf => ?_⟩
  have f := Near.flip (B := B.symm) (C := C.symm) (F := F) (hd F hf)
  have lo : e ≤ a-v⁻¹ := min_le_left _ _
  have hi : e ≤ u⁻¹-g := min_le_right _ _
  have v1 : 0 < v⁻¹ := by positivity
  have hc := cone_of_near (a := a) f ep.le (by linarith) (by linarith) hg
    ((hu.inv hp).mono (by linarith)) ((hv.inv vp).mono (by linarith))
  exact ⟨g,a,hc,flat_of_near f hc ((hv.inv vp).mono ha.le)⟩

theorem peels_stable [ProperSpace X] [ProperSpace Y] {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y}
    {l u v : ℝ} (hp : 0 < u) (hl : Lower C l) (hu : Upper C u) (hv : Lower B v)
    (hlt : u < v) (hs : u^2 < l) : Peels B C := by
  intro e he
  obtain ⟨δ,hd,hr⟩ := reverse_cone hp hu hv hlt
  have lt : u < Real.sqrt l := (Real.lt_sqrt hp.le).mpr hs
  obtain ⟨a,au,ha⟩ := exists_between (lt_min lt hlt)
  obtain ⟨al,av⟩ := lt_min_iff.mp ha
  obtain ⟨g,hg,gv⟩ := exists_between av
  obtain ⟨b,ab,bl⟩ := exists_between ((Real.lt_sqrt (hp.trans au).le).mp al)
  let ε := min (min e δ) (min (v-g) (min ((a-u)/2) ((l-b)/2)))
  have ep : 0 < ε := lt_min (lt_min he hd) (lt_min (sub_pos.mpr gv)
    (lt_min (half_pos (sub_pos.mpr au)) (half_pos (sub_pos.mpr bl))))
  have ⟨⟨e1,e2⟩,e3⟩ := (show (ε ≤ e ∧ ε ≤ δ) ∧ ε ≤ min (v-g) (min ((a-u)/2) ((l-b)/2))
    by exact ⟨le_min_iff.mp (min_le_left _ _),min_le_right _ _⟩)
  obtain ⟨e4,e5⟩ := le_min_iff.mp e3
  obtain ⟨e6,e7⟩ := le_min_iff.mp e5
  refine ⟨ε,ep,fun F hf => ?_⟩
  obtain ⟨g',a',hc,hc'⟩ := hr F (hf.mono e2)
  have c := cone_of_near (a := a) hf ep.le (by linarith) (hp.trans au) hg
    (hv.mono (by linarith)) (hu.mono (by linarith))
  obtain ⟨G,σ,H,h1,h2⟩ := peel_aux (b := b) hf c hc (flat_of_near hf c (hu.mono au.le)) hc'
    ep.le ab (hl.mono (by linarith)) (hu.mono (by linarith))
  exact ⟨G,σ,H,h1.mono e1,h2⟩

theorem Reduction.inverse {C : Y ≃L[ℝ] Y} {F : X × Y ≃ₜ X × Y}
    {G : X ≃ₜ X} {σ : X → X × Y} {H : X × Y ≃ₜ X × Y} (h : Reduction C F G σ H) :
    Reduction C.symm F.symm G.symm σ H := by
  refine ⟨h.z,h.proj,h.lip,fun x => ?_,h.tang,fun p => ?_⟩
  · apply F.injective
    rw [F.apply_symm_apply,h.inv,G.apply_symm_apply]
  · have q := h.conj (F.symm p)
    rw [F.apply_symm_apply] at q
    conv_rhs => rw [q]
    simp

theorem Peels.inverse {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} (h : Peels B C) :
    Peels B.symm C.symm := by
  intro e he
  obtain ⟨ε,ep,hi⟩ := Near.inverse (A := B) he
  obtain ⟨δ,dp,hr⟩ := h _ ep
  obtain ⟨t,tp,ht⟩ := Near.inverse (A := B.symm.prodCongr C.symm) dp
  refine ⟨t,tp,fun F hf => ?_⟩
  obtain ⟨G,σ,H,h1,h2⟩ := hr F.symm (ht F hf)
  exact ⟨G.symm,σ,H,hi G h1,h2.inverse⟩

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem Near.assoc {F : X × (Y × Z) ≃ₜ X × (Y × Z)}
    {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {D : Z ≃L[ℝ] Z} {e : ℝ}
    (h : Near (B.prodCongr (C.prodCongr D)) F e) :
    Near ((B.prodCongr C).prodCongr D)
      (((Homeomorph.prodAssoc X Y Z).trans F).trans (Homeomorph.prodAssoc X Y Z).symm) e := by
  let l := Homeomorph.prodAssoc X Y Z
  have hh (p : (X × Y) × Z) : ‖l p‖ = ‖p‖ := by
    change ‖(p.1.1,p.1.2,p.2)‖ = ‖p‖
    simp [Prod.norm_def,max_assoc]
  have hv (p : X × Y × Z) : ‖l.symm p‖ = ‖p‖ := by
    rw [← hh (l.symm p),l.apply_symm_apply]
  obtain ⟨K,hk,he⟩ := h.quad
  refine ⟨congrArg l.symm h.zero,?_,K,hk,?_⟩
  · intro z w
    refine (hv (F (l z)-F (l w)-(B.prodCongr (C.prodCongr D)) (l (z-w)))).le.trans ?_
    rw [← hh (z-w)]
    exact h.err (l z) (l w)
  · intro z w
    refine (hv (F (l z)-F (l w)-(B.prodCongr (C.prodCongr D)) (l (z-w)))).le.trans ?_
    rw [← hh (z-w),← hh z,← hh w]
    exact he (l z) (l w)

theorem TId.coord {L : X ≃L[ℝ] Y} {H : Y ≃ₜ Y} (h : TId H) :
    TId ((L.toHomeomorph.trans H).trans L.symm.toHomeomorph) := by
  have p := (show Tang L.symm L.symm from ⟨map_zero _,L.symm.hasFDerivAt⟩).comp
    (h.comp (show Tang L L from ⟨map_zero _,L.hasFDerivAt⟩))
  rw [show (L.trans (ContinuousLinearEquiv.refl ℝ Y)).trans L.symm =
    ContinuousLinearEquiv.refl ℝ X by ext; simp] at p
  exact p

theorem Peels.prod {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {D : Z ≃L[ℝ] Z}
    (h1 : Peels B C) (h2 : Peels (B.prodCongr C) D) :
    Peels B (C.prodCongr D) := by
  intro e he
  obtain ⟨ε,ep,hi⟩ := h1 _ he
  obtain ⟨δ,dp,hr⟩ := h2 _ ep
  refine ⟨δ,dp,fun F hf => ?_⟩
  obtain ⟨G,σ,H,hg,hh⟩ := hr _ hf.assoc
  obtain ⟨J,τ,P,hj,hp⟩ := hi _ hg
  let L := ContinuousLinearEquiv.prodAssoc ℝ X Y Z
  let U := H.trans (P.prodCongr (Homeomorph.refl Z))
  have pt : TId (P.prodCongr (Homeomorph.refl Z)) :=
    hp.tang.prod (show TId (⇑(Homeomorph.refl Z)) from
      ⟨rfl,(ContinuousLinearEquiv.refl ℝ Z).hasFDerivAt⟩)
  have ut : TId U := hh.tang.trans pt
  refine ⟨J,fun x => L (σ (τ x)),_,hj,?_,?_,?_,?_,TId.coord (L := L.symm) ut,?_⟩
  · rw [hp.z,hh.z,map_zero]
  · intro x
    change (σ (τ x)).1.1 = x
    rw [hh.proj,hp.proj]
  · intro x y
    have : dist (L (σ (τ x))) (L (σ (τ y))) = dist (σ (τ x)) (σ (τ y)) := by
      simp [L,Prod.dist_eq,max_assoc]
    rw [this]
    exact (hh.lip _ _).trans (hp.lip _ _)
  · intro x
    rw [← hp.inv,← hh.inv]
    rfl
  · intro p
    have t : H (L.symm (F p)) = (G (H (L.symm p)).1,D (H (L.symm p)).2) := hh.conj (L.symm p)
    change L (P (H (L.symm (F p))).1,(H (L.symm (F p))).2) =
      (J (P (H (L.symm p)).1).1,C (P (H (L.symm p)).1).2,D (H (L.symm p)).2)
    rw [t]
    simp only [hp.conj]
    rfl

theorem peels_zero [Subsingleton Y] (B : X ≃L[ℝ] X) (C : Y ≃L[ℝ] Y) : Peels B C := by
  intro e he
  refine ⟨e,he,fun F hf => ?_⟩
  let σ := fun x : X => (x,(0:Y))
  have eq (z : X × Y) : σ z.1 = z := Prod.ext rfl (Subsingleton.elim _ _)
  let G : X ≃ₜ X := ⟨⟨fun x => (F (σ x)).1,fun x => (F.symm (σ x)).1,
    fun x => by simp only [eq,F.symm_apply_apply]; rfl,
    fun x => by simp only [eq,F.apply_symm_apply]; rfl⟩,
    by change Continuous (fun x => (F (x,0)).1); fun_prop,
    by change Continuous (fun x => (F.symm (x,0)).1); fun_prop⟩
  refine ⟨G,σ,Homeomorph.refl _,⟨congrArg Prod.fst hf.zero,?_,?_⟩,rfl,fun _ => rfl,
    fun x y => by simp [σ,Prod.dist_eq],fun x => (eq _).symm,
    ⟨rfl,(ContinuousLinearEquiv.refl ℝ _).hasFDerivAt⟩,fun z => ?_⟩
  · intro x y
    refine ((norm_fst_le _).trans (hf.err (σ x) (σ y))).trans ?_
    simp [σ,Prod.norm_def]
  · obtain ⟨K,hk,hq⟩ := hf.quad
    refine ⟨K,hk,fun x y => ((norm_fst_le _).trans (hq (σ x) (σ y))).trans ?_⟩
    simp [σ,Prod.norm_def]
  · change F z = ((F (σ z.1)).1,C z.2)
    rw [eq]
    exact Prod.ext rfl (Subsingleton.elim _ _)

/-! ### Growth on two-sided trajectories and differentiability -/

def Growth (r : ℝ) (u : ℤ → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖u t‖ ≤ K * r^t.natAbs

namespace Growth
variable {r : ℝ} {u v : ℤ → E}

theorem add (hu : Growth r u) (hv : Growth r v) : Growth r (fun t => u t + v t) := by
  obtain ⟨K,hk,h⟩ := hu
  obtain ⟨L,hl,g⟩ := hv
  refine ⟨K+L,by positivity,fun t => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h t) (g t))

theorem sub (hu : Growth r u) (hv : Growth r v) : Growth r (fun t => u t - v t) := by
  obtain ⟨K,hk,h⟩ := hu
  obtain ⟨L,hl,g⟩ := hv
  refine ⟨K+L,by positivity,fun t => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h t) (g t))

theorem smul (hu : Growth r u) (c : ℝ) : Growth r (fun t => c • u t) := by
  obtain ⟨K,hk,h⟩ := hu
  refine ⟨‖c‖*K,by positivity,fun t => ?_⟩
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)

theorem mono (hu : Growth r u) (hp : 0 ≤ r) {s} (hrs : r ≤ s) : Growth s u := by
  obtain ⟨K,hk,h⟩ := hu
  exact ⟨K,hk,fun t => (h t).trans (by gcongr)⟩

theorem fst {w : ℤ → X × Y} (h : Growth r w) : Growth r (fun t => (w t).1) := by
  obtain ⟨K,hk,h⟩ := h
  exact ⟨K,hk,fun t => (norm_fst_le _).trans (h t)⟩

theorem snd {w : ℤ → X × Y} (h : Growth r w) : Growth r (fun t => (w t).2) := by
  obtain ⟨K,hk,h⟩ := h
  exact ⟨K,hk,fun t => (norm_snd_le _).trans (h t)⟩
end Growth

theorem scaled_secant {f : X → Y} {D : X →L[ℝ] Y} {x v : X}
    (h : HasStrictFDerivAt f D x) {a b : ℕ → X} {c : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x))
    (hv : Tendsto (fun i => c i • (a i - b i)) atTop (𝓝 v)) :
    Tendsto (fun i => c i • (f (a i) - f (b i))) atTop (𝓝 (D v)) := by
  have t := h.isLittleO.norm_left.norm_right.tendsto_div_nhds_zero.comp
    (ha.prodMk_nhds hb)
  have s : Tendsto (fun i => c i • (f (a i) - f (b i) - D (a i - b i))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    rw [← zero_mul ‖v‖]
    refine (t.mul hv.norm).congr (fun i => ?_)
    change (‖f (a i) - f (b i) - D (a i - b i)‖ / ‖a i - b i‖) * ‖c i • (a i - b i)‖ = _
    by_cases e : a i = b i
    · simp [e]
    · have ne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr e)
      rw [norm_smul,norm_smul]
      field_simp
  simpa only [zero_add,Function.comp_def,map_sub,map_smul,smul_sub,sub_add_cancel] using
    s.add ((D.continuous.tendsto v).comp hv)

theorem c1_of_strict {f : X → Y} (h : ∀ x, ∃ D : X →L[ℝ] Y, HasStrictFDerivAt f D x) :
    ContDiff ℝ 1 f := by
  choose D hd using h
  have eq (x) := (hd x).hasFDerivAt.fderiv
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (hd x).hasFDerivAt.differentiableAt,?_⟩
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨s,hs,hl⟩ := ((hd x).sub (D x).hasStrictFDerivAt).exists_lipschitzOnWith_of_nnnorm_lt
    ⟨ε/2,(half_pos he).le⟩ (by rw [sub_self,nnnorm_zero]; exact half_pos he)
  filter_upwards [eventually_eventually_nhds.mpr hs] with y hy
  rw [dist_eq_norm,eq,eq]
  have e := ((hd y).hasFDerivAt.sub (D x).hasFDerivAt).fderiv
  rw [← e]
  exact lt_of_le_of_lt (norm_fderiv_le_of_lipschitzOn ℝ hy hl) (half_lt_self he)

def ExtendsOrbit (P : E →L[ℝ] Y) (Q : X →L[ℝ] Y)
    (D : ℤ → X × E →L[ℝ] E) (r : ℝ) (v : X) (w : ℤ → E) : Prop :=
  Growth r w ∧ P (w 0) = Q v ∧ ∀ t, w (t+1) = D t (v,w t)

structure Family (P : E →L[ℝ] Y) (Q : X →L[ℝ] Y) (r K : ℝ)
    (f : ℤ → X × E → E) (z : ℤ → X → E) : Prop where
  rp : 0 < r
  kp : 0 ≤ K
  lip : ∀ (t : ℤ) x y, ‖z t x-z t y‖ ≤ K * r^t.natAbs * ‖x-y‖
  proj : ∀ x y, P (z 0 x-z 0 y) = Q (x-y)
  step : ∀ t x, z (t+1) x = f t (x,z t x)
  smooth : ∀ t, ContDiff ℝ 1 (f t)
  rigid : ∀ x (w : ℤ → E), Growth r w → P (w 0) = 0 →
    (∀ t, w (t+1) = fderiv ℝ (f t) (x,z t x) (0,w t)) → ∀ t, w t = 0

namespace Family

variable {P : E →L[ℝ] Y} {Q : X →L[ℝ] Y} {r K : ℝ}
  {f : ℤ → X × E → E} {z : ℤ → X → E}

def lin (f : ℤ → X × E → E) (z : ℤ → X → E) (x : X) (t : ℤ) :=
  fderiv ℝ (f t) (x,z t x)

theorem uniq (h : Family P Q r K f z) {x v : X} {w w' : ℤ → E}
    (hw : ExtendsOrbit P Q (lin f z x) r v w)
    (hw' : ExtendsOrbit P Q (lin f z x) r v w') : w = w' := by
  have p := h.rigid x _ (hw.1.sub hw'.1) (by rw [map_sub,hw.2.1,hw'.2.1,sub_self])
    (fun t => by
      rw [hw.2.2,hw'.2.2,← map_sub]
      simp [lin])
  exact funext fun t => sub_eq_zero.mp (p t)

theorem extract [ProperSpace E] (h : Family P Q r K f z) {x v : X} {M : ℝ}
    {a b : ℕ → X} {c : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x))
    (hv : Tendsto (fun i => c i • (a i - b i)) atTop (𝓝 v))
    (hm : 0 ≤ M) (hc : ∀ i, ‖c i • (a i - b i)‖ ≤ M) :
    ∃ w, ∃ φ : ℕ → ℕ, ExtendsOrbit P Q (lin f z x) r v w ∧ StrictMono φ ∧
      ∀ t, Tendsto (fun n => c (φ n) • (z t (a (φ n))-z t (b (φ n)))) atTop (𝓝 (w t)) := by
  let u := fun i t => c i • (z t (a i)-z t (b i))
  let B := fun t : ℤ => Metric.closedBall (0:E) (K*M*r^t.natAbs)
  have kp := h.kp
  have rp := h.rp
  have mb (i) : u i ∈ Set.univ.pi B := by
    intro t _
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold u
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (h.lip _ _ _) (norm_nonneg _)).trans ?_
    have hh := hc i
    rw [norm_smul] at hh
    linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ K * r^t.natAbs)]
  obtain ⟨w,hw,φ,hφ,ht⟩ := (isCompact_univ_pi (s := B)
    (fun t => isCompact_closedBall _ _)).tendsto_subseq mb
  have lim (t) := tendsto_pi_nhds.mp ht t
  have tv := hv.comp hφ.tendsto_atTop
  refine ⟨w,φ,⟨⟨K*M,by positivity,fun t => ?_⟩,?_,fun t => ?_⟩,hφ,lim⟩
  · simpa [B,Metric.mem_closedBall] using hw t (Set.mem_univ _)
  · apply tendsto_nhds_unique ((P.continuous.tendsto _).comp (lim 0))
    simpa only [comp_def,u,map_smul,h.proj] using (Q.continuous.tendsto _).comp tv
  · have cz : Continuous (z t) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨K*r^t.natAbs,by positivity⟩)
        (by intro a b; rw [dist_eq_norm,dist_eq_norm]; exact h.lip t a b)).continuous
    have h1 := ha.comp hφ.tendsto_atTop
    have h2 := hb.comp hφ.tendsto_atTop
    have p := scaled_secant ((h.smooth t).hasStrictFDerivAt one_ne_zero)
      (h1.prodMk_nhds ((cz.tendsto _).comp h1))
      (h2.prodMk_nhds ((cz.tendsto _).comp h2))
      (c := c ∘ φ) (v := (v,w t)) (tv.prodMk_nhds (lim t))
    apply tendsto_nhds_unique (lim (t+1))
    simpa only [lin,comp_def,u,h.step] using p

theorem solve [ProperSpace E] (h : Family P Q r K f z) (x v : X) :
    ∃ w, ExtendsOrbit P Q (lin f z x) r v w := by
  let c := fun i : ℕ => (i:ℝ) + 1
  have ht : Tendsto c atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have a : Tendsto (fun i => x + (c i)⁻¹ • v) atTop (𝓝 x) := by
    simpa using ((tendsto_inv_atTop_zero.comp ht).smul_const v).const_add x
  have e (i) : c i • (x + (c i)⁻¹ • v - x) = v := by
    rw [add_sub_cancel_left,smul_inv_smul₀ (by unfold c; positivity)]
  obtain ⟨w,_,hw,_⟩ := h.extract a (tendsto_const_nhds (x := x)) (v := v) (c := c)
    (by simp only [e]; exact tendsto_const_nhds) (norm_nonneg v)
    (fun i => by rw [e])
  exact ⟨w,hw⟩

theorem differential [ProperSpace E] [FiniteDimensional ℝ X] (h : Family P Q r K f z) (x : X) :
    ∃ D : ℤ → X →L[ℝ] E, ∀ v, ExtendsOrbit P Q (lin f z x) r v (fun t => D t v) := by
  choose W hw using h.solve x
  have add (v y : X) : W (v+y) = fun t => W v t + W y t := by
    refine h.uniq (hw _) ⟨(hw v).1.add (hw y).1,?_,fun t => ?_⟩
    · rw [map_add,(hw v).2.1,(hw y).2.1,map_add]
    · dsimp only; rw [(hw v).2.2,(hw y).2.2,← map_add]; rfl
  have smul (c : ℝ) (v : X) : W (c • v) = fun t => c • W v t := by
    refine h.uniq (hw _) ⟨(hw v).1.smul c,?_,fun t => ?_⟩
    · rw [map_smul,(hw v).2.1,map_smul]
    · dsimp only; rw [(hw v).2.2,← map_smul]; rfl
  let L : ℤ → X →ₗ[ℝ] E := fun t =>
    ⟨⟨fun v => W v t,fun v y => congrFun (add v y) t⟩,fun c v => congrFun (smul c v) t⟩
  exact ⟨fun t => (L t).toContinuousLinearMap,hw⟩

theorem c1 [ProperSpace E] [FiniteDimensional ℝ X] (h : Family P Q r K f z) (t : ℤ) :
    ContDiff ℝ 1 (z t) := by
  let := FiniteDimensional.proper ℝ X
  apply c1_of_strict
  intro x
  obtain ⟨D,hd⟩ := h.differential x
  refine ⟨D t,?_⟩
  rw [hasStrictFDerivAt_iff_isLittleO,← Asymptotics.isLittleO_norm_norm,
    Asymptotics.isLittleO_iff_tendsto]
  · apply tendsto_of_subseq_tendsto
    intro p hp
    let c i := ‖(p i).1 - (p i).2‖⁻¹
    let V i := c i • ((p i).1 - (p i).2)
    have hb (i) : ‖V i‖ ≤ 1 := by
      simp only [V,c,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
      by_cases he : ‖(p i).1 - (p i).2‖ = 0
      · simp [he]
      · rw [inv_mul_cancel₀ he]
    obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_closedBall (0:X) 1).tendsto_subseq (x := V)
      (fun i => by simpa [Metric.mem_closedBall] using hb i)
    have pp := hp.comp hφ.tendsto_atTop
    obtain ⟨w,ψ,hw,hs,hl⟩ := h.extract pp.fst_nhds pp.snd_nhds (c := c ∘ φ) hv zero_le_one
      (fun n => hb (φ n))
    have ew := congrFun (h.uniq hw (hd v)) t
    have ht := ((hl t).sub (((D t).continuous.tendsto _).comp
      (hv.comp hs.tendsto_atTop))).norm
    rw [ew,sub_self,norm_zero] at ht
    refine ⟨φ ∘ ψ,ht.congr (fun i => ?_)⟩
    simp only [comp_def,V,c,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_norm,div_eq_mul_inv,mul_comm]
  · rintro ⟨a,b⟩ hab
    have e : a = b := sub_eq_zero.mp (norm_eq_zero.mp hab)
    simp [e]
end Family

def Window (r : ℝ) (w : ℤ → E) (B : ℝ) := ∀ t : ℤ, ‖w t‖ ≤ B * r^t.natAbs

theorem Window.mono {r B B' : ℝ} {w : ℤ → E} (h : Window r w B)
    (hr : 0 ≤ r) (hb : B ≤ B') : Window r w B' :=
  fun t => (h t).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hr _))

theorem Growth.best {r : ℝ} {w : ℤ → E} (h : Growth r w) (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ Window r w B ∧ ∀ C, Window r w C → B ≤ C := by
  obtain ⟨K,_,hk⟩ := h
  let S := Set.range fun t : ℤ => ‖w t‖ / r^t.natAbs
  have bd : BddAbove S := ⟨K, by
    rintro _ ⟨t,rfl⟩
    exact (div_le_iff₀ (by positivity)).mpr (hk t)⟩
  have wt : Window r w (sSup S) :=
    fun t => (div_le_iff₀ (by positivity)).mp (le_csSup bd (Set.mem_range_self t))
  refine ⟨sSup S,?_,wt,fun C hc => csSup_le (Set.range_nonempty _) ?_⟩
  · simpa using (norm_nonneg _).trans (wt 0)
  · rintro _ ⟨t,rfl⟩
    exact (div_le_iff₀ (by positivity)).mpr (hc t)

theorem age_prev {r : ℝ} (hr : 1 ≤ r) (t : ℤ) :
    r^(t-1).natAbs ≤ r * r^t.natAbs := by
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr (by omega)

theorem age_next {r : ℝ} (hr : 1 ≤ r) (t : ℤ) :
    r^(t+1).natAbs ≤ r * r^t.natAbs := by
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr (by omega)

/-- A uniform bound on two-sided inhomogeneous recurrences with vanishing
    central initial value, in the indicated growth class. -/
def Estimate (A : E ≃L[ℝ] E) (r : ℝ) (init : E → Prop) :=
  ∃ K : ℝ, 0 < K ∧ ∀ (w : ℤ → E) (M : ℝ), Growth r w → init (w 0) → 0 ≤ M →
    Window r (fun t => w (t+1) - A (w t)) M → Window r w (K*M)

abbrev Hyper (A : E ≃L[ℝ] E) (r : ℝ) := Estimate A r (fun _ => True)

theorem hyper_stable {A : E ≃L[ℝ] E} {a r : ℝ} (hr : 1 ≤ r)
    (ha : 0 < a) (h : Upper A a) (hlt : a*r < 1) : Hyper A r := by
  have rp : 0 < r := by linarith
  refine ⟨r/(1-a*r),div_pos rp (sub_pos.mpr hlt),fun w M hw _ hm e => ?_⟩
  obtain ⟨B,hb,wb,best⟩ := hw.best rp
  have le : B ≤ (M+a*B)*r := by
    apply best
    intro t
    have b : ‖w t - A (w (t-1))‖ ≤ M*r^(t-1).natAbs := by
      simpa using e (t-1)
    calc
      ‖w t‖ ≤ ‖w t - A (w (t-1))‖ + ‖A (w (t-1))‖ := norm_le_norm_sub_add _ _
      _ ≤ M*r^(t-1).natAbs + a * (B*r^(t-1).natAbs) := add_le_add b
        ((h _).trans (mul_le_mul_of_nonneg_left (wb _) ha.le))
      _ = (M+a*B) * r^(t-1).natAbs := by ring
      _ ≤ _ := by rw [mul_assoc (M+_)]; gcongr; exact age_prev hr t
  apply wb.mono rp.le
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hlt)]
  linarith

theorem reversed_step {A : E ≃L[ℝ] E} {r M : ℝ} {w : ℤ → E} (hr : 1 ≤ r)
    (hm : 0 ≤ M) (e : Window r (fun t => w (t+1) - A (w t)) M) :
    Window r (fun t => w (-(t+1)) - A.symm (w (-t))) (cap A.symm * r * M) := by
  intro t
  have h := cap_le A.symm (w (-t) - A (w (-(t+1))))
  rw [map_sub,A.symm_apply_apply,norm_sub_rev] at h
  have hp := cap_pos A.symm
  have v := e (-(t+1))
  dsimp only at v ⊢
  rw [show -(t+1)+1 = -t by omega,Int.natAbs_neg] at v
  exact h.trans ((mul_le_mul_of_nonneg_left
    (v.trans (mul_le_mul_of_nonneg_left (age_next hr t) hm)) hp.le).trans (by ring_nf; exact le_rfl))

theorem Hyper.inv {A : E ≃L[ℝ] E} {r : ℝ} (h : Hyper A r) (hr : 1 ≤ r) :
    Hyper A.symm r := by
  have rp : 0 < r := by linarith
  obtain ⟨K,hk,h⟩ := h
  have hp := cap_pos A
  refine ⟨K*(cap A*r),by positivity,fun w M hw _ hm e => ?_⟩
  have hg : Growth r (fun t => w (-t)) := by
    obtain ⟨L,hl,he⟩ := hw
    exact ⟨L,hl,fun t => by simpa using he (-t)⟩
  have p := h _ (cap A*r*M) hg trivial (by positivity) (reversed_step (A := A.symm) hr hm e)
  intro t
  simpa [mul_assoc] using p (-t)

theorem Estimate.prod {A : X ≃L[ℝ] X} {B : Y ≃L[ℝ] Y} {r : ℝ} (hp : 0 < r)
    {p : X → Prop} {q : Y → Prop} {s : X × Y → Prop} (ha : Estimate A r p)
    (hb : Estimate B r q) (hs : ∀ z, s z → p z.1 ∧ q z.2) : Estimate (A.prodCongr B) r s := by
  obtain ⟨K,hk,a⟩ := ha
  obtain ⟨L,hl,b⟩ := hb
  refine ⟨K+L,by positivity,fun w M hw iw hm e => ?_⟩
  have u := a _ M hw.fst (hs _ iw).1 hm (fun t => (norm_fst_le _).trans (e t))
  have v := b _ M hw.snd (hs _ iw).2 hm (fun t => (norm_snd_le _).trans (e t))
  intro t
  rw [Prod.norm_def]
  exact max_le (u.mono hp.le (by gcongr; linarith) t) (v.mono hp.le (by gcongr; linarith) t)

theorem center_forward {A : E ≃L[ℝ] E} {r a M : ℝ} {w : ℤ → E}
    (ha : 0 < a) (hr : a < r) (h : Upper A a) (hz : w 0 = 0) (hm : 0 ≤ M)
    (e : Window r (fun t => w (t+1) - A (w t)) M) (n : ℕ) :
    ‖w n‖ ≤ M/(r-a) * r^n := by
  have hp := sub_pos.mpr hr
  induction n with
  | zero => simp [hz,div_nonneg hm hp.le]
  | succ n ih =>
    rw [Nat.cast_succ]
    have q : ‖w (↑n+1)-A (w n)‖ ≤ M*r^n := by simpa using e n
    exact (norm_le_norm_sub_add _ (A (w n))).trans
      ((add_le_add q ((h _).trans (mul_le_mul_of_nonneg_left ih ha.le))).trans
        (by rw [pow_succ]; apply le_of_eq; field_simp; ring))

theorem estimate_center {A : E ≃L[ℝ] E} {r a : ℝ} (hr : 1 ≤ r)
    (ha : 0 < a) (lt : a < r) (h : Upper A a) (h' : Upper A.symm a) :
    Estimate A r (fun x => x = 0) := by
  have rp := ha.trans lt
  have cp := cap_pos A.symm
  have hp := sub_pos.mpr lt
  refine ⟨(1+cap A.symm*r)/(r-a),by positivity,fun w M _ hz hm e t => ?_⟩
  have target : ‖w t‖ ≤ (1+cap A.symm*r)*M/(r-a)*r^t.natAbs := by
    rcases le_total 0 t with ht | ht
    · have p := center_forward ha lt h hz hm e t.natAbs
      rw [Int.natCast_natAbs,abs_of_nonneg ht] at p
      exact p.trans (by gcongr; nlinarith [mul_nonneg (mul_pos cp rp).le hm])
    · have p := center_forward (w := fun i => w (-i)) ha lt h' (by simpa)
        (by positivity) (reversed_step hr hm e) t.natAbs
      rw [Int.natCast_natAbs,abs_of_nonpos ht,neg_neg] at p
      exact p.trans (by gcongr; nlinarith)
  rw [div_mul_eq_mul_div]
  exact target

theorem Estimate.robust {A : E ≃L[ℝ] E} {r : ℝ} {p : E → Prop} (hr : 0 < r)
    (h : Estimate A r p) : ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ (D : ℤ → E →L[ℝ] E), (∀ t v, ‖D t v - A v‖ ≤ ε*‖v‖) →
      ∀ (w : ℤ → E) (M : ℝ), Growth r w → p (w 0) → 0 ≤ M →
        Window r (fun t => w (t+1) - D t (w t)) M → Window r w (K*M) := by
  obtain ⟨L,hl,h⟩ := h
  refine ⟨1/(2*L),2*L,by positivity,by positivity,fun D hd w M hw iw hm e => ?_⟩
  obtain ⟨B,hb,wb,best⟩ := hw.best hr
  have b : B ≤ L*(M+1/(2*L)*B) := by
    apply best
    apply h w _ hw iw (by positivity)
    intro t
    dsimp only
    rw [← dist_eq_norm]
    apply le_trans (dist_triangle _ (D t (w t)) _)
    rw [dist_eq_norm,dist_eq_norm,add_mul,mul_assoc (1/(2*L))]
    exact add_le_add (e t) ((hd _ _).trans (mul_le_mul_of_nonneg_left (wb t) (by positivity)))
  apply wb.mono hr.le
  field_simp at b
  linarith

def Control (P : E →L[ℝ] X) (D : ℤ → E →L[ℝ] E) (r K : ℝ) : Prop :=
  ∀ (w : ℤ → E) (M : ℝ), Growth r w → P (w 0) = 0 → 0 ≤ M →
    Window r (fun t => w (t+1) - D t (w t)) M → Window r w (K*M)

theorem Control.unique {P : E →L[ℝ] X} {D : ℤ → E →L[ℝ] E} {r K : ℝ}
    (h : Control P D r K) {w : ℤ → E} (hw : Growth r w) (i : P (w 0) = 0)
    (e : ∀ t, w (t+1) = D t (w t)) (t : ℤ) : w t = 0 := by
  simpa using h w 0 hw i (le_refl _) (fun j => by simp [e]) t

theorem Growth.apply {w : ℤ → X →L[ℝ] E} {r : ℝ} (h : Growth r w) (x : X) :
    Growth r (fun t => w t x) := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨K*‖x‖,by positivity,fun t => ?_⟩
  rw [mul_right_comm]
  exact ((w t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h t) (norm_nonneg _))

theorem partial_linear {f : X × E → E} {x : X} {y : E} {D : E →L[ℝ] E}
    (h : ContDiff ℝ 1 f) (d : HasFDerivAt (fun w => f (x,w)) D y) (v : E) :
    fderiv ℝ f (x,y) (0,v) = D v := by
  have h1 := (h.differentiable one_ne_zero (x,y)).hasFDerivAt
  have h2 := (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id y)
  exact DFunLike.congr_fun ((h1.comp y h2).unique d) v

structure Trajectory (P : E →L[ℝ] X) (F : E → E) (z : ℤ → X → E) (d K : ℝ) : Prop where
  dp : 1 < d
  kp : 0 < K
  lip : ∀ (t : ℤ) x y, ‖z t x - z t y‖ ≤ d^t.natAbs * ‖x-y‖
  proj : ∀ x, P (z 0 x) = x
  step : ∀ t x, z (t+1) x = F (z t x)
  smooth : ContDiff ℝ 2 F
  control : ∀ x, Control P (fun t => fderiv ℝ F (z t x)) (d^2) K

namespace Trajectory
variable {P : E →L[ℝ] X} {F : E → E} {z : ℤ → X → E} {d K : ℝ}

theorem c1 [ProperSpace E] [FiniteDimensional ℝ X] (h : Trajectory P F z d K) (t : ℤ) :
    ContDiff ℝ 1 (z t) := by
  have dp := zero_lt_one.trans h.dp
  let f := fun (_ : ℤ) (p : X × E) => F p.2
  have sm (j) : ContDiff ℝ 1 (f j) := (h.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
    contDiff_snd
  refine Family.c1 (f := f) (P := P) (Q := ContinuousLinearMap.id ℝ X) (r := d^2)
    (K := 1) ⟨by positivity,zero_le_one,?_,?_,h.step,sm,?_⟩ t
  · intro i x y
    apply (h.lip i x y).trans
    rw [one_mul]
    have : d ≤ d^2 := by nlinarith [h.dp]
    gcongr
  · intro x y
    rw [map_sub,h.proj,h.proj]; rfl
  · intro x w hw iw ew
    refine (h.control x).unique hw iw (fun i => ?_)
    rw [ew]
    exact partial_linear (sm i) ((h.smooth.differentiable (by norm_num) _).hasFDerivAt) _

theorem normD (h : Trajectory P F z d K) (t : ℤ) (x : X) :
    ‖fderiv ℝ (z t) x‖ ≤ d^t.natAbs :=
  norm_fderiv_le_of_lip' ℝ (pow_nonneg (zero_lt_one.trans h.dp).le _)
    (Eventually.of_forall fun y => h.lip t y x)

theorem growthD (h : Trajectory P F z d K) (x : X) :
    Growth (d^2) (fun t => fderiv ℝ (z t) x) := by
  have dp := zero_lt_one.trans h.dp
  apply Growth.mono (r := d) _ dp.le (by nlinarith [h.dp])
  exact ⟨1,zero_le_one,fun t => by rw [one_mul]; exact h.normD t x⟩

variable [ProperSpace E] [FiniteDimensional ℝ X]

theorem projD (h : Trajectory P F z d K) (x : X) :
    P.comp (fderiv ℝ (z 0) x) = ContinuousLinearMap.id ℝ X := by
  have p := P.hasFDerivAt.comp x (((h.c1 0).differentiable one_ne_zero x).hasFDerivAt)
  rw [show P ∘ z 0 = id from funext h.proj] at p
  exact p.unique (hasFDerivAt_id x)

theorem stepD (h : Trajectory P F z d K) (t : ℤ) (x : X) :
    fderiv ℝ (z (t+1)) x = (fderiv ℝ F (z t x)).comp (fderiv ℝ (z t) x) := by
  have p := ((h.smooth.differentiable (by norm_num) (z t x)).hasFDerivAt).comp x
    (((h.c1 t).differentiable one_ne_zero x).hasFDerivAt)
  rw [← show z (t+1) = F ∘ z t from funext (h.step t)] at p
  exact p.fderiv

theorem lipD (h : Trajectory P F z d K) {L : ℝ} (hl : 0 ≤ L)
    (hL : ∀ a b, ‖fderiv ℝ F a - fderiv ℝ F b‖ ≤ L*‖a-b‖) (t : ℤ) (x y : X) :
    ‖fderiv ℝ (z t) x - fderiv ℝ (z t) y‖ ≤ K*L*(d^2)^t.natAbs*‖x-y‖ := by
  have dp := zero_lt_one.trans h.dp
  have kp := h.kp
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := fun i => (fderiv ℝ (z i) x - fderiv ℝ (z i) y) v
  have gw : Growth (d^2) w := ((h.growthD x).sub (h.growthD y)).apply v
  have iw : P (w 0) = 0 := by
    change (P.comp (fderiv ℝ (z 0) x - fderiv ℝ (z 0) y)) v = 0
    rw [ContinuousLinearMap.comp_sub,h.projD,h.projD,sub_self]; rfl
  have ww : Window (d^2) (fun i => w (i+1) - fderiv ℝ F (z i x) (w i))
      (L*‖x-y‖*‖v‖) := by
    intro i
    let A := fderiv ℝ F (z i x)
    let B := fderiv ℝ F (z i y)
    have eq : w (i+1) - A (w i) = (A-B) (fderiv ℝ (z i) y v) := by
      simp only [w,A,B,h.stepD,sub_apply,
        ContinuousLinearMap.comp_apply,map_sub]
      abel
    change ‖w (i+1) - A (w i)‖ ≤ _
    rw [eq]
    have q : ‖A-B‖ ≤ L*(d^i.natAbs * ‖x-y‖) :=
      (hL _ _).trans (mul_le_mul_of_nonneg_left (h.lip _ _ _) hl)
    calc
      _ ≤ ‖A-B‖ * ‖fderiv ℝ (z i) y v‖ := (A-B).le_opNorm _
      _ ≤ (L*(d^i.natAbs * ‖x-y‖)) * (d^i.natAbs * ‖v‖) :=
        mul_le_mul q ((fderiv ℝ (z i) y).le_of_opNorm_le (h.normD _ _) _)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [← pow_mul,mul_comm (2:ℕ),pow_mul]; ring
  exact ((h.control x) _ _ gw iw (by positivity) ww t).trans (by apply le_of_eq; ring)

theorem c2 [FiniteDimensional ℝ E] (h : Trajectory P F z d K) {L : ℝ} (hl : 0 ≤ L)
    (hL : ∀ a b, ‖fderiv ℝ F a - fderiv ℝ F b‖ ≤ L*‖a-b‖) (t : ℤ) :
    ContDiff ℝ 2 (z t) := by
  let := FiniteDimensional.proper ℝ (X →L[ℝ] E)
  have kp := h.kp
  have dp := zero_lt_one.trans h.dp
  let T := ContinuousLinearMap.compL ℝ X E X P
  let D := fun (i : ℤ) (x : X) => fderiv ℝ F (z i x)
  let f := fun (i : ℤ) (p : X × (X →L[ℝ] E)) => (D i p.1).comp p.2
  let V := fun (i : ℤ) => fderiv ℝ (z i)
  have sm (i) : ContDiff ℝ 1 (f i) := by
    have cd : ContDiff ℝ 1 (D i) := (h.smooth.fderiv_right (by norm_num)).comp (h.c1 i)
    exact (cd.comp contDiff_fst).clm_comp contDiff_snd
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨(h.c1 t).differentiable one_ne_zero,fun hn => by simp at hn,?_⟩
  refine Family.c1 (z := V) (f := f) (P := T) (Q := 0) (r := d^2) (K := K*L)
    ⟨by positivity,by positivity,h.lipD hl hL,?_,h.stepD,sm,?_⟩ t
  · intro x y
    change P.comp (fderiv ℝ (z 0) x - fderiv ℝ (z 0) y) = 0
    rw [ContinuousLinearMap.comp_sub,h.projD,h.projD,sub_self]
  · intro x w gw iw ew j
    ext v
    have iv : P (w 0 v) = 0 := DFunLike.congr_fun iw v
    refine (h.control x).unique (gw.apply v) iv ?_ j
    intro i
    let R := ContinuousLinearMap.compL ℝ X E E (D i x)
    have hR : HasFDerivAt (fun u => f i (x,u)) R (V i x) := R.hasFDerivAt
    have eq : w (i+1) = R (w i) := (ew i).trans (partial_linear (sm i) hR (w i))
    exact DFunLike.congr_fun eq v
end Trajectory

/-- Enforcing the spectral gap for the central recurrence in fixed coordinates. -/
structure Normal (B : X ≃L[ℝ] X) (C : Y ≃L[ℝ] Y) (d : ℝ) : Prop where
  dp : 1 < d
  center : ∃ a, 0 < a ∧ a < d ∧ Upper B a ∧ Upper B.symm a
  hyper : Hyper C (d^2)
  peel : Peels B C

theorem near_lip {A : E ≃L[ℝ] E} {a d : ℝ} (ha : a < d)
    (h : Upper A a) (h' : Upper A.symm a) :
    ∃ e, 0 < e ∧ ∀ G, Near A G e →
      (∀ x y, ‖G x-G y‖ ≤ d*‖x-y‖) ∧ (∀ x y, ‖G.symm x-G.symm y‖ ≤ d*‖x-y‖) := by
  have p := sub_pos.mpr ha
  obtain ⟨δ,hd,hi⟩ := Near.inverse (A := A) p
  have step (B : E ≃L[ℝ] E) (F : E ≃ₜ E) (hb : Upper B a) (hf : Near B F (d-a)) (x y) :
      ‖F x-F y‖ ≤ d*‖x-y‖ := by
    linarith [norm_le_norm_sub_add (F x - F y) (B (x-y)),hf.err x y,hb (x-y)]
  exact ⟨min δ (d-a),lt_min hd p,fun G hg =>
    ⟨step A G h (hg.mono (min_le_right _ _)),step _ _ h' (hi G (hg.mono (min_le_left _ _)))⟩⟩

def walk (G : X ≃ₜ X) (t : ℤ) (x : X) : X := ((G.toEquiv : Equiv.Perm X) ^ t) x

theorem walk_zero (G : X ≃ₜ X) (x : X) : walk G 0 x = x := by simp [walk]

theorem walk_step (G : X ≃ₜ X) (t : ℤ) (x : X) :
    walk G (t+1) x = G (walk G t x) := by
  unfold walk
  rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply]; rfl

theorem walk_fix {G : X ≃ₜ X} (h : G 0 = 0) (t : ℤ) : walk G t 0 = 0 := by
  induction t using Int.induction_on with
  | zero => exact walk_zero _ _
  | succ n ih => rw [walk_step,ih,h]
  | pred n ih =>
    apply G.injective
    rw [← walk_step,sub_add_cancel,ih,h]

theorem walk_lip {d : ℝ} (hd : 0 < d) {G : X ≃ₜ X}
    (h : ∀ x y, ‖G x - G y‖ ≤ d * ‖x-y‖) (h' : ∀ x y, ‖G.symm x - G.symm y‖ ≤ d * ‖x-y‖)
    (t : ℤ) (x y : X) : ‖walk G t x - walk G t y‖ ≤ d^t.natAbs * ‖x-y‖ := by
  induction t using Int.induction_on with
  | zero => simp [walk_zero]
  | succ n ih =>
    rw [walk_step,walk_step,show ((n:ℤ)+1).natAbs = (n:ℤ).natAbs+1 by omega,pow_succ',mul_assoc]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left ih hd.le)
  | pred n ih =>
    have b (v) : walk G (-↑n-1) v = G.symm (walk G (-↑n) v) := by
      apply G.injective
      rw [← walk_step,sub_add_cancel,G.apply_symm_apply]
    rw [b,b,show (-(n:ℤ)-1).natAbs = (-(n:ℤ)).natAbs+1 by omega,pow_succ',mul_assoc]
    exact (h' _ _).trans (mul_le_mul_of_nonneg_left ih hd.le)

theorem Trajectory.tangent [ProperSpace X] [ProperSpace Y] [FiniteDimensional ℝ X]
    {F : X × Y ≃ₜ X × Y} {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {e d K : ℝ}
    {z : ℤ → X → X × Y} (h : Trajectory (ContinuousLinearMap.fst ℝ X Y) F z d K)
    (hf : Near (B.prodCongr C) F e) (hz : ∀ t, z t 0 = 0) :
    HasFDerivAt (fun x => (z 0 x).2) (0 : X →L[ℝ] Y) 0 := by
  let V := fun t => fderiv ℝ (z t) 0
  have hd (i) : fderiv ℝ F (z i 0) = (B.prodCongr C).toContinuousLinearMap := by
    rw [hz,hf.tang.2.fderiv]
  have ht (v : X) : (V 0 v).2 = 0 := by
    let w := fun t => ((0:X),(V t v).2)
    have g : Growth (d^2) w := by
      obtain ⟨L,hl,p⟩ := ((h.growthD 0).apply v).snd
      exact ⟨L,hl,fun i => by simpa [w,V,Prod.norm_def] using p i⟩
    have he (i) : w (i+1) = fderiv ℝ F (z i 0) (w i) := by
      simp only [w,V,h.stepD,hd,ContinuousLinearMap.comp_apply]
      exact Prod.ext (map_zero B).symm rfl
    exact congrArg Prod.snd ((h.control 0).unique g rfl he 0)
  have s := (((h.c1 0).differentiable one_ne_zero 0).hasFDerivAt).snd
  exact (show (ContinuousLinearMap.snd ℝ X Y).comp (V 0) = 0 from
    ContinuousLinearMap.ext ht) ▸ (show HasFDerivAt (fun x => (z 0 x).2)
      ((ContinuousLinearMap.snd ℝ X Y).comp (V 0)) 0 from s)

theorem Near.derivative {F : E ≃ₜ E} {A : E ≃L[ℝ] E} {e : ℝ}
    (h : Near A F e) (he : 0 ≤ e) (sm : ContDiff ℝ 2 F) (x v : E) :
    ‖fderiv ℝ F x v - A v‖ ≤ e*‖v‖ := by
  have hd := ((sm.differentiable (by norm_num) x).hasFDerivAt.sub (A.hasFDerivAt (x := x)))
  have h1 := hd.le_of_lip' he (Eventually.of_forall (fun y => by
    change ‖F y - A y - (F x - A x)‖ ≤ _
    rw [show F y - A y - (F x - A x) = F y - F x - A (y-x) by rw [map_sub]; abel]
    exact h.err y x))
  exact ContinuousLinearMap.le_of_opNorm_le _ h1 v

theorem Normal.global [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {d : ℝ} (h : Normal B C d) :
    ∃ δ, 0 < δ ∧ ∀ F, Near (B.prodCongr C) F δ → ContDiff ℝ 2 F →
      (∃ L : ℝ, 0 ≤ L ∧ ∀ a b, ‖fderiv ℝ F a - fderiv ℝ F b‖ ≤ L*‖a-b‖) →
      ∃ G σ H, Reduction C F G σ H ∧ ContDiff ℝ 2 σ ∧
        HasFDerivAt (fun x => (σ x).2) (0 : X →L[ℝ] Y) 0 := by
  let := FiniteDimensional.proper ℝ X
  let := FiniteDimensional.proper ℝ Y
  obtain ⟨a,ap,lt,up,dn⟩ := h.center
  have dp := h.dp
  have dpos := zero_lt_one.trans dp
  obtain ⟨e,ep,hl⟩ := near_lip lt up dn
  obtain ⟨δ,hδ,peel⟩ := h.peel _ ep
  have dr : d < d^2 := by nlinarith
  have ec := estimate_center (r := d^2) (dp.trans dr).le ap (lt.trans dr) up dn
  have est : Estimate (B.prodCongr C) (d^2) (fun x => x.1 = 0) :=
    Estimate.prod (by positivity) ec h.hyper (fun _ e => ⟨e,trivial⟩)
  obtain ⟨ε,K,hε,hK,ctl⟩ := est.robust (by positivity)
  refine ⟨min δ ε,lt_min hδ hε,fun F hf sm hL => ?_⟩
  obtain ⟨L,lp,lip⟩ := hL
  obtain ⟨G,σ,H,hg,red⟩ := peel F (hf.mono (min_le_left _ _))
  obtain ⟨l1,l2⟩ := hl G hg
  let z := fun t x => σ (walk G t x)
  have hz : z 0 = σ := funext fun x => congrArg σ (walk_zero G x)
  have ht : Trajectory (ContinuousLinearMap.fst ℝ X Y) F z d K := by
    refine ⟨dp,hK,fun t x y => ?_,?_,?_,sm,fun x => ?_⟩
    · rw [← dist_eq_norm]
      exact (red.lip _ _).trans (by rw [dist_eq_norm]; exact walk_lip dpos l1 l2 _ _ _)
    · rw [hz]
      exact red.proj
    · intro t x
      unfold z
      rw [walk_step,red.inv]
    · exact ctl _ (fun t => (hf.mono (min_le_right _ _)).derivative hε.le sm _)
  have h0 (t) : z t 0 = 0 := by simp [z,walk_fix hg.zero,red.z]
  exact ⟨G,σ,H,red,hz ▸ ht.c2 lp lip 0,hz ▸ ht.tangent hf h0⟩

/-! ### Localizing a germ by rescaling a smooth bump -/

theorem cut_lip {f : E → E} {φ : E → ℝ} {r K e : ℝ}
    (rp : 0 < r) (kp : 0 ≤ K) (ep : 0 ≤ e) (h0 : f 0 = 0)
    (near : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x - f y‖ ≤ e*‖x-y‖)
    (small : ∀ x, ‖φ x‖ ≤ 1) (off : ∀ x, r ≤ ‖x‖ → φ x = 0)
    (lip : ∀ x y, ‖φ x-φ y‖ ≤ K/r*‖x-y‖) (x y : E) :
    ‖φ x • f x - φ y • f y‖ ≤ ((K+1)*e)*‖x-y‖ := by
  have b (a b : E) (ha : ‖a‖ ≤ r) :
      ‖φ a • f a - φ b • f b‖ ≤ ((K+1)*e)*‖a-b‖ := by
    rw [show φ a • f a - φ b • f b = (φ a-φ b) • f a + φ b • (f a - f b) by
      rw [sub_smul,smul_sub]; abel]
    have n : ‖f a‖ ≤ e*r := by
      have h := near a 0 ha (by simpa using rp.le)
      rw [h0,sub_zero,sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left ha ep)
    have s : ‖φ b • (f a - f b)‖ ≤ 1 * (e * ‖a-b‖) := by
      rcases le_total ‖b‖ r with hb|hb
      · rw [norm_smul]
        exact mul_le_mul (small _) (near a b ha hb) (norm_nonneg _) zero_le_one
      · rw [off _ hb,zero_smul,norm_zero]; positivity
    have p : ‖(φ a - φ b) • f a‖ ≤ K/r*‖a-b‖*(e*r) := by
      rw [norm_smul]
      exact mul_le_mul (lip a b) n (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans ((add_le_add p s).trans (by apply le_of_eq; field_simp))
  rcases le_total ‖x‖ r with hx | hx
  · exact b x y hx
  rcases le_total ‖y‖ r with hy | hy
  · rw [norm_sub_rev,norm_sub_rev x]
    exact b y x hy
  rw [off _ hx,off _ hy,zero_smul,zero_smul,sub_zero,norm_zero]; positivity

theorem cut [FiniteDimensional ℝ E] {f : E → E} (h : ContDiffAt ℝ 2 f 0)
    (h0 : f 0 = 0) (h1 : fderiv ℝ f 0 = 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ g : E → E, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 0] f ∧
      ∀ x y, ‖g x - g y‖ ≤ δ*‖x-y‖ := by
  let := FiniteDimensional.proper ℝ E
  let b : ContDiffBump (0:E) := ⟨1/2,1,by norm_num,by norm_num⟩
  have sm : ContDiff ℝ 2 b := b.contDiff (n := 2)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport sm (by norm_num)
  let e := δ/((K:ℝ)+1)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨s,hs,hl⟩ := (h.hasStrictFDerivAt (by norm_num)).exists_lipschitzOnWith_of_nnnorm_lt
    ⟨e,ep.le⟩ (by rw [h1,nnnorm_zero]; exact ep)
  have ev : ∀ᶠ x in 𝓝 0, x ∈ s ∧ ContDiffAt ℝ 2 f x :=
    (eventually_mem_set.mpr hs).and (h.eventually (by simp))
  obtain ⟨r,rp,hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp ev
  have within (x : E) (hx : ‖x‖ ≤ r) := hr (show x ∈ Metric.closedBall 0 r by
    simpa [Metric.mem_closedBall] using hx)
  let φ := fun x : E => b (r⁻¹ • x)
  let g := fun x => φ x • f x
  have off (x : E) (hx : r ≤ ‖x‖) : φ x = 0 := by
    apply b.zero_of_le_dist
    change 1 ≤ dist (r⁻¹ • x) 0
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos rp,le_inv_mul_iff₀ rp,
      mul_one]
    exact hx
  have gz (x : E) (hx : r ≤ ‖x‖) : g x = 0 := by simp [g,off x hx]
  refine ⟨g,?_,HasCompactSupport.intro (isCompact_closedBall (0:E) r) ?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    rcases le_or_gt ‖x‖ r with hx|hx
    · have cp : ContDiff ℝ 2 φ := sm.comp (contDiff_const.smul contDiff_id)
      exact cp.contDiffAt.smul (within x hx).2
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hx)] with y hy
      exact gz y (le_of_lt hy)
  · intro x hx
    exact gz x (by exact (not_le.mp
      (show ¬ ‖x‖ ≤ r from by simpa [Metric.mem_closedBall] using hx)).le)
  · have lim : Tendsto (fun x : E => r⁻¹ • x) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun x : E => r⁻¹ • x) by fun_prop).tendsto 0
    filter_upwards [lim.eventually b.eventuallyEq_one] with x hx
    have q : φ x = 1 := hx
    simp [g,q]
  · have eq : ((K:ℝ)+1)*e = δ := mul_div_cancel₀ _ (by positivity)
    rw [← eq]
    apply cut_lip (φ := φ) rp K.coe_nonneg ep.le h0
      (fun x y hx hy => hl.norm_sub_le (within x hx).1 (within y hy).1) _ off
    · intro x y
      exact (hK.norm_sub_le (r⁻¹ • x) (r⁻¹ • y)).trans (by
        rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos rp,div_eq_mul_inv,mul_assoc])
    · intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ φ x from b.nonneg)]
      exact b.le_one

theorem perturb [CompleteSpace E] {A : E ≃L[ℝ] E} {u : E → E} {e b : ℝ}
    (he : 0 ≤ e) (hb : e < b) (ha : Lower A b) (hu : Continuous u)
    (h : ∀ x y, ‖u x - u y - A (x-y)‖ ≤ e * ‖x-y‖) :
    ∃ H : E ≃ₜ E, ⇑H = u := by
  have bp := sub_pos.mpr hb
  have low (x y) : (b-e)*dist x y ≤ dist (u x) (u y) := by
    rw [dist_eq_norm,dist_eq_norm]
    have p := h x y
    rw [norm_sub_rev] at p
    linarith [norm_le_norm_sub_add (A (x-y)) (u x-u y),ha (x-y)]
  have bij : Bijective u := by
    refine ⟨fun x y eq => ?_,onto_near he hb ha h⟩
    by_contra ne
    have p := low x y
    rw [eq,dist_self] at p
    exact (mul_pos bp (dist_pos.mpr ne)).not_ge p
  let v := (Equiv.ofBijective u bij).symm
  have inv (z) : u (v z) = z := (Equiv.ofBijective u bij).apply_symm_apply z
  have cv : LipschitzWith ⟨(b-e)⁻¹,by positivity⟩ v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (le_inv_mul_iff₀ bp).mpr (by simpa only [inv] using low (v x) (v y))
  exact ⟨⟨Equiv.ofBijective u bij,hu,cv.continuous⟩,rfl⟩

theorem localize [FiniteDimensional ℝ E] {F : E → E} {A : E ≃L[ℝ] E}
    (h : ContDiffAt ℝ 2 F 0) (ht : Tang A F) {δ : ℝ} (hd : 0 < δ) :
    ∃ H : E ≃ₜ E, Near A H δ ∧ ContDiff ℝ 2 H ∧ H =ᶠ[𝓝 0] F ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ a b, ‖fderiv ℝ H a - fderiv ℝ H b‖ ≤ L*‖a-b‖ := by
  let := FiniteDimensional.proper ℝ E
  let b := (cap A.symm)⁻¹
  have bp : 0 < b := inv_pos.mpr (cap_pos _)
  have l : Lower A b := by
    intro x
    unfold b
    rw [inv_mul_le_iff₀ (cap_pos A.symm)]
    simpa using cap_le A.symm (A x)
  let e := min (b/2) δ
  have ep := lt_min (half_pos bp) hd
  have eb : e < b := (min_le_left _ _).trans_lt (half_lt_self bp)
  have dz : fderiv ℝ (fun x => F x - A x) 0 = 0 :=
    (ht.2.sub A.hasFDerivAt).fderiv.trans (sub_self _)
  obtain ⟨g,cg,hg,eq,lg⟩ := cut (h.sub A.contDiff.contDiffAt)
    (by simp [ht.1]) dz ep
  have g0 : g 0 = 0 := by simpa [ht.1] using eq.self_of_nhds
  have d0 : fderiv ℝ g 0 = 0 := by
    rw [eq.fderiv_eq,dz]
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hg.fderiv ℝ)
    (cg.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)) one_ne_zero
  let u := fun x => A x + g x
  have cu : ContDiff ℝ 2 u := A.contDiff.add cg
  have er (x y : E) : u x-u y-A (x-y) = g x-g y := by unfold u; rw [map_sub]; abel
  have bd (x y) : ‖u x-u y-A (x-y)‖ ≤ e*‖x-y‖ := by rw [er]; exact lg x y
  obtain ⟨H,hH⟩ := perturb ep.le eb l cu.continuous bd
  refine ⟨H,Near.mono ⟨?_,?_,?_⟩ (min_le_right (b/2) δ),by rw [hH]; exact cu,?_,L,L.coe_nonneg,?_⟩
  · rw [hH]; simp [u,g0]
  · rw [hH]; exact bd
  · rw [hH]
    refine ⟨L,L.coe_nonneg,fun x y => ?_⟩
    rw [er]
    let R := max ‖x‖ ‖y‖
    refine (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun a _ => cg.differentiable (by norm_num) a) ?_
      (by simp [Metric.mem_closedBall,R]) (by simp [Metric.mem_closedBall,R])
    intro a ha
    have p := hl.norm_sub_le a 0
    rw [d0,sub_zero,sub_zero] at p
    exact p.trans (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall,R] using ha)
      L.coe_nonneg)
  · rw [hH]
    filter_upwards [eq] with x hx
    simp [u,hx]
  · rw [hH]
    have der (a) : fderiv ℝ u a = (A : E →L[ℝ] E) + fderiv ℝ g a :=
      (A.hasFDerivAt.add ((cg.differentiable (by norm_num) a).hasFDerivAt)).fderiv
    intro a b
    rw [der,der,add_sub_add_left_eq_sub]
    exact hl.norm_sub_le a b

/-- Formulation in terms of global maps but local identities. -/
def Solves (B : X ≃L[ℝ] X) (C : Y ≃L[ℝ] Y) : Prop :=
  ∀ F : X × Y → X × Y, ContDiffAt ℝ 2 F 0 → Tang (B.prodCongr C) F →
    ∃ (h : X → Y) (H : X × Y ≃ₜ X × Y),
      h 0 = 0 ∧ ContDiff ℝ 2 h ∧ HasFDerivAt h (0 : X →L[ℝ] Y) 0 ∧
      (∀ᶠ x in 𝓝 0, (F (x,h x)).2 = h (F (x,h x)).1) ∧ TId H ∧
      ∀ᶠ z in 𝓝 0, H (F z) = ((F ((H z).1,h (H z).1)).1,C (H z).2)

theorem Normal.solves [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {d : ℝ} (h : Normal B C d) :
    Solves B C := by
  intro F sm ht
  obtain ⟨δ,dp,glob⟩ := h.global
  obtain ⟨P,hP,p2,eq,lip⟩ := localize sm ht dp
  obtain ⟨G,σ,H,red,s2,t⟩ := glob P hP p2 lip
  have s0 : Tendsto σ (𝓝 0) (𝓝 0) := by simpa [red.z] using s2.continuous.tendsto 0
  have ep : ∀ᶠ x in 𝓝 0, F (x,(σ x).2) = σ (G x) := by
    filter_upwards [s0.eventually eq] with x hx
    rw [show (x,(σ x).2) = σ x from Prod.ext (red.proj x).symm rfl,← hx,red.inv]
  refine ⟨fun x => (σ x).2,H,congrArg Prod.snd red.z,s2.snd,t,?_,red.tang,?_⟩
  · filter_upwards [ep] with x hx
    rw [hx,red.proj]
  · have hh : Tendsto (fun z => (H z).1) (𝓝 0) (𝓝 0) := by
      simpa [red.tang.1] using H.continuous.fst.tendsto 0
    filter_upwards [eq,hh.eventually ep] with z he hg
    rw [← he,hg,red.proj,red.conj]

theorem Solves.pull {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y}
    {B' : E ≃L[ℝ] E} {C' : Z ≃L[ℝ] Z} (h : Solves B' C')
    (P : X ≃L[ℝ] E) (Q : Y ≃L[ℝ] Z)
    (bp : ∀ x, P (B x) = B' (P x)) (cq : ∀ y, Q (C y) = C' (Q y)) :
    Solves B C := by
  intro F sm ht
  let L := P.prodCongr Q
  let G := fun z => L (F (L.symm z))
  have sg : ContDiffAt ℝ 2 G 0 := L.contDiff.contDiffAt.comp 0
    ((show ContDiffAt ℝ 2 F (L.symm 0) by simpa).comp 0 L.symm.contDiff.contDiffAt)
  have tg : Tang (B'.prodCongr C') G := by
    have t := (show Tang L L from ⟨map_zero _,L.hasFDerivAt⟩).comp
      (ht.comp (show Tang L.symm L.symm from ⟨map_zero _,L.symm.hasFDerivAt⟩))
    have eq : (L.symm.trans (B.prodCongr C)).trans L = B'.prodCongr C' := by
      apply ContinuousLinearEquiv.ext
      funext ⟨x,y⟩
      exact Prod.ext ((bp (P.symm x)).trans (congrArg B' (P.apply_symm_apply x))) ((cq (Q.symm y)).trans (congrArg C' (Q.apply_symm_apply y)))
    rw [eq] at t
    exact t
  obtain ⟨u,H,h0,hu,tu,ep,tH,ec⟩ := h G sg tg
  let f := fun x => Q.symm (u (P x))
  let M := (L.toHomeomorph.trans H).trans L.symm.toHomeomorph
  have eq (x) : G (P x,u (P x)) = L (F (x,f x)) := by
    unfold G
    rw [show L.symm (P x,u (P x)) = (x,f x) from Prod.ext (P.symm_apply_apply x) rfl]
  have eM (z) : H (L z) = L (M z) := (L.apply_symm_apply _).symm
  refine ⟨f,M,by simp [f,h0],Q.symm.contDiff.comp (hu.comp P.contDiff),?_,?_,
    TId.coord (L := L) tH,?_⟩
  · have t1 := (show HasFDerivAt u (0 : E →L[ℝ] Z) (P 0) by simpa).comp 0 P.hasFDerivAt
    have t2 := Q.symm.hasFDerivAt.comp 0 t1
    simp only [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero] at t2
    exact t2
  · have p : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
    filter_upwards [p.eventually ep] with x hx
    rw [eq] at hx
    exact Q.injective (hx.trans (Q.apply_symm_apply _).symm)
  · have p : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [p.eventually ec] with z hz
    rw [show G (L z) = L (F z) by simp [G],eM,eM] at hz
    apply L.injective
    rw [hz]
    change ((G (P (M z).1,u (P (M z).1))).1,C' (Q (M z).2)) =
      (P (F ((M z).1,f (M z).1)).1,Q (C (M z).2))
    rw [eq,cq]
    rfl

/-! ### Spectral bands and adapted coordinates -/
open Polynomial

def Adapted (A : E ≃L[ℝ] E) (l u : ℝ) (P : ∀ {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V], (V ≃L[ℝ] V) → Prop) :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (Q : E ≃L[ℝ] V) (D : V ≃L[ℝ] V),
    (∀ x, Q (A x) = D (Q x)) ∧ Lower D l ∧ Upper D u ∧ P D

section Action
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W]

def pre (A : E ≃L[ℝ] E) : Module.End ℂ (E →ₗ[ℝ] W) where
  toFun v := v.comp A.toLinearEquiv.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev op (A : E ≃L[ℝ] E) := A.toLinearEquiv.toLinearMap

theorem dual_eval (A : E ≃L[ℝ] E) (v : E →ₗ[ℝ] W) (p : ℝ[X]) (x : E) :
    aeval (pre A) (p.map (algebraMap ℝ ℂ)) v x = v (aeval (op A) p x) := by
  rw [aeval_map_algebraMap]
  induction p using Polynomial.induction_on generalizing x with
  | C r =>
    rw [aeval_C,aeval_C]
    exact (map_smul v r x).symm
  | add p q hp hq =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply,map_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    conv_lhs => rw [mul_comm,map_mul,aeval_X,Module.End.mul_apply]
    conv_rhs => rw [map_mul,aeval_X,Module.End.mul_apply]
    exact ih (A x)

theorem split_step {q : ℂ[X]} (hq : q.Monic) (hne : q ≠ 1) :
    ∃ z : ℂ, q.IsRoot z ∧ ∃ p : ℂ[X], p.Monic ∧ p.natDegree < q.natDegree ∧
      q = p * (Polynomial.X - Polynomial.C z) := by
  have hd : q.degree ≠ 0 := by
    intro hd
    exact hne (hq.natDegree_eq_zero.mp (by simpa [degree_eq_natDegree hq.ne_zero] using hd))
  obtain ⟨z,hz⟩ := (IsAlgClosed.splits q).exists_eval_eq_zero hd
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr (show q.IsRoot z from hz)
  have hm := monic_X_sub_C z
  have pm := hm.of_mul_monic_left (hp ▸ hq)
  exact ⟨z,hz,p,pm,by rw [hp,hm.natDegree_mul pm,natDegree_X_sub_C]; omega,
    hp.trans (mul_comm _ _)⟩

theorem adapt_rec (A : E ≃L[ℝ] E) {l m u : ℝ} (lp : 0 < l)
    (lm : l < m) (mu : m < u) (n : ℕ)
    (q : ℂ[X]) (hq : q.Monic) (qn : q.natDegree ≤ n)
    (roots : ∀ z, q.IsRoot z → ‖z‖ = m)
    (v : E →ₗ[ℝ] W) (hv : aeval (pre A) q v = 0) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (L : E →ₗ[ℝ] V),
      ∀ x, ‖v x‖ ≤ ‖L x‖ ∧ l*‖L x‖ ≤ ‖L (A x)‖ ∧ ‖L (A x)‖ ≤ u*‖L x‖ := by
  induction n generalizing q v with
  | zero =>
    rw [hq.natDegree_eq_zero.mp (by omega),map_one,Module.End.one_apply] at hv
    subst v
    exact ⟨W,_,_,0,by simp⟩
  | succ n ih =>
    by_cases e : q = 1
    · exact ih q hq (by simp [e]) roots v hv
    obtain ⟨z,hz,p,hp,pn,eq⟩ := split_step hq e
    let w := aeval (pre A) (Polynomial.X - Polynomial.C z) v
    have hw : aeval (pre A) p w = 0 := by
      rw [eq,map_mul,Module.End.mul_apply] at hv
      exact hv
    have wz (x) : w x = v (A x) - z • v x := by
      unfold w
      rw [map_sub,aeval_X,aeval_C]
      rfl
    have pr (a : ℂ) (ha : p.IsRoot a) : ‖a‖ = m := roots a (by
      rw [eq,Polynomial.IsRoot,eval_mul,ha.eq_zero,zero_mul])
    obtain ⟨V,i,j,L,hL⟩ := ih p hp (by omega) pr w hw
    let η := min (m-l) (u-m)
    have ep : 0 < η := lt_min (sub_pos.mpr lm) (sub_pos.mpr mu)
    have el : η ≤ m-l := min_le_left _ _
    have eu : η ≤ u-m := min_le_right _ _
    let U := v.prod (η⁻¹ • L)
    have eqU (x) : ‖U x‖ = max ‖v x‖ (η⁻¹*‖L x‖) := by
      change ‖(v x,η⁻¹ • L x)‖ = _
      rw [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ep]
    refine ⟨W × V,_,_,U,fun x => ?_⟩
    have fst : ‖v x‖ ≤ ‖U x‖ := (eqU x).symm ▸ le_max_left _ _
    have snd : η⁻¹*‖L x‖ ≤ ‖U x‖ := (eqU x).symm ▸ le_max_right _ _
    have a : ‖v (A x) - z • v x‖ ≤ η*‖U x‖ :=
      (wz x) ▸ (hL x).1.trans ((inv_mul_le_iff₀ ep).mp snd)
    have q1 := abs_norm_sub_norm_le (v (A x)) (z • v x)
    rw [norm_smul,roots z hz] at q1
    obtain ⟨q2,q3⟩ := abs_le.mp (q1.trans a)
    refine ⟨fst,?_,?_⟩
    · rw [eqU (A x)]
      rcases max_choice ‖v x‖ (η⁻¹ * ‖L x‖) with h | h
      · have ex := (eqU x).trans h
        rw [ex] at q2 ⊢
        exact le_max_of_le_left (by nlinarith [norm_nonneg (v x)])
      · rw [(eqU x).trans h,mul_left_comm]
        exact le_max_of_le_right (mul_le_mul_of_nonneg_left (hL x).2.1 (by positivity))
    · rw [eqU (A x)]
      have mp := lp.trans lm
      refine max_le (by nlinarith [norm_nonneg (U x)]) ?_
      exact (mul_le_mul_of_nonneg_left (hL x).2.2 (by positivity : 0 ≤ η⁻¹)).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left snd (mp.trans mu).le)

end Action

def Root (p : ℝ[X]) (z : ℂ) := aeval z p = 0

theorem root_iff {p : ℝ[X]} {z : ℂ} : Root p z ↔ (p.map (algebraMap ℝ ℂ)).IsRoot z := by
  rw [Root,Polynomial.IsRoot,Polynomial.eval_map,aeval_def]

theorem adapt_band [FiniteDimensional ℝ E] (A : E ≃L[ℝ] E)
    {l m u : ℝ} (lp : 0 < l) (lm : l < m) (mu : m < u)
    {p : ℝ[X]} (hp : p.Monic) (ha : aeval (op A) p = 0)
    (roots : ∀ z, Root p z → ‖z‖ = m) :
    Adapted A l u (fun _ => True) := by
  let ι := Fin (Module.finrank ℝ E)
  let B := (Module.finBasis ℝ E).equivFun
  let v : E →ₗ[ℝ] (ι → ℂ) := LinearMap.pi fun i =>
    Complex.ofRealLI.toLinearMap.comp ((LinearMap.proj i).comp B.toLinearMap)
  have iv : Injective v := by
    intro x y he
    exact B.injective (funext fun i => Complex.ofRealLI.injective (congrFun he i))
  let q := p.map (algebraMap ℝ ℂ)
  have hv : aeval (pre A) q v = 0 := by
    apply LinearMap.ext
    intro x
    unfold q
    rw [dual_eval,ha,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  obtain ⟨V,i,j,L,hL⟩ := adapt_rec A lp lm mu q.natDegree q (hp.map _) le_rfl
    (fun z hz => roots z (root_iff.mpr hz)) v hv
  have inj : Injective L := by
    intro x y he
    have q1 := (hL (x-y)).1
    rw [map_sub,map_sub,he,sub_self,norm_zero] at q1
    exact iv (sub_eq_zero.mp (norm_le_zero_iff.mp q1))
  let Q := (LinearEquiv.ofInjective L inj).toContinuousLinearEquiv
  let D := (Q.symm.trans A).trans Q
  have eq (x) : Q (A x) = D (Q x) := by simp [D]
  refine ⟨LinearMap.range L,_,_,L.finiteDimensional_range,Q,D,eq,?_,?_,trivial⟩
  · intro y
    obtain ⟨x,rfl⟩ := Q.surjective y
    rw [← eq]
    exact (hL x).2.1
  · intro y
    obtain ⟨x,rfl⟩ := Q.surjective y
    rw [← eq]
    exact (hL x).2.2

open scoped ComplexConjugate

theorem root_mul {p q : ℝ[X]} {z : ℂ} : Root (p*q) z ↔ Root p z ∨ Root q z := by
  simp only [Root,map_mul,mul_eq_zero]

theorem Root.dvd {p q : ℝ[X]} {z : ℂ} (h : Root p z) (hp : p ∣ q) : Root q z := by
  obtain ⟨a,rfl⟩ := hp
  exact root_mul.mpr (.inl h)

theorem same_radius {p : ℝ[X]} (hm : p.Monic) (hi : Irreducible p) {z w : ℂ}
    (hz : Root p z) (hw : Root p w) : ‖w‖ = ‖z‖ := by
  let q := Polynomial.X ^ 2 - Polynomial.C (2*z.re) * Polynomial.X + Polynomial.C (‖z‖^2)
  have eq (a : ℂ) : aeval a q = (a-z)*(a-conj z) := by
    simp only [q,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,Complex.coe_algebraMap,
      ← Complex.mul_conj']
    rw [← Complex.ofReal_mul,← Complex.add_conj]
    ring
  have d : p ∣ q := by
    rw [minpoly.eq_of_irreducible_of_monic hi hz hm]
    exact minpoly.dvd ℝ z (by rw [eq]; simp)
  have h : aeval w q = 0 := hw.dvd d
  rw [eq,mul_eq_zero,sub_eq_zero,sub_eq_zero] at h
  rcases h with rfl|rfl <;> simp

theorem split_radius (m : ℝ) (n : ℕ) (p : ℝ[X]) (hp : p.Monic) (hn : p.natDegree ≤ n) :
    ∃ q b : ℝ[X], q.Monic ∧ b.Monic ∧ p = q*b ∧
      (∀ z, Root q z → ‖z‖ ≠ m) ∧ (∀ z, Root b z → ‖z‖ = m) := by
  induction n generalizing p with
  | zero =>
    rw [hp.natDegree_eq_zero.mp (by omega)]
    exact ⟨1,1,monic_one,monic_one,by simp [Root]⟩
  | succ n ih =>
    by_cases e : p = 1
    · exact ih p hp (by simp [e])
    have pos : 0 < p.natDegree := Nat.pos_of_ne_zero (mt hp.natDegree_eq_zero.mp e)
    obtain ⟨a,hm,hi,f,hf⟩ := exists_monic_irreducible_factor p (not_isUnit_of_natDegree_pos p pos)
    have fm := hm.of_mul_monic_left (hf ▸ hp)
    have ap : 0 < a.natDegree := Nat.pos_of_ne_zero
      (fun h => hi.not_isUnit (by rw [hm.natDegree_eq_zero.mp h]; exact isUnit_one))
    rw [hf,hm.natDegree_mul fm] at hn
    obtain ⟨q,b,hq,hb,eq,qr,br⟩ := ih f fm (by omega)
    by_cases ha : ∃ z, Root a z ∧ ‖z‖ = m
    · obtain ⟨z,hz,ez⟩ := ha
      refine ⟨q,a*b,hq,hm.mul hb,by rw [hf,eq,mul_left_comm],qr,fun w hw => ?_⟩
      rcases root_mul.mp hw with h|h
      · exact (same_radius hm hi hz h).trans ez
      · exact br w h
    · refine ⟨a*q,b,hm.mul hq,hb,by rw [hf,eq,mul_assoc],fun z hz => ?_,br⟩
      rcases root_mul.mp hz with h|h
      · exact fun e => ha ⟨z,h,e⟩
      · exact qr z h

theorem separate {p : ℝ[X]} (hp : p.Monic) {z : ℂ} (hz : Root p z) :
    ∃ q b : ℝ[X], q.Monic ∧ b.Monic ∧ p = q*b ∧ IsCoprime q b ∧
      q.natDegree < p.natDegree ∧ (∀ w, Root q w → ‖w‖ ≠ ‖z‖) ∧
      (∀ w, Root b w → ‖w‖ = ‖z‖) := by
  obtain ⟨q,b,hq,hb,eq,qr,br⟩ := split_radius ‖z‖ _ p hp le_rfl
  have hbz : Root b z := (root_mul.mp (eq ▸ hz)).resolve_left (fun h => qr z h rfl)
  have ne : b ≠ 1 := by intro e; simp [Root,e] at hbz
  have pos := Nat.pos_of_ne_zero (mt hb.natDegree_eq_zero.mp ne)
  refine ⟨q,b,hq,hb,eq,IsRelPrime.isCoprime ?_,by rw [eq,hq.natDegree_mul hb]; omega,qr,br⟩
  intro d hd he
  by_contra h
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ d (mt isUnit_iff_degree_eq_zero.mpr h)
  exact qr w (Root.dvd hw hd) (br w (Root.dvd hw he))

theorem eval_intertwine (A : E ≃L[ℝ] E) (B : X ≃L[ℝ] X) (L : E →ₗ[ℝ] X)
    (h : ∀ x, L (A x) = B (L x)) (p : ℝ[X]) (x : E) :
    L (aeval (op A) p x) = aeval (op B) p (L x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C r => rw [aeval_C,aeval_C]; exact map_smul L r x
  | add p q hp hq => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    conv_lhs => rw [map_mul,aeval_X,Module.End.mul_apply]
    conv_rhs => rw [map_mul,aeval_X,Module.End.mul_apply]
    rw [ih]
    exact congrArg _ (h x)

abbrev part (A : E ≃L[ℝ] E) (p : ℝ[X]) := LinearMap.ker (aeval (op A) p)

theorem restrict_part [FiniteDimensional ℝ E] (A : E ≃L[ℝ] E) (p : ℝ[X]) :
    ∃ B : (part A p) ≃L[ℝ] (part A p), aeval (op B) p = 0 ∧
      ∀ x : part A p, (B x : E) = A x := by
  have inv (x) (hx : x ∈ part A p) : op A x ∈ part A p := by
    rw [part,LinearMap.mem_ker,← eval_intertwine A A (op A) (fun _ => rfl)]
    rw [LinearMap.mem_ker.mp hx,map_zero]
  let T := (op A).restrict inv
  have inj : Injective T := fun x y he => Subtype.ext (A.injective (congrArg Subtype.val he))
  let B := (LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  refine ⟨B,?_,fun x => rfl⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (eval_intertwine B A (part A p).subtype (fun _ => rfl) p x).trans
    (LinearMap.mem_ker.mp x.property)

theorem split_op [FiniteDimensional ℝ E] (A : E ≃L[ℝ] E) {p q : ℝ[X]}
    (hc : IsCoprime p q) (ha : aeval (op A) (p*q) = 0) :
    ∃ (B : (part A p) ≃L[ℝ] (part A p)) (D : (part A q) ≃L[ℝ] (part A q))
      (Q : E ≃L[ℝ] (part A p) × (part A q)),
      aeval (op B) p = 0 ∧ aeval (op D) q = 0 ∧
      ∀ x, Q (A x) = (B.prodCongr D) (Q x) := by
  have cp : IsCompl (part A p) (part A q) :=
    ⟨disjoint_ker_aeval_of_isCoprime _ hc,codisjoint_iff.mpr
      ((sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ hc).trans (LinearMap.ker_eq_top.mpr ha))⟩
  let S := ((part A p).prodEquivOfIsCompl (part A q) cp).toContinuousLinearEquiv
  obtain ⟨B,hb,eb⟩ := restrict_part A p
  obtain ⟨D,hd,ed⟩ := restrict_part A q
  refine ⟨B,D,S.symm,hb,hd,fun x => ?_⟩
  obtain ⟨⟨y,z⟩,rfl⟩ := S.surjective x
  rw [S.symm_apply_apply]
  apply S.injective
  rw [S.apply_symm_apply]
  change A (↑y + ↑z) = (B y : E) + (D z : E)
  rw [map_add,eb,ed]

structure Good (d : ℝ) (D : Y ≃L[ℝ] Y) : Prop where
  hyper : Hyper D (d^2)
  peel : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (B : V ≃L[ℝ] V), Upper B d → Upper B.symm d → Peels B D

theorem Lower.prod {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {v : ℝ} (hp : 0 < v)
    (h : Lower B v) (k : Lower C v) : Lower (B.prodCongr C) v := by
  intro z
  rw [Prod.norm_def z,Prod.norm_def,mul_max_of_nonneg _ _ hp.le]
  exact max_le_max (h _) (k _)

theorem Upper.prod {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {v : ℝ} (hp : 0 < v)
    (h : Upper B v) (k : Upper C v) : Upper (B.prodCongr C) v := by
  intro z
  rw [Prod.norm_def z,Prod.norm_def,mul_max_of_nonneg _ _ hp.le]
  exact max_le_max (h _) (k _)

theorem Good.stable [ProperSpace X] [ProperSpace Y]
    {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {d a b v : ℝ}
    (dp : 1 < d) (h : Good d B) (bl : Lower B v) (cl : Lower C b) (cu : Upper C a)
    (ap : 0 < a) (av : a < v) (vd : v < d⁻¹) (ad : a*d^2 < 1) (ab : a^2 < b) :
    Good d (B.prodCongr C) := by
  have dd := zero_lt_one.trans dp
  refine ⟨Estimate.prod (by positivity) h.hyper (hyper_stable (by nlinarith) ap cu ad)
    (fun _ _ => ⟨trivial,trivial⟩),?_⟩
  intro V i j k A hi hj
  have al : Lower A v := (hj.inv dd).mono vd.le
  exact (h.peel A hi hj).prod (peels_stable ap cl cu (al.prod (ap.trans av) bl) av ab)

theorem Good.unstable [ProperSpace X] [ProperSpace Y]
    {B : X ≃L[ℝ] X} {C : Y ≃L[ℝ] Y} {d a b v : ℝ}
    (dp : 1 < d) (h : Good d B) (bu : Upper B v) (cl : Lower C b) (cu : Upper C a)
    (ap : 0 < a) (dv : d < v) (vb : v < b) (bd : d^2 < b) (ab : a < b^2) :
    Good d (B.prodCongr C) := by
  have vp := (zero_lt_one.trans dp).trans dv
  have bp := vp.trans vb
  have ad : b⁻¹ * d^2 < 1 := by rw [inv_mul_lt_iff₀ bp,mul_one]; exact bd
  have ub := cl.inv bp
  have lt : b⁻¹ < v⁻¹ := (inv_lt_inv₀ bp vp).mpr vb
  have sq : (b⁻¹)^2 < a⁻¹ := by rw [inv_pow]; exact (inv_lt_inv₀ (by positivity) ap).mpr ab
  have d2 : 1 ≤ d^2 := by nlinarith
  have hc : Hyper C (d^2) := (hyper_stable d2 (by positivity) ub ad).inv d2
  refine ⟨Estimate.prod (by positivity) h.hyper hc (fun _ _ => ⟨trivial,trivial⟩),?_⟩
  intro V i j k A hi hj
  have al : Lower (A.prodCongr B).symm v⁻¹ := ((hi.mono dv.le).prod vp bu).inv vp
  exact (h.peel A hi hj).prod (peels_stable (by positivity) (cu.inv ap) ub al lt sq).inverse

abbrev Ready (A : E ≃L[ℝ] E) (d l u : ℝ) := Adapted A l u (fun D => Good d D)

theorem ready_trivial [FiniteDimensional ℝ E] (A : E ≃L[ℝ] E) (d l u : ℝ)
    (h : aeval (op A) (1 : ℝ[X]) = 0) (dp : 1 < d) : Ready A d l u := by
  have z (x : E) : x = 0 := by
    rw [map_one] at h
    exact DFunLike.congr_fun h x
  let : Subsingleton E := ⟨fun a b => (z a).trans (z b).symm⟩
  refine ⟨E,_,_,inferInstance,ContinuousLinearEquiv.refl ℝ E,A,fun _ => rfl,
    fun x => by simp [z x],fun x => by simp [z x],?_,fun B _ _ => peels_zero B A⟩
  exact ⟨1,zero_lt_one,fun w M _ _ hm _ t => by rw [z (w t),norm_zero]; positivity⟩

theorem Root.finite {p : ℝ[X]} (hp : p.Monic) : {z | Root p z}.Finite := by
  apply (p.rootSet_finite ℂ).subset
  exact fun z hz => mem_rootSet.mpr ⟨hp.ne_zero,hz⟩

theorem Root.exists {p : ℝ[X]} (hp : p.Monic) (ne : p ≠ 1) : {z | Root p z}.Nonempty := by
  exact IsAlgClosed.exists_aeval_eq_zero ℂ p (fun h => ne
    (hp.natDegree_eq_zero.mp (by simpa [degree_eq_natDegree hp.ne_zero] using h)))

def Gap (d : ℝ) (z : ℂ) := ‖z‖*d^2 < 1 ∨ d^2 < ‖z‖

theorem extremes {p : ℝ[X]} (hp : p.Monic) (ne : p ≠ 1) {d : ℝ} (_dp : 1 < d)
    (hg : ∀ z, Root p z → Gap d z) :
    ∃ z, Root p z ∧ ((‖z‖*d^2 < 1 ∧ ∀ w, Root p w → ‖z‖ ≤ ‖w‖) ∨
      (d^2 < ‖z‖ ∧ ∀ w, Root p w → ‖w‖ ≤ ‖z‖)) := by
  have h := (Root.finite hp).isCompact
  obtain ⟨z,r,m⟩ := h.exists_isMinOn (Root.exists hp ne) continuous_norm.continuousOn
  rcases hg z r with lt|lt
  · exact ⟨z,r,.inl ⟨lt,fun w hw => m hw⟩⟩
  · obtain ⟨w,s,m'⟩ := h.exists_isMaxOn (Root.exists hp ne) continuous_norm.continuousOn
    exact ⟨w,s,.inr ⟨lt.trans_le (m' r),fun x hx => m' hx⟩⟩

theorem stable_rates {d m l u : ℝ} {q : ℝ[X]} (hq : q.Monic)
    (dp : 1 < d) (lp : 0 < l) (lm : l < m) (mu : m < u)
    (md : m*d^2 < 1) (lo : ∀ z, Root q z → m < ‖z‖) :
    ∃ v a b : ℝ, l < b ∧ b < m ∧ m < a ∧ a < v ∧ v < u ∧ v < d⁻¹ ∧
      a*d^2 < 1 ∧ a^2 < b ∧ ∀ z, Root q z → v < ‖z‖ := by
  have mp := lp.trans lm
  have dd := zero_lt_one.trans dp
  have d2 : d < d^2 := by nlinarith
  have m1 : m < 1 := (lt_mul_of_one_lt_right mp (dp.trans d2)).trans md
  have lt : m < d⁻¹ := by
    rw [← one_div,lt_div_iff₀ dd]
    nlinarith
  have h : ∀ᶠ v in 𝓝 m, ∀ z ∈ {w | Root q w}, v < ‖z‖ :=
    (Root.finite hq).eventually_all.mpr fun z hz => gt_mem_nhds (lo z hz)
  obtain ⟨v,mv,vr,vu,vd⟩ := (h.and ((show ∀ᶠ v in 𝓝 m, v < u from gt_mem_nhds mu).and
    (show ∀ᶠ v in 𝓝 m, v < d⁻¹ from gt_mem_nhds lt))).exists_gt
  have h1 : ∀ᶠ a in 𝓝 m, a*d^2 < 1 := (tendsto_id.mul_const _).eventually (gt_mem_nhds md)
  have h2 : ∀ᶠ a in 𝓝 m, a^2 < m := (tendsto_id.pow 2).eventually
    (gt_mem_nhds (show m^2 < m by nlinarith))
  obtain ⟨a,ma,av,ad,al⟩ := ((show ∀ᶠ a in 𝓝 m, a < v from gt_mem_nhds mv).and
    (h1.and h2)).exists_gt
  obtain ⟨b,bl,bm⟩ := exists_between (max_lt lm al)
  exact ⟨v,a,b,(max_lt_iff.mp bl).1,bm,ma,av,vu,vd,ad,(max_lt_iff.mp bl).2,vr⟩

theorem unstable_rates {d m l u : ℝ} {q : ℝ[X]} (hq : q.Monic)
    (dp : 1 < d) (lm : l < m) (mu : m < u)
    (md : d^2 < m) (up : ∀ z, Root q z → ‖z‖ < m) :
    ∃ v a b : ℝ, l < v ∧ v < b ∧ b < m ∧ m < a ∧ a < u ∧ d < v ∧
      d^2 < b ∧ a < b^2 ∧ ∀ z, Root q z → ‖z‖ < v := by
  have lt : d < m := lt_trans (by nlinarith : d < d^2) md
  have m1 := dp.trans lt
  have h : ∀ᶠ v in 𝓝 m, ∀ z ∈ {w | Root q w}, ‖z‖ < v :=
    (Root.finite hq).eventually_all.mpr fun z hz => lt_mem_nhds (up z hz)
  obtain ⟨v,vm,vr,lv,dv⟩ := (h.and ((show ∀ᶠ v in 𝓝 m, l < v from lt_mem_nhds lm).and
    (show ∀ᶠ v in 𝓝 m, d < v from lt_mem_nhds lt))).exists_lt
  have h1 : ∀ᶠ b in 𝓝 m, d^2 < b := lt_mem_nhds md
  have h2 : ∀ᶠ b in 𝓝 m, m < b^2 := (tendsto_id.pow 2).eventually
    (lt_mem_nhds (show m < m^2 by nlinarith))
  obtain ⟨b,bm,vb,bd,ba⟩ := ((show ∀ᶠ b in 𝓝 m, v < b from lt_mem_nhds vm).and
    (h1.and h2)).exists_lt
  obtain ⟨a,ma,hi⟩ := exists_between (lt_min mu ba)
  exact ⟨v,a,b,lv,vb,bm,ma,(lt_min_iff.mp hi).1,dv,bd,(lt_min_iff.mp hi).2,vr⟩

theorem combine {A : E ≃L[ℝ] E} {R : X ≃L[ℝ] X} {S : Y ≃L[ℝ] Y}
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {B : V ≃L[ℝ] V} {D : W ≃L[ℝ] W}
    {Q : E ≃L[ℝ] X × Y} {T : X ≃L[ℝ] V} {U : Y ≃L[ℝ] W}
    (eq : ∀ x, Q (A x) = (R.prodCongr S) (Q x))
    (tr : ∀ x, T (R x) = B (T x)) (us : ∀ y, U (S y) = D (U y))
    {d l u : ℝ} (lp : 0 < l) (up : 0 < u) (lb : Lower B l) (ld : Lower D l)
    (ub : Upper B u) (ud : Upper D u) (g : Good d (B.prodCongr D)) : Ready A d l u := by
  refine ⟨V × W,_,_,inferInstance,Q.trans (T.prodCongr U),B.prodCongr D,
    fun x => ?_,lb.prod lp ld,ub.prod up ud,g⟩
  rw [ContinuousLinearEquiv.trans_apply,eq]
  exact Prod.ext (tr (Q x).1) (us (Q x).2)

theorem ready_induction {d : ℝ} (dp : 1 < d) (n : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (A : V ≃L[ℝ] V) (p : ℝ[X]) (l u : ℝ),
      0 < l → p.Monic → p.natDegree ≤ n → aeval (op A) p = 0 →
      (∀ z, Root p z → l < ‖z‖ ∧ ‖z‖ < u ∧ Gap d z) → Ready A d l u := by
  induction n with
  | zero =>
    intro V i j k A p l u _ hp hn ha _
    rw [hp.natDegree_eq_zero.mp (by omega)] at ha
    exact ready_trivial A d l u ha dp
  | succ n ih =>
    intro V i j k A p l u lp hp hn ha roots
    by_cases e : p = 1
    · rw [e] at ha
      exact ready_trivial A d l u ha dp
    obtain ⟨z,hz,extreme⟩ := extremes hp e dp (fun z hz => (roots z hz).2.2)
    obtain ⟨lm,mu,_⟩ := roots z hz
    have mp := lp.trans lm
    have up := mp.trans mu
    obtain ⟨q,b,hq,hb,eq,cop,qn,qr,br⟩ := separate hp hz
    rw [eq] at ha
    obtain ⟨R,S,Q,hr,hs,eqQ⟩ := split_op A cop ha
    have sub (w) (hw : Root q w) : Root p w := eq.symm ▸ root_mul.mpr (.inl hw)
    have n' : q.natDegree ≤ n := by omega
    rcases extreme with ⟨md,lo⟩|⟨md,hi⟩
    · obtain ⟨v,a,c,lc,cm,ma,av,vu,vd,ad,ac,vr⟩ :=
        stable_rates hq dp lp lm mu md (fun w hw =>
          lt_of_le_of_ne (lo w (sub w hw)) (Ne.symm (qr w hw)))
      have lv := ((lm.trans ma).trans av)
      obtain ⟨W,iW,jW,kW,T,B,tr,bl,bu,g⟩ := ih R q v u (lp.trans lv) hq n' hr
        (fun w hw => ⟨vr w hw,(roots w (sub w hw)).2⟩)
      obtain ⟨Z,iZ,jZ,kZ,U,D,us,dl,du,_⟩ := adapt_band S (lp.trans lc) cm ma hb hs br
      let := FiniteDimensional.proper ℝ W
      let := FiniteDimensional.proper ℝ Z
      exact combine eqQ tr us lp up (bl.mono lv.le) (dl.mono lc.le) bu
        (du.mono (av.trans vu).le) (g.stable dp bl dl du (mp.trans ma) av vd ad ac)
    · obtain ⟨v,a,c,lv,vc,cm,ma,au,dv,cd,ac,vr⟩ :=
        unstable_rates hq dp lm mu md (fun w hw =>
          lt_of_le_of_ne (hi w (sub w hw)) (qr w hw))
      have vu := (vc.trans cm).trans mu
      obtain ⟨W,iW,jW,kW,T,B,tr,bl,bu,g⟩ := ih R q l v lp hq n' hr
        (fun w hw => ⟨(roots w (sub w hw)).1,vr w hw,(roots w (sub w hw)).2.2⟩)
      obtain ⟨Z,iZ,jZ,kZ,U,D,us,dl,du,_⟩ := adapt_band S ((lp.trans lv).trans vc) cm ma hb hs br
      let := FiniteDimensional.proper ℝ W
      let := FiniteDimensional.proper ℝ Z
      exact combine eqQ tr us lp up bl (dl.mono (lv.trans vc).le) (bu.mono vu.le)
        (du.mono au.le) (g.unstable dp bu dl du (mp.trans ma) dv vc cd ac)

theorem parameters {p : ℝ[X]} (hp : p.Monic)
    (hg : ∀ z, Root p z → ‖z‖ ≠ 1) (h0 : ¬Root p 0) :
    ∃ d l u : ℝ, 1 < d ∧ 0 < l ∧ ∀ z, Root p z → l < ‖z‖ ∧ ‖z‖ < u ∧ Gap d z := by
  have fg : ∀ᶠ d in 𝓝 (1 : ℝ), ∀ z ∈ {w | Root p w}, Gap d z := by
    apply (Root.finite hp).eventually_all.mpr
    intro z hz
    rcases lt_or_gt_of_ne (hg z hz) with h|h
    · have t : Tendsto (fun d : ℝ => ‖z‖*d^2) (𝓝 1) (𝓝 ‖z‖) := by
        simpa using ((show Tendsto (fun x : ℝ => x) (𝓝 1) (𝓝 1) from tendsto_id).pow 2).const_mul ‖z‖
      exact (t.eventually (gt_mem_nhds h)).mono (fun _ e => .inl e)
    · have t : Tendsto (fun d : ℝ => d^2) (𝓝 1) (𝓝 1) := by
        simpa using (show Tendsto (fun x : ℝ => x) (𝓝 1) (𝓝 1) from tendsto_id).pow 2
      exact (t.eventually (gt_mem_nhds h)).mono (fun _ e => .inr e)
  have fl : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ z ∈ {w | Root p w}, l < ‖z‖ := by
    apply (Root.finite hp).eventually_all.mpr
    intro z hz
    exact gt_mem_nhds (norm_pos_iff.mpr (fun e => h0 (e ▸ hz)))
  have fu : ∀ᶠ u in atTop, ∀ z ∈ {w | Root p w}, ‖z‖ < u :=
    (Root.finite hp).eventually_all.mpr (fun z _ => eventually_gt_atTop _)
  obtain ⟨d,dp,hd⟩ := fg.exists_gt
  obtain ⟨l,lp,hl⟩ := fl.exists_gt
  obtain ⟨u,hu⟩ := fu.exists
  exact ⟨d,l,u,dp,lp,fun z hz => ⟨hl z hz,hu z hz,hd z hz⟩⟩

theorem solves_of_spectrum [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (B : X ≃L[ℝ] X) (C : Y ≃L[ℝ] Y) {p q : ℝ[X]} (hp : p.Monic) (hq : q.Monic)
    (hb : aeval (op B) p = 0) (hc : aeval (op C) q = 0)
    (bp : ∀ z, Root p z → ‖z‖ = 1) (cq : ∀ z, Root q z → ‖z‖ ≠ 1) (h0 : ¬Root q 0) :
    Solves B C := by
  obtain ⟨d,l,u,dp,lp,gap⟩ := parameters hq cq h0
  obtain ⟨W,iW,jW,kW,Q,D,eqQ,_,_,g⟩ := ready_induction dp _ C q l u lp hq le_rfl hc gap
  obtain ⟨a,ap,ad⟩ := exists_between dp
  have a0 := zero_lt_one.trans ap
  have ae : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ap
  obtain ⟨V,iV,jV,kV,P,A,eqP,lo,hi,_⟩ := adapt_band B (inv_pos.mpr a0) ae ap hp hb bp
  have inv : Upper A.symm a := by simpa using lo.inv (inv_pos.mpr a0)
  let := FiniteDimensional.proper ℝ V
  have n : Normal A D d := ⟨dp,⟨a,a0,ad,hi,inv⟩,g.hyper,g.peel A (hi.mono ad.le) (inv.mono ad.le)⟩
  exact n.solves.pull P Q eqP eqQ

open OMA.S_mo_510775

theorem mat_root {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    IsEigenvalue M z ↔ Root M.charpoly z := by
  rw [IsEigenvalue,Matrix.charpoly_map,root_iff]

theorem mat_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Root M.charpoly 0 ↔ M.det = 0 := by
  rw [root_iff,Polynomial.IsRoot,← coeff_zero_eq_eval_zero,coeff_map,
    coeff_zero_eq_eval_zero,Matrix.eval_charpoly,map_zero,zero_sub,Matrix.det_neg]
  simp

def mat_equiv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.det ≠ 0) :
    Coords n ≃L[ℝ] Coords n :=
  let inj : Injective M.toLin' := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))
  (LinearEquiv.ofBijective M.toLin' ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv

theorem mat_cayley {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.det ≠ 0) :
    aeval (op (mat_equiv M h)) M.charpoly = 0 := by
  change aeval M.toLin' M.charpoly = 0
  rw [← Matrix.charpoly_toLin',LinearMap.aeval_self_charpoly]

end CenterProof

open CenterProof OMA.S_mo_510775

theorem OMA.solution : type_of% @OMA.S_mo_510775.main := by
  intro c d B C F hb hc nz zero sm der
  have bp (z) (hz : Root B.charpoly z) : ‖z‖ = 1 := hb z ((mat_root _ _).mpr hz)
  have cq (z) (hz : Root C.charpoly z) : ‖z‖ ≠ 1 := hc z ((mat_root _ _).mpr hz)
  have bn : B.det ≠ 0 := fun e => by simpa using bp 0 ((mat_zero B).mpr e)
  have sol := solves_of_spectrum (mat_equiv B bn) (mat_equiv C nz)
    B.charpoly_monic C.charpoly_monic (mat_cayley B bn) (mat_cayley C nz) bp cq
    (mt (mat_zero C).mp nz)
  obtain ⟨h,H,h0,hs,hd,hi,tH,conj⟩ := sol F (sm.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) ⟨zero,der⟩
  exact ⟨h,H.toOpenPartialHomeomorph,h0,hs.contDiffAt,hd,hi,Set.mem_univ _,tH.1,tH.2,conj⟩
