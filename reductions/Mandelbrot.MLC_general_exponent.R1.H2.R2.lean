import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1

-- Reduction Mandelbrot.MLC_general_exponent.R1.H2.R2 of step Mandelbrot.MLC_general_exponent.R1.H2
-- Credit: @marksbuild

/-!
# Local connectivity from rational grids with finite escape tests

For each depth L the graph is finite. Multiply coordinates by
q = 2 (6^n + 1)^(L+1). The first iterate confines the integer coordinates
to [-3q,3q]. Testing the next L iterates and the distances only requires
rational arithmetic after squaring. No test for membership in a fractal
or location of a periodic center is required.

For each requested radius there must be a uniform input radius. At every
requested jump size one may choose a new depth, on which every close pair
is joined within the requested radius of its first point. Only this
uniform graph property is left, for the quadratic and higher degree
families separately. The theorem criterion also proves necessity.

The compact intersection argument builds on the chain approach by
Ethant35 in the other reduction of the root. Here both the endpoints and
all intermediate vertices belong to the same explicit lattice in the
finite escape approximation. We prove convergence of these finite sets
from both sides, with an explicit bound for rounding true parameters.
-/

namespace OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R2

open Mandelbrot Set Metric Topology Filter Bornology Function

/-- The uniform rational graph test for the quadratic family. -/
def H1 : Prop :=
  let n : ℕ := 2
    let V := fun L : ℕ =>
      let q := 2*((6:ℝ)^n+1)^(L+1)
      {a : ℂ | (∃ i j : ℤ, q*a.re = i ∧ q*a.im = j) ∧
        ∀ k : ℕ, k ≤ L+1 → ‖(fun z : ℂ => z^n+a)^[k] 0‖ ≤ 3}
    ∀ e : ℕ, ∃ d : ℕ, ∀ m : ℕ, ∃ L ≥ m, ∀ a ∈ V L, ∀ b ∈ V L,
      dist a b < 1 / ((d:ℝ)+1) →
      let W := V L ∩ closedBall a (1 / ((e:ℝ)+1))
      Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ 1 / ((m:ℝ)+1)) a b

/-- The uniform rational graph test for each higher degree. The
choice of input radius and depth can depend on the degree. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let V := fun L : ℕ =>
      let q := 2*((6:ℝ)^n+1)^(L+1)
      {a : ℂ | (∃ i j : ℤ, q*a.re = i ∧ q*a.im = j) ∧
        ∀ k : ℕ, k ≤ L+1 → ‖(fun z : ℂ => z^n+a)^[k] 0‖ ≤ 3}
    ∀ e : ℕ, ∃ d : ℕ, ∀ m : ℕ, ∃ L ≥ m, ∀ a ∈ V L, ∀ b ∈ V L,
      dist a b < 1 / ((d:ℝ)+1) →
      let W := V L ∩ closedBall a (1 / ((e:ℝ)+1))
      Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ 1 / ((m:ℝ)+1)) a b

section
variable {A : Type*} [TopologicalSpace A] [T2Space A]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos910.erdos_910.parts.i.R3.H1.lean#L14-L28 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L100-L114 (via LTS Wiki)
private theorem preconnected_iInter_of_directed [NormalSpace A]
    {ι : Type*} [Nonempty ι] {K : ι → Set A} (hdir : Directed (· ⊇ ·) K)
    (hcompact : ∀ i, IsCompact (K i)) (hconn : ∀ i, IsConnected (K i)) :
    IsPreconnected (⋂ i, K i) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed
    (isClosed_iInter fun i => (hcompact i).isClosed)]
  intro S T hS hT hcover hdisj
  obtain ⟨U, V, hU, hV, hSU, hTV, hUV⟩ := normal_separation hS hT hdisj
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact hdir hcompact fun x hx =>
    (hU.union hV).mem_nhds (union_subset_union hSU hTV (hcover hx))
  rcases (hconn i).isPreconnected.subset_or_subset hU hV hUV hi with hiU | hiV
  · exact Or.inl (Disjoint.left_le_of_le_sup_right hcover
      (hUV.mono ((iInter_subset K i).trans hiU) hTV))
  · exact Or.inr (Disjoint.left_le_of_le_sup_left hcover
      (hUV.symm.mono ((iInter_subset K i).trans hiV) hSU))

end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Mandelbrot.MLC.R1.lean#L16-L22 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L119-L125 (via LTS Wiki)
lemma orbit_parameter_continuous (n k : ℕ) :
    Continuous (fun c : ℂ => (fun z => z^n + c)^[k] 0) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.pow n).add continuous_id

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Mandelbrot.MLC.R1.lean#L61-L78 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L128-L145 (via LTS Wiki)
lemma locallyConnected_of_component_balls {M : Set ℂ}
    (control : ∀ x ∈ M, ∀ r : ℝ, 0 < r → ∃ d : ℝ, 0 < d ∧
      M ∩ ball x d ⊆ connectedComponentIn (M ∩ ball x r) x) :
    LocallyConnectedSpace M := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨d, hd, hdC⟩ := control x x.property r hr
  let C := connectedComponentIn (M ∩ ball (x:ℂ) r) (x:ℂ)
  have hCM : C ⊆ M := (connectedComponentIn_subset _ _).trans inter_subset_left
  refine ⟨((↑) : M → ℂ) ⁻¹' C, Metric.mem_nhds_iff.mpr ⟨d, hd, ?_⟩, ?_, ?_⟩
  · intro y hy
    exact hdC ⟨y.property, hy⟩
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hCM]
    exact isPreconnected_connectedComponentIn
  · intro y hy
    exact hball ((connectedComponentIn_subset _ _ hy).2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L195-L201 (via LTS Wiki)
lemma orbit_bound {n : ℕ} (hn : 2 ≤ n) {c : ℂ} (hc : c ∈ multibrotSet n) (k : ℕ) :
    ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ ≤ 2 := by
  rw [multibrotSet_eq hn] at hc
  have hreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : ((n : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact (hc k).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr).trans_eq
    (Real.rpow_one _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L203-L209 (via LTS Wiki)
lemma multibrot_compact {n : ℕ} (hn : 2 ≤ n) : IsCompact (multibrotSet n) := by
  have hb : multibrotSet n ⊆ closedBall (0 : ℂ) 2 := by
    intro c hc
    simpa [Metric.mem_closedBall, zero_pow (show n ≠ 0 by omega)] using orbit_bound hn hc 1
  apply (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset _ hb
  rw [multibrotSet_eq hn, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (orbit_parameter_continuous n i).norm continuous_const

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L224-L238 (via LTS Wiki)
lemma small_steps {U W : Set ℂ} (hU : IsPreconnected U) (hsub : U ⊆ W)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) {η : ℝ} (hη : 0 < η) :
    Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ η) a b := by
  let R : ℂ → ℂ → Prop := fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ η
  have rev {u v} (h : R u v) : R v u := ⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩
  have sym {u v} (h : Relation.TransGen R u v) : Relation.TransGen R v u := by
    induction h with
    | single h => exact .single (rev h)
    | tail _ h ih => exact .head (rev h) ih
  apply hU.induction₂ (Relation.TransGen R) _ (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => sym h) ha hb
  intro u hu
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hη)]
    with v hv hv'
  exact .single ⟨hsub hu, hsub hv, by rw [dist_comm]; exact (mem_ball.mp hv').le⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L272-L287 (via LTS Wiki)
lemma chain_in_component {W Y : Set ℂ} {x a b : ℂ} {η : ℝ}
    (hη : 0 ≤ η) (hx : x ∈ closedBall a η)
    (thick : ∀ u ∈ W, closedBall u η ⊆ Y)
    (chain : Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ η) a b) :
    closedBall b η ⊆ connectedComponentIn Y x := by
  have step {u v : ℂ} (hu : closedBall u η ⊆ connectedComponentIn Y x)
      (hv : v ∈ W) (h : dist u v ≤ η) : closedBall v η ⊆ connectedComponentIn Y x := by
    have hvc := hu (show v ∈ closedBall u η from by rw [mem_closedBall, dist_comm]; exact h)
    rw [connectedComponentIn_eq hvc]
    exact Metric.isPreconnected_closedBall.subset_connectedComponentIn
      (mem_closedBall_self hη) (thick v hv)
  induction chain with
  | single h =>
    exact step (Metric.isPreconnected_closedBall.subset_connectedComponentIn hx
      (thick a h.1)) h.2.1 h.2.2
  | tail _ h ih => exact step ih h.2.1 h.2.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L291-L305 (via LTS Wiki)
lemma limit_component {K : ℕ → Set ℂ} {x y : ℂ} (hd : Antitone K)
    (hc : ∀ m, IsCompact (K m)) (hy : ∀ m, y ∈ connectedComponentIn (K m) x) :
    y ∈ connectedComponentIn (⋂ m, K m) x := by
  let C := fun m => closure (connectedComponentIn (K m) x)
  have hsub (m) : C m ⊆ K m :=
    closure_minimal (connectedComponentIn_subset _ _) (hc m).isClosed
  have hC : Antitone C := fun _ _ h => closure_mono (connectedComponentIn_mono x (hd h))
  have hk (m) : IsCompact (C m) := (hc m).of_isClosed_subset isClosed_closure (hsub m)
  have hconn (m) : IsConnected (C m) :=
    IsConnected.closure ⟨⟨y, hy m⟩, isPreconnected_connectedComponentIn⟩
  have H := preconnected_iInter_of_directed hC.directed_ge hk hconn
  have hx : x ∈ ⋂ m, C m := mem_iInter.mpr fun m =>
    subset_closure (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y, hy m⟩))
  exact H.subset_connectedComponentIn hx (iInter_mono hsub)
    (mem_iInter.mpr fun m => subset_closure (hy m))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L329-L332 (via LTS Wiki)
lemma mesh_anti : Antitone (fun i : ℕ => 1 / ((i : ℝ) + 1)) := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (by exact_mod_cast hij : (i : ℝ) ≤ (j : ℝ)) _)

lemma power_lip {z w : ℂ} (hz : ‖z‖ ≤ 3) (hw : ‖w‖ ≤ 3) (n : ℕ) :
    ‖z^n - w^n‖ ≤ 6^n * ‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ‖w^n‖ ≤ (6:ℝ)^n := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg w) (by linarith) _
    rw [show z^(n+1)-w^(n+1) = (z^n-w^n)*z+w^n*(z-w) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul ih hz (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))).trans
    rw [pow_succ]
    linarith [show 0 ≤ (6:ℝ)^n*‖z-w‖ by positivity]

lemma round_coord (t q : ℝ) (hq : 0 < q) :
    ∃ (r : ℝ) (i : ℤ), q*r = i ∧ |r-t| ≤ 1/q := by
  refine ⟨⌊t*q⌋ / q, ⌊t*q⌋, mul_div_cancel₀ _ hq.ne', ?_⟩
  rw [show ((⌊t*q⌋ : ℤ) : ℝ) / q - t = (((⌊t*q⌋ : ℤ) : ℝ)-t*q)/q by field_simp, abs_div, abs_of_pos hq]
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by linarith [Int.lt_floor_add_one (t*q)], by linarith [Int.floor_le (t*q)]⟩) hq.le

lemma round_plane (x : ℂ) (D : ℝ) (hD : 0 < D) :
    ∃ a : ℂ, (∃ i j : ℤ, 2*D*a.re = i ∧ 2*D*a.im = j) ∧ dist a x ≤ 1/D := by
  obtain ⟨r,i,hi,hr⟩ := round_coord x.re (2*D) (by positivity)
  obtain ⟨s,j,hj,hs⟩ := round_coord x.im (2*D) (by positivity)
  refine ⟨⟨r,s⟩,⟨i,j,hi,hj⟩,?_⟩
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply (add_le_add hr hs).trans
  exact le_of_eq (by field_simp; ring)

/-- Critical orbits of rounded parameters stay within one unit of the
true orbit up to and including the last test. -/
lemma shadow {n L : ℕ} (hn : 2 ≤ n) {x a : ℂ} (hx : x ∈ multibrotSet n)
    (close : dist a x ≤ 1/(6^n+1)^(L+1)) (k : ℕ) (hk : k ≤ L+1) :
    ‖(fun z : ℂ => z^n+a)^[k] 0‖ ≤ 3 := by
  let B : ℝ := 6^n+1
  let p := fun (c : ℂ) (i : ℕ) => (fun z : ℂ => z^n+c)^[i] 0
  have B1 : 1 ≤ B := by unfold B; simp
  have size (i : ℕ) (hi : i ≤ L+1) : B^i * ‖a-x‖ ≤ 1 := by
    rw [dist_eq_norm] at close
    calc
      _ ≤ B^(L+1) * (1/B^(L+1)) := mul_le_mul (pow_le_pow_right₀ B1 hi)
        close (norm_nonneg _) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  have bd (i : ℕ) (hi : i ≤ L+1) (err : ‖p a i - p x i‖ ≤ B^i * ‖a-x‖) :
      ‖p a i‖ ≤ 3 := by
    have h : ‖p x i‖ ≤ 2 := orbit_bound hn hx i
    linarith [norm_le_norm_sub_add (p a i) (p x i), size i hi]
  apply bd k hk
  induction k with
  | zero => simp [p]
  | succ k ih =>
    have hi : k ≤ L+1 := by omega
    specialize ih hi
    have lip := power_lip (bd k hi ih) ((orbit_bound hn hx k).trans (by norm_num : (2:ℝ) ≤ 3)) n
    change ‖p a k ^ n - p x k ^ n‖ ≤ 6^n * ‖p a k-p x k‖ at lip
    have ap (c : ℂ) : p c (k+1) = p c k ^ n + c := iterate_succ_apply' ..
    rw [ap,ap,add_sub_add_comm]
    apply (norm_add_le ..).trans
    apply (add_le_add_left (lip.trans (mul_le_mul_of_nonneg_left ih (by positivity))) _).trans
    have tmp := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=k) B1) (norm_nonneg (a-x))
    rw [pow_succ]
    unfold B at *
    linarith

lemma bounded_grid (q : ℝ) (hq : 0 < q) :
    {a : ℂ | (∃ i j : ℤ, q*a.re = i ∧ q*a.im = j) ∧ ‖a‖ ≤ 3}.Finite := by
  obtain ⟨N,hN⟩ := exists_int_gt (q*3)
  let F : ℤ × ℤ → ℂ := fun t => ⟨t.1/q,t.2/q⟩
  have bound (u : ℝ) (i : ℤ) (hi : q*u = i) (hu : |u| ≤ 3) : i ∈ Icc (-N) N := by
    have ha : |(i:ℝ)| ≤ q*3 := by
      rw [← hi,abs_mul,abs_of_pos hq]
      exact mul_le_mul_of_nonneg_left hu hq.le
    have h := abs_le.mp (ha.trans hN.le)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have fin := (finite_Icc (-N) N)
  apply ((fin.prod fin).image F).subset
  rintro a ⟨⟨i,j,hi,hj⟩,ha⟩
  refine ⟨(i,j),⟨bound _ _ hi ((Complex.abs_re_le_norm a).trans ha),
    bound _ _ hj ((Complex.abs_im_le_norm a).trans ha)⟩,?_⟩
  apply Complex.ext <;> simp [F,← hi,← hj, hq.ne']

/-- The active sets are finite, approximate every true point with a
known error, and have no persistent false positives. -/
theorem nets {n : ℕ} (hn : 2 ≤ n) :
    let V := fun L : ℕ =>
      let q := 2*((6:ℝ)^n+1)^(L+1)
      {a : ℂ | (∃ i j : ℤ, q*a.re = i ∧ q*a.im = j) ∧
        ∀ k : ℕ, k ≤ L+1 → ‖(fun z : ℂ => z^n+a)^[k] 0‖ ≤ 3}
    (∀ L, (V L).Finite) ∧
    (∀ L, ∀ x ∈ multibrotSet n, ∃ a ∈ V L, dist a x ≤ 1/((L:ℝ)+1)) ∧
    (∀ t : ℝ, 0 < t → ∃ p : ℕ, ∀ L ≥ p, V L ⊆ thickening t (multibrotSet n)) := by
  intro V
  let S := fun L : ℕ =>
    {a : ℂ | ∀ k : ℕ, k ≤ L+1 → ‖(fun z : ℂ => z^n+a)^[k] 0‖ ≤ 3}
  have bd {L : ℕ} {a : ℂ} (ha : a ∈ S L) : ‖a‖ ≤ 3 := by
    simpa [zero_pow (show n ≠ 0 by omega)] using ha 1 (by omega)
  refine ⟨fun L => (bounded_grid (2*((6:ℝ)^n+1)^(L+1)) (by positivity)).subset
    (fun a ha => ⟨ha.1, bd (L:=L) ha.2⟩), ?_, ?_⟩
  · intro L x hx
    obtain ⟨a,lat,close⟩ := round_plane x (((6:ℝ)^n+1)^(L+1)) (by positivity)
    refine ⟨a,⟨lat, shadow hn hx close⟩,close.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
    have hL : (L:ℝ)+1 ≤ 2^(L+1) := by exact_mod_cast (Nat.lt_two_pow_self (n:=L+1)).le
    exact hL.trans (pow_le_pow_left₀ (by norm_num)
      (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6) (n:=n)]) _)
  · intro t ht
    have down : Antitone S := by
      intro i j hij c hc k hk
      exact hc k (by omega)
    have compact (L : ℕ) : IsCompact (S L) := by
      apply (isCompact_closedBall (0:ℂ) 3).of_isClosed_subset
      · unfold S
        simp only [ofPred_forall]
        exact isClosed_iInter fun k => isClosed_iInter fun _ =>
          isClosed_le (orbit_parameter_continuous n k).norm continuous_const
      · intro a ha
        simpa [mem_closedBall] using bd (L:=L) ha
    have sub : (⋂ i, S i) ⊆ multibrotSet n := by
      intro x hx esc
      rw [← tendsto_norm_atTop_iff_cobounded] at esc
      obtain ⟨i,hi⟩ := (tendsto_atTop.1 esc 4).exists
      exact (by norm_num : ¬ (4:ℝ) ≤ 3) (hi.trans (mem_iInter.mp hx i i (by omega)))
    obtain ⟨p,hp⟩ := exists_subset_nhds_of_isCompact down.directed_ge compact
      (U:=thickening t (multibrotSet n)) (fun x hx =>
        isOpen_thickening.mem_nhds (mem_thickening_iff.mpr ⟨x,sub hx,by simpa using ht⟩))
    exact ⟨p, fun L hL a ha => hp (down hL ha.2)⟩

/-- Sufficient direction for any compact planar set with convergent nets.
The neighbourhoods and the compact intersection argument use the approach
of Ethant35, adapted to two-sided approximations instead of centers.
Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L337-L393 -/
theorem of_graph {M : Set ℂ} (compact : IsCompact M) (V : ℕ → Set ℂ)
    (inner : ∀ L, ∀ x ∈ M, ∃ a ∈ V L, dist a x ≤ 1/((L:ℝ)+1))
    (outer : ∀ t : ℝ, 0 < t → ∃ p : ℕ, ∀ L ≥ p, V L ⊆ thickening t M)
    (test : ∀ e : ℕ, ∃ d : ℕ, ∀ m : ℕ, ∃ L ≥ m, ∀ a ∈ V L, ∀ b ∈ V L,
      dist a b < 1 / ((d:ℝ)+1) →
      let W := V L ∩ closedBall a (1 / ((e:ℝ)+1))
      Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ 1 / ((m:ℝ)+1)) a b) :
    LocallyConnectedSpace M := by
  apply locallyConnected_of_component_balls
  intro x hx r hr
  obtain ⟨e,he⟩ := exists_nat_one_div_lt (show 0 < r/8 by positivity)
  obtain ⟨d,hd⟩ := test e
  let δ : ℝ := 1 / ((d:ℝ)+1)
  have pd : 0 < δ := by unfold δ; positivity
  refine ⟨δ/4,by positivity,?_⟩
  rintro y ⟨hy,hyx⟩
  have yx : dist y x < δ/4 := hyx
  let K := fun i : ℕ => closedBall x (r/2) ∩ cthickening (1/((i:ℝ)+1)) M
  have down : Antitone K := fun _ _ h _ hu =>
    ⟨hu.1,cthickening_mono (mesh_anti h) M hu.2⟩
  have co (i) : IsCompact (K i) :=
    (isCompact_closedBall x (r/2)).inter_right isClosed_cthickening
  have sub : (⋂ i, K i) ⊆ M ∩ ball x r := by
    intro z hz
    have H := mem_iInter.mp hz
    have hzx : dist z x ≤ r/2 := (H 0).1
    refine ⟨?_,mem_ball.mpr (by linarith)⟩
    by_contra hn
    have hc : z ∉ closure M := by rwa [compact.isClosed.closure_eq]
    obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (eventually_notMem_cthickening_of_infEDist_pos hc)).exists
    exact hi (H i).2
  apply connectedComponentIn_mono x sub
  apply limit_component down co
  intro i
  let η := min (min (r/8) (δ/4)) ((1/((i:ℝ)+1))/2)
  have pos : 0 < η := by unfold η; positivity
  have er : η ≤ r/8 := le_trans (min_le_left ..) (min_le_left ..)
  have ed : η ≤ δ/4 := le_trans (min_le_left ..) (min_le_right ..)
  have ei : η ≤ (1 / ((i:ℝ)+1))/2 := min_le_right ..
  obtain ⟨p,hp⟩ := outer η pos
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt pos
  let m := max p k
  obtain ⟨L,hL,paths⟩ := hd m
  have pm : p ≤ m := le_max_left ..
  have km : k ≤ m := le_max_right ..
  have step : 1/((m:ℝ)+1) ≤ η := (mesh_anti km).trans hk.le
  have size := (mesh_anti hL).trans step
  obtain ⟨a,ha,ax⟩ := inner L x hx
  obtain ⟨b,hb,by'⟩ := inner L y hy
  have ax' := ax.trans size
  have by2 := by'.trans size
  have ab : dist a b < δ := by
    linarith [dist_triangle_right a b x,dist_triangle b y x]
  let W := V L ∩ closedBall a (1/((e:ℝ)+1))
  have thick : ∀ u ∈ W, closedBall u η ⊆ K i := by
    rintro u ⟨hu,ua⟩ z hz
    have zu : dist z u ≤ η := hz
    have ua' : dist u a ≤ 1/((e:ℝ)+1) := ua
    obtain ⟨w,hw,uw⟩ := mem_thickening_iff.mp (hp L (pm.trans hL) hu)
    refine ⟨mem_closedBall.mpr ?_, closedBall_subset_cthickening hw _ ?_⟩
    · linarith [dist_triangle z u x,dist_triangle u a x]
    · exact (dist_triangle z u w).trans (by linarith)
  have chain : Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ η) a b := by
    apply Relation.TransGen.mono _ a b (paths a ha b hb ab)
    intro u v h
    exact ⟨h.1,h.2.1,h.2.2.trans step⟩
  have hxa : x ∈ closedBall a η := by rw [mem_closedBall,dist_comm]; exact ax'
  have hyb : y ∈ closedBall b η := by rw [mem_closedBall,dist_comm]; exact by2
  exact chain_in_component pos.le hxa thick chain hyb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/791eb1fb9f583180c31c62675e343529037013d6/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L242-L268 (via LTS Wiki)
-- Adapted from the Lebesgue number argument by Ethant35.
lemma uniform_small {M : Set ℂ} (compact : IsCompact M)
    (localC : LocallyConnectedSpace M) (ε : ℝ) (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ M, ∀ b ∈ M, dist a b < δ →
      ∃ U : Set ℂ, IsPreconnected U ∧ a ∈ U ∧ b ∈ U ∧ U ⊆ M ∩ ball a ε := by
  let : CompactSpace M := isCompact_iff_compactSpace.mp compact
  let : LocallyConnectedSpace M := localC
  let C := fun x : M => connectedComponentIn (ball x (ε/2)) x
  have hopen (x : M) : IsOpen (C x) := isOpen_ball.connectedComponentIn
  have hcover : (univ : Set M) ⊆ ⋃ x, C x :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponentIn (mem_ball_self (by positivity))⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcover
  refine ⟨δ,hδ,?_⟩
  intro a ha b hb hab
  let a' : M := ⟨a, ha⟩
  let b' : M := ⟨b, hb⟩
  obtain ⟨x, hx⟩ := hleb a' (mem_univ _)
  have hac : a' ∈ C x := hx (mem_ball_self hδ)
  have hbc : b' ∈ C x := hx (show dist b a < δ by rwa [dist_comm])
  let U := ((↑) : M → ℂ) '' C x
  have hU : IsPreconnected U :=
    isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
  refine ⟨U,hU,⟨a',hac,rfl⟩,⟨b',hbc,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨y.property,mem_ball.mpr ?_⟩
  have hyx : dist (y : ℂ) (x : ℂ) < ε / 2 := connectedComponentIn_subset (ball x (ε/2)) x hy
  have hax : dist a (x : ℂ) < ε / 2 := connectedComponentIn_subset (ball x (ε/2)) x hac
  linarith [dist_triangle_right (y : ℂ) a (x : ℂ)]

/-- Necessary direction. In fact every sufficiently deep graph works. -/
theorem to_graph {M : Set ℂ} (compact : IsCompact M) (V : ℕ → Set ℂ)
    (inner : ∀ L, ∀ x ∈ M, ∃ a ∈ V L, dist a x ≤ 1/((L:ℝ)+1))
    (outer : ∀ t : ℝ, 0 < t → ∃ p : ℕ, ∀ L ≥ p, V L ⊆ thickening t M)
    (localC : LocallyConnectedSpace M) :
    ∀ e : ℕ, ∃ d : ℕ, ∀ m : ℕ, ∃ L ≥ m, ∀ a ∈ V L, ∀ b ∈ V L,
      dist a b < 1 / ((d:ℝ)+1) →
      let W := V L ∩ closedBall a (1 / ((e:ℝ)+1))
      Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ 1 / ((m:ℝ)+1)) a b := by
  intro e
  let σ : ℝ := 1/((e:ℝ)+1)
  have ps : 0 < σ := by unfold σ; positivity
  obtain ⟨δ,pd,small⟩ := uniform_small compact localC (σ/2) (by positivity)
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt (show 0 < min (δ/4) σ by positivity)
  obtain ⟨dd,ds⟩ := lt_min_iff.mp hd
  refine ⟨d,?_⟩
  intro m
  let ρ := 1/((m:ℝ)+1)
  let t := min (min (σ/4) (δ/4)) (ρ/4)
  have pt : 0 < t := by unfold t ρ; positivity
  have ts : t ≤ σ/4 := le_trans (min_le_left ..) (min_le_left ..)
  have td : t ≤ δ/4 := le_trans (min_le_left ..) (min_le_right ..)
  have tr : t ≤ ρ/4 := min_le_right ..
  obtain ⟨p,hp⟩ := outer t pt
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt pt
  let L := max m (max k p)
  have kp : k ≤ L := le_trans (le_max_left ..) (le_max_right ..)
  have pp : p ≤ L := le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨L,le_max_left ..,?_⟩
  intro a ha b hb ab W
  obtain ⟨x,hx,ax⟩ := mem_thickening_iff.mp (hp L pp ha)
  obtain ⟨y,hy,by'⟩ := mem_thickening_iff.mp (hp L pp hb)
  have xy : dist x y < δ := by
    linarith only [pt,td,dd,ax,by',ab,dist_triangle_left x y a,dist_triangle a b y]
  obtain ⟨U,hU,xU,yU,sub⟩ := small x hx y hy xy
  have allU (z : ℂ) (hz : z ∈ U) : ∃ c ∈ V L, dist c z < t := by
    obtain ⟨c,hc,cz⟩ := inner L z (sub hz).1
    exact ⟨c,hc,lt_of_le_of_lt (cz.trans (mesh_anti kp)) hk⟩
  choose! f mem near using allU
  have good (z : ℂ) (hz : z ∈ U) : f z ∈ W := by
    refine ⟨mem z hz,mem_closedBall.mpr ?_⟩
    change dist (f z) a ≤ σ
    have zx : dist z x < σ/2 := (sub hz).2
    linarith only [pt,ts,zx,ax,near z hz,dist_triangle_right (f z) a x,
      dist_triangle (f z) z x]
  have lift : Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ ρ) (f x) (f y) := by
    have path := small_steps hU (Subset.refl U) xU yU pt
    apply Relation.TransGen.lift (p := fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ ρ) f _ x y path
    intro u v edge
    refine ⟨good u edge.1,good v edge.2.1,?_⟩
    linarith only [pt,near u edge.1,near v edge.2.1,edge.2.2,tr,
      dist_triangle_right (f u) (f v) v,dist_triangle (f u) u v]
  have aw : a ∈ W := ⟨ha,mem_closedBall_self ps.le⟩
  have bw : b ∈ W := ⟨hb,mem_closedBall.mpr (by rw [dist_comm]; exact (ab.trans ds).le)⟩
  exact (lift.head ⟨aw, good x xU, by linarith only [pt,ax,near x xU,tr,dist_triangle_right a (f x) x]⟩).tail
    ⟨good y yU,bw,by linarith only [pt,by',near y yU,tr,dist_triangle_right (f y) b y]⟩

/-- Both directions, with the same graphs, jump sizes and quantifiers. -/
theorem criterion {n : ℕ} (hn : 2 ≤ n) :
    LocallyConnectedSpace (multibrotSet n) ↔
    let V := fun L : ℕ =>
      let q := 2*((6:ℝ)^n+1)^(L+1)
      {a : ℂ | (∃ i j : ℤ, q*a.re = i ∧ q*a.im = j) ∧
        ∀ k : ℕ, k ≤ L+1 → ‖(fun z : ℂ => z^n+a)^[k] 0‖ ≤ 3}
    ∀ e : ℕ, ∃ d : ℕ, ∀ m : ℕ, ∃ L ≥ m, ∀ a ∈ V L, ∀ b ∈ V L,
      dist a b < 1 / ((d:ℝ)+1) →
      let W := V L ∩ closedBall a (1 / ((e:ℝ)+1))
      Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ 1 / ((m:ℝ)+1)) a b := by
  obtain ⟨_, inner, outer⟩ := nets hn
  exact ⟨to_graph (multibrot_compact hn) _ inner outer,
    of_graph (multibrot_compact hn) _ inner outer⟩

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_general_exponent_R1.H2 := by
  intro quadratic higher n hn
  apply (criterion hn).mpr
  rcases hn.eq_or_lt with h | h
  · subst n
    exact quadratic
  · exact higher n h

end OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R2
