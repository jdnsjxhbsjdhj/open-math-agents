import OMAStatements.S_mo_159374
open OMA.S_mo_159374
open Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Escape

abbrev H (G : Type) := lp (fun _ : G => ℂ) 2

variable {G : Type} [Group G]

-- The six-root path is adapted from Tim de Laat, arXiv:2612.26699, Proposition 5.2.
-- To test a whole sequence using finitely many scalar Fourier coefficients we use
-- signed square roots of the outer averages and separated right translates.
-- Small and Near record the summable estimates that one common multiplier must obey.
def Small (P : ℕ → (G → ℂ) → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ s : Finset (H G × H G), ∃ ε : ℝ, 0 < ε ∧
    ∀ f : G → ℂ, (∀ p ∈ s, coefficientBound (fun g => coefficient p.1 p.2 g * f g) ε) →
      ∀ n : ℕ, ‖P n f‖ ≤ δ / 2 ^ n

def Near (P Q : ℕ → (G → ℂ) → ℂ) : Prop :=
  Small (fun n f => P n f - Q n f)

lemma Small.add {P Q : ℕ → (G → ℂ) → ℂ} (h : Small P) (k : Small Q) :
    Small (fun n f => P n f + Q n f) := by
  classical
  intro δ hd
  obtain ⟨s, ε, he, hs⟩ := h (δ / 2) (by positivity)
  obtain ⟨t, κ, hk, ht⟩ := k (δ / 2) (by positivity)
  refine ⟨s ∪ t, min ε κ, lt_min he hk, fun f hf n => ?_⟩
  have h₁ := hs f (fun p hp => by
    obtain ⟨x,y,hxy,hb⟩ := hf p (Finset.mem_union_left _ hp)
    exact ⟨x,y,hxy,hb.trans_le (min_le_left _ _)⟩) n
  have h₂ := ht f (fun p hp => by
    obtain ⟨x,y,hxy,hb⟩ := hf p (Finset.mem_union_right _ hp)
    exact ⟨x,y,hxy,hb.trans_le (min_le_right _ _)⟩) n
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma Near.trans {P Q R : ℕ → (G → ℂ) → ℂ} (h : Near P Q) (k : Near Q R) : Near P R := by
  unfold Near at *
  simpa only [sub_add_sub_cancel] using h.add k

lemma Near.symm {P Q : ℕ → (G → ℂ) → ℂ} (h : Near P Q) : Near Q P := by
  intro δ hd
  obtain ⟨s, ε, he, hs⟩ := h δ hd
  exact ⟨s,ε,he,fun f hf n => by rw [norm_sub_rev]; exact hs f hf n⟩

def L (g : G) : H G →ₗᵢ[ℂ] H G where
  toFun v := ⟨fun i => v (g⁻¹ * i), by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    exact (memℓp_gen_iff hp).2 (((Equiv.mulLeft g⁻¹).summable_iff).2
      ((lp.memℓp v).summable hp))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    exact congrArg (fun x : ℝ => x ^ (1 / (2 : ENNReal).toReal))
      ((Equiv.mulLeft g⁻¹).tsum_eq (fun i => ‖v i‖ ^ (2 : ENNReal).toReal))

lemma L_apply (g : G) (v : H G) (i : G) : L g v i = v (g⁻¹ * i) := rfl

lemma L_mul (g h : G) (v : H G) : L (g*h) v = L g (L h v) := by
  apply lp.ext
  funext x
  simp only [L_apply, mul_inv_rev, mul_assoc]

lemma L_one (v : H G) : L 1 v = v := by
  apply lp.ext
  funext x
  simp [L_apply]

lemma cf (v w : H G) (g : G) : coefficient v w g = ⟪w, L g v⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  simp only [coefficient, RCLike.inner_apply, L_apply]
  rfl

lemma cf_le (v w : H G) (g : G) : ‖coefficient v w g‖ ≤ ‖v‖ * ‖w‖ := by
  rw [cf]
  simpa only [LinearIsometry.norm_map, mul_comm] using norm_inner_le_norm w (L g v) (𝕜 := ℂ)

open scoped Classical in
def pt (g : G) : H G := lp.single 2 g 1

lemma cf_pt (g : G) : coefficient (pt 1) (pt g) g = 1 := by
  classical
  rw [cf]
  simp [pt, lp.inner_single_left, L_apply]

-- An extra point-mass test controls the start. Summing the increments keeps the
-- averages of the multiplier minus one in a ball that misses their limit.
lemma telescope
    (chooseMultiplier : ∀ (s : Finset (H G × H G)), ∀ ε : ℝ, 0 < ε →
      ∃ ξ η : H G, ∀ p ∈ s,
        coefficientBound (fun g => coefficient p.1 p.2 g * (coefficient ξ η g - 1)) ε)
    (P : ℕ → (G → ℂ) → ℂ) (hP : Near P (fun n => P (n+1)))
    (hlimit : ∀ ξ η : H G, Tendsto (fun n => P n (fun g => coefficient ξ η g - 1))
        atTop (𝓝 (-1))) (hstart : ∃ g, ∀ f, P 0 f = f g) : False := by
  classical
  obtain ⟨g, hg⟩ := hstart
  obtain ⟨s, ε, he, hs⟩ := hP (1/8) (by norm_num)
  obtain ⟨ξ, η, hu⟩ := chooseMultiplier (insert (pt 1, pt g) s) (min ε (1/4))
    (by positivity)
  let f := fun x => coefficient ξ η x - 1
  have hb := hs f (fun p hp => by
    obtain ⟨v,w,hvw,hw⟩ := hu p (Finset.mem_insert_of_mem hp)
    exact ⟨v,w,hvw,hw.trans_le (min_le_left _ _)⟩)
  have hzero : ‖P 0 f‖ ≤ 1/4 := by
    obtain ⟨v,w,hvw,hw⟩ := hu (pt 1, pt g) (Finset.mem_insert_self ..)
    have ha : f g = coefficient v w g := by
      simpa only [cf_pt, one_mul, f] using congrFun hvw g
    rw [hg, ha]
    exact (cf_le _ _ _).trans (hw.le.trans (min_le_right _ _))
  have hbound (n : ℕ) : ‖P n f‖ ≤ 1/2 - (1/4) / 2^n := by
    induction n with
    | zero => norm_num; linarith
    | succ n ih =>
      calc
        _ ≤ ‖P n f‖ + ‖P n f - P (n+1) f‖ := by
          simpa only [sub_sub_cancel] using norm_sub_le (P n f) (P n f - P (n+1) f)
        _ ≤ _ := (add_le_add ih (hb n)).trans_eq (by rw [pow_succ]; ring)
  have hend : ‖(-1 : ℂ)‖ ≤ 1/2 := le_of_tendsto (hlimit ξ η).norm
    (Eventually.of_forall fun n => (hbound n).trans (sub_le_self _ (by positivity)))
  norm_num at hend

lemma move (g : G) (u v : H G) : ⟪u, L g v⟫_ℂ = ⟪L g⁻¹ u, v⟫_ℂ := by
  rw [← (L g).inner_map_map (L g⁻¹ u) v, ← L_mul, mul_inv_cancel, L_one]

-- The signed operator uses w, while the scalar average uses w squared.
-- We keep the indices even when two group elements happen to agree.
structure Block (G : Type) where
  I : Type
  s : Finset I
  g : I → G
  w : I → ℝ

namespace Block

def act (A : Block G) (v : H G) : H G :=
  ∑ i ∈ A.s, (A.w i : ℂ) • L (A.g i) v

def rev (A : Block G) : Block G := { A with g := fun i => (A.g i)⁻¹ }

def prob (A : Block G) : Block G := { A with w := fun i => A.w i ^ 2 }

def eval (A : Block G) (f : G → ℂ) : ℂ :=
  ∑ i ∈ A.s, (A.w i : ℂ)^2 * f (A.g i)

def Good (A : Block G) (C : ℝ) : Prop := ∀ v, ‖A.act v‖ ≤ C * ‖v‖

def At (A : Block G) (P : G → Prop) : Prop := ∀ i ∈ A.s, P (A.g i)

abbrev prod (A B : Block G) : Block G where
  I := A.I × B.I
  s := A.s ×ˢ B.s
  g i := A.g i.1 * B.g i.2
  w i := A.w i.1 * B.w i.2

instance : Mul (Block G) := ⟨prod⟩

def unit (G : Type) [Group G] : Block G where
  I := Unit
  s := {()}
  g _ := 1
  w _ := 1

lemma unit_good : (unit G).Good 1 := by
  intro v
  simp [unit, act, L_one]

lemma eval_unit (f : G → ℂ) : (unit G).eval f = f 1 := by simp [unit, eval]

lemma eval_prod (A B : Block G) (f : G → ℂ) :
    (A*B).eval f = A.eval fun a => B.eval fun b => f (a*b) := by
  change (A.prod B).eval _ = _
  simp only [eval, prod, Finset.sum_product, Complex.ofReal_mul, mul_pow, Finset.mul_sum,
    mul_assoc]

lemma act_prod (A B : Block G) (v : H G) :
    (A*B).act v = A.act (B.act v) := by
  change (A.prod B).act _ = _
  simp only [act, prod, Finset.sum_product, Complex.ofReal_mul, L_mul, map_sum, map_smul,
    Finset.smul_sum, mul_smul]

lemma avg_prod (A B : Block G) (v : H G) :
    (A*B).prob.act v = A.prob.act (B.prob.act v) := by
  have he : (A*B).prob = A.prob * B.prob := by
    change (A.prod B).prob = (A.prob).prod (B.prob)
    simp only [prod, prob, mul_pow]
    rfl
  rw [he, act_prod]

lemma Good.mul {A B : Block G} {C D : ℝ} (ha : A.Good C) (hb : B.Good D) (hc : 0 ≤ C) :
    (A*B).Good (C*D) := by
  intro v
  rw [act_prod, mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (hb v) hc)

lemma act_move (A : Block G) (u v : H G) :
    ⟪u, A.act v⟫_ℂ = ⟪A.rev.act u, v⟫_ℂ := by
  simp only [act, rev, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (move (A.g i) u v)

lemma Good.rev {A : Block G} {C : ℝ} (ha : A.Good C) : A.rev.Good C := by
  intro v
  by_cases hz : ‖A.rev.act v‖ = 0
  · have h := ha v
    exact hz.le.trans ((norm_nonneg _).trans h)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  calc
    _ = ‖⟪A.rev.act v, A.rev.act v⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
        (norm_nonneg _), sq]
    _ = ‖⟪v, A.act (A.rev.act v)⟫_ℂ‖ := by rw [act_move A]
    _ ≤ ‖v‖ * (C * ‖A.rev.act v‖) := (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _))
    _ = _ := by ring

lemma eval_cf (A : Block G) (v w : H G) :
    A.eval (coefficient v w) = ⟪w, A.prob.act v⟫_ℂ := by
  simp only [eval, act, prob, cf, inner_sum, inner_smul_right, Complex.ofReal_pow]

lemma cf_sandwich (A B : Block G) (v w : H G) (g : G) :
    coefficient (B.rev.act v) (A.act w) g =
    ∑ i ∈ A.s, ∑ j ∈ B.s, (A.w i : ℂ) * B.w j *
      coefficient v w ((A.g i)⁻¹ * g * (B.g j)⁻¹) := by
  simp only [cf, act, rev, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Finset.mul_sum, L_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [move (A.g i)⁻¹, inv_inv, mul_left_comm]

lemma cf_read (A B : Block G) (v w : H G) (g : G) :
    coefficient (B.act v) (A.rev.act w) g =
    ∑ i ∈ A.s, ∑ j ∈ B.s, (A.w i : ℂ) * B.w j *
      coefficient v w (A.g i * g * B.g j) := by
  have h := cf_sandwich A.rev B.rev v w g
  simpa only [rev, inv_inv] using h

lemma insert_signs (A B D : Block G) (a f : G → ℂ) (c : ℂ) (v w : H G)
    (hc : ∀ i ∈ A.s, ∀ j ∈ B.s, ∀ k ∈ D.s,
      a (A.g i * D.g k * B.g j) = c * A.w i * B.w j)
    (hv : (fun g => a g * f g) = coefficient v w) :
    c * (A * D * B).eval f =
    ⟪A.rev.act w, D.prob.act (B.act v)⟫_ℂ := by
  rw [← eval_cf]
  simp only [eval_prod]
  simp only [eval, cf_read, ← hv, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc (A.g i), hc i hi j hj k hk]
  ring

end Block

def R (g : G) : H G →ₗᵢ[ℂ] H G where
  toFun v := ⟨fun i => v (i * g⁻¹), by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    exact (memℓp_gen_iff hp).2 (((Equiv.mulRight g⁻¹).summable_iff).2
      ((lp.memℓp v).summable hp))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    exact congrArg (fun x : ℝ => x ^ (1 / (2 : ENNReal).toReal))
      ((Equiv.mulRight g⁻¹).tsum_eq (fun i => ‖v i‖ ^ (2 : ENNReal).toReal))

lemma R_apply (g : G) (v : H G) (i : G) : R g v i = v (i * g⁻¹) := rfl

lemma cf_R (v w : H G) (r g : G) :
    coefficient (R r v) (R r w) g = coefficient v w g := by
  rw [cf, cf, ← (R r).inner_map_map w (L g v)]
  have he : L g (R r v) = R r (L g v) := by
    apply lp.ext
    funext i
    simp only [L_apply, R_apply, mul_assoc]
  rw [he]

-- A simultaneous escape condition for both orientations of the cross terms.
def Thin (S : Set G) : Prop :=
  ∃ l : Filter G, l.NeBot ∧ ∀ a b : G, ∀ᶠ r in l, a*r*b ∉ S ∧ a*r⁻¹*b ∉ S

def FinVec (x : H G) := (Function.support (fun i => x i)).Finite

lemma FinVec.act (A : Block G) {v : H G} (hv : FinVec v) : FinVec (A.act v) := by
  refine (Set.Finite.biUnion A.s.finite_toSet
    (fun i _ => Set.Finite.image (fun t => A.g i * t) hv)).subset ?_
  intro x hx
  by_contra hn
  apply hx
  simp only [Block.act, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, L_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h : v ((A.g i)⁻¹ * x) = 0 := by
    by_contra hne
    exact hn (Set.mem_iUnion₂.mpr ⟨i, hi, _, hne, mul_inv_cancel_left _ _⟩)
  rw [h, smul_zero]

lemma cf_zero {v w : H G} {g : G} (hh : ∀ x, v (g⁻¹*x) * star (w x) = 0) :
    coefficient v w g = 0 := by
  simp only [coefficient, hh, tsum_zero]

lemma Thin.cross {S : Set G} (hs : Thin S) (v w : ℕ → H G)
    (hv : ∀ i, FinVec (v i)) (hw : ∀ i, FinVec (w i)) :
    ∃ r : ℕ → G, ∀ i j, i ≠ j → ∀ g ∈ S, coefficient (R (r i) (v i)) (R (r j) (w j)) g = 0 := by
  classical
  obtain ⟨l, hl, ha⟩ := hs
  let P := fun (i j : ℕ) (s t : G) => ∀ g ∈ S, coefficient (R s (v i)) (R t (w j)) g = 0
  have pick (n : ℕ) (u : (m : ℕ) → m < n → G) :
      ∃ r : G, ∀ m (h : m < n), P n m r (u m h) ∧ P m n (u m h) r := by
    have ev (i j : ℕ) (s : G) : ∀ᶠ r in l, P i j r s ∧ P i j s r := by
      have e : ∀ᶠ r in l, ∀ a ∈ Function.support (fun x => w j x),
          ∀ b ∈ Function.support (fun x => v i x), a*s*r⁻¹*b⁻¹ ∉ S ∧ a*r*s⁻¹*b⁻¹ ∉ S := by
        refine (eventually_all_finite (hw j)).2 fun a _ =>
          (eventually_all_finite (hv i)).2 fun b _ => ?_
        filter_upwards [ha (a*s) b⁻¹, ha a (s⁻¹*b⁻¹)] with r h k
        exact ⟨h.2, by simpa only [mul_assoc] using k.1⟩
      filter_upwards [e] with r hr
      constructor
      · intro g hg
        apply cf_zero
        intro x
        simp only [R_apply]
        by_cases hb : v i (g⁻¹*x*r⁻¹) = 0
        · rw [hb, zero_mul]
        by_cases hc : w j (x*s⁻¹) = 0
        · rw [hc, star_zero, mul_zero]
        exact False.elim ((hr _ hc _ hb).1 (by convert hg using 1; group))
      · intro g hg
        apply cf_zero
        intro x
        simp only [R_apply]
        by_cases hb : v i (g⁻¹*x*s⁻¹) = 0
        · rw [hb, zero_mul]
        by_cases hc : w j (x*r⁻¹) = 0
        · rw [hc, star_zero, mul_zero]
        exact False.elim ((hr _ hc _ hb).2 (by convert hg using 1; group))
    have h : ∀ᶠ r in l, ∀ m : Fin n, P n m r (u m m.isLt) ∧ P m n (u m m.isLt) r := by
      refine eventually_all.mpr fun m => ?_
      filter_upwards [ev n m (u m m.isLt), ev m n (u m m.isLt)] with r hr hr'
      exact ⟨hr.1, hr'.2⟩
    obtain ⟨r, hr⟩ := h.exists
    exact ⟨r, fun m hm => hr ⟨m,hm⟩⟩
  choose a h using pick
  let r : ℕ → G := fun n => Nat.strongRecOn n a
  have hr (i j : ℕ) (hij : j < i) : P i j (r i) (r j) ∧ P j i (r j) (r i) := by
    have he : r i = a i (fun m _ => r m) := Nat.strongRecOn_eq a i
    rw [he]
    exact h i (fun m _ => r m) j hij
  exact ⟨r, fun i j hij => (lt_or_gt_of_ne hij).elim
    (fun hlt => (hr j i hlt).2) (fun hgt => (hr i j hgt).1)⟩

def weight (n : ℕ) : ℝ := (1/2)^n

-- Right translations preserve each diagonal coefficient. Select them successively
-- so every off-diagonal coefficient vanishes on S, then sum both vector series.
lemma pack {S : Set G} (hs : Thin S) (v w : ℕ → H G)
    (hv : ∀ n, FinVec (v n)) (hw : ∀ n, FinVec (w n))
    (C : ℝ) (hv' : ∀ n, ‖v n‖ ≤ C) (hw' : ∀ n, ‖w n‖ ≤ C) :
    ∃ V W : H G, ∀ (g : G), g ∈ S → ∀ n : ℕ, (∀ i, i ≠ n → coefficient (v i) (w i) g = 0) →
      coefficient V W g = (weight n : ℂ)^2 * coefficient (v n) (w n) g := by
  obtain ⟨r, hr⟩ := hs.cross v w hv hw
  let T := fun (x : ℕ → H G) n => (weight n : ℂ) • R (r n) (x n)
  have hT (x : ℕ → H G) (hx : ∀ n, ‖x n‖ ≤ C) : Summable (T x) := by
    apply Summable.of_norm_bounded (g := fun n => weight n * C)
      ((summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right C)
    intro n
    have hn : 0 ≤ weight n := by unfold weight; positivity
    simpa only [T, norm_smul, Complex.norm_real, Real.norm_of_nonneg hn, LinearIsometry.norm_map]
      using mul_le_mul_of_nonneg_left (hx n) hn
  refine ⟨∑' n, T v n, ∑' n, T w n, fun g hg n hdiag => ?_⟩
  have hf := (hT v hv').hasSum
  have hk := (hT w hw').hasSum
  rw [HasSum] at hf hk
  have lim := hk.inner (𝕜 := ℂ) (((L g).continuous.tendsto _).comp hf)
  rw [cf]
  apply tendsto_nhds_unique lim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with s hsn
  have hn := hsn (Finset.mem_singleton_self n)
  simp only [Function.comp_apply, map_sum, sum_inner, inner_sum]
  symm
  rw [Finset.sum_eq_single_of_mem n hn]
  · rw [Finset.sum_eq_single_of_mem n hn]
    · simp only [T, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← cf, cf_R]
      ring
    · intro i _ hne
      simp only [T, map_smul, inner_smul_left, inner_smul_right, ← cf, hr n i (Ne.symm hne) g hg, mul_zero]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i _
    simp only [T, map_smul, inner_smul_left, inner_smul_right, ← cf]
    rcases eq_or_ne i j with rfl | hne
    · rw [cf_R, hdiag _ hj, mul_zero, mul_zero]
    · rw [hr j i (Ne.symm hne) g hg, mul_zero, mul_zero]


def Flat (U : Set G) : Prop :=
  ∀ t : Finset G, (∀ g ∈ t, g ∈ U) →
    ∃ v w : H G, FinVec v ∧ FinVec w ∧ ‖v‖ ≤ 100 ∧ ‖w‖ ≤ 100 ∧
      (∀ g ∈ t, coefficient v w g = 1) ∧ ∀ g, g ∉ U → coefficient v w g = 0

structure Chart (S U : Set G) (A B : ℕ → Block G) : Prop where
  inside : ∀ n i, i ∈ (A n).s → ∀ j, j ∈ (B n).s → ∀ h ∈ U,
    (A n).g i * h * (B n).g j ∈ S
  unique : ∀ n i, i ∈ (A n).s → ∀ j, j ∈ (B n).s → ∀ h ∈ U,
    ∀ i', i' ∈ (A n).s → ∀ j', j' ∈ (B n).s →
      ((A n).g i')⁻¹ * ((A n).g i * h * (B n).g j) * ((B n).g j')⁻¹ ∈ U → i' = i ∧ j' = j
  separate : ∀ n i, i ∈ (A n).s → ∀ j, j ∈ (B n).s → ∀ h ∈ U,
    ∀ m, m ≠ n → ∀ i', i' ∈ (A m).s → ∀ j', j' ∈ (B m).s →
      ((A m).g i')⁻¹ * ((A n).g i * h * (B n).g j) * ((B m).g j')⁻¹ ∉ U

def speed (n : ℕ) : ℝ := (2^n : ℝ)^3

def Close (D E : ℕ → Block G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n (v : H G),
    ‖(D n).prob.act v - (E n).prob.act v‖ ≤ C / speed n * ‖v‖

-- A single coefficient reads the signed weights on both sides of the middle
-- subgroup. Uniqueness gives the correct pair of indices and separation the scale.
lemma Chart.read {S U : Set G} {A B : ℕ → Block G} (J : Chart S U A B)
    (hs : Thin S) (hu : Flat U)
    (C : ℝ) (hc : 0 < C) (ha : ∀ n, (A n).Good C) (hb : ∀ n, (B n).Good C)
    (t : ℕ → Finset G) (ht : ∀ n g, g ∈ t n → g ∈ U) :
    ∃ V W : H G, ∀ n i, i ∈ (A n).s → ∀ j, j ∈ (B n).s → ∀ h ∈ t n,
      coefficient V W ((A n).g i * h * (B n).g j) =
        (weight n : ℂ)^2 * (A n).w i * (B n).w j := by
  choose v w hv hw hnv hnw hon hoff using fun n => hu (t n) (ht n)
  obtain ⟨V,W,hVW⟩ := pack hs (fun n => (B n).rev.act (v n)) (fun n => (A n).act (w n))
    (fun n => (hv n).act _) (fun n => (hw n).act _) (C * 100)
    (fun n => ((hb n).rev _).trans (mul_le_mul_of_nonneg_left (hnv n) hc.le))
    (fun n => (ha n _).trans (mul_le_mul_of_nonneg_left (hnw n) hc.le))
  refine ⟨V, W, fun n i hi j hj h hh => ?_⟩
  have hh' := ht n h hh
  rw [hVW _ (J.inside n i hi j hj h hh') n]
  · rw [Block.cf_sandwich, Finset.sum_eq_single_of_mem i hi]
    · rw [Finset.sum_eq_single_of_mem j hj]
      · rw [mul_assoc ((A n).g i) h]
        simp only [inv_mul_cancel_left, mul_inv_cancel, hon n h hh, mul_one, mul_assoc]
      · intro j' hj' hne
        rw [hoff n _ (fun e => hne (J.unique n i hi j hj h hh' i hi j' hj' e).2), mul_zero]
    · intro i' hi' hne
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [hoff n _ (fun e => hne (J.unique n i hi j hj h hh' i' hi' j' hj' e).1), mul_zero]
  · intro m hmn
    rw [Block.cf_sandwich]
    apply Finset.sum_eq_zero
    intro i' hi'
    apply Finset.sum_eq_zero
    intro j' hj'
    rw [hoff m _ (J.separate n i hi j hj h hh' m hmn i' hi' j' hj'), mul_zero]

-- Apply the signed operators once more to square the outer weights. The middle
-- decay of 2^(-3n) pays for the factor 4^(-n) in the packed coefficient.
lemma Chart.compare {S U : Set G} {A B : ℕ → Block G} (J : Chart S U A B)
    (hs : Thin S) (hu : Flat U)
    (C : ℝ) (hc : 0 < C) (ha : ∀ n, (A n).Good C) (hb : ∀ n, (B n).Good C)
    {D E : ℕ → Block G} (hd : ∀ n, (D n).At (· ∈ U)) (he : ∀ n, (E n).At (· ∈ U))
    (hde : Close D E) :
    Near (fun n => (A n * D n * B n).eval) (fun n => (A n * E n * B n).eval) := by
  classical
  let t := fun n => (D n).s.image (D n).g ∪ (E n).s.image (E n).g
  have ht (n) (g) (h : g ∈ t n) : g ∈ U := by
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact hd n i hi
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact he n i hi
  obtain ⟨V,W,hVW⟩ := J.read hs hu C hc ha hb t ht
  obtain ⟨F,hF,hclose⟩ := hde
  intro δ hdlt
  refine ⟨{(V,W)}, δ / (C^2*F), by positivity, fun f hf n => ?_⟩
  obtain ⟨v,w,hvw,hw⟩ := hf (V,W) (Finset.mem_singleton_self _)
  have hd' := Block.insert_signs (A n) (B n) (D n) (coefficient V W) f ((weight n : ℂ)^2)
    v w (fun i hi j hj k hk => hVW n i hi j hj _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (D n).g hk))) hvw
  have he' := Block.insert_signs (A n) (B n) (E n) (coefficient V W) f ((weight n : ℂ)^2)
    v w (fun i hi j hj k hk => hVW n i hi j hj _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (E n).g hk))) hvw
  have hwgt : 0 < weight n := by unfold weight; positivity
  have hsv : 0 < speed n := by unfold speed; positivity
  apply le_of_mul_le_mul_left _ (show 0 < weight n ^ 2 by positivity)
  rw [show weight n ^ 2 = ‖(weight n : ℂ)^2‖ by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hwgt.le], ← norm_mul, mul_sub,
    hd', he', ← inner_sub_right]
  calc
    _ ≤ C * ‖w‖ * (F / speed n * (C * ‖v‖)) := by
      apply (norm_inner_le_norm _ _).trans
      exact mul_le_mul ((ha n).rev w) ((hclose n _).trans
        (mul_le_mul_of_nonneg_left (hb n v) (by positivity))) (norm_nonneg _) (by positivity)
    _ = (‖v‖ * ‖w‖) * (C^2 * F) / speed n := by ring
    _ ≤ δ / speed n := div_le_div_of_nonneg_right
      ((lt_div_iff₀ (by positivity : 0 < C^2 * F)).mp hw).le hsv.le
    _ = _ := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hwgt.le]
      unfold speed weight
      rw [div_pow, one_pow]
      ring


def poly (N : ℕ) (a : ℕ → ℝ) (x : G) (v : H G) :=
  ∑ i ∈ Finset.range N, (a i : ℂ) • L (x^i) v

def splice (N : ℕ) (a b : ℕ → ℝ) (i : ℕ) :=
  (Real.sqrt 2)⁻¹ * (if i < N then a i else b (i - N))

lemma poly_splice (N : ℕ) (a b : ℕ → ℝ) (x : G) (v : H G) :
    poly (N+N) (splice N a b) x v =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (poly N a x v + L (x^N) (poly N b x v)) := by
  unfold poly
  rw [Finset.sum_range_add, map_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [splice, if_pos (Finset.mem_range.mp hi), Complex.ofReal_mul,
      Complex.ofReal_inv, mul_smul]
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [splice, if_neg (Nat.not_lt.mpr (Nat.le_add_right N i)),
      Nat.add_sub_cancel_left, Complex.ofReal_mul, Complex.ofReal_inv, mul_smul,
      pow_add, L_mul, map_smul]

lemma splice_sq {N : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ i, a i ^ 2 = (N : ℝ)⁻¹) (hb : ∀ i, b i ^ 2 = (N : ℝ)⁻¹)
    (i : ℕ) : splice N a b i ^ 2 = ((N+N : ℕ) : ℝ)⁻¹ := by
  unfold splice
  rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Nat.cast_add, ← two_mul, mul_inv]
  split <;> simp only [ha, hb]

-- Normalized Rudin–Shapiro recursion for powers of an arbitrary isometry.
lemma signs_pair (n : ℕ) : ∃ a b : ℕ → ℝ,
    (∀ i, a i ^ 2 = ((2^n : ℕ) : ℝ)⁻¹) ∧ (∀ i, b i ^ 2 = ((2^n : ℕ) : ℝ)⁻¹) ∧
    ∀ (x : G) (v : H G), ‖poly (2^n) a x v‖^2 + ‖poly (2^n) b x v‖^2 = 2 * ‖v‖^2 := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun _ => 1, by simp, by simp, fun x v => ?_⟩
    simp [poly, L_one, two_mul]
  | succ n ih =>
    obtain ⟨a,b,ha,hb,hab⟩ := ih
    rw [pow_succ, mul_two]
    refine ⟨splice (2^n) a b, splice (2^n) a (-b), splice_sq ha hb,
      splice_sq ha (by simp [hb]), fun x v => ?_⟩
    have hneg : poly (2^n) (-b) x v = -poly (2^n) b x v := by
      simp [poly, Finset.sum_neg_distrib]
    rw [poly_splice, poly_splice, hneg, map_neg, ← sub_eq_add_neg, norm_smul,
      norm_smul, mul_pow, mul_pow, ← mul_add, parallelogram_law_with_norm ℂ,
      LinearIsometry.norm_map, hab, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
    ring

lemma signs (G : Type) [Group G] (n : ℕ) : ∃ a : ℕ → ℝ,
    (∀ i, a i ^ 2 = ((2^n : ℕ) : ℝ)⁻¹) ∧
    ∀ (x : G) (v : H G), ‖poly (2^n) a x v‖ ≤ 2 * ‖v‖ := by
  obtain ⟨a,b,h,_,k⟩ := signs_pair (G := G) n
  refine ⟨a,h,fun x v => ?_⟩
  nlinarith [k x v, sq_nonneg ‖poly (2^n) b x v‖, norm_nonneg v]

abbrev root (x : G) (n : ℕ) : Block G where
  I := ℕ
  s := Finset.range (2^n)
  g i := x^(2^n+i)
  w := (signs G n).choose

lemma root_good (x : G) (n : ℕ) : (root x n).Good 2 := by
  intro v
  have h := (signs G n).choose_spec.2 x v
  rw [← (L (x^(2^n))).norm_map (poly _ _ x v)] at h
  simpa only [root, Block.act, poly, map_sum, map_smul, pow_add, L_mul] using h

def mean {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ) (f : ℕ → E) : E :=
  (N : ℂ)⁻¹ • ∑ i ∈ Finset.range N, f i

lemma root_eval (x : G) (n : ℕ) (f : G → ℂ) :
    (root x n).eval f = mean (2^n) (fun i => f (x^(2^n+i))) := by
  simp only [Block.eval, root, ← Complex.ofReal_pow, (signs G n).choose_spec.1, mean,
    Complex.ofReal_inv, Complex.ofReal_natCast, smul_eq_mul, Finset.mul_sum]

def av (x : G) (N : ℕ) (v : H G) : H G := mean N (fun i => L (x^(N+i)) v)

lemma root_av (x : G) (n : ℕ) (v : H G) :
    (root x n).prob.act v = av x (2^n) v := by
  simp only [Block.act, Block.prob, root, (signs G n).choose_spec.1, mean, av,
    Complex.ofReal_inv, Complex.ofReal_natCast, Finset.smul_sum]

section Means
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma mean_const {N : ℕ} (hN : 0 < N) (v : E) : mean N (fun _ => v) = v := by
  simp only [mean, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hN.ne'), one_smul]

lemma mean_sub (N : ℕ) (f g : ℕ → E) :
    mean N f - mean N g = mean N (fun i => f i - g i) := by
  simp only [mean, Finset.sum_sub_distrib, smul_sub]

lemma mean_congr {N : ℕ} {f g : ℕ → E} (h : ∀ i, i < N → f i = g i) :
    mean N f = mean N g := by
  unfold mean
  rw [Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))]

omit [NormedSpace ℂ E] in
lemma normSum {N : ℕ} {f : ℕ → E} {C : ℝ} (h : ∀ i, i < N → ‖f i‖ ≤ C) :
    ‖∑ i ∈ Finset.range N, f i‖ ≤ (N : ℝ) * C := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range N) (fun i hi => h i (Finset.mem_range.mp hi))

lemma normMean {N : ℕ} {f : ℕ → E} {C : ℝ} (hN : 0 < N)
    (h : ∀ i, i < N → ‖f i‖ ≤ C) : ‖mean N f‖ ≤ C := by
  rw [mean, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  exact normSum h

lemma mean_fubini (m n : ℕ) (f : ℕ → ℕ → E) :
    mean m (fun i => mean n (f i)) = mean n (fun j => mean m (fun i => f i j)) := by
  simp only [mean, ← Finset.smul_sum]
  rw [Finset.sum_comm, smul_comm]

end Means

omit [Group G] in
lemma mean_inner_left (n : ℕ) (v : ℕ → H G) (w : H G) :
    ⟪mean n v,w⟫_ℂ = mean n (fun i => ⟪v i,w⟫_ℂ) := by
  simp [mean, smul_eq_mul, mul_comm]

omit [Group G] in
lemma mean_inner_right (n : ℕ) (v : H G) (w : ℕ → H G) :
    ⟪v,mean n w⟫_ℂ = mean n (fun i => ⟪v,w i⟫_ℂ) := by
  simp [mean, smul_eq_mul]

lemma L_mean (g : G) (n : ℕ) (v : ℕ → H G) :
    L g (mean n v) = mean n (fun i => L g (v i)) := by simp only [mean, map_sum, map_smul]

lemma normAv (x : G) {N : ℕ} (hN : 0 < N) (v : H G) : ‖av x N v‖ ≤ ‖v‖ :=
  normMean hN fun _ _ => (L _).norm_map _ |>.le

lemma av_sub (x : G) (N : ℕ) (u v : H G) :
    av x N (u-v) = av x N u - av x N v := by
  simp only [av, mean_sub, map_sub]

lemma av_mean (x : G) (N m : ℕ) (f : ℕ → H G) :
    av x N (mean m f) = mean m (fun i => av x N (f i)) := by
  simp only [av, L_mean]
  exact mean_fubini N m (fun i j => L (x^(N+i)) (f j))


lemma av_shift (x : G) {N : ℕ} (hN : 0 < N) (k : ℕ) (v : H G) :
    ‖L (x^k) (av x N v) - av x N v‖ ≤ 2 * k / (N : ℝ) * ‖v‖ := by
  let f := fun i : ℕ => L (x^(N+i)) v
  have he : L (x^k) (av x N v) = mean N (fun i => f (k+i)) := by
    rw [av, L_mean]
    apply mean_congr
    intro i _
    unfold f
    rw [← L_mul, ← pow_add, show k+(N+i) = N+(k+i) by omega]
  rw [he]
  change ‖mean N (fun i => f (k+i)) - mean N f‖ ≤ _
  unfold mean
  have hs : (∑ i ∈ Finset.range N, f (k+i)) - ∑ i ∈ Finset.range N, f i =
      (∑ i ∈ Finset.range k, f (N+i)) - ∑ i ∈ Finset.range k, f i := by
    have h := Finset.sum_range_add f k N
    rw [add_comm k N, Finset.sum_range_add] at h
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using h.symm)
  rw [← smul_sub, hs, norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (normSum (C := ‖v‖) (fun i _ => (L _).norm_map v |>.le))
    (normSum (C := ‖v‖) (fun i _ => (L _).norm_map v |>.le)))) (by positivity)).trans_eq ?_
  ring

lemma av_comm {x g : G} (h : Commute x g) (N : ℕ) (v : H G) :
    L g (av x N v) = av x N (L g v) := by
  rw [av, av, L_mean]
  apply mean_congr
  intro i _
  rw [← L_mul, ← L_mul, (h.pow_left _).eq]

lemma av_shift_right (x : G) {N : ℕ} (hN : 0 < N) (k : ℕ) (v : H G) :
    ‖av x N (L (x^k) v) - av x N v‖ ≤ 2 * k / (N : ℝ) * ‖v‖ := by
  rw [← av_comm ((Commute.refl x).pow_right k)]
  exact av_shift _ hN k _

lemma av_move (x : G) (N : ℕ) (v w : H G) :
    ⟪v, av x N w⟫_ℂ = ⟪av x⁻¹ N v, w⟫_ℂ := by
  simp only [av, mean_inner_right, mean_inner_left, inv_pow]
  exact mean_congr (fun i _ => move _ _ _)

lemma av_commute {x y : G} (h : Commute x y) (N M : ℕ) (v : H G) :
    av x N (av y M v) = av y M (av x N v) := by
  unfold av
  simp only [L_mean]
  rw [mean_fubini]
  apply mean_congr
  intro j _
  apply mean_congr
  intro i _
  rw [← L_mul, ← L_mul, ((h.pow_left _).pow_right _).eq]

structure Triple (x z y : G) : Prop where
  zx : Commute z x
  zy : Commute z y
  twist : ∀ k j : ℕ, x^k*y^j = y^j*x^k*z^(k*j) ∨ y^j*x^k = x^k*y^j*z^(k*j)

lemma Triple.flip {x z y : G} (h : Triple x z y) : Triple y⁻¹ z⁻¹ x⁻¹ := by
  refine ⟨h.zy.inv_left.inv_right, h.zx.inv_left.inv_right, fun k j => ?_⟩
  have hz : Commute (z^(j*k))⁻¹ (y^k)⁻¹ :=
    ((h.zy.pow_left _).pow_right _).inv_left.inv_right
  have hx : Commute (z^(j*k))⁻¹ (x^j)⁻¹ :=
    ((h.zx.pow_left _).pow_right _).inv_left.inv_right
  simp only [inv_pow, Nat.mul_comm k j]
  rcases h.twist j k with hj | hj
  · left
    have h' := congrArg Inv.inv hj
    simp only [mul_inv_rev] at h'
    rw [h', (hx.mul_right hz).eq]
  · right
    have h' := congrArg Inv.inv hj
    simp only [mul_inv_rev] at h'
    rw [h', (hz.mul_right hx).eq]

lemma Triple.slide {x z y : G} (h : Triple x z y) (k j : ℕ) :
    ∃ b : G, (b = y^j ∨ b = (y^j)⁻¹) ∧ x^k*b = b*(x^k*z^(k*j)) := by
  rcases h.twist k j with e | e
  · exact ⟨y^j, Or.inl rfl, e.trans (mul_assoc ..)⟩
  · refine ⟨(y^j)⁻¹, Or.inr rfl, ?_⟩
    apply mul_left_cancel (a := y^j)
    rw [mul_inv_cancel_left, ← mul_assoc, e, mul_assoc (x^k),
      ((h.zy.pow_left (k*j)).pow_right j).eq.symm]
    group

lemma norm_shift_inv (x : G) (v : H G) :
    ‖L x⁻¹ v - v‖ = ‖L x v - v‖ := by
  rw [← (L x).norm_map (L x⁻¹ v - v), map_sub, ← L_mul, mul_inv_cancel, L_one, norm_sub_rev]

lemma perturb (u v : H G) (a b : G) :
    ‖⟪L b u, L a (L b v)⟫_ℂ - ⟪u, L a v⟫_ℂ‖ ≤
      ‖L b u - u‖ * ‖v‖ + ‖u‖ * ‖L b v - v‖ := by
  have he : ⟪L b u, L a (L b v)⟫_ℂ - ⟪u, L a v⟫_ℂ =
      ⟪L b u-u, L a (L b v)⟫_ℂ + ⟪u,L a (L b v-v)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  simpa only [LinearIsometry.norm_map] using add_le_add
    (norm_inner_le_norm (L b u-u) (L a (L b v)) (𝕜 := ℂ))
    (norm_inner_le_norm u (L a (L b v-v)) (𝕜 := ℂ))

-- Write d = k*j + r. A horizontal translation by j accounts for k*j through
-- the commutator. Absorb the remainder r into the central average on the left.
lemma correlation {x z y : G} (h : Triple x z y) {S D : ℕ} (hS : 0 < S) (hD : 0 < D)
    (w : H G) {k : ℕ} (hk : 0 < k) (d : ℕ) :
    let v := av y S w
    let u := av z D v
    ‖⟪u, L (x^k) (L (z^d) v)⟫_ℂ - ⟪u,L (x^k) v⟫_ℂ‖ ≤
      (2 * k / (D : ℝ) + 4 * (d / k : ℕ) / (S : ℝ)) * ‖w‖^2 := by
  intro v u
  let j := d / k
  obtain ⟨b,hb,he⟩ := h.slide k j
  have nv : ‖v‖ ≤ ‖w‖ := normAv _ hS _
  have nu : ‖u‖ ≤ ‖w‖ := (normAv _ hD v).trans nv
  have mv : ‖L b v - v‖ ≤ 2 * (j : ℝ) / S * ‖w‖ := by
    rcases hb with rfl | rfl
    · exact av_shift y hS j w
    · rw [norm_shift_inv]
      exact av_shift y hS j w
  have zb : Commute z b := hb.elim (fun e => e.symm ▸ h.zy.pow_right j)
    (fun e => e.symm ▸ (h.zy.pow_right j).inv_right)
  have mu : ‖L b u-u‖ ≤ 2 * (j : ℝ) / S * ‖w‖ := by
    unfold u
    rw [av_comm zb, ← av_sub]
    exact (normAv z hD _).trans mv
  have ha : ‖⟪u,L (x^k) (L (z^(k*j)) v)⟫_ℂ - ⟪u,L (x^k) v⟫_ℂ‖ ≤
      (4 * (j : ℝ) / S) * ‖w‖^2 := by
    rw [← L_mul, ← (L b).inner_map_map u (L _ v), ← L_mul b, ← he, L_mul]
    apply (perturb _ _ _ _).trans
    refine (add_le_add (mul_le_mul mu nv (norm_nonneg _) (by positivity))
      (mul_le_mul nu mv (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
    ring
  have hc : ‖⟪u,L (x^k) (L (z^d) v)⟫_ℂ - ⟪u,L (x^k) (L (z^(k*j)) v)⟫_ℂ‖ ≤
      (2 * (k : ℝ) / D) * ‖w‖^2 := by
    let r := d % k
    have er : d = r + k*j := (Nat.mod_add_div d k).symm
    have em : L (x^k) (L (z^d) v) = L (z^r) (L (x^k) (L (z^(k*j)) v)) := by
      rw [← L_mul, ← L_mul, ← L_mul, ((h.zx.pow_left r).pow_right k).eq,
        mul_assoc, ← pow_add, ← er]
    rw [em, move (z^r), ← inner_sub_left]
    apply (norm_inner_le_norm _ _).trans
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map, norm_shift_inv]
    have hr : (r : ℝ) ≤ k := by exact_mod_cast (Nat.mod_lt d hk).le
    have hu := (av_shift z hD r v).trans
      (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) nv (norm_nonneg _) (by positivity))
    exact (mul_le_mul hu nv (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪u,L (x^k) (L (z^(k*j)) v)⟫_ℂ _).trans ?_
  exact (add_le_add hc ha).trans_eq (by rw [add_mul])


def slack (B : ℝ) := 2 + 8*B

lemma cost {D S k d M : ℕ} {B : ℝ} (hM : 0 < M) (hS : 0 < S)
    (hD : M^3 ≤ D) (hk : M ≤ k) (hk' : k ≤ M^2) (hd : (d : ℝ) ≤ 2*B*S) :
    2 * (k : ℝ) / D + 4 * (d / k : ℕ) / (S : ℝ) ≤ slack B / M := by
  have dd : (M : ℝ)^3 ≤ D := by exact_mod_cast hD
  have hD' : 0 < (D : ℝ) := lt_of_lt_of_le (by positivity) dd
  have hh : (k : ℝ) ≤ M^2 := by exact_mod_cast hk'
  have hs : ((d / k : ℕ) : ℝ) * M ≤ d := by
    exact_mod_cast (Nat.mul_le_mul_left (d/k) hk).trans (Nat.div_mul_le_self d k)
  rw [slack, add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ hD' (by positivity)]
    calc
      _ ≤ 2 * (M : ℝ)^2 * M := by gcongr
      _ = 2 * (M : ℝ)^3 := by ring
      _ ≤ _ := by gcongr
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hs.trans hd]

lemma corr_mean {x z y : G} (h : Triple x z y) {M S D E k : ℕ} {B : ℝ}
    (hM : 0 < M) (hS : 0 < S) (hD : M^3 ≤ D) (hE : 0 < E)
    (hk : M ≤ k) (hk' : k ≤ M^2) (he : (E : ℝ) ≤ B*S) (w : H G) :
    let v := av y S w
    let u := av z D v
    ‖⟪u,L (x^k) (av z E v)⟫_ℂ - ⟪u,L (x^k) v⟫_ℂ‖ ≤ slack B / M * ‖w‖^2 := by
  intro v u
  rw [show av z E v = mean E (fun i => L (z^(E+i)) v) from rfl, L_mean, mean_inner_right, ← mean_const hE ⟪u, L (x^k) v⟫_ℂ, mean_sub]
  apply normMean hE
  intro i hi
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hi' : ((E+i : ℕ) : ℝ) ≤ 2 * B * S := by
    have hi'' : (i : ℝ) < E := by exact_mod_cast hi
    push_cast
    linarith
  exact (correlation h hS hD' w (hM.trans_le hk) (E+i)).trans
    (mul_le_mul_of_nonneg_right (cost hM hS hD hk hk' hi') (sq_nonneg _))

lemma four_corners {a b c d p q : ℂ} {K : ℝ}
    (ha : ‖a-p‖ ≤ K) (hb : ‖b-p‖ ≤ K) (hc : ‖c-q‖ ≤ K) (hd : ‖d-q‖ ≤ K) :
    ‖(a-b)-(c-d)‖ ≤ 4*K := by
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub a p b).trans (add_le_add ha
    (show ‖p-b‖ ≤ K by rw [norm_sub_rev]; exact hb))
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub c q d).trans (add_le_add hc
    (show ‖q-d‖ ≤ K by rw [norm_sub_rev]; exact hd))
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma corr_diff {x z y : G} (h : Triple x z y) {M S D E k : ℕ} {B : ℝ}
    (hM : 0 < M) (hS : 0 < S) (hD : M^3 ≤ D) (hE : M^3 ≤ E)
    (hk : M ≤ k) (hk' : k ≤ M^2) (hd : (D : ℝ) ≤ B*S) (he : (E : ℝ) ≤ B*S)
    (w : H G) :
    let v := av y S w
    let u := av z D v - av z E v
    ‖⟪u,L (x^k) u⟫_ℂ‖ ≤ 4 * (slack B / M * ‖w‖^2) := by
  intro v u
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hE' : 0 < E := lt_of_lt_of_le (by positivity) hE
  unfold u
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  exact four_corners (corr_mean h hM hS hD hD' hk hk' hd w)
    (corr_mean h hM hS hD hE' hk hk' he w)
    (corr_mean h hM hS hE hD' hk hk' hd w)
    (corr_mean h hM hS hE hE' hk hk' he w)

def orbit (x : G) (M : ℕ) (u : H G) (i : ℕ) := L (x^(M*i)) u

lemma orbit_bound (x : G) {M : ℕ} (u : H G) {c : ℝ}
    (ho : ∀ k : ℕ, M ≤ k → k ≤ M^2 → ‖⟪u,L (x^k) u⟫_ℂ‖ ≤ c)
    {i j : ℕ} (hi : i < M) (hj : j < M) (hij : i ≠ j) :
    ‖⟪orbit x M u i, orbit x M u j⟫_ℂ‖ ≤ c := by
  have aux (a b : ℕ) (hab : a < b) (hb : b < M) :
      ‖⟪orbit x M u a,orbit x M u b⟫_ℂ‖ ≤ c := by
    have he : M*b = M*a + M*(b-a) := by rw [← Nat.left_distrib, Nat.add_sub_of_le hab.le]
    unfold orbit
    rw [he, pow_add, L_mul, LinearIsometry.inner_map_map]
    apply ho
    · simpa only [mul_one] using Nat.mul_le_mul_left M (show 1 ≤ b-a by omega)
    · rw [sq]
      exact Nat.mul_le_mul_left M (by omega)
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h hj
  · rw [norm_inner_symm]
    exact aux j i h hi

omit [Group G] in
lemma almost_orthogonal {M : ℕ} (hM : 0 < M) (v : ℕ → H G) {c d : ℝ}
    (hc : 0 ≤ c) (hdiag : ∀ i, ‖v i‖^2 ≤ d)
    (hoff : ∀ i j, i < M → j < M → i ≠ j → ‖⟪v i,v j⟫_ℂ‖ ≤ c) :
    ‖mean M v‖^2 ≤ d / M + c := by
  have hp : 0 < (M : ℝ) := by positivity
  have hsq : ‖∑ i ∈ Finset.range M, v i‖^2 ≤ (M : ℝ) * (d + M*c) := by
    have hh : ‖⟪∑ i ∈ Finset.range M, v i, ∑ i ∈ Finset.range M, v i⟫_ℂ‖ =
        ‖∑ i ∈ Finset.range M, v i‖^2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [← hh, sum_inner]
    apply normSum
    intro i hi
    rw [inner_sum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range M, ((if j = i then d else 0) + c) := by
        apply Finset.sum_le_sum
        intro j hj
        split
        · next e =>
          subst j
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
          exact (hdiag i).trans (le_add_of_nonneg_right hc)
        · next e =>
          rw [zero_add]
          exact hoff i j hi (Finset.mem_range.mp hj) (Ne.symm e)
      _ = _ := by simp [Finset.sum_add_distrib, hi]
  rw [mean, norm_smul, norm_inv, Complex.norm_natCast, mul_pow]
  refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ((M : ℝ)⁻¹)^2)).trans_eq ?_
  field_simp

lemma smooth_orbit (x : G) {M R : ℕ} (hM : 0 < M) (hR : M^3 ≤ R) (u : H G) :
    ‖av x R u‖ ≤ ‖mean M (orbit x M u)‖ + 2 / (M : ℝ) * ‖u‖ := by
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hdiff : ‖av x R (mean M (orbit x M u)) - av x R u‖ ≤ 2 / (M : ℝ) * ‖u‖ := by
    rw [av_mean, ← mean_const hM (av x R u), mean_sub]
    apply normMean hM
    intro i hi
    apply (av_shift_right x hr (M*i) u).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmi : ((M*i : ℕ) : ℝ) * M ≤ R := by
      exact_mod_cast (show M*i*M ≤ R by
        apply le_trans _ hR
        rw [pow_succ, sq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi.le))
    linarith
  have h := norm_sub_le (av x R (mean M (orbit x M u)))
    (av x R (mean M (orbit x M u)) - av x R u)
  rw [sub_sub_cancel] at h
  exact h.trans (add_le_add (normAv _ hr _) hdiff)

def steps (n : ℕ) : ℕ := 2^(6*n)
def lo (n : ℕ) := 18*n
def hi (n : ℕ) := 54*n
def loss : ℝ := 2^54
def budget : ℝ := Real.sqrt (4 + 4*slack loss) + 4

lemma steps_pos (n : ℕ) : 0 < steps n := by unfold steps; positivity

lemma steps_speed (n : ℕ) : (steps n : ℝ) = speed n ^ 2 := by
  simp only [speed, steps, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  ring_nf

lemma speed_one (n : ℕ) : 1 ≤ speed n := by
  unfold speed
  exact one_le_pow₀ (one_le_pow₀ (by norm_num))

lemma speed_pos (n : ℕ) : 0 < speed n := zero_lt_one.trans_le (speed_one n)

-- Average M almost orthogonal translates spaced by M. The first horizontal
-- average changes little under all these translates since its length is at least M³.
lemma triple_est {x z y : G} (h : Triple x z y) (n : ℕ) {R D E S : ℕ}
    (hR : steps n ^ 3 ≤ R) (hD : steps n ^ 3 ≤ D) (hE : steps n ^ 3 ≤ E)
    (hS : 0 < S) (hd : (D : ℝ) ≤ loss*S) (he : (E : ℝ) ≤ loss*S) (w : H G) :
    ‖av x R (av z D (av y S w)) - av x R (av z E (av y S w))‖ ≤
      budget / speed n * ‖w‖ := by
  let M := steps n
  have hM : 0 < M := steps_pos n
  have hD' : 0 < D := lt_of_lt_of_le (pow_pos hM _) hD
  have hE' : 0 < E := lt_of_lt_of_le (pow_pos hM _) hE
  let v := av y S w
  let u := av z D v - av z E v
  have hu : ‖u‖ ≤ 2*‖w‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((normAv _ hD' v).trans (normAv _ hS _))
      ((normAv _ hE' v).trans (normAv _ hS _)))
  have hc : 0 < slack loss := by unfold slack loss; positivity
  have mv : ‖mean M (orbit x M u)‖^2 ≤ (4 + 4*slack loss) / (M : ℝ) * ‖w‖^2 := by
    have he' : ∀ i, ‖orbit x M u i‖^2 ≤ (2*‖w‖)^2 := by
      intro i
      rw [orbit, LinearIsometry.norm_map]
      gcongr
    have ho (i j : ℕ) := orbit_bound x (M := M) (i := i) (j := j) u (fun k hk hk' =>
      corr_diff h hM hS hD hE hk hk' hd he w)
    apply (almost_orthogonal hM _ (by positivity : 0 ≤ 4 * (slack loss / M * ‖w‖^2)) he'
      (fun i j hi hj hij => ho i j hi hj hij)).trans_eq
    ring
  have hp := speed_pos n
  have mu : ‖mean M (orbit x M u)‖ ≤ Real.sqrt (4 + 4*slack loss) / speed n * ‖w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), ← steps_speed]
    exact mv
  rw [← av_sub]
  apply (smooth_orbit x hM hR u).trans
  refine (add_le_add mu (mul_le_mul_of_nonneg_left hu
    (by positivity : (0 : ℝ) ≤ 2 / M))).trans ?_
  unfold budget
  rw [add_div, add_mul]
  apply add_le_add le_rfl
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hm : speed n ≤ (M : ℝ) := by
    rw [show (M : ℝ) = speed n ^ 2 from steps_speed n, sq]
    exact le_mul_of_one_le_right hp.le (speed_one _)
  calc
    _ = 4 / (M : ℝ) := by ring
    _ ≤ _ := by gcongr

lemma mirror_est {x z y : G} (h : Triple x z y) (n : ℕ) {R D E S : ℕ}
    (hS : steps n ^ 3 ≤ S) (hD : steps n ^ 3 ≤ D) (hE : steps n ^ 3 ≤ E)
    (hR : 0 < R) (hd : (D : ℝ) ≤ loss*R) (he : (E : ℝ) ≤ loss*R) (w : H G) :
    ‖av x R (av z D (av y S w)) - av x R (av z E (av y S w))‖ ≤
      budget / speed n * ‖w‖ := by
  let v := av x R (av z D (av y S w)) - av x R (av z E (av y S w))
  have hb : 0 ≤ budget / speed n := by unfold budget speed; positivity
  change ‖v‖ ≤ _
  by_cases h0 : ‖v‖ = 0
  · rw [h0]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  have hv : ⟪v,v⟫_ℂ = ⟪av y⁻¹ S (av z⁻¹ D (av x⁻¹ R v)) -
      av y⁻¹ S (av z⁻¹ E (av x⁻¹ R v)),w⟫_ℂ := by
    conv_lhs =>
      arg 2
      unfold v
    rw [inner_sub_right, av_move x, av_move z, av_move y,
      av_move x, av_move z, av_move y, ← inner_sub_left]
  calc
    _ = ‖⟪v,v⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), sq]
    _ ≤ _ := by
      rw [hv]
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        (triple_est h.flip n hS hD hE hR hd he v) (norm_nonneg _)).trans_eq (by ring))

abbrev trio (x z y : G) (a d b : ℕ) := root x a * root z d * root y b

lemma trio_act (x z y : G) (a d b : ℕ) (w : H G) :
    (trio x z y a d b).prob.act w = av x (2^a) (av z (2^d) (av y (2^b) w)) := by
  simp only [trio, Block.avg_prod, root_av]

lemma steps_lo {n a : ℕ} (ha : lo n ≤ a) : steps n ^ 3 ≤ 2 ^ a := by
  unfold steps
  rw [← pow_mul, show 6*n*3 = lo n by unfold lo; ring]
  exact Nat.pow_le_pow_right (by decide) ha

lemma hi_loss {d b : ℕ} (hd : d ≤ 54 + b) :
    ((2^d : ℕ) : ℝ) ≤ loss * ((2^b : ℕ) : ℝ) := by
  have h := Nat.pow_le_pow_right (n := 2) (by decide) hd
  rw [pow_add] at h
  unfold loss
  exact_mod_cast h

lemma Triple.close {x z y : G} (h : Triple x z y) {a b d e : ℕ → ℕ}
    (hs : ∀ n, lo n ≤ a n ∧ lo n ≤ b n ∧ lo n ≤ d n ∧ lo n ≤ e n ∧
      ((d n ≤ 54 + b n ∧ e n ≤ 54 + b n) ∨ (d n ≤ 54 + a n ∧ e n ≤ 54 + a n))) :
    Close (fun n => trio x z y (a n) (d n) (b n)) (fun n => trio x z y (a n) (e n) (b n)) := by
  refine ⟨budget, by unfold budget; positivity, fun n w => ?_⟩
  rw [trio_act, trio_act]
  obtain ⟨ha,hb,hd,he,ho⟩ := hs n
  rcases ho with ho | ho
  · exact triple_est h n (steps_lo ha) (steps_lo hd) (steps_lo he) (by positivity)
      (hi_loss ho.1) (hi_loss ho.2) w
  · exact mirror_est h n (steps_lo hb) (steps_lo hd) (steps_lo he) (by positivity)
      (hi_loss ho.1) (hi_loss ho.2) w

lemma Triple.swap_each {x z y : G} (h : Triple x z y) (i j : ℕ) {D : ℕ} (hd : 0 < D)
    (v : H G) :
    ‖L (x^i) (av z D (L (y^j) v)) - L (y^j) (av z D (L (x^i) v))‖ ≤
      2 * ((i*j : ℕ) : ℝ) / D * ‖v‖ := by
  rw [← av_comm (h.zy.pow_right j), ← av_comm (h.zx.pow_right i), ← L_mul, ← L_mul]
  rcases h.twist i j with e | e
  · rw [e, L_mul, ← map_sub, LinearIsometry.norm_map]
    exact av_shift z hd _ v
  · rw [norm_sub_rev, e, L_mul, ← map_sub, LinearIsometry.norm_map]
    exact av_shift z hd _ v

lemma Triple.swap_bound {x z y : G} (h : Triple x z y) {R D S : ℕ}
    (hr : 0 < R) (hd : 0 < D) (hs : 0 < S) (v : H G) :
    ‖av x R (av z D (av y S v)) - av y S (av z D (av x R v))‖ ≤
      8 * R * S / (D : ℝ) * ‖v‖ := by
  have aux (a b : G) (r s : ℕ) : av a r (av z D (av b s v)) =
      mean r (fun i => mean s (fun j => L (a^(r+i)) (av z D (L (b^(s+j)) v)))) := by
    rw [show av b s v = mean s (fun j => L (b^(s+j)) v) from rfl, av_mean z D]
    simp only [av, L_mean]
  rw [aux x y, aux y x, mean_fubini S R, mean_sub]
  apply normMean hr
  intro i hi'
  rw [mean_sub]
  apply normMean hs
  intro j hj'
  refine (h.swap_each (R+i) (S+j) hd v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : R+i ≤ 2*R := by omega
  have h2 : S+j ≤ 2*S := by omega
  have hh := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
  rw [show 2 * (2*R*(2*S)) = 8 * R * S by ring] at hh
  exact_mod_cast hh

lemma Triple.swap {x z y : G} (h : Triple x z y) {a b d : ℕ → ℕ}
    (hs : ∀ n, a n + b n + 3*n ≤ d n) :
    Close (fun n => trio x z y (a n) (d n) (b n)) (fun n => trio y z x (b n) (d n) (a n)) := by
  refine ⟨8, by norm_num, fun n v => ?_⟩
  rw [trio_act, trio_act]
  refine (h.swap_bound (by positivity) (by positivity) (by positivity) v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hp := speed_pos n
  rw [div_le_div_iff₀ (by positivity) hp, speed]
  push_cast
  rw [mul_assoc (8 : ℝ), mul_assoc (8 : ℝ), ← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm n 3]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hs n)) (by norm_num)


def lump (F : Finset G) : H G := ∑ i ∈ F, pt i

open scoped Classical in
omit [Group G] in
lemma pt_val (a x : G) : pt a x = if x = a then (1 : ℂ) else 0 := by
  classical
  simp [pt, Pi.single_apply]

lemma lump_val (F : Finset G) (x : G) [Decidable (x ∈ F)] :
    lump F x = if x ∈ F then 1 else 0 := by
  classical
  simp only [lump, lp.coeFn_sum, Finset.sum_apply, pt_val]
  simp

lemma fin_lump (F : Finset G) (c : ℂ) : FinVec (c • lump F) := by
  classical
  apply F.finite_toSet.subset
  intro x hx
  by_contra hn
  change x ∉ F at hn
  exact hx (by simp [lp.coeFn_smul, lump_val, hn])

lemma norm_lump (F : Finset G) : ‖lump F‖^2 = (F.card : ℝ) := by
  classical
  have h : ⟪lump F, lump F⟫_ℂ = (F.card : ℂ) := by
    change ⟪∑ i ∈ F, pt i,lump F⟫_ℂ = (F.card : ℂ)
    rw [sum_inner]
    calc
      _ = ∑ _i ∈ F, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [pt, lp.inner_single_left, lump_val, hi]
      _ = _ := by simp
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact h

lemma cf_lump (F E : Finset G) (g : G) :
    coefficient (lump F) (lump E) g = ∑ i ∈ F, star (lump E (g*i)) := by
  classical
  rw [cf]
  change ⟪lump E, L g (∑ i ∈ F, pt i)⟫_ℂ = _
  rw [map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : L g (pt i) = pt (g*i) := by
    apply lp.ext
    funext x
    simp only [L_apply, pt_val, inv_mul_eq_iff_eq_mul]
  rw [he]
  simp only [pt, lp.inner_single_right, RCLike.inner_apply, one_mul]
  rfl

lemma flat_of_boxes (U : Set G)
    (boxes : ∀ t : Finset G, (∀ g ∈ t, g ∈ U) →
      ∃ F E : Finset G, 0 < F.card ∧ E.card ≤ 10000 * F.card ∧
        (∀ g ∈ t, ∀ i ∈ F, g*i ∈ E) ∧ (∀ a ∈ E, ∀ b ∈ F, a*b⁻¹ ∈ U)) : Flat U := by
  classical
  intro t ht
  obtain ⟨F, E, hF, hE, hon, hoff⟩ := boxes t ht
  let r := (Real.sqrt (F.card : ℝ))⁻¹
  have hp : 0 < (F.card : ℝ) := by positivity
  have hp' : 0 < r := by unfold r; positivity
  have hr : r^2 * F.card = 1 := by
    unfold r
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have bound (A : Finset G) (ha : A.card ≤ 10000 * F.card) :
      ‖(r : ℂ) • lump A‖ ≤ 100 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hp'.le]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, norm_lump]
    calc
      _ ≤ r^2 * (10000 * F.card : ℝ) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast ha) (sq_nonneg _)
      _ = _ := by linarith
  have coeff (g : G) : coefficient ((r : ℂ) • lump F) ((r : ℂ) • lump E) g =
      (r : ℂ)^2 * ∑ i ∈ F, star (lump E (g*i)) := by
    rw [← cf_lump, cf, cf, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  refine ⟨_,_, fin_lump F r, fin_lump E r, bound F (by omega), bound E hE, ?_, ?_⟩
  · intro g hg
    rw [coeff, Finset.sum_congr rfl (fun i hi => show star (lump E (g*i)) = 1 by
      rw [lump_val, if_pos (hon g hg i hi), star_one])]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hr
  · intro g hg
    rw [coeff, Finset.sum_eq_zero, mul_zero]
    intro i hi
    have hgi : g*i ∉ E := fun e => hg (by simpa using hoff _ e _ hi)
    rw [lump_val, if_neg hgi, star_zero]

def cell (x z y : G) (a b c : ℤ) := x^a * z^b * y^c

def patch (x z y : G) : Set G := {g | ∃ a b c : ℤ, g = cell x z y a b c}

structure Corner (x z y : G) : Prop extends Triple x z y where
  shear : ∀ c d : ℤ, ∃ t : ℤ, |t| ≤ |c| * |d| ∧ y^c * x^d = x^d * z^t * y^c
  uniq : ∀ a b c i j k, cell x z y a b c = cell x z y i j k → a = i ∧ b = j ∧ c = k

lemma Corner.cell_mul {x z y : G} (h : Corner x z y) (a b c d e f : ℤ) :
    ∃ t : ℤ, |t| ≤ |c| * |d| ∧
      cell x z y a b c * cell x z y d e f = cell x z y (a+d) (b+t+e) (c+f) := by
  obtain ⟨t,ht,he⟩ := h.shear c d
  refine ⟨t,ht,?_⟩
  simp only [cell, zpow_add, mul_assoc]
  rw [← mul_assoc (y^c) (x^d), he, mul_assoc, mul_assoc, ← mul_assoc (z^b) (x^d),
    (h.zx.zpow_zpow b d).eq, ← mul_assoc (y^c) (z^e), (h.zy.zpow_zpow e c).eq.symm]
  simp only [mul_assoc]

lemma Corner.mul {x z y : G} (h : Corner x z y) {g f : G}
    (hg : g ∈ patch x z y) (hf : f ∈ patch x z y) : g*f ∈ patch x z y := by
  obtain ⟨a,b,c,rfl⟩ := hg
  obtain ⟨d,e,p,rfl⟩ := hf
  obtain ⟨t,_,he⟩ := h.cell_mul a b c d e p
  exact ⟨_,_,_,he⟩

lemma in_x (x z y : G) (a : ℤ) : x^a ∈ patch x z y := ⟨a,0,0,by simp [cell]⟩
lemma in_z (x z y : G) (a : ℤ) : z^a ∈ patch x z y := ⟨0,a,0,by simp [cell]⟩
lemma in_y (x z y : G) (a : ℤ) : y^a ∈ patch x z y := ⟨0,0,a,by simp [cell]⟩

lemma Corner.inv {x z y : G} (h : Corner x z y) {g : G}
    (hg : g ∈ patch x z y) : g⁻¹ ∈ patch x z y := by
  obtain ⟨a,b,c,rfl⟩ := hg
  simp only [cell, mul_inv_rev, ← zpow_neg]
  exact h.mul (in_y ..) (h.mul (in_z ..) (in_x ..))

lemma trio_mem (x z y : G) (a b c : ℕ) : (trio x z y a b c).At (· ∈ patch x z y) := by
  rintro ⟨⟨i,j⟩,k⟩ _
  change ℕ at i
  change ℕ at j
  change ℕ at k
  exact ⟨↑(2^a+i : ℕ),↑(2^b+j : ℕ),↑(2^c+k : ℕ), by simp only [cell,zpow_natCast]; rfl⟩

lemma Corner.trio_rev {x z y : G} (h : Corner x z y) (a b c : ℕ) :
    (trio y z x a b c).At (· ∈ patch x z y) := by
  rintro i hi
  obtain ⟨u,v,w,he⟩ := trio_mem y z x a b c i hi
  rw [he]
  exact h.mul (h.mul (in_y ..) (in_z ..)) (in_x ..)

-- The central radius is quadratic to accommodate the commutator in cell_mul.
open scoped Classical in
def box (x z y : G) (m : ℤ) : Finset G :=
  ((Finset.Icc (-m) m) ×ˢ (Finset.Icc (-(m^2)) (m^2)) ×ˢ (Finset.Icc (-m) m)).image
    (fun p => cell x z y p.1 p.2.1 p.2.2)

lemma in_box {x z y g : G} {m : ℤ} : g ∈ box x z y m ↔
    ∃ a b c, |a| ≤ m ∧ |b| ≤ m^2 ∧ |c| ≤ m ∧ g = cell x z y a b c := by
  classical
  simp only [box, Finset.mem_image, Prod.exists, Finset.mem_product, Finset.mem_Icc,
    abs_le, and_assoc, eq_comm]

lemma box_card {x z y : G} (h : Corner x z y) (m : ℤ) (hm : 0 ≤ m) :
    ((box x z y m).card : ℤ) = (2*m+1)*((2*m^2+1)*(2*m+1)) := by
  classical
  rw [box, Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul,
      Int.card_Icc_of_le (-m) m (by omega), Int.card_Icc_of_le (-(m^2)) (m^2) (by nlinarith [sq_nonneg m])]
    ring
  · rintro ⟨a,b,c⟩ ⟨i,j,k⟩ he
    obtain ⟨rfl,rfl,rfl⟩ := h.uniq a b c i j k he
    rfl

lemma Corner.flat {x z y : G} (h : Corner x z y) : Flat (patch x z y) := by
  apply flat_of_boxes
  intro t ht
  have ev : ∀ᶠ m in (atTop : Filter ℤ), ∀ g ∈ t, g ∈ box x z y m := by
    refine (eventually_all_finset t).mpr fun g hg => ?_
    obtain ⟨a,b,c,hg'⟩ := ht g hg
    filter_upwards [eventually_ge_atTop |a|, eventually_ge_atTop |b|,
      eventually_ge_atTop |c|, eventually_ge_atTop (1:ℤ)] with m ha hb hc hm
    exact in_box.mpr ⟨a,b,c,ha,by nlinarith,hc,hg'⟩
  obtain ⟨m,ht',hm⟩ := (ev.and (eventually_ge_atTop 1)).exists
  have hm' : 0 ≤ m := by omega
  refine ⟨box x z y m, box x z y (2*m), ?_, ?_, ?_, ?_⟩
  · have hc := box_card h m hm'
    have : (0 : ℤ) < (2*m+1)*((2*m^2+1)*(2*m+1)) := by positivity
    omega
  · have hcard : ((box x z y (2*m)).card : ℤ) ≤ 10000 * (box x z y m).card := by
      rw [box_card h _ (by positivity), box_card h _ hm']
      ring_nf
      gcongr <;> norm_num
    exact_mod_cast hcard
  · intro g hg i hi'
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := in_box.mp (ht' g hg)
    obtain ⟨d,e,f,hd,he,hf,rfl⟩ := in_box.mp hi'
    obtain ⟨r,hr,hr'⟩ := h.cell_mul a b c d e f
    refine in_box.mpr ⟨a+d,b+r+e,c+f,?_,?_,?_,hr'⟩
    · linarith [abs_add_le a d]
    · have hrr : |r| ≤ m^2 := hr.trans (by rw [sq]; exact mul_le_mul hc hd (abs_nonneg _) hm')
      nlinarith [abs_add_le b r, abs_add_le (b+r) e, sq_nonneg m]
    · linarith [abs_add_le c f]
  · intro a ha b hb
    obtain ⟨i,j,k,_,_,_,he⟩ := in_box.mp ha
    obtain ⟨u,v,w,_,_,_,he'⟩ := in_box.mp hb
    exact h.mul ⟨i,j,k,he⟩ (h.inv ⟨u,v,w,he'⟩)

def six (a b c d e f : G) (i j k l p q : ℤ) :=
  a^i * b^j * c^k * d^l * e^p * f^q

-- Uniqueness of all six integer coordinates will give four charts, one for
-- each choice of three consecutive middle factors.
structure Frame (S : Set G) (a b c d e f : G) : Prop where
  inside : ∀ i j k l p q, six a b c d e f i j k l p q ∈ S
  coords : ∀ i j k l p q i' j' k' l' p' q',
    six a b c d e f i j k l p q = six a b c d e f i' j' k' l' p' q' →
      i = i' ∧ j = j' ∧ k = k' ∧ l = l' ∧ p = p' ∧ q = q'

lemma make_chart {S : Set G} {x z y : G} {A B : ℕ → Block G}
    (inS : ∀ n (i : (A n).I) (j : (B n).I) u v w,
      (A n).g i * cell x z y u v w * (B n).g j ∈ S)
    (inj : ∀ n m i, i ∈ (A n).s → ∀ j, j ∈ (B n).s →
      ∀ i', i' ∈ (A m).s → ∀ j', j' ∈ (B m).s → ∀ u v w u' v' w',
      (A n).g i * cell x z y u v w * (B n).g j =
      (A m).g i' * cell x z y u' v' w' * (B m).g j' →
        n = m ∧ HEq i i' ∧ HEq j j') : Chart S (patch x z y) A B := by
  have eqn (a b g : G) (hh : a⁻¹ * g * b⁻¹ ∈ patch x z y) :
      ∃ u v w, g = a * cell x z y u v w * b := by
    obtain ⟨u,v,w,h⟩ := hh
    exact ⟨u,v,w,by rw [← h]; group⟩
  constructor
  · rintro n i _ j _ _ ⟨u,v,w,rfl⟩
    exact inS n i j u v w
  · rintro n i hi' j hj _ ⟨u,v,w,rfl⟩ i' hi'' j' hj' hh
    obtain ⟨u',v',w',he⟩ := eqn _ _ _ hh
    obtain ⟨_,e1,e2⟩ := inj n n i hi' j hj i' hi'' j' hj' u v w u' v' w' he
    exact ⟨(eq_of_heq e1).symm, (eq_of_heq e2).symm⟩
  · rintro n i hi' j hj _ ⟨u,v,w,rfl⟩ m hmn i' hi'' j' hj' hh
    obtain ⟨u',v',w',he⟩ := eqn _ _ _ hh
    exact hmn (inj n m i hi' j hj i' hi'' j' hj' u v w u' v' w' he).1.symm

def pos (r i : ℕ) : ℤ := ↑(2^r + i : ℕ)

lemma pos_pow (a : G) (r i : ℕ) : a^(pos r i) = a^(2^r+i) := by
  unfold pos
  rw [zpow_natCast]

lemma pos_inj {r i j : ℕ} (h : pos r i = pos r j) : i = j := by
  unfold pos at h
  omega

lemma pos_scale {r : ℕ → ℕ} (hr : StrictMono r) {n m i j : ℕ}
    (hi' : i < 2^(r n)) (hj : j < 2^(r m)) (h : pos (r n) i = pos (r m) j) : n = m := by
  have lt (a b i j : ℕ) (hab : a < b) (hi : i < 2^(r a)) : pos (r a) i < pos (r b) j := by
    have hle := Nat.pow_le_pow_right (n := 2) (by decide) (show r a + 1 ≤ r b from hr hab)
    rw [pow_succ] at hle
    unfold pos
    omega
  rcases lt_trichotomy n m with e | e | e
  · exact False.elim ((lt n m i j e hi').ne h)
  · exact e
  · exact False.elim ((lt m n j i e hj).ne h.symm)

lemma Block.Good.weaken {A : Block G} {C D : ℝ} (ha : A.Good C) (h : C ≤ D) : A.Good D :=
  fun v => (ha v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma trio_good (x z y : G) (a b c : ℕ) : (trio x z y a b c).Good 8 :=
  (((root_good x a).mul (root_good z b) (by norm_num)).mul (root_good y c)
    (by norm_num)).weaken (by norm_num)

variable {S : Set G} {a b c d e f : G}

lemma prod_index (A B : Block G) (i : A.I) (j : B.I) :
    (i,j) ∈ (A*B).s ↔ i ∈ A.s ∧ j ∈ B.s := Finset.mem_product

lemma root_index (x : G) (n i : ℕ) : i ∈ (root x n).s ↔ i < 2^n := Finset.mem_range

lemma Frame.chart1 (h : Frame S a b c d e f) (D E F : ℕ → ℕ) (hr : StrictMono D) :
    Chart S (patch a b c) (fun _ => Block.unit G) (fun n => trio d e f (D n) (E n) (F n)) := by
  apply make_chart
  · rintro n ⟨⟩ ⟨⟨i,j⟩,k⟩ u v w
    change (1:G) * cell a b c u v w * (d^(2^(D n)+i) * e^(2^(E n)+j) * f^(2^(F n)+k)) ∈ S
    simpa only [six, cell, pos, zpow_natCast, mul_assoc, one_mul, mul_one] using
      h.inside u v w (pos (D n) i) (pos (E n) j) (pos (F n) k)
  · rintro n m ⟨⟩ hl ⟨⟨i,j⟩,k⟩ ht ⟨⟩ hl' ⟨⟨i',j'⟩,k'⟩ ht' u v w u' v' w' he
    change (1:G) * cell a b c u v w * (d^(2^(D n)+i) * e^(2^(E n)+j) * f^(2^(F n)+k)) =
      (1:G) * cell a b c u' v' w' * (d^(2^(D m)+i') * e^(2^(E m)+j') * f^(2^(F m)+k')) at he
    have hq := h.coords u v w (pos (D n) i) (pos (E n) j) (pos (F n) k)
      u' v' w' (pos (D m) i') (pos (E m) j') (pos (F m) k') (by
        simpa only [six, cell, pos, zpow_natCast, mul_assoc, one_mul, mul_one] using he)
    obtain ⟨_,_,_,hi,hj,hk⟩ := hq
    have ht1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).1).1
    have ht2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp ht').1).1
    have hnm : n = m := pos_scale (n := n) (m := m) (i := i) (j := i') hr ht1 ht2 hi
    subst m
    obtain rfl := pos_inj hi
    obtain rfl := pos_inj hj
    obtain rfl := pos_inj hk
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩

lemma Frame.use1 (h : Frame S a b c d e f) (hs : Thin S) (hc : Corner a b c)
    (D E F : ℕ → ℕ) (hr : StrictMono D) {U V : ℕ → Block G}
    (hu : ∀ n, (U n).At (· ∈ patch a b c)) (hv : ∀ n, (V n).At (· ∈ patch a b c))
    (hc' : Close U V) :
    Near (fun n => (Block.unit G * U n * (trio d e f (D n) (E n) (F n))).eval)
      (fun n => (Block.unit G * V n * (trio d e f (D n) (E n) (F n))).eval) :=
  (h.chart1 D E F hr).compare hs hc.flat 8 (by norm_num)
    (fun _ => Block.unit_good.weaken (by norm_num)) (fun _ => trio_good d e f _ _ _) hu hv hc'

lemma Frame.chart2 (h : Frame S a b c d e f) (A E F : ℕ → ℕ) (hr : StrictMono A) :
    Chart S (patch b c d) (fun n => root a (A n)) (fun n => root e (E n) * root f (F n)) := by
  apply make_chart
  · rintro n i ⟨j,k⟩ u v w
    change (a^(2^(A n)+i)) * cell b c d u v w * (e^(2^(E n)+j) * f^(2^(F n)+k)) ∈ S
    simpa only [six, cell, pos, zpow_natCast, mul_assoc, one_mul, mul_one] using
      h.inside (pos (A n) i) u v w (pos (E n) j) (pos (F n) k)
  · rintro n m i hl ⟨j,k⟩ ht i' hl' ⟨j',k'⟩ ht' u v w u' v' w' he
    change (a^(2^(A n)+i)) * cell b c d u v w * (e^(2^(E n)+j) * f^(2^(F n)+k)) =
      (a^(2^(A m)+i')) * cell b c d u' v' w' * (e^(2^(E m)+j') * f^(2^(F m)+k')) at he
    have hq := h.coords (pos (A n) i) u v w (pos (E n) j) (pos (F n) k)
      (pos (A m) i') u' v' w' (pos (E m) j') (pos (F m) k') (by
        simpa only [six, cell, pos, zpow_natCast, mul_assoc, one_mul, mul_one] using he)
    obtain ⟨hi,_,_,_,hj,hk⟩ := hq
    have hnm : n = m := pos_scale (n := n) (m := m) (i := i) (j := i') hr (Finset.mem_range.mp hl) (Finset.mem_range.mp hl') hi
    subst m
    obtain rfl := pos_inj hi
    obtain rfl := pos_inj hj
    obtain rfl := pos_inj hk
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩

lemma Frame.use2 (h : Frame S a b c d e f) (hs : Thin S) (hc : Corner b c d)
    (A E F : ℕ → ℕ) (hr : StrictMono A) {U V : ℕ → Block G}
    (hu : ∀ n, (U n).At (· ∈ patch b c d)) (hv : ∀ n, (V n).At (· ∈ patch b c d))
    (hc' : Close U V) :
    Near (fun n => (root a (A n) * U n * (root e (E n) * root f (F n))).eval)
      (fun n => (root a (A n) * V n * (root e (E n) * root f (F n))).eval) :=
  (h.chart2 A E F hr).compare hs hc.flat 8 (by norm_num)
    (fun _ => (root_good a _).weaken (by norm_num)) (fun _ => ((root_good e _).mul (root_good f _) (by norm_num)).weaken (by norm_num)) hu hv hc'

lemma Frame.chart3 (h : Frame S a b c d e f) (A B F : ℕ → ℕ) (hr : StrictMono A) :
    Chart S (patch c d e) (fun n => root a (A n) * root b (B n)) (fun n => root f (F n)) := by
  apply make_chart
  · rintro n ⟨i,j⟩ k u v w
    change (a^(2^(A n)+i) * b^(2^(B n)+j)) * cell c d e u v w * (f^(2^(F n)+k)) ∈ S
    simpa only [six, cell, pos, zpow_natCast, mul_assoc, one_mul, mul_one] using
      h.inside (pos (A n) i) (pos (B n) j) u v w (pos (F n) k)
  · rintro n m ⟨i,j⟩ hl k ht ⟨i',j'⟩ hl' k' ht' u v w u' v' w' he
    change (a^(2^(A n)+i) * b^(2^(B n)+j)) * cell c d e u v w * (f^(2^(F n)+k)) =
      (a^(2^(A m)+i') * b^(2^(B m)+j')) * cell c d e u' v' w' * (f^(2^(F m)+k')) at he
    have hq := h.coords (pos (A n) i) (pos (B n) j) u v w (pos (F n) k)
      (pos (A m) i') (pos (B m) j') u' v' w' (pos (F m) k') (by
        simpa only [six, cell, pos, zpow_natCast, mul_assoc, one_mul, mul_one] using he)
    obtain ⟨hi,hj,_,_,_,hk⟩ := hq
    have ht1 := Finset.mem_range.mp (Finset.mem_product.mp hl).1
    have ht2 := Finset.mem_range.mp (Finset.mem_product.mp hl').1
    have hnm : n = m := pos_scale (n := n) (m := m) (i := i) (j := i') hr ht1 ht2 hi
    subst m
    obtain rfl := pos_inj hi
    obtain rfl := pos_inj hj
    obtain rfl := pos_inj hk
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩

lemma Frame.use3 (h : Frame S a b c d e f) (hs : Thin S) (hc : Corner c d e)
    (A B F : ℕ → ℕ) (hr : StrictMono A) {U V : ℕ → Block G}
    (hu : ∀ n, (U n).At (· ∈ patch c d e)) (hv : ∀ n, (V n).At (· ∈ patch c d e))
    (hc' : Close U V) :
    Near (fun n => (root a (A n) * root b (B n) * U n * (root f (F n))).eval)
      (fun n => (root a (A n) * root b (B n) * V n * (root f (F n))).eval) :=
  (h.chart3 A B F hr).compare hs hc.flat 8 (by norm_num)
    (fun _ => ((root_good a _).mul (root_good b _) (by norm_num)).weaken (by norm_num)) (fun _ => (root_good f _).weaken (by norm_num)) hu hv hc'

lemma Frame.chart4 (h : Frame S a b c d e f) (A B C : ℕ → ℕ) (hr : StrictMono A) :
    Chart S (patch d e f) (fun n => trio a b c (A n) (B n) (C n)) (fun _ => Block.unit G) := by
  apply make_chart
  · rintro n ⟨⟨i,j⟩,k⟩ ⟨⟩ u v w
    change (a^(2^(A n)+i) * b^(2^(B n)+j) * c^(2^(C n)+k)) * cell d e f u v w * (1:G) ∈ S
    simpa only [six, cell, pos, zpow_natCast, mul_assoc, one_mul, mul_one] using
      h.inside (pos (A n) i) (pos (B n) j) (pos (C n) k) u v w
  · rintro n m ⟨⟨i,j⟩,k⟩ hl ⟨⟩ ht ⟨⟨i',j'⟩,k'⟩ hl' ⟨⟩ ht' u v w u' v' w' he
    change (a^(2^(A n)+i) * b^(2^(B n)+j) * c^(2^(C n)+k)) * cell d e f u v w * (1:G) =
      (a^(2^(A m)+i') * b^(2^(B m)+j') * c^(2^(C m)+k')) * cell d e f u' v' w' * (1:G) at he
    have hq := h.coords (pos (A n) i) (pos (B n) j) (pos (C n) k) u v w
      (pos (A m) i') (pos (B m) j') (pos (C m) k') u' v' w' (by
        simpa only [six, cell, pos, zpow_natCast, mul_assoc, one_mul, mul_one] using he)
    obtain ⟨hi,hj,hk,_,_,_⟩ := hq
    have ht1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hl).1).1
    have ht2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hl').1).1
    have hnm : n = m := pos_scale (n := n) (m := m) (i := i) (j := i') hr ht1 ht2 hi
    subst m
    obtain rfl := pos_inj hi
    obtain rfl := pos_inj hj
    obtain rfl := pos_inj hk
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩

lemma Frame.use4 (h : Frame S a b c d e f) (hs : Thin S) (hc : Corner d e f)
    (A B C : ℕ → ℕ) (hr : StrictMono A) {U V : ℕ → Block G}
    (hu : ∀ n, (U n).At (· ∈ patch d e f)) (hv : ∀ n, (V n).At (· ∈ patch d e f))
    (hc' : Close U V) :
    Near (fun n => (trio a b c (A n) (B n) (C n) * U n * (Block.unit G)).eval)
      (fun n => (trio a b c (A n) (B n) (C n) * V n * (Block.unit G)).eval) :=
  (h.chart4 A B C hr).compare hs hc.flat 8 (by norm_num)
    (fun _ => trio_good a b c _ _ _) (fun _ => Block.unit_good.weaken (by norm_num)) hu hv hc'


lemma cf_c0 (v w : H G) : Tendsto (coefficient v w) cofinite (𝓝 0) := by
  classical
  let term := fun (u : H G) (i : G) => lp.single (E := fun _ : G => ℂ) 2 i (u i)
  have hv : Tendsto (fun i => ‖v i‖) cofinite (𝓝 0) := by
    have h : Summable (term v) := (lp.hasSum_single (by norm_num) v).summable
    simpa only [term, lp.norm_single (by norm_num : 0 < (2:ENNReal)), norm_zero] using
      h.tendsto_cofinite_zero.norm
  have hp (i : G) : Tendsto (fun g => ⟪term w i,L g v⟫_ℂ) cofinite (𝓝 0) := by
    have hi : Function.Injective (fun g : G => g⁻¹*i) := fun _ _ h =>
      inv_injective (mul_right_cancel h)
    have ht : Tendsto (fun g : G => v (g⁻¹*i)) cofinite (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hv.comp hi.tendsto_cofinite)
    simp only [term, lp.inner_single_left, L_apply]
    simpa using (tendsto_const_nhds (x := w i)).inner (𝕜 := ℂ) ht
  have ht (s : Finset G) : Tendsto (coefficient v (∑ i ∈ s, term w i)) cofinite (𝓝 0) := by
    change Tendsto (fun g => coefficient v (∑ i ∈ s, term w i) g) cofinite (𝓝 0)
    simpa only [cf, sum_inner, Finset.sum_const_zero] using
      (tendsto_finsetSum s (fun i _ => hp i))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hw : HasSum (term w) w := lp.hasSum_single (by norm_num) w
  rw [HasSum] at hw
  have hl : Tendsto (fun s => ‖w - ∑ i ∈ s, term w i‖ * ‖v‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := w)).sub hw).norm.mul_const ‖v‖
  obtain ⟨s,hs⟩ := (hl.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))).exists
  filter_upwards [(ht s).norm.eventually
    (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε/2 by simpa using half_pos he))] with g hg
  rw [dist_zero_right]
  have hb := cf_le v (w - ∑ i ∈ s, term w i) g
  rw [cf, inner_sub_left, ← cf, ← cf, mul_comm] at hb
  exact (norm_le_norm_sub_add _ (coefficient v (∑ i ∈ s, term w i) g)).trans_lt
    (by linarith)

def Mass (A : Block G) := A.eval (fun _ => 1) = 1

lemma root_mass (x : G) (r : ℕ) : Mass (root x r) := by
  rw [Mass, root_eval, mean_const (by positivity)]

lemma Mass.mul {A B : Block G} (ha : Mass A) (hb : Mass B) : Mass (A*B) := by
  unfold Mass at *
  rw [Block.eval_prod]
  simp only [hb, ha]

omit [Group G] in
lemma Mass.near {A : Block G} (ha : Mass A) (u : G → ℂ) {ε : ℝ}
    (h : ∀ i ∈ A.s, ‖u (A.g i)‖ ≤ ε) :
    ‖A.eval (fun g => u g - 1) - (-1)‖ ≤ ε := by
  unfold Mass at ha
  have hm : (∑ i ∈ A.s, A.w i ^ 2) = 1 := by
    simp only [Block.eval, mul_one] at ha
    exact_mod_cast ha
  have he : A.eval (fun g => u g - 1) = A.eval u - 1 := by
    simpa only [Block.eval, mul_sub, Finset.sum_sub_distrib, sub_right_inj] using ha
  rw [he, sub_neg_eq_add, sub_add_cancel, Block.eval]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ A.s, A.w i ^ 2 * ε := by
      apply Finset.sum_le_sum
      intro i hi'
      rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h i hi') (sq_nonneg _)
    _ = ε := by rw [← Finset.sum_mul, hm, one_mul]

def bulk (a b c d e f : G) (n : ℕ) : Block G :=
  trio a b c (lo n) (hi n) (hi n) * trio d e f (hi n) (hi n) (lo n)

lemma bulk_mass (n : ℕ) : Mass (bulk a b c d e f n) :=
  (((root_mass _ _).mul (root_mass _ _)).mul (root_mass _ _)).mul
    (((root_mass _ _).mul (root_mass _ _)).mul (root_mass _ _))

lemma bulk_zero : ∃ g : G, ∀ u, (bulk a b c d e f 0).eval u = u g := by
  refine ⟨a*b*c*(d*e*f), fun u => ?_⟩
  simp only [bulk, trio, Block.eval_prod, root_eval, mean, hi, lo]
  simp [mul_assoc]

lemma Frame.bulk_limit (h : Frame S a b c d e f) (v w : H G) :
    Tendsto (fun n => (bulk a b c d e f n).eval (fun g => coefficient v w g - 1))
      atTop (𝓝 (-1)) := by
  let U := fun n => bulk a b c d e f n
  have avoid (g : G) : ∀ᶠ n in atTop, ∀ i ∈ (U n).s, (U n).g i ≠ g := by
    by_cases hs : ∃ n i, i ∈ (U n).s ∧ (U n).g i = g
    · obtain ⟨m,⟨⟨⟨i,j⟩,k⟩,⟨⟨l,p⟩,q⟩⟩,hm,rfl⟩ := hs
      filter_upwards [eventually_gt_atTop m] with n hn
      rintro ⟨⟨⟨i',j'⟩,k'⟩,⟨⟨l',p'⟩,q'⟩⟩ hi' he
      have hmi := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hm).1).1).1
      have hni := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hi').1).1).1
      have hu := h.coords (pos (lo n) i') (pos (hi n) j') (pos (hi n) k')
        (pos (hi n) l') (pos (hi n) p') (pos (lo n) q')
        (pos (lo m) i) (pos (hi m) j) (pos (hi m) k)
        (pos (hi m) l) (pos (hi m) p) (pos (lo m) q) (by
          simp only [six, pos, zpow_natCast, mul_assoc]
          change a^_ * b^_ * c^_ * (d^_ * e^_ * f^_) =
            a^_ * b^_ * c^_ * (d^_ * e^_ * f^_) at he
          simpa only [mul_assoc] using he)
      exact hn.ne' (pos_scale (r := lo) (by intro r s hrs; unfold lo; omega)
        hni hmi hu.1)
    · exact Eventually.of_forall (fun n i hi e => hs ⟨n,i,hi,e⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hev : ∀ᶠ g in cofinite, ‖coefficient v w g‖ < ε/2 :=
    (cf_c0 v w).norm.eventually (gt_mem_nhds (by simpa using half_pos he))
  have hf : {g | ¬ ‖coefficient v w g‖ < ε/2}.Finite := hev
  filter_upwards [(eventually_all_finite hf).mpr (fun g _ => avoid g)] with n hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt ((bulk_mass n).near _ _) (half_lt_self he)
  intro i hi'
  exact le_of_lt (Classical.byContradiction fun hn' => hn _ hn' i hi' rfl)

lemma eval_all (A B : Block G) :
    (A*B).eval = (fun f => A.eval fun i => B.eval fun j => f (i*j)) :=
  funext (Block.eval_prod A B)

-- Connect one ordering at n to the other ordering at n+r. Change the second
-- and fifth lengths, shorten the third and fourth, reverse each triple, then
-- lengthen the two middle factors. The two choices of r give consecutive scales.
set_option maxHeartbeats 2400000 in
lemma path (hs : Thin S) (p : Frame S a b c d e f) (q : Frame S c b a f e d)
    (h1 : Corner a b c) (h2 : Corner b c d) (h3 : Corner c d e) (h4 : Corner d e f)
    (h5 : Corner f e d) (h6 : Corner b a f) (h7 : Corner a f e)
    (r : ℕ) (hr : r ≤ 1) :
    Near (fun n => (bulk a b c d e f n).eval) (fun n => (bulk c b a f e d (n+r)).eval) := by
  let l := fun n => lo (n+r)
  let t := fun n => hi (n+r)
  have hlo : StrictMono lo := by intro i j h; unfold lo; omega
  have hhi : StrictMono hi := by intro i j h; unfold hi; omega
  have hl : StrictMono l := by intro i j h; unfold l lo; omega
  have step1 := p.use1 hs h1 hi hi lo hhi
    (fun n => trio_mem a b c (lo n) (hi n) (hi n))
    (fun n => trio_mem a b c (lo n) (t n) (hi n))
    (h1.toTriple.close (a := lo) (b := hi) (d := hi) (e := t)
      (by intro n; unfold t lo hi; omega))
  have step2 := p.use4 hs h4 lo t hi hlo
    (fun n => trio_mem d e f (hi n) (hi n) (lo n))
    (fun n => trio_mem d e f (hi n) (t n) (lo n))
    (h4.toTriple.close (a := hi) (b := lo) (d := hi) (e := t)
      (by intro n; unfold t lo hi; omega))
  have step3 := p.use2 hs h2 lo t lo hlo
    (fun n => trio_mem b c d (t n) (hi n) (hi n))
    (fun n => trio_mem b c d (t n) (l n) (hi n))
    (h2.toTriple.close (a := t) (b := hi) (d := hi) (e := l)
      (by intro n; unfold t l lo hi; omega))
  have step4 := p.use3 hs h3 lo t lo hlo
    (fun n => trio_mem c d e (l n) (hi n) (t n))
    (fun n => trio_mem c d e (l n) (l n) (t n))
    (h3.toTriple.close (a := l) (b := t) (d := hi) (e := l)
      (by intro n; unfold t l lo hi; omega))
  have step5 := p.use1 hs h1 l t lo hl
    (fun n => trio_mem a b c (lo n) (t n) (l n))
    (fun n => h1.trio_rev (l n) (t n) (lo n))
    (h1.toTriple.swap (a := lo) (b := l) (d := t) (by intro n; unfold t l lo hi; omega))
  have step6 := (q.use4 hs h5 l t lo hl
    (fun n => trio_mem f e d (lo n) (t n) (l n))
    (fun n => h5.trio_rev (l n) (t n) (lo n))
    (h5.toTriple.swap (a := lo) (b := l) (d := t) (by intro n; unfold t l lo hi; omega))).symm
  have step7 := q.use2 hs h6 l t l hl
    (fun n => trio_mem b a f (t n) (lo n) (lo n))
    (fun n => trio_mem b a f (t n) (t n) (lo n))
    (h6.toTriple.close (a := t) (b := lo) (d := lo) (e := t)
      (by intro n; unfold t lo hi; omega))
  have step8 := q.use3 hs h7 l t l hl
    (fun n => trio_mem a f e (t n) (lo n) (t n))
    (fun n => trio_mem a f e (t n) (t n) (t n))
    (h7.toTriple.close (a := t) (b := t) (d := lo) (e := t)
      (by intro n; unfold t lo hi; omega))
  simp only [bulk, trio, eval_all, Block.eval_unit, one_mul, mul_one, mul_assoc] at step1 step2 step3 step4 step5 step6 step7 step8 ⊢
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans
    (step6.trans (step7.trans step8))))))

lemma comparisons (hs : Thin S) (p : Frame S a b c d e f) (q : Frame S c b a f e d)
    (h1 : Corner a b c) (h2 : Corner b c d) (h3 : Corner c d e) (h4 : Corner d e f)
    (h5 : Corner f e d) (h6 : Corner b a f) (h7 : Corner a f e) :
    ∃ P : ℕ → (G → ℂ) → ℂ,
      Near P (fun n => P (n+1)) ∧
      (∀ ξ η : H G, Tendsto (fun n => P n (fun g => coefficient ξ η g - 1))
        atTop (𝓝 (-1))) ∧ ∃ g, ∀ u, P 0 u = u g := by
  have hp := path hs p q h1 h2 h3 h4 h5 h6 h7
  refine ⟨fun n => (bulk c b a f e d n).eval, ?_, q.bulk_limit, bulk_zero⟩
  exact (hp 0 (by decide)).symm.trans (hp 1 (by decide))


abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
def zone : Set SL3Z := {g | (g : Mat) 2 2 = 1}

-- This is I + t (1,k,k²)ᵀ (k²,k,-2). For fixed a,b the bottom-right entry
-- of the product a * shear * b has nonzero slope in t for all but finitely many k.
def shearMat (k t : ℤ) : Mat :=
  !![1+t*k^2, t*k, -2*t;
    t*k^3, 1+t*k^2, -2*t*k;
    t*k^4, t*k^3, 1-2*t*k^2]

def shearSL (k t : ℤ) : SL3Z :=
  ⟨shearMat k t, by simp [shearMat, Matrix.det_fin_three]; ring⟩

set_option maxHeartbeats 1000000 in
lemma shear_inv (k t : ℤ) : (shearSL k t)⁻¹ = shearSL k (-t) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change shearMat k t * shearMat k (-t) = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearMat, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma shear_val (a b : SL3Z) (k t : ℤ) :
    ((a * shearSL k t * b : SL3Z) : Mat) 2 2 =
      ((a*b : SL3Z) : Mat) 2 2 +
      t * ((a : Mat) 2 0 + (a : Mat) 2 1 * k + (a : Mat) 2 2 * k^2) *
        (-2*(b : Mat) 2 2 + (b : Mat) 1 2 * k + (b : Mat) 0 2 * k^2) := by
  change ((a : Mat) * shearMat k t * (b : Mat)) 2 2 = _
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [shearMat, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

open Polynomial in
lemma quad_ne (a b c : ℤ) (hn : a = 0 → b = 0 → c = 0 → False) :
    ∀ᶠ k : ℤ in cofinite, a + b*k + c*k^2 ≠ 0 := by
  let p : Polynomial ℤ := C a + C b * X + C c * X^2
  have he (k : ℤ) : p.eval k = a + b*k + c*k^2 := by simp [p]
  have hp : p ≠ 0 := by
    intro h
    have hz (k : ℤ) : a + b*k + c*k^2 = 0 := by rw [← he,h,eval_zero]
    have h₀ := hz 0
    have h₁ := hz 1
    have h₂ := hz (-1)
    apply hn <;> linarith
  have hh : ∀ᶠ k : ℤ in cofinite, ¬p.IsRoot k := by
    simpa only [Filter.eventually_cofinite, not_not] using Polynomial.finite_setOfPred_isRoot hp
  filter_upwards [hh] with k hk
  rw [← he]
  exact hk

lemma zone_thin : Thin zone := by
  let l := (cofinite : Filter ℤ).curry (cofinite : Filter ℤ)
  have hl : l.NeBot := by
    rw [Filter.neBot_iff]
    intro h
    have e : ∀ᶠ _ in l, False := by rw [h]; simp
    obtain ⟨_,h'⟩ := (eventually_curry_iff.mp e).exists
    exact h'.exists.choose_spec
  refine ⟨l.map (fun p => shearSL p.1 p.2), inferInstance, fun a b => ?_⟩
  rw [eventually_map, eventually_curry_iff]
  have h₁ : ∀ᶠ k : ℤ in cofinite, (a : Mat) 2 0 + (a : Mat) 2 1*k + (a : Mat) 2 2*k^2 ≠ 0 := by
    apply quad_ne
    intro h0 h1 h2
    have he := congrArg (fun g : SL3Z => (g : Mat) 2 2) (mul_inv_cancel a)
    change ((a : Mat) * ((a⁻¹ : SL3Z) : Mat)) 2 2 = (1 : Mat) 2 2 at he
    rw [Matrix.mul_apply] at he
    simp [Fin.sum_univ_succ, h0, h1, h2] at he
  have h₂ : ∀ᶠ k : ℤ in cofinite, -2*(b : Mat) 2 2 + (b : Mat) 1 2*k + (b : Mat) 0 2*k^2 ≠ 0 := by
    apply quad_ne
    intro h2 h1 h0
    have hh : (b : Mat) 2 2 = 0 := by linarith
    have he := congrArg (fun g : SL3Z => (g : Mat) 2 2) (inv_mul_cancel b)
    change (((b⁻¹ : SL3Z) : Mat) * (b : Mat)) 2 2 = (1 : Mat) 2 2 at he
    rw [Matrix.mul_apply] at he
    simp [Fin.sum_univ_succ, h0, h1, hh] at he
  filter_upwards [h₁, h₂] with k hk hk'
  let A := ((a : Mat) 2 0 + (a : Mat) 2 1*k + (a : Mat) 2 2*k^2)
  let B := (-2*(b : Mat) 2 2 + (b : Mat) 1 2*k + (b : Mat) 0 2*k^2)
  let d := ((a*b : SL3Z) : Mat) 2 2
  have hp : A * B ≠ 0 := mul_ne_zero hk hk'
  filter_upwards [quad_ne (d-1) (A*B) 0 (fun _ h _ => hp h),
    quad_ne (d-1) (-(A*B)) 0 (fun _ h _ => hp (neg_eq_zero.mp h))] with t ht ht'
  change ((a * shearSL k t * b : SL3Z) : Mat) 2 2 ≠ 1 ∧
    ((a * (shearSL k t)⁻¹ * b : SL3Z) : Mat) 2 2 ≠ 1
  rw [shear_inv, shear_val, shear_val]
  change d + t*A*B ≠ 1 ∧ d + -t*A*B ≠ 1
  constructor
  · intro h
    apply ht
    linarith
  · intro h
    apply ht'
    linarith

lemma corner_of_cells {x z y : G} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (ex : ∀ a b c : ℤ, cell x z y a b c = cell y z x c (b+s*a*c) a)
    (inj : ∀ a b c i j k, cell x z y a b c = cell x z y i j k → a = i ∧ b = j ∧ c = k) :
    Corner x z y := by
  have hx : Commute z x := by
    show z*x = x*z
    simpa [cell] using (ex 1 1 0).symm
  have hy : Commute z y := by
    show z*y = y*z
    simpa [cell] using ex 0 1 1
  refine ⟨⟨hx,hy,?_⟩,?_,inj⟩
  · intro k j
    have he : x^k * y^j = y^j * x^k * z^(s*((k*j : ℕ) : ℤ)) := by
      have e := ex k 0 j
      rw [cell, cell, zero_add, mul_assoc (y^_), (hx.zpow_zpow _ _).eq,
        ← mul_assoc (y^_)] at e
      simpa only [zpow_zero, mul_one, zpow_natCast, Nat.cast_mul, mul_assoc] using e
    rcases hs with rfl | rfl
    · left
      simpa only [one_mul, zpow_natCast] using he
    · right
      rw [he, neg_one_mul, zpow_neg, zpow_natCast, inv_mul_cancel_right]
  · intro c d
    refine ⟨-(s*d*c), ?_, ?_⟩
    · rcases hs with rfl | rfl <;> simp [abs_mul, mul_comm]
    · simpa [cell] using (ex d (-(s*d*c)) c).symm

open Matrix.SpecialLinearGroup

def rod {i j : Fin 3} (h : i ≠ j) : SL3Z := transvection h 1

lemma rod_nat {i j : Fin 3} (h : i ≠ j) (n : ℕ) :
    rod h ^ n = transvection h (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, transvection_add, rod]

lemma rod_int {i j : Fin 3} (h : i ≠ j) (n : ℤ) :
    rod h ^ n = transvection h n := by
  cases n with
  | ofNat n => exact (zpow_natCast _ _).trans (rod_nat h n)
  | negSucc n =>
    rw [zpow_negSucc, rod_nat, transvection_inv]
    rfl

def stair (i j k : Fin 3) (a b c : ℤ) : Mat :=
  1 + Matrix.single i j a + Matrix.single i k b + Matrix.single j k c

lemma forward_val {i j k : Fin 3} (u : i ≠ j) (v : i ≠ k) (w : j ≠ k) (a b c : ℤ) :
    ((cell (rod u) (rod v) (rod w) a b c : SL3Z) : Mat) = stair i j k a (b+a*c) c := by
  simp [cell, stair, rod_int, transvection_coe, mul_add, add_mul, Matrix.single_add,
    Ne.symm u, Ne.symm w]
  abel

lemma reverse_val {i j k : Fin 3} (u : i ≠ j) (v : i ≠ k) (w : j ≠ k) (a b c : ℤ) :
    ((cell (rod w) (rod v) (rod u) a b c : SL3Z) : Mat) = stair i j k c b a := by
  simp [cell, stair, rod_int, transvection_coe, mul_add, add_mul, Ne.symm v]
  abel

lemma stair_inj {i j k : Fin 3} (u : i ≠ j) (v : i ≠ k) (w : j ≠ k)
    {a b c a' b' c' : ℤ} (h : stair i j k a b c = stair i j k a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have hx := congrArg (fun m => m i j) h
  have hy := congrArg (fun m => m i k) h
  have hz := congrArg (fun m => m j k) h
  simp [stair, Matrix.single, u, v, w, Ne.symm u, Ne.symm w] at hx hy hz
  exact ⟨hx, hy, hz⟩

lemma forward_corner {i j k : Fin 3} (u : i ≠ j) (v : i ≠ k) (w : j ≠ k) :
    Corner (rod u) (rod v) (rod w) := by
  refine corner_of_cells (s := 1) (Or.inl rfl) ?_ ?_
  · intro a b c
    apply Subtype.ext
    rw [forward_val u v w, reverse_val u v w, one_mul]
  · intro a b c a' b' c' h
    have hh := congrArg (fun g : SL3Z => (g : Mat)) h
    rw [forward_val u v w, forward_val u v w] at hh
    obtain ⟨rfl, hb, rfl⟩ := stair_inj u v w hh
    exact ⟨rfl, add_right_cancel hb, rfl⟩

lemma reverse_corner {i j k : Fin 3} (u : i ≠ j) (v : i ≠ k) (w : j ≠ k) :
    Corner (rod w) (rod v) (rod u) := by
  refine corner_of_cells (s := -1) (Or.inr rfl) ?_ ?_
  · intro a b c
    apply Subtype.ext
    rw [reverse_val u v w, forward_val u v w, show b + -1*a*c+c*a = b by ring]
  · intro a b c a' b' c' h
    have hh := congrArg (fun g : SL3Z => (g : Mat)) h
    rw [reverse_val u v w, reverse_val u v w] at hh
    obtain ⟨hc,hb,ha⟩ := stair_inj u v w hh
    exact ⟨ha,hb,hc⟩

-- Both orders factor as an upper and a lower unitriangular matrix.
-- The last row and column recover four coordinates immediately.
def transProduct (a b c d e f : ℤ) := stair 0 1 2 a b c * stair 2 1 0 d e f

lemma trans_inside (a b c d e f : ℤ) : transProduct a b c d e f 2 2 = 1 := by
  simp [transProduct, Matrix.mul_apply, stair, Matrix.single, Matrix.one_apply]

set_option maxHeartbeats 1200000 in
lemma trans_inj {a b c d e f a' b' c' d' e' f' : ℤ}
    (h : transProduct a b c d e f = transProduct a' b' c' d' e' f') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' := by
  have h02 := congrArg (fun m : Mat => m 0 2) h
  have h12 := congrArg (fun m : Mat => m 1 2) h
  have h20 := congrArg (fun m : Mat => m 2 0) h
  have h21 := congrArg (fun m : Mat => m 2 1) h
  have h01 := congrArg (fun m : Mat => m 0 1) h
  have h10 := congrArg (fun m : Mat => m 1 0) h
  simp [transProduct, Matrix.mul_apply, Fin.sum_univ_succ, stair, Matrix.single,
    Matrix.one_apply] at h02 h12 h20 h21 h01 h10
  subst b'
  subst c'
  subst d'
  subst e'
  exact ⟨by linarith, rfl, rfl, rfl, rfl, by linarith⟩

abbrev e12 := rod (show (0 : Fin 3) ≠ 1 by decide)
abbrev e13 := rod (show (0 : Fin 3) ≠ 2 by decide)
abbrev e23 := rod (show (1 : Fin 3) ≠ 2 by decide)
abbrev e21 := rod (show (1 : Fin 3) ≠ 0 by decide)
abbrev e31 := rod (show (2 : Fin 3) ≠ 0 by decide)
abbrev e32 := rod (show (2 : Fin 3) ≠ 1 by decide)

lemma split_six (a b c d e f : G) (i j k l p q : ℤ) :
    six a b c d e f i j k l p q = cell a b c i j k * cell d e f l p q := by
  simp only [six,cell,mul_assoc]

lemma p_val (i j k l p q : ℤ) :
    ((six e12 e13 e23 e21 e31 e32 i j k l p q : SL3Z) : Mat) =
      transProduct i (j+i*k) k q p l := by
  rw [split_six, Matrix.SpecialLinearGroup.coe_mul]
  unfold e12 e13 e23 e21 e31 e32
  rw [forward_val, reverse_val]
  rfl

lemma q_val (i j k l p q : ℤ) :
    ((six e23 e13 e12 e32 e31 e21 i j k l p q : SL3Z) : Mat) =
      transProduct k j i l (p+l*q) q := by
  rw [split_six, Matrix.SpecialLinearGroup.coe_mul]
  unfold e12 e13 e23 e21 e31 e32
  rw [reverse_val, forward_val]
  rfl

lemma p_frame : Frame zone e12 e13 e23 e21 e31 e32 := by
  constructor
  · intro i j k l p q
    change ((six e12 e13 e23 e21 e31 e32 i j k l p q : SL3Z) : Mat) 2 2 = 1
    rw [p_val, trans_inside]
  · intro i j k l p q i' j' k' l' p' q' he
    have hh := congrArg (fun g : SL3Z => (g : Mat)) he
    rw [p_val, p_val] at hh
    obtain ⟨rfl,hj,rfl,rfl,rfl,rfl⟩ := trans_inj hh
    exact ⟨rfl,add_right_cancel hj,rfl,rfl,rfl,rfl⟩

lemma q_frame : Frame zone e23 e13 e12 e32 e31 e21 := by
  constructor
  · intro i j k l p q
    change ((six e23 e13 e12 e32 e31 e21 i j k l p q : SL3Z) : Mat) 2 2 = 1
    rw [q_val, trans_inside]
  · intro i j k l p q i' j' k' l' p' q' he
    have hh := congrArg (fun g : SL3Z => (g : Mat)) he
    rw [q_val, q_val] at hh
    obtain ⟨rfl,rfl,rfl,rfl,hp,rfl⟩ := trans_inj hh
    exact ⟨rfl,rfl,rfl,rfl,add_right_cancel hp,rfl⟩

lemma rootComparisons :
    ∃ P : ℕ → (SL3Z → ℂ) → ℂ,
      Near P (fun n => P (n+1)) ∧
      (∀ ξ η : H SL3Z, Tendsto (fun n => P n (fun g => coefficient ξ η g - 1))
        atTop (𝓝 (-1))) ∧ ∃ g, ∀ u, P 0 u = u g := by
  apply comparisons zone_thin p_frame q_frame
  · exact forward_corner (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  · exact reverse_corner (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
  · exact forward_corner (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  · exact reverse_corner (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)
  · exact forward_corner (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)
  · exact forward_corner (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
  · exact reverse_corner (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)

end Escape
end

open Escape
open OMA.S_mo_159374 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159374.main) := by
  intro h
  have chooseMultiplier : ∀ (s : Finset (H SL3Z × H SL3Z)), ∀ ε : ℝ, 0 < ε →
      ∃ ξ η : H SL3Z, ∀ p ∈ s,
        coefficientBound (fun g => coefficient p.1 p.2 g * (coefficient ξ η g - 1)) ε := by
    classical
    intro s ε hε
    let a := fun p : H SL3Z × H SL3Z => coefficient p.1 p.2
    obtain ⟨ξ, η, hu⟩ := h (s.image a) (by
      intro b hb
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨p.1, p.2, rfl⟩) ε hε
    refine ⟨ξ, η, fun p hp => ?_⟩
    simpa only [mul_sub, mul_one, a] using hu (a p) (Finset.mem_image_of_mem a hp)
  obtain ⟨P, hP, hlimit, hstart⟩ := rootComparisons
  exact telescope chooseMultiplier P hP hlimit hstart
