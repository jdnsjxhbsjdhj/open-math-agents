import OMAStatements.S_arxiv_2504_18903

open scoped BigOperators
open OMA.S_arxiv_2504_18903

section Helpers

private lemma dot_comm (u v : Vec2) : dot u v = dot v u := by
  simp [dot]; ring

private lemma dot_add_left (u v w : Vec2) : dot (u + v) w = dot u w + dot v w := by
  simp [dot]; ring

private lemma dot_add_right (u v w : Vec2) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]; ring

private lemma dot_sub_left (u v w : Vec2) : dot (u - v) w = dot u w - dot v w := by
  simp [dot]; ring

private lemma dot_smul_left (s : ℝ) (u v : Vec2) : dot (s • u) v = s * dot u v := by
  simp [dot]; ring

private lemma dot_smul_right (s : ℝ) (u v : Vec2) : dot u (s • v) = s * dot u v := by
  simp [dot]; ring

private lemma normSq_nonneg (v : Vec2) : 0 ≤ normSq v := by
  simp [normSq, dot]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma normSq_rot (v : Vec2) : normSq (rot v) = normSq v := by
  simp [normSq, dot, rot]; ring

private lemma sq_le_two_mul_sq_add (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma cross_sq_le (u v : Vec2) : (cross u v) ^ 2 ≤ normSq u * normSq v := by
  have h : normSq u * normSq v - (cross u v) ^ 2 = (dot u v) ^ 2 := by
    simp [normSq, dot, cross]; ring
  nlinarith [sq_nonneg (dot u v)]

private lemma dot_sq_le (u v : Vec2) : (dot u v) ^ 2 ≤ normSq u * normSq v := by
  have h : normSq u * normSq v - (dot u v) ^ 2 = (cross u v) ^ 2 := by
    simp [normSq, dot, cross]; ring
  nlinarith [sq_nonneg (cross u v)]

private lemma cross_sq_eq_of_dot_eq_zero {n u v : Vec2}
    (hn : normSq n = 1) (hv : dot v n = 0) :
    (cross u v) ^ 2 = (dot u n) ^ 2 * normSq v := by
  simp only [normSq, dot, cross] at hn hv ⊢
  have h1 : (u.1 * v.2 - u.2 * v.1) * (n.1 * n.1 + n.2 * n.2) =
      (u.1 * n.1 + u.2 * n.2) * (n.1 * v.2 - n.2 * v.1) +
      (u.1 * n.2 - u.2 * n.1) * (v.1 * n.1 + v.2 * n.2) := by ring
  have h2 : (v.1 * v.1 + v.2 * v.2) * (n.1 * n.1 + n.2 * n.2) =
      (v.1 * n.1 + v.2 * n.2) ^ 2 + (n.1 * v.2 - n.2 * v.1) ^ 2 := by ring
  rw [hn, mul_one, hv, mul_zero, add_zero] at h1
  rw [hn, mul_one, hv, zero_pow (by norm_num), zero_add] at h2
  rw [h1, h2]; ring

/-- **Step 1**: For a frozen velocity `u` and an affine divergence-free field `v`,
the directional derivative `(u · ∇) v` equals the rotated gradient `∇⊥ (u × v)`. -/
private lemma potential_curl_eq_dirDeriv (u : Vec2) (v : Affine2) (hdiv : v.div = 0) :
    (potential u v).curl = v.dirDeriv u := by
  simp only [potential, Affine1.curl, Affine1.grad, rot, Affine2.dirDeriv, Affine2.div] at hdiv ⊢
  have hx : v.v1.gx = -v.v2.gy := by linarith
  have hy : v.v2.gy = -v.v1.gx := by linarith
  ext
  · dsimp; rw [hx]; ring
  · dsimp; rw [hy]; ring

private lemma potential_eval (u : Vec2) (v : Affine2) (p : Vec2) :
    (potential u v).eval p = cross u (v.eval p) := by
  simp [potential, Affine1.eval, Affine2.eval, cross]; ring

private lemma eval_add (u v : Affine2) (p : Vec2) :
    (u.add v).eval p = u.eval p + v.eval p := by
  ext <;> simp [Affine2.add, Affine2.eval, Affine1.eval] <;> ring

private lemma eval_smul (s : ℝ) (v : Affine2) (p : Vec2) :
    (Affine2.smul s v).eval p = s • v.eval p := by
  ext <;> simp [Affine2.smul, Affine2.eval, Affine1.eval] <;> ring

private lemma eval_const (a p : Vec2) : (Affine2.const a).eval p = a := by
  ext <;> simp [Affine2.const, Affine2.eval, Affine1.const, Affine1.eval]

private lemma inVh_add (m : Mesh) {u v : m.K → Affine2} (hu : m.InVh u) (hv : m.InVh v) :
    m.InVh (fun k => (u k).add (v k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have h1 := hu.1 k
    have h2 := hv.1 k
    simp [Affine2.div, Affine2.add] at h1 h2 ⊢
    linarith
  · intro f
    have h1 := hu.2.1 f
    have h2 := hv.2.1 f
    constructor
    · simp only [eval_add]
      have : (u (m.left f)).eval (m.pos (m.vA f)) + (v (m.left f)).eval (m.pos (m.vA f)) -
          ((u (m.right f)).eval (m.pos (m.vA f)) + (v (m.right f)).eval (m.pos (m.vA f))) =
          ((u (m.left f)).eval (m.pos (m.vA f)) - (u (m.right f)).eval (m.pos (m.vA f))) +
          ((v (m.left f)).eval (m.pos (m.vA f)) - (v (m.right f)).eval (m.pos (m.vA f))) := by
        abel
      rw [this, dot_add_left, h1.1, h2.1, add_zero]
    · simp only [eval_add]
      have : (u (m.left f)).eval (m.pos (m.vB f)) + (v (m.left f)).eval (m.pos (m.vB f)) -
          ((u (m.right f)).eval (m.pos (m.vB f)) + (v (m.right f)).eval (m.pos (m.vB f))) =
          ((u (m.left f)).eval (m.pos (m.vB f)) - (u (m.right f)).eval (m.pos (m.vB f))) +
          ((v (m.left f)).eval (m.pos (m.vB f)) - (v (m.right f)).eval (m.pos (m.vB f))) := by
        abel
      rw [this, dot_add_left, h1.2, h2.2, add_zero]
  · intro b
    have h1 := hu.2.2 b
    have h2 := hv.2.2 b
    constructor
    · simp only [eval_add, dot_add_left, h1.1, h2.1, add_zero]
    · simp only [eval_add, dot_add_left, h1.2, h2.2, add_zero]

private lemma inVh_smul (m : Mesh) (s : ℝ) {v : m.K → Affine2} (hv : m.InVh v) :
    m.InVh (fun k => Affine2.smul s (v k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have h1 := hv.1 k
    simp only [Affine2.div, Affine2.smul] at h1 ⊢
    rw [← mul_add, h1, mul_zero]
  · intro f
    have h1 := hv.2.1 f
    constructor
    · simp only [eval_smul]
      rw [← smul_sub, dot_smul_left, h1.1, mul_zero]
    · simp only [eval_smul]
      rw [← smul_sub, dot_smul_left, h1.2, mul_zero]
  · intro b
    have h1 := hv.2.2 b
    constructor
    · simp only [eval_smul, dot_smul_left, h1.1, mul_zero]
    · simp only [eval_smul, dot_smul_left, h1.2, mul_zero]

/-- **Step 2**: `r = h ∇⊥ ψ̃` belongs to `V_h` whenever `ψ̃` vanishes on boundary vertices. -/
private lemma potentialField_in_Vh (m : Mesh) (ψtilde : m.V → ℝ)
    (hbdry : ∀ v, m.isBdryV v = true → ψtilde v = 0) :
    m.InVh (m.potentialField ψtilde) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp [Mesh.potentialField, Affine2.div, Affine2.const, Affine1.const]
  · intro f
    have h0 := m.liftP1_curl_hdiv ψtilde f
    constructor <;> simp only [Mesh.potentialField, eval_const] <;>
      rw [← smul_sub, dot_smul_left, h0, mul_zero]
  · intro b
    have h0 := m.liftP1_curl_slip ψtilde b hbdry
    constructor <;> simp only [Mesh.potentialField, eval_const, dot_smul_left, h0, mul_zero]

private lemma l2NormSq_nonneg (m : Mesh) (u : m.K → Affine2) : 0 ≤ m.l2NormSq u := by
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg (div_nonneg (m.area_pos k).le (by norm_num))
  apply Finset.sum_nonneg
  intro i _
  exact normSq_nonneg _

private lemma l2Inner_comm (m : Mesh) (u v : m.K → Affine2) :
    m.l2Inner u v = m.l2Inner v u := by
  simp only [Mesh.l2Inner]
  congr 1; ext k; congr 1; congr 1; ext i
  exact dot_comm _ _

private lemma l2Inner_add_left (m : Mesh) (u v w : m.K → Affine2) :
    m.l2Inner (fun k => (u k).add (v k)) w = m.l2Inner u w + m.l2Inner v w := by
  simp only [Mesh.l2Inner, ← Finset.sum_add_distrib, ← mul_add]
  congr 1; ext k; congr 1; congr 1; ext i
  rw [eval_add, dot_add_left]

private lemma l2Inner_smul_left (m : Mesh) (s : ℝ) (u v : m.K → Affine2) :
    m.l2Inner (fun k => Affine2.smul s (u k)) v = s * m.l2Inner u v := by
  simp only [Mesh.l2Inner, Finset.mul_sum]
  congr 1; ext k; congr 1; ext i
  rw [eval_smul, dot_smul_left]; ring

/-- Cauchy-Schwarz inequality for the discrete `L²` inner product. -/
private lemma l2Inner_cs (m : Mesh) (u v : m.K → Affine2) :
    |m.l2Inner u v| ≤ Real.sqrt (m.l2NormSq u) * Real.sqrt (m.l2NormSq v) := by
  have hu : 0 ≤ m.l2NormSq u := l2NormSq_nonneg m u
  have hv : 0 ≤ m.l2NormSq v := l2NormSq_nonneg m v
  have hquad : ∀ t : ℝ, 0 ≤ m.l2NormSq u * t ^ 2 + 2 * m.l2Inner u v * t + m.l2NormSq v := by
    intro t
    have h0 := l2NormSq_nonneg m (fun k => (Affine2.smul t (u k)).add (v k))
    have hexp : m.l2NormSq (fun k => (Affine2.smul t (u k)).add (v k)) =
        m.l2NormSq u * t ^ 2 + 2 * m.l2Inner u v * t + m.l2NormSq v := by
      simp only [Mesh.l2NormSq]
      have hl : ∀ a b c : m.K → Affine2,
          m.l2Inner a (fun k => (b k).add (c k)) = m.l2Inner a b + m.l2Inner a c := by
        intro a b c
        rw [l2Inner_comm, l2Inner_add_left, l2Inner_comm m b a, l2Inner_comm m c a]
      have hr : ∀ (s : ℝ) (a b : m.K → Affine2),
          m.l2Inner a (fun k => Affine2.smul s (b k)) = s * m.l2Inner a b := by
        intro s a b
        rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm m b a]
      rw [l2Inner_add_left, hl, hl, l2Inner_smul_left, hr, l2Inner_smul_left, hr,
        l2Inner_comm m v u]
      ring
    linarith
  have hdisc : (m.l2Inner u v) ^ 2 ≤ m.l2NormSq u * m.l2NormSq v := by
    by_cases h0 : m.l2NormSq u = 0
    · by_contra hc
      push Not at hc
      rw [h0, zero_mul] at hc
      have hne : m.l2Inner u v ≠ 0 := by intro he; simp [he] at hc
      have ht := hquad (-(m.l2NormSq v + 1) / (2 * m.l2Inner u v))
      rw [h0, zero_mul, zero_add] at ht
      field_simp at ht
      linarith
    · have hpos : 0 < m.l2NormSq u := lt_of_le_of_ne hu (Ne.symm h0)
      have ht := hquad (-(m.l2Inner u v) / m.l2NormSq u)
      have : m.l2NormSq u * (-(m.l2Inner u v) / m.l2NormSq u) ^ 2 +
          2 * m.l2Inner u v * (-(m.l2Inner u v) / m.l2NormSq u) + m.l2NormSq v =
          (m.l2NormSq u * m.l2NormSq v - (m.l2Inner u v) ^ 2) / m.l2NormSq u := by
        field_simp; ring
      rw [this, div_nonneg_iff] at ht
      rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hsqrt : |m.l2Inner u v| = Real.sqrt ((m.l2Inner u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [hsqrt, ← Real.sqrt_mul hu]
  exact Real.sqrt_le_sqrt hdisc

/-- **Step 3**: The upwind seminorm controls `‖∇⊥(ψ - ψ̃)‖²` up to lower-order `‖e‖²` terms. -/
private lemma curl_diff_bound (p : Params) (r : RK2Run p) (n : ℕ) :
    let ψ : r.m.K → Affine1 := fun k => potential (r.uBar n k) (r.e n k)
    let ψtilde : r.m.V → ℝ := r.m.oswald ψ r.starW
    r.m.l2NormSq (fun k => Affine2.const ((ψ k).curl - (r.m.liftP1 ψtilde k).curl))
    ≤ 2 * p.σ₀ * p.U / r.m.h * r.m.upwindSeminormSq (r.uBar n) (r.e n) +
      3 * p.σ₀ ^ 3 * p.U ^ 2 * r.m.l2NormSq (r.e n) := by
  intro ψ ψtilde
  have hm_h : 0 < r.m.h := r.m.h_pos
  have hσ_pos : 0 < r.m.σ := by linarith [r.m.σ_ge_one]
  have hσ_le : r.m.σ ≤ p.σ₀ := r.σ_le
  have hσ0_pos : 0 < p.σ₀ := by linarith [p.σ₀_ge_one]
  have hU_pos : 0 < p.U := p.U_pos
  -- Rewrite l2NormSq of constant curl difference as ∑ area k * normSq (grad diff)
  have hlhs : r.m.l2NormSq (fun k => Affine2.const ((ψ k).curl - (r.m.liftP1 ψtilde k).curl)) =
      ∑ k : r.m.K, r.m.area k * normSq ((ψ k).grad - (r.m.liftP1 ψtilde k).grad) := by
    simp only [Mesh.l2NormSq, Mesh.l2Inner, eval_const, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    congr 1; ext k
    have hrot : (ψ k).curl - (r.m.liftP1 ψtilde k).curl =
        rot ((ψ k).grad - (r.m.liftP1 ψtilde k).grad) := by
      ext
      · simp [Affine1.curl, rot]; ring
      · simp [Affine1.curl, rot]
    change r.m.area k / 3 * (3 * normSq ((ψ k).curl - (r.m.liftP1 ψtilde k).curl)) = _
    rw [hrot, normSq_rot]
    ring
  rw [hlhs]
  -- Apply grad_diff_bound and star_oswald_bound
  have hgd := r.m.grad_diff_bound ψ ψtilde
  have hos := r.m.star_oswald_bound ψ ψtilde
    (by
      intro v hv
      refine ⟨r.starW v, r.starW_nonneg v, r.starW_sum v, ?_⟩
      simp [ψtilde, Mesh.oswald, hv])
    (by
      intro v hv
      simp [ψtilde, Mesh.oswald, hv])
  refine hgd.trans (hos.trans ?_)
  -- Bound each interior edge endpoint jump
  have hIntEdge : ∀ (f : r.m.F) (pt : Vec2),
      dot ((r.e n (r.m.left f)).eval pt - (r.e n (r.m.right f)).eval pt) (r.m.normal f) = 0 →
      ((ψ (r.m.left f)).eval pt - (ψ (r.m.right f)).eval pt) ^ 2
      ≤ 2 * (p.U * r.m.h) ^ 2 * normSq ((r.e n (r.m.left f)).eval pt) +
        2 * p.U * |dot (r.uBar n (r.m.right f)) (r.m.normal f)| *
          normSq ((r.e n (r.m.left f)).eval pt - (r.e n (r.m.right f)).eval pt) := by
    intro f pt hd
    have hsplit : (ψ (r.m.left f)).eval pt - (ψ (r.m.right f)).eval pt =
        cross (r.uBar n (r.m.left f) - r.uBar n (r.m.right f)) ((r.e n (r.m.left f)).eval pt) +
        cross (r.uBar n (r.m.right f))
          ((r.e n (r.m.left f)).eval pt - (r.e n (r.m.right f)).eval pt) := by
      simp [ψ, potential_eval, cross]; ring
    rw [hsplit]
    refine (sq_le_two_mul_sq_add _ _).trans ?_
    have h1 : (cross (r.uBar n (r.m.left f) - r.uBar n (r.m.right f))
        ((r.e n (r.m.left f)).eval pt)) ^ 2
        ≤ (p.U * r.m.h) ^ 2 * normSq ((r.e n (r.m.left f)).eval pt) := by
      refine (cross_sq_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (r.uBar_jump n f) (normSq_nonneg _)
    have h2eq := cross_sq_eq_of_dot_eq_zero (u := r.uBar n (r.m.right f)) (r.m.normal_unit f) hd
    have hdot_le : |dot (r.uBar n (r.m.right f)) (r.m.normal f)| ≤ p.U := by
      have hsq : (dot (r.uBar n (r.m.right f)) (r.m.normal f)) ^ 2 ≤ p.U ^ 2 := by
        refine (dot_sq_le _ _).trans ?_
        rw [r.m.normal_unit f, mul_one]
        exact r.uBar_bound n (r.m.right f)
      nlinarith [sq_abs (dot (r.uBar n (r.m.right f)) (r.m.normal f)),
        abs_nonneg (dot (r.uBar n (r.m.right f)) (r.m.normal f))]
    have h2 : (cross (r.uBar n (r.m.right f))
        ((r.e n (r.m.left f)).eval pt - (r.e n (r.m.right f)).eval pt)) ^ 2
        ≤ p.U * |dot (r.uBar n (r.m.right f)) (r.m.normal f)| *
          normSq ((r.e n (r.m.left f)).eval pt - (r.e n (r.m.right f)).eval pt) := by
      rw [h2eq, ← sq_abs (dot (r.uBar n (r.m.right f)) (r.m.normal f)), sq]
      have hnn := normSq_nonneg ((r.e n (r.m.left f)).eval pt - (r.e n (r.m.right f)).eval pt)
      have han := abs_nonneg (dot (r.uBar n (r.m.right f)) (r.m.normal f))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdot_le han) hnn
    linarith
  have hBdryPt : ∀ (b : r.m.B) (pt : Vec2),
      dot ((r.e n (r.m.bdry b).tri).eval pt) (r.m.bdry b).normal = 0 →
      ((ψ (r.m.bdry b).tri).eval pt) ^ 2
      ≤ (p.U * r.m.h) ^ 2 * normSq ((r.e n (r.m.bdry b).tri).eval pt) := by
    intro b pt hd
    simp only [ψ, potential_eval]
    rw [cross_sq_eq_of_dot_eq_zero (r.m.bdry b).normal_unit hd]
    have hsq : (dot (r.uBar n (r.m.bdry b).tri) (r.m.bdry b).normal) ^ 2 ≤ (p.U * r.m.h) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (r.uBar_bdry_normal n b) 2
    exact mul_le_mul_of_nonneg_right hsq (normSq_nonneg _)
  have hSumF : ∑ f : r.m.F, r.m.len f *
      (((ψ (r.m.left f)).eval (r.m.pos (r.m.vA f)) -
        (ψ (r.m.right f)).eval (r.m.pos (r.m.vA f))) ^ 2 +
       ((ψ (r.m.left f)).eval (r.m.pos (r.m.vB f)) -
        (ψ (r.m.right f)).eval (r.m.pos (r.m.vB f))) ^ 2)
      ≤ 2 * (p.U * r.m.h) ^ 2 * ∑ f : r.m.F, r.m.len f *
          (normSq ((r.e n (r.m.left f)).eval (r.m.pos (r.m.vA f))) +
           normSq ((r.e n (r.m.left f)).eval (r.m.pos (r.m.vB f)))) +
        2 * p.U * r.m.upwindSeminormSq (r.uBar n) (r.e n) := by
    simp only [Mesh.upwindSeminormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro f _
    have hA := hIntEdge f (r.m.pos (r.m.vA f)) ((r.e_in_Vh n).2.1 f).1
    have hB := hIntEdge f (r.m.pos (r.m.vB f)) ((r.e_in_Vh n).2.1 f).2
    have hfl := (r.m.len_pos f).le
    nlinarith
  have hSumB : ∑ b : r.m.B, (r.m.bdry b).len *
      (((ψ (r.m.bdry b).tri).eval (r.m.pos (r.m.bdry b).vA)) ^ 2 +
       ((ψ (r.m.bdry b).tri).eval (r.m.pos (r.m.bdry b).vB)) ^ 2)
      ≤ (p.U * r.m.h) ^ 2 * ∑ b : r.m.B, (r.m.bdry b).len *
          (normSq ((r.e n (r.m.bdry b).tri).eval (r.m.pos (r.m.bdry b).vA)) +
           normSq ((r.e n (r.m.bdry b).tri).eval (r.m.pos (r.m.bdry b).vB))) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    have hA := hBdryPt b (r.m.pos (r.m.bdry b).vA) ((r.e_in_Vh n).2.2 b).1
    have hB := hBdryPt b (r.m.pos (r.m.bdry b).vB) ((r.e_in_Vh n).2.2 b).2
    have hbl := (r.m.bdry b).len_pos.le
    nlinarith
  have htrF := (r.m.trace_edge_left (r.e n)).trans
    (mul_le_mul_of_nonneg_left (r.vert_equiv_l2 (r.e n)) (div_nonneg hσ_pos.le hm_h.le))
  have htrB := (r.m.trace_bdry (r.e n)).trans
    (mul_le_mul_of_nonneg_left (r.vert_equiv_l2 (r.e n)) (div_nonneg hσ_pos.le hm_h.le))
  have hup_nn : 0 ≤ r.m.upwindSeminormSq (r.uBar n) (r.e n) := by
    apply Finset.sum_nonneg; intro f _
    apply mul_nonneg (mul_nonneg (r.m.len_pos f).le (abs_nonneg _))
    exact add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have hl2_nn : 0 ≤ r.m.l2NormSq (r.e n) := l2NormSq_nonneg r.m (r.e n)
  have hinner :
      ∑ f : r.m.F, r.m.len f *
        (((ψ (r.m.left f)).eval (r.m.pos (r.m.vA f)) -
          (ψ (r.m.right f)).eval (r.m.pos (r.m.vA f))) ^ 2 +
         ((ψ (r.m.left f)).eval (r.m.pos (r.m.vB f)) -
          (ψ (r.m.right f)).eval (r.m.pos (r.m.vB f))) ^ 2) +
      ∑ b : r.m.B, (r.m.bdry b).len *
        (((ψ (r.m.bdry b).tri).eval (r.m.pos (r.m.bdry b).vA)) ^ 2 +
         ((ψ (r.m.bdry b).tri).eval (r.m.pos (r.m.bdry b).vB)) ^ 2)
      ≤ 2 * p.U * r.m.upwindSeminormSq (r.uBar n) (r.e n) +
        3 * (p.U * r.m.h) ^ 2 * (r.m.σ / r.m.h * (p.σ₀ * r.m.l2NormSq (r.e n))) := by
    have hUh : 0 ≤ (p.U * r.m.h) ^ 2 := sq_nonneg _
    nlinarith
  calc r.m.σ / r.m.h * _
      ≤ r.m.σ / r.m.h * (2 * p.U * r.m.upwindSeminormSq (r.uBar n) (r.e n) +
          3 * (p.U * r.m.h) ^ 2 * (r.m.σ / r.m.h * (p.σ₀ * r.m.l2NormSq (r.e n)))) :=
        mul_le_mul_of_nonneg_left hinner (div_nonneg hσ_pos.le hm_h.le)
    _ = 2 * r.m.σ * p.U / r.m.h * r.m.upwindSeminormSq (r.uBar n) (r.e n) +
        3 * r.m.σ ^ 2 * p.σ₀ * p.U ^ 2 * r.m.l2NormSq (r.e n) := by
        field_simp
    _ ≤ 2 * p.σ₀ * p.U / r.m.h * r.m.upwindSeminormSq (r.uBar n) (r.e n) +
        3 * p.σ₀ ^ 3 * p.U ^ 2 * r.m.l2NormSq (r.e n) := by
        have h1 : 2 * r.m.σ * p.U / r.m.h ≤ 2 * p.σ₀ * p.U / r.m.h := by
          apply div_le_div_of_nonneg_right _ hm_h.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_le (by norm_num)) hU_pos.le
        have h2 : r.m.σ ^ 2 ≤ p.σ₀ ^ 2 := pow_le_pow_left₀ hσ_pos.le hσ_le 2
        have h3 : 3 * r.m.σ ^ 2 * p.σ₀ * p.U ^ 2 ≤ 3 * p.σ₀ ^ 3 * p.U ^ 2 := by
          have hpow : r.m.σ ^ 2 * p.σ₀ ≤ p.σ₀ ^ 3 := by
            calc r.m.σ ^ 2 * p.σ₀ ≤ p.σ₀ ^ 2 * p.σ₀ := mul_le_mul_of_nonneg_right h2 hσ0_pos.le
              _ = p.σ₀ ^ 3 := by ring
          nlinarith [sq_nonneg p.U]
        exact add_le_add (mul_le_mul_of_nonneg_right h1 hup_nn)
          (mul_le_mul_of_nonneg_right h3 hl2_nn)

/-- **Step 4**: Test the first RK2 increment `g` with `w = g + (τ/h) r ∈ V_h` and apply
the upwind control from Step 3. -/
private lemma stage1_test_bound (p : Params) (r : RK2Run p) (n : ℕ) :
    let ψ : r.m.K → Affine1 := fun k => potential (r.uBar n k) (r.e n k)
    let ψtilde : r.m.V → ℝ := r.m.oswald ψ r.starW
    let w : r.m.K → Affine2 := fun k =>
      (r.g n k).add (Affine2.smul (r.τ / r.m.h) (r.m.potentialField ψtilde k))
    r.m.l2NormSq w ≤
      4 * p.σ₀ * p.U * (r.τ / r.m.h) * r.τ * r.m.upwindSeminormSq (r.uBar n) (r.e n) +
      (6 * p.σ₀ ^ 3 * p.U ^ 2 + 2 * p.CR ^ 2) * r.τ ^ 2 * r.m.l2NormSq (r.e n) +
      2 * p.CR ^ 2 * r.τ ^ 2 * (r.m.h ^ 3 + r.τ ^ 4) := by
  intro ψ ψtilde w
  have hm_h : 0 < r.m.h := r.m.h_pos
  have hτ : 0 < r.τ := r.τ_pos
  have hr_vh : r.m.InVh (r.m.potentialField ψtilde) :=
    potentialField_in_Vh r.m ψtilde (by intro v hv; simp [ψtilde, Mesh.oswald, hv])
  have hw_vh : r.m.InVh w :=
    inVh_add r.m (r.g_in_Vh n) (inVh_smul r.m (r.τ / r.m.h) hr_vh)
  have hst := r.stage1_eq n w hw_vh
  -- Split dirDeriv = (1/h) * r + curl_diff
  let errCurl : r.m.K → Affine2 :=
    fun k => Affine2.const ((ψ k).curl - (r.m.liftP1 ψtilde k).curl)
  have hsplit : ∑ k : r.m.K, r.m.area k / 3 * ∑ i : Fin 3,
      dot ((r.e n k).dirDeriv (r.uBar n k)) ((w k).eval (r.m.mid k i)) =
      (1 / r.m.h) * r.m.l2Inner (r.m.potentialField ψtilde) w + r.m.l2Inner errCurl w := by
    simp only [Mesh.l2Inner, errCurl, Mesh.potentialField, eval_const, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1; ext k
    congr 1; ext i
    rw [← potential_curl_eq_dirDeriv (r.uBar n k) (r.e n k) ((r.e_in_Vh n).1 k)]
    have hsm : (1 / r.m.h) • (r.m.h • (r.m.liftP1 ψtilde k).curl) = (r.m.liftP1 ψtilde k).curl := by
      rw [smul_smul, one_div_mul_cancel hm_h.ne', one_smul]
    calc r.m.area k / 3 * dot (ψ k).curl ((w k).eval (r.m.mid k i))
        = r.m.area k / 3 *
            dot ((1 / r.m.h) • (r.m.h • (r.m.liftP1 ψtilde k).curl) +
              ((ψ k).curl - (r.m.liftP1 ψtilde k).curl)) ((w k).eval (r.m.mid k i)) := by
            congr 2; rw [hsm]; abel
      _ = 1 / r.m.h * (r.m.area k / 3 *
            dot (r.m.h • (r.m.liftP1 ψtilde k).curl) ((w k).eval (r.m.mid k i))) +
          r.m.area k / 3 *
            dot ((ψ k).curl - (r.m.liftP1 ψtilde k).curl) ((w k).eval (r.m.mid k i)) := by
            rw [dot_add_left, dot_smul_left]; ring
  have hlhs_eq : r.m.l2Inner (r.g n) w +
      r.τ * ∑ k : r.m.K, r.m.area k / 3 * ∑ i : Fin 3,
        dot ((r.e n k).dirDeriv (r.uBar n k)) ((w k).eval (r.m.mid k i)) =
      r.m.l2NormSq w + r.τ * r.m.l2Inner errCurl w := by
    rw [hsplit]
    have hw_exp : r.m.l2NormSq w =
        r.m.l2Inner (r.g n) w + (r.τ / r.m.h) * r.m.l2Inner (r.m.potentialField ψtilde) w := by
      simp only [Mesh.l2NormSq, w]
      rw [l2Inner_add_left, l2Inner_smul_left]
    rw [hw_exp]; ring
  rw [hlhs_eq] at hst
  -- Rearrange: ‖w‖² ≤ τ |⟨errCurl, w⟩| + τ CR √(‖e‖² + h³ + τ⁴) √(‖w‖²)
  have hle_abs : r.m.l2NormSq w ≤
      r.τ * |r.m.l2Inner errCurl w| +
      r.τ * p.CR * Real.sqrt (r.m.l2NormSq (r.e n) + r.m.h ^ 3 + r.τ ^ 4) *
        Real.sqrt (r.m.l2NormSq w) := by
    have := (abs_le.mp hst).2
    have := le_abs_self (-r.m.l2Inner errCurl w)
    rw [abs_neg] at this
    nlinarith
  have hcs := l2Inner_cs r.m errCurl w
  have hw_nn : 0 ≤ r.m.l2NormSq w := l2NormSq_nonneg r.m w
  have hsqrt_le : Real.sqrt (r.m.l2NormSq w) ≤
      r.τ * Real.sqrt (r.m.l2NormSq errCurl) +
      r.τ * p.CR * Real.sqrt (r.m.l2NormSq (r.e n) + r.m.h ^ 3 + r.τ ^ 4) := by
    have h1 : Real.sqrt (r.m.l2NormSq w) * Real.sqrt (r.m.l2NormSq w) ≤
        (r.τ * Real.sqrt (r.m.l2NormSq errCurl) +
         r.τ * p.CR * Real.sqrt (r.m.l2NormSq (r.e n) + r.m.h ^ 3 + r.τ ^ 4)) *
        Real.sqrt (r.m.l2NormSq w) := by
      rw [Real.mul_self_sqrt hw_nn]; nlinarith
    by_cases h0 : Real.sqrt (r.m.l2NormSq w) = 0
    · rw [h0]
      exact add_nonneg (mul_nonneg hτ.le (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg hτ.le p.CR_nonneg) (Real.sqrt_nonneg _))
    · have hpos : 0 < Real.sqrt (r.m.l2NormSq w) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      exact le_of_mul_le_mul_right h1 hpos
  have hsq : r.m.l2NormSq w ≤
      2 * r.τ ^ 2 * r.m.l2NormSq errCurl +
      2 * p.CR ^ 2 * r.τ ^ 2 * (r.m.l2NormSq (r.e n) + r.m.h ^ 3 + r.τ ^ 4) := by
    have hs1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt hw_nn] at hs1
    refine hs1.trans ((sq_le_two_mul_sq_add _ _).trans ?_)
    rw [mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (l2NormSq_nonneg r.m errCurl),
      Real.sq_sqrt (by linarith [l2NormSq_nonneg r.m (r.e n), pow_pos hm_h 3, pow_pos hτ 4])]
    ring_nf; rfl
  have hcd := curl_diff_bound p r n
  have hτsq : 0 ≤ 2 * r.τ ^ 2 := by positivity
  calc r.m.l2NormSq w
      ≤ 2 * r.τ ^ 2 * r.m.l2NormSq errCurl +
        2 * p.CR ^ 2 * r.τ ^ 2 * (r.m.l2NormSq (r.e n) + r.m.h ^ 3 + r.τ ^ 4) := hsq
    _ ≤ 2 * r.τ ^ 2 * (2 * p.σ₀ * p.U / r.m.h * r.m.upwindSeminormSq (r.uBar n) (r.e n) +
          3 * p.σ₀ ^ 3 * p.U ^ 2 * r.m.l2NormSq (r.e n)) +
        2 * p.CR ^ 2 * r.τ ^ 2 * (r.m.l2NormSq (r.e n) + r.m.h ^ 3 + r.τ ^ 4) := by
        nlinarith
    _ = 4 * p.σ₀ * p.U * (r.τ / r.m.h) * r.τ * r.m.upwindSeminormSq (r.uBar n) (r.e n) +
        (6 * p.σ₀ ^ 3 * p.U ^ 2 + 2 * p.CR ^ 2) * r.τ ^ 2 * r.m.l2NormSq (r.e n) +
        2 * p.CR ^ 2 * r.τ ^ 2 * (r.m.h ^ 3 + r.τ ^ 4) := by ring

end Helpers

/-- **Disproof of Han–Hou–Zhao (arXiv:2504.18903)**:
For every admissible parameter set `p`, there exist mesh-independent constants `c₀, C, h₀ > 0`
such that under the standard CFL condition `τ ≤ c₀ h` (and `h ≤ h₀`), the piecewise-linear
`H(div)`-conforming divergence-free DG method with explicit RK2 time-stepping satisfies the
a priori error estimate `‖e^N‖² ≤ C (h³ + τ⁴)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_18903.main) := by
  intro ⟨p, hconj⟩
  apply hconj
  -- Step 5: mesh-independent Courant threshold c₀ and bootstrap constants
  let c₀ : ℝ := min 1 (p.α / (4 * p.CG * p.σ₀ * p.U + 1))
  let K₀ : ℝ := p.CL + p.CG * (6 * p.σ₀ ^ 3 * p.U ^ 2 + 2 * p.CR ^ 2)
  let B : ℝ := p.CT + 2 * p.CG * p.CR ^ 2
  let M : ℝ := 2 * Real.exp ((K₀ + 1) * p.T) * (p.C₀ + B * p.T)
  let h₀ : ℝ := min 1 (1 / (p.CN * Real.sqrt M + 1) ^ 2)
  have hc₀_pos : 0 < c₀ := by
    apply lt_min one_pos
    apply div_pos p.α_pos
    have : 0 < p.CG * p.σ₀ * p.U := mul_pos (mul_pos p.CG_pos (by linarith [p.σ₀_ge_one])) p.U_pos
    linarith
  have hK₀_nn : 0 ≤ K₀ := by
    have h1 : 0 ≤ 6 * p.σ₀ ^ 3 * p.U ^ 2 := by
      have := p.σ₀_ge_one; positivity
    have h2 : 0 ≤ 2 * p.CR ^ 2 := by positivity
    exact add_nonneg p.CL_nonneg (mul_nonneg p.CG_pos.le (add_nonneg h1 h2))
  have hB_nn : 0 ≤ B := add_nonneg p.CT_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.CG_pos.le) (sq_nonneg _))
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ p.C₀ + B * p.T := add_nonneg p.C₀_nonneg (mul_nonneg hB_nn p.T_pos.le)
    positivity
  have hh₀_pos : 0 < h₀ := by
    apply lt_min one_pos
    apply div_pos one_pos
    have : 0 ≤ p.CN * Real.sqrt M := mul_nonneg p.CN_nonneg (Real.sqrt_nonneg _)
    positivity
  -- Use C = M + 1 so C > 0 unconditionally even if C₀ = CT = CR = 0
  refine ⟨c₀, M + 1, h₀, hc₀_pos, by linarith, hh₀_pos, ?_⟩
  intro r hh hcfl
  have hm_h : 0 < r.m.h := r.m.h_pos
  have hτ : 0 < r.τ := r.τ_pos
  have hτ_le_h : r.τ ≤ r.m.h := hcfl.trans (by
    have : c₀ ≤ 1 := min_le_left _ _
    nlinarith)
  have hh_le_one : r.m.h ≤ 1 := hh.trans (min_le_left _ _)
  have hτ_le_one : r.τ ≤ 1 := hτ_le_h.trans hh_le_one
  have hτ4_le_h3 : r.τ ^ 4 ≤ r.m.h ^ 3 := by
    have h1 : r.τ ^ 4 ≤ r.m.h ^ 4 := pow_le_pow_left₀ hτ.le hτ_le_h 4
    have h2 : r.m.h ^ 4 ≤ r.m.h ^ 3 := by
      have := pow_nonneg hm_h.le 3; nlinarith
    exact h1.trans h2
  have hNL_le_one : p.CN * Real.sqrt M * Real.sqrt r.m.h ≤ 1 := by
    have hh_bnd : r.m.h ≤ 1 / (p.CN * Real.sqrt M + 1) ^ 2 := hh.trans (min_le_right _ _)
    have hden_pos : 0 < p.CN * Real.sqrt M + 1 := by
      have := mul_nonneg p.CN_nonneg (Real.sqrt_nonneg M); linarith
    have hsq : Real.sqrt r.m.h ≤ 1 / (p.CN * Real.sqrt M + 1) := by
      calc Real.sqrt r.m.h
          ≤ Real.sqrt (1 / (p.CN * Real.sqrt M + 1) ^ 2) := Real.sqrt_le_sqrt hh_bnd
        _ = 1 / (p.CN * Real.sqrt M + 1) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hden_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg p.CN_nonneg (Real.sqrt_nonneg M))
    have : (p.CN * Real.sqrt M) * (1 / (p.CN * Real.sqrt M + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one hden_pos]; linarith
    exact hmul.trans this
  have hcfl_up : 4 * p.CG * p.σ₀ * p.U * (r.τ / r.m.h) ≤ p.α := by
    have hrat : r.τ / r.m.h ≤ c₀ := (div_le_iff₀ hm_h).mpr hcfl
    have hc₀_le : c₀ ≤ p.α / (4 * p.CG * p.σ₀ * p.U + 1) := min_le_right _ _
    have hcoef_pos : 0 < 4 * p.CG * p.σ₀ * p.U :=
      mul_pos (mul_pos (mul_pos (by norm_num) p.CG_pos) (by linarith [p.σ₀_ge_one])) p.U_pos
    have hden : 0 < 4 * p.CG * p.σ₀ * p.U + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left (hrat.trans hc₀_le) hcoef_pos.le
    have hfrac : 4 * p.CG * p.σ₀ * p.U * (p.α / (4 * p.CG * p.σ₀ * p.U + 1)) ≤ p.α := by
      rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith [p.α_pos]
    exact hmul.trans hfrac
  -- Discrete Grönwall bootstrap induction on n ≤ N
  have hind : ∀ n, n ≤ r.N →
      r.m.l2NormSq (r.e n) ≤
        Real.exp ((K₀ + 1) * ((n : ℝ) * r.τ)) *
          (p.C₀ * r.m.h ^ 3 + B * ((n : ℝ) * r.τ) * (r.m.h ^ 3 + r.τ ^ 4)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, one_mul, add_zero]
      exact r.e_init
    | succ n ih =>
      intro hn
      have hn_lt : n < r.N := Nat.lt_of_succ_le hn
      have hprev := ih hn_lt.le
      have hnt_le : (n : ℝ) * r.τ ≤ p.T := by
        have : (n : ℝ) ≤ (r.N : ℝ) := by exact_mod_cast hn_lt.le
        exact (mul_le_mul_of_nonneg_right this hτ.le).trans r.final_time
      -- Establish bootstrap bound ‖e^n‖² ≤ M * h³
      have hboot : r.m.l2NormSq (r.e n) ≤ M * r.m.h ^ 3 := by
        have hexp_le : Real.exp ((K₀ + 1) * ((n : ℝ) * r.τ)) ≤ Real.exp ((K₀ + 1) * p.T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnt_le (by linarith))
        have hsum_le : p.C₀ * r.m.h ^ 3 + B * ((n : ℝ) * r.τ) * (r.m.h ^ 3 + r.τ ^ 4)
            ≤ 2 * (p.C₀ + B * p.T) * r.m.h ^ 3 := by
          have h1 : B * ((n : ℝ) * r.τ) ≤ B * p.T := mul_le_mul_of_nonneg_left hnt_le hB_nn
          have h2 : r.m.h ^ 3 + r.τ ^ 4 ≤ 2 * r.m.h ^ 3 := by linarith
          have h3 : B * ((n : ℝ) * r.τ) * (r.m.h ^ 3 + r.τ ^ 4) ≤ B * p.T * (2 * r.m.h ^ 3) :=
            mul_le_mul h1 h2
              (add_nonneg (pow_nonneg hm_h.le 3) (pow_nonneg hτ.le 4))
              (mul_nonneg hB_nn p.T_pos.le)
          have h4 : p.C₀ * r.m.h ^ 3 ≤ 2 * p.C₀ * r.m.h ^ 3 := by
            nlinarith [p.C₀_nonneg, pow_pos hm_h 3]
          linarith
        calc r.m.l2NormSq (r.e n)
            ≤ Real.exp ((K₀ + 1) * ((n : ℝ) * r.τ)) *
              (p.C₀ * r.m.h ^ 3 + B * ((n : ℝ) * r.τ) * (r.m.h ^ 3 + r.τ ^ 4)) := hprev
          _ ≤ Real.exp ((K₀ + 1) * p.T) * (2 * (p.C₀ + B * p.T) * r.m.h ^ 3) :=
              mul_le_mul hexp_le hsum_le
                (add_nonneg (mul_nonneg p.C₀_nonneg (pow_nonneg hm_h.le 3))
                  (mul_nonneg (mul_nonneg hB_nn (mul_nonneg (Nat.cast_nonneg _) hτ.le))
                    (add_nonneg (pow_nonneg hm_h.le 3) (pow_nonneg hτ.le 4))))
                (Real.exp_pos _).le
          _ = M * r.m.h ^ 3 := by dsimp [M]; ring
      -- Apply RK2 energy inequality and Step 4 test bound
      have hen := r.rk2_energy M hM_nn n hn_lt hboot
      have hw := stage1_test_bound p r n
      have hCG_pos : 0 ≤ p.CG := p.CG_pos.le
      have hup_nn : 0 ≤ r.m.upwindSeminormSq (r.uBar n) (r.e n) := by
        apply Finset.sum_nonneg; intro f _
        apply mul_nonneg (mul_nonneg (r.m.len_pos f).le (abs_nonneg _))
        exact add_nonneg (normSq_nonneg _) (normSq_nonneg _)
      have hl2_nn : 0 ≤ r.m.l2NormSq (r.e n) := l2NormSq_nonneg r.m (r.e n)
      have hτsq_le : r.τ ^ 2 ≤ r.τ := by nlinarith
      have hstep : r.m.l2NormSq (r.e (n + 1)) ≤
          (1 + (K₀ + 1) * r.τ) * r.m.l2NormSq (r.e n) +
          B * r.τ * (r.m.h ^ 3 + r.τ ^ 4) := by
        have hdrop_up : 4 * p.CG * p.σ₀ * p.U * (r.τ / r.m.h) * r.τ *
            r.m.upwindSeminormSq (r.uBar n) (r.e n) ≤
            p.α * r.τ * r.m.upwindSeminormSq (r.uBar n) (r.e n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcfl_up hτ.le) hup_nn
        have h1 : (6 * p.σ₀ ^ 3 * p.U ^ 2 + 2 * p.CR ^ 2) * r.τ ^ 2 ≤
            (6 * p.σ₀ ^ 3 * p.U ^ 2 + 2 * p.CR ^ 2) * r.τ := by
          apply mul_le_mul_of_nonneg_left hτsq_le
          have := p.σ₀_ge_one; positivity
        have h2 : 2 * p.CR ^ 2 * r.τ ^ 2 ≤ 2 * p.CR ^ 2 * r.τ := by
          apply mul_le_mul_of_nonneg_left hτsq_le; positivity
        have h3 : p.CN * Real.sqrt M * Real.sqrt r.m.h * r.τ * r.m.l2NormSq (r.e n) ≤
            1 * r.τ * r.m.l2NormSq (r.e n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNL_le_one hτ.le) hl2_nn
        have hCG_w := mul_le_mul_of_nonneg_left hw hCG_pos
        have h1' : p.CG * ((6 * p.σ₀ ^ 3 * p.U ^ 2 + 2 * p.CR ^ 2) * r.τ ^ 2 * r.m.l2NormSq (r.e n)) ≤
            p.CG * ((6 * p.σ₀ ^ 3 * p.U ^ 2 + 2 * p.CR ^ 2) * r.τ * r.m.l2NormSq (r.e n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hl2_nn) hCG_pos
        have h2' : p.CG * (2 * p.CR ^ 2 * r.τ ^ 2 * (r.m.h ^ 3 + r.τ ^ 4)) ≤
            p.CG * (2 * p.CR ^ 2 * r.τ * (r.m.h ^ 3 + r.τ ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (add_nonneg (pow_nonneg hm_h.le 3) (pow_nonneg hτ.le 4)))
            hCG_pos
        change r.m.l2NormSq (r.e (n + 1)) ≤
          (1 + (p.CL + p.CG * (6 * p.σ₀ ^ 3 * p.U ^ 2 + 2 * p.CR ^ 2) + 1) * r.τ) *
            r.m.l2NormSq (r.e n) +
          (p.CT + 2 * p.CG * p.CR ^ 2) * r.τ * (r.m.h ^ 3 + r.τ ^ 4)
        linarith
      -- Advance the exponential bound
      have hexp1 : 1 + (K₀ + 1) * r.τ ≤ Real.exp ((K₀ + 1) * r.τ) := by
        linarith [Real.add_one_le_exp ((K₀ + 1) * r.τ)]
      have h1_exp : 1 ≤ Real.exp ((K₀ + 1) * (((n + 1 : ℕ) : ℝ) * r.τ)) :=
        Real.one_le_exp (mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hτ.le))
      have hcast : ((n + 1 : ℕ) : ℝ) * r.τ = (n : ℝ) * r.τ + r.τ := by push_cast; ring
      have hexp_mul : Real.exp ((K₀ + 1) * r.τ) * Real.exp ((K₀ + 1) * ((n : ℝ) * r.τ)) =
          Real.exp ((K₀ + 1) * (((n + 1 : ℕ) : ℝ) * r.τ)) := by
        rw [← Real.exp_add, hcast]; congr 1; ring
      calc r.m.l2NormSq (r.e (n + 1))
          ≤ (1 + (K₀ + 1) * r.τ) * r.m.l2NormSq (r.e n) +
            B * r.τ * (r.m.h ^ 3 + r.τ ^ 4) := hstep
        _ ≤ Real.exp ((K₀ + 1) * r.τ) *
            (Real.exp ((K₀ + 1) * ((n : ℝ) * r.τ)) *
              (p.C₀ * r.m.h ^ 3 + B * ((n : ℝ) * r.τ) * (r.m.h ^ 3 + r.τ ^ 4))) +
            Real.exp ((K₀ + 1) * (((n + 1 : ℕ) : ℝ) * r.τ)) *
              (B * r.τ * (r.m.h ^ 3 + r.τ ^ 4)) := by
            have hadd_nn : 0 ≤ B * r.τ * (r.m.h ^ 3 + r.τ ^ 4) :=
              mul_nonneg (mul_nonneg hB_nn hτ.le)
                (add_nonneg (pow_nonneg hm_h.le 3) (pow_nonneg hτ.le 4))
            exact add_le_add
              (mul_le_mul hexp1 hprev hl2_nn (Real.exp_pos _).le)
              (le_mul_of_one_le_left hadd_nn h1_exp)
        _ = Real.exp ((K₀ + 1) * (((n + 1 : ℕ) : ℝ) * r.τ)) *
            (p.C₀ * r.m.h ^ 3 + B * (((n + 1 : ℕ) : ℝ) * r.τ) * (r.m.h ^ 3 + r.τ ^ 4)) := by
            rw [← mul_assoc, hexp_mul, hcast]; ring
  -- Evaluate at n = N
  have hN := hind r.N le_rfl
  have hexpN : Real.exp ((K₀ + 1) * ((r.N : ℝ) * r.τ)) ≤ Real.exp ((K₀ + 1) * p.T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left r.final_time (by linarith))
  have hsumN : p.C₀ * r.m.h ^ 3 + B * ((r.N : ℝ) * r.τ) * (r.m.h ^ 3 + r.τ ^ 4)
      ≤ (p.C₀ + B * p.T) * (r.m.h ^ 3 + r.τ ^ 4) := by
    have h1 : B * ((r.N : ℝ) * r.τ) ≤ B * p.T := mul_le_mul_of_nonneg_left r.final_time hB_nn
    nlinarith [p.C₀_nonneg, pow_pos hτ 4, hB_nn, p.T_pos, pow_pos hm_h 3]
  have hfin : r.m.l2NormSq (r.e r.N) ≤
      Real.exp ((K₀ + 1) * p.T) * (p.C₀ + B * p.T) * (r.m.h ^ 3 + r.τ ^ 4) := by
    calc r.m.l2NormSq (r.e r.N)
        ≤ Real.exp ((K₀ + 1) * ((r.N : ℝ) * r.τ)) *
          (p.C₀ * r.m.h ^ 3 + B * ((r.N : ℝ) * r.τ) * (r.m.h ^ 3 + r.τ ^ 4)) := hN
      _ ≤ Real.exp ((K₀ + 1) * p.T) * ((p.C₀ + B * p.T) * (r.m.h ^ 3 + r.τ ^ 4)) :=
          mul_le_mul hexpN hsumN
            (add_nonneg (mul_nonneg p.C₀_nonneg (pow_nonneg hm_h.le 3))
              (mul_nonneg (mul_nonneg hB_nn (mul_nonneg (Nat.cast_nonneg _) hτ.le))
                (add_nonneg (pow_nonneg hm_h.le 3) (pow_nonneg hτ.le 4))))
            (Real.exp_pos _).le
      _ = Real.exp ((K₀ + 1) * p.T) * (p.C₀ + B * p.T) * (r.m.h ^ 3 + r.τ ^ 4) := by ring
  have hC_le : Real.exp ((K₀ + 1) * p.T) * (p.C₀ + B * p.T) ≤ M + 1 := by
    have : 0 ≤ Real.exp ((K₀ + 1) * p.T) * (p.C₀ + B * p.T) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg p.C₀_nonneg (mul_nonneg hB_nn p.T_pos.le))
    dsimp [M]; linarith
  exact hfin.trans (mul_le_mul_of_nonneg_right hC_le
    (add_nonneg (pow_nonneg hm_h.le 3) (pow_nonneg hτ.le 4)))
