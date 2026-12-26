import OMAReductions.R_oeis_a293462_R2

-- Credit: @kumagi
/-!
# Two scalar obstructions for a perfect-power Hankel border

Source: https://oeis.org/A293462. For B = A n, write b and d for
the new column (above the diagonal) and diagonal entry at order n+1.
If the golden eigenvalues first appear at this border, normalize both
eigenvectors at their last coordinate. A divided difference eliminates
the irrational roots, giving the linear system (B²-B-I)x=b and the
two scalar constraints b·x=-1 and b·Bx=d-1.
-/
namespace OMA.R_oeis_a293462_R2_H2_R1
open OMA.S_oeis_a293462 Polynomial Matrix Real
open scoped goldenRatio

/-- A single finite anchor. -/
def H1 : Prop := (A 10000).charpoly.eval φ ≠ 0

/-- At ordinary borders, the second moment must avoid -1. -/
def H2 : Prop := ∀ n : ℕ, 10000 ≤ n → ¬ IsPerfectPower (2*(n+1)) →
    let b := fun i : Fin n => A (n+1) i.castSucc (Fin.last n)
    ∀ x : Fin n → ℝ, A n *ᵥ (A n *ᵥ x) - A n *ᵥ x - x = b →
      b ⬝ᵥ x = -1 → b ⬝ᵥ (A n *ᵥ x) ≠ -1

/-- At perfect-power borders, the second moment must avoid zero. -/
def H3 : Prop := ∀ n : ℕ, 10000 ≤ n → IsPerfectPower (2*(n+1)) →
    let b := fun i : Fin n => A (n+1) i.castSucc (Fin.last n)
    ∀ x : Fin n → ℝ, A n *ᵥ (A n *ᵥ x) - A n *ᵥ x - x = b →
      b ⬝ᵥ x = -1 → b ⬝ᵥ (A n *ᵥ x) ≠ 0

theorem coordinates (P : ℤ[X]) :
    ∃ a b : ℤ, (P.map (Int.castRingHom ℝ)).eval φ = a + b * φ ∧
      (P.map (Int.castRingHom ℝ)).eval ψ = a + b * ψ := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨a,0,by simp, by simp⟩
  | add p q ih jh =>
    obtain ⟨a,b,h,k⟩ := ih
    obtain ⟨c,d,l,m⟩ := jh
    refine ⟨a+c,b+d,?_,?_⟩ <;> simp [h,k,l,m] <;> ring
  | monomial n a ih =>
    obtain ⟨b,c,h,k⟩ := ih
    refine ⟨c,b+c,?_,?_⟩
    · rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.eval_mul, h, map_X, eval_X]
      push_cast
      linear_combination (c : ℝ) * Real.goldenRatio_sq
    · rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.eval_mul, k, map_X, eval_X]
      push_cast
      linear_combination (c : ℝ) * Real.goldenConj_sq

theorem vanish {r : ℝ} (h : Irrational r) (a b : ℤ) :
    (a:ℝ) + b*r = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro e
    by_cases hb : b = 0
    · simp [hb] at e
      exact ⟨e,hb⟩
    · exfalso
      apply h.ne_rational (-a) b
      rw [eq_div_iff (by exact_mod_cast hb)]
      push_cast
      linarith
  · rintro ⟨rfl,rfl⟩
    simp

theorem conjugate (n : ℕ) :
    (A n).charpoly.eval φ = 0 ↔ (A n).charpoly.eval ψ = 0 := by
  classical
  let M : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => if IsPerfectPower (i.val+j.val+2) then 1 else 0
  have e : M.map (Int.castRingHom ℝ) = A n := by
    ext i j
    simp only [M, A, Matrix.map_apply, Matrix.of_apply]
    split <;> simp
  obtain ⟨a,b,h,k⟩ := coordinates M.charpoly
  rw [← e, Matrix.charpoly_map, h, k, vanish goldenRatio_irrational, vanish goldenConj_irrational]

theorem root_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    M.charpoly.eval t = 0 ↔ ∃ v : Fin n → ℝ, v ≠ 0 ∧ M *ᵥ v = t • v := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  have scal : Matrix.scalar (Fin n) t = t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  simp only [scal, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem split_vec {n : ℕ} (v : Fin (n+1) → ℝ) (t : ℝ) :
    let u := fun i : Fin n => v i.castSucc
    let b := fun i : Fin n => A (n+1) i.castSucc (Fin.last n)
    let d := A (n+1) (Fin.last n) (Fin.last n)
    A (n+1) *ᵥ v = t • v ↔
      A n *ᵥ u + v (Fin.last n) • b = t • u ∧
      b ⬝ᵥ u + d * v (Fin.last n) = t * v (Fin.last n) := by
  intro u b d
  have sym (i : Fin n) : A (n+1) (Fin.last n) i.castSucc = b i := by
    simp [A,b]
    split_ifs with a c c <;> first | rfl | exact False.elim (by grind)
  have top (i : Fin n) : (A (n+1) *ᵥ v) i.castSucc =
      (A n *ᵥ u + v (Fin.last n) • b) i := by
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm _ (v (Fin.last n))]
    rfl
  have bot : (A (n+1) *ᵥ v) (Fin.last n) = b ⬝ᵥ u + d * v (Fin.last n) := by
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp_rw [sym]
    rfl
  constructor
  · intro e
    refine ⟨funext fun i => ?_, ?_⟩
    · rw [← top, e]; rfl
    · rw [← bot, e]; rfl
  · rintro ⟨h,k⟩
    funext i
    induction i using Fin.lastCases with
    | last => rw [bot, k]; rfl
    | cast i => rw [top, h]; rfl

theorem normalized {n : ℕ} {t : ℝ}
    (prev : (A n).charpoly.eval t ≠ 0) (here : (A (n+1)).charpoly.eval t = 0) :
    let b := fun i : Fin n => A (n+1) i.castSucc (Fin.last n)
    let d := A (n+1) (Fin.last n) (Fin.last n)
    ∃ u, A n *ᵥ u = t • u - b ∧ b ⬝ᵥ u = t-d := by
  intro b d
  obtain ⟨v,hv,ev⟩ := (root_iff _ _).mp here
  have nz : v (Fin.last n) ≠ 0 := by
    intro z
    have top := ((split_vec v t).mp ev).1
    rw [z, zero_smul, add_zero] at top
    apply prev
    refine (root_iff _ _).mpr ⟨_, ?_, top⟩
    intro h
    apply hv
    funext i
    induction i using Fin.lastCases with
    | last => exact z
    | cast i => exact congrFun h i
  let w := (v (Fin.last n))⁻¹ • v
  have hw : A (n+1) *ᵥ w = t • w := by
    unfold w
    rw [mulVec_smul, ev, smul_comm]
  have one : w (Fin.last n) = 1 := inv_mul_cancel₀ nz
  obtain ⟨a,c⟩ := (split_vec w t).mp hw
  rw [one, one_smul] at a
  rw [one, mul_one, mul_one] at c
  exact ⟨_, eq_sub_iff_add_eq.mpr a, eq_sub_iff_add_eq.mpr c⟩

/-- Eliminate the normalized vectors at the two conjugate roots. -/
theorem eliminate {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {b u v : Fin n → ℝ} {d : ℝ}
    (hu : B *ᵥ u = φ • u - b) (su : b ⬝ᵥ u = φ-d)
    (hv : B *ᵥ v = ψ • v - b) (sv : b ⬝ᵥ v = ψ-d) :
    ∃ x, B *ᵥ (B *ᵥ x) - B *ᵥ x - x = b ∧ b ⬝ᵥ x = -1 ∧ b ⬝ᵥ (B *ᵥ x) = d-1 := by
  have ne : φ - ψ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans goldenConj_neg goldenRatio_pos))
  refine ⟨(φ - ψ)⁻¹ • (v-u), ?_, ?_, ?_⟩
  · rw [mulVec_smul, mulVec_smul, ← smul_sub, ← smul_sub]
    simp only [mulVec_sub, mulVec_smul, hu, hv]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    apply (mul_right_injective₀ ne)
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ ne, one_mul]
    linear_combination v i * goldenConj_sq - u i * goldenRatio_sq
  · rw [dotProduct_smul, dotProduct_sub, sv, su, smul_eq_mul]
    field_simp
    ring
  · rw [mulVec_smul, mulVec_sub, hv, hu, dotProduct_smul, dotProduct_sub,
      dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, sv, su]
    simp only [smul_eq_mul]
    field_simp
    linear_combination goldenConj_sq - goldenRatio_sq

/-- The diagnostic is exact. A solution of the three equations also
constructs an eigenvector at the next order, even without an anchor. -/
theorem reconstruct {n : ℕ} :
    let b := fun i : Fin n => A (n+1) i.castSucc (Fin.last n)
    let d := A (n+1) (Fin.last n) (Fin.last n)
    ∀ x : Fin n → ℝ, A n *ᵥ (A n *ᵥ x) - A n *ᵥ x - x = b →
      b ⬝ᵥ x = -1 → b ⬝ᵥ (A n *ᵥ x) = d-1 →
      (A (n+1)).charpoly.eval φ = 0 := by
  intro b d x h e f
  let u := ψ • x - A n *ᵥ x
  have a : A n *ᵥ u + b = φ • u := by
    unfold u
    rw [mulVec_sub, mulVec_smul, ← h]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (A n *ᵥ x) i * goldenRatio_add_goldenConj -
      x i * goldenRatio_mul_goldenConj
  have c : b ⬝ᵥ u + d = φ := by
    unfold u
    rw [dotProduct_sub, dotProduct_smul, e, f, smul_eq_mul]
    linarith [goldenRatio_add_goldenConj]
  let v : Fin (n+1) → ℝ := Fin.snoc u 1
  have last : v (Fin.last n) = 1 := Fin.snoc_last _ _
  have top : (fun i : Fin n => v i.castSucc) = u := funext fun i => Fin.snoc_castSucc _ _ i
  apply (root_iff _ _).mpr
  refine ⟨v, ?_, (split_vec v φ).mpr ?_⟩
  · intro z
    rw [z] at last
    exact zero_ne_one last
  · rw [top, last, one_smul, mul_one, mul_one]
    exact ⟨a,c⟩

theorem border_iff {n : ℕ} (prev : (A n).charpoly.eval φ ≠ 0) :
    let b := fun i : Fin n => A (n+1) i.castSucc (Fin.last n)
    let d := A (n+1) (Fin.last n) (Fin.last n)
    (A (n+1)).charpoly.eval φ = 0 ↔
      ∃ x : Fin n → ℝ, A n *ᵥ (A n *ᵥ x) - A n *ᵥ x - x = b ∧
        b ⬝ᵥ x = -1 ∧ b ⬝ᵥ (A n *ᵥ x) = d-1 := by
  intro b d
  constructor
  · intro here
    obtain ⟨u,h,s⟩ := normalized prev here
    obtain ⟨v,k,t⟩ := normalized ((conjugate n).not.mp prev) ((conjugate (n+1)).mp here)
    exact eliminate h s k t
  · rintro ⟨x,h,s,t⟩
    exact reconstruct x h s t

/-- At a regular order there is exactly one candidate for the scalar tests. -/
theorem unique_candidate {n : ℕ} (prev : (A n).charpoly.eval φ ≠ 0)
    (b : Fin n → ℝ) :
    ∃! x : Fin n → ℝ, A n *ᵥ (A n *ᵥ x) - A n *ᵥ x - x = b := by
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (A n).mulVecLin.comp (A n).mulVecLin - (A n).mulVecLin - LinearMap.id
  have zero {t : ℝ} (ht : (A n).charpoly.eval t ≠ 0)
      (v : Fin n → ℝ) (ev : A n *ᵥ v = t • v) : v = 0 := by
    by_contra nz
    exact ht ((root_iff _ _).mpr ⟨v,nz,ev⟩)
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x h
    change A n *ᵥ (A n *ᵥ x) - A n *ᵥ x - x = 0 at h
    apply zero ((conjugate n).not.mp prev)
    apply sub_eq_zero.mp
    apply zero prev
    rw [mulVec_sub, mulVec_smul]
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination hi - (A n *ᵥ x) i * goldenRatio_add_goldenConj +
      x i * goldenRatio_mul_goldenConj
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp inj) b
  exact ⟨x,hx,fun y hy => inj (Eq.trans hy hx.symm)⟩

theorem propagate (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    ∀ n : ℕ, 10000 ≤ n → (A n).charpoly.eval φ ≠ 0 := by
  classical
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h₁
  | succ n hn ih =>
    intro h
    obtain ⟨x,eq,s,t⟩ := (border_iff ih).mp h
    have idx : (Fin.last n).val + (Fin.last n).val + 2 = 2*(n+1) := by
      simp only [Fin.val_last]
      omega
    by_cases hd : IsPerfectPower (2*(n+1))
    · have d : A (n+1) (Fin.last n) (Fin.last n) = 1 := by
        change (if IsPerfectPower _ then (1:ℝ) else 0) = _
        exact if_pos (idx.symm ▸ hd)
      rw [d, sub_self] at t
      exact h₃ n hn hd x eq s t
    · have d : A (n+1) (Fin.last n) (Fin.last n) = 0 := by
        change (if IsPerfectPower _ then (1:ℝ) else 0) = _
        exact if_neg (idx.symm ▸ hd)
      rw [d, zero_sub] at t
      exact h₂ n hn hd x eq s t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a293462_R2.H2 := by
  classical
  intro h₁ h₂ h₃ n hn _ hd
  let M : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => if IsPerfectPower (i.val+j.val+2) then 1 else 0
  change (X^2-(X+1) : ℤ[X]) ∣ M.charpoly at hd
  have e : M.map (Int.castRingHom ℝ) = A n := by
    ext i j
    simp only [M,A,Matrix.map_apply,Matrix.of_apply]
    split <;> simp
  apply propagate h₁ h₂ h₃ n hn.le
  obtain ⟨q,hq⟩ := hd
  rw [← e, Matrix.charpoly_map, hq]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_add, Polynomial.map_one, eval_mul, eval_sub, eval_add, eval_pow,
    eval_X, eval_one, goldenRatio_sq, sub_self, zero_mul]


end OMA.R_oeis_a293462_R2_H2_R1
