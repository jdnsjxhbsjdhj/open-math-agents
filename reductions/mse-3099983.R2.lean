import OMAStatements.S_mse_3099983
import Mathlib

/-!
# Simultaneously adjoining a row and a column by a quartic test

Start with a positive 4×4 grid. Write F(X)=∏(X+y) over its columns,
G(X)=∏(X−x) over its rows. Seek two new labels a,b such that

    (X+b) F(X) − (X−a) G(X) = S (X²+tX+r)².

H1 is the projected search: for each core there is just one rational
variable t, with a polynomial equation of degree at most four, a
square-class test and nondegeneracy checks. The exceptional chart VZ=0
is not needed for sufficiency. H2, proved here, gives the nine remaining
squares from the identity and clears the rational denominators.
No claim is made that all grids admit such a presentation.
-/
-- Credit: @erubboli
namespace OMA.R_mse_3099983_R2
open Finset OMA.S_mse_3099983

/-- Search among 4×4 cores by a one-variable test, not a height bound on either new line. -/
def H1 : Prop :=
  ∃ (A B : Finset ℚ) (f g : ℕ → ℚ), A.card = 4 ∧ B.card = 4 ∧
    (∀ x ∈ A, ∀ y ∈ B, 0 < x+y ∧ IsSquare (x+y)) ∧
    (∀ X : ℚ, (∏ y ∈ B, (X+y)) = X^4+f 3*X^3+f 2*X^2+f 1*X+f 0) ∧
    (∀ X : ℚ, (∏ x ∈ A, (X-x)) = X^4+g 3*X^3+g 2*X^2+g 1*X+g 0) ∧
    let e := fun i => f i-g i
    let D := e 3
    let c := fun i => D*((if i=0 then 0 else e (i-1))-D*g i) + e i*(D*g 3-e 2)
    let u := fun i => D*g i-g 3*e i
    let v := fun i => 2*e i
    ∃ t : ℚ,
      let U := u 2 + v 2*t - D*t^2
      let V := c 2*t - c 1
      let Z := u 1 + v 1*t - t*U
      let L := c 2*(u 1 + v 1*t) - c 1*U
      let S := V/Z
      let b := ((2*t-g 3)*S - e 2 + D*g 3)/D
      let a := S-D-b
      D ≠ 0 ∧ V ≠ 0 ∧ Z ≠ 0 ∧ L^2 = 4*D*V*((u 0+v 0*t)*V+c 0*Z) ∧
      IsSquare S ∧ a ∉ A ∧ b ∉ B ∧ -a ∉ B

/-- A square polynomial difference supplies both missing lines at once.
This completion principle does not require a specific formula for its square root. -/
def H2 : Prop :=
  ∀ (A B : Finset ℚ) (a b : ℚ), A.card = 4 → B.card = 4 →
    (∀ x ∈ A, ∀ y ∈ B, 0 < x+y ∧ IsSquare (x+y)) → a ∉ A → b ∉ B → -a ∉ B →
    (∀ X : ℚ, IsSquare ((X+b)*(∏ y ∈ B, (X+y)) - (X-a)*(∏ x ∈ A, (X-x)))) →
    ∃ U V : Finset ℕ, U.card = 5 ∧ V.card = 5 ∧ SquareAdditive U V

-- Shortening by @science-prince of @gearashi's rational lifting argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d86d24b1eeaa82fe42b749b3c606886efa048ee/proofs/mse-3099983.R1.H2.lean#L9-L47 (via LTS Wiki)
private theorem scale (S : Finset ℚ) : ∃ (d : ℚ) (f : ℚ → ℕ), d ≠ 0 ∧
    ∀ x ∈ S, 0 ≤ x → (f x : ℚ) = d^2*x := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℕ) S Rat.toNNRat
  choose! g hg using h
  refine ⟨d.1,fun x => d.1*g x,by exact_mod_cast (nonZeroDivisors.coe_ne_zero d),?_⟩
  intro x hx hpos
  have e := congrArg ((↑) : ℚ≥0 → ℚ) (hg x hx)
  simp [nsmul_eq_mul, Rat.coe_toNNRat x hpos] at e
  push_cast
  rw [e]
  ring

lemma lift_grid (A B : Finset ℚ) (hA : A.Nonempty)
    (grid : ∀ x ∈ A, ∀ y ∈ B, IsSquare (x+y)) :
    ∃ U V : Finset ℕ, U.card = A.card ∧ V.card = B.card ∧ SquareAdditive U V := by
  let m := A.min' hA
  let U := A.image (· - m)
  let V := B.image (· + m)
  obtain ⟨d,f,hd,h⟩ := scale (U ∪ V)
  have hf (x) (hx : x ∈ U ∪ V) := h x hx (by
    rcases mem_union.mp hx with hu | hv
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      exact sub_nonneg.mpr (A.min'_le _ ha)
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      simpa [add_comm] using (grid m (A.min'_mem hA) b hb).nonneg)
  have inj : Set.InjOn f (↑(U ∪ V) : Set ℚ) := by
    intro x hx y hy e
    exact mul_left_cancel₀ (pow_ne_zero 2 hd)
      (by simpa only [← hf x hx, ← hf y hy] using congrArg Nat.cast e)
  refine ⟨U.image f,V.image f,?_,?_,?_⟩
  · rw [card_image_of_injOn (inj.mono (by simp))]
    exact card_image_of_injective _ sub_left_injective
  · rw [card_image_of_injOn (inj.mono (by simp))]
    exact card_image_of_injective _ (add_left_injective m)
  · simp only [SquareAdditive, U, V, forall_mem_image]
    intro x hx y hy
    apply Rat.isSquare_natCast_iff.mp
    rw [Nat.cast_add, hf _ (by simp [U,hx]),
      hf _ (by simp [V,hy]), ← mul_add, sub_add_add_cancel]
    exact (IsSquare.sq d).mul (grid x hx y hy)

lemma cancel_square {x y : ℚ} (h : IsSquare (x*y)) (s : IsSquare y) (ny : y ≠ 0) :
    IsSquare x := by simpa [ny] using h.div s

lemma prod_square (A : Finset ℚ) (f : ℚ → ℚ) (h : ∀ x ∈ A, IsSquare (f x)) :
    IsSquare (∏ x ∈ A, f x) := prod_induction f IsSquare (fun _ _ => IsSquare.mul) (by exact ⟨1,by norm_num⟩) h

theorem completion : H2 := by
  intro A B a b ca cb grid na nb nonzero certificate
  have row (x : ℚ) (hx : x ∈ A) : IsSquare (x+b) := by
    have c := certificate x
    rw [prod_eq_zero hx (sub_self x),mul_zero,sub_zero] at c
    exact cancel_square c (prod_square _ _ (fun y hy => (grid x hx y hy).2))
      (prod_ne_zero_iff.mpr (fun y hy => (grid x hx y hy).1.ne'))
  have col (y : ℚ) (hy : y ∈ B) : IsSquare (a+y) := by
    have c := certificate (-y)
    have sign : (∏ x ∈ A, (-y-x)) = ∏ x ∈ A, (x+y) := by
      simp_rw [show ∀ x : ℚ, -y-x = -(x+y) by intro x; ring]
      rw [prod_neg,ca]; norm_num
    rw [prod_eq_zero hy (neg_add_cancel y),mul_zero,zero_sub,← neg_mul,
        show -(-y-a) = a+y by ring,sign] at c
    exact cancel_square c (prod_square _ _ (fun x hx => (grid x hx y hy).2))
      (prod_ne_zero_iff.mpr (fun x hx => (grid x hx y hy).1.ne'))
  have corner : IsSquare (a+b) := by
    have c := certificate a
    rw [sub_self,zero_mul,sub_zero] at c
    apply cancel_square c (prod_square B _ col)
    exact prod_ne_zero_iff.mpr (fun y hy e => nonzero ((show y = -a by linarith) ▸ hy))
  have all : ∀ x ∈ insert a A, ∀ y ∈ insert b B, IsSquare (x+y) := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · exact corner
    · exact col _ hy
    · exact row _ hx
    · exact (grid x hx y hy).2
  obtain ⟨U,V,cu,cv,g⟩ := lift_grid _ _ (insert_nonempty _ _) all
  rw [card_insert_of_notMem na,ca] at cu
  rw [card_insert_of_notMem nb,cb] at cv
  exact ⟨U,V,cu,cv,g⟩

/-- Projective elimination of the three lower coefficients. The two
linear equations recover the constant term r and reciprocal scale Z/V;
the last coefficient is precisely the quartic test. -/
lemma lower_coefficients (D t u₀ u₁ u₂ v₀ v₁ v₂ c₀ c₁ c₂ : ℚ) :
    let U := u₂ + v₂*t - D*t^2
    let V := c₂*t - c₁
    let Z := u₁ + v₁*t - t*U
    let L := c₂*(u₁ + v₁*t) - c₁*U
    let S := V/Z
    let r := L/(2*D*V)
    D ≠ 0 → V ≠ 0 → Z ≠ 0 → L^2 = 4*D*V*((u₀+v₀*t)*V+c₀*Z) →
    D*S*r^2 = c₀+S*(u₀+v₀*t) ∧ D*S*(2*t*r) = c₁+S*(u₁+v₁*t) ∧
      D*S*(t^2+2*r) = c₂+S*(u₂+v₂*t) := by
  intro U V Z L S r hD hV hZ poly
  have e : L = U*V + c₂*Z := by unfold L V Z; ring
  have e' : t*L = c₁*Z + V*(u₁+v₁*t) := by unfold L V Z; ring
  unfold S r
  refine ⟨?_,?_,?_⟩
  · field_simp
    linear_combination poly
  · field_simp
    linear_combination e'
  · field_simp
    unfold U at e
    linear_combination e

set_option maxHeartbeats 1500000 in
lemma pencil (f g : ℕ → ℚ) (t S r b : ℚ) :
    let e := fun i => f i-g i
    let D := e 3
    let c := fun i => D*((if i=0 then 0 else e (i-1))-D*g i) + e i*(D*g 3-e 2)
    let u := fun i => D*g i-g 3*e i
    let v := fun i => 2*e i
    let a := S-D-b
    D ≠ 0 → D*b = (2*t-g 3)*S - e 2 + D*g 3 →
    D*S*r^2 = c 0+S*(u 0+v 0*t) → D*S*(2*t*r) = c 1+S*(u 1+v 1*t) →
    D*S*(t^2+2*r) = c 2+S*(u 2+v 2*t) →
    ∀ X : ℚ, (X+b)*(X^4+f 3*X^3+f 2*X^2+f 1*X+f 0) -
      (X-a)*(X^4+g 3*X^3+g 2*X^2+g 1*X+g 0) = S*(X^2+t*X+r)^2 := by
  intro e D c u v a hD hb h₀ h₁ h₂ X
  apply mul_left_cancel₀ hD
  dsimp [c,u,v,a,D,e] at h₀ h₁ h₂ hb ⊢
  linear_combination ((f 3-g 3)*X^3+(f 2-g 2)*X^2+(f 1-g 1)*X+(f 0-g 0))*hb - h₀ - X*h₁ - X^2*h₂

theorem main : H1 → H2 → type_of% @OMA.S_mse_3099983.main := by
  rintro ⟨A,B,f,g,ca,cb,grid,eqF,eqG,core⟩ finish
  let e := fun i => f i-g i
  let D := e 3
  let c := fun i => D*((if i=0 then 0 else e (i-1))-D*g i) + e i*(D*g 3-e 2)
  let u := fun i => D*g i-g 3*e i
  let v := fun i => 2*e i
  obtain ⟨t,h⟩ := core
  let U := u 2 + v 2*t - D*t^2
  let V := c 2*t - c 1
  let Z := u 1 + v 1*t - t*U
  let L := c 2*(u 1 + v 1*t) - c 1*U
  let S := V/Z
  let r := L/(2*D*V)
  let b := ((2*t-g 3)*S - e 2 + D*g 3)/D
  let a := S-D-b
  obtain ⟨hD,hV,hZ,poly,sq,na,nb,nz⟩ := h
  obtain ⟨h₀,h₁,h₂⟩ := lower_coefficients D t (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
    (c 0) (c 1) (c 2) hD hV hZ poly
  refine finish A B a b ca cb grid na nb nz ?_
  intro X
  have hb : D*b = (2*t-g 3)*S - e 2 + D*g 3 := mul_div_cancel₀ _ hD
  rw [eqF,eqG,pencil f g t S r b hD hb h₀ h₁ h₂ X]
  exact sq.mul (IsSquare.sq _)

end OMA.R_mse_3099983_R2
