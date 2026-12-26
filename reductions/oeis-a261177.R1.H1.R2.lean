import OMAReductions.R_oeis_a261177_R1
import Mathlib

/-!
# Orthogonal projections and an exchange test for Delacorte grids

Read each label's row and column as two maps to Fin n. Each map is a
balanced partition. They are orthogonal when each pair of fibers meets
in one label. The two ordered energies add to the ordered board score.

Search first for a partition x of energy strictly above the record T.
For each fiber of x, sort the divisor weights against squared centered
coordinates to bound the energy available to any partner y. The price
test is the dual form of these independent assignment bounds. It can
discard x before y is chosen. For surviving x only partners optimal
against x need be considered, and x must likewise be optimal against y.

The remaining steps ask for an improving exchange in any such pair
above the record, allowing a tie only if the first energy increases.
The cost of the test for a single exchange is linear in the number of
labels. We prove that a lexicographically extremal pair fails this test.
The two ranges separate the small orders from sides 10 through 13.

Source: https://oeis.org/A261177
Credit: @winsid96. The one-axis totient calculation below comes from
@damred, PR #315290. See also @TheBeems, desk note #2510841.
-/

namespace OMA.R_oeis_a261177_R1_H1_R2

open Finset

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 9 →
  let I := Fin (n*n)
  let g (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let E (z : I → Fin n) : ℤ := ∑ i, ∑ j, g i j * ((z i).val - ((z j).val : ℤ))^2
  let D := Fin (n*n/2+1)
  let w (d : D) (i : I) : ℤ := if d.val ∣ i.val+1 then 1 else 0
  let W (i : I) : ℤ := ∑ d, (Nat.totient d.val : ℤ) * (∑ j, w d j) * w d i
  let C (z : I → Fin n) (a b : I) : ℤ := ∑ j, if j = a ∨ j = b then 0 else
    (g a j - g b j) * (((z a).val - ((z j).val : ℤ))^2 - ((z b).val - ((z j).val : ℤ))^2)
  let ok (x y : I → Fin n) := Function.Bijective (fun i => (x i,y i))
  let T : ℤ := ([0, 0, 10, 180, 1392, 6149, 21350, 57192, 137617, 298864, 593378, 1101739, 1936342, 3216080] : List ℕ).getD n 0
  ∀ x y, ok x y → E y ≤ E x → T < E x →
    (∀ z, ok z y → E z ≤ E x) → (∀ z, ok x z → E z ≤ E y) →
    (∀ (u : I → ℤ) (p : Fin n × Fin n → ℤ),
      (∀ i (t : Fin n), W i * (2*(t.val : ℤ) - n + 1)^2 ≤ u i + p (x i,t)) →
      4*T < 2*E x + (∑ i, u i) + ∑ t, p t) →
    2*T < E x + E y →
    ∃ a b, C x a b + C y a b < 0 ∨
      (C x a b + C y a b = 0 ∧ C x a b < 0)

def H2 : Prop := ∀ n : ℕ, 10 ≤ n → n ≤ 13 →
  let I := Fin (n*n)
  let g (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let E (z : I → Fin n) : ℤ := ∑ i, ∑ j, g i j * ((z i).val - ((z j).val : ℤ))^2
  let D := Fin (n*n/2+1)
  let w (d : D) (i : I) : ℤ := if d.val ∣ i.val+1 then 1 else 0
  let W (i : I) : ℤ := ∑ d, (Nat.totient d.val : ℤ) * (∑ j, w d j) * w d i
  let C (z : I → Fin n) (a b : I) : ℤ := ∑ j, if j = a ∨ j = b then 0 else
    (g a j - g b j) * (((z a).val - ((z j).val : ℤ))^2 - ((z b).val - ((z j).val : ℤ))^2)
  let ok (x y : I → Fin n) := Function.Bijective (fun i => (x i,y i))
  let T : ℤ := ([0, 0, 10, 180, 1392, 6149, 21350, 57192, 137617, 298864, 593378, 1101739, 1936342, 3216080] : List ℕ).getD n 0
  ∀ x y, ok x y → E y ≤ E x → T < E x →
    (∀ z, ok z y → E z ≤ E x) → (∀ z, ok x z → E z ≤ E y) →
    (∀ (u : I → ℤ) (p : Fin n × Fin n → ℤ),
      (∀ i (t : Fin n), W i * (2*(t.val : ℤ) - n + 1)^2 ≤ u i + p (x i,t)) →
      4*T < 2*E x + (∑ i, u i) + ∑ t, p t) →
    2*T < E x + E y →
    ∃ a b, C x a b + C y a b < 0 ∨
      (C x a b + C y a b = 0 ∧ C x a b < 0)

/-- If a symmetric matrix is supported on two rows and their columns and
vanishes on their intersection, those two row sums determine the total. -/
theorem cross_sum {I : Type*} [Fintype I] [DecidableEq I] (a b : I) (hne : a ≠ b)
    (f : I → I → ℤ) (symm : ∀ i j, f i j = f j i)
    (off : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → f i j = 0)
    (aa : f a a = 0) (bb : f b b = 0) (ab : f a b = 0) :
    (∑ i, ∑ j, f i j) = 2 * ∑ j, (f a j + f b j) := by
  have ba : f b a = 0 := (symm b a).trans ab
  let R (i j : I) := (if i = a then f a j else 0) + (if i = b then f b j else 0)
  have h (i j : I) : f i j = R i j + R j i := by
    by_cases ia : i = a
    · subst i
      by_cases ja : j = a
      · subst j; simp [R, aa, hne]
      by_cases jb : j = b
      · subst j; simp [R, ab, ba, hne, hne.symm]
      simp [R, ja, jb, hne]
    by_cases ib : i = b
    · subst i
      by_cases ja : j = a
      · subst j; simp [R, ab, ba, hne, hne.symm]
      by_cases jb : j = b
      · subst j; simp [R, bb, hne.symm]
      simp [R, ja, jb, hne.symm]
    by_cases ja : j = a
    · subst j; simpa [R, ia, ib, hne] using symm i a
    by_cases jb : j = b
    · subst j; simpa [R, ia, ib, hne.symm] using symm i b
    simp [R, ia, ib, ja, jb, off i j ia ib ja jb]
  have r : (∑ j, ∑ i, R i j) = ∑ j, (f a j + f b j) := by simp [R, sum_add_distrib]
  calc
    _ = (∑ i, ∑ j, R i j) + (∑ i, ∑ j, R j i) := by
      simp_rw [h, sum_add_distrib]
    _ = _ := by rw [sum_comm (f := R), r, two_mul]

/-- Compute a two-label exchange from two incident rows only. -/
theorem exchange {I : Type*} [Fintype I] [DecidableEq I] (g : I → I → ℤ)
    (hs : ∀ i j, g i j = g j i) (x : I → ℤ) (a b : I) :
    let E (z : I → ℤ) := ∑ i, ∑ j, g i j * (z i - z j)^2
    E x - E (x ∘ Equiv.swap a b) =
      2 * ∑ j, if j = a ∨ j = b then 0 else
        (g a j - g b j) * ((x a - x j)^2 - (x b - x j)^2) := by
  dsimp only
  by_cases h : a = b
  · subst b; simp
  let d (i j : I) := g i j * (x i - x j)^2 -
    g i j * (x (Equiv.swap a b i) - x (Equiv.swap a b j))^2
  have symm (i j) : d i j = d j i := by unfold d; rw [hs i j]; ring
  have ab : d a b = 0 := by simp [d]; ring
  have aa (i) : d i i = 0 := by simp [d]
  have off (i j) (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) : d i j = 0 := by
    simp [d, Equiv.swap_apply_of_ne_of_ne ia ib, Equiv.swap_apply_of_ne_of_ne ja jb]
  simp only [← sum_sub_distrib, Function.comp_apply]
  rw [cross_sum a b h d symm off (aa a) (aa b) ab]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases ja : j = a
  · subst j; simp [aa, (symm b a).trans ab]
  by_cases jb : j = b
  · subst j; simp [aa, ab]
  simp [d, ja, jb, Equiv.swap_apply_of_ne_of_ne ja jb]
  ring

-- Source: reductions/oeis-a261177.R1.H1.R1.H4.R1.lean, PR #315290.
-- Credit: @damred for variance through radial_majorant.
section
variable {I D : Type*} [Fintype I] [Fintype D]

theorem variance (w x : I → ℤ) :
    (∑ i, ∑ j, w i * w j * (x i - x j)^2) =
    2 * ((∑ i, w i) * (∑ i, w i * (x i)^2) - (∑ i, w i * x i)^2) := by
  calc
    _ = ∑ i, ∑ j, ((w i * (x i)^2) * w j -
        (2*(w i * x i)) * (w j * x j) + w i * (w j * (x j)^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ((w i * (x i)^2) * (∑ j, w j) -
        (2*(w i*x i)) * (∑ j, w j*x j) + w i * (∑ j, w j*(x j)^2)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      ring

theorem resolve (g : I → I → ℤ) (P : D → ℤ) (w : D → I → ℤ)
    (hg : ∀ i j, g i j = ∑ d, P d * (w d i * w d j)) (x : I → ℤ) :
    (∑ i, ∑ j, g i j * (x i - x j)^2) =
      ∑ d, P d * (2 * ((∑ i, w d i) * (∑ i, w d i * (x i)^2) -
        (∑ i, w d i * x i)^2)) := by
  calc
    _ = ∑ i, ∑ j, ∑ d, P d * ((w d i * w d j) * (x i - x j)^2) := by
      simp only [hg, Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑ d, ∑ j, P d * ((w d i * w d j) * (x i - x j)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ d, ∑ i, ∑ j, P d * ((w d i * w d j) * (x i - x j)^2) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [← Finset.mul_sum, variance]

theorem common_half (a b N : ℕ) (ha : 0 < a) (hb : 0 < b) (hA : a ≤ N)
    (hB : b ≤ N) (hne : a ≠ b) : Nat.gcd a b ≤ N / 2 := by
  by_contra! bad
  have h₁ : a = Nat.gcd a b := Nat.eq_of_dvd_of_lt_two_mul ha.ne' (Nat.gcd_dvd_left _ _) (by omega)
  have h₂ : b = Nat.gcd a b := Nat.eq_of_dvd_of_lt_two_mul hb.ne' (Nat.gcd_dvd_right _ _) (by omega)
  exact hne (h₁.trans h₂.symm)

theorem projected_gcd (a b N : ℕ) (ha : 0 < a) (hb : 0 < b) (hA : a ≤ N)
    (hB : b ≤ N) (hne : a ≠ b) :
    (Nat.gcd a b : ℤ) = ∑ d : Fin (N / 2 + 1), ((Nat.totient d : ℤ) *
      ((if (d : ℕ) ∣ a then 1 else 0) * (if (d : ℕ) ∣ b then 1 else 0))) := by
  let g := Nat.gcd a b
  have pos : g ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  have hbound : g ≤ N/2 := common_half a b N ha hb hA hB hne
  have e : (Finset.range (N/2 + 1)).filter (fun d => d ∣ a ∧ d ∣ b) = g.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_, e, e'⟩
      exact ⟨Nat.dvd_gcd e e',pos⟩
    · rintro ⟨h,_⟩
      have le := Nat.le_of_dvd (Nat.pos_of_ne_zero pos) h
      exact ⟨by omega, h.trans (Nat.gcd_dvd_left _ _), h.trans (Nat.gcd_dvd_right _ _)⟩
  have ne : Nat.gcd a b = ∑ d ∈ Finset.range (N/2 + 1),
      if d ∣ a ∧ d ∣ b then Nat.totient d else 0 := by
    rw [← Finset.sum_filter, e, Nat.sum_totient]
  rw [ne]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => (Nat.totient d : ℤ)*((if d ∣ a then 1 else 0)*(if d ∣ b then 1 else 0)))]
  apply Finset.sum_congr rfl
  intro d _
  by_cases a₀ : d ∣ a <;> by_cases b₀ : d ∣ b <;> simp [a₀, b₀]

theorem coordinate_gcd {I : Type*} [Fintype I] (N : ℕ) (lab : I → ℕ)
    (inj : Function.Injective lab) (lo : ∀ i, 0 < lab i) (hi : ∀ i, lab i ≤ N)
    (x : I → ℤ) :
    let D := Fin (N / 2 + 1)
    let P : D → ℤ := fun d => (Nat.totient (d : ℕ) : ℤ)
    let w : D → I → ℤ := fun d i => if (d : ℕ) ∣ lab i then 1 else 0
    (∑ i, ∑ j, (Nat.gcd (lab i) (lab j) : ℤ) * (x i - x j)^2) =
      ∑ d : D, P d * (2 * ((∑ i, w d i) * (∑ i, w d i * (x i)^2) -
        (∑ i, w d i * x i)^2)) := by
  dsimp only
  let P (d : Fin (N / 2 + 1)) : ℤ := Nat.totient (d : ℕ)
  let w (d : Fin (N / 2 + 1)) (i : I) : ℤ := if (d : ℕ) ∣ lab i then 1 else 0
  let g (i j : I) : ℤ := ∑ d, P d * (w d i * w d j)
  have agree (i j : I) : (Nat.gcd (lab i) (lab j) : ℤ) * (x i-x j)^2 =
      g i j * (x i-x j)^2 := by
    by_cases h : i = j
    · simp [h]
    · rw [projected_gcd (lab i) (lab j) N (lo i) (lo j) (hi i) (hi j) (fun eq => h (inj eq))]
  simp_rw [agree]
  exact resolve g P w (fun _ _ => rfl) x

theorem radial_majorant (P : D → ℤ) (nonneg : ∀ d, 0 ≤ P d)
    (w : D → I → ℤ) (x : I → ℤ) :
    (∑ d, P d * (2 * ((∑ i, w d i) * (∑ i, w d i * (x i)^2) -
      (∑ i, w d i * x i)^2))) ≤
      2 * (∑ i, (∑ d, P d * (∑ j, w d j) * w d i) * (x i)^2) := by
  calc
    _ ≤ ∑ d, (2 * P d * (∑ j, w d j)) * (∑ i, w d i * (x i)^2) := by
      apply Finset.sum_le_sum
      intro d _
      nlinarith only [mul_nonneg (nonneg d) (sq_nonneg (∑ i, w d i * x i))]
    _ = ∑ d, ∑ i, (2 * (P d * (∑ j, w d j) * w d i) * (x i)^2) := by
      apply Finset.sum_congr rfl
      intro d _
      conv_lhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, ∑ d, (2 * (P d * (∑ j, w d j) * w d i) * (x i)^2) := Finset.sum_comm
    _ = _ := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      conv_rhs => rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring

end

/-- Given one projection, prices can be chosen separately in every
fiber. They give an upper bound for every orthogonal second projection. -/
theorem conditioned (n : ℕ) (x y : Fin (n*n) → Fin n)
    (h : Function.Bijective (fun i => (x i,y i))) :
  let I := Fin (n*n)
  let g (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let E (z : I → Fin n) : ℤ := ∑ i, ∑ j, g i j * ((z i).val - ((z j).val : ℤ))^2
  let D := Fin (n*n/2+1)
  let w (d : D) (i : I) : ℤ := if d.val ∣ i.val+1 then 1 else 0
  let W (i : I) : ℤ := ∑ d, (Nat.totient d.val : ℤ) * (∑ j, w d j) * w d i
  ∀ (u : I → ℤ) (p : Fin n × Fin n → ℤ),
    (∀ i (t : Fin n), W i * (2*(t.val : ℤ) - n + 1)^2 ≤ u i + p (x i, t)) →
    2 * E y ≤ (∑ i, u i) + ∑ t, p t := by
  intro I g E D w W u p hp
  let z (i : I) := 2*((y i).val : ℤ) - n + 1
  let lab (i : I) := i.val + 1
  have hinj : Function.Injective lab := by
    intro i j e
    exact Fin.ext (Nat.add_right_cancel e)
  have formula := coordinate_gcd (n*n) lab hinj (fun i => Nat.succ_pos _)
    (fun i => i.isLt) z
  have hm := radial_majorant (fun d : D => (Nat.totient d.val : ℤ))
    (fun d => Int.natCast_nonneg _) w z
  have hscale : 4 * E y = ∑ i, ∑ j, g i j * (z i - z j)^2 := by
    unfold E
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold z
    ring
  have he : 4 * E y ≤ 2 * ∑ i, W i * (z i)^2 := hscale.le.trans (formula.le.trans hm)
  have hs : (∑ i, W i * (z i)^2) ≤ ∑ i, (u i + p (x i, y i)) :=
    sum_le_sum (fun i _ => hp i (y i))
  have hperm : (∑ i, p (x i,y i)) = ∑ t, p t :=
    (Equiv.ofBijective _ h).sum_comp p
  rw [sum_add_distrib, hperm] at hs
  omega

open OMA.S_oeis_a261177

/-- Reindex the ordered sum by labels and split the two coordinates. -/
theorem project_board (n T : ℕ) (σ : Equiv.Perm (Fin n × Fin n))
    (h : T < val n (fun p => ((finProdFinEquiv (σ p)) : ℕ) + 1)) :
  let I := Fin (n*n)
  let g (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let E (z : I → Fin n) : ℤ := ∑ i, ∑ j, g i j * ((z i).val - ((z j).val : ℤ))^2
  ∃ x y : I → Fin n, Function.Bijective (fun i => (x i,y i)) ∧
    2 * (T : ℤ) < E x + E y := by
  intro I g E
  let e : (Fin n × Fin n) ≃ I := σ.trans finProdFinEquiv
  let x (i : I) := (e.symm i).1
  let y (i : I) := (e.symm i).2
  refine ⟨x,y,e.symm.bijective,?_⟩
  let c (p q : Fin n × Fin n) := Nat.gcd ((e p).val+1) ((e q).val+1) *
    (((p.1.val : ℤ) - q.1.val)^2 + ((p.2.val : ℤ) - q.2.val)^2).toNat
  change T < (∑ p, ∑ q, c p q) / 2 at h
  have hcast : ((∑ p, ∑ q, c p q : ℕ) : ℤ) = E x + E y := by
    rw [← e.symm.sum_comp (fun p => ∑ q, c p q)]
    unfold E
    rw [← sum_add_distrib]
    push_cast
    apply sum_congr rfl
    intro i _
    rw [← e.symm.sum_comp (fun q => (c (e.symm i) q : ℤ)), ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [c, g, x, y, Equiv.apply_symm_apply, Nat.cast_mul,
      Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)), mul_add]
  omega

/-- Maximize total energy, breaking ties by maximizing the first energy.
Transposing then implies the first projection carries at least half. -/
theorem extremal_axes {I J : Type*} [Fintype I] [Fintype J]
    (E : (I → J) → ℤ) (x₀ y₀ : I → J) (h₀ : Function.Bijective (fun i => (x₀ i,y₀ i))) :
    let ok (x y : I → J) := Function.Bijective (fun i => (x i,y i))
    ∃ x y, ok x y ∧ E y ≤ E x ∧ E x₀ + E y₀ ≤ E x + E y ∧
      (∀ z, ok z y → E z ≤ E x) ∧ (∀ z, ok x z → E z ≤ E y) ∧
      ∀ u v, ok u v → E u + E v ≤ E x + E y ∧
        (E u + E v = E x + E y → E u ≤ E x) := by
  classical
  intro ok
  let S := univ.filter (fun p : (I → J) × (I → J) => ok p.1 p.2)
  let f (p : (I → J) × (I → J)) := E p.1 + E p.2
  have mem (u v) : (u,v) ∈ S ↔ ok u v := by simp [S]
  obtain ⟨p,hp,best⟩ := exists_max_image S f ⟨(x₀,y₀),(mem _ _).mpr h₀⟩
  obtain ⟨⟨x,y⟩,hxy,tie⟩ := exists_max_image (S.filter (fun q => f q = f p))
    (fun q => E q.1) ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hs,he⟩ := mem_filter.mp hxy
  have good := (mem x y).mp hs
  have win (u v) (h : ok u v) : E u + E v ≤ E x + E y ∧
      (E u + E v = E x + E y → E u ≤ E x) := by
    have hu := (mem u v).mpr h
    exact ⟨(best (u,v) hu).trans_eq he.symm,
      fun ha => tie (u,v) (mem_filter.mpr ⟨hu, ha.trans he⟩)⟩
  have rev : ok y x := (Equiv.prodComm J J).bijective.comp good
  refine ⟨x,y,good,(win y x rev).2 (add_comm _ _),(win _ _ h₀).1,?_,?_,win⟩
  · intro z h
    exact le_of_add_le_add_right (win z y h).1
  · intro z h
    exact le_of_add_le_add_left (win x z h).1

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1.H1 := by
  intro h₁ h₂ n hn hk σ
  let I := Fin (n*n)
  let g (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let E (z : I → Fin n) : ℤ := ∑ i, ∑ j, g i j * ((z i).val - ((z j).val : ℤ))^2
  let D := Fin (n*n/2+1)
  let w (d : D) (i : I) : ℤ := if d.val ∣ i.val+1 then 1 else 0
  let W (i : I) : ℤ := ∑ d, (Nat.totient d.val : ℤ) * (∑ j, w d j) * w d i
  let C (z : I → Fin n) (a b : I) : ℤ := ∑ j, if j = a ∨ j = b then 0 else
    (g a j - g b j) * (((z a).val - ((z j).val : ℤ))^2 - ((z b).val - ((z j).val : ℤ))^2)
  let ok (x y : I → Fin n) := Function.Bijective (fun i => (x i,y i))
  let T : ℤ := ([0, 0, 10, 180, 1392, 6149, 21350, 57192, 137617, 298864, 593378, 1101739, 1936342, 3216080] : List ℕ).getD n 0
  have claim :
      ∀ x y, ok x y → E y ≤ E x → T < E x →
        (∀ z, ok z y → E z ≤ E x) → (∀ z, ok x z → E z ≤ E y) →
        (∀ (u : I → ℤ) (p : Fin n × Fin n → ℤ),
          (∀ i (t : Fin n), W i * (2*(t.val : ℤ) - n + 1)^2 ≤ u i + p (x i,t)) →
          4*T < 2*E x + (∑ i, u i) + ∑ t, p t) →
        2*T < E x + E y →
        ∃ a b, C x a b + C y a b < 0 ∨
          (C x a b + C y a b = 0 ∧ C x a b < 0) := by
    by_cases h : n ≤ 9
    · exact h₁ n hn h
    · exact h₂ n (by omega) hk
  by_contra! h
  obtain ⟨x₀,y₀,h₀,hbad⟩ := project_board n _ σ h
  change 2*T < E x₀ + E y₀ at hbad
  obtain ⟨x,y,hxy,horder,hm,hx,hy,win⟩ := extremal_axes E x₀ y₀ h₀
  have big := hbad.trans_le hm
  obtain ⟨a,b,better⟩ := claim x y hxy horder (by omega) hx hy
    (fun u p hp => by
      have bound : 2 * E y ≤ (∑ i, u i) + ∑ t, p t := conditioned n x y hxy u p hp
      omega) big
  let τ := Equiv.swap a b
  have hs (i j) : g i j = g j i := by simp only [g, Nat.gcd_comm (i.val+1) (j.val+1)]
  have change_axis (z : I → Fin n) : E z - E (z ∘ τ) = 2*C z a b :=
    exchange g hs (fun i => ((z i).val : ℤ)) a b
  have hτ : ok (x ∘ τ) (y ∘ τ) := Function.Bijective.comp hxy τ.bijective
  obtain ⟨optimal,first⟩ := win _ _ hτ
  have dx := change_axis x
  have dy := change_axis y
  rcases better with strict | ⟨eq,inc⟩
  · omega
  · have ht := first (by omega)
    omega

end OMA.R_oeis_a261177_R1_H1_R2
