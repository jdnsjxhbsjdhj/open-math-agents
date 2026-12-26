import OMAStatements.S_oeis_a307087

/-!
# A307087 via consecutive differences

Put A = a+b+1, u = b-a at a state (a,b). One step gives
  A' = A + u + u',    (u+1)^2 + 4u' - 4 = K A,    K = A - 4 - 4 floor(ab/A).
H1 asks only for arbitrarily long windows with bounded u^2/A.
H2 is an extraction problem for these local polynomial identities, with no
diagonal initial condition. Its conclusion records the bounded positive
heights k and signed ratios r of two matching windows. In rational notation
k r^2 = 4 l and the quartic is monic in r. Here v/D
represents r with a primitive common denominator. We prove that the proposed
profiles are impossible by denominator descent and a height peak argument.
The two window statements remain open formal obligations of this reduction.
The coefficient k in the profile is a positive value of K, and the ratios
r are twice the ratios of successive nonzero differences between matching
windows. The paper argument for H2 is given in the accompanying PR.
-/

namespace OMA.R_oeis_a307087_R3
open OMA.S_oeis_a307087

def H1 : Prop := ∀ n : ℕ, ∃ B : ℕ, ∀ L : ℕ, ∃ t : ℕ, ∀ i : ℕ, i < L →
  let p := step^[t+i] (n,n)
  ((p.2 : ℤ) - p.1)^2 ≤ (B : ℤ) * ((p.1 : ℤ) + p.2 + 1)

def H2 : Prop := ∀ A u K : ℕ → ℤ,
  (∀ i, 0 < A i ∧ -A i ≤ u i ∧ u i ≤ A i) →
  (∀ i, A (i+1) = A i + u i + u (i+1)) →
  (∀ i, K i % 4 = A i % 4) →
  (∀ i, (u i + 1)^2 + 4*u (i+1) - 4 = K i * A i) →
  (∀ i j, i < j → A i = A j → u i ≠ u j) →
  (∃ B : ℕ, ∀ L : ℕ, ∃ t : ℕ, ∀ i : ℕ, i < L → u (t+i)^2 ≤ (B : ℤ)*A (t+i)) →
  ∃ (b D : ℕ) (h v : ℕ → ℤ),
    0 < D ∧ (∀ p : ℕ, p.Prime → p ∣ D → ∃ i, ¬ (p : ℤ) ∣ v i) ∧
    (∀ i, 0 < h i ∧ h i ≤ b) ∧
    (∀ i, h i * (v i)^2 = 4*h (i+1) * (D : ℤ)^2) ∧
    (∀ i, let k := h i
          let l := h (i+1)
          let r := v i
          let s := v (i+1)
          let t := v (i+2)
          let d := (D : ℤ)
          r^4 = d * ((-l*(l-k)-32)*d^3 + 2*l*d*((s+2*d)^2-r^2)
            + 4*r^2*(s+2*d) + 4*d*s^2 - 16*t*d^2))

/-- A bounded sequence of positive heights has a peak with two successors below
it (allowing equality). The first index is the one just before the peak. -/
lemma peak (k : ℕ → ℤ) (B : ℕ) (h : ∀ i, 0 < k i ∧ k i ≤ B) :
    ∃ i, k i ≤ k (i+1) ∧ k (i+2) ≤ k (i+1) ∧ k (i+3) ≤ k (i+1) := by
  classical
  have ex : ∃ b : ℕ, ∃ N : ℕ, ∀ j ≥ N, k j ≤ b := ⟨B, 0, fun j _ => (h j).2⟩
  obtain ⟨N, hN⟩ := Nat.find_spec ex
  have top : ∃ i ≥ N, k (i+1) = Nat.find ex := by
    by_contra no
    have bound := hN N le_rfl
    have pos := (h N).1
    have better : ∃ n : ℕ, ∀ j ≥ n, k j ≤ (↑(Nat.find ex - 1 : ℕ) : ℤ) := by
      refine ⟨N+1, ?_⟩
      rintro (_|i) hi
      · omega
      have ne : k (i+1) ≠ Nat.find ex := fun e => no ⟨i, by omega, e⟩
      have := hN (i+1) (by omega)
      omega
    have := Nat.find_min' ex better
    omega
  obtain ⟨i, hi, eq⟩ := top
  exact ⟨i, eq.symm ▸ hN i hi, eq.symm ▸ hN (i+2) (by omega), eq.symm ▸ hN (i+3) (by omega)⟩

/-- Monicity of the fourth power forces the primitive common denominator to be one. -/
lemma integral (D : ℕ) (u : ℕ → ℤ)
    (prim : ∀ p : ℕ, p.Prime → p ∣ D → ∃ i, ¬ (p : ℤ) ∣ u i)
    (h : ∀ i, (D : ℤ) ∣ u i ^ 4) : D = 1 := by
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨i, hi⟩ := prim p hp hd
  have dvd : (p : ℤ) ∣ (D : ℤ) := by exact_mod_cast hd
  exact hi ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (dvd_trans dvd (h i)))

set_option maxHeartbeats 800000 in
/-- The three consecutive ratios surrounding a peak cannot obey the quartic. -/
lemma no_peak (k l m n r s t : ℤ) (hk : 0 < k) (hm : 0 < m)
    (a : k ≤ l) (b : m ≤ l) (c : n ≤ l)
    (e : k * r^2 = 4*l) (f : l * s^2 = 4*m) (g : m * t^2 = 4*n)
    (z : r^4 = -l*(l-k) + 2*l*((s+2)^2-r^2) + 4*r^2*(s+2) + 4*s^2 - 32 - 16*t) :
    False := by
  have sr : 4 ≤ r^2 := by
    by_contra! lt
    nlinarith only [e, a, mul_pos hk (sub_pos.mpr lt)]
  have ss : s^2 ≤ 4 := by
    by_contra! gt
    nlinarith only [f, b, mul_pos (lt_of_lt_of_le hk a) (sub_pos.mpr gt)]
  have ns : s ≠ 0 := by
    rintro rfl
    norm_num at f
    omega
  have bs : -2 ≤ s ∧ s ≤ 2 := by
    constructor
    · by_contra! h
      nlinarith
    · by_contra! h
      nlinarith
  have sm : l ≤ 4*m := by
    have : 1 ≤ s^2 := by
      rcases lt_or_gt_of_ne ns with he | he <;> nlinarith
    nlinarith only [f, mul_le_mul_of_nonneg_left this (show 0 ≤ l by omega)]
  have bt : -4 ≤ t ∧ t ≤ 4 := by
    have v : t^2 ≤ 16 := by
      by_contra! gt
      nlinarith only [g, c, sm, mul_pos hm (sub_pos.mpr gt)]
    constructor <;> by_contra! neg <;> nlinarith
  have tight2 (eqm : m = l) : -2 ≤ t ∧ t ≤ 2 := by
    have v : t^2 ≤ 4 := by
      by_contra! gt
      nlinarith only [g, c, eqm, mul_pos hm (sub_pos.mpr gt)]
    constructor <;> by_contra! neg <;> nlinarith
  have high : r^2 < 25 := by
    by_contra! hi
    have p : (s+2)^2 ≤ r^2 := by nlinarith
    have q : 25*r^2 ≤ r^4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg r)]
    nlinarith only [z, bt.1, ss, hi, q, mul_nonneg (show 0 ≤ l by omega) (sub_nonneg.mpr a),
      mul_nonneg (show 0 ≤ l by omega) (sub_nonneg.mpr p),
      mul_nonneg (sq_nonneg r) (sub_nonneg.mpr bs.2)]
  have small : r^2 = 4 ∨ r^2 = 9 ∨ r^2 = 16 := by
    have br : -4 ≤ r ∧ r ≤ 4 := by
      constructor <;> by_contra! neg <;> nlinarith
    have ar : r ≤ -2 ∨ 2 ≤ r := by
      by_contra! neg
      nlinarith [mul_nonneg (show 0 ≤ r+1 by omega) (show 0 ≤ 1-r by omega)]
    have cases : r = -4 ∨ r = -3 ∨ r = -2 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases cases with h|h|h|h|h|h <;> rw [h] <;> norm_num
  rw [show r^4 = (r^2)^2 by ring] at z
  rw [neg_mul] at z
  have svals : s = -2 ∨ s = -1 ∨ s = 1 ∨ s = 2 := by omega
  rcases small with h|h|h
  · rw [h] at z e
    have eq : l = k := by omega
    rw [eq] at z f b c tight2
    rcases svals with h'|h'|h'|h' <;> rw [h'] at z f <;> norm_num at z f
    · have := tight2 (by omega)
      omega
    · omega
    · omega
    · have := tight2 (by omega)
      omega
  · rw [h] at z e
    have p : 4 ≤ k ∧ 9 ≤ l := by omega
    have ll : 45 ≤ l*(l-k) := by
      nlinarith only [mul_le_mul p.2 (show 5 ≤ l-k by omega) (by decide) (by omega)]
    rcases svals with h'|h'|h'|h' <;> rw [h'] at z f <;> norm_num at z f
    · omega
    · omega
    · have : 720 ≤ l*(l-k) := by
        nlinarith only [mul_le_mul (show 36 ≤ l by omega) (show 20 ≤ l-k by omega) (by decide) (by omega)]
      omega
    · have cases : k = 4 ∨ k = 8 ∨ k = 12 ∨ 16 ≤ k := by omega
      rcases cases with h4|h4|h4|h4
      · rw [h4, show l = 9 by omega] at z
        norm_num at z
        omega
      · rw [h4, show l = 18 by omega] at z
        norm_num at z
        omega
      · rw [h4, show l = 27 by omega] at z
        norm_num at z
        omega
      · nlinarith only [z, bt.1, mul_le_mul_of_nonneg_left (show 20 ≤ l-k by omega)
          (show 0 ≤ l by omega), p.2, show 36 ≤ l by omega]
  · rw [h] at z e
    have p : 4 ≤ l := by omega
    have ll : 12 ≤ l*(l-k) := by
      nlinarith only [mul_le_mul p (show 3 ≤ l-k by omega) (by decide) (by omega)]
    rcases svals with h'|h'|h'|h' <;> rw [h'] at z f <;> norm_num at z f
    · omega
    · omega
    · omega
    · have tight : -2 ≤ t := by
        by_contra! ht
        have v : 4 < t^2 := by nlinarith
        nlinarith only [f,g,c,mul_pos hm (sub_pos.mpr v)]
      have : k = 1 ∨ 2 ≤ k := by omega
      rcases this with h1|h1
      · rw [h1, show l = 4 by omega] at z
        norm_num at z
        omega
      · have : 48 ≤ l*(l-k) := by
          nlinarith only [mul_le_mul (show 8 ≤ l by omega) (show 6 ≤ l-k by omega) (by decide) (by omega)]
        omega

lemma local_identity (a b : ℕ) :
    ((b : ℤ) - a + 1)^2 + 4 * ((↑(b*a % (b+a+1)) : ℤ) - b) - 4 =
      ((a : ℤ) + b + 1 - 4 - 4 * (↑(b*a / (b+a+1)) : ℤ)) * ((a : ℤ) + b + 1) := by
  have e := congrArg (fun z : ℕ => (z : ℤ)) (Nat.mod_add_div (b*a) (b+a+1))
  push_cast at e ⊢
  linarith only [e]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307087.main := by
  intro win extract n
  let P := fun j : ℕ => step^[j] (n,n)
  let A := fun j => ((P j).1 : ℤ) + (P j).2 + 1
  let u := fun j => ((P j).2 : ℤ) - (P j).1
  let K := fun j => A j - 4 - 4 * (↑((P j).2 * (P j).1 / ((P j).2 + (P j).1 + 1)) : ℤ)
  have hs (i : ℕ) : P (i+1) = step (P i) := Function.iterate_succ_apply' step i (n,n)
  -- The final passage from pair repetition to periodicity follows R1 (@OriRune).
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a307087.R1.lean (via LTS Wiki)
  have rep : ∃ i j, i < j ∧ P i = P j := by
    by_contra no
    have pos (i) : 0 < A i ∧ -A i ≤ u i ∧ u i ≤ A i := by
      dsimp only [A,u]
      omega
    have shift (i) : A (i+1) = A i + u i + u (i+1) := by
      dsimp only [A,u]
      rw [hs]
      simp only [step]
      ring
    have residue (i) : K i % 4 = A i % 4 := by
      dsimp only [K]
      omega
    have rel (i) : (u i + 1)^2 + 4*u (i+1) - 4 = K i * A i := by
      dsimp only [u]
      rw [hs]
      exact local_identity (P i).1 (P i).2
    have inj (i j) (ij : i < j) (ha : A i = A j) (hu : u i = u j) : False := by
      apply no
      refine ⟨i,j,ij,?_⟩
      dsimp only [A,u] at ha hu
      apply Prod.ext <;> omega
    obtain ⟨b,D,h,v,_,prim,bounds,ratio,poly⟩ :=
      extract A u K pos shift residue rel inj (win n)
    have hd : D = 1 := integral D v prim (fun i => ⟨_, poly i⟩)
    subst D
    obtain ⟨i, a, b', c⟩ := peak h b bounds
    have e := ratio i
    have f' := ratio (i+1)
    have g := ratio (i+2)
    have z := poly i
    norm_num at e f' g z
    apply no_peak (h i) (h (i+1)) (h (i+2)) (h (i+3)) (v i) (v (i+1)) (v (i+2))
      (bounds i).1 (bounds (i+2)).1 a b' c e f' g
    linarith only [z]
  obtain ⟨i,j,hij,he⟩ := rep
  refine ⟨i,j-i,by omega,fun x hx => ?_⟩
  have eq : step^[(x-i)+j] (n,n) = step^[(x-i)+i] (n,n) := by
    dsimp only [P] at he
    rw [Function.iterate_add_apply, Function.iterate_add_apply, he]
  simpa only [f, show x+(j-i) = (x-i)+j by omega, Nat.sub_add_cancel hx]
    using congrArg Prod.fst eq

end OMA.R_oeis_a307087_R3
