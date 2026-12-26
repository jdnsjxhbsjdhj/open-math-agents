import OMAReductions.R_oeis_a290735_R2
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A290735
-- Source: https://georgeandrews1.github.io/pdf/320.pdf (Andrews, (1.5) and Theorem 2)

/-!
A finite interpolation identity with pairs of reciprocal nodes.
The two residue conditions are written without division to ease the passage
to formal power series.  The interpolation variable here is independent of q.
-/

noncomputable section
namespace OddSeries
open Finset

section
open Polynomial
variable {K : Type*} [Field K] (s : Finset ℕ) (u a b : ℕ → K)

def straight : K[X] := ∏ i ∈ s, (X - C (u i))
def reverseLine : K[X] := ∏ i ∈ s, (1 - C (u i) * X)

lemma eval_straight (z : K) : (straight s u).eval z = ∏ i ∈ s, (z - u i) := by
  simp [straight, eval_prod]

lemma eval_reverse (z : K) : (reverseLine s u).eval z = ∏ i ∈ s, (1 - u i * z) := by
  simp [reverseLine, eval_prod]

lemma eval_inv {z : K} (hz : z ≠ 0) :
    (straight s u).eval z⁻¹ = z⁻¹ ^ s.card * (reverseLine s u).eval z ∧
    (reverseLine s u).eval z⁻¹ = z⁻¹ ^ s.card * (straight s u).eval z := by
  constructor <;> rw [eval_straight, eval_reverse, ← prod_const, ← prod_mul_distrib] <;>
    exact prod_congr rfl fun _ _ => by field_simp

lemma deg_straight : (straight s u).natDegree ≤ s.card :=
  (natDegree_prod_le _ _).trans (by simp)

lemma deg_reverse : (reverseLine s u).natDegree ≤ s.card := by
  refine (natDegree_prod_le _ _).trans ?_
  have h (i : ℕ) (_ : i ∈ s) : (1 - C (u i) * X).natDegree ≤ 1 := by compute_degree
  simpa using sum_le_sum h

def numerator : K[X] :=
  ∑ j ∈ s, (C (a j) * (straight s u * reverseLine (s.erase j) u) +
             C (b j) * (reverseLine s u * straight (s.erase j) u))

lemma deg_numerator : (numerator s u a b).natDegree ≤ s.card + (s.card - 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [← card_erase_of_mem hi]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  · exact add_le_add (deg_straight _ _) (deg_reverse _ _)
  · exact add_le_add (deg_reverse _ _) (deg_straight _ _)

lemma eval_at_inverse {j : ℕ} (hj : j ∈ s) (hz : u j ≠ 0) :
    (numerator s u a b).eval (u j)⁻¹ =
    (u j)⁻¹ ^ s.card * ((u j)⁻¹ ^ (s.card - 1) *
      (a j * ((reverseLine s u).eval (u j) * (straight (s.erase j) u).eval (u j)))) := by
  have vanish (t : Finset ℕ) (h : j ∈ t) : (reverseLine t u).eval (u j)⁻¹ = 0 := by
    rw [eval_reverse]; exact prod_eq_zero h (by rw [mul_inv_cancel₀ hz, sub_self])
  simp only [numerator, eval_finsetSum, eval_add, eval_mul, eval_C, vanish s hj,
    zero_mul, mul_zero, add_zero]
  rw [sum_eq_single_of_mem j hj, (eval_inv s u hz).1, (eval_inv (s.erase j) u hz).2,
    card_erase_of_mem hj]
  · ring
  intro i _ h
  rw [vanish _ (mem_erase.mpr ⟨Ne.symm h, hj⟩), mul_zero, mul_zero]

theorem reciprocal_interpolation (hs : 0 < s.card) (v : ℕ → K)
    (hn : ∀ j ∈ s, u j ≠ 0) (hi : Set.InjOn u s)
    (hd : ∀ i ∈ s, ∀ j ∈ s, u i * u j ≠ 1)
    (ha : ∀ j ∈ s, u j ^ (s.card - 1) * (∏ i ∈ s, (1 - v i * u j)) =
      a j * ((∏ i ∈ s, (1 - u i * u j)) * ∏ i ∈ s.erase j, (u j - u i)))
    (hb : ∀ j ∈ s, (∏ i ∈ s, (u j - v i)) =
      b j * ((∏ i ∈ s, (1 - u i * u j)) * ∏ i ∈ s.erase j, (u j - u i))) :
    (∏ i ∈ s, (1 - v i)) =
    ∑ j ∈ s, ((a j + b j) * (∏ i ∈ s, (1 - u i)) * ∏ i ∈ s.erase j, (1 - u i)) := by
  classical
  let t := s.image u ∪ s.image (fun i => (u i)⁻¹)
  have hc : t.card = s.card + s.card := by
    have hi' : Set.InjOn (fun i => (u i)⁻¹) s := fun _ hx _ hy h => hi hx hy (inv_injective h)
    refine (card_union_of_disjoint ?_).trans
      (by rw [card_image_of_injOn hi, card_image_of_injOn hi'])
    simp only [disjoint_left, mem_image]
    rintro _ ⟨i, h1, rfl⟩ ⟨j, hj, h⟩
    exact hd i h1 j hj (by rw [← h, inv_mul_cancel₀ (hn _ hj)])
  have hp : straight s v = numerator s u a b := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ t (fun z hz => ?_)
      (by have := deg_straight s v; have := deg_numerator s u a b; omega)
    rcases mem_union.mp hz with h | h <;> obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    · have vanish (t : Finset ℕ) (h : j ∈ t) : (straight t u).eval (u j) = 0 := by
        rw [eval_straight]; exact prod_eq_zero h (sub_self _)
      simp only [numerator, eval_finsetSum, eval_add, eval_mul, eval_C, vanish s hj,
        zero_mul, mul_zero, zero_add]
      rw [sum_eq_single_of_mem j hj, eval_straight, eval_reverse, eval_straight, hb j hj]
      intro i _ h
      rw [vanish _ (mem_erase.mpr ⟨Ne.symm h, hj⟩), mul_zero, mul_zero]
    · rw [eval_at_inverse s u a b hj (hn _ hj), (eval_inv s v (hn _ hj)).1,
        eval_reverse, eval_reverse, eval_straight, ← ha j hj, inv_pow (u j) (s.card - 1),
        inv_mul_cancel_left₀ (pow_ne_zero _ (hn _ hj))]
  have h := congrArg (eval 1) hp
  simp only [numerator, eval_straight, eval_reverse, eval_finsetSum, eval_add, eval_mul, eval_C,
    mul_one] at h
  rw [h]
  exact sum_congr rfl fun _ _ => by ring
end

variable {R : Type*} [CommRing R] (q : R) (N j d : ℕ)

def oddP := ∏ i ∈ range N, (1 - q ^ (2*i+1))
def evenP := ∏ i ∈ range N, (1 - q ^ (2*i+2))
def oddNode := q ^ (2*N+1)
def evenNode := q ^ (2*N+2)

lemma cross_even :
    evenP q j * (∏ i ∈ range N, (1 - oddNode q i * oddNode q j)) = evenP q (j+N) := by
  unfold evenP oddNode
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro i _
  ring

lemma cross_odd :
    oddP q (j+1) * (∏ i ∈ range N, (1 - evenNode q i * oddNode q j)) = oddP q (j+1+N) := by
  unfold oddP oddNode evenNode
  rw [prod_range_add _ (j+1) N]
  congr 1
  apply prod_congr rfl
  intro i _
  ring

lemma odd_prod : (∏ i ∈ range j, oddNode q i) = q ^ (j^2) := by
  induction j with
  | zero => simp
  | succ j ih => rw [prod_range_succ, ih, oddNode]; ring

lemma even_prod : (∏ i ∈ range j, evenNode q i) = q ^ (j*(j+1)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [prod_range_succ, ih, evenNode]; ring

lemma odd_diff_prefix :
    (∏ i ∈ range j, (oddNode q j - oddNode q i)) = (-1)^j * q ^ (j^2) * evenP q j := by
  have hh (i : ℕ) (hi : i ∈ range j) :
      oddNode q j - oddNode q i = -1 * oddNode q i * (1 - evenNode q (j-1-i)) := by
    unfold oddNode evenNode
    rw [show 2*j+1 = 2*i+1+(2*(j-1-i)+2) by simp at hi; omega]
    ring
  rw [prod_congr rfl hh, prod_mul_distrib, prod_mul_distrib, prod_const, card_range, odd_prod,
    prod_range_reflect (fun i => 1-evenNode q i) j]
  rfl

lemma even_diff_prefix :
    (∏ i ∈ range j, (oddNode q j - evenNode q i)) = (-1)^j * q ^ (j*(j+1)) * oddP q j := by
  have hh (i : ℕ) (hi : i ∈ range j) :
      oddNode q j - evenNode q i = -1 * evenNode q i * (1 - oddNode q (j-1-i)) := by
    unfold oddNode evenNode
    rw [show 2*j+1 = 2*i+2+(2*(j-1-i)+1) by simp at hi; omega]
    ring
  rw [prod_congr rfl hh, prod_mul_distrib, prod_mul_distrib, prod_const, card_range, even_prod,
    prod_range_reflect (fun i => 1-oddNode q i) j]
  rfl

lemma odd_diff :
    (∏ i ∈ (range (j+1+d)).erase j, (oddNode q j - oddNode q i)) =
    (-1)^j * q ^ (j^2) * evenP q j * (oddNode q j ^ d * evenP q d) := by
  induction d with
  | zero =>
    rw [Nat.add_zero, range_add_one, erase_insert notMem_range_self, odd_diff_prefix]
    simp [evenP]
  | succ d ih =>
    rw [← Nat.add_assoc, range_add_one, erase_insert_of_ne (by omega : j+1+d ≠ j),
      prod_insert (by simp), ih]
    unfold oddNode evenP
    rw [prod_range_succ]
    ring

lemma even_diff :
    (∏ i ∈ range (j+d), (oddNode q j - evenNode q i)) =
    (-1)^j * q ^ (j*(j+1)) * oddP q j * (oddNode q j ^ d * oddP q d) := by
  rw [prod_range_add, even_diff_prefix]
  have h (i : ℕ) (_ : i ∈ range d) :
      oddNode q j - evenNode q (j+i) = oddNode q j * (1-oddNode q i) := by
    unfold oddNode evenNode; ring
  rw [prod_congr rfl h, prod_mul_distrib, prod_const, card_range]
  rfl

lemma residue_product (hN : N = j+1+d) :
    (∏ i ∈ range N, (1 - oddNode q i * oddNode q j)) *
       (∏ i ∈ (range N).erase j, (oddNode q j - oddNode q i)) =
       (evenP q (j+N) * evenP q d) * ((-1)^j * q ^ (j^2) * oddNode q j ^ d) := by
  subst N
  rw [odd_diff, ← cross_even]
  ring

lemma residue_left (hN : N = j+1+d) (A : R)
    (hA : A * (evenP q (j+N) * evenP q d) =
      (-1)^j * q^(j*(j+1)) * ∏ i ∈ range N, (1-evenNode q i * oddNode q j)) :
    oddNode q j ^ (N-1) * (∏ i ∈ range N, (1-evenNode q i * oddNode q j)) =
      A * ((∏ i ∈ range N, (1 - oddNode q i * oddNode q j)) *
       (∏ i ∈ (range N).erase j, (oddNode q j - oddNode q i))) := by
  rw [residue_product q N j d hN, ← mul_assoc A, hA, show N-1=j+d by omega]
  unfold oddNode
  rcases neg_one_pow_eq_or R j with h | h <;> rw [h] <;> ring

lemma residue_right (hN : N = j+1+d) (B : R)
    (hB : B * (evenP q (j+N) * evenP q d) = q^(3*j+1) * oddP q j * oddP q (d+1)) :
    (∏ i ∈ range N, (oddNode q j - evenNode q i)) =
      B * ((∏ i ∈ range N, (1 - oddNode q i * oddNode q j)) *
       (∏ i ∈ (range N).erase j, (oddNode q j - oddNode q i))) := by
  rw [residue_product q N j d hN, ← mul_assoc B, hB, show N = j+(d+1) by omega, even_diff]
  unfold oddNode
  ring

open PowerSeries
abbrev PS := PowerSeries ℚ
def F : PS := (-1)^j * X^(j*(j+1)) * (oddP X (j+1) * (1-oddNode X j))⁻¹
def D : PS := X^(3*j+1) * oddP X j * (1-oddNode X j)⁻¹
def U : PS := evenP X (j+N) * evenP X (N-1-j)
def A : PS := F j * (1-oddNode X j) * oddP X (j+1+N) * (U N j)⁻¹
def B : PS := D j * (1-oddNode X j) * oddP X (N-1-j+1) * (U N j)⁻¹
def ratio : PS := evenP X N * (oddP X N)⁻¹

lemma cc_odd : constantCoeff (oddP (X : PS) j) = 1 := by simp [oddP, map_prod]
lemma cc_node : constantCoeff (1-oddNode (X : PS) j) = 1 := by simp [oddNode]
lemma cc_U : constantCoeff (U N j) = 1 := by simp [U, evenP, map_prod]

lemma ucancel {a b : PS} (h : constantCoeff b = 1) : a * b⁻¹ * b = a :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [h])).mp rfl

lemma Fcancel : F j * (1-oddNode X j) * oddP X (j+1) = (-1)^j * X^(j*(j+1)) := by
  rw [mul_assoc, mul_comm (1-oddNode (X : PS) j)]
  exact ucancel (by simp [cc_odd, cc_node])

lemma Dcancel : D j * (1-oddNode X j) = X^(3*j+1) * oddP X j := ucancel (cc_node j)
lemma Acancel : A N j * U N j = F j * (1-oddNode X j) * oddP X (j+1+N) := ucancel (cc_U N j)
lemma Bcancel : B N j * U N j = D j * (1-oddNode X j) * oddP X (N-1-j+1) := ucancel (cc_U N j)

lemma Xpow_inj : Function.Injective (fun i : ℕ => (X : PS)^i) := by
  intro i j h
  by_contra hn
  have he := congrArg (coeff i) h
  simp [coeff_X_pow,hn] at he

theorem finite_formula (hN : 0 < N) :
    evenP (X : PS) N = ∑ j ∈ range N, ((A N j + B N j) * oddP X N *
      ∏ i ∈ (range N).erase j, (1 - oddNode X i)) := by
  let f := algebraMap PS (FractionRing PS)
  have hf : Function.Injective f := IsFractionRing.injective PS (FractionRing PS)
  have h0 (i : ℕ) (_ : i ∈ range N) : f (oddNode X i) ≠ 0 := by
    rw [← map_zero f]
    exact hf.ne (pow_ne_zero _ X_ne_zero)
  have hi : Set.InjOn (fun i => f (oddNode X i)) (range N) := by
    intro i _ j _ h
    have := Xpow_inj (hf h)
    omega
  have hd (i : ℕ) (_ : i ∈ range N) (j : ℕ) (_ : j ∈ range N) :
      f (oddNode X i) * f (oddNode X j) ≠ 1 := by
    rw [← map_mul, ← map_one f, hf.ne_iff]
    intro h
    simpa [oddNode] using congrArg constantCoeff h
  apply hf
  have h := reciprocal_interpolation (range N) (fun i => f (oddNode X i)) (fun i => f (A N i))
    (fun i => f (B N i)) (by simpa using hN) (fun i => f (evenNode X i)) h0 hi hd
  simp only [card_range] at h
  have ha (j : ℕ) (hj : j ∈ range N) := congrArg f (residue_left X N j (N-1-j)
    (by simp at hj; omega) (A N j) (by
      change A N j * U N j = _
      rw [Acancel, ← cross_odd, ← mul_assoc, Fcancel]))
  have hb (j : ℕ) (hj : j ∈ range N) := congrArg f (residue_right X N j (N-1-j)
    (by simp at hj; omega) (B N j) (by change B N j * U N j = _; rw [Bcancel, Dcancel]))
  simp only [map_mul, map_sub, map_one, map_prod, map_pow] at ha hb
  specialize h ha hb
  simpa only [evenP, oddP, evenNode, oddNode, map_mul, map_add, map_sub, map_one, map_prod,
    map_sum] using h

lemma ratio_cancel : ratio N * oddP X N = evenP X N := ucancel (cc_odd N)

lemma dvd_cancel_unit {u f g : PS} (hu : constantCoeff u = 1) (h : f ∣ g*u) : f ∣ g :=
  (IsUnit.dvd_mul_right (isUnit_iff_constantCoeff.2 (by simp [hu]))).1 h

lemma product_shift {k r m n : ℕ} (hm : k ≤ 2*m+r) (hn : k ≤ 2*n+r) :
    (X : PS)^k ∣ (∏ i ∈ range m, (1-X^(2*i+r))) - ∏ i ∈ range n, (1-X^(2*i+r)) := by
  have h (u v : ℕ) (hu : k ≤ 2*u+r) (hle : u ≤ v) :
      (X : PS)^k ∣ (∏ i ∈ range v, (1-X^(2*i+r))) - ∏ i ∈ range u, (1-X^(2*i+r)) := by
    induction v, hle using Nat.le_induction with
    | base => simp
    | succ v h ih =>
      rw [prod_range_succ, mul_sub, mul_one, sub_right_comm]
      exact dvd_sub ih (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  rcases le_total m n with hmn | hnm
  · exact dvd_sub_comm.mp (h m n hm hmn)
  · exact h n m hn hnm

lemma term_order : (X : PS)^(2*j) ∣ F j ∧ (X : PS)^(2*j) ∣ D j := by
  have hh : 2*j ≤ j*(j+1) := by cases j <;> nlinarith
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hh) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _⟩

lemma product_order {N j k : ℕ} (hj : j < N) (hk : N-j ≤ k) {t : PS} (ht : X^(2*j) ∣ t) :
    (X : PS)^(2*N) ∣ t * (oddP X k * evenP X N ^ 2 - oddP X N * U N j) := by
  rw [show 2*N = 2*j+2*(N-j) by omega, pow_add, sq, U]
  exact mul_dvd_mul ht (dvd_mul_sub_mul (product_shift (by omega) (by omega))
    (dvd_mul_sub_mul (product_shift (by omega) (by omega)) (product_shift (by omega) (by omega))))

lemma error_term {N j : ℕ} (hj : j ∈ range N) :
    (X : PS)^(2*N) ∣
      (A N j + B N j) * oddP X N * (∏ i ∈ (range N).erase j, (1-oddNode X i)) *
        evenP X N ^ 2 - (F j + D j) * oddP X N ^ 3 := by
  have he : (∏ i ∈ (range N).erase j, (1-oddNode (X : PS) i)) * (1-oddNode X j) = oddP X N :=
    prod_erase_mul _ _ hj
  have hlt := mem_range.mp hj
  have hA := product_order (k := j+1+N) hlt (by omega) (term_order j).1
  have hB := product_order (k := N-1-j+1) hlt (by omega) (term_order j).2
  apply dvd_cancel_unit (cc_U N j)
  have aux : (A N j + B N j) * U N j * ∏ i ∈ (range N).erase j, (1-oddNode X i) =
      (F j * oddP X (j+1+N) + D j * oddP X (N-1-j+1)) * oddP X N := by
    rw [add_mul, Acancel, Bcancel, ← he]
    ring
  convert dvd_mul_of_dvd_right (dvd_add hA hB) (oddP (X : PS) N ^ 2) using 1
  linear_combination oddP (X : PS) N * evenP X N ^ 2 * aux

theorem finite_congruence (hn : 0 < N) :
    (X : PS)^(2*N) ∣ ratio N ^ 3 - ∑ j ∈ range N, (F j + D j) := by
  apply dvd_cancel_unit (u := oddP X N ^ 3) (by simp [cc_odd])
  rw [sub_mul, ← mul_pow, ratio_cancel, pow_succ']
  nth_rw 1 [finite_formula N hn]
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  exact Finset.dvd_sum fun _ hj => error_term hj
end OddSeries
end

theorem OMA.solution : OMA.R_oeis_a290735_R2.H1 := by
  intro n
  have h := PowerSeries.X_pow_dvd_iff.mp (OddSeries.finite_congruence (n+1) (by omega)) n (by omega)
  rwa [map_sub, sub_eq_zero, Finset.sum_add_distrib, map_add] at h
