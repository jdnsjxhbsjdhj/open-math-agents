import OMAStatements.S_mse_3261953
import Mathlib

-- Credit: @erubboli
namespace OMA.R_mse_3261953_R2

open OMA.S_mse_3261953 Finset Filter
open scoped Classical

/- Use a rectangle of N² distinct anchors 3^k (3i+1), not just powers.
The window length floor(659k/200) dominates the factor sum throughout
this rectangle. Its ratio to the logarithm of the anchor tends uniformly
to 659/(200 log 3), between 2.999 and 3.001. This motivates, but does
not prove, the two families of prime tuple estimates below. -/

/-- Lower estimates for unordered prime tuples of even orders. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop, ∀ j ∈ ({2,4,6,8} : Finset ℕ),
    2999^j * N^2 ≤ 1000^j * j.factorial *
      ∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose j

/-- Upper estimates for unordered prime tuples of odd orders. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop, ∀ j ∈ ({1,3,5,7,9} : Finset ℕ),
    1000^j * j.factorial *
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose j) ≤ 3001^j * N^2

lemma delta_le (n : ℕ) (hn : 0 < n) : δ n ≤ n := by
  have aux (l : List ℕ) (h : ∀ p ∈ l, 2 ≤ p) : l.sum ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := h a (by simp)
      have hl := ih fun p hp => h p (by simp [hp])
      rw [List.sum_cons, List.prod_cons]
      cases l with
      | nil => simp
      | cons b t =>
        have hb := h b (by simp)
        have hp : 2 ≤ (b::t).prod := le_trans (by rw [List.sum_cons]; omega) hl
        exact (Nat.add_le_add_left hl a).trans (by nlinarith [Nat.mul_le_mul ha hp])
  exact (aux _ (fun _ h => (Nat.prime_of_mem_primeFactorsList h).two_le)).trans
    (Nat.prod_primeFactorsList hn.ne').le

lemma sparse_inj : Function.Injective (fun t : ℕ × ℕ => 3^t.1 * (3*t.2+1)) := by
  have val (k i : ℕ) : (3^k * (3*i+1)).factorization 3 = k := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬3 ∣ 3*i+1 by omega),
      Nat.prime_three.factorization_pow]
    simp
  rintro ⟨k,i⟩ ⟨l,j⟩ e
  change 3^k * (3*i+1) = 3^l * (3*j+1) at e
  have h : k = l := by rw [← val k i, e, val]
  subst l
  have := Nat.mul_left_cancel (show 0 < 3^k by positivity) e
  exact Prod.ext rfl (show i = j by omega)

lemma anchor_delta {k i N : ℕ} (hk : 12*N ≤ k) (hi : i < N) :
    δ (3^k * (3*i+1)) ≤ 659*k/200 := by
  have bound := delta_le (3*i+1) (by omega)
  unfold δ at *
  rw [(Nat.perm_primeFactorsList_mul (by positivity : (3:ℕ)^k ≠ 0)
    (by positivity : 3*i+1 ≠ 0)).sum_eq, List.sum_append,
    Nat.prime_three.primeFactorsList_pow, List.sum_replicate, smul_eq_mul]
  omega

lemma point_sieve (x : ℕ) :
    1 + x.choose 2 + x.choose 4 + x.choose 6 + x.choose 8 ≤
      x.choose 1 + x.choose 3 + x.choose 5 + x.choose 7 + x.choose 9 + if x = 0 then 1 else 0 := by
  cases x with
  | zero => decide
  | succ n =>
    have h := Int.alternating_sum_range_choose_eq_choose (n := n) (m := 9)
    norm_num [sum_range_succ] at h ⊢
    omega

lemma sieve {α : Type} (s : Finset α) (X : α → ℕ)
    (lo : ∀ j ∈ ({2,4,6,8} : Finset ℕ),
      2999^j * s.card ≤ 1000^j * j.factorial * ∑ t ∈ s, (X t).choose j)
    (hi : ∀ j ∈ ({1,3,5,7,9} : Finset ℕ),
      1000^j * j.factorial * (∑ t ∈ s, (X t).choose j) ≤ 3001^j * s.card) :
    s.card ≤ 60 * (s.filter fun t => X t = 0).card := by
  have cnt := sum_le_sum (s := s) fun t _ => point_sieve (X t)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole, Nat.cast_id, Nat.choose_one_right] at cnt
  have h1 := hi 1 (by decide)
  have h2 := lo 2 (by decide)
  have h3 := hi 3 (by decide)
  have h4 := lo 4 (by decide)
  have h5 := hi 5 (by decide)
  have h6 := lo 6 (by decide)
  have h7 := hi 7 (by decide)
  have h8 := lo 8 (by decide)
  have h9 := hi 9 (by decide)
  norm_num [Nat.factorial] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  linarith only [cnt,h1,h2,h3,h4,h5,h6,h7,h8,h9, Nat.zero_le s.card]

/-- The estimates also give a conditional lower bound for the counting
function: at least N²/60 examples in the displayed interval for all large N. -/
lemma count_unrefined (evenTuples : H1) (oddTuples : H2) :
    ∀ᶠ N : ℕ in atTop, N^2 ≤ 60 * ((Icc (N+2) (3^(13*N) * (3*N))).filter Unrefined).card := by
  filter_upwards [evenTuples, oddTuples, eventually_ge_atTop 1] with N lo hi hN
  let S := Ico (12*N) (13*N) ×ˢ range N
  let anchor := fun t : ℕ × ℕ => 3^t.1 * (3*t.2+1)
  let X := fun t : ℕ × ℕ =>
    ((Ioo (anchor t) (anchor t + 659*t.1/200)).filter Nat.Prime).card
  have size : S.card = N^2 := by
    rw [card_product, Nat.card_Ico, card_range, show 13*N - 12*N = N by omega, sq]
  have empty := sieve S X (by rw [size]; exact lo) (by rw [size]; exact hi)
  rw [size] at empty
  refine empty.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn anchor ?_ sparse_inj.injOn))
  rintro ⟨k,i⟩ ht
  obtain ⟨mem, hz⟩ := mem_filter.mp ht
  obtain ⟨hk, hi⟩ := mem_product.mp mem
  obtain ⟨hkl, hku⟩ := mem_Ico.mp hk
  have hil := mem_range.mp hi
  change ((Ioo (3^k*(3*i+1)) (3^k*(3*i+1) + 659*k/200)).filter Nat.Prime).card = 0 at hz
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have big : k < 3^k := Nat.lt_pow_self (by decide)
    exact (show N+2 ≤ 3^k by omega).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 3*i+1))
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hku.le) (by omega)
  · rintro ⟨p, hp, hgt, hlt⟩
    apply (card_pos.mpr ?_).ne' hz
    exact ⟨p, mem_filter.mpr ⟨mem_Ioo.mpr ⟨hgt,
      lt_of_lt_of_le hlt (Nat.add_le_add_left (anchor_delta hkl hil) _)⟩, hp⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mse_3261953.main := by
  intro evenTuples oddTuples
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨N, cnt, high⟩ := ((count_unrefined evenTuples oddTuples).and
    (eventually_ge_atTop (b+1))).exists
  have hN : 0 < N := by omega
  have pos : 0 < N^2 := by positivity
  obtain ⟨n, hn⟩ := card_pos.mp (show 0 < ((Icc (N+2) (3^(13*N) * (3*N))).filter Unrefined).card by omega)
  obtain ⟨hr, unref⟩ := mem_filter.mp hn
  have := (mem_Icc.mp hr).1
  exact ⟨n, ⟨by omega, unref⟩, by omega⟩

end OMA.R_mse_3261953_R2
