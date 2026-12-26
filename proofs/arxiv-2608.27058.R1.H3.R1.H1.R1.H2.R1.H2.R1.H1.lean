import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Affine variation of Euler zigzag numbers modulo the prime square

The scaled numbers are values of a weighted walk at 1. Its one-period
difference is divisible by p at every position. Divide by p and reduce
modulo p again. This new state evolves by the very same walk, and its
two boundary values at 0 and p vanish after the first step.

The Gemini collaborator proved the transfer lemma below. It propagates
the period identity from the constant state to every state with matching
endpoints by polynomial interpolation. Applying it to the divided
difference shows that the original walk has zero second difference
modulo p² after time two. Removing the scale factor preserves this
property. Summation gives a linear congruence with parameter j mod p.

The walk and the Leibniz argument also occur in my companion proof for
43. We use both André's recurrence and the mod-p periodicity theorem
from the preceding reduction.
-/

namespace ZigLift

open Finset OMA.S_arxiv_2608_27058 OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1

def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, k => k * (A n (k-1) + A n (k+1))


private theorem binomial (n k l : ℕ) :
    A n (k+l) = ∑ j ∈ range (n+1), n.choose j * (A j k * A (n-j) l) := by
  induction n generalizing k l with
  | zero => simp [A]
  | succ n ih =>
    have := sum_choose_succ_mul (fun i j => A i k * A j l) n
    simp only [Nat.cast_id] at this
    have hk : k * A n (k+l-1) = k * A n (k-1+l) := by
      cases k with
      | zero => simp
      | succ k => rw [show k+1+l-1 = k+1-1+l by omega]
    have hl : l * A n (k+l-1) = l * A n (k+(l-1)) := by
      cases l with
      | zero => simp
      | succ l => rw [show k+(l+1)-1 = k+(l+1-1) by omega]
    have h : A (n+1) (k+l) =
        k * A n (k-1+l) + k * A n (k+1+l) +
        (l * A n (k+(l-1)) + l * A n (k+(l+1))) := by
      rw [A,add_mul,mul_add,mul_add,hk,hl,
        show k+1+l = k+l+1 by omega,show k+(l+1) = k+l+1 by omega]
    rw [this,h,ih,ih,ih,ih]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    have step (i t : ℕ) : A (i+1) t = t*(A i (t-1)+A i (t+1)) := rfl
    rw [show n+1-j = n-j+1 by omega,step j k,step (n-j) l]
    ring

private theorem bridge (n : ℕ) : A n 1 = 2^n * zigzag n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · decide
    by_cases hz : n = 0
    · subst n
      decide
    have h0 : A n 0 = 0 := by
      cases n with
      | zero => contradiction
      | succ m => simp [A]
    have h : A (n+1) 1 = A n (1+1) := by
      change 1 * (A n 0 + A n (1+1)) = _
      rw [h0,zero_add,one_mul]
    rw [h,binomial n 1 1,pow_succ,mul_assoc,zigzag_recurrence (by omega),Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [ih j (by omega), ih (n-j) (by omega)]
    have he : 2^n = (2:ℕ)^j * 2^(n-j) := by
      rw [← pow_add,show j+(n-j)=n by omega]
    rw [he]
    ring

def T (p : ℕ) (f : ℕ → ZMod p) (k : ℕ) : ZMod p :=
  (k : ZMod p) * (f (k - 1) + f (k + 1))

private lemma T_add (p : ℕ) (f g : ℕ → ZMod p) :
    T p (fun k => f k + g k) = fun k => T p f k + T p g k := by
  ext k; simp only [T]; ring

private lemma T_smul (p : ℕ) (c : ZMod p) (f : ℕ → ZMod p) :
    T p (fun k => f k * c) = fun k => T p f k * c := by
  ext k; simp only [T]; ring

private lemma T_iter_add (p m : ℕ) (f g : ℕ → ZMod p) :
    (T p)^[m] (fun k => f k + g k) = fun k => (T p)^[m] f k + (T p)^[m] g k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, T_add]

private lemma T_iter_smul (p m : ℕ) (c : ZMod p) (f : ℕ → ZMod p) :
    (T p)^[m] (fun k => f k * c) = fun k => (T p)^[m] f k * c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T_smul]

/-- Agreement on `0, …, p` survives the walk, since the weights vanish at `0` and `p`. -/
private lemma T_iter_congr_le {p : ℕ} (m : ℕ) {f g : ℕ → ZMod p}
    (hfg : ∀ k ≤ p, f k = g k) : ∀ k ≤ p, (T p)^[m] f k = (T p)^[m] g k := by
  induction m with
  | zero => exact hfg
  | succ m ih =>
    intro k hk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases hk.lt_or_eq with h | rfl
    · simp only [T]
      rw [ih (k - 1) (by omega), ih (k + 1) h]
    · simp [T]

private def Good (p D : ℕ) (f : ℕ → ZMod p) : Prop :=
  ∀ k ≤ p, (T p)^[D + 1] f k = T p f k

private lemma Good_congr {p D : ℕ} {f g : ℕ → ZMod p}
    (hfg : ∀ k ≤ p, f k = g k) (hg : Good p D g) : Good p D f := fun k hk => by
  rw [T_iter_congr_le (D + 1) hfg k hk, hg k hk]
  exact (T_iter_congr_le 1 hfg k hk).symm

private lemma Good_add {p D : ℕ} {f g : ℕ → ZMod p}
    (hf : Good p D f) (hg : Good p D g) : Good p D (fun k => f k + g k) := by
  intro k hk
  simp only [T_iter_add, T_add, hf k hk, hg k hk]

private lemma Good_smul {p D : ℕ} (c : ZMod p) {f : ℕ → ZMod p}
    (hf : Good p D f) : Good p D (fun k => f k * c) := by
  intro k hk
  simp only [T_iter_smul, T_smul, hf k hk]

private lemma Good_sum {p D : ℕ} (m : ℕ) (F : ℕ → ℕ → ZMod p)
    (hF : ∀ i < m, Good p D (F i)) : Good p D (fun k => ∑ i ∈ range m, F i k) := by
  induction m with
  | zero =>
    have h : T p (fun _ => 0) = fun _ => 0 := funext fun k => by simp [T]
    intro k _
    simp [h, Function.iterate_fixed h]
  | succ m ih =>
    simpa only [sum_range_succ] using
      Good_add (ih fun i hi => hF i (by omega)) (hF m (by omega))

private lemma Good_T {p D : ℕ} {f : ℕ → ZMod p} (hf : Good p D f) : Good p D (T p f) := by
  intro k hk
  rw [← Function.iterate_succ_apply (T p) (D + 1) f, Function.iterate_succ_apply' (T p) (D + 1) f]
  exact T_iter_congr_le 1 hf k hk

/-- If `g` and `g + c • f` are good and `c ≠ 0`, then `f` is good. -/
private lemma Good_solve {p D : ℕ} [Fact p.Prime] {c : ZMod p} {f g : ℕ → ZMod p}
    (hc : c ≠ 0) (h : Good p D (fun k => g k + f k * c)) (hg : Good p D g) : Good p D f :=
  Good_congr (fun k _ => by rw [mul_neg_one, add_neg_cancel_comm, mul_inv_cancel_right₀ hc])
    (Good_smul c⁻¹ (Good_add h (Good_smul (-1) hg)))

/-- The walk raises the degree of `k ^ j` by one, with leading coefficient two. -/
private lemma pow_expand (p j k : ℕ) : T p (fun n => (n : ZMod p) ^ j) k =
    ∑ i ∈ range (j + 1), (k : ZMod p) ^ (i + 1) * ((j.choose i : ZMod p) * (1 + (-1) ^ (j - i))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [T, pow_succ]
  simp only [T]
  rw [Nat.cast_pred hk, Nat.cast_add_one, sub_eq_add_neg, add_pow, add_pow, ← sum_add_distrib,
    mul_sum]
  exact sum_congr rfl fun i _ => by ring

private lemma Good_pow {p D : ℕ} [Fact p.Prime] (h2 : p ≠ 2)
    (one : ∀ k : ℕ, (T p)^[D + 1] (fun _ => 1) k = T p (fun _ => 1) k) :
    ∀ j : ℕ, Good p D (fun k => (k : ZMod p) ^ j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact fun k _ => by simpa using one k
    | m + 1 =>
      exact Good_solve
        (by simpa [one_add_one_eq_two] using Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n]))
        (Good_congr (fun k _ => ((pow_expand p m k).trans (sum_range_succ _ m)).symm)
          (Good_T (ih m (by omega))))
        (Good_sum m _ fun i hi => Good_smul _ (ih (i + 1) (by omega)))

private lemma Good_shift_pow {p D : ℕ} [Fact p.Prime] (h2 : p ≠ 2)
    (one : ∀ k : ℕ, (T p)^[D + 1] (fun _ => 1) k = T p (fun _ => 1) k)
    (a : ZMod p) (m : ℕ) : Good p D (fun k => ((k : ZMod p) + a) ^ m) :=
  Good_congr (fun _ _ => add_pow _ _ _)
    (Good_sum _ _ fun i _ => Good_smul _ (Good_smul _ (Good_pow h2 one i)))

/-- Lagrange interpolation on `0, …, p - 1` by the functions `1 - (k - a) ^ (p - 1)`. -/
theorem transfer {p D : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (one : ∀ k : ℕ, (T p)^[D + 1] (fun _ => 1) k = T p (fun _ => 1) k)
    (f : ℕ → ZMod p) (h : f 0 = f p) :
    (T p)^[D + 1] f 1 = T p f 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have := hp.two_le
  have H (k : ℕ) (hk : k < p) :
      f k = ∑ a ∈ range p, (1 + ((k : ZMod p) + -a) ^ (p - 1) * -1) * f a := by
    rw [sum_eq_single_of_mem k (mem_range.2 hk), add_neg_cancel, zero_pow (by omega : p - 1 ≠ 0)]
    · ring
    intro a ha hak
    have : (k : ZMod p) + -a ≠ 0 := mt add_neg_eq_zero.1 fun e => hak
      (((ZMod.natCast_eq_natCast_iff _ _ _).1 e.symm).eq_of_lt_of_lt (mem_range.1 ha) hk)
    rw [ZMod.pow_card_sub_one_eq_one this]
    ring
  exact Good_congr (fun k hk => hk.lt_or_eq.elim (H k) fun e => by
      rw [e, ← h, ZMod.natCast_self]; simpa using H 0 (by omega))
    (Good_sum _ _ fun a _ => Good_smul _ (Good_add (fun k _ => one k)
      (Good_smul (-1) (Good_shift_pow h2 one (-a) _)))) 1 (by omega)

private theorem walk (p n k : ℕ) :
    (T p)^[n] (fun _ => 1) k = (A n k : ZMod p) := by
  induction n generalizing k with
  | zero => simp [A]
  | succ n ih =>
    rw [Function.iterate_succ_apply', T, ih, ih, A]
    push_cast
    rfl

private theorem after_multiple {p k : ℕ} (hk : (k : ZMod p) = 0) (n : ℕ) :
    (A n (k+1) : ZMod p) = A n 1 := by
  rw [binomial n k 1, sum_range_succ']
  have hz : (∑ j ∈ range n, ((n.choose (j+1) * (A (j+1) k * A (n-(j+1)) 1) : ℕ) : ZMod p)) = 0 := by
    refine sum_eq_zero ?_
    intro j _
    rw [A]
    push_cast
    rw [hk]
    ring
  rw [Nat.cast_add,Nat.cast_sum,hz,zero_add]
  simp [A]

private theorem all_periodic {p D : ℕ} (hp : p.Prime)
    (period : ∀ n : ℕ, 1 ≤ n → (A (n+D) 1 : ZMod p) = A n 1) :
    ∀ k n : ℕ, 1 ≤ n → (A (n+D) k : ZMod p) = A n k := by
  let : Fact p.Prime := ⟨hp⟩
  have zero (n : ℕ) (hn : 1 ≤ n) : A n 0 = 0 := by
    cases n <;> simp_all [A]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hn
    cases k with
    | zero => rw [zero _ (by omega),zero _ hn]
    | succ k =>
      by_cases hk : (k : ZMod p) = 0
      · rw [after_multiple hk,after_multiple hk]
        exact period n hn
      have h := ih k (by omega) (n+1) (by omega)
      have hprev := ih (k-1) (by omega) n hn
      have ste (l : ℕ) : A (l+1) k = k * (A l (k-1) + A l (k+1)) := rfl
      rw [show n+1+D=n+D+1 by omega,ste (n+D),ste n] at h
      push_cast at h
      rw [hprev] at h
      exact add_left_cancel (mul_left_cancel₀ hk h)

private theorem lift {p D : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (period : ∀ n : ℕ, 1 ≤ n → (A (n+D) 1 : ZMod p) = A n 1)
    (m : ℕ) (hm : 3 ≤ m) :
    (A (m+D+D) 1 : ZMod (p^2)) - A (m+D) 1 = A (m+D) 1 - A m 1 := by
  have hall := all_periodic hp period
  have div (n k : ℕ) : ∃ t : ℤ,
      (A (n+1+D) k : ℤ) - A (n+1) k = p*t := by
    apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
    push_cast
    rw [hall _ _ (by omega),sub_self]
  choose q hq using div
  have step (n k : ℕ) : q (n+1) k = (k:ℤ)*(q n (k-1)+q n (k+1)) := by
    have hu := hq (n+1) k
    have hstep (i : ℕ) : A (i+1) k = k*(A i (k-1)+A i (k+1)) := rfl
    rw [show n+1+1+D = n+1+D+1 by omega,hstep (n+1+D),hstep (n+1)] at hu
    push_cast at hu
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linear_combination -hu + (k:ℤ)*hq n (k-1) + (k:ℤ)*hq n (k+1)
  let f (n k : ℕ) : ZMod p := q n k
  have evo (n : ℕ) : f (n+1) = T p (f n) := by
    funext k
    unfold f T
    rw [step]
    push_cast
    rfl
  have it (n j : ℕ) : (T p)^[j] (f n) = f (n+j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,← evo,Nat.add_assoc]
  have fd (n : ℕ) : f (n+2+D) 1 = f (n+2) 1 := by
    have equal : f (n+1) 0 = f (n+1) p := by
      rw [evo]
      simp [T]
    have hx := transfer (D := D) hp h2 (fun k => by
      rw [walk, add_comm D, hall k 1 le_rfl]; exact (walk p 1 k).symm) (f (n+1)) equal
    rw [it,← evo,show n+1+(D+1) = n+2+D by omega] at hx
    exact hx
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m=n+3 := ⟨m-3,by omega⟩
  have eq : ((q (n+2+D) 1 - q (n+2) 1 : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (fd n)
  obtain ⟨t,ht⟩ := (CharP.intCast_eq_zero_iff (ZMod p) p _).mp eq
  have hj : (A (n+3+D+D) 1 : ℤ) - A (n+3+D) 1 -
      (A (n+3+D) 1 - A (n+3) 1) = ((p^2:ℕ) : ℤ)*t := by
    have h := hq (n+2+D) 1
    rw [show n+2+D+1=n+3+D by omega] at h
    push_cast
    linear_combination h - hq (n+2) 1 + (p:ℤ)*ht
  have hh := (CharP.intCast_eq_zero_iff (ZMod (p^2)) (p^2) _).mpr (show (↑(p^2:ℕ) : ℤ) ∣ _ from ⟨t,hj⟩)
  push_cast at hh
  exact sub_eq_zero.mp hh

private theorem product_aux (p a b c d : ℕ)
    (hab : (a : ZMod p) = b) (hcd : (c : ZMod p) = d) :
    ((a : ZMod (p^2)) - b) * (c - (d : ZMod (p^2))) = 0 := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (((b:ℤ) - a) * (d - c)) (p^2)).2 (by
    rw [Nat.cast_pow, sq]
    exact mul_dvd_mul ((ZMod.natCast_eq_natCast_iff _ _ _).1 hab).dvd
      ((ZMod.natCast_eq_natCast_iff _ _ _).1 hcd).dvd)
  push_cast at this
  linear_combination this

private theorem lift_walk {p D : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p-1 ∣ D) (E : ℕ → ℕ) (ha : ∀ n : ℕ, A n 1 = 2^n * E n)
    (he : ∀ n : ℕ, 1 ≤ n → E (n+D) ≡ E n [MOD p])
    (n : ℕ) (hn : 3 ≤ n) :
    (E (n+D+D) : ZMod (p^2)) - E (n+D) = E (n+D) - E n := by
  have : Fact p.Prime := ⟨hp⟩
  have ep (i : ℕ) (hi : 1 ≤ i) : (E (i+D) : ZMod p) = E i :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he i hi)
  have hu : ((2^D : ℕ) : ZMod p) = (1 : ℕ) := by
    obtain ⟨j,rfl⟩ := hd
    push_cast
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one
      (Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n])), one_pow]
  have h := lift hp h2 (fun i hi => by
    rw [ha, ha]; push_cast at hu ⊢; rw [pow_add, hu, mul_one, ep i hi]) n hn
  have haa := product_aux p _ _ _ _ hu hu
  have hae := product_aux p _ _ _ _ hu (ep (n+D) (by omega))
  rw [ha, ha, ha] at h
  push_cast at h haa hae
  apply (show IsUnit ((2 : ZMod (p^2))^n) by simpa using ((ZMod.isUnit_iff_coprime 2 _).2
    (((Nat.coprime_primes Nat.prime_two hp).2 h2.symm).pow_right 2)).pow n).mul_right_cancel
  rw [pow_add,pow_add] at h
  linear_combination h - (2 : ZMod (p^2))^n * E (n+D+D) * haa -
    2 * (2 : ZMod (p^2))^n * hae

private theorem affine {p D : ℕ} (E : ℕ → ℕ)
    (per : ∀ i : ℕ, 1 ≤ i → E (i+D) ≡ E i [MOD p])
    (diff : ∀ i : ℕ, 3 ≤ i →
      (E (i+D+D) : ZMod (p^2)) - E (i+D) = E (i+D) - E i)
    (n : ℕ) (hn : 3 ≤ n) (j : ℕ) :
    (E (n+j*D) : ZMod (p^2)) = E n +
      ((j%p : ℕ) : ZMod (p^2)) * ((E (n+D) : ZMod (p^2)) - E n) := by
  let d := (E (n+D) : ZMod (p^2)) - E n
  have H (i : ℕ) :
      (E (n+i*D+D) : ZMod (p^2)) - E (n+i*D) = d := by
    induction i with
    | zero => simp [d]
    | succ i ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,diff _ (by omega)]
      exact ih
  have K (i : ℕ) : (E (n+i*D) : ZMod (p^2)) = E n + i*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      push_cast
      linear_combination H i + ih
  have h := product_aux p p 0 (E (n+D)) (E n) (by simp)
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (per n (by omega)))
  have hz : (p : ZMod (p^2))*d = 0 := by simpa [d] using h
  have ht := congrArg (fun t : ℕ => (t : ZMod (p^2))) (Nat.mod_add_div j p)
  push_cast at ht
  change _ = _ + _ * d
  rw [K,← ht,add_mul,mul_right_comm (p : ZMod (p^2)),hz,zero_mul,add_zero]


end ZigLift

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hp h2
  dsimp only
  intro n hn j
  have per := OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1.zigzag_mod_prime_periodic hp h2
  exact ZigLift.affine _ per
    (ZigLift.lift_walk hp h2 (Nat.dvd_lcm_left (p-1) 4) _ ZigLift.bridge per) n hn j
