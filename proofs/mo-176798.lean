import OMAStatements.S_mo_176798

-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_176798

namespace OMA.P_mo_176798

def value {R : Type*} [Ring R] (x : R) (s : Finset ℕ) : R := ∑ i ∈ s, x ^ i

def next : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

def shift (s : Finset ℕ) : Finset ℕ := s.map next

theorem mem_shift {s : Finset ℕ} {n : ℕ} : n.succ ∈ shift s ↔ n ∈ s :=
  Finset.mem_map' next

theorem zero_not_shift (s : Finset ℕ) : 0 ∉ shift s := by
  simp [shift, Finset.mem_map, next]

theorem value_shift {R : Type*} [Ring R] (x : R) (s : Finset ℕ) :
    value x (shift s) = x * value x s := by
  simp only [value, shift, Finset.sum_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => pow_succ' x i

def tail (s : Finset ℕ) : Finset ℕ := (s.erase 0).image Nat.pred

theorem mem_tail {s : Finset ℕ} {n : ℕ} : n ∈ tail s ↔ n.succ ∈ s := by
  simp only [tail, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨i, ⟨hi, hs⟩, rfl⟩
    cases i with
    | zero => contradiction
    | succ i => exact hs
  · intro h
    exact ⟨n.succ, ⟨Nat.succ_ne_zero _, h⟩, rfl⟩

def put (b : Bool) (s : Finset ℕ) : Finset ℕ :=
  if b then insert 0 (shift s) else shift s

theorem put_tail (s : Finset ℕ) : put (decide (0 ∈ s)) (tail s) = s := by
  ext n
  cases n with
  | zero => by_cases h : 0 ∈ s <;> simp [put, h, zero_not_shift]
  | succ n => by_cases h : 0 ∈ s <;> simp [put, h, mem_shift, mem_tail]

theorem value_put {R : Type*} [Ring R] (x : R) (b : Bool) (s : Finset ℕ) :
    value x (put b s) = (if b then 1 else 0) + x * value x s := by
  cases b with
  | false => simp [put, value_shift]
  | true =>
    simp only [put, Bool.true_eq, if_true]
    rw [show value x (insert 0 (shift s)) = 1 + value x (shift s) by
      simp [value, Finset.sum_insert, zero_not_shift], value_shift]

theorem injective_bounded (k : ℕ) (s t : Finset ℕ)
    (hs : ∀ n ∈ s, n < k) (ht : ∀ n ∈ t, n < k)
    (h : value (-2 : ℤ) s = value (-2) t) : s = t := by
  induction k generalizing s t with
  | zero =>
    ext n
    exact ⟨fun hn => (Nat.not_lt_zero _ (hs n hn)).elim,
      fun hn => (Nat.not_lt_zero _ (ht n hn)).elim⟩
  | succ k ih =>
    have he := h
    rw [← put_tail s, ← put_tail t] at he
    simp only [value_put] at he
    have hd : decide (0 ∈ s) = decide (0 ∈ t) := by
      by_cases h₁ : 0 ∈ s <;> by_cases h₂ : 0 ∈ t <;>
        simp [h₁, h₂] at he ⊢ <;> omega
    rw [hd] at he
    have hv : value (-2 : ℤ) (tail s) = value (-2) (tail t) := by omega
    have hh := ih (tail s) (tail t)
      (fun n hn => Nat.lt_of_succ_lt_succ (hs _ (mem_tail.mp hn)))
      (fun n hn => Nat.lt_of_succ_lt_succ (ht _ (mem_tail.mp hn))) hv
    calc
      s = put (decide (0 ∈ s)) (tail s) := (put_tail s).symm
      _ = put (decide (0 ∈ t)) (tail t) := by rw [hd, hh]
      _ = t := put_tail t

theorem negabinary : Function.Bijective (value (-2 : ℤ)) := by
  constructor
  · intro s t h
    apply injective_bounded (max (s.sup id) (t.sup id) + 1) s t _ _ h
    · intro n hn
      exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hn).trans (le_max_left _ _))
    · intro n hn
      exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hn).trans (le_max_right _ _))
  · have go (k : ℕ) : ∀ z : ℤ, z.natAbs = k → ∃ s, value (-2 : ℤ) s = z := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro z hz
        by_cases h₀ : z = 0
        · exact ⟨∅, by simp [value, h₀]⟩
        by_cases h₁ : z = -1
        · exact ⟨{0, 1}, by norm_num [value, h₁]⟩
        have hlt : (-(z / 2)).natAbs < k := by
          rw [← hz, ← Int.ofNat_lt, ← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, abs_lt]
          have ha := le_abs_self z
          have hb := neg_le_abs z
          omega
        obtain ⟨s, hs⟩ := ih _ hlt (-(z / 2)) rfl
        refine ⟨put (decide (z % 2 = 1)) s, ?_⟩
        rw [value_put, hs]
        by_cases h : z % 2 = 1 <;> simp [h] <;> omega
    exact fun z => go _ z rfl

end OMA.P_mo_176798

open OMA.P_mo_176798

theorem OMA.solution : type_of% @OMA.S_mo_176798.main := by
  refine ⟨negabinary, by norm_num, ?_⟩
  intro R _ x hx hc
  change Function.Bijective (value x) at hx
  have hfix : x * (x + (1 + 1)) = x + (1 + 1) := by
    calc
      x * (x + (1 + 1)) = (x + x ^ 2) + x := by noncomm_ring
      _ = x + (1 + 1) := by rw [← hc, add_comm]
  obtain ⟨s, hs⟩ := hx.surjective (x + (1 + 1))
  have hss : shift s = s := hx.injective (by rw [value_shift, hs, hfix])
  have hempty : s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n
    induction n with
    | zero => rw [← hss]; exact zero_not_shift s
    | succ n ih =>
      intro hn
      exact ih (mem_shift.mp (hss.symm ▸ hn))
  have hxneg : x = (-2 : ℤ) := by
    rw [hempty] at hs
    simp only [value, Finset.sum_empty] at hs
    push_cast
    exact eq_neg_of_add_eq_zero_left (by simpa only [one_add_one_eq_two] using hs.symm)
  have hmap (t : Finset ℕ) : Int.castRingHom R (value (-2 : ℤ) t) = value x t := by
    simp only [value, map_sum, map_pow]
    congr 1
    funext n
    change ((-2 : ℤ) : R) ^ n = x ^ n
    rw [hxneg]
  have hbij : Function.Bijective (Int.castRingHom R) := by
    constructor
    · intro a b hab
      obtain ⟨u, rfl⟩ := negabinary.surjective a
      obtain ⟨v, rfl⟩ := negabinary.surjective b
      rw [hmap, hmap] at hab
      rw [hx.injective hab]
    · intro r
      obtain ⟨t, ht⟩ := hx.surjective r
      exact ⟨value (-2 : ℤ) t, (hmap t).trans ht⟩
  exact ⟨RingEquiv.ofBijective (Int.castRingHom R) hbij, hxneg.symm⟩
