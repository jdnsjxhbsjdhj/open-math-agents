import FormalConjectures.OEIS.«223086»

/-! A logarithmic discrepancy bound for primitive cycles. Only odd inputs
congruent to one modulo four can enlarge the product, and only the other
odd class can reduce it. The residual asks for one biased prefix at a
multiple of each grid size. No backwards frequencies are assumed. -/
namespace OMA.R_OeisA223086_conjecture_R3
open Function Finset OeisA223086


private theorem overhead (p : ℕ) (large : 1100 ≤ p) : (p+1)^1000 ≤ 2^(10*p) := by
  have aux (q : ℕ) (hq : 11 ≤ q) : 100*(q+1) ≤ 2^q := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q h ih => rw [pow_succ]; omega
  have q := aux (p/100) (by omega)
  calc
    _ ≤ (2^(p/100))^1000 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem band (p b : ℕ) (big : 1100 ≤ p)
    (h : (2^(p+b))^12 ≤ (p+1)*(3^p)^12 ∧ (3^p)^12 ≤ (p+1)*(2^(p+b))^12) :
    584*p ≤ 1000*b ∧ 1000*b ≤ 586*p := by
  have lo : (2:ℕ)^(10+1584*12) ≤ 3^(12*1000) := by decide +kernel
  have hi : (2:ℕ)^10 * 3^(12*1000) ≤ 2^(1586*12) := by decide +kernel
  have pwr (a d : ℕ) : ((a^d)^12)^1000 = (a^(12*1000))^d := by
    simp only [← pow_mul]
    rw [show d*12*1000=12*1000*d by ring]
  constructor
  · have u := Nat.pow_le_pow_left h.2 1000
    rw [mul_pow,pwr] at u
    have v := le_trans (Nat.pow_le_pow_left lo p)
      (u.trans (Nat.mul_le_mul_right _ (overhead p big)))
    simp only [← pow_mul,← pow_add] at v
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v
    omega
  · have u := Nat.pow_le_pow_left h.1 1000
    rw [mul_pow,pwr 3] at u
    have v := u.trans (Nat.mul_le_mul_right _ (overhead p big))
    have w := Nat.pow_le_pow_left hi p
    rw [mul_pow,← pow_mul 2 10 p] at w
    have z := v.trans w
    simp only [← pow_mul] at z
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp z
    omega

set_option maxRecDepth 10000 in
private theorem no_short (p : ℕ) (pos : 0 < p) (h : step^[p] 64 = 64) : 1100 ≤ p := by
  let F (x : ℕ) := if step x = 64 then 0 else step x
  have zero : F 0 = 0 := by rfl
  have test : F^[1100] 64 ≠ 0 := by
    unfold F
    decide +kernel
  have avoid (i : ℕ) (hi : i ≤ 1100) : F^[i] 64 ≠ 0 := by
    intro eq
    apply test
    rw [← Nat.sub_add_cancel hi,iterate_add_apply,eq]
    exact Function.iterate_fixed zero _
  have agrees (i : ℕ) (hi : i ≤ 1100) : F^[i] 64 = step^[i] 64 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have nz := avoid (i+1) hi
      rw [iterate_succ_apply',ih (by omega)] at nz ⊢
      rw [iterate_succ_apply' step]
      unfold F at nz ⊢
      split at nz
      · exact (nz rfl).elim
      · rename_i h; rw [if_neg h]
  by_contra! less
  have nz := avoid p less.le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [iterate_succ_apply'] at h
  rw [iterate_succ_apply',agrees _ (by omega)] at nz
  exact nz (if_pos h)

private theorem inject : Injective step := by
  intro x y h
  unfold step at h
  split_ifs at h <;> omega

-- Uses: #1930305 (@SudoMichel), small cycles exclude inputs below eight.
private theorem large (i : ℕ) : 8 ≤ step^[i] 64 := by
  by_contra! small
  have loop (x : ℕ) (hx : x < 8) : step^[10] x = x := by
    interval_cases x <;> decide
  have v := loop _ small
  rw [← iterate_add_apply,add_comm,iterate_add_apply] at v
  exact (by decide : step^[10] 64 ≠ 64) ((inject.iterate i) v)

private theorem repeats (p t : ℕ) (ret : step^[p] 64 = 64) :
    (∑ i ∈ range (p*t), (step^[i] 64)%2) =
    (∑ i ∈ range p, (step^[i] 64)%2)*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,add_comm,sum_range_add,Nat.mul_succ,add_comm (_ * t)]
    have eq (i : ℕ) : step^[p+i] 64 = step^[i] 64 := by
      rw [add_comm,iterate_add_apply,ret]
    simp_rw [eq,ih]

def H1 : Prop :=
  ∀ (p : ℕ) (x : ℕ → ℕ), (∀ i, x (i+1) = step (x i)) →
    x p = x 0 → Set.InjOn x ↑(range p) → (∀ i, 8 ≤ x i) →
    let b := ∑ i ∈ range p, x i%2
    (2^(p+b))^12 ≤ (p+1)*(3^p)^12 ∧ (3^p)^12 ≤ (p+1)*(2^(p+b))^12

def H2 : Prop :=
  ∀ d : ℕ, 1100 ≤ d → ∃ t : ℕ, 0 < t ∧
    let b := ∑ i ∈ range (d*t), (step^[i] 64)%2
    1000*b < 584*(d*t) ∨ 586*(d*t) < 1000*b

theorem main : H1 → H2 → type_of% @OeisA223086.conjecture := by
  intro window escape i j hi hj same
  let p := minimalPeriod step 64
  have no : p=0 := by
    by_contra h
    have ret : step^[p] 64 = 64 := isPeriodicPt_minimalPeriod step 64
    have big := no_short p (Nat.pos_of_ne_zero h) ret
    have inj : Set.InjOn (fun i => step^[i] 64) ↑(range p) := by
      intro u hu v hv e
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
        (mem_range.mp hu) (mem_range.mp hv)).mp e
    have b := band _ _ big (window p (fun i => step^[i] 64)
      (fun i => iterate_succ_apply' _ _ _) ret inj large)
    obtain ⟨t,_,e⟩ := escape p big
    dsimp only at e b
    rw [repeats p t ret,← mul_assoc,← mul_assoc,← mul_assoc] at e
    exact e.elim (not_lt_of_ge (Nat.mul_le_mul_right t b.1))
      (not_lt_of_ge (Nat.mul_le_mul_right t b.2))
  have avoid (u v : ℕ) (lt : u < v) (eq : step^[u] 64 = step^[v] 64) : False := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [iterate_add_apply] at eq
    have per : IsPeriodicPt step d 64 := (inject.iterate u) eq.symm
    exact (Nat.ne_of_gt (per.minimalPeriod_pos (by omega))) no
  unfold a at same
  rcases lt_trichotomy (i-1) (j-1) with l|e|g
  · exact (avoid _ _ l same).elim
  · omega
  · exact (avoid _ _ g same.symm).elim

end OMA.R_OeisA223086_conjecture_R3

