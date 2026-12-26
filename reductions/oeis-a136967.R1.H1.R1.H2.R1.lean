import OMAReductions.R_oeis_a136967_R1_H1_R1

/-!
Read five digits from the left. If a is the leading block, write
a t ≤ k < (a+1)t with t a power of ten. The square, truncated by
10000 t², still uses only the allowed digits. This gives an interval
of at most ten candidate integers, independently of the length of k.
-/
namespace OMA.R_oeis_a136967_R1_H1_R1_H2_R1

open OMA.S_oeis_a136967
open OMA.R_oeis_a136967_R1 (strip_one test_digits)

/-- The surviving leading blocks near 1114, with the original low digits. -/
def H1 : Prop :=
  ∀ k d : ℕ, (k / 10^d = 111411 ∨ k / 10^d = 111414) →
    (k%100000=32421 ∨ k%100000=42421 ∨ k%100000=13421 ∨ k%100000=23421) →
    UsesDigits k → UsesDigits (k^2) → False

/-- Exclude the surviving leading blocks near a string of threes. -/
def H2 : Prop :=
  ∀ k d : ℕ, (k / 10^d = 33333 ∨ k / 10^d = 33334) →
    UsesDigits k → UsesDigits (k^2) → False

lemma drop_digits (k d : ℕ) (h : UsesDigits k) : UsesDigits (k / 10^d) := by
  induction d generalizing k with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih _ (strip_one h).2

lemma last_digit {k : ℕ} (hk : 0 < k) (hv : UsesDigits k) :
    ∃ a : Fin 4, k % 10 = a.val + 1 := by
  have h := hv _ (by rw [Nat.digits_def' (by decide : 1 < 10) hk]; exact List.mem_cons_self)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  exact ⟨⟨k%10-1, by omega⟩, by change k%10 = (k%10-1)+1; omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ a b c d e : Fin 4,
    let r := a.val+1 + 10*(b.val+1) + 100*(c.val+1) + 1000*(d.val+1) + 10000*(e.val+1)
    ∀ i : Fin 10, let q := r^2/10000+i.val
    q ≤ (r+1)^2/10000 →
    (Nat.digits 10 q).all (fun v => decide (v ∈ ({1,2,3,4} : Finset ℕ))) = true →
    r=11141 ∨ r=11142 ∨ r=11144 ∨ r=33333 ∨ r=33334 := by
  decide +kernel

private lemma square_window (k d b : ℕ) (hs : UsesDigits (k^2)) :
    ∃ q, UsesDigits q ∧ (k/10^d)^2/10^b ≤ q ∧ q ≤ (k/10^d+1)^2/10^b := by
  let t := 10^d
  let r := k/t
  have ht : 0 < t := pow_pos (by decide) _
  let q := k^2/t^2/10^b
  have hq : UsesDigits q := by
    have h := drop_digits (k^2) (d*2+b) hs
    simpa [q,t,pow_add,pow_mul,Nat.div_div_eq_div_mul] using h
  have low : r*t ≤ k := Nat.div_mul_le_self _ _
  have high : k < (r+1)*t := (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_self r)
  have l₂ : r^2 ≤ k^2/t^2 := (Nat.le_div_iff_mul_le (pow_pos ht 2)).2 (by
    simpa only [mul_pow] using Nat.pow_le_pow_left low 2)
  have u₂ : k^2/t^2 < (r+1)^2 := (Nat.div_lt_iff_lt_mul (pow_pos ht 2)).2 (by
    simpa only [mul_pow] using Nat.pow_lt_pow_left high (by decide : 2 ≠ 0))
  exact ⟨q,hq,Nat.div_le_div_right l₂,Nat.div_le_div_right u₂.le⟩

lemma leading {k : ℕ} (large : 10000 ≤ k) (hk : UsesDigits k) (hs : UsesDigits (k^2)) :
    ∃ d : ℕ, let r := k / 10^d
             r=11141 ∨ r=11142 ∨ r=11144 ∨ r=33333 ∨ r=33334 := by
  have hl : 4 ≤ Nat.log 10 k := Nat.le_log_of_pow_le (by decide) large
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hl
  let t := 10^d
  have ht : 0 < t := pow_pos (by decide) _
  let r := k/t
  have hlo := Nat.pow_log_le_self 10 (show k ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 10) k
  rw [hd, pow_add] at hlo
  rw [hd, pow_succ, pow_add] at hhi
  have rl : 10000 ≤ r := (Nat.le_div_iff_mul_le ht).2 (by simpa [t] using hlo)
  have ru : r < 100000 := (Nat.div_lt_iff_lt_mul ht).2 (by dsimp [t]; norm_num at hhi ⊢; linarith)
  have hr : UsesDigits r := drop_digits k d hk
  obtain ⟨a,ha⟩ := last_digit (show 0 < r by omega) hr
  obtain ⟨b,hb⟩ := last_digit (show 0 < r/10 by omega) (strip_one hr).2
  obtain ⟨c,hc⟩ := last_digit (show 0 < r/100 by omega) (drop_digits r 2 hr)
  obtain ⟨f,hf⟩ := last_digit (show 0 < r/1000 by omega) (drop_digits r 3 hr)
  obtain ⟨e,he⟩ := last_digit (show 0 < r/10000 by omega) (drop_digits r 4 hr)
  have encode : a.val+1 + 10*(b.val+1) + 100*(c.val+1) + 1000*(f.val+1) + 10000*(e.val+1) = r := by omega
  have rmax : r ≤ 44444 := by omega
  obtain ⟨q,hq,ql,qu⟩ := square_window k d 4 hs
  change r^2/10000 ≤ q at ql
  change q ≤ (r+1)^2/10000 at qu
  have expand : (r+1)^2 = r^2+2*r+1 := by ring
  let i : Fin 10 := ⟨q-r^2/10000, by omega⟩
  have key := table a b c f e
  dsimp only at key
  rw [encode] at key
  have eqi : r^2/10000+i.val=q := by dsimp [i]; omega
  exact ⟨d, key i (eqi ▸ qu) (eqi ▸ (test_digits q).mp hq)⟩

private lemma left_table (r : ℕ) (hr : r=11141 ∨ r=11142 ∨ r=11144) :
    ∀ a : Fin 4, let v := r*10+a.val+1
    ∀ i : Fin 4, let q := v^2/100000+i.val
    q ≤ (v+1)^2/100000 →
    (Nat.digits 10 q).all (fun z => decide (z ∈ ({1,2,3,4} : Finset ℕ))) = true →
    v=111411 ∨ v=111414 := by
  rcases hr with rfl|rfl|rfl <;> decide +kernel

private lemma refine_left {k d : ℕ} (hr : k/10^d=11141 ∨ k/10^d=11142 ∨ k/10^d=11144)
    (hk : UsesDigits k) (hs : UsesDigits (k^2)) :
    ∃ e : ℕ, k/10^e=111411 ∨ k/10^e=111414 := by
  cases d with
  | zero =>
    simp only [pow_zero,Nat.div_one] at hr
    have bad := (test_digits _).mp hs
    rcases hr with rfl|rfl|rfl <;> exfalso <;> revert bad <;> decide +kernel
  | succ d =>
    let v := k/10^d
    let r := v/10
    simp only [pow_succ, ← Nat.div_div_eq_div_mul] at hr
    change r=11141 ∨ r=11142 ∨ r=11144 at hr
    have pos : 0 < v := by dsimp [r] at hr; omega
    obtain ⟨a,ha⟩ := last_digit pos (drop_digits k d hk)
    have enc : r*10+a.val+1=v := by dsimp [r]; omega
    have vmax : v ≤ 111449 := by dsimp [r] at hr; omega
    obtain ⟨q,hq,ql,qu⟩ := square_window k d 5 hs
    change v^2/100000 ≤ q at ql
    change q ≤ (v+1)^2/100000 at qu
    have expand : (v+1)^2 = v^2+2*v+1 := by ring
    let i : Fin 4 := ⟨q-v^2/100000, by omega⟩
    have key := left_table r hr a
    dsimp only at key
    rw [enc] at key
    have eqi : v^2/100000+i.val=q := by dsimp [i]; omega
    exact ⟨d,key i (eqi ▸ qu) (eqi ▸ (test_digits _).mp hq)⟩

theorem main : H1 → H2 → OMA.R_oeis_a136967_R1_H1_R1.H2 := by
  intro left right k large suffix hk hs _
  obtain ⟨d,h⟩ := leading large hk hs
  by_cases near : k/10^d = 33333 ∨ k/10^d = 33334
  · exact right k d near hk hs
  · obtain ⟨e,he⟩ := refine_left (d := d) (by tauto) hk hs
    exact left k e he suffix hk hs

end OMA.R_oeis_a136967_R1_H1_R1_H2_R1
