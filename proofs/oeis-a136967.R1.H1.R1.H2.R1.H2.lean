import OMAReductions.R_oeis_a136967_R1_H1_R1_H2_R1

/-!
If the leading digits are 33333 or 33334, the square forces the root
above one third of its decimal scale. At the first 4 following a run of
threes, the square would lie in a gap between admissible digit blocks.
-/
namespace OMA.LeadingThrees
open OMA.S_oeis_a136967
open OMA.R_oeis_a136967_R1 (base_eq split_digits lock strip_one)
open OMA.R_oeis_a136967_R1_H1_R1_H2_R1 (drop_digits)

private lemma min_square {x e : ℕ} (h : 10^e ≤ x) (hx : UsesDigits x) :
    10*10^e ≤ 9*x+1 := by
  obtain ⟨a,q,he,al,au,_⟩ := split_digits e x h hx
  have base := base_eq e
  have hq : 0 < q := by
    by_contra! hz
    have : q = 0 := by omega
    simp [this] at he
    omega
  have := Nat.le_mul_of_pos_right (10^e) hq
  omega

private lemma gap {x e m : ℕ} (hx : UsesDigits x) (he : 10^e ≤ x) :
    9*x+1 ≤ 10^e*10^m+3*10^e ∨ 10^e*10^m+9*10^e ≤ 9*x+1 := by
  obtain ⟨a,q,hx',al,au,_⟩ := split_digits e x he hx
  let p := 10^e
  let j := (10^m-1)/9
  have bp := base_eq e
  have bj : 10^m = 9*j+1 := base_eq m
  change x = a+p*q at hx'
  change 9*x+1 ≤ p*10^m+3*p ∨ p*10^m+9*p ≤ 9*x+1
  have low : p ≤ 9*a+1 := by dsimp [p]; omega
  have high : 9*a+1 ≤ 4*p := by dsimp [p]; omega
  rw [bj]
  by_cases h : q ≤ j
  · left
    nlinarith only [hx',high,Nat.mul_le_mul_left p h]
  · right
    nlinarith only [hx',low,Nat.mul_le_mul_left p (show j+1 ≤ q by omega)]

private lemma above_third {k d : ℕ} (hr : 33333 ≤ k / 10^d) (hs : UsesDigits (k^2)) :
    100000*10^d ≤ 3*k := by
  let t := 10^d
  have ht : 0 < t := pow_pos (by decide) _
  have h := (Nat.le_div_iff_mul_le ht).1 hr
  have hh := Nat.pow_le_pow_left h 2
  have hbase : 10^(9+2*d) = 1000000000*t^2 := by
    dsimp [t]; rw [pow_add, Nat.mul_comm 2 d, pow_mul]; norm_num
  have hb : 10^(9+2*d) ≤ k^2 := by rw [hbase]; nlinarith only [hh, sq_nonneg (t:ℤ)]
  have lower := min_square hb hs
  rw [hbase] at lower
  change 100000*t ≤ 3*k
  by_contra! small
  have bad := Nat.pow_le_pow_left (show 3*k+1 ≤ 100000*t by omega) 2
  nlinarith only [lower,bad,h,ht]

private lemma first_four {m d k : ℕ} (hm : 5 ≤ m)
    (hr : 3*(k/10^d) = 10^m+2) (hk : UsesDigits k) (hs : UsesDigits (k^2)) : False := by
  let A := 10^m
  let t := 10^d
  have ha : 100000 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 10) hm
  have ht : 0 < t := pow_pos (by decide) _
  have hr' : 3*(k/t) = A+2 := hr
  have htk : t ≤ k := by
    have h := (Nat.le_div_iff_mul_le ht).1 (show 1 ≤ k/t by omega)
    simpa using h
  obtain ⟨a,q,eq,_,au,_⟩ := split_digits d k htk hk
  have bt := base_eq d
  have amax : 3*a ≤ 2*t := by dsimp [t]; omega
  have alt : a < t := by dsimp [t]; omega
  change k = a+t*q at eq
  have eq' : q = k/t := (lock ht (eq.symm.trans (Nat.mod_add_div k t).symm)
    (by omega) (by have := Nat.mod_lt k ht; omega)).2
  rw [← eq'] at hr'
  have mid : 3*k = 3*a+(A+2)*t := by rw [← hr',eq]; ring
  have lo : (A+2)*t ≤ 3*k := by omega
  have hi : 3*k ≤ (A+4)*t := by nlinarith only [mid,amax]
  let p := A*t^2
  have hp : 10^(m+d*2) = p := by dsimp [p,A,t]; rw [pow_add,pow_mul]
  have ll := Nat.pow_le_pow_left lo 2
  have uu := Nat.pow_le_pow_left hi 2
  have pos : 0 < t^2 := pow_pos ht 2
  have pa : 9*A ≤ (A+2)^2 := by nlinarith only [ha, Nat.mul_le_mul_left A (show 9 ≤ A by omega)]
  have size : p ≤ k^2 := by
    dsimp [p]; nlinarith only [ll,Nat.mul_le_mul_right (t^2) pa]
  have l : A^2+3*A ≤ (A+2)^2 := by nlinarith
  have u : (A+4)^2+2 ≤ A^2+9*A := by nlinarith only [ha]
  rcases gap hs (hp ▸ size) (m := m) with bad|bad
  · rw [hp] at bad
    change 9*k^2+1 ≤ A*t^2*A+3*(A*t^2) at bad
    nlinarith only [bad,ll,Nat.mul_le_mul_right (t^2) l]
  · rw [hp] at bad
    change A*t^2*A+9*(A*t^2) ≤ 9*k^2+1 at bad
    nlinarith only [bad,uu,Nat.mul_le_mul_right (t^2) u,pos]

private lemma descend (d : ℕ) : ∀ m k : ℕ, 5 ≤ m → 10^m*10^d ≤ 3*k →
    (3*(k/10^d)+1 = 10^m ∨ 3*(k/10^d) = 10^m+2) →
    UsesDigits k → UsesDigits (k^2) → False := by
  induction d with
  | zero =>
    intro m k hm bound h hk hs
    rcases h with h|h
    · simp at h bound; omega
    · exact first_four hm h hk hs
  | succ d ih =>
    intro m k hm bound h hk hs
    rcases h with h|h
    · let t := 10^d
      let A := 10^m
      let p := k/t
      have ht : 0 < t := pow_pos (by decide) _
      have pq : p/10 = k/10^(d+1) := by dsimp [p,t]; rw [Nat.div_div_eq_div_mul,pow_succ]
      have root : 3*(p/10)+1 = A := pq ▸ h
      have g := (strip_one (drop_digits k d hk)).1
      change p%10 < 5 at g
      have up : k < (p+1)*t := (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_self p)
      have b' : (10*A)*t ≤ 3*k := by simpa [A,t,pow_succ,mul_assoc,mul_left_comm,mul_comm] using bound
      have next : 10*A < 3*(p+1) := (Nat.mul_lt_mul_right ht).mp
        (lt_of_le_of_lt b' (by nlinarith only [up] : 3*k < 3*(p+1)*t))
      apply ih (m+1) k (by omega) _ _ hk hs
      · simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using bound
      · change 3*p+1 = 10^(m+1) ∨ 3*p = 10^(m+1)+2
        rw [pow_succ]
        change 3*p+1 = A*10 ∨ 3*p = A*10+2
        omega
    · exact first_four hm h hk hs

theorem no_threes : OMA.R_oeis_a136967_R1_H1_R1_H2_R1.H2 := by
  intro k d h hk hs
  apply descend d 5 k (by decide) (above_third (by omega) hs) _ hk hs
  norm_num
  omega

end OMA.LeadingThrees

theorem OMA.solution : OMA.R_oeis_a136967_R1_H1_R1_H2_R1.H2 := OMA.LeadingThrees.no_threes
