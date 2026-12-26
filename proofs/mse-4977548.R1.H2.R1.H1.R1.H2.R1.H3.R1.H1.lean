import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# A prime cover by translated sieves

Credit: @mjkang-estrella. Original conjecture of Akira Sukigi,
https://math.stackexchange.com/questions/4977548. Formalization by
@prasledi. @bigdegenenergy's reduction specifies the interval and
reports a numerical covering. We compute new shifts by a greedy search.

For every 100000 < k ≤ 300000 one of 191 pairs (r,p) below gives
r*s = 2*k+p with r,s,p odd primes, even when k+1 is prime.

The kernel checks all shifts simultaneously. In a bit mask indexed
by nonnegative integers, raster d n marks the first n multiples of d.
Start with multiples of r up to N, then remove multiples of r*t
for trial divisors t through b (skipping obvious composites).
A surviving index i > r is r times a prime, since N < r*b^2.
OR the shifted masks and check coverage of the requested progression.
-/
namespace PrimeCover

private def raster (d n : ℕ) : ℕ := (2 ^ (d*n) - 1) / (2 ^ d - 1)

private def bad (r N : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => if 1 < p+1 ∧ (p+1 ≤ 13 ∨ (p+1)%2 ≠ 0 ∧ (p+1)%3 ≠ 0 ∧ (p+1)%5 ≠ 0 ∧
      (p+1)%7 ≠ 0 ∧ (p+1)%11 ≠ 0 ∧ (p+1)%13 ≠ 0) then bad r N p ||| raster (r*(p+1)) (N/(r*(p+1))+1)
           else bad r N p

private def good (r N b : ℕ) : ℕ :=
  let all := raster r (N/r+1)
  all ^^^ (all &&& bad r N b)

private def cover (N b : ℕ) (shift : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (r,p)::l => (good r N b >>> shift p) ||| cover N b shift l


private theorem raster_succ {d : ℕ} (hd : 0 < d) (n : ℕ) :
    raster d (n+1) = 1 + 2^d * raster d n := by
  have hpos : 0 < 2 ^ d - 1 := by have := Nat.lt_two_pow_self (n := d); omega
  have hmul : ∀ k : ℕ, 2 ^ (d*k) - 1 = (2 ^ d - 1) * raster d k := by
    intro k
    have hdiv : 2 ^ d - 1 ∣ 2 ^ (d*k) - 1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have ha := Nat.two_pow_pos (d*k)
        rw [Nat.mul_succ, pow_add]
        have hu : 2 ^ (d*k) * 2 ^ d - 1 =
            (2 ^ d - 1) + 2 ^ d * (2 ^ (d*k) - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm (2^d) (2^(d*k))]
          have := Nat.mul_le_mul_right (2^d) ha
          omega
        rw [hu]
        exact dvd_add dvd_rfl (dvd_mul_of_dvd_right ih _)
    exact (Nat.mul_div_cancel' hdiv).symm
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [← hmul, Nat.mul_add (2^d-1), mul_one, mul_left_comm, ← hmul, Nat.mul_succ, pow_add,
    Nat.mul_sub_left_distrib, mul_one, mul_comm (2^d) (2^(d*n))]
  have := Nat.mul_le_mul_right (2^d) (Nat.two_pow_pos (d*n))
  omega

private theorem raster_iff {d : ℕ} (hd : 0 < d) (n i : ℕ) :
    (raster d n).testBit i = true ↔ ∃ j < n, i = d*j := by
  induction n generalizing i with
  | zero => simp [raster]
  | succ n ih =>
    rw [raster_succ hd]
    have hdiv : 2 ∣ 2^d * raster d n := dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _
    rcases i with _ | i
    · rw [Nat.testBit_zero, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv]
      exact iff_of_true (by decide) ⟨0, Nat.zero_lt_succ _,by simp⟩
    · have he : (1 + 2^d * raster d n) / 2 = (2^d * raster d n) / 2 := by omega
      rw [Nat.testBit_succ, he, ← Nat.testBit_succ, Nat.testBit_two_pow_mul,
        Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨h, j,hj,he⟩
        exact ⟨j+1,by omega,by rw [Nat.mul_succ];omega⟩
      · rintro ⟨j,hj,h⟩
        rcases j with _|j
        · simp at h
        rw [Nat.mul_succ] at h
        exact ⟨by omega,j,by omega,by omega⟩

private theorem struck {r N b p i : ℕ} (hr : 0 < r) (hp : p.Prime) (hb : p ≤ b)
    (hi : i ≤ N) (hd : r * p ∣ i) : (bad r N b).testBit i = true := by
  induction b with
  | zero => have := hp.two_le; omega
  | succ b ih =>
    rw [bad]
    split
    · rw [Nat.testBit_or, Bool.or_eq_true]
      rcases Nat.eq_or_lt_of_le hb with rfl | h
      · right
        have hpos := Nat.mul_pos hr hp.pos
        rw [raster_iff hpos]
        obtain ⟨j,hj⟩ := hd
        exact ⟨j,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hpos).mpr
          (by rw [mul_comm, ← hj]; exact hi)),hj⟩
      · exact Or.inl (ih (by omega))
    · apply ih
      by_contra! h
      have he : p = b+1 := by omega
      have haux : ∀ t : ℕ, 1 < t → t < p → p % t ≠ 0 := by
        intro t ht ht' heq
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero heq) with h | h <;> omega
      rename_i hbad
      apply hbad
      rw [← he]
      refine ⟨hp.two_le,?_⟩
      by_cases hsmall : p ≤ 13
      · exact Or.inl hsmall
      right
      exact ⟨haux 2 (by decide) (by omega),haux 3 (by decide) (by omega),
        haux 5 (by decide) (by omega),haux 7 (by decide) (by omega),
        haux 11 (by decide) (by omega),haux 13 (by decide) (by omega)⟩

private theorem good_ok {r N b i : ℕ} (hr : 0 < r) (hb : N < r * b^2)
    (hi : r < i) (h : (good r N b).testBit i = true) : ∃ s : ℕ, s.Prime ∧ i = r*s := by
  simp only [good, Nat.testBit_xor, Nat.testBit_and] at h
  have hx : (raster r (N/r+1)).testBit i = true ∧ (bad r N b).testBit i = false := by
    revert h
    cases (raster r (N/r+1)).testBit i <;> cases (bad r N b).testBit i <;> decide
  obtain ⟨j,hj,he⟩ := (raster_iff hr _ _).mp hx.1
  refine ⟨j,?_,he⟩
  have hN := (Nat.le_div_iff_mul_le hr).mp (Nat.le_of_lt_succ hj)
  rw [mul_comm] at hN
  have hj' : 1 < j := by
    rw [he, ← mul_one r] at hi
    simpa using (Nat.mul_lt_mul_left hr).mp (show r * 1 < r * j from by simpa using hi)
  by_contra hf
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < j) hf
  have hpb : j.minFac ≤ b := by
    by_contra! h
    have hle : b ^ 2 ≤ j := (Nat.pow_le_pow_left h.le 2).trans hsq
    exact hb.not_ge ((Nat.mul_le_mul_left _ hle).trans hN)
  have hbad := struck hr (Nat.minFac_prime (show j ≠ 1 by omega)) hpb
    (show i ≤ N by rwa [he]) (show r*j.minFac ∣ i by rw [he];exact Nat.mul_dvd_mul_left r (Nat.minFac_dvd j))
  simp [hx.2] at hbad

private theorem covered {N b : ℕ} {shift : ℕ → ℕ} {xs : List (ℕ × ℕ)} {i : ℕ}
    (h : (cover N b shift xs).testBit i = true) :
    ∃ r p, (r,p) ∈ xs ∧ (good r N b).testBit (shift p + i) = true := by
  induction xs with
  | nil => simp [cover] at h
  | cons x xs ih =>
    obtain ⟨r,p⟩ := x
    rw [cover, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨r,p,List.mem_cons_self,h⟩
    obtain ⟨r',p',hx,hy⟩ := ih h
    exact ⟨r',p',List.mem_cons_of_mem _ hx,hy⟩

private theorem extract {N b : ℕ} {shift : ℕ → ℕ} {xs : List (ℕ × ℕ)} {L d n i : ℕ}
    (h : (cover N b shift xs >>> L) &&& raster d n = raster d n)
    (hd : 0 < d) (hi : i < n) :
    ∃ r p, (r,p) ∈ xs ∧ (good r N b).testBit (shift p + (L + d*i)) = true := by
  have hr := (raster_iff hd n (d*i)).mpr ⟨i, hi,rfl⟩
  have he := congrArg (fun m : ℕ => m.testBit (d*i)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, hr, Bool.and_true] at he
  exact covered he

private def small (x : ℕ) : Bool :=
  decide (2 ≤ x ∧ x ≤ 1000) && (decide (x ≤ 31 ∧ x.Prime) ||
    decide (x%2 ≠ 0 ∧ x%3 ≠ 0 ∧ x%5 ≠ 0 ∧ x%7 ≠ 0 ∧ x%11 ≠ 0 ∧ x%13 ≠ 0 ∧
      x%17 ≠ 0 ∧ x%19 ≠ 0 ∧ x%23 ≠ 0 ∧ x%29 ≠ 0 ∧ x%31 ≠ 0))

private theorem small_ok {x : ℕ} (h : small x = true) : x.Prime := by
  simp only [small, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1,h2⟩, h3|h3⟩ := h
  · exact h3.2
  by_contra hf
  have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hf
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hu : x.minFac ≤ 31 := by nlinarith
  have hd := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x)
  have hprime : ∀ p : Fin 32, p.val.Prime → p.val ∈ ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ) := by decide
  have hm := hprime ⟨x.minFac,by omega⟩ hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with e|e|e|e|e|e|e|e|e|e|e <;> rw [e] at hd <;> omega

private def hits : List (ℕ × ℕ) := [
  (3, 89), (3, 127), (3, 3), (3, 137), (3, 79), (3, 31), (3, 41), (3, 223),
  (3, 233), (3, 103), (3, 113), (5, 293), (3, 101), (3, 73), (5, 811), (5, 373),
  (5, 617), (5, 599), (5, 5), (5, 383), (5, 439), (5, 7), (5, 431), (3, 149),
  (5, 353), (3, 17), (5, 491), (5, 347), (5, 569), (3, 29), (3, 109), (5, 29),
  (5, 401), (5, 113), (5, 37), (3, 257), (3, 151), (5, 499), (5, 677), (5, 971),
  (7, 131), (3, 53), (7, 311), (7, 541), (7, 281), (7, 683), (3, 839), (7, 587),
  (7, 929), (7, 647), (5, 193), (7, 107), (7, 883), (7, 7), (7, 431), (3, 67),
  (3, 197), (7, 349), (7, 103), (5, 257), (7, 367), (3, 367), (7, 277), (7, 163),
  (7, 953), (3, 353), (5, 173), (5, 659), (5, 11), (5, 47), (7, 61), (7, 307),
  (5, 433), (7, 53), (7, 283), (3, 5), (7, 23), (7, 911), (3, 211), (7, 89),
  (7, 419), (3, 71), (5, 181), (7, 983), (7, 967), (7, 137), (5, 787), (5, 739),
  (7, 149), (3, 163), (7, 139), (3, 317), (11, 919), (3, 139), (11, 887), (13, 757),
  (5, 97), (11, 643), (7, 313), (5, 83), (5, 59), (11, 167), (11, 619), (11, 433),
  (11, 19), (11, 199), (11, 263), (11, 97), (3, 43), (7, 37), (7, 167), (3, 419),
  (7, 227), (11, 293), (13, 733), (11, 709), (3, 811), (5, 577), (7, 211), (11, 701),
  (11, 439), (11, 941), (3, 409), (5, 151), (7, 487), (13, 241), (7, 241), (11, 11),
  (11, 13), (13, 409), (5, 13), (5, 167), (5, 139), (11, 47), (11, 499), (11, 947),
  (11, 53), (7, 937), (3, 607), (11, 821), (11, 541), (11, 863), (7, 19), (11, 61),
  (5, 461), (11, 349), (13, 491), (17, 677), (3, 983), (5, 73), (11, 587), (13, 193),
  (5, 389), (13, 853), (13, 859), (11, 397), (3, 199), (7, 373), (13, 967), (11, 953),
  (3, 881), (11, 229), (11, 311), (11, 967), (17, 239), (5, 857), (7, 991), (11, 277),
  (13, 113), (13, 727), (3, 61), (7, 601), (13, 379), (7, 631), (13, 719), (5, 179),
  (5, 271), (7, 59), (11, 797), (13, 229), (13, 449), (17, 313), (3, 37), (13, 23),
  (13, 271), (13, 991), (17, 11), (17, 179), (17, 751), (13, 41), (13, 181)]

private def ok (r p : ℕ) : Prop := 3 ≤ r ∧ r ≤ 17 ∧ small r = true ∧ r % 2 = 1 ∧ small p = true ∧ p % 2 = 1 ∧ p ≤ 1000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem allOk : ∀ x ∈ hits, ok x.1 x.2 := by
  unfold ok
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem allCovered :
    (cover 602000 450 (fun p => p) hits >>> 200002) &&& raster 2 200000 = raster 2 200000 := by
  decide +kernel
end PrimeCover
theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro k hk hk' _
  obtain ⟨r,p,hp,hg⟩ := PrimeCover.extract PrimeCover.allCovered (by decide)
    (show k-100001 < 200000 by omega)
  have ha : PrimeCover.ok r p := PrimeCover.allOk (r,p) hp
  obtain ⟨hr,hr',hpr,hor,hp',hop,_⟩ := ha
  obtain ⟨s,hs,he⟩ := PrimeCover.good_ok (by omega)
    (by norm_num;omega) (by omega) hg
  have h : r*s = 2*k+p := by omega
  have hor' : Odd r := Nat.odd_iff.mpr hor
  have hop' : Odd p := Nat.odd_iff.mpr hop
  have hs' : Odd s := by
    have hv : Odd (r*s) := by rw [h]; exact Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp hv).2
  exact ⟨r,s,p,PrimeCover.small_ok hpr,hs,PrimeCover.small_ok hp',hor',hs',hop',h⟩
