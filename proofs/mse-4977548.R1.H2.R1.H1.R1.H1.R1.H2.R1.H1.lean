import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# A prime cover by translated sieves

Credit: @mjkang-estrella. Original conjecture of Akira Sukigi,
https://math.stackexchange.com/questions/4977548. Formalization by
@prasledi. @bigdegenenergy's reduction specifies the interval and
reports a numerical covering. We compute new shifts by a greedy search.

For every 10000 < k ≤ 40000 one of the 69 odd primes p below makes
k + (p+1)/2 prime, without excluding semiprime values of 2k+3.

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

private def hits : List (ℕ × ℕ) := [
  (1, 61), (1, 67), (1, 53), (1, 59), (1, 3), (1, 29), (1, 37), (1, 491),
  (1, 19), (1, 5), (1, 13), (1, 107), (1, 43), (1, 101), (1, 109), (1, 83),
  (1, 31), (1, 197), (1, 157), (1, 11), (1, 307), (1, 661), (1, 149), (1, 359),
  (1, 211), (1, 229), (1, 173), (1, 467), (1, 163), (1, 313), (1, 41), (1, 139),
  (1, 337), (1, 659), (1, 137), (1, 349), (1, 571), (1, 23), (1, 17), (1, 47),
  (1, 487), (1, 233), (1, 373), (1, 643), (1, 191), (1, 673), (1, 269), (1, 379),
  (1, 97), (1, 293), (1, 587), (1, 181), (1, 683), (1, 281), (1, 331), (1, 193),
  (1, 7), (1, 241), (1, 317), (1, 227), (1, 563), (1, 89), (1, 103), (1, 397),
  (1, 73), (1, 113), (1, 223), (1, 367), (1, 433)]

private def ok (r p : ℕ) : Prop := r = 1 ∧ p.Prime ∧ p % 2 = 1 ∧ p ≤ 700

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem allOk : ∀ x ∈ hits, ok x.1 x.2 := by
  unfold ok
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem allCovered :
    (cover 41000 210 (fun p => (p+1)/2) hits >>> 10001) &&& raster 1 30000 = raster 1 30000 := by
  decide +kernel
end PrimeCover
theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k hk hk' _
  obtain ⟨r,p,hp,hg⟩ := PrimeCover.extract PrimeCover.allCovered (by decide)
    (show k-10001 < 30000 by omega)
  obtain ⟨hr,hp',hmod,_⟩ := PrimeCover.allOk (r,p) hp
  change r = 1 at hr
  change p % 2 = 1 at hmod
  subst r
  obtain ⟨s,hs,he⟩ := PrimeCover.good_ok (by decide) (by decide) (by omega) hg
  rw [one_mul] at he
  exact ⟨s,p,hs,hp',by omega⟩
