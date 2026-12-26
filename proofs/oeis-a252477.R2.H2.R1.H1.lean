import OMAReductions.R_oeis_a252477_R2_H2_R1

-- Step oeis-a252477.R2.H2.R1.H1
-- Credit: @qwe75983

/-!
For each m from 2 to 300 a small positive offset from m² gives a prime at
most m(m+1). This contradicts the prime-free interval assumed in H1.
-/

namespace SquareWitness

-- In the range (b, (b+1)^2) every composite has a prime divisor at most b.
private theorem prime_iff {b n : ℕ} (lo : b < n) (hi : n < (b+1)^2) (h : 2 ≤ n) :
    n.Prime ↔ n.Coprime (primorial b) := by
  constructor
  · intro hp
    rw [hp.coprime_iff_not_dvd, hp.dvd_primorial_iff]
    exact not_le.mpr lo
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := (Nat.minFac_sq_le_self (by omega) hn).trans_lt hi
    have hd : n.minFac ≤ b := by
      by_contra! h'
      exact (not_le.mpr hs) (Nat.pow_le_pow_left h' 2)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
      (hp.dvd_primorial_iff.mpr hd) hc

private def wheel : ℕ := 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210

private def fast (n : ℕ) : Bool :=
  if n ≤ 300 then decide n.Prime else Nat.gcd n wheel == 1

private theorem fast_iff (n : ℕ) (h : n < 90601) : fast n = true ↔ n.Prime := by
  unfold fast
  split
  · simp
  · have hw : wheel = primorial 300 := by decide +kernel
    rw [hw, beq_iff_eq, prime_iff (b := 300) (by omega) h (by omega)]

-- Digit m in base 64 is the offset to a prime strictly above m².
private def offset (m : ℕ) : ℕ :=
  (84897819990280770214092862964175686994795304469076055619657845649116319070494155622142569556890690036892008884654080684966590584618629218699469123024374392158749119886188816351180533014655895514281285434444832697556317798782922141639685731208323166073256893291484866759990635894540708701980992952672958818420045767711213463649116580523161529846498912756156535474402696359811671210998594393371558251412350688857955849015494071801075329581378731255354383973583717218230147986247033946911003085151048465303540166018663086320110861194421063913472 / 64 ^ m) % 64

private theorem table : ∀ i : Fin 301, 2 ≤ i.val →
    0 < offset i.val ∧ offset i.val ≤ i.val ∧ fast (i.val ^ 2 + offset i.val) = true := by
  decide +kernel

end SquareWitness

open SquareWitness

theorem OMA.solution : OMA.R_oeis_a252477_R2_H2_R1.H1 := by
  intro m q hm h2 hq _ _ gap
  obtain ⟨lo, hi, test⟩ := table ⟨m, by omega⟩ h2
  change 0 < offset m at lo
  change offset m ≤ m at hi
  have bound : m ^ 2 + offset m ≤ m * (m + 1) := by
    rw [mul_add, mul_one, ← sq]
    exact Nat.add_le_add_left hi _
  have small : m ^ 2 + offset m < 90601 :=
    lt_of_le_of_lt (bound.trans (Nat.mul_le_mul hm (Nat.succ_le_succ hm))) (by decide)
  exact (gap _ (Nat.lt_add_of_pos_right lo) (lt_of_le_of_lt bound hq)
    ((fast_iff _ small).mp test)).elim
