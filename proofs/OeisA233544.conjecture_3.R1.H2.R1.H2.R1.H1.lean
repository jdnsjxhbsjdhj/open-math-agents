import OMAReductions.R_OeisA233544_conjecture_3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Sun's A233544, second alternative for odd n between 403 and 701

Credit to Zhi-Wei Sun for https://oeis.org/A233544, @prathameshnium and
@ACabrejas for the preceding reductions, and @walterreade for this interval.
Source: https://lefttosolve.com/r/133094

The witnesses certify actual primes, independently of the two premises.
Only the choice of the square or twice-square is tabulated. The divisor
sum, totient and trial divisions are all checked in the kernel.
-/

namespace SunCert

/-- Count coprime residues directly, without constructing a finite set. -/
def phi (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i s => s + if Nat.gcd i n = 1 then 1 else 0) n

lemma phi_eq (n : ℕ) : phi n = n.totient := by
  rw [Nat.totient_eq_card_coprime, Finset.card_filter]
  unfold phi
  have count (k : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 0
        (fun i s => s + if Nat.gcd i n = 1 then 1 else 0) k =
        ∑ i ∈ Finset.range k, if n.Coprime i then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      change _ + (if k.Coprime n then 1 else 0) = _
      simp only [ih, Nat.coprime_comm (m:=k) (n:=n)]
  exact count n

end SunCert

namespace SunCert
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def sig (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0
  (fun i r => r + if n % (i + 1) = 0 then i + 1 else 0) n

lemma sig_eq (n : ℕ) : sig n = σ 1 n := by
  let f (i : ℕ) := if n % i = 0 then i else 0
  have recsum (k : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 0 (fun i r => r + f (i + 1)) k =
      ∑ i ∈ range (k + 1), f i := by
    induction k with
    | zero => simp [f]
    | succ k ih => rw [sum_range_succ, ← ih]
  change Nat.rec (motive := fun _ => ℕ) 0 (fun i r => r + f (i + 1)) n = _
  rw [recsum, sigma_one_apply]
  unfold f
  rw [← sum_filter]
  symm
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero hn) hd)), Nat.dvd_iff_mod_eq_zero.mp hd⟩
  · intro i hi hdi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    have hn : n = 0 := by
      by_contra hn
      exact hdi (Nat.mem_divisors.mpr ⟨Nat.dvd_iff_mod_eq_zero.mpr hd, hn⟩)
    have := mem_range.mp hi
    omega

end SunCert

namespace SunCert
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def row (i : ℕ) := ((4983154469154487061749544499062256315753909713489540210637213367398465868515286134730847278793125274062313650443856713906697307223747060323699417329469286663900597039817109649385238792580013873445769755079463206824709402743306943056511360693853931799809536700118552664606 : ℕ) >>> (6*i)) % 64
def rr (i : ℕ) := row i / 2
def kk (i : ℕ) := (row i % 2 + 1) * (rr i)^2

def trial (p n : ℕ) := Nat.rec (motive := fun _ => Bool) true
  (fun x a => a && decide (p % (x+2) ≠ 0)) n

lemma prime_of_trial (p : ℕ) (h : 2 ≤ p ∧ p < 174*174 ∧ trial p 172 = true) :
    Nat.Prime p := by
  have aux (m n : ℕ) (lo : 2 ≤ m) (hi : m ≤ n+1) (v : trial p n = true) : ¬m ∣ p := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (trial p n && decide (p%(n+2)≠0)) = true at v
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp v
      rcases eq_or_lt_of_le hi with rfl|lt
      · exact fun d => of_decide_eq_true b (Nat.mod_eq_zero_of_dvd d)
      exact ih (by omega) a
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1,fun m lo hi =>
    aux m 172 lo (hi.trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h.2.1))) h.2.2⟩

def verify (i : ℕ) : Prop :=
  0 < rr i ∧ (kk i = rr i ^ 2 ∨ kk i = 2 * rr i ^ 2) ∧ kk i + 2 < 403 + 2*i ∧
    let p := sig (kk i) + phi (403 + 2*i - kk i) ^ 2
    2 ≤ p ∧ p < 174*174 ∧ trial p 172 = true

instance (i : ℕ) : Decidable (verify i) := by unfold verify; infer_instance

set_option maxRecDepth 4096 in
lemma allCases : ∀ i < 150, verify i := by decide +kernel

lemma certified (n : ℕ) (hn : 401 < n) (hu : n ≤ 701) (ho : Odd n) :
    ∃ k r : ℕ, 0 < r ∧ (k = r ^ 2 ∨ k = 2 * r ^ 2) ∧ k + 2 < n ∧
      Nat.Prime (σ 1 k + (n-k).totient ^ 2) := by
  obtain ⟨i,h,rfl⟩ : ∃ i < 150, n = 403+2*i := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨j-201,by omega,by omega⟩
  obtain ⟨a,b,c,d⟩ := allCases i h
  have d := prime_of_trial _ d
  rw [sig_eq,phi_eq] at d
  exact ⟨kk i,rr i,a,b,c,d⟩

end SunCert

theorem OMA.solution : OMA.R_OeisA233544_conjecture_3_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi odd
  obtain ⟨k,r,h,e,b,p⟩ := SunCert.certified n lo hi odd
  exact ⟨k,r,h,e,b,fun _ _ => p⟩
