import OMAReductions.R_mo_381453_R1_H3_R1
import Mathlib

/-!
# The upper Mertens sum bound for 8 ≤ x ≤ 307

Source: Sourangshu Ghosh, https://mathoverflow.net/questions/381453.
Lean statement by @jarrettbranch (#85377), first reduction by @dzako,
finite interval from
@walterreade's reduction mo-381453.R1.H3.R1.
Credit: @MonMothma1ABY

Write S(x) for the sum of squared Mertens values at the floor quotients.
First prove ∑ M(⌊x/i⌋) = 1 by grouping the Möbius sum by product.
Since the first summand is M(x), this certifies a table by induction.
The kernel checks both the table recurrence and 3^S(x) < x! on the
requested range. The estimate exp(1) < 3 gives the real inequality.

The separate bound for x > 307 remains open.
-/

namespace MCert
open OMA.S_mo_381453 Finset ArithmeticFunction

lemma convolution (x : ℕ) (hx : 0 < x) :
    ∑ i ∈ Icc 1 x, M (x / i) = (1:ℤ) := by
  -- Group pairs (i,j) with i*j ≤ x by their product and its divisor j.
  calc
    _ = ∑ n ∈ Icc 1 x, ∑ j ∈ n.divisors, moebius j := by
      unfold M
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun p _ => ⟨p.2*p.1,p.2⟩) (fun p _ => ⟨p.1/p.2,p.2⟩)
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨i,j⟩ h
        obtain ⟨hi,hj⟩ := mem_sigma.mp h
        obtain ⟨ip,_⟩ := mem_Icc.mp hi
        obtain ⟨jp,le⟩ := mem_Icc.mp hj
        have pos : 0 < j*i := Nat.mul_pos jp ip
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨pos,(Nat.le_div_iff_mul_le ip).mp le⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,pos.ne'⟩⟩
      · rintro ⟨n,j⟩ h
        obtain ⟨hn,hj⟩ := mem_sigma.mp h
        have jp := Nat.pos_of_mem_divisors hj
        have dv := (Nat.mem_divisors.mp hj).1
        have nx := (mem_Icc.mp hn).2
        have ip := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 dv) jp
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨ip,(Nat.div_le_self n j).trans nx⟩,
          mem_Icc.mpr ⟨jp,(Nat.le_div_iff_mul_le ip).mpr ((Nat.mul_div_cancel' dv).le.trans nx)⟩⟩
      · rintro ⟨i,j⟩ h
        have jp : 0 < j := (mem_Icc.mp (mem_sigma.mp h).2).1
        simp only [Nat.mul_div_cancel_left _ jp]
      · rintro ⟨n,j⟩ h
        have dv : j ∣ n := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
        simp only [Nat.mul_div_cancel' dv]
    _ = 1 := by
      simp_rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      simp [hx.ne']

end MCert

namespace MCert
open OMA.S_mo_381453 Finset

/-- The convolution determines its summand one value at a time.
All terms after the first use strictly smaller arguments. -/
lemma uniqueM (f : ℕ → ℤ) (fz : f 0=0) (N : ℕ)
    (conv : ∀ x : ℕ, 0 < x → ∑ i ∈ Icc 1 x, M (x/i) = (1:ℤ))
    (hf : ∀ x : ℕ, 0 < x → x ≤ N → ∑ i ∈ Icc 1 x, f (x/i) = (1:ℤ)) :
    ∀ x : ℕ, x ≤ N → M x = f x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases z : x = 0
    · simp [z, fz, M]
    have xp : 0 < x := Nat.pos_of_ne_zero z
    have eq : ∑ i ∈ Icc 1 x, (M (x/i) - f (x/i)) = 0 := by
      rw [sum_sub_distrib, conv x xp, hf x xp hx, sub_self]
    rw [sum_eq_single 1, Nat.div_one] at eq
    · exact sub_eq_zero.mp eq
    · intro i hi ne
      have li := (mem_Icc.mp hi).1
      have lt := Nat.div_lt_self xp (show 1 < i by omega)
      exact sub_eq_zero.mpr (ih _ lt (lt.le.trans hx))
    · exact fun no => (no (mem_Icc.mpr ⟨le_rfl,xp⟩)).elim

/-- An integer certificate for the strict logarithmic bound, using e < 3. -/
lemma real_bound {x : ℕ} {s : ℤ} (hs : 0 ≤ s) (h : 3^s.toNat < x.factorial) :
    (s : ℝ) < Real.log x.factorial := by
  apply (Real.lt_log_iff_exp_lt (by exact_mod_cast Nat.factorial_pos x)).mpr
  have e : Real.exp (s:ℝ) = Real.exp 1 ^ s.toNat := by
    rw [← Real.exp_nat_mul, mul_one]
    exact congrArg Real.exp (by exact_mod_cast (Int.toNat_of_nonneg hs).symm)
  rw [e]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)
    (by exact_mod_cast h)

end MCert

namespace MCert
open Finset OMA.S_mo_381453

/-- The x-th five-bit field stores M(x) + 16. Generated in increasing
order using M(x) = 1 - ∑_{i=2}^x M(⌊x/i⌋), with M(0) = 0.
The table is a certificate. Its recurrence is checked below. -/
def tbl (x : ℕ) : ℤ :=
  ((((17455289088614213130343117870565230759012278421835381475293049717800438752383030543087058608431388513374332911637159026696432345092288105138552402328548439497844170156200285451347275794282381829125688645737731045071316730176156619650742263990099815587596606577998422427130580881792136907118916895301808272585787812857893472713352567982171447200061948836452652890949741896849517291696568525861158269451919745078892460127604384007524503568716545931153267447127589424 : ℕ) >>> (5*x)) % 32 : ℕ) : ℤ) - 16

def scanSum (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i a => a + g (i+1)) n

lemma scan_eq (g : ℕ → ℤ) (n : ℕ) :
    scanSum g n = ∑ i ∈ Icc 1 n, g i := by
  induction n with
  | zero => simp [scanSum]
  | succ n ih =>
    change scanSum g n + g (n+1) = _
    rw [ih,Finset.sum_Icc_succ_top (by omega)]

def testAt (x : ℕ) : Bool :=
  scanSum (fun i => tbl (x/i)) x == 1 &&
    (decide (3^(scanSum (fun i => tbl (x/i)^2) x).toNat < x.factorial) || decide (x ≤ 7))

def checks (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && testAt (i+1)) n

lemma verified : checks 307 = true := by decide +kernel

end MCert

namespace MCert
open OMA.S_mo_381453 Finset

lemma extract {x n : ℕ} (xp : 0 < x) (hi : x ≤ n) (h : checks n = true) :
    (∑ i ∈ Icc 1 x, tbl (x/i)) = 1 ∧
    (3^(∑ i ∈ Icc 1 x, tbl (x/i)^2).toNat < x.factorial ∨ x ≤ 7) := by
  have one : testAt x = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (checks n && testAt (n+1)) = true at h
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rcases eq_or_lt_of_le hi with rfl|lt
      · exact b
      exact ih (by omega) a
  simpa [testAt,scan_eq] using one

end MCert
open OMA.S_mo_381453 Finset MCert

theorem OMA.solution : OMA.R_mo_381453_R1_H3_R1.H1 := by
  have agree := uniqueM tbl (by decide +kernel) 307 convolution
    (fun _ hp hl => (extract hp hl verified).1)
  intro x hx hi
  have eq : ∑ i ∈ Icc 1 x, M (x/i)^2 = ∑ i ∈ Icc 1 x, tbl (x/i)^2 := by
    refine sum_congr rfl (fun i _ => ?_)
    rw [agree _ ((Nat.div_le_self _ _).trans hi)]
  rw [eq]
  exact real_bound (sum_nonneg fun _ _ => sq_nonneg _)
    ((extract (by omega : 0 < x) hi verified).2.resolve_right (not_le.mpr hx))
