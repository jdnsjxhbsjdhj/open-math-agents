import OMAStatements.S_mo_291175
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

open OMA.S_mo_291175

namespace CyclotomicHelpers

private lemma choose_eq (n k : Nat) : natChoose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [natChoose, Nat.choose, ih]

private lemma prime_cast {p : Nat} (hp : IsPrimeNat p) : Prime (p : Int) :=
  Nat.prime_iff_prime_int.mp (Nat.prime_def.mpr hp)

private lemma mod_iff {a b m : Int} : a % m = b % m ↔ m ∣ a - b := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

private lemma det_mod (m : Nat) (M : Mat2) :
    mat2Det m (mat2Mod m M) = mat2Det m M := by
  simp only [mat2Det, mat2Mod]
  rw [Int.sub_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.sub_emod]

private lemma row_mod (m a b x y : Int) :
    (a % m * x + b % m * y) % m = (a * x + b * y) % m := by
  rw [Int.add_emod, Int.mul_emod (a % m) x, Int.mul_emod (b % m) y,
    Int.emod_emod, Int.emod_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]

private lemma act_mod (m : Nat) (M : Mat2) (v : Int × Int) :
    mat2Act m (mat2Mod m M) v = mat2Act m M v := by
  simp only [mat2Act, mat2Mod, row_mod]

private lemma no_root (p : Nat) (b : Int) (hp : 0 < p)
    (test : ∀ i : Fin p, ((i.val : Int) * i.val + b) % (p : Int) ≠ 0) :
    ∀ t : Int, ¬ ((p : Int) ∣ t * t - 0 * t + b) := by
  intro t ht
  have hpos : (0 : Int) < p := by omega
  have hlo := Int.emod_nonneg t (ne_of_gt hpos)
  have hhi := Int.emod_lt_of_pos t hpos
  let i : Fin p := ⟨(t % (p : Int)).toNat, by omega⟩
  have hi : (i.val : Int) = t % (p : Int) := Int.toNat_of_nonneg hlo
  apply test i
  rw [hi, Int.add_emod, ← Int.mul_emod, ← Int.add_emod]
  simpa using Int.emod_eq_zero_of_dvd ht

end CyclotomicHelpers

open CyclotomicHelpers

theorem OMA.solution : type_of% @OMA.S_mo_291175.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hprime := Nat.prime_def.mpr hp
    have hp2 := hp.1
    have hc : cyclotomicShiftCoeff p 0 = p := by
      simp [cyclotomicShiftCoeff, choose_eq]
    refine ⟨?_, ?_, hc, ?_⟩
    · rw [cyclotomicShiftCoeff, choose_eq, Nat.sub_add_cancel (by omega), Nat.choose_self]
    · intro j hj
      rw [cyclotomicShiftCoeff, choose_eq]
      exact hprime.dvd_choose_self (Nat.succ_ne_zero j) hj
    · rw [hc]
      intro h
      have := Nat.le_of_dvd hprime.pos h
      have := Nat.mul_le_mul_right p hp2
      omega
  · intro p l hp hl hne
    have pp := Nat.prime_def.mpr hp
    have cop := (Nat.coprime_primes pp (Nat.prime_def.mpr hl)).mpr hne
    refine ⟨pp.coprime_iff_not_dvd.mp cop, Nat.gcdA l p, ?_⟩
    have bez := Nat.gcd_eq_gcd_ab l p
    rw [cop.symm.gcd_eq_one, Nat.cast_one] at bez
    rw [mod_iff]
    refine ⟨-Nat.gcdB l p, ?_⟩
    rw [mul_neg]
    omega
  · intro p n _ _ h3
    have hne : (-1 : Int) % (↑(p ^ n : Nat) : Int) ≠ 1 % (↑(p ^ n : Nat) : Int) := by
      intro h
      have hd : p ^ n ∣ 2 := Int.ofNat_dvd_left.mp (mod_iff.mp h)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    refine ⟨rfl, hne, ?_⟩
    intro M hdet hid
    apply hne
    rw [← hdet, ← det_mod (p ^ n) M, hid, mat2Id, det_mod]
    simp [mat2Det]
  · intro p hp hp3 u hu
    have fixed : ∀ x y : Int,
        mat2Act p (ordInertiaMat p u) (x, y) = (x % (p : Int), y % (p : Int)) ↔
        (p : Int) ∣ x := by
      intro x y
      rw [ordInertiaMat, act_mod]
      simp only [mat2Act, zero_mul, one_mul, add_zero, zero_add, Prod.mk.injEq,
        and_true, mod_iff]
      rw [show u * x - x = (u - 1) * x by ring, (prime_cast hp).dvd_mul]
      exact or_iff_right (fun h => hu (mod_iff.mpr h))
    refine ⟨?_, fixed, (fixed 0 1).mpr (dvd_zero _), ?_⟩
    · rw [ordInertiaMat, det_mod]
      simp [mat2Det]
    · intro h
      have hd : p ∣ 1 := Int.ofNat_dvd_left.mp ((fixed 1 0).mp h)
      have := Nat.le_of_dvd (by decide : 0 < 1) hd
      omega
  · intro p hp a b hirr
    refine ⟨?_, ?_⟩
    · rw [ssInertiaMat, det_mod]
      simp [mat2Det]
    · intro x y
      rw [ssInertiaMat, act_mod]
      simp only [mat2Act, zero_mul, zero_add, one_mul, Prod.mk.injEq, mod_iff]
      constructor
      · rintro ⟨h₁, h₂⟩
        have hprod : (p : Int) ∣ (1 * 1 - a * 1 + b) * y := by
          rw [show (1 * 1 - a * 1 + b) * y = -((-b * y - x) + (x + a * y - y)) by ring]
          exact Int.dvd_neg.mpr (Int.dvd_add h₁ h₂)
        have hy := ((prime_cast hp).dvd_mul.mp hprod).resolve_left (hirr 1)
        have hx := Int.dvd_sub (dvd_mul_of_dvd_right hy (-b)) h₁
        exact ⟨by simpa using hx, hy⟩
      · rintro ⟨hx, hy⟩
        exact ⟨Int.dvd_sub (dvd_mul_of_dvd_right hy (-b)) hx,
          Int.dvd_sub (Int.dvd_add hx (dvd_mul_of_dvd_right hy a)) hy⟩
  · exact ⟨no_root 3 1 (by decide) (by decide), no_root 5 2 (by decide) (by decide),
      no_root 7 1 (by decide) (by decide)⟩
  · intro p hp a
    have factor (x : Int) : frobPoly p a x % (p : Int) = (x * (x - a)) % (p : Int) := by
      rw [mod_iff, show frobPoly p a x - x * (x - a) = (p : Int) by unfold frobPoly; ring]
    have roots (x : Int) :
        (p : Int) ∣ frobPoly p a x ↔ (p : Int) ∣ x ∨ (p : Int) ∣ x - a := by
      rw [Int.dvd_iff_emod_eq_zero, factor, ← Int.dvd_iff_emod_eq_zero, (prime_cast hp).dvd_mul]
    refine ⟨factor, ?_, ?_⟩
    · intro ha
      refine ⟨by simp [frobPoly], by simp [frobPoly], ?_, fun x => (roots x).mp⟩
      intro h
      exact ha (by simpa using mod_iff.mp h)
    · intro ha x
      rw [roots]
      constructor
      · rintro (hx | hx)
        · exact hx
        · simpa using Int.dvd_add hx ha
      · exact Or.inl
  · decide
