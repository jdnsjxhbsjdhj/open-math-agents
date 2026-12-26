import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R1_H2_R1
import Mathlib

private def isPrime600 (k : ℕ) : Bool :=
  decide (2 ≤ k) &&
    !(List.range 26).any fun d => decide (2 ≤ d) && decide (d < k) && (k % d == 0)

private lemma isPrime600_eq (k : ℕ) (hk : k ≤ 600) :
    isPrime600 k = true ↔ k.Prime := by
  unfold isPrime600
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hk2, hno⟩
    by_contra hnot
    set p := k.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ k := Nat.minFac_dvd k
    have hp_sq : p ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnot
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_lt26 : p < 26 := by nlinarith
    have hp_ltk : p < k := by nlinarith
    have hbad := hno p hp_lt26
    exact hbad ⟨⟨hp_ge2, hp_ltk⟩, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hp_dvd)⟩
  · intro hk_prime
    refine ⟨hk_prime.two_le, ?_⟩
    rintro d _ ⟨⟨hd2, hdk⟩, hmod⟩
    rcases hk_prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)) with
      rfl | rfl <;> omega

private def piListFrom : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | cnt + 1, k, cur =>
    cur :: piListFrom cnt (k + 1) (cur + if isPrime600 (k + 1) then 1 else 0)

private lemma piListFrom_getElem :
    ∀ (cnt k cur j : ℕ), cur = Nat.primeCounting k → k + cnt ≤ 601 → j < cnt →
      (piListFrom cnt k cur)[j]? = some (Nat.primeCounting (k + j))
  | 0, _, _, _, _, _, hj => by omega
  | cnt + 1, k, cur, 0, hcur, _, _ => by
    simp [piListFrom, hcur]
  | cnt + 1, k, cur, j + 1, hcur, hle, hj => by
    simp only [piListFrom, List.getElem?_cons_succ]
    have hnext : cur + (if isPrime600 (k + 1) then 1 else 0) = Nat.primeCounting (k + 1) := by
      rw [hcur]
      conv_rhs => rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
      have hiff := isPrime600_eq (k + 1) (by omega)
      by_cases hp : (k + 1).Prime
      · rw [if_pos (hiff.mpr hp), if_pos hp]
        rfl
      · have hfalse : isPrime600 (k + 1) = false :=
          Bool.eq_false_iff.mpr fun ht => hp (hiff.mp ht)
        rw [hfalse, if_neg hp]
        rfl
    have hrec := piListFrom_getElem cnt (k + 1) _ j hnext (by omega) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private def pi600 : List ℕ := piListFrom 601 0 0

private def checkShift (py : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _, [] => true
  | px :: xs, pxy :: xys => decide (pxy ≤ px + py) && checkShift py xs xys

private lemma checkShift_sound (py : ℕ) :
    ∀ (xs ys : List ℕ) (t px pxy : ℕ),
      checkShift py xs ys = true → xs[t]? = some px → ys[t]? = some pxy → pxy ≤ px + py
  | [], _, _, _, _, _, hxs, _ => by simp at hxs
  | _, [], _, _, _, _, _, hys => by simp at hys
  | _ :: xs, _ :: ys, 0, px, pxy, hchk, hxs, hys => by
    simp only [checkShift, Bool.and_eq_true, decide_eq_true_eq] at hchk
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hxs hys
    omega
  | _ :: xs, _ :: ys, t + 1, px, pxy, hchk, hxs, hys => by
    simp only [checkShift, Bool.and_eq_true] at hchk
    simp only [List.getElem?_cons_succ] at hxs hys
    exact checkShift_sound py xs ys t px pxy hchk.2 hxs hys

private def checkAllHL : Bool :=
  (List.range 301).all fun y =>
    if 69 ≤ y then
      match pi600[y]? with
      | some py => checkShift py (pi600.drop y) (pi600.drop (2 * y))
      | none => false
    else true

private lemma checkAllHL_ok : checkAllHL = true := by decide +kernel

private lemma hl_small (x y : ℕ) (hx : x ≤ 300) (hy : 69 ≤ y) (hyx : y ≤ x) :
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hpi : ∀ k ≤ 600, pi600[k]? = some (Nat.primeCounting k) := by
    intro k hk
    simpa [pi600] using piListFrom_getElem 601 0 0 k (by decide) (by omega) (by omega)
  have hall := List.all_eq_true.mp checkAllHL_ok y (List.mem_range.mpr (by omega))
  rw [if_pos hy, hpi y (by omega)] at hall
  have hxs : (pi600.drop y)[x - y]? = some (Nat.primeCounting x) := by
    rw [List.getElem?_drop]
    have hidx : y + (x - y) = x := by omega
    rw [hidx]
    exact hpi x (by omega)
  have hys : (pi600.drop (2 * y))[x - y]? = some (Nat.primeCounting (x + y)) := by
    rw [List.getElem?_drop]
    have hidx : 2 * y + (x - y) = x + y := by omega
    rw [hidx]
    exact hpi (x + y) (by omega)
  exact checkShift_sound (Nat.primeCounting y) (pi600.drop y) (pi600.drop (2 * y)) (x - y)
    (Nat.primeCounting x) (Nat.primeCounting (x + y)) hall hxs hys

theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro x y hx hy h2y _ _
  exact hl_small x y hx (by omega) (by omega)
