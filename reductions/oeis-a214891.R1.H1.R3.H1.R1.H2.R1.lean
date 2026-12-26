import OMAReductions.R_oeis_a214891_R1_H1_R3_H1_R1

/-!
OEIS A214891, Zhi-Wei Sun's conjecture (27 January 2022).
Source: https://oeis.org/A214891
Parent: https://lefttosolve.com/r/111464

In the class 1 modulo 4 none of the primitive exceptions occur.
For descent reuse the ancestors' bounded and H1_holds theorems
through 5300 and certify the next 288 inputs. Removing fourth powers preserves this residue class.
For the remaining inputs use Mathlib's two-square criterion on the
remainder. The upper bound on the fourth powers prevents truncation.
-/

namespace OMA.R_oeis_a214891_R1_H1_R3_H1_R1_H2_R1

-- The equality checks both the represented numbers and their order.
private theorem row (start : ℕ) (xs : List (ℕ × ℕ × ℕ × ℕ))
    (h : xs.map (fun (a,b,c,d) => a^2 + b^2 + c^4 + d^4) =
      (List.range 16).map (fun j => start + 4*j)) (j : Fin 16) :
    ∃ a b c d : ℕ, start + 4*j.val = a^2 + b^2 + c^4 + d^4 := by
  have hm : start + 4*j.val ∈ (List.range 16).map (fun j => start + 4*j) :=
    List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
  rw [← h] at hm
  obtain ⟨⟨a,b,c,d⟩, _, he⟩ := List.mem_map.mp hm
  exact ⟨a,b,c,d,he.symm⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rows (i : Fin 18) (j : Fin 16) :
    ∃ a b c d : ℕ, 5301 + 64*i.val + 4*j.val = a^2 + b^2 + c^4 + d^4 := by
  fin_cases i
  · exact row 5301 [
      (58,44,1,0), (52,51,0,0), (53,50,0,0), (71,16,2,0),
      (54,49,0,0), (61,40,0,0), (53,50,2,0), (55,48,0,0),
      (73,2,0,0), (69,24,0,0), (70,21,0,0), (56,47,0,0),
      (73,2,2,0), (68,27,0,0), (70,21,2,0), (56,47,2,0)] (by decide) j
  · exact row 5365 [
      (57,46,0,0), (68,27,2,0), (70,21,2,2), (56,47,2,2),
      (65,34,0,0), (70,22,1,0), (58,45,0,0), (73,8,0,0),
      (65,34,2,0), (70,22,2,1), (58,45,2,0), (72,15,0,0),
      (63,38,0,0), (59,44,0,0), (58,45,2,2), (72,15,2,0)] (by decide) j
  · exact row 5429 [
      (70,23,0,0), (59,44,2,0), (69,26,0,0), (71,20,0,0),
      (66,33,0,0), (60,43,0,0), (69,26,2,0), (71,20,2,0),
      (66,33,2,0), (64,37,0,0), (69,26,2,2), (72,17,0,0),
      (74,1,0,0), (58,46,1,0), (61,42,0,0), (72,17,2,0)] (by decide) j
  · exact row 5493 [
      (74,4,1,0), (58,46,2,1), (74,5,0,0), (72,17,2,2),
      (72,18,1,0), (53,52,0,0), (54,51,0,0), (65,36,0,0),
      (55,50,0,0), (53,52,2,0), (54,51,2,0), (56,49,0,0),
      (64,38,1,0), (69,28,0,0), (54,51,2,2), (57,48,0,0)] (by decide) j
  · exact row 5557 [
      (74,9,0,0), (69,28,2,0), (53,50,4,0), (63,40,0,0),
      (58,47,0,0), (70,26,1,0), (66,35,0,0), (68,31,0,0),
      (58,47,2,0), (70,26,2,1), (59,46,0,0), (68,31,2,0),
      (58,47,2,2), (62,42,1,0), (59,46,2,0), (64,39,0,0)] (by decide) j
  · exact row 5621 [
      (54,52,1,0), (60,45,0,0), (70,27,0,0), (64,39,2,0),
      (56,50,1,0), (75,4,0,0), (67,34,0,0), (68,32,1,0),
      (73,18,0,0), (61,44,0,0), (69,30,0,0), (68,32,2,1),
      (65,38,0,0), (74,14,1,0), (69,30,2,0), (72,20,3,2)] (by decide) j
  · exact row 5685 [
      (70,28,1,0), (75,8,0,0), (62,43,0,0), (64,40,1,0),
      (74,15,0,0), (75,8,2,0), (62,43,2,0), (68,33,0,0),
      (71,26,0,0), (75,8,2,2), (54,53,0,0), (55,52,0,0),
      (63,42,0,0), (56,51,0,0), (70,29,0,0), (55,52,2,0)] (by decide) j
  · exact row 5749 [
      (57,50,0,0), (56,51,2,0), (70,29,2,0), (72,24,1,0),
      (58,49,0,0), (75,12,0,0), (70,29,2,2), (64,41,0,0),
      (62,44,1,0), (59,48,0,0), (54,51,4,2), (76,4,1,0),
      (62,44,2,1), (76,5,0,0), (67,2,6,2), (60,47,0,0)] (by decide) j
  · exact row 5813 [
      (73,22,0,0), (76,5,2,0), (75,14,0,0), (65,40,0,0),
      (73,22,2,0), (54,54,1,0), (61,46,0,0), (56,52,1,0),
      (73,22,2,2), (68,35,0,0), (61,46,2,0), (76,9,0,0),
      (70,31,0,0), (58,50,1,0), (62,45,0,0), (76,9,2,0)] (by decide) j
  · exact row 5877 [
      (66,39,0,0), (75,16,0,0), (62,45,2,0), (76,9,2,2),
      (66,39,2,0), (76,11,0,0), (62,45,2,2), (63,44,0,0),
      (66,39,2,2), (72,27,0,0), (69,34,0,0), (68,36,1,0),
      (70,32,1,0), (77,0,0,0), (67,38,0,0), (68,36,2,1)] (by decide) j
  · exact row 5941 [
      (55,54,0,0), (56,53,0,0), (75,18,0,0), (57,52,0,0),
      (66,40,1,0), (62,46,1,0), (58,51,0,0), (72,28,1,0),
      (76,14,1,0), (62,46,2,1), (59,50,0,0), (72,28,2,1),
      (65,42,0,0), (68,37,0,0), (59,50,2,0), (60,49,0,0)] (by decide) j
  · exact row 6005 [
      (73,26,0,0), (68,37,2,0), (59,50,2,2), (60,49,2,0),
      (73,26,2,0), (61,48,0,0), (77,10,0,0), (64,44,1,0),
      (66,41,0,0), (61,48,2,0), (77,10,2,0), (64,44,2,1),
      (62,47,0,0), (69,36,0,0), (77,10,2,2), (71,32,0,0)] (by decide) j
  · exact row 6069 [
      (58,52,1,0), (77,12,0,0), (75,14,4,0), (71,32,2,0),
      (63,46,0,0), (67,40,0,0), (78,3,0,0), (71,32,2,2),
      (74,25,0,0), (67,40,2,0), (75,22,0,0), (73,28,0,0),
      (74,25,2,0), (64,45,0,0), (70,35,0,0), (73,28,2,0)] (by decide) j
  · exact row 6133 [
      (78,7,0,0), (76,19,0,0), (70,35,2,0), (68,39,0,0),
      (62,48,1,0), (74,26,1,0), (70,35,2,2), (56,55,0,0),
      (57,54,0,0), (74,26,2,1), (58,53,0,0), (76,20,1,0),
      (57,54,2,0), (59,52,0,0), (58,53,2,0), (76,20,2,1)] (by decide) j
  · exact row 6197 [
      (71,34,0,0), (60,51,0,0), (66,43,0,0), (72,32,1,0),
      (64,46,1,0), (76,21,0,0), (61,50,0,0), (68,40,1,0),
      (73,30,0,0), (76,21,2,0), (61,50,2,0), (79,0,0,0),
      (62,49,0,0), (76,21,2,2), (67,42,0,0), (79,4,0,0)] (by decide) j
  · exact row 6261 [
      (74,28,1,0), (78,10,3,0), (70,37,0,0), (63,48,0,0),
      (79,6,0,0), (58,54,1,0), (70,37,2,0), (63,48,2,0),
      (66,44,1,0), (58,54,2,1), (75,26,0,0), (64,47,0,0),
      (78,15,0,0), (69,36,4,0), (74,29,0,0), (64,47,2,0)] (by decide) j
  · exact row 6325 [
      (78,15,2,0), (77,20,0,0), (74,29,2,0), (71,36,0,0),
      (65,46,0,0), (62,50,1,0), (74,29,2,2), (73,32,0,0),
      (65,46,2,0), (69,40,0,0), (75,22,4,0), (73,32,2,0),
      (78,17,0,0), (74,30,1,0), (66,45,0,0), (57,56,0,0)] (by decide) j
  · exact row 6389 [
      (58,55,0,0), (74,30,2,1), (59,54,0,0), (76,25,0,0),
      (80,2,1,0), (60,53,0,0), (77,22,0,0), (80,4,1,0),
      (70,39,0,0), (61,52,0,0), (77,22,2,0), (80,4,2,1),
      (74,31,0,0), (61,52,2,0), (62,51,0,0), (80,7,0,0)] (by decide) j

private theorem initial (m : ℕ) (h : m % 4 = 1) (hm : m ≤ 6452) :
    ∃ a b c d : ℕ, m = a^2 + b^2 + c^4 + d^4 := by
  have hx : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  by_cases ha : m ≤ 5000
  · exact OMA.R_oeis_a214891_R1_H1_R3.bounded m ha (by omega) hx
  by_cases hb : m ≤ 5300
  · exact OMA.R_oeis_a214891_R1_H1_R3_H1_R1.H1_holds m (by omega) hb h hx
  let i : Fin 18 := ⟨(m - 5301) / 64, by omega⟩
  let j : Fin 16 := ⟨(m - 5301) % 64 / 4, by omega⟩
  have he : 5301 + 64*i.val + 4*j.val = m := by dsimp [i,j]; omega
  rw [← he]
  exact rows i j

private theorem residue (r t : ℕ) (h : (r^4 * t) % 4 = 1) : t % 4 = 1 := by
  rw [Nat.mul_mod, Nat.pow_mod] at h
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] at h <;> norm_num at h <;> omega

def H1 : Prop :=
  ∀ m : ℕ, 6452 < m → m % 8 = 1 → (∀ r : ℕ, 2 ≤ r → ¬ r^4 ∣ m) →
    (¬ ∃ a b : ℕ, m = a^2 + b^2) → (¬ ∃ a b : ℕ, m - 1 = a^2 + b^2) →
    ∃ c d : ℕ, c^4 + d^4 ≤ m ∧
      ∀ p ∈ (m - (c^4 + d^4)).primeFactors, p % 4 = 3 →
        Even (padicValNat p (m - (c^4 + d^4)))

def H2 : Prop :=
  ∀ m : ℕ, 6452 < m → m % 8 = 5 → (∀ r : ℕ, 2 ≤ r → ¬ r^4 ∣ m) →
    (¬ ∃ a b : ℕ, m = a^2 + b^2) → (¬ ∃ a b : ℕ, m - 1 = a^2 + b^2) →
    ∃ c d : ℕ, c^4 + d^4 ≤ m ∧
      ∀ p ∈ (m - (c^4 + d^4)).primeFactors, p % 4 = 3 →
        Even (padicValNat p (m - (c^4 + d^4)))

theorem descend (h1 : H1) (h2 : H2) (m : ℕ) (hm : m % 4 = 1) :
    ∃ a b c d : ℕ, m = a^2 + b^2 + c^4 + d^4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m ≤ 6452
    · exact initial m hm small
    by_cases sq : ∃ a b : ℕ, m = a^2 + b^2
    · obtain ⟨a,b,h⟩ := sq
      exact ⟨a,b,0,0,by simpa using h⟩
    by_cases prev : ∃ a b : ℕ, m - 1 = a^2 + b^2
    · obtain ⟨a,b,h⟩ := prev
      exact ⟨a,b,1,0,by simp; omega⟩
    by_cases hf : ∀ r : ℕ, 2 ≤ r → ¬ r^4 ∣ m
    · have hcd : ∃ c d : ℕ, c^4 + d^4 ≤ m ∧
          ∀ p ∈ (m - (c^4 + d^4)).primeFactors, p % 4 = 3 →
            Even (padicValNat p (m - (c^4 + d^4))) := by
        by_cases h : m % 8 = 1
        · exact h1 m (by omega) h hf sq prev
        · exact h2 m (by omega) (by omega) hf sq prev
      obtain ⟨c,d,hle,hcd⟩ := hcd
      obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_iff.mpr hcd
      exact ⟨a,b,c,d,by omega⟩
    · push Not at hf
      obtain ⟨r, hr, t, ht⟩ := hf
      have ht4 : t % 4 = 1 := residue r t (by rwa [← ht])
      have hlt : t < m := by
        have hp : 2^4 ≤ r^4 := Nat.pow_le_pow_left hr 4
        have hle := Nat.mul_le_mul_right t hp
        norm_num at hle
        omega
      obtain ⟨a,b,c,d,h⟩ := ih t hlt ht4
      refine ⟨r^2*a,r^2*b,r*c,r*d,?_⟩
      rw [ht, h]
      ring

theorem main : H1 → H2 → OMA.R_oeis_a214891_R1_H1_R3_H1_R1.H2 := by
  intro h1 h2 m _ hm _
  exact descend h1 h2 m hm

end OMA.R_oeis_a214891_R1_H1_R3_H1_R1_H2_R1
