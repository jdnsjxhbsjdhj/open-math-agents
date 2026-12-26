import OMAStatements.S_mo_408188
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic

-- Credit: @pankajarm

open OMA.S_mo_408188

namespace OMA.P_mo_408188

lemma arch (r1 r2 n : ℕ) :
    ((r1 + 2 * r2 : ℕ) : ℤ) - (archInvDim r1 r2 n : ℤ) = (borelRank r1 r2 n : ℤ) := by
  by_cases h : n % 2 = 0
  · have h' : n % 2 ≠ 1 := by omega
    simp [archInvDim, borelRank, h, h']
    omega
  · have h' : n % 2 = 1 := by omega
    simp [archInvDim, borelRank, h, h']
    omega

lemma ranks {r1 r2 : ℕ} (S : QLTateSystem r1 r2) (n : ℕ) (hn : 2 ≤ n) :
    ((S.kRank (2 * n - 1) : ℤ) - (S.kRank (2 * n - 2) : ℤ) = (borelRank r1 r2 n : ℤ)) ∧
      (borelRank r1 r2 n ≤ S.kRank (2 * n - 1)) ∧
      ((S.kRank (2 * n - 2) = 0 ∧ S.kRank (2 * n - 1) = borelRank r1 r2 n) ↔ S.hEt 2 n = 0) := by
  have he := S.tate_euler n hn
  rw [S.h0_vanish n hn, ← S.ql_odd n hn, ← S.ql_even n hn] at he
  have hd := arch r1 r2 n
  have hr : S.kRank (2 * n - 1) = borelRank r1 r2 n + S.kRank (2 * n - 2) := by omega
  refine ⟨by omega, by omega, ?_⟩
  rw [← S.ql_even n hn]
  constructor
  · exact And.left
  · intro hz
    exact ⟨hz, by omega⟩

lemma periodic (S : QLTateSystem 1 0) :
    (∀ m : ℕ, 1 ≤ m → 1 ≤ S.kRank (4 * m + 1)) ∧
    ((∀ n : ℕ, 2 ≤ n → S.hEt 2 n = 0) →
      ∀ i : ℕ, 2 ≤ i → S.kRank i = if i % 4 = 1 then 1 else 0) := by
  constructor
  · intro m hm
    have hl := (ranks S (2 * m + 1) (by omega)).2.1
    have hi : 2 * (2 * m + 1) - 1 = 4 * m + 1 := by omega
    have hp : (2 * m + 1) % 2 = 1 := by omega
    simpa [hi, borelRank, hp] using hl
  · intro hz i hi
    let n := i / 2 + 1
    have hn : 2 ≤ n := by dsimp [n]; omega
    obtain ⟨he, ho⟩ := ((ranks S n hn).2.2).2 (hz n hn)
    by_cases hp : i % 2 = 0
    · have hidx : 2 * n - 2 = i := by dsimp [n]; omega
      have hmod : i % 4 ≠ 1 := by omega
      simpa [hidx, hmod] using he
    · have hidx : 2 * n - 1 = i := by dsimp [n]; omega
      have hmod : n % 2 = 1 ↔ i % 4 = 1 := by dsimp [n]; omega
      simpa [hidx, borelRank, hmod] using ho

lemma defect (r1 r2 : ℕ) (δ : ℕ → ℕ) :
    ∃ S : QLTateSystem r1 r2, ∀ n : ℕ, 2 ≤ n →
      S.hEt 2 n = δ n ∧ S.kRank (2 * n - 2) = δ n ∧
        S.kRank (2 * n - 1) = borelRank r1 r2 n + δ n := by
  let h : ℕ → ℕ → ℕ := fun j n =>
    if j = 1 then borelRank r1 r2 n + δ n else if j = 2 then δ n else 0
  let k : ℕ → ℕ := fun i => h (if i % 2 = 0 then 2 else 1) (i / 2 + 1)
  have odd (n : ℕ) (hn : 2 ≤ n) : k (2 * n - 1) = h 1 n := by
    have hp : (2 * n - 1) % 2 ≠ 0 := by omega
    have hi : (2 * n - 1) / 2 + 1 = n := by omega
    simp [k, hp, hi]
  have even (n : ℕ) (hn : 2 ≤ n) : k (2 * n - 2) = h 2 n := by
    have hp : (2 * n - 2) % 2 = 0 := by omega
    have hi : (2 * n - 2) / 2 + 1 = n := by omega
    simp [k, hp, hi]
  refine ⟨⟨k, h, odd, even, ?_, ?_⟩, ?_⟩
  · intro n hn
    simp [h]
  · intro n hn
    have hd := arch r1 r2 n
    simp [h]
    omega
  · intro n hn
    simp [odd n hn, even n hn, h]

open Polynomial

lemma coinv {K : Type*} [Field K] (f : Polynomial K) (a : K) :
    CoinvTrivial f a ↔ f.eval a ≠ 0 := by
  constructor
  · rintro ⟨u, v, h⟩ hz
    have he := congrArg (eval a) h
    simpa [eval_add, eval_mul, eval_sub, hz] using he
  · intro hn
    have hr : IsRoot (f - C (f.eval a)) a := by simp [IsRoot, eval_sub]
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
    have hf : f = C (f.eval a) + (X - C a) * q := by
      calc
        f = C (f.eval a) + (f - C (f.eval a)) := by ring
        _ = _ := by rw [hq]
    let u := C ((f.eval a)⁻¹)
    refine ⟨u, -(u * q), ?_⟩
    calc
      u * f + -(u * q) * (X - C a) = u * C (f.eval a) := by
        conv_lhs => rw [hf]
        ring
      _ = 1 := by
        dsimp [u]
        rw [← map_mul, inv_mul_cancel₀ hn, map_one]

end OMA.P_mo_408188

open OMA.P_mo_408188

theorem OMA.solution : type_of% @OMA.S_mo_408188.main := by
  refine ⟨arch, fun _ _ => ranks, periodic, defect, ?_, fun _ _ => coinv, ?_⟩
  · obtain ⟨S, h⟩ := defect 1 0 (fun _ => 1)
    exact ⟨S, by simpa [borelRank] using (h 2 (by decide)).2⟩
  · intro K inst r1 r2 f κ S hf hκ hz
    classical
    let roots := f.roots.toFinset
    let bad := roots.preimage κ hκ.injOn
    refine ⟨bad, ?_, ?_⟩
    · calc
        bad.card ≤ roots.card :=
          Finset.card_le_card_of_injOn κ (fun n hn => Finset.mem_preimage.mp hn) hκ.injOn
        _ ≤ f.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)
    · intro n hn hb
      apply ((ranks S n hn).2.2).2
      apply hz n hn
      apply (coinv f (κ n)).2
      intro he
      exact hb (Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr he)))
