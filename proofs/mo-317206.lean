import OMAStatements.S_mo_317206
import Mathlib

namespace OMA.P_mo_317206

open OMA.S_mo_317206

private lemma odd_betti_even {n : ℕ} {h : ℕ → ℕ → ℕ} (hd : IsHodgeDiamond n h)
    {k : ℕ} (hk : Odd k) : Even (betti h k) := by
  obtain ⟨m, rfl⟩ := hk
  unfold betti
  have hsplit : Finset.range (2 * m + 1 + 1) =
      Finset.range (m + 1) ∪ (Finset.range (m + 1)).image (fun p => 2 * m + 1 - p) := by
    ext p
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hp
      by_cases hpm : p ≤ m
      · left; omega
      · right; exact ⟨2 * m + 1 - p, by omega, by omega⟩
    · rintro (hp | ⟨q, hq, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range (m + 1))
      ((Finset.range (m + 1)).image (fun p => 2 * m + 1 - p)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_range] at hp1
    rw [Finset.mem_image] at hp2
    obtain ⟨q, hq, rfl⟩ := hp2
    rw [Finset.mem_range] at hq
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
  · have heq : ∑ p ∈ Finset.range (m + 1), h (2 * m + 1 - p) (2 * m + 1 - (2 * m + 1 - p)) =
        ∑ p ∈ Finset.range (m + 1), h p (2 * m + 1 - p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_range] at hp
      rw [show 2 * m + 1 - (2 * m + 1 - p) = p by omega]
      exact hd.2.1 _ _
    rw [heq]
    exact ⟨_, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hp₁ hp₂
    dsimp only at heq
    omega

private lemma poincare_duality {n : ℕ} {h : ℕ → ℕ → ℕ} (hd : IsHodgeDiamond n h)
    {k : ℕ} (hk : k ≤ 2 * n) : betti h k = betti h (2 * n - k) := by
  unfold betti
  have hleft : ∑ p ∈ Finset.range (k + 1), h p (k - p) =
      ∑ p ∈ Finset.range (n + 1), if p ≤ k ∧ k - p ≤ n then h p (k - p) else 0 := by
    calc ∑ p ∈ Finset.range (k + 1), h p (k - p)
        = ∑ p ∈ Finset.range (k + 1), if p ≤ n ∧ k - p ≤ n then h p (k - p) else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_range] at hp
          split_ifs with hcond
          · rfl
          · exact hd.1 p (k - p) (by omega)
      _ = ∑ p ∈ (Finset.range (k + 1)).filter (fun p => p ≤ n),
            if k - p ≤ n then h p (k - p) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : p ≤ n <;> by_cases h2 : k - p ≤ n <;> simp [h1, h2]
      _ = ∑ p ∈ (Finset.range (n + 1)).filter (fun p => p ≤ k),
            if k - p ≤ n then h p (k - p) else 0 := by
          congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
      _ = ∑ p ∈ Finset.range (n + 1), if p ≤ k ∧ k - p ≤ n then h p (k - p) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : p ≤ k <;> by_cases h2 : k - p ≤ n <;> simp [h1, h2]
  have hright : ∑ p ∈ Finset.range (2 * n - k + 1), h p (2 * n - k - p) =
      ∑ p ∈ Finset.range (n + 1), if p ≤ 2 * n - k ∧ 2 * n - k - p ≤ n then h p (2 * n - k - p) else 0 := by
    calc ∑ p ∈ Finset.range (2 * n - k + 1), h p (2 * n - k - p)
        = ∑ p ∈ Finset.range (2 * n - k + 1), if p ≤ n ∧ 2 * n - k - p ≤ n then h p (2 * n - k - p) else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_range] at hp
          split_ifs with hcond
          · rfl
          · exact hd.1 p (2 * n - k - p) (by omega)
      _ = ∑ p ∈ (Finset.range (2 * n - k + 1)).filter (fun p => p ≤ n),
            if 2 * n - k - p ≤ n then h p (2 * n - k - p) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : p ≤ n <;> by_cases h2 : 2 * n - k - p ≤ n <;> simp [h1, h2]
      _ = ∑ p ∈ (Finset.range (n + 1)).filter (fun p => p ≤ 2 * n - k),
            if 2 * n - k - p ≤ n then h p (2 * n - k - p) else 0 := by
          congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
      _ = ∑ p ∈ Finset.range (n + 1), if p ≤ 2 * n - k ∧ 2 * n - k - p ≤ n then h p (2 * n - k - p) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : p ≤ 2 * n - k <;> by_cases h2 : 2 * n - k - p ≤ n <;> simp [h1, h2]
  rw [hleft, hright]
  refine Finset.sum_bij (fun p _ => n - p) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_range] at hp ⊢; omega
  · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_range] at hp₁ hp₂; omega
  · intro q hq; rw [Finset.mem_range] at hq; exact ⟨n - q, Finset.mem_range.mpr (by omega), by omega⟩
  · intro p hp
    rw [Finset.mem_range] at hp
    have hiff : (p ≤ k ∧ k - p ≤ n) ↔ (n - p ≤ 2 * n - k ∧ 2 * n - k - (n - p) ≤ n) := by omega
    by_cases hc : p ≤ k ∧ k - p ≤ n
    · rw [if_pos hc, if_pos (hiff.mp hc)]
      have hsub : 2 * n - k - (n - p) = n - (k - p) := by omega
      rw [hsub]
      exact hd.2.2 p (k - p) (by omega) hc.2
    · rw [if_neg hc, if_neg (fun hc' => hc (hiff.mpr hc'))]

private lemma euler_parity {n : ℕ} {h : ℕ → ℕ → ℕ} (hd : IsHodgeDiamond n h) :
    Even ((∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * (betti h k : ℤ)) -
      (∑ j ∈ Finset.range (n + 1), (betti h (2 * j) : ℤ))) := by
  have hsplit : ∀ r : ℕ, ∑ k ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ k * (betti h k : ℤ) =
      (∑ j ∈ Finset.range (r + 1), (betti h (2 * j) : ℤ)) -
      (∑ j ∈ Finset.range r, (betti h (2 * j + 1) : ℤ)) := fun r => by
    induction r with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        show m + 1 + 1 = (m + 1) + 1 from rfl,
        Finset.sum_range_succ (f := fun j => (betti h (2 * j) : ℤ)) (m + 1),
        Finset.sum_range_succ (f := fun j => (betti h (2 * j + 1) : ℤ)) m]
      have hev : (-1 : ℤ) ^ (2 * m + 2) = 1 := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
      have hod : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hev, hod, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      ring
  rw [hsplit n]
  have hsimp : (∑ j ∈ Finset.range (n + 1), (betti h (2 * j) : ℤ) -
      ∑ j ∈ Finset.range n, (betti h (2 * j + 1) : ℤ)) -
      ∑ j ∈ Finset.range (n + 1), (betti h (2 * j) : ℤ) =
      -(∑ j ∈ Finset.range n, (betti h (2 * j + 1) : ℤ)) := by ring
  rw [hsimp]
  apply Even.neg
  have hsum_even : ∀ k : ℕ, k ≤ n → Even (∑ j ∈ Finset.range k, (betti h (2 * j + 1) : ℤ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      apply Even.add (ih (by omega))
      obtain ⟨r, hr⟩ := odd_betti_even hd ⟨m, rfl⟩
      refine ⟨(r : ℤ), ?_⟩
      exact_mod_cast hr
  exact hsum_even n le_rfl

private lemma proj_diamond (n : ℕ) :
    let hP : ℕ → ℕ → ℕ := fun p q => if p = q ∧ p ≤ n then 1 else 0
    IsHodgeDiamond n hP ∧ (n = 0 → betti hP 2 = 0) ∧ (1 ≤ n → betti hP 2 = 1) ∧
    (∀ j : ℕ, j ≤ n → betti hP (2 * j) = 1) ∧ (∀ j : ℕ, betti hP (2 * j + 1) = 0) := by
  dsimp only
  let hP : ℕ → ℕ → ℕ := fun p q => if p = q ∧ p ≤ n then 1 else 0
  have hd : IsHodgeDiamond n hP :=
    ⟨fun p q hpq => if_neg (by omega),
     fun p q => by
       dsimp only [hP]
       by_cases h1 : p = q ∧ p ≤ n
       · rw [if_pos h1, if_pos ⟨h1.1.symm, h1.1 ▸ h1.2⟩]
       · rw [if_neg h1, if_neg (by rintro ⟨he, hq⟩; exact h1 ⟨he.symm, he ▸ hq⟩)],
     fun p q hp hq => by
       dsimp only [hP]
       by_cases he : p = q
       · rw [if_pos ⟨he, hp⟩, if_pos ⟨by omega, by omega⟩]
       · rw [if_neg (by rintro ⟨h1, _⟩; exact he h1), if_neg (by rintro ⟨h1, _⟩; omega)]⟩
  have heven : ∀ j : ℕ, j ≤ n → betti hP (2 * j) = 1 := fun j hj => by
    unfold betti
    rw [Finset.sum_eq_single j]
    · dsimp only [hP]; rw [if_pos ⟨by omega, hj⟩]
    · intro p _ hp; dsimp only [hP]; rw [if_neg (by rintro ⟨h1, _⟩; omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hodd : ∀ j : ℕ, betti hP (2 * j + 1) = 0 := fun j => by
    unfold betti
    refine Finset.sum_eq_zero fun p _ => ?_
    dsimp only [hP]
    exact if_neg (by rintro ⟨h1, _⟩; omega)
  refine ⟨hd, ?_, fun h1 => heven 1 h1, heven, hodd⟩
  · intro hn0
    subst hn0
    unfold betti
    refine Finset.sum_eq_zero fun p _ => ?_
    dsimp only [hP]
    exact if_neg (by rintro ⟨h1, h2⟩; omega)

end OMA.P_mo_317206

theorem OMA.solution : type_of% @OMA.S_mo_317206.main :=
  ⟨fun _ _ hd =>
    ⟨fun _ hk => OMA.P_mo_317206.odd_betti_even hd hk,
     fun _ hk => OMA.P_mo_317206.poincare_duality hd hk,
     OMA.P_mo_317206.euler_parity hd⟩,
   OMA.P_mo_317206.proj_diamond,
   ⟨fun k hk => by
     have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
     rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl,
    fun _ _ hd heq => by
     have he : Even (OMA.S_mo_317206.betti _ 1) := OMA.P_mo_317206.odd_betti_even hd ⟨0, rfl⟩
     rw [heq 1 (by omega)] at he
     obtain ⟨r, hr⟩ := he
     have hr' : 1 = r + r := hr
     omega⟩,
   ⟨fun p q => if (p = 0 ∧ q = 0) ∨ (p = 2 ∧ q = 2) then 1 else 0,
    ⟨fun p q hpq => by dsimp only; split_ifs <;> omega,
     fun p q => by dsimp only; by_cases h : (p = 0 ∧ q = 0) ∨ (p = 2 ∧ q = 2) <;> [rw [if_pos h, if_pos (by omega)]; rw [if_neg h, if_neg (by omega)]],
     fun p q hp hq => by dsimp only; by_cases h : (p = 0 ∧ q = 0) ∨ (p = 2 ∧ q = 2) <;> [rw [if_pos h, if_pos (by omega)]; rw [if_neg h, if_neg (by omega)]]⟩,
    by decide, by decide, by decide⟩⟩
