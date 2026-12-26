import OMAReductions.R_mo_326372_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_326372_R1_H3_R1_H2_R1_H3

private lemma bounds_of_ediv_eq {z d q : ℤ} (hd : 0 < d) (hq : z / d = q) :
    d * q ≤ z ∧ z < d * (q + 1) := by
  have hdiv : z % d + d * (z / d) = z := Int.emod_add_mul_ediv z d
  have h0 : 0 ≤ z % d := Int.emod_nonneg z (ne_of_gt hd)
  have hlt : z % d < d := Int.emod_lt_of_pos z hd
  rw [hq] at hdiv
  constructor <;> linarith

private lemma ediv_eq_of_bounds {z d q : ℤ} (hd : 0 < d) (hlo : d * q ≤ z) (hhi : z < d * (q + 1)) :
    z / d = q := by
  have h1 := bounds_of_ediv_eq hd (q := z / d) rfl
  have hlt1 : d * q < d * (z / d + 1) := lt_of_le_of_lt hlo h1.2
  have hlt2 : d * (z / d) < d * (q + 1) := lt_of_le_of_lt h1.1 hhi
  have hle1 : q ≤ z / d := by nlinarith
  have hle2 : z / d ≤ q := by nlinarith
  omega

private lemma two_shift_cover_le {r x y : ℤ} (hr : 0 < r) (hxy : x ≤ y) (hlt : y - x < r) :
    x / (2 * r) = y / (2 * r) ∨ (x + r) / (2 * r) = (y + r) / (2 * r) := by
  let d : ℤ := 2 * r
  have hd : 0 < d := by linarith
  let q : ℤ := x / d
  let m : ℤ := x % d
  have hx : m + d * q = x := Int.emod_add_mul_ediv x d
  have hm0 : 0 ≤ m := Int.emod_nonneg x (ne_of_gt hd)
  have hmd : m < d := Int.emod_lt_of_pos x hd
  by_cases hmr : m < r
  · left
    have hyq : y / d = q := ediv_eq_of_bounds hd (by linarith) (by linarith)
    exact hyq.symm
  · right
    have hxr : (x + r) / d = q + 1 := ediv_eq_of_bounds hd (by linarith) (by linarith)
    have hyr : (y + r) / d = q + 1 := ediv_eq_of_bounds hd (by linarith) (by linarith)
    exact hxr.trans hyr.symm

private lemma two_shift_cover {r x y : ℤ} (hr : 0 < r) (habs : |x - y| < r) :
    x / (2 * r) = y / (2 * r) ∨ (x + r) / (2 * r) = (y + r) / (2 * r) := by
  rcases le_total x y with hxy | hyx
  · have hlt : y - x < r := by
      have := (abs_lt.mp habs).1
      linarith
    exact two_shift_cover_le hr hxy hlt
  · have hlt : x - y < r := by
      have := (abs_lt.mp habs).2
      linarith
    rcases two_shift_cover_le hr hyx hlt with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm

private lemma preimage_ico_card_le {f : ℕ → ℤ} (hf : Function.Injective f) (a b : ℤ) :
    ∃ s : Finset ℕ, s.card ≤ (Finset.Ico a b).card ∧ ∀ n : ℕ, a ≤ f n ∧ f n < b → n ∈ s := by
  have hfin : (f ⁻¹' ((Finset.Ico a b : Finset ℤ) : Set ℤ)).Finite :=
    (Finset.Ico a b).finite_toSet.preimage hf.injOn
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · apply Finset.card_le_card_of_injOn f
    · intro n hn
      have hn' : f n ∈ ((Finset.Ico a b : Finset ℤ) : Set ℤ) := (Set.Finite.mem_toFinset hfin).mp hn
      exact Finset.mem_coe.mp hn'
    · intro x _ y _ hxy
      exact hf hxy
  · intro n hn
    rw [Set.Finite.mem_toFinset]
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr hn)

end OMA.P_mo_326372_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_326372_R1_H3_R1_H2_R1.H3 := by
  intro 𝒰 _ hTPoint f hf
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let P : ℕ → ℕ → ℕ := fun k n =>
    let r : ℤ := ((k / 2 + 1 : ℕ) : ℤ)
    if k % 2 = 0 then e (f n / (2 * r)) else e ((f n + r) / (2 * r))
  have hP : ∀ k : ℕ, ∃ M : ℕ, ∀ c : ℕ, ∃ s : Finset ℕ, s.card ≤ M ∧ ∀ n : ℕ, P k n = c → n ∈ s := by
    intro k
    refine ⟨2 * (k / 2 + 1), fun c => ?_⟩
    let r : ℤ := ((k / 2 + 1 : ℕ) : ℤ)
    have hr : 0 < r := by positivity
    have hd : 0 < 2 * r := by linarith
    let q : ℤ := e.symm c
    by_cases hmod : k % 2 = 0
    · rcases OMA.P_mo_326372_R1_H3_R1_H2_R1_H3.preimage_ico_card_le hf
        (2 * r * q) (2 * r * (q + 1)) with ⟨s, hscard, hsmem⟩
      have hcard_eq : (Finset.Ico (2 * r * q) (2 * r * (q + 1))).card = 2 * (k / 2 + 1) := by
        rw [Int.card_Ico]
        have hsub : 2 * r * (q + 1) - 2 * r * q = ((2 * (k / 2 + 1) : ℕ) : ℤ) := by
          simp only [r]
          push_cast
          ring
        rw [hsub]
        exact Int.toNat_natCast _
      refine ⟨s, hcard_eq ▸ hscard, fun n hn => ?_⟩
      have hdiv : f n / (2 * r) = q := by
        have h1 : e (f n / (2 * r)) = c := by
          simpa [P, r, hmod] using hn
        exact (e.eq_symm_apply).mpr h1
      exact hsmem n (OMA.P_mo_326372_R1_H3_R1_H2_R1_H3.bounds_of_ediv_eq hd hdiv)
    · rcases OMA.P_mo_326372_R1_H3_R1_H2_R1_H3.preimage_ico_card_le hf
        (2 * r * q - r) (2 * r * (q + 1) - r) with ⟨s, hscard, hsmem⟩
      have hcard_eq : (Finset.Ico (2 * r * q - r) (2 * r * (q + 1) - r)).card = 2 * (k / 2 + 1) := by
        rw [Int.card_Ico]
        have hsub : 2 * r * (q + 1) - r - (2 * r * q - r) = ((2 * (k / 2 + 1) : ℕ) : ℤ) := by
          simp only [r]
          push_cast
          ring
        rw [hsub]
        exact Int.toNat_natCast _
      refine ⟨s, hcard_eq ▸ hscard, fun n hn => ?_⟩
      have hdiv : (f n + r) / (2 * r) = q := by
        have h1 : e ((f n + r) / (2 * r)) = c := by
          simpa [P, r, hmod] using hn
        exact (e.eq_symm_apply).mpr h1
      have hb := OMA.P_mo_326372_R1_H3_R1_H2_R1_H3.bounds_of_ediv_eq hd hdiv
      exact hsmem n ⟨by linarith, by linarith⟩
  rcases hTPoint P hP with ⟨U, hU_mem, hU_thin⟩
  refine ⟨U, hU_mem, ?_⟩
  intro r
  cases r with
  | zero =>
      refine ⟨∅, Set.finite_empty, fun x _ y _ _ => ?_⟩
      simp
  | succ m =>
      rcases hU_thin (2 * m) with ⟨F0, hF0_fin, hF0_inj⟩
      rcases hU_thin (2 * m + 1) with ⟨F1, hF1_fin, hF1_inj⟩
      refine ⟨f '' (F0 ∪ F1), (hF0_fin.union hF1_fin).image f, ?_⟩
      intro x' hx' y' hy' hne
      rcases hx'.1 with ⟨x, hxU, rfl⟩
      rcases hy'.1 with ⟨y, hyU, rfl⟩
      have hxF0 : x ∉ F0 := fun h => hx'.2 ⟨x, Or.inl h, rfl⟩
      have hyF0 : y ∉ F0 := fun h => hy'.2 ⟨y, Or.inl h, rfl⟩
      have hxF1 : x ∉ F1 := fun h => hx'.2 ⟨x, Or.inr h, rfl⟩
      have hyF1 : y ∉ F1 := fun h => hy'.2 ⟨y, Or.inr h, rfl⟩
      by_contra hnot
      have hlt : |f x - f y| < ((m + 1 : ℕ) : ℤ) := not_le.mp hnot
      have hr_pos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by positivity
      rcases OMA.P_mo_326372_R1_H3_R1_H2_R1_H3.two_shift_cover hr_pos hlt with h0 | h1
      · have hPeq : P (2 * m) x = P (2 * m) y := by
          have hk0 : (2 * m) % 2 = 0 := by omega
          have hd0 : (2 * m) / 2 + 1 = m + 1 := by omega
          simp only [P, hk0, hd0, ↓reduceIte]
          exact congrArg e h0
        have heq : x = y := hF0_inj ⟨hxU, hxF0⟩ ⟨hyU, hyF0⟩ hPeq
        exact hne (congrArg f heq)
      · have hPeq : P (2 * m + 1) x = P (2 * m + 1) y := by
          have hk1 : (2 * m + 1) % 2 ≠ 0 := by omega
          have hd1 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
          simp only [P, hk1, hd1, ↓reduceIte]
          exact congrArg e h1
        have heq : x = y := hF1_inj ⟨hxU, hxF1⟩ ⟨hyU, hyF1⟩ hPeq
        exact hne (congrArg f heq)
