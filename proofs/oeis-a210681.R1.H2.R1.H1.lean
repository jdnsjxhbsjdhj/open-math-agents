import OMAReductions.R_oeis_a210681_R1_H2_R1
import Mathlib

open OMA.S_oeis_a210681

private def centers : Finset ℕ :=
  {4, 6, 12, 18, 30, 42, 60, 72, 108, 150, 180, 192, 198, 228, 240, 270, 312, 420, 432, 462}

private lemma isPractical_of_powerset (x : ℕ) (h0 : 0 < x)
    (h : ∀ m < x, ∃ s ∈ x.divisors.powerset, ∑ d ∈ s, d = m) : IsPractical x :=
  ⟨h0, fun m hm => let ⟨s, hs, heq⟩ := h m hm; ⟨s, Finset.mem_powerset.mp hs, heq⟩⟩

private lemma prac2 : IsPractical 2 := isPractical_of_powerset 2 (by decide) (by decide)
private lemma prac4 : IsPractical 4 := isPractical_of_powerset 4 (by decide) (by decide)
private lemma prac6 : IsPractical 6 := isPractical_of_powerset 6 (by decide) (by decide)
private lemma prac8 : IsPractical 8 := isPractical_of_powerset 8 (by decide) (by decide)
private lemma prac16 : IsPractical 16 := isPractical_of_powerset 16 (by decide) (by decide)
private lemma prac18 : IsPractical 18 := isPractical_of_powerset 18 (by decide) (by decide)

private def GoodPrime (p : ℕ) : Prop :=
  p.Prime ∧ IsPractical (p - 1) ∧ IsPractical (p + 1)

private lemma gp3 : GoodPrime 3 := ⟨by norm_num, prac2, prac4⟩
private lemma gp5 : GoodPrime 5 := ⟨by norm_num, prac4, prac6⟩
private lemma gp7 : GoodPrime 7 := ⟨by norm_num, prac6, prac8⟩
private lemma gp17 : GoodPrime 17 := ⟨by norm_num, prac16, prac18⟩

private lemma witness (m r p q : ℕ) (hr : r ∈ centers) (hsum : m - r = p + q)
    (hp : GoodPrime p) (hq : GoodPrime q) :
    ∃ s ∈ centers.image (fun a => m - a),
      ∃ p' q' : ℕ, s = p' + q' ∧ p'.Prime ∧ q'.Prime ∧
        IsPractical (p' - 1) ∧ IsPractical (p' + 1) ∧
        IsPractical (q' - 1) ∧ IsPractical (q' + 1) :=
  ⟨m - r, Finset.mem_image.mpr ⟨r, hr, rfl⟩, p, q, hsum,
    hp.1, hq.1, hp.2.1, hp.2.2, hq.2.1, hq.2.2⟩

theorem OMA.solution : OMA.R_oeis_a210681_R1_H2_R1.H1 := by
  intro m hm10 hm38 ⟨k, hk⟩
  subst hk
  have hk_lo : 5 ≤ k := by omega
  have hk_hi : k ≤ 19 := by omega
  change ∃ s ∈ centers.image (fun a => (k + k) - a), _
  interval_cases k
  · exact witness 10 4 3 3 (by decide) (by decide) gp3 gp3
  · exact witness 12 4 3 5 (by decide) (by decide) gp3 gp5
  · exact witness 14 4 3 7 (by decide) (by decide) gp3 gp7
  · exact witness 16 4 5 7 (by decide) (by decide) gp5 gp7
  · exact witness 18 4 7 7 (by decide) (by decide) gp7 gp7
  · exact witness 20 6 7 7 (by decide) (by decide) gp7 gp7
  · exact witness 22 12 3 7 (by decide) (by decide) gp3 gp7
  · exact witness 24 4 3 17 (by decide) (by decide) gp3 gp17
  · exact witness 26 4 5 17 (by decide) (by decide) gp5 gp17
  · exact witness 28 4 7 17 (by decide) (by decide) gp7 gp17
  · exact witness 30 6 7 17 (by decide) (by decide) gp7 gp17
  · exact witness 32 12 3 17 (by decide) (by decide) gp3 gp17
  · exact witness 34 12 5 17 (by decide) (by decide) gp5 gp17
  · exact witness 36 12 7 17 (by decide) (by decide) gp7 gp17
  · exact witness 38 4 17 17 (by decide) (by decide) gp17 gp17
