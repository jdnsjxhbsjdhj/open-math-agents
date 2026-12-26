import OMAReductions.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a090680.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 850 (cases in [701, 850]). -/

namespace OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem A033677_701 : OMA.S_oeis_a090680.A033677 701 = 701 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 701 ∧ 701 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 701 ∈ s)
  · have hne : s.Nonempty := ⟨701, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 701 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 701 → (t ∣ 701 ∧ 701 ≤ t * t) → 701 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_701 :
    ∃ p : ℕ, p.Prime ∧ 701 < p ∧ p < 701 + OMA.S_oeis_a090680.A033677 701 := by
  refine ⟨709, by norm_num, by decide, ?_⟩
  rw [A033677_701]
  decide
private theorem A033677_702 : OMA.S_oeis_a090680.A033677 702 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 702 ∧ 702 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 702 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 702 → (t ∣ 702 ∧ 702 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_702 :
    ∃ p : ℕ, p.Prime ∧ 702 < p ∧ p < 702 + OMA.S_oeis_a090680.A033677 702 := by
  refine ⟨709, by norm_num, by decide, ?_⟩
  rw [A033677_702]
  decide
private theorem A033677_703 : OMA.S_oeis_a090680.A033677 703 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 703 ∧ 703 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 703 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 703 → (t ∣ 703 ∧ 703 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_703 :
    ∃ p : ℕ, p.Prime ∧ 703 < p ∧ p < 703 + OMA.S_oeis_a090680.A033677 703 := by
  refine ⟨709, by norm_num, by decide, ?_⟩
  rw [A033677_703]
  decide
private theorem A033677_704 : OMA.S_oeis_a090680.A033677 704 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 704 ∧ 704 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 704 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 704 → (t ∣ 704 ∧ 704 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_704 :
    ∃ p : ℕ, p.Prime ∧ 704 < p ∧ p < 704 + OMA.S_oeis_a090680.A033677 704 := by
  refine ⟨709, by norm_num, by decide, ?_⟩
  rw [A033677_704]
  decide
private theorem A033677_705 : OMA.S_oeis_a090680.A033677 705 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 705 ∧ 705 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 705 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 705 → (t ∣ 705 ∧ 705 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_705 :
    ∃ p : ℕ, p.Prime ∧ 705 < p ∧ p < 705 + OMA.S_oeis_a090680.A033677 705 := by
  refine ⟨709, by norm_num, by decide, ?_⟩
  rw [A033677_705]
  decide
private theorem A033677_706 : OMA.S_oeis_a090680.A033677 706 = 353 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 706 ∧ 706 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 353 ∈ s)
  · have hne : s.Nonempty := ⟨353, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 706 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 706 → (t ∣ 706 ∧ 706 ≤ t * t) → 353 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_706 :
    ∃ p : ℕ, p.Prime ∧ 706 < p ∧ p < 706 + OMA.S_oeis_a090680.A033677 706 := by
  refine ⟨709, by norm_num, by decide, ?_⟩
  rw [A033677_706]
  decide
private theorem A033677_707 : OMA.S_oeis_a090680.A033677 707 = 101 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 707 ∧ 707 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 101 ∈ s)
  · have hne : s.Nonempty := ⟨101, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 707 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 707 → (t ∣ 707 ∧ 707 ≤ t * t) → 101 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_707 :
    ∃ p : ℕ, p.Prime ∧ 707 < p ∧ p < 707 + OMA.S_oeis_a090680.A033677 707 := by
  refine ⟨709, by norm_num, by decide, ?_⟩
  rw [A033677_707]
  decide
private theorem A033677_708 : OMA.S_oeis_a090680.A033677 708 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 708 ∧ 708 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 708 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 708 → (t ∣ 708 ∧ 708 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_708 :
    ∃ p : ℕ, p.Prime ∧ 708 < p ∧ p < 708 + OMA.S_oeis_a090680.A033677 708 := by
  refine ⟨709, by norm_num, by decide, ?_⟩
  rw [A033677_708]
  decide
private theorem A033677_709 : OMA.S_oeis_a090680.A033677 709 = 709 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 709 ∧ 709 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 709 ∈ s)
  · have hne : s.Nonempty := ⟨709, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 709 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 709 → (t ∣ 709 ∧ 709 ≤ t * t) → 709 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_709 :
    ∃ p : ℕ, p.Prime ∧ 709 < p ∧ p < 709 + OMA.S_oeis_a090680.A033677 709 := by
  refine ⟨719, by norm_num, by decide, ?_⟩
  rw [A033677_709]
  decide
private theorem A033677_710 : OMA.S_oeis_a090680.A033677 710 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 710 ∧ 710 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 710 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 710 → (t ∣ 710 ∧ 710 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_710 :
    ∃ p : ℕ, p.Prime ∧ 710 < p ∧ p < 710 + OMA.S_oeis_a090680.A033677 710 := by
  refine ⟨719, by norm_num, by decide, ?_⟩
  rw [A033677_710]
  decide
private theorem A033677_711 : OMA.S_oeis_a090680.A033677 711 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 711 ∧ 711 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 711 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 711 → (t ∣ 711 ∧ 711 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_711 :
    ∃ p : ℕ, p.Prime ∧ 711 < p ∧ p < 711 + OMA.S_oeis_a090680.A033677 711 := by
  refine ⟨719, by norm_num, by decide, ?_⟩
  rw [A033677_711]
  decide
private theorem A033677_712 : OMA.S_oeis_a090680.A033677 712 = 89 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 712 ∧ 712 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 89 ∈ s)
  · have hne : s.Nonempty := ⟨89, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 712 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 712 → (t ∣ 712 ∧ 712 ≤ t * t) → 89 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_712 :
    ∃ p : ℕ, p.Prime ∧ 712 < p ∧ p < 712 + OMA.S_oeis_a090680.A033677 712 := by
  refine ⟨719, by norm_num, by decide, ?_⟩
  rw [A033677_712]
  decide
private theorem A033677_713 : OMA.S_oeis_a090680.A033677 713 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 713 ∧ 713 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 713 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 713 → (t ∣ 713 ∧ 713 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_713 :
    ∃ p : ℕ, p.Prime ∧ 713 < p ∧ p < 713 + OMA.S_oeis_a090680.A033677 713 := by
  refine ⟨719, by norm_num, by decide, ?_⟩
  rw [A033677_713]
  decide
private theorem A033677_714 : OMA.S_oeis_a090680.A033677 714 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 714 ∧ 714 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 714 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 714 → (t ∣ 714 ∧ 714 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_714 :
    ∃ p : ℕ, p.Prime ∧ 714 < p ∧ p < 714 + OMA.S_oeis_a090680.A033677 714 := by
  refine ⟨719, by norm_num, by decide, ?_⟩
  rw [A033677_714]
  decide
private theorem A033677_715 : OMA.S_oeis_a090680.A033677 715 = 55 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 715 ∧ 715 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 55 ∈ s)
  · have hne : s.Nonempty := ⟨55, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 715 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 715 → (t ∣ 715 ∧ 715 ≤ t * t) → 55 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_715 :
    ∃ p : ℕ, p.Prime ∧ 715 < p ∧ p < 715 + OMA.S_oeis_a090680.A033677 715 := by
  refine ⟨719, by norm_num, by decide, ?_⟩
  rw [A033677_715]
  decide
private theorem A033677_716 : OMA.S_oeis_a090680.A033677 716 = 179 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 716 ∧ 716 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 179 ∈ s)
  · have hne : s.Nonempty := ⟨179, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 716 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 716 → (t ∣ 716 ∧ 716 ≤ t * t) → 179 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_716 :
    ∃ p : ℕ, p.Prime ∧ 716 < p ∧ p < 716 + OMA.S_oeis_a090680.A033677 716 := by
  refine ⟨719, by norm_num, by decide, ?_⟩
  rw [A033677_716]
  decide
private theorem A033677_717 : OMA.S_oeis_a090680.A033677 717 = 239 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 717 ∧ 717 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 239 ∈ s)
  · have hne : s.Nonempty := ⟨239, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 717 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 717 → (t ∣ 717 ∧ 717 ≤ t * t) → 239 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_717 :
    ∃ p : ℕ, p.Prime ∧ 717 < p ∧ p < 717 + OMA.S_oeis_a090680.A033677 717 := by
  refine ⟨719, by norm_num, by decide, ?_⟩
  rw [A033677_717]
  decide
private theorem A033677_718 : OMA.S_oeis_a090680.A033677 718 = 359 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 718 ∧ 718 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 359 ∈ s)
  · have hne : s.Nonempty := ⟨359, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 718 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 718 → (t ∣ 718 ∧ 718 ≤ t * t) → 359 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_718 :
    ∃ p : ℕ, p.Prime ∧ 718 < p ∧ p < 718 + OMA.S_oeis_a090680.A033677 718 := by
  refine ⟨719, by norm_num, by decide, ?_⟩
  rw [A033677_718]
  decide
private theorem A033677_719 : OMA.S_oeis_a090680.A033677 719 = 719 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 719 ∧ 719 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 719 ∈ s)
  · have hne : s.Nonempty := ⟨719, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 719 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 719 → (t ∣ 719 ∧ 719 ≤ t * t) → 719 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_719 :
    ∃ p : ℕ, p.Prime ∧ 719 < p ∧ p < 719 + OMA.S_oeis_a090680.A033677 719 := by
  refine ⟨727, by norm_num, by decide, ?_⟩
  rw [A033677_719]
  decide
private theorem A033677_720 : OMA.S_oeis_a090680.A033677 720 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 720 ∧ 720 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 720 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 720 → (t ∣ 720 ∧ 720 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_720 :
    ∃ p : ℕ, p.Prime ∧ 720 < p ∧ p < 720 + OMA.S_oeis_a090680.A033677 720 := by
  refine ⟨727, by norm_num, by decide, ?_⟩
  rw [A033677_720]
  decide
private theorem A033677_721 : OMA.S_oeis_a090680.A033677 721 = 103 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 721 ∧ 721 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 103 ∈ s)
  · have hne : s.Nonempty := ⟨103, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 721 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 721 → (t ∣ 721 ∧ 721 ≤ t * t) → 103 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_721 :
    ∃ p : ℕ, p.Prime ∧ 721 < p ∧ p < 721 + OMA.S_oeis_a090680.A033677 721 := by
  refine ⟨727, by norm_num, by decide, ?_⟩
  rw [A033677_721]
  decide
private theorem A033677_722 : OMA.S_oeis_a090680.A033677 722 = 38 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 722 ∧ 722 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 38 ∈ s)
  · have hne : s.Nonempty := ⟨38, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 722 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 722 → (t ∣ 722 ∧ 722 ≤ t * t) → 38 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_722 :
    ∃ p : ℕ, p.Prime ∧ 722 < p ∧ p < 722 + OMA.S_oeis_a090680.A033677 722 := by
  refine ⟨727, by norm_num, by decide, ?_⟩
  rw [A033677_722]
  decide
private theorem A033677_723 : OMA.S_oeis_a090680.A033677 723 = 241 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 723 ∧ 723 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 241 ∈ s)
  · have hne : s.Nonempty := ⟨241, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 723 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 723 → (t ∣ 723 ∧ 723 ≤ t * t) → 241 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_723 :
    ∃ p : ℕ, p.Prime ∧ 723 < p ∧ p < 723 + OMA.S_oeis_a090680.A033677 723 := by
  refine ⟨727, by norm_num, by decide, ?_⟩
  rw [A033677_723]
  decide
private theorem A033677_724 : OMA.S_oeis_a090680.A033677 724 = 181 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 724 ∧ 724 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 181 ∈ s)
  · have hne : s.Nonempty := ⟨181, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 724 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 724 → (t ∣ 724 ∧ 724 ≤ t * t) → 181 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_724 :
    ∃ p : ℕ, p.Prime ∧ 724 < p ∧ p < 724 + OMA.S_oeis_a090680.A033677 724 := by
  refine ⟨727, by norm_num, by decide, ?_⟩
  rw [A033677_724]
  decide
private theorem A033677_725 : OMA.S_oeis_a090680.A033677 725 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 725 ∧ 725 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 725 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 725 → (t ∣ 725 ∧ 725 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_725 :
    ∃ p : ℕ, p.Prime ∧ 725 < p ∧ p < 725 + OMA.S_oeis_a090680.A033677 725 := by
  refine ⟨727, by norm_num, by decide, ?_⟩
  rw [A033677_725]
  decide
private theorem A033677_726 : OMA.S_oeis_a090680.A033677 726 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 726 ∧ 726 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 726 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 726 → (t ∣ 726 ∧ 726 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_726 :
    ∃ p : ℕ, p.Prime ∧ 726 < p ∧ p < 726 + OMA.S_oeis_a090680.A033677 726 := by
  refine ⟨727, by norm_num, by decide, ?_⟩
  rw [A033677_726]
  decide
private theorem A033677_727 : OMA.S_oeis_a090680.A033677 727 = 727 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 727 ∧ 727 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 727 ∈ s)
  · have hne : s.Nonempty := ⟨727, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 727 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 727 → (t ∣ 727 ∧ 727 ≤ t * t) → 727 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_727 :
    ∃ p : ℕ, p.Prime ∧ 727 < p ∧ p < 727 + OMA.S_oeis_a090680.A033677 727 := by
  refine ⟨733, by norm_num, by decide, ?_⟩
  rw [A033677_727]
  decide
private theorem A033677_728 : OMA.S_oeis_a090680.A033677 728 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 728 ∧ 728 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 728 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 728 → (t ∣ 728 ∧ 728 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_728 :
    ∃ p : ℕ, p.Prime ∧ 728 < p ∧ p < 728 + OMA.S_oeis_a090680.A033677 728 := by
  refine ⟨733, by norm_num, by decide, ?_⟩
  rw [A033677_728]
  decide
private theorem A033677_729 : OMA.S_oeis_a090680.A033677 729 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 729 ∧ 729 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 729 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 729 → (t ∣ 729 ∧ 729 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_729 :
    ∃ p : ℕ, p.Prime ∧ 729 < p ∧ p < 729 + OMA.S_oeis_a090680.A033677 729 := by
  refine ⟨733, by norm_num, by decide, ?_⟩
  rw [A033677_729]
  decide
private theorem A033677_730 : OMA.S_oeis_a090680.A033677 730 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 730 ∧ 730 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 730 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 730 → (t ∣ 730 ∧ 730 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_730 :
    ∃ p : ℕ, p.Prime ∧ 730 < p ∧ p < 730 + OMA.S_oeis_a090680.A033677 730 := by
  refine ⟨733, by norm_num, by decide, ?_⟩
  rw [A033677_730]
  decide
private theorem A033677_731 : OMA.S_oeis_a090680.A033677 731 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 731 ∧ 731 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 731 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 731 → (t ∣ 731 ∧ 731 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_731 :
    ∃ p : ℕ, p.Prime ∧ 731 < p ∧ p < 731 + OMA.S_oeis_a090680.A033677 731 := by
  refine ⟨733, by norm_num, by decide, ?_⟩
  rw [A033677_731]
  decide
private theorem A033677_732 : OMA.S_oeis_a090680.A033677 732 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 732 ∧ 732 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 732 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 732 → (t ∣ 732 ∧ 732 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_732 :
    ∃ p : ℕ, p.Prime ∧ 732 < p ∧ p < 732 + OMA.S_oeis_a090680.A033677 732 := by
  refine ⟨733, by norm_num, by decide, ?_⟩
  rw [A033677_732]
  decide
private theorem A033677_733 : OMA.S_oeis_a090680.A033677 733 = 733 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 733 ∧ 733 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 733 ∈ s)
  · have hne : s.Nonempty := ⟨733, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 733 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 733 → (t ∣ 733 ∧ 733 ≤ t * t) → 733 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_733 :
    ∃ p : ℕ, p.Prime ∧ 733 < p ∧ p < 733 + OMA.S_oeis_a090680.A033677 733 := by
  refine ⟨739, by norm_num, by decide, ?_⟩
  rw [A033677_733]
  decide
private theorem A033677_734 : OMA.S_oeis_a090680.A033677 734 = 367 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 734 ∧ 734 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 367 ∈ s)
  · have hne : s.Nonempty := ⟨367, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 734 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 734 → (t ∣ 734 ∧ 734 ≤ t * t) → 367 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_734 :
    ∃ p : ℕ, p.Prime ∧ 734 < p ∧ p < 734 + OMA.S_oeis_a090680.A033677 734 := by
  refine ⟨739, by norm_num, by decide, ?_⟩
  rw [A033677_734]
  decide
private theorem A033677_735 : OMA.S_oeis_a090680.A033677 735 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 735 ∧ 735 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 735 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 735 → (t ∣ 735 ∧ 735 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_735 :
    ∃ p : ℕ, p.Prime ∧ 735 < p ∧ p < 735 + OMA.S_oeis_a090680.A033677 735 := by
  refine ⟨739, by norm_num, by decide, ?_⟩
  rw [A033677_735]
  decide
private theorem A033677_736 : OMA.S_oeis_a090680.A033677 736 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 736 ∧ 736 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 736 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 736 → (t ∣ 736 ∧ 736 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_736 :
    ∃ p : ℕ, p.Prime ∧ 736 < p ∧ p < 736 + OMA.S_oeis_a090680.A033677 736 := by
  refine ⟨739, by norm_num, by decide, ?_⟩
  rw [A033677_736]
  decide
private theorem A033677_737 : OMA.S_oeis_a090680.A033677 737 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 737 ∧ 737 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 737 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 737 → (t ∣ 737 ∧ 737 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_737 :
    ∃ p : ℕ, p.Prime ∧ 737 < p ∧ p < 737 + OMA.S_oeis_a090680.A033677 737 := by
  refine ⟨739, by norm_num, by decide, ?_⟩
  rw [A033677_737]
  decide
private theorem A033677_738 : OMA.S_oeis_a090680.A033677 738 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 738 ∧ 738 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 738 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 738 → (t ∣ 738 ∧ 738 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_738 :
    ∃ p : ℕ, p.Prime ∧ 738 < p ∧ p < 738 + OMA.S_oeis_a090680.A033677 738 := by
  refine ⟨739, by norm_num, by decide, ?_⟩
  rw [A033677_738]
  decide
private theorem A033677_739 : OMA.S_oeis_a090680.A033677 739 = 739 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 739 ∧ 739 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 739 ∈ s)
  · have hne : s.Nonempty := ⟨739, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 739 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 739 → (t ∣ 739 ∧ 739 ≤ t * t) → 739 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_739 :
    ∃ p : ℕ, p.Prime ∧ 739 < p ∧ p < 739 + OMA.S_oeis_a090680.A033677 739 := by
  refine ⟨743, by norm_num, by decide, ?_⟩
  rw [A033677_739]
  decide
private theorem A033677_740 : OMA.S_oeis_a090680.A033677 740 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 740 ∧ 740 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 740 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 740 → (t ∣ 740 ∧ 740 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_740 :
    ∃ p : ℕ, p.Prime ∧ 740 < p ∧ p < 740 + OMA.S_oeis_a090680.A033677 740 := by
  refine ⟨743, by norm_num, by decide, ?_⟩
  rw [A033677_740]
  decide
private theorem A033677_741 : OMA.S_oeis_a090680.A033677 741 = 39 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 741 ∧ 741 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 39 ∈ s)
  · have hne : s.Nonempty := ⟨39, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 741 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 741 → (t ∣ 741 ∧ 741 ≤ t * t) → 39 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_741 :
    ∃ p : ℕ, p.Prime ∧ 741 < p ∧ p < 741 + OMA.S_oeis_a090680.A033677 741 := by
  refine ⟨743, by norm_num, by decide, ?_⟩
  rw [A033677_741]
  decide
private theorem A033677_742 : OMA.S_oeis_a090680.A033677 742 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 742 ∧ 742 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 742 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 742 → (t ∣ 742 ∧ 742 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_742 :
    ∃ p : ℕ, p.Prime ∧ 742 < p ∧ p < 742 + OMA.S_oeis_a090680.A033677 742 := by
  refine ⟨743, by norm_num, by decide, ?_⟩
  rw [A033677_742]
  decide
private theorem A033677_743 : OMA.S_oeis_a090680.A033677 743 = 743 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 743 ∧ 743 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 743 ∈ s)
  · have hne : s.Nonempty := ⟨743, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 743 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 743 → (t ∣ 743 ∧ 743 ≤ t * t) → 743 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_743 :
    ∃ p : ℕ, p.Prime ∧ 743 < p ∧ p < 743 + OMA.S_oeis_a090680.A033677 743 := by
  refine ⟨751, by norm_num, by decide, ?_⟩
  rw [A033677_743]
  decide
private theorem A033677_744 : OMA.S_oeis_a090680.A033677 744 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 744 ∧ 744 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 744 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 744 → (t ∣ 744 ∧ 744 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_744 :
    ∃ p : ℕ, p.Prime ∧ 744 < p ∧ p < 744 + OMA.S_oeis_a090680.A033677 744 := by
  refine ⟨751, by norm_num, by decide, ?_⟩
  rw [A033677_744]
  decide
private theorem A033677_745 : OMA.S_oeis_a090680.A033677 745 = 149 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 745 ∧ 745 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 149 ∈ s)
  · have hne : s.Nonempty := ⟨149, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 745 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 745 → (t ∣ 745 ∧ 745 ≤ t * t) → 149 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_745 :
    ∃ p : ℕ, p.Prime ∧ 745 < p ∧ p < 745 + OMA.S_oeis_a090680.A033677 745 := by
  refine ⟨751, by norm_num, by decide, ?_⟩
  rw [A033677_745]
  decide
private theorem A033677_746 : OMA.S_oeis_a090680.A033677 746 = 373 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 746 ∧ 746 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 373 ∈ s)
  · have hne : s.Nonempty := ⟨373, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 746 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 746 → (t ∣ 746 ∧ 746 ≤ t * t) → 373 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_746 :
    ∃ p : ℕ, p.Prime ∧ 746 < p ∧ p < 746 + OMA.S_oeis_a090680.A033677 746 := by
  refine ⟨751, by norm_num, by decide, ?_⟩
  rw [A033677_746]
  decide
private theorem A033677_747 : OMA.S_oeis_a090680.A033677 747 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 747 ∧ 747 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 747 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 747 → (t ∣ 747 ∧ 747 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_747 :
    ∃ p : ℕ, p.Prime ∧ 747 < p ∧ p < 747 + OMA.S_oeis_a090680.A033677 747 := by
  refine ⟨751, by norm_num, by decide, ?_⟩
  rw [A033677_747]
  decide
private theorem A033677_748 : OMA.S_oeis_a090680.A033677 748 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 748 ∧ 748 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 748 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 748 → (t ∣ 748 ∧ 748 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_748 :
    ∃ p : ℕ, p.Prime ∧ 748 < p ∧ p < 748 + OMA.S_oeis_a090680.A033677 748 := by
  refine ⟨751, by norm_num, by decide, ?_⟩
  rw [A033677_748]
  decide
private theorem A033677_749 : OMA.S_oeis_a090680.A033677 749 = 107 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 749 ∧ 749 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 107 ∈ s)
  · have hne : s.Nonempty := ⟨107, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 749 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 749 → (t ∣ 749 ∧ 749 ≤ t * t) → 107 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_749 :
    ∃ p : ℕ, p.Prime ∧ 749 < p ∧ p < 749 + OMA.S_oeis_a090680.A033677 749 := by
  refine ⟨751, by norm_num, by decide, ?_⟩
  rw [A033677_749]
  decide
private theorem A033677_750 : OMA.S_oeis_a090680.A033677 750 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 750 ∧ 750 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 750 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 750 → (t ∣ 750 ∧ 750 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_750 :
    ∃ p : ℕ, p.Prime ∧ 750 < p ∧ p < 750 + OMA.S_oeis_a090680.A033677 750 := by
  refine ⟨751, by norm_num, by decide, ?_⟩
  rw [A033677_750]
  decide
private theorem A033677_751 : OMA.S_oeis_a090680.A033677 751 = 751 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 751 ∧ 751 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 751 ∈ s)
  · have hne : s.Nonempty := ⟨751, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 751 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 751 → (t ∣ 751 ∧ 751 ≤ t * t) → 751 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_751 :
    ∃ p : ℕ, p.Prime ∧ 751 < p ∧ p < 751 + OMA.S_oeis_a090680.A033677 751 := by
  refine ⟨757, by norm_num, by decide, ?_⟩
  rw [A033677_751]
  decide
private theorem A033677_752 : OMA.S_oeis_a090680.A033677 752 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 752 ∧ 752 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 752 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 752 → (t ∣ 752 ∧ 752 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_752 :
    ∃ p : ℕ, p.Prime ∧ 752 < p ∧ p < 752 + OMA.S_oeis_a090680.A033677 752 := by
  refine ⟨757, by norm_num, by decide, ?_⟩
  rw [A033677_752]
  decide
private theorem A033677_753 : OMA.S_oeis_a090680.A033677 753 = 251 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 753 ∧ 753 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 251 ∈ s)
  · have hne : s.Nonempty := ⟨251, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 753 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 753 → (t ∣ 753 ∧ 753 ≤ t * t) → 251 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_753 :
    ∃ p : ℕ, p.Prime ∧ 753 < p ∧ p < 753 + OMA.S_oeis_a090680.A033677 753 := by
  refine ⟨757, by norm_num, by decide, ?_⟩
  rw [A033677_753]
  decide
private theorem A033677_754 : OMA.S_oeis_a090680.A033677 754 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 754 ∧ 754 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 754 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 754 → (t ∣ 754 ∧ 754 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_754 :
    ∃ p : ℕ, p.Prime ∧ 754 < p ∧ p < 754 + OMA.S_oeis_a090680.A033677 754 := by
  refine ⟨757, by norm_num, by decide, ?_⟩
  rw [A033677_754]
  decide
private theorem A033677_755 : OMA.S_oeis_a090680.A033677 755 = 151 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 755 ∧ 755 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 151 ∈ s)
  · have hne : s.Nonempty := ⟨151, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 755 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 755 → (t ∣ 755 ∧ 755 ≤ t * t) → 151 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_755 :
    ∃ p : ℕ, p.Prime ∧ 755 < p ∧ p < 755 + OMA.S_oeis_a090680.A033677 755 := by
  refine ⟨757, by norm_num, by decide, ?_⟩
  rw [A033677_755]
  decide
private theorem A033677_756 : OMA.S_oeis_a090680.A033677 756 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 756 ∧ 756 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 756 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 756 → (t ∣ 756 ∧ 756 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_756 :
    ∃ p : ℕ, p.Prime ∧ 756 < p ∧ p < 756 + OMA.S_oeis_a090680.A033677 756 := by
  refine ⟨757, by norm_num, by decide, ?_⟩
  rw [A033677_756]
  decide
private theorem A033677_757 : OMA.S_oeis_a090680.A033677 757 = 757 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 757 ∧ 757 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 757 ∈ s)
  · have hne : s.Nonempty := ⟨757, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 757 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 757 → (t ∣ 757 ∧ 757 ≤ t * t) → 757 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_757 :
    ∃ p : ℕ, p.Prime ∧ 757 < p ∧ p < 757 + OMA.S_oeis_a090680.A033677 757 := by
  refine ⟨761, by norm_num, by decide, ?_⟩
  rw [A033677_757]
  decide
private theorem A033677_758 : OMA.S_oeis_a090680.A033677 758 = 379 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 758 ∧ 758 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 379 ∈ s)
  · have hne : s.Nonempty := ⟨379, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 758 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 758 → (t ∣ 758 ∧ 758 ≤ t * t) → 379 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_758 :
    ∃ p : ℕ, p.Prime ∧ 758 < p ∧ p < 758 + OMA.S_oeis_a090680.A033677 758 := by
  refine ⟨761, by norm_num, by decide, ?_⟩
  rw [A033677_758]
  decide
private theorem A033677_759 : OMA.S_oeis_a090680.A033677 759 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 759 ∧ 759 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 759 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 759 → (t ∣ 759 ∧ 759 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_759 :
    ∃ p : ℕ, p.Prime ∧ 759 < p ∧ p < 759 + OMA.S_oeis_a090680.A033677 759 := by
  refine ⟨761, by norm_num, by decide, ?_⟩
  rw [A033677_759]
  decide
private theorem A033677_760 : OMA.S_oeis_a090680.A033677 760 = 38 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 760 ∧ 760 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 38 ∈ s)
  · have hne : s.Nonempty := ⟨38, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 760 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 760 → (t ∣ 760 ∧ 760 ≤ t * t) → 38 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_760 :
    ∃ p : ℕ, p.Prime ∧ 760 < p ∧ p < 760 + OMA.S_oeis_a090680.A033677 760 := by
  refine ⟨761, by norm_num, by decide, ?_⟩
  rw [A033677_760]
  decide
private theorem A033677_761 : OMA.S_oeis_a090680.A033677 761 = 761 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 761 ∧ 761 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 761 ∈ s)
  · have hne : s.Nonempty := ⟨761, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 761 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 761 → (t ∣ 761 ∧ 761 ≤ t * t) → 761 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_761 :
    ∃ p : ℕ, p.Prime ∧ 761 < p ∧ p < 761 + OMA.S_oeis_a090680.A033677 761 := by
  refine ⟨769, by norm_num, by decide, ?_⟩
  rw [A033677_761]
  decide
private theorem A033677_762 : OMA.S_oeis_a090680.A033677 762 = 127 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 762 ∧ 762 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 127 ∈ s)
  · have hne : s.Nonempty := ⟨127, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 762 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 762 → (t ∣ 762 ∧ 762 ≤ t * t) → 127 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_762 :
    ∃ p : ℕ, p.Prime ∧ 762 < p ∧ p < 762 + OMA.S_oeis_a090680.A033677 762 := by
  refine ⟨769, by norm_num, by decide, ?_⟩
  rw [A033677_762]
  decide
private theorem A033677_763 : OMA.S_oeis_a090680.A033677 763 = 109 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 763 ∧ 763 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 109 ∈ s)
  · have hne : s.Nonempty := ⟨109, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 763 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 763 → (t ∣ 763 ∧ 763 ≤ t * t) → 109 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_763 :
    ∃ p : ℕ, p.Prime ∧ 763 < p ∧ p < 763 + OMA.S_oeis_a090680.A033677 763 := by
  refine ⟨769, by norm_num, by decide, ?_⟩
  rw [A033677_763]
  decide
private theorem A033677_764 : OMA.S_oeis_a090680.A033677 764 = 191 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 764 ∧ 764 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 191 ∈ s)
  · have hne : s.Nonempty := ⟨191, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 764 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 764 → (t ∣ 764 ∧ 764 ≤ t * t) → 191 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_764 :
    ∃ p : ℕ, p.Prime ∧ 764 < p ∧ p < 764 + OMA.S_oeis_a090680.A033677 764 := by
  refine ⟨769, by norm_num, by decide, ?_⟩
  rw [A033677_764]
  decide
private theorem A033677_765 : OMA.S_oeis_a090680.A033677 765 = 45 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 765 ∧ 765 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 45 ∈ s)
  · have hne : s.Nonempty := ⟨45, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 765 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 765 → (t ∣ 765 ∧ 765 ≤ t * t) → 45 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_765 :
    ∃ p : ℕ, p.Prime ∧ 765 < p ∧ p < 765 + OMA.S_oeis_a090680.A033677 765 := by
  refine ⟨769, by norm_num, by decide, ?_⟩
  rw [A033677_765]
  decide
private theorem A033677_766 : OMA.S_oeis_a090680.A033677 766 = 383 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 766 ∧ 766 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 383 ∈ s)
  · have hne : s.Nonempty := ⟨383, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 766 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 766 → (t ∣ 766 ∧ 766 ≤ t * t) → 383 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_766 :
    ∃ p : ℕ, p.Prime ∧ 766 < p ∧ p < 766 + OMA.S_oeis_a090680.A033677 766 := by
  refine ⟨769, by norm_num, by decide, ?_⟩
  rw [A033677_766]
  decide
private theorem A033677_767 : OMA.S_oeis_a090680.A033677 767 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 767 ∧ 767 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 767 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 767 → (t ∣ 767 ∧ 767 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_767 :
    ∃ p : ℕ, p.Prime ∧ 767 < p ∧ p < 767 + OMA.S_oeis_a090680.A033677 767 := by
  refine ⟨769, by norm_num, by decide, ?_⟩
  rw [A033677_767]
  decide
private theorem A033677_768 : OMA.S_oeis_a090680.A033677 768 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 768 ∧ 768 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 768 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 768 → (t ∣ 768 ∧ 768 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_768 :
    ∃ p : ℕ, p.Prime ∧ 768 < p ∧ p < 768 + OMA.S_oeis_a090680.A033677 768 := by
  refine ⟨769, by norm_num, by decide, ?_⟩
  rw [A033677_768]
  decide
private theorem A033677_769 : OMA.S_oeis_a090680.A033677 769 = 769 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 769 ∧ 769 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 769 ∈ s)
  · have hne : s.Nonempty := ⟨769, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 769 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 769 → (t ∣ 769 ∧ 769 ≤ t * t) → 769 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_769 :
    ∃ p : ℕ, p.Prime ∧ 769 < p ∧ p < 769 + OMA.S_oeis_a090680.A033677 769 := by
  refine ⟨773, by norm_num, by decide, ?_⟩
  rw [A033677_769]
  decide
private theorem A033677_770 : OMA.S_oeis_a090680.A033677 770 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 770 ∧ 770 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 770 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 770 → (t ∣ 770 ∧ 770 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_770 :
    ∃ p : ℕ, p.Prime ∧ 770 < p ∧ p < 770 + OMA.S_oeis_a090680.A033677 770 := by
  refine ⟨773, by norm_num, by decide, ?_⟩
  rw [A033677_770]
  decide
private theorem A033677_771 : OMA.S_oeis_a090680.A033677 771 = 257 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 771 ∧ 771 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 257 ∈ s)
  · have hne : s.Nonempty := ⟨257, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 771 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 771 → (t ∣ 771 ∧ 771 ≤ t * t) → 257 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_771 :
    ∃ p : ℕ, p.Prime ∧ 771 < p ∧ p < 771 + OMA.S_oeis_a090680.A033677 771 := by
  refine ⟨773, by norm_num, by decide, ?_⟩
  rw [A033677_771]
  decide
private theorem A033677_772 : OMA.S_oeis_a090680.A033677 772 = 193 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 772 ∧ 772 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 193 ∈ s)
  · have hne : s.Nonempty := ⟨193, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 772 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 772 → (t ∣ 772 ∧ 772 ≤ t * t) → 193 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_772 :
    ∃ p : ℕ, p.Prime ∧ 772 < p ∧ p < 772 + OMA.S_oeis_a090680.A033677 772 := by
  refine ⟨773, by norm_num, by decide, ?_⟩
  rw [A033677_772]
  decide
private theorem A033677_773 : OMA.S_oeis_a090680.A033677 773 = 773 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 773 ∧ 773 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 773 ∈ s)
  · have hne : s.Nonempty := ⟨773, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 773 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 773 → (t ∣ 773 ∧ 773 ≤ t * t) → 773 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_773 :
    ∃ p : ℕ, p.Prime ∧ 773 < p ∧ p < 773 + OMA.S_oeis_a090680.A033677 773 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_773]
  decide
private theorem A033677_774 : OMA.S_oeis_a090680.A033677 774 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 774 ∧ 774 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 774 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 774 → (t ∣ 774 ∧ 774 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_774 :
    ∃ p : ℕ, p.Prime ∧ 774 < p ∧ p < 774 + OMA.S_oeis_a090680.A033677 774 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_774]
  decide
private theorem A033677_775 : OMA.S_oeis_a090680.A033677 775 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 775 ∧ 775 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 775 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 775 → (t ∣ 775 ∧ 775 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_775 :
    ∃ p : ℕ, p.Prime ∧ 775 < p ∧ p < 775 + OMA.S_oeis_a090680.A033677 775 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_775]
  decide
private theorem A033677_776 : OMA.S_oeis_a090680.A033677 776 = 97 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 776 ∧ 776 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 97 ∈ s)
  · have hne : s.Nonempty := ⟨97, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 776 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 776 → (t ∣ 776 ∧ 776 ≤ t * t) → 97 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_776 :
    ∃ p : ℕ, p.Prime ∧ 776 < p ∧ p < 776 + OMA.S_oeis_a090680.A033677 776 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_776]
  decide
private theorem A033677_777 : OMA.S_oeis_a090680.A033677 777 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 777 ∧ 777 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 777 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 777 → (t ∣ 777 ∧ 777 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_777 :
    ∃ p : ℕ, p.Prime ∧ 777 < p ∧ p < 777 + OMA.S_oeis_a090680.A033677 777 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_777]
  decide
private theorem A033677_778 : OMA.S_oeis_a090680.A033677 778 = 389 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 778 ∧ 778 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 389 ∈ s)
  · have hne : s.Nonempty := ⟨389, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 778 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 778 → (t ∣ 778 ∧ 778 ≤ t * t) → 389 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_778 :
    ∃ p : ℕ, p.Prime ∧ 778 < p ∧ p < 778 + OMA.S_oeis_a090680.A033677 778 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_778]
  decide
private theorem A033677_779 : OMA.S_oeis_a090680.A033677 779 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 779 ∧ 779 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 779 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 779 → (t ∣ 779 ∧ 779 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_779 :
    ∃ p : ℕ, p.Prime ∧ 779 < p ∧ p < 779 + OMA.S_oeis_a090680.A033677 779 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_779]
  decide
private theorem A033677_780 : OMA.S_oeis_a090680.A033677 780 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 780 ∧ 780 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 780 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 780 → (t ∣ 780 ∧ 780 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_780 :
    ∃ p : ℕ, p.Prime ∧ 780 < p ∧ p < 780 + OMA.S_oeis_a090680.A033677 780 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_780]
  decide
private theorem A033677_781 : OMA.S_oeis_a090680.A033677 781 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 781 ∧ 781 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 781 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 781 → (t ∣ 781 ∧ 781 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_781 :
    ∃ p : ℕ, p.Prime ∧ 781 < p ∧ p < 781 + OMA.S_oeis_a090680.A033677 781 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_781]
  decide
private theorem A033677_782 : OMA.S_oeis_a090680.A033677 782 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 782 ∧ 782 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 782 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 782 → (t ∣ 782 ∧ 782 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_782 :
    ∃ p : ℕ, p.Prime ∧ 782 < p ∧ p < 782 + OMA.S_oeis_a090680.A033677 782 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_782]
  decide
private theorem A033677_783 : OMA.S_oeis_a090680.A033677 783 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 783 ∧ 783 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 783 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 783 → (t ∣ 783 ∧ 783 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_783 :
    ∃ p : ℕ, p.Prime ∧ 783 < p ∧ p < 783 + OMA.S_oeis_a090680.A033677 783 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_783]
  decide
private theorem A033677_784 : OMA.S_oeis_a090680.A033677 784 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 784 ∧ 784 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 784 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 784 → (t ∣ 784 ∧ 784 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_784 :
    ∃ p : ℕ, p.Prime ∧ 784 < p ∧ p < 784 + OMA.S_oeis_a090680.A033677 784 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_784]
  decide
private theorem A033677_785 : OMA.S_oeis_a090680.A033677 785 = 157 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 785 ∧ 785 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 157 ∈ s)
  · have hne : s.Nonempty := ⟨157, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 785 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 785 → (t ∣ 785 ∧ 785 ≤ t * t) → 157 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_785 :
    ∃ p : ℕ, p.Prime ∧ 785 < p ∧ p < 785 + OMA.S_oeis_a090680.A033677 785 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_785]
  decide
private theorem A033677_786 : OMA.S_oeis_a090680.A033677 786 = 131 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 786 ∧ 786 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 131 ∈ s)
  · have hne : s.Nonempty := ⟨131, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 786 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 786 → (t ∣ 786 ∧ 786 ≤ t * t) → 131 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_786 :
    ∃ p : ℕ, p.Prime ∧ 786 < p ∧ p < 786 + OMA.S_oeis_a090680.A033677 786 := by
  refine ⟨787, by norm_num, by decide, ?_⟩
  rw [A033677_786]
  decide
private theorem A033677_787 : OMA.S_oeis_a090680.A033677 787 = 787 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 787 ∧ 787 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 787 ∈ s)
  · have hne : s.Nonempty := ⟨787, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 787 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 787 → (t ∣ 787 ∧ 787 ≤ t * t) → 787 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_787 :
    ∃ p : ℕ, p.Prime ∧ 787 < p ∧ p < 787 + OMA.S_oeis_a090680.A033677 787 := by
  refine ⟨797, by norm_num, by decide, ?_⟩
  rw [A033677_787]
  decide
private theorem A033677_788 : OMA.S_oeis_a090680.A033677 788 = 197 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 788 ∧ 788 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 197 ∈ s)
  · have hne : s.Nonempty := ⟨197, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 788 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 788 → (t ∣ 788 ∧ 788 ≤ t * t) → 197 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_788 :
    ∃ p : ℕ, p.Prime ∧ 788 < p ∧ p < 788 + OMA.S_oeis_a090680.A033677 788 := by
  refine ⟨797, by norm_num, by decide, ?_⟩
  rw [A033677_788]
  decide
private theorem A033677_789 : OMA.S_oeis_a090680.A033677 789 = 263 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 789 ∧ 789 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 263 ∈ s)
  · have hne : s.Nonempty := ⟨263, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 789 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 789 → (t ∣ 789 ∧ 789 ≤ t * t) → 263 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_789 :
    ∃ p : ℕ, p.Prime ∧ 789 < p ∧ p < 789 + OMA.S_oeis_a090680.A033677 789 := by
  refine ⟨797, by norm_num, by decide, ?_⟩
  rw [A033677_789]
  decide
private theorem A033677_790 : OMA.S_oeis_a090680.A033677 790 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 790 ∧ 790 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 790 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 790 → (t ∣ 790 ∧ 790 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_790 :
    ∃ p : ℕ, p.Prime ∧ 790 < p ∧ p < 790 + OMA.S_oeis_a090680.A033677 790 := by
  refine ⟨797, by norm_num, by decide, ?_⟩
  rw [A033677_790]
  decide
private theorem A033677_791 : OMA.S_oeis_a090680.A033677 791 = 113 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 791 ∧ 791 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 113 ∈ s)
  · have hne : s.Nonempty := ⟨113, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 791 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 791 → (t ∣ 791 ∧ 791 ≤ t * t) → 113 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_791 :
    ∃ p : ℕ, p.Prime ∧ 791 < p ∧ p < 791 + OMA.S_oeis_a090680.A033677 791 := by
  refine ⟨797, by norm_num, by decide, ?_⟩
  rw [A033677_791]
  decide
private theorem A033677_792 : OMA.S_oeis_a090680.A033677 792 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 792 ∧ 792 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 792 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 792 → (t ∣ 792 ∧ 792 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_792 :
    ∃ p : ℕ, p.Prime ∧ 792 < p ∧ p < 792 + OMA.S_oeis_a090680.A033677 792 := by
  refine ⟨797, by norm_num, by decide, ?_⟩
  rw [A033677_792]
  decide
private theorem A033677_793 : OMA.S_oeis_a090680.A033677 793 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 793 ∧ 793 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 793 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 793 → (t ∣ 793 ∧ 793 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_793 :
    ∃ p : ℕ, p.Prime ∧ 793 < p ∧ p < 793 + OMA.S_oeis_a090680.A033677 793 := by
  refine ⟨797, by norm_num, by decide, ?_⟩
  rw [A033677_793]
  decide
private theorem A033677_794 : OMA.S_oeis_a090680.A033677 794 = 397 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 794 ∧ 794 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 397 ∈ s)
  · have hne : s.Nonempty := ⟨397, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 794 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 794 → (t ∣ 794 ∧ 794 ≤ t * t) → 397 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_794 :
    ∃ p : ℕ, p.Prime ∧ 794 < p ∧ p < 794 + OMA.S_oeis_a090680.A033677 794 := by
  refine ⟨797, by norm_num, by decide, ?_⟩
  rw [A033677_794]
  decide
private theorem A033677_795 : OMA.S_oeis_a090680.A033677 795 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 795 ∧ 795 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 795 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 795 → (t ∣ 795 ∧ 795 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_795 :
    ∃ p : ℕ, p.Prime ∧ 795 < p ∧ p < 795 + OMA.S_oeis_a090680.A033677 795 := by
  refine ⟨797, by norm_num, by decide, ?_⟩
  rw [A033677_795]
  decide
private theorem A033677_796 : OMA.S_oeis_a090680.A033677 796 = 199 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 796 ∧ 796 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 199 ∈ s)
  · have hne : s.Nonempty := ⟨199, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 796 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 796 → (t ∣ 796 ∧ 796 ≤ t * t) → 199 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_796 :
    ∃ p : ℕ, p.Prime ∧ 796 < p ∧ p < 796 + OMA.S_oeis_a090680.A033677 796 := by
  refine ⟨797, by norm_num, by decide, ?_⟩
  rw [A033677_796]
  decide
private theorem A033677_797 : OMA.S_oeis_a090680.A033677 797 = 797 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 797 ∧ 797 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 797 ∈ s)
  · have hne : s.Nonempty := ⟨797, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 797 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 797 → (t ∣ 797 ∧ 797 ≤ t * t) → 797 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_797 :
    ∃ p : ℕ, p.Prime ∧ 797 < p ∧ p < 797 + OMA.S_oeis_a090680.A033677 797 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_797]
  decide
private theorem A033677_798 : OMA.S_oeis_a090680.A033677 798 = 38 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 798 ∧ 798 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 38 ∈ s)
  · have hne : s.Nonempty := ⟨38, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 798 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 798 → (t ∣ 798 ∧ 798 ≤ t * t) → 38 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_798 :
    ∃ p : ℕ, p.Prime ∧ 798 < p ∧ p < 798 + OMA.S_oeis_a090680.A033677 798 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_798]
  decide
private theorem A033677_799 : OMA.S_oeis_a090680.A033677 799 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 799 ∧ 799 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 799 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 799 → (t ∣ 799 ∧ 799 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_799 :
    ∃ p : ℕ, p.Prime ∧ 799 < p ∧ p < 799 + OMA.S_oeis_a090680.A033677 799 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_799]
  decide
private theorem A033677_800 : OMA.S_oeis_a090680.A033677 800 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 800 ∧ 800 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 800 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 800 → (t ∣ 800 ∧ 800 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_800 :
    ∃ p : ℕ, p.Prime ∧ 800 < p ∧ p < 800 + OMA.S_oeis_a090680.A033677 800 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_800]
  decide
private theorem A033677_801 : OMA.S_oeis_a090680.A033677 801 = 89 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 801 ∧ 801 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 89 ∈ s)
  · have hne : s.Nonempty := ⟨89, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 801 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 801 → (t ∣ 801 ∧ 801 ≤ t * t) → 89 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_801 :
    ∃ p : ℕ, p.Prime ∧ 801 < p ∧ p < 801 + OMA.S_oeis_a090680.A033677 801 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_801]
  decide
private theorem A033677_802 : OMA.S_oeis_a090680.A033677 802 = 401 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 802 ∧ 802 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 401 ∈ s)
  · have hne : s.Nonempty := ⟨401, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 802 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 802 → (t ∣ 802 ∧ 802 ≤ t * t) → 401 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_802 :
    ∃ p : ℕ, p.Prime ∧ 802 < p ∧ p < 802 + OMA.S_oeis_a090680.A033677 802 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_802]
  decide
private theorem A033677_803 : OMA.S_oeis_a090680.A033677 803 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 803 ∧ 803 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 803 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 803 → (t ∣ 803 ∧ 803 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_803 :
    ∃ p : ℕ, p.Prime ∧ 803 < p ∧ p < 803 + OMA.S_oeis_a090680.A033677 803 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_803]
  decide
private theorem A033677_804 : OMA.S_oeis_a090680.A033677 804 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 804 ∧ 804 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 804 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 804 → (t ∣ 804 ∧ 804 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_804 :
    ∃ p : ℕ, p.Prime ∧ 804 < p ∧ p < 804 + OMA.S_oeis_a090680.A033677 804 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_804]
  decide
private theorem A033677_805 : OMA.S_oeis_a090680.A033677 805 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 805 ∧ 805 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 805 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 805 → (t ∣ 805 ∧ 805 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_805 :
    ∃ p : ℕ, p.Prime ∧ 805 < p ∧ p < 805 + OMA.S_oeis_a090680.A033677 805 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_805]
  decide
private theorem A033677_806 : OMA.S_oeis_a090680.A033677 806 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 806 ∧ 806 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 806 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 806 → (t ∣ 806 ∧ 806 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_806 :
    ∃ p : ℕ, p.Prime ∧ 806 < p ∧ p < 806 + OMA.S_oeis_a090680.A033677 806 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_806]
  decide
private theorem A033677_807 : OMA.S_oeis_a090680.A033677 807 = 269 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 807 ∧ 807 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 269 ∈ s)
  · have hne : s.Nonempty := ⟨269, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 807 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 807 → (t ∣ 807 ∧ 807 ≤ t * t) → 269 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_807 :
    ∃ p : ℕ, p.Prime ∧ 807 < p ∧ p < 807 + OMA.S_oeis_a090680.A033677 807 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_807]
  decide
private theorem A033677_808 : OMA.S_oeis_a090680.A033677 808 = 101 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 808 ∧ 808 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 101 ∈ s)
  · have hne : s.Nonempty := ⟨101, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 808 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 808 → (t ∣ 808 ∧ 808 ≤ t * t) → 101 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_808 :
    ∃ p : ℕ, p.Prime ∧ 808 < p ∧ p < 808 + OMA.S_oeis_a090680.A033677 808 := by
  refine ⟨809, by norm_num, by decide, ?_⟩
  rw [A033677_808]
  decide
private theorem A033677_809 : OMA.S_oeis_a090680.A033677 809 = 809 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 809 ∧ 809 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 809 ∈ s)
  · have hne : s.Nonempty := ⟨809, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 809 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 809 → (t ∣ 809 ∧ 809 ≤ t * t) → 809 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_809 :
    ∃ p : ℕ, p.Prime ∧ 809 < p ∧ p < 809 + OMA.S_oeis_a090680.A033677 809 := by
  refine ⟨811, by norm_num, by decide, ?_⟩
  rw [A033677_809]
  decide
private theorem A033677_810 : OMA.S_oeis_a090680.A033677 810 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 810 ∧ 810 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 810 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 810 → (t ∣ 810 ∧ 810 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_810 :
    ∃ p : ℕ, p.Prime ∧ 810 < p ∧ p < 810 + OMA.S_oeis_a090680.A033677 810 := by
  refine ⟨811, by norm_num, by decide, ?_⟩
  rw [A033677_810]
  decide
private theorem A033677_811 : OMA.S_oeis_a090680.A033677 811 = 811 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 811 ∧ 811 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 811 ∈ s)
  · have hne : s.Nonempty := ⟨811, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 811 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 811 → (t ∣ 811 ∧ 811 ≤ t * t) → 811 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_811 :
    ∃ p : ℕ, p.Prime ∧ 811 < p ∧ p < 811 + OMA.S_oeis_a090680.A033677 811 := by
  refine ⟨821, by norm_num, by decide, ?_⟩
  rw [A033677_811]
  decide
private theorem A033677_812 : OMA.S_oeis_a090680.A033677 812 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 812 ∧ 812 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 812 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 812 → (t ∣ 812 ∧ 812 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_812 :
    ∃ p : ℕ, p.Prime ∧ 812 < p ∧ p < 812 + OMA.S_oeis_a090680.A033677 812 := by
  refine ⟨821, by norm_num, by decide, ?_⟩
  rw [A033677_812]
  decide
private theorem A033677_813 : OMA.S_oeis_a090680.A033677 813 = 271 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 813 ∧ 813 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 271 ∈ s)
  · have hne : s.Nonempty := ⟨271, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 813 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 813 → (t ∣ 813 ∧ 813 ≤ t * t) → 271 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_813 :
    ∃ p : ℕ, p.Prime ∧ 813 < p ∧ p < 813 + OMA.S_oeis_a090680.A033677 813 := by
  refine ⟨821, by norm_num, by decide, ?_⟩
  rw [A033677_813]
  decide
private theorem A033677_814 : OMA.S_oeis_a090680.A033677 814 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 814 ∧ 814 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 814 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 814 → (t ∣ 814 ∧ 814 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_814 :
    ∃ p : ℕ, p.Prime ∧ 814 < p ∧ p < 814 + OMA.S_oeis_a090680.A033677 814 := by
  refine ⟨821, by norm_num, by decide, ?_⟩
  rw [A033677_814]
  decide
private theorem A033677_815 : OMA.S_oeis_a090680.A033677 815 = 163 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 815 ∧ 815 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 163 ∈ s)
  · have hne : s.Nonempty := ⟨163, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 815 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 815 → (t ∣ 815 ∧ 815 ≤ t * t) → 163 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_815 :
    ∃ p : ℕ, p.Prime ∧ 815 < p ∧ p < 815 + OMA.S_oeis_a090680.A033677 815 := by
  refine ⟨821, by norm_num, by decide, ?_⟩
  rw [A033677_815]
  decide
private theorem A033677_816 : OMA.S_oeis_a090680.A033677 816 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 816 ∧ 816 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 816 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 816 → (t ∣ 816 ∧ 816 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_816 :
    ∃ p : ℕ, p.Prime ∧ 816 < p ∧ p < 816 + OMA.S_oeis_a090680.A033677 816 := by
  refine ⟨821, by norm_num, by decide, ?_⟩
  rw [A033677_816]
  decide
private theorem A033677_817 : OMA.S_oeis_a090680.A033677 817 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 817 ∧ 817 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 817 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 817 → (t ∣ 817 ∧ 817 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_817 :
    ∃ p : ℕ, p.Prime ∧ 817 < p ∧ p < 817 + OMA.S_oeis_a090680.A033677 817 := by
  refine ⟨821, by norm_num, by decide, ?_⟩
  rw [A033677_817]
  decide
private theorem A033677_818 : OMA.S_oeis_a090680.A033677 818 = 409 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 818 ∧ 818 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 409 ∈ s)
  · have hne : s.Nonempty := ⟨409, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 818 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 818 → (t ∣ 818 ∧ 818 ≤ t * t) → 409 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_818 :
    ∃ p : ℕ, p.Prime ∧ 818 < p ∧ p < 818 + OMA.S_oeis_a090680.A033677 818 := by
  refine ⟨821, by norm_num, by decide, ?_⟩
  rw [A033677_818]
  decide
private theorem A033677_819 : OMA.S_oeis_a090680.A033677 819 = 39 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 819 ∧ 819 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 39 ∈ s)
  · have hne : s.Nonempty := ⟨39, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 819 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 819 → (t ∣ 819 ∧ 819 ≤ t * t) → 39 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_819 :
    ∃ p : ℕ, p.Prime ∧ 819 < p ∧ p < 819 + OMA.S_oeis_a090680.A033677 819 := by
  refine ⟨821, by norm_num, by decide, ?_⟩
  rw [A033677_819]
  decide
private theorem A033677_820 : OMA.S_oeis_a090680.A033677 820 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 820 ∧ 820 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 820 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 820 → (t ∣ 820 ∧ 820 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_820 :
    ∃ p : ℕ, p.Prime ∧ 820 < p ∧ p < 820 + OMA.S_oeis_a090680.A033677 820 := by
  refine ⟨821, by norm_num, by decide, ?_⟩
  rw [A033677_820]
  decide
private theorem A033677_821 : OMA.S_oeis_a090680.A033677 821 = 821 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 821 ∧ 821 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 821 ∈ s)
  · have hne : s.Nonempty := ⟨821, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 821 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 821 → (t ∣ 821 ∧ 821 ≤ t * t) → 821 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_821 :
    ∃ p : ℕ, p.Prime ∧ 821 < p ∧ p < 821 + OMA.S_oeis_a090680.A033677 821 := by
  refine ⟨823, by norm_num, by decide, ?_⟩
  rw [A033677_821]
  decide
private theorem A033677_822 : OMA.S_oeis_a090680.A033677 822 = 137 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 822 ∧ 822 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 137 ∈ s)
  · have hne : s.Nonempty := ⟨137, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 822 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 822 → (t ∣ 822 ∧ 822 ≤ t * t) → 137 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_822 :
    ∃ p : ℕ, p.Prime ∧ 822 < p ∧ p < 822 + OMA.S_oeis_a090680.A033677 822 := by
  refine ⟨823, by norm_num, by decide, ?_⟩
  rw [A033677_822]
  decide
private theorem A033677_823 : OMA.S_oeis_a090680.A033677 823 = 823 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 823 ∧ 823 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 823 ∈ s)
  · have hne : s.Nonempty := ⟨823, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 823 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 823 → (t ∣ 823 ∧ 823 ≤ t * t) → 823 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_823 :
    ∃ p : ℕ, p.Prime ∧ 823 < p ∧ p < 823 + OMA.S_oeis_a090680.A033677 823 := by
  refine ⟨827, by norm_num, by decide, ?_⟩
  rw [A033677_823]
  decide
private theorem A033677_824 : OMA.S_oeis_a090680.A033677 824 = 103 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 824 ∧ 824 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 103 ∈ s)
  · have hne : s.Nonempty := ⟨103, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 824 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 824 → (t ∣ 824 ∧ 824 ≤ t * t) → 103 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_824 :
    ∃ p : ℕ, p.Prime ∧ 824 < p ∧ p < 824 + OMA.S_oeis_a090680.A033677 824 := by
  refine ⟨827, by norm_num, by decide, ?_⟩
  rw [A033677_824]
  decide
private theorem A033677_825 : OMA.S_oeis_a090680.A033677 825 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 825 ∧ 825 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 825 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 825 → (t ∣ 825 ∧ 825 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_825 :
    ∃ p : ℕ, p.Prime ∧ 825 < p ∧ p < 825 + OMA.S_oeis_a090680.A033677 825 := by
  refine ⟨827, by norm_num, by decide, ?_⟩
  rw [A033677_825]
  decide
private theorem A033677_826 : OMA.S_oeis_a090680.A033677 826 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 826 ∧ 826 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 826 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 826 → (t ∣ 826 ∧ 826 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_826 :
    ∃ p : ℕ, p.Prime ∧ 826 < p ∧ p < 826 + OMA.S_oeis_a090680.A033677 826 := by
  refine ⟨827, by norm_num, by decide, ?_⟩
  rw [A033677_826]
  decide
private theorem A033677_827 : OMA.S_oeis_a090680.A033677 827 = 827 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 827 ∧ 827 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 827 ∈ s)
  · have hne : s.Nonempty := ⟨827, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 827 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 827 → (t ∣ 827 ∧ 827 ≤ t * t) → 827 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_827 :
    ∃ p : ℕ, p.Prime ∧ 827 < p ∧ p < 827 + OMA.S_oeis_a090680.A033677 827 := by
  refine ⟨829, by norm_num, by decide, ?_⟩
  rw [A033677_827]
  decide
private theorem A033677_828 : OMA.S_oeis_a090680.A033677 828 = 36 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 828 ∧ 828 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 36 ∈ s)
  · have hne : s.Nonempty := ⟨36, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 828 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 828 → (t ∣ 828 ∧ 828 ≤ t * t) → 36 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_828 :
    ∃ p : ℕ, p.Prime ∧ 828 < p ∧ p < 828 + OMA.S_oeis_a090680.A033677 828 := by
  refine ⟨829, by norm_num, by decide, ?_⟩
  rw [A033677_828]
  decide
private theorem A033677_829 : OMA.S_oeis_a090680.A033677 829 = 829 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 829 ∧ 829 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 829 ∈ s)
  · have hne : s.Nonempty := ⟨829, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 829 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 829 → (t ∣ 829 ∧ 829 ≤ t * t) → 829 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_829 :
    ∃ p : ℕ, p.Prime ∧ 829 < p ∧ p < 829 + OMA.S_oeis_a090680.A033677 829 := by
  refine ⟨839, by norm_num, by decide, ?_⟩
  rw [A033677_829]
  decide
private theorem A033677_830 : OMA.S_oeis_a090680.A033677 830 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 830 ∧ 830 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 830 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 830 → (t ∣ 830 ∧ 830 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_830 :
    ∃ p : ℕ, p.Prime ∧ 830 < p ∧ p < 830 + OMA.S_oeis_a090680.A033677 830 := by
  refine ⟨839, by norm_num, by decide, ?_⟩
  rw [A033677_830]
  decide
private theorem A033677_831 : OMA.S_oeis_a090680.A033677 831 = 277 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 831 ∧ 831 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 277 ∈ s)
  · have hne : s.Nonempty := ⟨277, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 831 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 831 → (t ∣ 831 ∧ 831 ≤ t * t) → 277 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_831 :
    ∃ p : ℕ, p.Prime ∧ 831 < p ∧ p < 831 + OMA.S_oeis_a090680.A033677 831 := by
  refine ⟨839, by norm_num, by decide, ?_⟩
  rw [A033677_831]
  decide
private theorem A033677_832 : OMA.S_oeis_a090680.A033677 832 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 832 ∧ 832 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 832 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 832 → (t ∣ 832 ∧ 832 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_832 :
    ∃ p : ℕ, p.Prime ∧ 832 < p ∧ p < 832 + OMA.S_oeis_a090680.A033677 832 := by
  refine ⟨839, by norm_num, by decide, ?_⟩
  rw [A033677_832]
  decide
private theorem A033677_833 : OMA.S_oeis_a090680.A033677 833 = 49 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 833 ∧ 833 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 49 ∈ s)
  · have hne : s.Nonempty := ⟨49, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 833 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 833 → (t ∣ 833 ∧ 833 ≤ t * t) → 49 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_833 :
    ∃ p : ℕ, p.Prime ∧ 833 < p ∧ p < 833 + OMA.S_oeis_a090680.A033677 833 := by
  refine ⟨839, by norm_num, by decide, ?_⟩
  rw [A033677_833]
  decide
private theorem A033677_834 : OMA.S_oeis_a090680.A033677 834 = 139 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 834 ∧ 834 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 139 ∈ s)
  · have hne : s.Nonempty := ⟨139, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 834 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 834 → (t ∣ 834 ∧ 834 ≤ t * t) → 139 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_834 :
    ∃ p : ℕ, p.Prime ∧ 834 < p ∧ p < 834 + OMA.S_oeis_a090680.A033677 834 := by
  refine ⟨839, by norm_num, by decide, ?_⟩
  rw [A033677_834]
  decide
private theorem A033677_835 : OMA.S_oeis_a090680.A033677 835 = 167 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 835 ∧ 835 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 167 ∈ s)
  · have hne : s.Nonempty := ⟨167, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 835 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 835 → (t ∣ 835 ∧ 835 ≤ t * t) → 167 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_835 :
    ∃ p : ℕ, p.Prime ∧ 835 < p ∧ p < 835 + OMA.S_oeis_a090680.A033677 835 := by
  refine ⟨839, by norm_num, by decide, ?_⟩
  rw [A033677_835]
  decide
private theorem A033677_836 : OMA.S_oeis_a090680.A033677 836 = 38 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 836 ∧ 836 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 38 ∈ s)
  · have hne : s.Nonempty := ⟨38, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 836 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 836 → (t ∣ 836 ∧ 836 ≤ t * t) → 38 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_836 :
    ∃ p : ℕ, p.Prime ∧ 836 < p ∧ p < 836 + OMA.S_oeis_a090680.A033677 836 := by
  refine ⟨839, by norm_num, by decide, ?_⟩
  rw [A033677_836]
  decide
private theorem A033677_837 : OMA.S_oeis_a090680.A033677 837 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 837 ∧ 837 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 837 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 837 → (t ∣ 837 ∧ 837 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_837 :
    ∃ p : ℕ, p.Prime ∧ 837 < p ∧ p < 837 + OMA.S_oeis_a090680.A033677 837 := by
  refine ⟨839, by norm_num, by decide, ?_⟩
  rw [A033677_837]
  decide
private theorem A033677_838 : OMA.S_oeis_a090680.A033677 838 = 419 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 838 ∧ 838 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 419 ∈ s)
  · have hne : s.Nonempty := ⟨419, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 838 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 838 → (t ∣ 838 ∧ 838 ≤ t * t) → 419 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_838 :
    ∃ p : ℕ, p.Prime ∧ 838 < p ∧ p < 838 + OMA.S_oeis_a090680.A033677 838 := by
  refine ⟨839, by norm_num, by decide, ?_⟩
  rw [A033677_838]
  decide
private theorem A033677_839 : OMA.S_oeis_a090680.A033677 839 = 839 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 839 ∧ 839 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 839 ∈ s)
  · have hne : s.Nonempty := ⟨839, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 839 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 839 → (t ∣ 839 ∧ 839 ≤ t * t) → 839 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_839 :
    ∃ p : ℕ, p.Prime ∧ 839 < p ∧ p < 839 + OMA.S_oeis_a090680.A033677 839 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_839]
  decide
private theorem A033677_840 : OMA.S_oeis_a090680.A033677 840 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 840 ∧ 840 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 840 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 840 → (t ∣ 840 ∧ 840 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_840 :
    ∃ p : ℕ, p.Prime ∧ 840 < p ∧ p < 840 + OMA.S_oeis_a090680.A033677 840 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_840]
  decide
private theorem A033677_841 : OMA.S_oeis_a090680.A033677 841 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 841 ∧ 841 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 841 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 841 → (t ∣ 841 ∧ 841 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_841 :
    ∃ p : ℕ, p.Prime ∧ 841 < p ∧ p < 841 + OMA.S_oeis_a090680.A033677 841 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_841]
  decide
private theorem A033677_842 : OMA.S_oeis_a090680.A033677 842 = 421 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 842 ∧ 842 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 421 ∈ s)
  · have hne : s.Nonempty := ⟨421, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 842 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 842 → (t ∣ 842 ∧ 842 ≤ t * t) → 421 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_842 :
    ∃ p : ℕ, p.Prime ∧ 842 < p ∧ p < 842 + OMA.S_oeis_a090680.A033677 842 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_842]
  decide
private theorem A033677_843 : OMA.S_oeis_a090680.A033677 843 = 281 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 843 ∧ 843 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 281 ∈ s)
  · have hne : s.Nonempty := ⟨281, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 843 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 843 → (t ∣ 843 ∧ 843 ≤ t * t) → 281 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_843 :
    ∃ p : ℕ, p.Prime ∧ 843 < p ∧ p < 843 + OMA.S_oeis_a090680.A033677 843 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_843]
  decide
private theorem A033677_844 : OMA.S_oeis_a090680.A033677 844 = 211 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 844 ∧ 844 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 211 ∈ s)
  · have hne : s.Nonempty := ⟨211, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 844 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 844 → (t ∣ 844 ∧ 844 ≤ t * t) → 211 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_844 :
    ∃ p : ℕ, p.Prime ∧ 844 < p ∧ p < 844 + OMA.S_oeis_a090680.A033677 844 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_844]
  decide
private theorem A033677_845 : OMA.S_oeis_a090680.A033677 845 = 65 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 845 ∧ 845 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 65 ∈ s)
  · have hne : s.Nonempty := ⟨65, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 845 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 845 → (t ∣ 845 ∧ 845 ≤ t * t) → 65 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_845 :
    ∃ p : ℕ, p.Prime ∧ 845 < p ∧ p < 845 + OMA.S_oeis_a090680.A033677 845 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_845]
  decide
private theorem A033677_846 : OMA.S_oeis_a090680.A033677 846 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 846 ∧ 846 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 846 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 846 → (t ∣ 846 ∧ 846 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_846 :
    ∃ p : ℕ, p.Prime ∧ 846 < p ∧ p < 846 + OMA.S_oeis_a090680.A033677 846 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_846]
  decide
private theorem A033677_847 : OMA.S_oeis_a090680.A033677 847 = 77 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 847 ∧ 847 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 77 ∈ s)
  · have hne : s.Nonempty := ⟨77, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 847 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 847 → (t ∣ 847 ∧ 847 ≤ t * t) → 77 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_847 :
    ∃ p : ℕ, p.Prime ∧ 847 < p ∧ p < 847 + OMA.S_oeis_a090680.A033677 847 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_847]
  decide
private theorem A033677_848 : OMA.S_oeis_a090680.A033677 848 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 848 ∧ 848 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 848 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 848 → (t ∣ 848 ∧ 848 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_848 :
    ∃ p : ℕ, p.Prime ∧ 848 < p ∧ p < 848 + OMA.S_oeis_a090680.A033677 848 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_848]
  decide
private theorem A033677_849 : OMA.S_oeis_a090680.A033677 849 = 283 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 849 ∧ 849 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 283 ∈ s)
  · have hne : s.Nonempty := ⟨283, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 849 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 849 → (t ∣ 849 ∧ 849 ≤ t * t) → 283 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_849 :
    ∃ p : ℕ, p.Prime ∧ 849 < p ∧ p < 849 + OMA.S_oeis_a090680.A033677 849 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_849]
  decide
private theorem A033677_850 : OMA.S_oeis_a090680.A033677 850 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 850 ∧ 850 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 850 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 850 → (t ∣ 850 ∧ 850 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_850 :
    ∃ p : ℕ, p.Prime ∧ 850 < p ∧ p < 850 + OMA.S_oeis_a090680.A033677 850 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_850]
  decide

private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850

private theorem of_range (n : ℕ) (hlo : 701 ≤ n) (hN : n ≤ 850) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n hlo (Nat.lt_succ_iff.mp h726)
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751)
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776)
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801)
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826)
  exact block_826_850 n h826 hN

def H1 : Prop := ∀ n : ℕ, 700 < n → n ≤ 850 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

def H2 : Prop := ∀ n : ℕ, 850 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 701 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 850
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
