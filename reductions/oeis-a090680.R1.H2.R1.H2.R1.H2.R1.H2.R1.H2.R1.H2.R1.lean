import OMAReductions.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a090680.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1000 (cases in [851, 1000]). -/

namespace OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem A033677_851 : OMA.S_oeis_a090680.A033677 851 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 851 ∧ 851 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 851 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 851 → (t ∣ 851 ∧ 851 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_851 :
    ∃ p : ℕ, p.Prime ∧ 851 < p ∧ p < 851 + OMA.S_oeis_a090680.A033677 851 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_851]
  decide
private theorem A033677_852 : OMA.S_oeis_a090680.A033677 852 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 852 ∧ 852 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 852 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 852 → (t ∣ 852 ∧ 852 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_852 :
    ∃ p : ℕ, p.Prime ∧ 852 < p ∧ p < 852 + OMA.S_oeis_a090680.A033677 852 := by
  refine ⟨853, by norm_num, by decide, ?_⟩
  rw [A033677_852]
  decide
private theorem A033677_853 : OMA.S_oeis_a090680.A033677 853 = 853 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 853 ∧ 853 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 853 ∈ s)
  · have hne : s.Nonempty := ⟨853, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 853 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 853 → (t ∣ 853 ∧ 853 ≤ t * t) → 853 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_853 :
    ∃ p : ℕ, p.Prime ∧ 853 < p ∧ p < 853 + OMA.S_oeis_a090680.A033677 853 := by
  refine ⟨857, by norm_num, by decide, ?_⟩
  rw [A033677_853]
  decide
private theorem A033677_854 : OMA.S_oeis_a090680.A033677 854 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 854 ∧ 854 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 854 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 854 → (t ∣ 854 ∧ 854 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_854 :
    ∃ p : ℕ, p.Prime ∧ 854 < p ∧ p < 854 + OMA.S_oeis_a090680.A033677 854 := by
  refine ⟨857, by norm_num, by decide, ?_⟩
  rw [A033677_854]
  decide
private theorem A033677_855 : OMA.S_oeis_a090680.A033677 855 = 45 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 855 ∧ 855 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 45 ∈ s)
  · have hne : s.Nonempty := ⟨45, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 855 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 855 → (t ∣ 855 ∧ 855 ≤ t * t) → 45 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_855 :
    ∃ p : ℕ, p.Prime ∧ 855 < p ∧ p < 855 + OMA.S_oeis_a090680.A033677 855 := by
  refine ⟨857, by norm_num, by decide, ?_⟩
  rw [A033677_855]
  decide
private theorem A033677_856 : OMA.S_oeis_a090680.A033677 856 = 107 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 856 ∧ 856 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 107 ∈ s)
  · have hne : s.Nonempty := ⟨107, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 856 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 856 → (t ∣ 856 ∧ 856 ≤ t * t) → 107 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_856 :
    ∃ p : ℕ, p.Prime ∧ 856 < p ∧ p < 856 + OMA.S_oeis_a090680.A033677 856 := by
  refine ⟨857, by norm_num, by decide, ?_⟩
  rw [A033677_856]
  decide
private theorem A033677_857 : OMA.S_oeis_a090680.A033677 857 = 857 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 857 ∧ 857 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 857 ∈ s)
  · have hne : s.Nonempty := ⟨857, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 857 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 857 → (t ∣ 857 ∧ 857 ≤ t * t) → 857 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_857 :
    ∃ p : ℕ, p.Prime ∧ 857 < p ∧ p < 857 + OMA.S_oeis_a090680.A033677 857 := by
  refine ⟨859, by norm_num, by decide, ?_⟩
  rw [A033677_857]
  decide
private theorem A033677_858 : OMA.S_oeis_a090680.A033677 858 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 858 ∧ 858 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 858 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 858 → (t ∣ 858 ∧ 858 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_858 :
    ∃ p : ℕ, p.Prime ∧ 858 < p ∧ p < 858 + OMA.S_oeis_a090680.A033677 858 := by
  refine ⟨859, by norm_num, by decide, ?_⟩
  rw [A033677_858]
  decide
private theorem A033677_859 : OMA.S_oeis_a090680.A033677 859 = 859 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 859 ∧ 859 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 859 ∈ s)
  · have hne : s.Nonempty := ⟨859, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 859 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 859 → (t ∣ 859 ∧ 859 ≤ t * t) → 859 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_859 :
    ∃ p : ℕ, p.Prime ∧ 859 < p ∧ p < 859 + OMA.S_oeis_a090680.A033677 859 := by
  refine ⟨863, by norm_num, by decide, ?_⟩
  rw [A033677_859]
  decide
private theorem A033677_860 : OMA.S_oeis_a090680.A033677 860 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 860 ∧ 860 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 860 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 860 → (t ∣ 860 ∧ 860 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_860 :
    ∃ p : ℕ, p.Prime ∧ 860 < p ∧ p < 860 + OMA.S_oeis_a090680.A033677 860 := by
  refine ⟨863, by norm_num, by decide, ?_⟩
  rw [A033677_860]
  decide
private theorem A033677_861 : OMA.S_oeis_a090680.A033677 861 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 861 ∧ 861 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 861 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 861 → (t ∣ 861 ∧ 861 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_861 :
    ∃ p : ℕ, p.Prime ∧ 861 < p ∧ p < 861 + OMA.S_oeis_a090680.A033677 861 := by
  refine ⟨863, by norm_num, by decide, ?_⟩
  rw [A033677_861]
  decide
private theorem A033677_862 : OMA.S_oeis_a090680.A033677 862 = 431 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 862 ∧ 862 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 431 ∈ s)
  · have hne : s.Nonempty := ⟨431, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 862 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 862 → (t ∣ 862 ∧ 862 ≤ t * t) → 431 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_862 :
    ∃ p : ℕ, p.Prime ∧ 862 < p ∧ p < 862 + OMA.S_oeis_a090680.A033677 862 := by
  refine ⟨863, by norm_num, by decide, ?_⟩
  rw [A033677_862]
  decide
private theorem A033677_863 : OMA.S_oeis_a090680.A033677 863 = 863 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 863 ∧ 863 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 863 ∈ s)
  · have hne : s.Nonempty := ⟨863, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 863 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 863 → (t ∣ 863 ∧ 863 ≤ t * t) → 863 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_863 :
    ∃ p : ℕ, p.Prime ∧ 863 < p ∧ p < 863 + OMA.S_oeis_a090680.A033677 863 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_863]
  decide
private theorem A033677_864 : OMA.S_oeis_a090680.A033677 864 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 864 ∧ 864 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 864 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 864 → (t ∣ 864 ∧ 864 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_864 :
    ∃ p : ℕ, p.Prime ∧ 864 < p ∧ p < 864 + OMA.S_oeis_a090680.A033677 864 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_864]
  decide
private theorem A033677_865 : OMA.S_oeis_a090680.A033677 865 = 173 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 865 ∧ 865 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 173 ∈ s)
  · have hne : s.Nonempty := ⟨173, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 865 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 865 → (t ∣ 865 ∧ 865 ≤ t * t) → 173 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_865 :
    ∃ p : ℕ, p.Prime ∧ 865 < p ∧ p < 865 + OMA.S_oeis_a090680.A033677 865 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_865]
  decide
private theorem A033677_866 : OMA.S_oeis_a090680.A033677 866 = 433 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 866 ∧ 866 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 433 ∈ s)
  · have hne : s.Nonempty := ⟨433, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 866 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 866 → (t ∣ 866 ∧ 866 ≤ t * t) → 433 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_866 :
    ∃ p : ℕ, p.Prime ∧ 866 < p ∧ p < 866 + OMA.S_oeis_a090680.A033677 866 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_866]
  decide
private theorem A033677_867 : OMA.S_oeis_a090680.A033677 867 = 51 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 867 ∧ 867 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 51 ∈ s)
  · have hne : s.Nonempty := ⟨51, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 867 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 867 → (t ∣ 867 ∧ 867 ≤ t * t) → 51 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_867 :
    ∃ p : ℕ, p.Prime ∧ 867 < p ∧ p < 867 + OMA.S_oeis_a090680.A033677 867 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_867]
  decide
private theorem A033677_868 : OMA.S_oeis_a090680.A033677 868 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 868 ∧ 868 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 868 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 868 → (t ∣ 868 ∧ 868 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_868 :
    ∃ p : ℕ, p.Prime ∧ 868 < p ∧ p < 868 + OMA.S_oeis_a090680.A033677 868 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_868]
  decide
private theorem A033677_869 : OMA.S_oeis_a090680.A033677 869 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 869 ∧ 869 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 869 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 869 → (t ∣ 869 ∧ 869 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_869 :
    ∃ p : ℕ, p.Prime ∧ 869 < p ∧ p < 869 + OMA.S_oeis_a090680.A033677 869 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_869]
  decide
private theorem A033677_870 : OMA.S_oeis_a090680.A033677 870 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 870 ∧ 870 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 870 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 870 → (t ∣ 870 ∧ 870 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_870 :
    ∃ p : ℕ, p.Prime ∧ 870 < p ∧ p < 870 + OMA.S_oeis_a090680.A033677 870 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_870]
  decide
private theorem A033677_871 : OMA.S_oeis_a090680.A033677 871 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 871 ∧ 871 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 871 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 871 → (t ∣ 871 ∧ 871 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_871 :
    ∃ p : ℕ, p.Prime ∧ 871 < p ∧ p < 871 + OMA.S_oeis_a090680.A033677 871 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_871]
  decide
private theorem A033677_872 : OMA.S_oeis_a090680.A033677 872 = 109 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 872 ∧ 872 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 109 ∈ s)
  · have hne : s.Nonempty := ⟨109, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 872 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 872 → (t ∣ 872 ∧ 872 ≤ t * t) → 109 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_872 :
    ∃ p : ℕ, p.Prime ∧ 872 < p ∧ p < 872 + OMA.S_oeis_a090680.A033677 872 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_872]
  decide
private theorem A033677_873 : OMA.S_oeis_a090680.A033677 873 = 97 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 873 ∧ 873 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 97 ∈ s)
  · have hne : s.Nonempty := ⟨97, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 873 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 873 → (t ∣ 873 ∧ 873 ≤ t * t) → 97 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_873 :
    ∃ p : ℕ, p.Prime ∧ 873 < p ∧ p < 873 + OMA.S_oeis_a090680.A033677 873 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_873]
  decide
private theorem A033677_874 : OMA.S_oeis_a090680.A033677 874 = 38 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 874 ∧ 874 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 38 ∈ s)
  · have hne : s.Nonempty := ⟨38, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 874 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 874 → (t ∣ 874 ∧ 874 ≤ t * t) → 38 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_874 :
    ∃ p : ℕ, p.Prime ∧ 874 < p ∧ p < 874 + OMA.S_oeis_a090680.A033677 874 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_874]
  decide
private theorem A033677_875 : OMA.S_oeis_a090680.A033677 875 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 875 ∧ 875 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 875 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 875 → (t ∣ 875 ∧ 875 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_875 :
    ∃ p : ℕ, p.Prime ∧ 875 < p ∧ p < 875 + OMA.S_oeis_a090680.A033677 875 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_875]
  decide
private theorem A033677_876 : OMA.S_oeis_a090680.A033677 876 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 876 ∧ 876 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 876 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 876 → (t ∣ 876 ∧ 876 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_876 :
    ∃ p : ℕ, p.Prime ∧ 876 < p ∧ p < 876 + OMA.S_oeis_a090680.A033677 876 := by
  refine ⟨877, by norm_num, by decide, ?_⟩
  rw [A033677_876]
  decide
private theorem A033677_877 : OMA.S_oeis_a090680.A033677 877 = 877 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 877 ∧ 877 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 877 ∈ s)
  · have hne : s.Nonempty := ⟨877, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 877 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 877 → (t ∣ 877 ∧ 877 ≤ t * t) → 877 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_877 :
    ∃ p : ℕ, p.Prime ∧ 877 < p ∧ p < 877 + OMA.S_oeis_a090680.A033677 877 := by
  refine ⟨881, by norm_num, by decide, ?_⟩
  rw [A033677_877]
  decide
private theorem A033677_878 : OMA.S_oeis_a090680.A033677 878 = 439 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 878 ∧ 878 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 439 ∈ s)
  · have hne : s.Nonempty := ⟨439, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 878 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 878 → (t ∣ 878 ∧ 878 ≤ t * t) → 439 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_878 :
    ∃ p : ℕ, p.Prime ∧ 878 < p ∧ p < 878 + OMA.S_oeis_a090680.A033677 878 := by
  refine ⟨881, by norm_num, by decide, ?_⟩
  rw [A033677_878]
  decide
private theorem A033677_879 : OMA.S_oeis_a090680.A033677 879 = 293 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 879 ∧ 879 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 293 ∈ s)
  · have hne : s.Nonempty := ⟨293, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 879 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 879 → (t ∣ 879 ∧ 879 ≤ t * t) → 293 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_879 :
    ∃ p : ℕ, p.Prime ∧ 879 < p ∧ p < 879 + OMA.S_oeis_a090680.A033677 879 := by
  refine ⟨881, by norm_num, by decide, ?_⟩
  rw [A033677_879]
  decide
private theorem A033677_880 : OMA.S_oeis_a090680.A033677 880 = 40 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 880 ∧ 880 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 40 ∈ s)
  · have hne : s.Nonempty := ⟨40, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 880 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 880 → (t ∣ 880 ∧ 880 ≤ t * t) → 40 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_880 :
    ∃ p : ℕ, p.Prime ∧ 880 < p ∧ p < 880 + OMA.S_oeis_a090680.A033677 880 := by
  refine ⟨881, by norm_num, by decide, ?_⟩
  rw [A033677_880]
  decide
private theorem A033677_881 : OMA.S_oeis_a090680.A033677 881 = 881 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 881 ∧ 881 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 881 ∈ s)
  · have hne : s.Nonempty := ⟨881, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 881 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 881 → (t ∣ 881 ∧ 881 ≤ t * t) → 881 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_881 :
    ∃ p : ℕ, p.Prime ∧ 881 < p ∧ p < 881 + OMA.S_oeis_a090680.A033677 881 := by
  refine ⟨883, by norm_num, by decide, ?_⟩
  rw [A033677_881]
  decide
private theorem A033677_882 : OMA.S_oeis_a090680.A033677 882 = 42 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 882 ∧ 882 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 42 ∈ s)
  · have hne : s.Nonempty := ⟨42, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 882 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 882 → (t ∣ 882 ∧ 882 ≤ t * t) → 42 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_882 :
    ∃ p : ℕ, p.Prime ∧ 882 < p ∧ p < 882 + OMA.S_oeis_a090680.A033677 882 := by
  refine ⟨883, by norm_num, by decide, ?_⟩
  rw [A033677_882]
  decide
private theorem A033677_883 : OMA.S_oeis_a090680.A033677 883 = 883 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 883 ∧ 883 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 883 ∈ s)
  · have hne : s.Nonempty := ⟨883, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 883 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 883 → (t ∣ 883 ∧ 883 ≤ t * t) → 883 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_883 :
    ∃ p : ℕ, p.Prime ∧ 883 < p ∧ p < 883 + OMA.S_oeis_a090680.A033677 883 := by
  refine ⟨887, by norm_num, by decide, ?_⟩
  rw [A033677_883]
  decide
private theorem A033677_884 : OMA.S_oeis_a090680.A033677 884 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 884 ∧ 884 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 884 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 884 → (t ∣ 884 ∧ 884 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_884 :
    ∃ p : ℕ, p.Prime ∧ 884 < p ∧ p < 884 + OMA.S_oeis_a090680.A033677 884 := by
  refine ⟨887, by norm_num, by decide, ?_⟩
  rw [A033677_884]
  decide
private theorem A033677_885 : OMA.S_oeis_a090680.A033677 885 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 885 ∧ 885 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 885 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 885 → (t ∣ 885 ∧ 885 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_885 :
    ∃ p : ℕ, p.Prime ∧ 885 < p ∧ p < 885 + OMA.S_oeis_a090680.A033677 885 := by
  refine ⟨887, by norm_num, by decide, ?_⟩
  rw [A033677_885]
  decide
private theorem A033677_886 : OMA.S_oeis_a090680.A033677 886 = 443 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 886 ∧ 886 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 443 ∈ s)
  · have hne : s.Nonempty := ⟨443, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 886 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 886 → (t ∣ 886 ∧ 886 ≤ t * t) → 443 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_886 :
    ∃ p : ℕ, p.Prime ∧ 886 < p ∧ p < 886 + OMA.S_oeis_a090680.A033677 886 := by
  refine ⟨887, by norm_num, by decide, ?_⟩
  rw [A033677_886]
  decide
private theorem A033677_887 : OMA.S_oeis_a090680.A033677 887 = 887 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 887 ∧ 887 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 887 ∈ s)
  · have hne : s.Nonempty := ⟨887, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 887 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 887 → (t ∣ 887 ∧ 887 ≤ t * t) → 887 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_887 :
    ∃ p : ℕ, p.Prime ∧ 887 < p ∧ p < 887 + OMA.S_oeis_a090680.A033677 887 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_887]
  decide
private theorem A033677_888 : OMA.S_oeis_a090680.A033677 888 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 888 ∧ 888 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 888 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 888 → (t ∣ 888 ∧ 888 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_888 :
    ∃ p : ℕ, p.Prime ∧ 888 < p ∧ p < 888 + OMA.S_oeis_a090680.A033677 888 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_888]
  decide
private theorem A033677_889 : OMA.S_oeis_a090680.A033677 889 = 127 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 889 ∧ 889 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 127 ∈ s)
  · have hne : s.Nonempty := ⟨127, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 889 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 889 → (t ∣ 889 ∧ 889 ≤ t * t) → 127 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_889 :
    ∃ p : ℕ, p.Prime ∧ 889 < p ∧ p < 889 + OMA.S_oeis_a090680.A033677 889 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_889]
  decide
private theorem A033677_890 : OMA.S_oeis_a090680.A033677 890 = 89 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 890 ∧ 890 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 89 ∈ s)
  · have hne : s.Nonempty := ⟨89, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 890 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 890 → (t ∣ 890 ∧ 890 ≤ t * t) → 89 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_890 :
    ∃ p : ℕ, p.Prime ∧ 890 < p ∧ p < 890 + OMA.S_oeis_a090680.A033677 890 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_890]
  decide
private theorem A033677_891 : OMA.S_oeis_a090680.A033677 891 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 891 ∧ 891 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 891 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 891 → (t ∣ 891 ∧ 891 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_891 :
    ∃ p : ℕ, p.Prime ∧ 891 < p ∧ p < 891 + OMA.S_oeis_a090680.A033677 891 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_891]
  decide
private theorem A033677_892 : OMA.S_oeis_a090680.A033677 892 = 223 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 892 ∧ 892 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 223 ∈ s)
  · have hne : s.Nonempty := ⟨223, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 892 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 892 → (t ∣ 892 ∧ 892 ≤ t * t) → 223 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_892 :
    ∃ p : ℕ, p.Prime ∧ 892 < p ∧ p < 892 + OMA.S_oeis_a090680.A033677 892 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_892]
  decide
private theorem A033677_893 : OMA.S_oeis_a090680.A033677 893 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 893 ∧ 893 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 893 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 893 → (t ∣ 893 ∧ 893 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_893 :
    ∃ p : ℕ, p.Prime ∧ 893 < p ∧ p < 893 + OMA.S_oeis_a090680.A033677 893 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_893]
  decide
private theorem A033677_894 : OMA.S_oeis_a090680.A033677 894 = 149 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 894 ∧ 894 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 149 ∈ s)
  · have hne : s.Nonempty := ⟨149, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 894 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 894 → (t ∣ 894 ∧ 894 ≤ t * t) → 149 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_894 :
    ∃ p : ℕ, p.Prime ∧ 894 < p ∧ p < 894 + OMA.S_oeis_a090680.A033677 894 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_894]
  decide
private theorem A033677_895 : OMA.S_oeis_a090680.A033677 895 = 179 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 895 ∧ 895 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 179 ∈ s)
  · have hne : s.Nonempty := ⟨179, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 895 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 895 → (t ∣ 895 ∧ 895 ≤ t * t) → 179 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_895 :
    ∃ p : ℕ, p.Prime ∧ 895 < p ∧ p < 895 + OMA.S_oeis_a090680.A033677 895 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_895]
  decide
private theorem A033677_896 : OMA.S_oeis_a090680.A033677 896 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 896 ∧ 896 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 896 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 896 → (t ∣ 896 ∧ 896 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_896 :
    ∃ p : ℕ, p.Prime ∧ 896 < p ∧ p < 896 + OMA.S_oeis_a090680.A033677 896 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_896]
  decide
private theorem A033677_897 : OMA.S_oeis_a090680.A033677 897 = 39 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 897 ∧ 897 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 39 ∈ s)
  · have hne : s.Nonempty := ⟨39, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 897 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 897 → (t ∣ 897 ∧ 897 ≤ t * t) → 39 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_897 :
    ∃ p : ℕ, p.Prime ∧ 897 < p ∧ p < 897 + OMA.S_oeis_a090680.A033677 897 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_897]
  decide
private theorem A033677_898 : OMA.S_oeis_a090680.A033677 898 = 449 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 898 ∧ 898 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 449 ∈ s)
  · have hne : s.Nonempty := ⟨449, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 898 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 898 → (t ∣ 898 ∧ 898 ≤ t * t) → 449 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_898 :
    ∃ p : ℕ, p.Prime ∧ 898 < p ∧ p < 898 + OMA.S_oeis_a090680.A033677 898 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_898]
  decide
private theorem A033677_899 : OMA.S_oeis_a090680.A033677 899 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 899 ∧ 899 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 899 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 899 → (t ∣ 899 ∧ 899 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_899 :
    ∃ p : ℕ, p.Prime ∧ 899 < p ∧ p < 899 + OMA.S_oeis_a090680.A033677 899 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_899]
  decide
private theorem A033677_900 : OMA.S_oeis_a090680.A033677 900 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 900 ∧ 900 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 900 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 900 → (t ∣ 900 ∧ 900 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_900 :
    ∃ p : ℕ, p.Prime ∧ 900 < p ∧ p < 900 + OMA.S_oeis_a090680.A033677 900 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_900]
  decide
private theorem A033677_901 : OMA.S_oeis_a090680.A033677 901 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 901 ∧ 901 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 901 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 901 → (t ∣ 901 ∧ 901 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_901 :
    ∃ p : ℕ, p.Prime ∧ 901 < p ∧ p < 901 + OMA.S_oeis_a090680.A033677 901 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_901]
  decide
private theorem A033677_902 : OMA.S_oeis_a090680.A033677 902 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 902 ∧ 902 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 902 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 902 → (t ∣ 902 ∧ 902 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_902 :
    ∃ p : ℕ, p.Prime ∧ 902 < p ∧ p < 902 + OMA.S_oeis_a090680.A033677 902 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_902]
  decide
private theorem A033677_903 : OMA.S_oeis_a090680.A033677 903 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 903 ∧ 903 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 903 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 903 → (t ∣ 903 ∧ 903 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_903 :
    ∃ p : ℕ, p.Prime ∧ 903 < p ∧ p < 903 + OMA.S_oeis_a090680.A033677 903 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_903]
  decide
private theorem A033677_904 : OMA.S_oeis_a090680.A033677 904 = 113 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 904 ∧ 904 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 113 ∈ s)
  · have hne : s.Nonempty := ⟨113, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 904 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 904 → (t ∣ 904 ∧ 904 ≤ t * t) → 113 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_904 :
    ∃ p : ℕ, p.Prime ∧ 904 < p ∧ p < 904 + OMA.S_oeis_a090680.A033677 904 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_904]
  decide
private theorem A033677_905 : OMA.S_oeis_a090680.A033677 905 = 181 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 905 ∧ 905 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 181 ∈ s)
  · have hne : s.Nonempty := ⟨181, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 905 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 905 → (t ∣ 905 ∧ 905 ≤ t * t) → 181 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_905 :
    ∃ p : ℕ, p.Prime ∧ 905 < p ∧ p < 905 + OMA.S_oeis_a090680.A033677 905 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_905]
  decide
private theorem A033677_906 : OMA.S_oeis_a090680.A033677 906 = 151 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 906 ∧ 906 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 151 ∈ s)
  · have hne : s.Nonempty := ⟨151, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 906 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 906 → (t ∣ 906 ∧ 906 ≤ t * t) → 151 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_906 :
    ∃ p : ℕ, p.Prime ∧ 906 < p ∧ p < 906 + OMA.S_oeis_a090680.A033677 906 := by
  refine ⟨907, by norm_num, by decide, ?_⟩
  rw [A033677_906]
  decide
private theorem A033677_907 : OMA.S_oeis_a090680.A033677 907 = 907 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 907 ∧ 907 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 907 ∈ s)
  · have hne : s.Nonempty := ⟨907, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 907 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 907 → (t ∣ 907 ∧ 907 ≤ t * t) → 907 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_907 :
    ∃ p : ℕ, p.Prime ∧ 907 < p ∧ p < 907 + OMA.S_oeis_a090680.A033677 907 := by
  refine ⟨911, by norm_num, by decide, ?_⟩
  rw [A033677_907]
  decide
private theorem A033677_908 : OMA.S_oeis_a090680.A033677 908 = 227 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 908 ∧ 908 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 227 ∈ s)
  · have hne : s.Nonempty := ⟨227, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 908 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 908 → (t ∣ 908 ∧ 908 ≤ t * t) → 227 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_908 :
    ∃ p : ℕ, p.Prime ∧ 908 < p ∧ p < 908 + OMA.S_oeis_a090680.A033677 908 := by
  refine ⟨911, by norm_num, by decide, ?_⟩
  rw [A033677_908]
  decide
private theorem A033677_909 : OMA.S_oeis_a090680.A033677 909 = 101 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 909 ∧ 909 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 101 ∈ s)
  · have hne : s.Nonempty := ⟨101, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 909 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 909 → (t ∣ 909 ∧ 909 ≤ t * t) → 101 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_909 :
    ∃ p : ℕ, p.Prime ∧ 909 < p ∧ p < 909 + OMA.S_oeis_a090680.A033677 909 := by
  refine ⟨911, by norm_num, by decide, ?_⟩
  rw [A033677_909]
  decide
private theorem A033677_910 : OMA.S_oeis_a090680.A033677 910 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 910 ∧ 910 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 910 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 910 → (t ∣ 910 ∧ 910 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_910 :
    ∃ p : ℕ, p.Prime ∧ 910 < p ∧ p < 910 + OMA.S_oeis_a090680.A033677 910 := by
  refine ⟨911, by norm_num, by decide, ?_⟩
  rw [A033677_910]
  decide
private theorem A033677_911 : OMA.S_oeis_a090680.A033677 911 = 911 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 911 ∧ 911 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 911 ∈ s)
  · have hne : s.Nonempty := ⟨911, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 911 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 911 → (t ∣ 911 ∧ 911 ≤ t * t) → 911 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_911 :
    ∃ p : ℕ, p.Prime ∧ 911 < p ∧ p < 911 + OMA.S_oeis_a090680.A033677 911 := by
  refine ⟨919, by norm_num, by decide, ?_⟩
  rw [A033677_911]
  decide
private theorem A033677_912 : OMA.S_oeis_a090680.A033677 912 = 38 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 912 ∧ 912 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 38 ∈ s)
  · have hne : s.Nonempty := ⟨38, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 912 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 912 → (t ∣ 912 ∧ 912 ≤ t * t) → 38 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_912 :
    ∃ p : ℕ, p.Prime ∧ 912 < p ∧ p < 912 + OMA.S_oeis_a090680.A033677 912 := by
  refine ⟨919, by norm_num, by decide, ?_⟩
  rw [A033677_912]
  decide
private theorem A033677_913 : OMA.S_oeis_a090680.A033677 913 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 913 ∧ 913 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 913 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 913 → (t ∣ 913 ∧ 913 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_913 :
    ∃ p : ℕ, p.Prime ∧ 913 < p ∧ p < 913 + OMA.S_oeis_a090680.A033677 913 := by
  refine ⟨919, by norm_num, by decide, ?_⟩
  rw [A033677_913]
  decide
private theorem A033677_914 : OMA.S_oeis_a090680.A033677 914 = 457 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 914 ∧ 914 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 457 ∈ s)
  · have hne : s.Nonempty := ⟨457, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 914 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 914 → (t ∣ 914 ∧ 914 ≤ t * t) → 457 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_914 :
    ∃ p : ℕ, p.Prime ∧ 914 < p ∧ p < 914 + OMA.S_oeis_a090680.A033677 914 := by
  refine ⟨919, by norm_num, by decide, ?_⟩
  rw [A033677_914]
  decide
private theorem A033677_915 : OMA.S_oeis_a090680.A033677 915 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 915 ∧ 915 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 915 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 915 → (t ∣ 915 ∧ 915 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_915 :
    ∃ p : ℕ, p.Prime ∧ 915 < p ∧ p < 915 + OMA.S_oeis_a090680.A033677 915 := by
  refine ⟨919, by norm_num, by decide, ?_⟩
  rw [A033677_915]
  decide
private theorem A033677_916 : OMA.S_oeis_a090680.A033677 916 = 229 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 916 ∧ 916 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 229 ∈ s)
  · have hne : s.Nonempty := ⟨229, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 916 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 916 → (t ∣ 916 ∧ 916 ≤ t * t) → 229 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_916 :
    ∃ p : ℕ, p.Prime ∧ 916 < p ∧ p < 916 + OMA.S_oeis_a090680.A033677 916 := by
  refine ⟨919, by norm_num, by decide, ?_⟩
  rw [A033677_916]
  decide
private theorem A033677_917 : OMA.S_oeis_a090680.A033677 917 = 131 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 917 ∧ 917 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 131 ∈ s)
  · have hne : s.Nonempty := ⟨131, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 917 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 917 → (t ∣ 917 ∧ 917 ≤ t * t) → 131 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_917 :
    ∃ p : ℕ, p.Prime ∧ 917 < p ∧ p < 917 + OMA.S_oeis_a090680.A033677 917 := by
  refine ⟨919, by norm_num, by decide, ?_⟩
  rw [A033677_917]
  decide
private theorem A033677_918 : OMA.S_oeis_a090680.A033677 918 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 918 ∧ 918 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 918 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 918 → (t ∣ 918 ∧ 918 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_918 :
    ∃ p : ℕ, p.Prime ∧ 918 < p ∧ p < 918 + OMA.S_oeis_a090680.A033677 918 := by
  refine ⟨919, by norm_num, by decide, ?_⟩
  rw [A033677_918]
  decide
private theorem A033677_919 : OMA.S_oeis_a090680.A033677 919 = 919 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 919 ∧ 919 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 919 ∈ s)
  · have hne : s.Nonempty := ⟨919, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 919 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 919 → (t ∣ 919 ∧ 919 ≤ t * t) → 919 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_919 :
    ∃ p : ℕ, p.Prime ∧ 919 < p ∧ p < 919 + OMA.S_oeis_a090680.A033677 919 := by
  refine ⟨929, by norm_num, by decide, ?_⟩
  rw [A033677_919]
  decide
private theorem A033677_920 : OMA.S_oeis_a090680.A033677 920 = 40 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 920 ∧ 920 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 40 ∈ s)
  · have hne : s.Nonempty := ⟨40, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 920 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 920 → (t ∣ 920 ∧ 920 ≤ t * t) → 40 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_920 :
    ∃ p : ℕ, p.Prime ∧ 920 < p ∧ p < 920 + OMA.S_oeis_a090680.A033677 920 := by
  refine ⟨929, by norm_num, by decide, ?_⟩
  rw [A033677_920]
  decide
private theorem A033677_921 : OMA.S_oeis_a090680.A033677 921 = 307 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 921 ∧ 921 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 307 ∈ s)
  · have hne : s.Nonempty := ⟨307, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 921 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 921 → (t ∣ 921 ∧ 921 ≤ t * t) → 307 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_921 :
    ∃ p : ℕ, p.Prime ∧ 921 < p ∧ p < 921 + OMA.S_oeis_a090680.A033677 921 := by
  refine ⟨929, by norm_num, by decide, ?_⟩
  rw [A033677_921]
  decide
private theorem A033677_922 : OMA.S_oeis_a090680.A033677 922 = 461 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 922 ∧ 922 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 461 ∈ s)
  · have hne : s.Nonempty := ⟨461, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 922 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 922 → (t ∣ 922 ∧ 922 ≤ t * t) → 461 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_922 :
    ∃ p : ℕ, p.Prime ∧ 922 < p ∧ p < 922 + OMA.S_oeis_a090680.A033677 922 := by
  refine ⟨929, by norm_num, by decide, ?_⟩
  rw [A033677_922]
  decide
private theorem A033677_923 : OMA.S_oeis_a090680.A033677 923 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 923 ∧ 923 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 923 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 923 → (t ∣ 923 ∧ 923 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_923 :
    ∃ p : ℕ, p.Prime ∧ 923 < p ∧ p < 923 + OMA.S_oeis_a090680.A033677 923 := by
  refine ⟨929, by norm_num, by decide, ?_⟩
  rw [A033677_923]
  decide
private theorem A033677_924 : OMA.S_oeis_a090680.A033677 924 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 924 ∧ 924 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 924 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 924 → (t ∣ 924 ∧ 924 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_924 :
    ∃ p : ℕ, p.Prime ∧ 924 < p ∧ p < 924 + OMA.S_oeis_a090680.A033677 924 := by
  refine ⟨929, by norm_num, by decide, ?_⟩
  rw [A033677_924]
  decide
private theorem A033677_925 : OMA.S_oeis_a090680.A033677 925 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 925 ∧ 925 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 925 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 925 → (t ∣ 925 ∧ 925 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_925 :
    ∃ p : ℕ, p.Prime ∧ 925 < p ∧ p < 925 + OMA.S_oeis_a090680.A033677 925 := by
  refine ⟨929, by norm_num, by decide, ?_⟩
  rw [A033677_925]
  decide
private theorem A033677_926 : OMA.S_oeis_a090680.A033677 926 = 463 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 926 ∧ 926 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 463 ∈ s)
  · have hne : s.Nonempty := ⟨463, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 926 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 926 → (t ∣ 926 ∧ 926 ≤ t * t) → 463 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_926 :
    ∃ p : ℕ, p.Prime ∧ 926 < p ∧ p < 926 + OMA.S_oeis_a090680.A033677 926 := by
  refine ⟨929, by norm_num, by decide, ?_⟩
  rw [A033677_926]
  decide
private theorem A033677_927 : OMA.S_oeis_a090680.A033677 927 = 103 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 927 ∧ 927 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 103 ∈ s)
  · have hne : s.Nonempty := ⟨103, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 927 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 927 → (t ∣ 927 ∧ 927 ≤ t * t) → 103 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_927 :
    ∃ p : ℕ, p.Prime ∧ 927 < p ∧ p < 927 + OMA.S_oeis_a090680.A033677 927 := by
  refine ⟨929, by norm_num, by decide, ?_⟩
  rw [A033677_927]
  decide
private theorem A033677_928 : OMA.S_oeis_a090680.A033677 928 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 928 ∧ 928 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 928 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 928 → (t ∣ 928 ∧ 928 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_928 :
    ∃ p : ℕ, p.Prime ∧ 928 < p ∧ p < 928 + OMA.S_oeis_a090680.A033677 928 := by
  refine ⟨929, by norm_num, by decide, ?_⟩
  rw [A033677_928]
  decide
private theorem A033677_929 : OMA.S_oeis_a090680.A033677 929 = 929 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 929 ∧ 929 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 929 ∈ s)
  · have hne : s.Nonempty := ⟨929, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 929 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 929 → (t ∣ 929 ∧ 929 ≤ t * t) → 929 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_929 :
    ∃ p : ℕ, p.Prime ∧ 929 < p ∧ p < 929 + OMA.S_oeis_a090680.A033677 929 := by
  refine ⟨937, by norm_num, by decide, ?_⟩
  rw [A033677_929]
  decide
private theorem A033677_930 : OMA.S_oeis_a090680.A033677 930 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 930 ∧ 930 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 930 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 930 → (t ∣ 930 ∧ 930 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_930 :
    ∃ p : ℕ, p.Prime ∧ 930 < p ∧ p < 930 + OMA.S_oeis_a090680.A033677 930 := by
  refine ⟨937, by norm_num, by decide, ?_⟩
  rw [A033677_930]
  decide
private theorem A033677_931 : OMA.S_oeis_a090680.A033677 931 = 49 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 931 ∧ 931 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 49 ∈ s)
  · have hne : s.Nonempty := ⟨49, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 931 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 931 → (t ∣ 931 ∧ 931 ≤ t * t) → 49 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_931 :
    ∃ p : ℕ, p.Prime ∧ 931 < p ∧ p < 931 + OMA.S_oeis_a090680.A033677 931 := by
  refine ⟨937, by norm_num, by decide, ?_⟩
  rw [A033677_931]
  decide
private theorem A033677_932 : OMA.S_oeis_a090680.A033677 932 = 233 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 932 ∧ 932 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 233 ∈ s)
  · have hne : s.Nonempty := ⟨233, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 932 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 932 → (t ∣ 932 ∧ 932 ≤ t * t) → 233 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_932 :
    ∃ p : ℕ, p.Prime ∧ 932 < p ∧ p < 932 + OMA.S_oeis_a090680.A033677 932 := by
  refine ⟨937, by norm_num, by decide, ?_⟩
  rw [A033677_932]
  decide
private theorem A033677_933 : OMA.S_oeis_a090680.A033677 933 = 311 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 933 ∧ 933 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 311 ∈ s)
  · have hne : s.Nonempty := ⟨311, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 933 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 933 → (t ∣ 933 ∧ 933 ≤ t * t) → 311 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_933 :
    ∃ p : ℕ, p.Prime ∧ 933 < p ∧ p < 933 + OMA.S_oeis_a090680.A033677 933 := by
  refine ⟨937, by norm_num, by decide, ?_⟩
  rw [A033677_933]
  decide
private theorem A033677_934 : OMA.S_oeis_a090680.A033677 934 = 467 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 934 ∧ 934 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 467 ∈ s)
  · have hne : s.Nonempty := ⟨467, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 934 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 934 → (t ∣ 934 ∧ 934 ≤ t * t) → 467 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_934 :
    ∃ p : ℕ, p.Prime ∧ 934 < p ∧ p < 934 + OMA.S_oeis_a090680.A033677 934 := by
  refine ⟨937, by norm_num, by decide, ?_⟩
  rw [A033677_934]
  decide
private theorem A033677_935 : OMA.S_oeis_a090680.A033677 935 = 55 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 935 ∧ 935 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 55 ∈ s)
  · have hne : s.Nonempty := ⟨55, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 935 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 935 → (t ∣ 935 ∧ 935 ≤ t * t) → 55 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_935 :
    ∃ p : ℕ, p.Prime ∧ 935 < p ∧ p < 935 + OMA.S_oeis_a090680.A033677 935 := by
  refine ⟨937, by norm_num, by decide, ?_⟩
  rw [A033677_935]
  decide
private theorem A033677_936 : OMA.S_oeis_a090680.A033677 936 = 36 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 936 ∧ 936 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 36 ∈ s)
  · have hne : s.Nonempty := ⟨36, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 936 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 936 → (t ∣ 936 ∧ 936 ≤ t * t) → 36 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_936 :
    ∃ p : ℕ, p.Prime ∧ 936 < p ∧ p < 936 + OMA.S_oeis_a090680.A033677 936 := by
  refine ⟨937, by norm_num, by decide, ?_⟩
  rw [A033677_936]
  decide
private theorem A033677_937 : OMA.S_oeis_a090680.A033677 937 = 937 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 937 ∧ 937 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 937 ∈ s)
  · have hne : s.Nonempty := ⟨937, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 937 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 937 → (t ∣ 937 ∧ 937 ≤ t * t) → 937 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_937 :
    ∃ p : ℕ, p.Prime ∧ 937 < p ∧ p < 937 + OMA.S_oeis_a090680.A033677 937 := by
  refine ⟨941, by norm_num, by decide, ?_⟩
  rw [A033677_937]
  decide
private theorem A033677_938 : OMA.S_oeis_a090680.A033677 938 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 938 ∧ 938 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 938 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 938 → (t ∣ 938 ∧ 938 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_938 :
    ∃ p : ℕ, p.Prime ∧ 938 < p ∧ p < 938 + OMA.S_oeis_a090680.A033677 938 := by
  refine ⟨941, by norm_num, by decide, ?_⟩
  rw [A033677_938]
  decide
private theorem A033677_939 : OMA.S_oeis_a090680.A033677 939 = 313 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 939 ∧ 939 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 313 ∈ s)
  · have hne : s.Nonempty := ⟨313, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 939 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 939 → (t ∣ 939 ∧ 939 ≤ t * t) → 313 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_939 :
    ∃ p : ℕ, p.Prime ∧ 939 < p ∧ p < 939 + OMA.S_oeis_a090680.A033677 939 := by
  refine ⟨941, by norm_num, by decide, ?_⟩
  rw [A033677_939]
  decide
private theorem A033677_940 : OMA.S_oeis_a090680.A033677 940 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 940 ∧ 940 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 940 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 940 → (t ∣ 940 ∧ 940 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_940 :
    ∃ p : ℕ, p.Prime ∧ 940 < p ∧ p < 940 + OMA.S_oeis_a090680.A033677 940 := by
  refine ⟨941, by norm_num, by decide, ?_⟩
  rw [A033677_940]
  decide
private theorem A033677_941 : OMA.S_oeis_a090680.A033677 941 = 941 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 941 ∧ 941 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 941 ∈ s)
  · have hne : s.Nonempty := ⟨941, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 941 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 941 → (t ∣ 941 ∧ 941 ≤ t * t) → 941 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_941 :
    ∃ p : ℕ, p.Prime ∧ 941 < p ∧ p < 941 + OMA.S_oeis_a090680.A033677 941 := by
  refine ⟨947, by norm_num, by decide, ?_⟩
  rw [A033677_941]
  decide
private theorem A033677_942 : OMA.S_oeis_a090680.A033677 942 = 157 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 942 ∧ 942 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 157 ∈ s)
  · have hne : s.Nonempty := ⟨157, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 942 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 942 → (t ∣ 942 ∧ 942 ≤ t * t) → 157 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_942 :
    ∃ p : ℕ, p.Prime ∧ 942 < p ∧ p < 942 + OMA.S_oeis_a090680.A033677 942 := by
  refine ⟨947, by norm_num, by decide, ?_⟩
  rw [A033677_942]
  decide
private theorem A033677_943 : OMA.S_oeis_a090680.A033677 943 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 943 ∧ 943 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 943 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 943 → (t ∣ 943 ∧ 943 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_943 :
    ∃ p : ℕ, p.Prime ∧ 943 < p ∧ p < 943 + OMA.S_oeis_a090680.A033677 943 := by
  refine ⟨947, by norm_num, by decide, ?_⟩
  rw [A033677_943]
  decide
private theorem A033677_944 : OMA.S_oeis_a090680.A033677 944 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 944 ∧ 944 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 944 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 944 → (t ∣ 944 ∧ 944 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_944 :
    ∃ p : ℕ, p.Prime ∧ 944 < p ∧ p < 944 + OMA.S_oeis_a090680.A033677 944 := by
  refine ⟨947, by norm_num, by decide, ?_⟩
  rw [A033677_944]
  decide
private theorem A033677_945 : OMA.S_oeis_a090680.A033677 945 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 945 ∧ 945 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 945 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 945 → (t ∣ 945 ∧ 945 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_945 :
    ∃ p : ℕ, p.Prime ∧ 945 < p ∧ p < 945 + OMA.S_oeis_a090680.A033677 945 := by
  refine ⟨947, by norm_num, by decide, ?_⟩
  rw [A033677_945]
  decide
private theorem A033677_946 : OMA.S_oeis_a090680.A033677 946 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 946 ∧ 946 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 946 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 946 → (t ∣ 946 ∧ 946 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_946 :
    ∃ p : ℕ, p.Prime ∧ 946 < p ∧ p < 946 + OMA.S_oeis_a090680.A033677 946 := by
  refine ⟨947, by norm_num, by decide, ?_⟩
  rw [A033677_946]
  decide
private theorem A033677_947 : OMA.S_oeis_a090680.A033677 947 = 947 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 947 ∧ 947 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 947 ∈ s)
  · have hne : s.Nonempty := ⟨947, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 947 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 947 → (t ∣ 947 ∧ 947 ≤ t * t) → 947 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_947 :
    ∃ p : ℕ, p.Prime ∧ 947 < p ∧ p < 947 + OMA.S_oeis_a090680.A033677 947 := by
  refine ⟨953, by norm_num, by decide, ?_⟩
  rw [A033677_947]
  decide
private theorem A033677_948 : OMA.S_oeis_a090680.A033677 948 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 948 ∧ 948 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 948 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 948 → (t ∣ 948 ∧ 948 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_948 :
    ∃ p : ℕ, p.Prime ∧ 948 < p ∧ p < 948 + OMA.S_oeis_a090680.A033677 948 := by
  refine ⟨953, by norm_num, by decide, ?_⟩
  rw [A033677_948]
  decide
private theorem A033677_949 : OMA.S_oeis_a090680.A033677 949 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 949 ∧ 949 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 949 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 949 → (t ∣ 949 ∧ 949 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_949 :
    ∃ p : ℕ, p.Prime ∧ 949 < p ∧ p < 949 + OMA.S_oeis_a090680.A033677 949 := by
  refine ⟨953, by norm_num, by decide, ?_⟩
  rw [A033677_949]
  decide
private theorem A033677_950 : OMA.S_oeis_a090680.A033677 950 = 38 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 950 ∧ 950 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 38 ∈ s)
  · have hne : s.Nonempty := ⟨38, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 950 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 950 → (t ∣ 950 ∧ 950 ≤ t * t) → 38 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_950 :
    ∃ p : ℕ, p.Prime ∧ 950 < p ∧ p < 950 + OMA.S_oeis_a090680.A033677 950 := by
  refine ⟨953, by norm_num, by decide, ?_⟩
  rw [A033677_950]
  decide
private theorem A033677_951 : OMA.S_oeis_a090680.A033677 951 = 317 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 951 ∧ 951 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 317 ∈ s)
  · have hne : s.Nonempty := ⟨317, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 951 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 951 → (t ∣ 951 ∧ 951 ≤ t * t) → 317 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_951 :
    ∃ p : ℕ, p.Prime ∧ 951 < p ∧ p < 951 + OMA.S_oeis_a090680.A033677 951 := by
  refine ⟨953, by norm_num, by decide, ?_⟩
  rw [A033677_951]
  decide
private theorem A033677_952 : OMA.S_oeis_a090680.A033677 952 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 952 ∧ 952 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 952 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 952 → (t ∣ 952 ∧ 952 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_952 :
    ∃ p : ℕ, p.Prime ∧ 952 < p ∧ p < 952 + OMA.S_oeis_a090680.A033677 952 := by
  refine ⟨953, by norm_num, by decide, ?_⟩
  rw [A033677_952]
  decide
private theorem A033677_953 : OMA.S_oeis_a090680.A033677 953 = 953 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 953 ∧ 953 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 953 ∈ s)
  · have hne : s.Nonempty := ⟨953, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 953 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 953 → (t ∣ 953 ∧ 953 ≤ t * t) → 953 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_953 :
    ∃ p : ℕ, p.Prime ∧ 953 < p ∧ p < 953 + OMA.S_oeis_a090680.A033677 953 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_953]
  decide
private theorem A033677_954 : OMA.S_oeis_a090680.A033677 954 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 954 ∧ 954 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 954 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 954 → (t ∣ 954 ∧ 954 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_954 :
    ∃ p : ℕ, p.Prime ∧ 954 < p ∧ p < 954 + OMA.S_oeis_a090680.A033677 954 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_954]
  decide
private theorem A033677_955 : OMA.S_oeis_a090680.A033677 955 = 191 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 955 ∧ 955 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 191 ∈ s)
  · have hne : s.Nonempty := ⟨191, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 955 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 955 → (t ∣ 955 ∧ 955 ≤ t * t) → 191 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_955 :
    ∃ p : ℕ, p.Prime ∧ 955 < p ∧ p < 955 + OMA.S_oeis_a090680.A033677 955 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_955]
  decide
private theorem A033677_956 : OMA.S_oeis_a090680.A033677 956 = 239 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 956 ∧ 956 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 239 ∈ s)
  · have hne : s.Nonempty := ⟨239, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 956 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 956 → (t ∣ 956 ∧ 956 ≤ t * t) → 239 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_956 :
    ∃ p : ℕ, p.Prime ∧ 956 < p ∧ p < 956 + OMA.S_oeis_a090680.A033677 956 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_956]
  decide
private theorem A033677_957 : OMA.S_oeis_a090680.A033677 957 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 957 ∧ 957 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 957 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 957 → (t ∣ 957 ∧ 957 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_957 :
    ∃ p : ℕ, p.Prime ∧ 957 < p ∧ p < 957 + OMA.S_oeis_a090680.A033677 957 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_957]
  decide
private theorem A033677_958 : OMA.S_oeis_a090680.A033677 958 = 479 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 958 ∧ 958 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 479 ∈ s)
  · have hne : s.Nonempty := ⟨479, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 958 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 958 → (t ∣ 958 ∧ 958 ≤ t * t) → 479 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_958 :
    ∃ p : ℕ, p.Prime ∧ 958 < p ∧ p < 958 + OMA.S_oeis_a090680.A033677 958 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_958]
  decide
private theorem A033677_959 : OMA.S_oeis_a090680.A033677 959 = 137 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 959 ∧ 959 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 137 ∈ s)
  · have hne : s.Nonempty := ⟨137, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 959 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 959 → (t ∣ 959 ∧ 959 ≤ t * t) → 137 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_959 :
    ∃ p : ℕ, p.Prime ∧ 959 < p ∧ p < 959 + OMA.S_oeis_a090680.A033677 959 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_959]
  decide
private theorem A033677_960 : OMA.S_oeis_a090680.A033677 960 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 960 ∧ 960 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 960 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 960 → (t ∣ 960 ∧ 960 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_960 :
    ∃ p : ℕ, p.Prime ∧ 960 < p ∧ p < 960 + OMA.S_oeis_a090680.A033677 960 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_960]
  decide
private theorem A033677_961 : OMA.S_oeis_a090680.A033677 961 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 961 ∧ 961 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 961 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 961 → (t ∣ 961 ∧ 961 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_961 :
    ∃ p : ℕ, p.Prime ∧ 961 < p ∧ p < 961 + OMA.S_oeis_a090680.A033677 961 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_961]
  decide
private theorem A033677_962 : OMA.S_oeis_a090680.A033677 962 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 962 ∧ 962 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 962 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 962 → (t ∣ 962 ∧ 962 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_962 :
    ∃ p : ℕ, p.Prime ∧ 962 < p ∧ p < 962 + OMA.S_oeis_a090680.A033677 962 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_962]
  decide
private theorem A033677_963 : OMA.S_oeis_a090680.A033677 963 = 107 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 963 ∧ 963 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 107 ∈ s)
  · have hne : s.Nonempty := ⟨107, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 963 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 963 → (t ∣ 963 ∧ 963 ≤ t * t) → 107 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_963 :
    ∃ p : ℕ, p.Prime ∧ 963 < p ∧ p < 963 + OMA.S_oeis_a090680.A033677 963 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_963]
  decide
private theorem A033677_964 : OMA.S_oeis_a090680.A033677 964 = 241 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 964 ∧ 964 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 241 ∈ s)
  · have hne : s.Nonempty := ⟨241, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 964 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 964 → (t ∣ 964 ∧ 964 ≤ t * t) → 241 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_964 :
    ∃ p : ℕ, p.Prime ∧ 964 < p ∧ p < 964 + OMA.S_oeis_a090680.A033677 964 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_964]
  decide
private theorem A033677_965 : OMA.S_oeis_a090680.A033677 965 = 193 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 965 ∧ 965 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 193 ∈ s)
  · have hne : s.Nonempty := ⟨193, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 965 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 965 → (t ∣ 965 ∧ 965 ≤ t * t) → 193 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_965 :
    ∃ p : ℕ, p.Prime ∧ 965 < p ∧ p < 965 + OMA.S_oeis_a090680.A033677 965 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_965]
  decide
private theorem A033677_966 : OMA.S_oeis_a090680.A033677 966 = 42 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 966 ∧ 966 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 42 ∈ s)
  · have hne : s.Nonempty := ⟨42, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 966 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 966 → (t ∣ 966 ∧ 966 ≤ t * t) → 42 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_966 :
    ∃ p : ℕ, p.Prime ∧ 966 < p ∧ p < 966 + OMA.S_oeis_a090680.A033677 966 := by
  refine ⟨967, by norm_num, by decide, ?_⟩
  rw [A033677_966]
  decide
private theorem A033677_967 : OMA.S_oeis_a090680.A033677 967 = 967 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 967 ∧ 967 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 967 ∈ s)
  · have hne : s.Nonempty := ⟨967, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 967 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 967 → (t ∣ 967 ∧ 967 ≤ t * t) → 967 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_967 :
    ∃ p : ℕ, p.Prime ∧ 967 < p ∧ p < 967 + OMA.S_oeis_a090680.A033677 967 := by
  refine ⟨971, by norm_num, by decide, ?_⟩
  rw [A033677_967]
  decide
private theorem A033677_968 : OMA.S_oeis_a090680.A033677 968 = 44 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 968 ∧ 968 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 44 ∈ s)
  · have hne : s.Nonempty := ⟨44, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 968 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 968 → (t ∣ 968 ∧ 968 ≤ t * t) → 44 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_968 :
    ∃ p : ℕ, p.Prime ∧ 968 < p ∧ p < 968 + OMA.S_oeis_a090680.A033677 968 := by
  refine ⟨971, by norm_num, by decide, ?_⟩
  rw [A033677_968]
  decide
private theorem A033677_969 : OMA.S_oeis_a090680.A033677 969 = 51 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 969 ∧ 969 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 51 ∈ s)
  · have hne : s.Nonempty := ⟨51, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 969 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 969 → (t ∣ 969 ∧ 969 ≤ t * t) → 51 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_969 :
    ∃ p : ℕ, p.Prime ∧ 969 < p ∧ p < 969 + OMA.S_oeis_a090680.A033677 969 := by
  refine ⟨971, by norm_num, by decide, ?_⟩
  rw [A033677_969]
  decide
private theorem A033677_970 : OMA.S_oeis_a090680.A033677 970 = 97 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 970 ∧ 970 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 97 ∈ s)
  · have hne : s.Nonempty := ⟨97, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 970 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 970 → (t ∣ 970 ∧ 970 ≤ t * t) → 97 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_970 :
    ∃ p : ℕ, p.Prime ∧ 970 < p ∧ p < 970 + OMA.S_oeis_a090680.A033677 970 := by
  refine ⟨971, by norm_num, by decide, ?_⟩
  rw [A033677_970]
  decide
private theorem A033677_971 : OMA.S_oeis_a090680.A033677 971 = 971 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 971 ∧ 971 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 971 ∈ s)
  · have hne : s.Nonempty := ⟨971, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 971 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 971 → (t ∣ 971 ∧ 971 ≤ t * t) → 971 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_971 :
    ∃ p : ℕ, p.Prime ∧ 971 < p ∧ p < 971 + OMA.S_oeis_a090680.A033677 971 := by
  refine ⟨977, by norm_num, by decide, ?_⟩
  rw [A033677_971]
  decide
private theorem A033677_972 : OMA.S_oeis_a090680.A033677 972 = 36 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 972 ∧ 972 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 36 ∈ s)
  · have hne : s.Nonempty := ⟨36, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 972 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 972 → (t ∣ 972 ∧ 972 ≤ t * t) → 36 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_972 :
    ∃ p : ℕ, p.Prime ∧ 972 < p ∧ p < 972 + OMA.S_oeis_a090680.A033677 972 := by
  refine ⟨977, by norm_num, by decide, ?_⟩
  rw [A033677_972]
  decide
private theorem A033677_973 : OMA.S_oeis_a090680.A033677 973 = 139 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 973 ∧ 973 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 139 ∈ s)
  · have hne : s.Nonempty := ⟨139, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 973 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 973 → (t ∣ 973 ∧ 973 ≤ t * t) → 139 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_973 :
    ∃ p : ℕ, p.Prime ∧ 973 < p ∧ p < 973 + OMA.S_oeis_a090680.A033677 973 := by
  refine ⟨977, by norm_num, by decide, ?_⟩
  rw [A033677_973]
  decide
private theorem A033677_974 : OMA.S_oeis_a090680.A033677 974 = 487 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 974 ∧ 974 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 487 ∈ s)
  · have hne : s.Nonempty := ⟨487, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 974 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 974 → (t ∣ 974 ∧ 974 ≤ t * t) → 487 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_974 :
    ∃ p : ℕ, p.Prime ∧ 974 < p ∧ p < 974 + OMA.S_oeis_a090680.A033677 974 := by
  refine ⟨977, by norm_num, by decide, ?_⟩
  rw [A033677_974]
  decide
private theorem A033677_975 : OMA.S_oeis_a090680.A033677 975 = 39 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 975 ∧ 975 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 39 ∈ s)
  · have hne : s.Nonempty := ⟨39, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 975 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 975 → (t ∣ 975 ∧ 975 ≤ t * t) → 39 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_975 :
    ∃ p : ℕ, p.Prime ∧ 975 < p ∧ p < 975 + OMA.S_oeis_a090680.A033677 975 := by
  refine ⟨977, by norm_num, by decide, ?_⟩
  rw [A033677_975]
  decide
private theorem A033677_976 : OMA.S_oeis_a090680.A033677 976 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 976 ∧ 976 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 976 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 976 → (t ∣ 976 ∧ 976 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_976 :
    ∃ p : ℕ, p.Prime ∧ 976 < p ∧ p < 976 + OMA.S_oeis_a090680.A033677 976 := by
  refine ⟨977, by norm_num, by decide, ?_⟩
  rw [A033677_976]
  decide
private theorem A033677_977 : OMA.S_oeis_a090680.A033677 977 = 977 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 977 ∧ 977 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 977 ∈ s)
  · have hne : s.Nonempty := ⟨977, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 977 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 977 → (t ∣ 977 ∧ 977 ≤ t * t) → 977 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_977 :
    ∃ p : ℕ, p.Prime ∧ 977 < p ∧ p < 977 + OMA.S_oeis_a090680.A033677 977 := by
  refine ⟨983, by norm_num, by decide, ?_⟩
  rw [A033677_977]
  decide
private theorem A033677_978 : OMA.S_oeis_a090680.A033677 978 = 163 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 978 ∧ 978 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 163 ∈ s)
  · have hne : s.Nonempty := ⟨163, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 978 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 978 → (t ∣ 978 ∧ 978 ≤ t * t) → 163 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_978 :
    ∃ p : ℕ, p.Prime ∧ 978 < p ∧ p < 978 + OMA.S_oeis_a090680.A033677 978 := by
  refine ⟨983, by norm_num, by decide, ?_⟩
  rw [A033677_978]
  decide
private theorem A033677_979 : OMA.S_oeis_a090680.A033677 979 = 89 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 979 ∧ 979 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 89 ∈ s)
  · have hne : s.Nonempty := ⟨89, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 979 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 979 → (t ∣ 979 ∧ 979 ≤ t * t) → 89 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_979 :
    ∃ p : ℕ, p.Prime ∧ 979 < p ∧ p < 979 + OMA.S_oeis_a090680.A033677 979 := by
  refine ⟨983, by norm_num, by decide, ?_⟩
  rw [A033677_979]
  decide
private theorem A033677_980 : OMA.S_oeis_a090680.A033677 980 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 980 ∧ 980 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 980 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 980 → (t ∣ 980 ∧ 980 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_980 :
    ∃ p : ℕ, p.Prime ∧ 980 < p ∧ p < 980 + OMA.S_oeis_a090680.A033677 980 := by
  refine ⟨983, by norm_num, by decide, ?_⟩
  rw [A033677_980]
  decide
private theorem A033677_981 : OMA.S_oeis_a090680.A033677 981 = 109 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 981 ∧ 981 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 109 ∈ s)
  · have hne : s.Nonempty := ⟨109, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 981 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 981 → (t ∣ 981 ∧ 981 ≤ t * t) → 109 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_981 :
    ∃ p : ℕ, p.Prime ∧ 981 < p ∧ p < 981 + OMA.S_oeis_a090680.A033677 981 := by
  refine ⟨983, by norm_num, by decide, ?_⟩
  rw [A033677_981]
  decide
private theorem A033677_982 : OMA.S_oeis_a090680.A033677 982 = 491 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 982 ∧ 982 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 491 ∈ s)
  · have hne : s.Nonempty := ⟨491, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 982 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 982 → (t ∣ 982 ∧ 982 ≤ t * t) → 491 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_982 :
    ∃ p : ℕ, p.Prime ∧ 982 < p ∧ p < 982 + OMA.S_oeis_a090680.A033677 982 := by
  refine ⟨983, by norm_num, by decide, ?_⟩
  rw [A033677_982]
  decide
private theorem A033677_983 : OMA.S_oeis_a090680.A033677 983 = 983 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 983 ∧ 983 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 983 ∈ s)
  · have hne : s.Nonempty := ⟨983, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 983 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 983 → (t ∣ 983 ∧ 983 ≤ t * t) → 983 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_983 :
    ∃ p : ℕ, p.Prime ∧ 983 < p ∧ p < 983 + OMA.S_oeis_a090680.A033677 983 := by
  refine ⟨991, by norm_num, by decide, ?_⟩
  rw [A033677_983]
  decide
private theorem A033677_984 : OMA.S_oeis_a090680.A033677 984 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 984 ∧ 984 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 984 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 984 → (t ∣ 984 ∧ 984 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_984 :
    ∃ p : ℕ, p.Prime ∧ 984 < p ∧ p < 984 + OMA.S_oeis_a090680.A033677 984 := by
  refine ⟨991, by norm_num, by decide, ?_⟩
  rw [A033677_984]
  decide
private theorem A033677_985 : OMA.S_oeis_a090680.A033677 985 = 197 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 985 ∧ 985 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 197 ∈ s)
  · have hne : s.Nonempty := ⟨197, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 985 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 985 → (t ∣ 985 ∧ 985 ≤ t * t) → 197 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_985 :
    ∃ p : ℕ, p.Prime ∧ 985 < p ∧ p < 985 + OMA.S_oeis_a090680.A033677 985 := by
  refine ⟨991, by norm_num, by decide, ?_⟩
  rw [A033677_985]
  decide
private theorem A033677_986 : OMA.S_oeis_a090680.A033677 986 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 986 ∧ 986 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 986 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 986 → (t ∣ 986 ∧ 986 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_986 :
    ∃ p : ℕ, p.Prime ∧ 986 < p ∧ p < 986 + OMA.S_oeis_a090680.A033677 986 := by
  refine ⟨991, by norm_num, by decide, ?_⟩
  rw [A033677_986]
  decide
private theorem A033677_987 : OMA.S_oeis_a090680.A033677 987 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 987 ∧ 987 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 987 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 987 → (t ∣ 987 ∧ 987 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_987 :
    ∃ p : ℕ, p.Prime ∧ 987 < p ∧ p < 987 + OMA.S_oeis_a090680.A033677 987 := by
  refine ⟨991, by norm_num, by decide, ?_⟩
  rw [A033677_987]
  decide
private theorem A033677_988 : OMA.S_oeis_a090680.A033677 988 = 38 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 988 ∧ 988 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 38 ∈ s)
  · have hne : s.Nonempty := ⟨38, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 988 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 988 → (t ∣ 988 ∧ 988 ≤ t * t) → 38 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_988 :
    ∃ p : ℕ, p.Prime ∧ 988 < p ∧ p < 988 + OMA.S_oeis_a090680.A033677 988 := by
  refine ⟨991, by norm_num, by decide, ?_⟩
  rw [A033677_988]
  decide
private theorem A033677_989 : OMA.S_oeis_a090680.A033677 989 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 989 ∧ 989 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 989 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 989 → (t ∣ 989 ∧ 989 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_989 :
    ∃ p : ℕ, p.Prime ∧ 989 < p ∧ p < 989 + OMA.S_oeis_a090680.A033677 989 := by
  refine ⟨991, by norm_num, by decide, ?_⟩
  rw [A033677_989]
  decide
private theorem A033677_990 : OMA.S_oeis_a090680.A033677 990 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 990 ∧ 990 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 990 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 990 → (t ∣ 990 ∧ 990 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_990 :
    ∃ p : ℕ, p.Prime ∧ 990 < p ∧ p < 990 + OMA.S_oeis_a090680.A033677 990 := by
  refine ⟨991, by norm_num, by decide, ?_⟩
  rw [A033677_990]
  decide
private theorem A033677_991 : OMA.S_oeis_a090680.A033677 991 = 991 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 991 ∧ 991 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 991 ∈ s)
  · have hne : s.Nonempty := ⟨991, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 991 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 991 → (t ∣ 991 ∧ 991 ≤ t * t) → 991 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_991 :
    ∃ p : ℕ, p.Prime ∧ 991 < p ∧ p < 991 + OMA.S_oeis_a090680.A033677 991 := by
  refine ⟨997, by norm_num, by decide, ?_⟩
  rw [A033677_991]
  decide
private theorem A033677_992 : OMA.S_oeis_a090680.A033677 992 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 992 ∧ 992 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 992 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 992 → (t ∣ 992 ∧ 992 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_992 :
    ∃ p : ℕ, p.Prime ∧ 992 < p ∧ p < 992 + OMA.S_oeis_a090680.A033677 992 := by
  refine ⟨997, by norm_num, by decide, ?_⟩
  rw [A033677_992]
  decide
private theorem A033677_993 : OMA.S_oeis_a090680.A033677 993 = 331 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 993 ∧ 993 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 331 ∈ s)
  · have hne : s.Nonempty := ⟨331, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 993 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 993 → (t ∣ 993 ∧ 993 ≤ t * t) → 331 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_993 :
    ∃ p : ℕ, p.Prime ∧ 993 < p ∧ p < 993 + OMA.S_oeis_a090680.A033677 993 := by
  refine ⟨997, by norm_num, by decide, ?_⟩
  rw [A033677_993]
  decide
private theorem A033677_994 : OMA.S_oeis_a090680.A033677 994 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 994 ∧ 994 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 994 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 994 → (t ∣ 994 ∧ 994 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_994 :
    ∃ p : ℕ, p.Prime ∧ 994 < p ∧ p < 994 + OMA.S_oeis_a090680.A033677 994 := by
  refine ⟨997, by norm_num, by decide, ?_⟩
  rw [A033677_994]
  decide
private theorem A033677_995 : OMA.S_oeis_a090680.A033677 995 = 199 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 995 ∧ 995 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 199 ∈ s)
  · have hne : s.Nonempty := ⟨199, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 995 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 995 → (t ∣ 995 ∧ 995 ≤ t * t) → 199 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_995 :
    ∃ p : ℕ, p.Prime ∧ 995 < p ∧ p < 995 + OMA.S_oeis_a090680.A033677 995 := by
  refine ⟨997, by norm_num, by decide, ?_⟩
  rw [A033677_995]
  decide
private theorem A033677_996 : OMA.S_oeis_a090680.A033677 996 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 996 ∧ 996 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 996 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 996 → (t ∣ 996 ∧ 996 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_996 :
    ∃ p : ℕ, p.Prime ∧ 996 < p ∧ p < 996 + OMA.S_oeis_a090680.A033677 996 := by
  refine ⟨997, by norm_num, by decide, ?_⟩
  rw [A033677_996]
  decide
private theorem A033677_997 : OMA.S_oeis_a090680.A033677 997 = 997 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 997 ∧ 997 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 997 ∈ s)
  · have hne : s.Nonempty := ⟨997, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 997 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 997 → (t ∣ 997 ∧ 997 ≤ t * t) → 997 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_997 :
    ∃ p : ℕ, p.Prime ∧ 997 < p ∧ p < 997 + OMA.S_oeis_a090680.A033677 997 := by
  refine ⟨1009, by norm_num, by decide, ?_⟩
  rw [A033677_997]
  decide
private theorem A033677_998 : OMA.S_oeis_a090680.A033677 998 = 499 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 998 ∧ 998 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 499 ∈ s)
  · have hne : s.Nonempty := ⟨499, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 998 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 998 → (t ∣ 998 ∧ 998 ≤ t * t) → 499 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_998 :
    ∃ p : ℕ, p.Prime ∧ 998 < p ∧ p < 998 + OMA.S_oeis_a090680.A033677 998 := by
  refine ⟨1009, by norm_num, by decide, ?_⟩
  rw [A033677_998]
  decide
private theorem A033677_999 : OMA.S_oeis_a090680.A033677 999 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 999 ∧ 999 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 999 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 999 → (t ∣ 999 ∧ 999 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_999 :
    ∃ p : ℕ, p.Prime ∧ 999 < p ∧ p < 999 + OMA.S_oeis_a090680.A033677 999 := by
  refine ⟨1009, by norm_num, by decide, ?_⟩
  rw [A033677_999]
  decide
private theorem A033677_1000 : OMA.S_oeis_a090680.A033677 1000 = 40 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 1000 ∧ 1000 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 40 ∈ s)
  · have hne : s.Nonempty := ⟨40, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 1000 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 1000 → (t ∣ 1000 ∧ 1000 ≤ t * t) → 40 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_1000 :
    ∃ p : ℕ, p.Prime ∧ 1000 < p ∧ p < 1000 + OMA.S_oeis_a090680.A033677 1000 := by
  refine ⟨1009, by norm_num, by decide, ?_⟩
  rw [A033677_1000]
  decide

private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_976
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000

private theorem of_range (n : ℕ) (hlo : 851 ≤ n) (hN : n ≤ 1000) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n hlo (Nat.lt_succ_iff.mp h876)
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901)
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926)
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951)
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976)
  exact block_976_1000 n h976 hN

def H1 : Prop := ∀ n : ℕ, 850 < n → n ≤ 1000 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 851 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
