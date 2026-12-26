import OMAReductions.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a090680.R1.H2.R1.H2.R1.H2.R1 at n = 700 (cases in [551, 700]). -/

namespace OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem A033677_551 : OMA.S_oeis_a090680.A033677 551 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 551 ∧ 551 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 551 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 551 → (t ∣ 551 ∧ 551 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_551 :
    ∃ p : ℕ, p.Prime ∧ 551 < p ∧ p < 551 + OMA.S_oeis_a090680.A033677 551 := by
  refine ⟨557, by norm_num, by decide, ?_⟩
  rw [A033677_551]
  decide
private theorem A033677_552 : OMA.S_oeis_a090680.A033677 552 = 24 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 552 ∧ 552 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 24 ∈ s)
  · have hne : s.Nonempty := ⟨24, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 552 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 552 → (t ∣ 552 ∧ 552 ≤ t * t) → 24 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_552 :
    ∃ p : ℕ, p.Prime ∧ 552 < p ∧ p < 552 + OMA.S_oeis_a090680.A033677 552 := by
  refine ⟨557, by norm_num, by decide, ?_⟩
  rw [A033677_552]
  decide
private theorem A033677_553 : OMA.S_oeis_a090680.A033677 553 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 553 ∧ 553 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 553 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 553 → (t ∣ 553 ∧ 553 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_553 :
    ∃ p : ℕ, p.Prime ∧ 553 < p ∧ p < 553 + OMA.S_oeis_a090680.A033677 553 := by
  refine ⟨557, by norm_num, by decide, ?_⟩
  rw [A033677_553]
  decide
private theorem A033677_554 : OMA.S_oeis_a090680.A033677 554 = 277 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 554 ∧ 554 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 277 ∈ s)
  · have hne : s.Nonempty := ⟨277, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 554 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 554 → (t ∣ 554 ∧ 554 ≤ t * t) → 277 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_554 :
    ∃ p : ℕ, p.Prime ∧ 554 < p ∧ p < 554 + OMA.S_oeis_a090680.A033677 554 := by
  refine ⟨557, by norm_num, by decide, ?_⟩
  rw [A033677_554]
  decide
private theorem A033677_555 : OMA.S_oeis_a090680.A033677 555 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 555 ∧ 555 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 555 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 555 → (t ∣ 555 ∧ 555 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_555 :
    ∃ p : ℕ, p.Prime ∧ 555 < p ∧ p < 555 + OMA.S_oeis_a090680.A033677 555 := by
  refine ⟨557, by norm_num, by decide, ?_⟩
  rw [A033677_555]
  decide
private theorem A033677_556 : OMA.S_oeis_a090680.A033677 556 = 139 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 556 ∧ 556 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 139 ∈ s)
  · have hne : s.Nonempty := ⟨139, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 556 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 556 → (t ∣ 556 ∧ 556 ≤ t * t) → 139 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_556 :
    ∃ p : ℕ, p.Prime ∧ 556 < p ∧ p < 556 + OMA.S_oeis_a090680.A033677 556 := by
  refine ⟨557, by norm_num, by decide, ?_⟩
  rw [A033677_556]
  decide
private theorem A033677_557 : OMA.S_oeis_a090680.A033677 557 = 557 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 557 ∧ 557 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 557 ∈ s)
  · have hne : s.Nonempty := ⟨557, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 557 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 557 → (t ∣ 557 ∧ 557 ≤ t * t) → 557 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_557 :
    ∃ p : ℕ, p.Prime ∧ 557 < p ∧ p < 557 + OMA.S_oeis_a090680.A033677 557 := by
  refine ⟨563, by norm_num, by decide, ?_⟩
  rw [A033677_557]
  decide
private theorem A033677_558 : OMA.S_oeis_a090680.A033677 558 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 558 ∧ 558 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 558 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 558 → (t ∣ 558 ∧ 558 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_558 :
    ∃ p : ℕ, p.Prime ∧ 558 < p ∧ p < 558 + OMA.S_oeis_a090680.A033677 558 := by
  refine ⟨563, by norm_num, by decide, ?_⟩
  rw [A033677_558]
  decide
private theorem A033677_559 : OMA.S_oeis_a090680.A033677 559 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 559 ∧ 559 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 559 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 559 → (t ∣ 559 ∧ 559 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_559 :
    ∃ p : ℕ, p.Prime ∧ 559 < p ∧ p < 559 + OMA.S_oeis_a090680.A033677 559 := by
  refine ⟨563, by norm_num, by decide, ?_⟩
  rw [A033677_559]
  decide
private theorem A033677_560 : OMA.S_oeis_a090680.A033677 560 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 560 ∧ 560 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 560 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 560 → (t ∣ 560 ∧ 560 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_560 :
    ∃ p : ℕ, p.Prime ∧ 560 < p ∧ p < 560 + OMA.S_oeis_a090680.A033677 560 := by
  refine ⟨563, by norm_num, by decide, ?_⟩
  rw [A033677_560]
  decide
private theorem A033677_561 : OMA.S_oeis_a090680.A033677 561 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 561 ∧ 561 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 561 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 561 → (t ∣ 561 ∧ 561 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_561 :
    ∃ p : ℕ, p.Prime ∧ 561 < p ∧ p < 561 + OMA.S_oeis_a090680.A033677 561 := by
  refine ⟨563, by norm_num, by decide, ?_⟩
  rw [A033677_561]
  decide
private theorem A033677_562 : OMA.S_oeis_a090680.A033677 562 = 281 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 562 ∧ 562 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 281 ∈ s)
  · have hne : s.Nonempty := ⟨281, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 562 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 562 → (t ∣ 562 ∧ 562 ≤ t * t) → 281 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_562 :
    ∃ p : ℕ, p.Prime ∧ 562 < p ∧ p < 562 + OMA.S_oeis_a090680.A033677 562 := by
  refine ⟨563, by norm_num, by decide, ?_⟩
  rw [A033677_562]
  decide
private theorem A033677_563 : OMA.S_oeis_a090680.A033677 563 = 563 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 563 ∧ 563 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 563 ∈ s)
  · have hne : s.Nonempty := ⟨563, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 563 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 563 → (t ∣ 563 ∧ 563 ≤ t * t) → 563 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_563 :
    ∃ p : ℕ, p.Prime ∧ 563 < p ∧ p < 563 + OMA.S_oeis_a090680.A033677 563 := by
  refine ⟨569, by norm_num, by decide, ?_⟩
  rw [A033677_563]
  decide
private theorem A033677_564 : OMA.S_oeis_a090680.A033677 564 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 564 ∧ 564 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 564 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 564 → (t ∣ 564 ∧ 564 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_564 :
    ∃ p : ℕ, p.Prime ∧ 564 < p ∧ p < 564 + OMA.S_oeis_a090680.A033677 564 := by
  refine ⟨569, by norm_num, by decide, ?_⟩
  rw [A033677_564]
  decide
private theorem A033677_565 : OMA.S_oeis_a090680.A033677 565 = 113 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 565 ∧ 565 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 113 ∈ s)
  · have hne : s.Nonempty := ⟨113, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 565 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 565 → (t ∣ 565 ∧ 565 ≤ t * t) → 113 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_565 :
    ∃ p : ℕ, p.Prime ∧ 565 < p ∧ p < 565 + OMA.S_oeis_a090680.A033677 565 := by
  refine ⟨569, by norm_num, by decide, ?_⟩
  rw [A033677_565]
  decide
private theorem A033677_566 : OMA.S_oeis_a090680.A033677 566 = 283 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 566 ∧ 566 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 283 ∈ s)
  · have hne : s.Nonempty := ⟨283, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 566 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 566 → (t ∣ 566 ∧ 566 ≤ t * t) → 283 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_566 :
    ∃ p : ℕ, p.Prime ∧ 566 < p ∧ p < 566 + OMA.S_oeis_a090680.A033677 566 := by
  refine ⟨569, by norm_num, by decide, ?_⟩
  rw [A033677_566]
  decide
private theorem A033677_567 : OMA.S_oeis_a090680.A033677 567 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 567 ∧ 567 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 567 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 567 → (t ∣ 567 ∧ 567 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_567 :
    ∃ p : ℕ, p.Prime ∧ 567 < p ∧ p < 567 + OMA.S_oeis_a090680.A033677 567 := by
  refine ⟨569, by norm_num, by decide, ?_⟩
  rw [A033677_567]
  decide
private theorem A033677_568 : OMA.S_oeis_a090680.A033677 568 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 568 ∧ 568 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 568 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 568 → (t ∣ 568 ∧ 568 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_568 :
    ∃ p : ℕ, p.Prime ∧ 568 < p ∧ p < 568 + OMA.S_oeis_a090680.A033677 568 := by
  refine ⟨569, by norm_num, by decide, ?_⟩
  rw [A033677_568]
  decide
private theorem A033677_569 : OMA.S_oeis_a090680.A033677 569 = 569 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 569 ∧ 569 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 569 ∈ s)
  · have hne : s.Nonempty := ⟨569, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 569 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 569 → (t ∣ 569 ∧ 569 ≤ t * t) → 569 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_569 :
    ∃ p : ℕ, p.Prime ∧ 569 < p ∧ p < 569 + OMA.S_oeis_a090680.A033677 569 := by
  refine ⟨571, by norm_num, by decide, ?_⟩
  rw [A033677_569]
  decide
private theorem A033677_570 : OMA.S_oeis_a090680.A033677 570 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 570 ∧ 570 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 570 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 570 → (t ∣ 570 ∧ 570 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_570 :
    ∃ p : ℕ, p.Prime ∧ 570 < p ∧ p < 570 + OMA.S_oeis_a090680.A033677 570 := by
  refine ⟨571, by norm_num, by decide, ?_⟩
  rw [A033677_570]
  decide
private theorem A033677_571 : OMA.S_oeis_a090680.A033677 571 = 571 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 571 ∧ 571 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 571 ∈ s)
  · have hne : s.Nonempty := ⟨571, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 571 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 571 → (t ∣ 571 ∧ 571 ≤ t * t) → 571 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_571 :
    ∃ p : ℕ, p.Prime ∧ 571 < p ∧ p < 571 + OMA.S_oeis_a090680.A033677 571 := by
  refine ⟨577, by norm_num, by decide, ?_⟩
  rw [A033677_571]
  decide
private theorem A033677_572 : OMA.S_oeis_a090680.A033677 572 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 572 ∧ 572 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 572 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 572 → (t ∣ 572 ∧ 572 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_572 :
    ∃ p : ℕ, p.Prime ∧ 572 < p ∧ p < 572 + OMA.S_oeis_a090680.A033677 572 := by
  refine ⟨577, by norm_num, by decide, ?_⟩
  rw [A033677_572]
  decide
private theorem A033677_573 : OMA.S_oeis_a090680.A033677 573 = 191 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 573 ∧ 573 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 191 ∈ s)
  · have hne : s.Nonempty := ⟨191, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 573 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 573 → (t ∣ 573 ∧ 573 ≤ t * t) → 191 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_573 :
    ∃ p : ℕ, p.Prime ∧ 573 < p ∧ p < 573 + OMA.S_oeis_a090680.A033677 573 := by
  refine ⟨577, by norm_num, by decide, ?_⟩
  rw [A033677_573]
  decide
private theorem A033677_574 : OMA.S_oeis_a090680.A033677 574 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 574 ∧ 574 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 574 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 574 → (t ∣ 574 ∧ 574 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_574 :
    ∃ p : ℕ, p.Prime ∧ 574 < p ∧ p < 574 + OMA.S_oeis_a090680.A033677 574 := by
  refine ⟨577, by norm_num, by decide, ?_⟩
  rw [A033677_574]
  decide
private theorem A033677_575 : OMA.S_oeis_a090680.A033677 575 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 575 ∧ 575 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 575 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 575 → (t ∣ 575 ∧ 575 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_575 :
    ∃ p : ℕ, p.Prime ∧ 575 < p ∧ p < 575 + OMA.S_oeis_a090680.A033677 575 := by
  refine ⟨577, by norm_num, by decide, ?_⟩
  rw [A033677_575]
  decide
private theorem A033677_576 : OMA.S_oeis_a090680.A033677 576 = 24 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 576 ∧ 576 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 24 ∈ s)
  · have hne : s.Nonempty := ⟨24, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 576 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 576 → (t ∣ 576 ∧ 576 ≤ t * t) → 24 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_576 :
    ∃ p : ℕ, p.Prime ∧ 576 < p ∧ p < 576 + OMA.S_oeis_a090680.A033677 576 := by
  refine ⟨577, by norm_num, by decide, ?_⟩
  rw [A033677_576]
  decide
private theorem A033677_577 : OMA.S_oeis_a090680.A033677 577 = 577 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 577 ∧ 577 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 577 ∈ s)
  · have hne : s.Nonempty := ⟨577, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 577 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 577 → (t ∣ 577 ∧ 577 ≤ t * t) → 577 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_577 :
    ∃ p : ℕ, p.Prime ∧ 577 < p ∧ p < 577 + OMA.S_oeis_a090680.A033677 577 := by
  refine ⟨587, by norm_num, by decide, ?_⟩
  rw [A033677_577]
  decide
private theorem A033677_578 : OMA.S_oeis_a090680.A033677 578 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 578 ∧ 578 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 578 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 578 → (t ∣ 578 ∧ 578 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_578 :
    ∃ p : ℕ, p.Prime ∧ 578 < p ∧ p < 578 + OMA.S_oeis_a090680.A033677 578 := by
  refine ⟨587, by norm_num, by decide, ?_⟩
  rw [A033677_578]
  decide
private theorem A033677_579 : OMA.S_oeis_a090680.A033677 579 = 193 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 579 ∧ 579 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 193 ∈ s)
  · have hne : s.Nonempty := ⟨193, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 579 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 579 → (t ∣ 579 ∧ 579 ≤ t * t) → 193 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_579 :
    ∃ p : ℕ, p.Prime ∧ 579 < p ∧ p < 579 + OMA.S_oeis_a090680.A033677 579 := by
  refine ⟨587, by norm_num, by decide, ?_⟩
  rw [A033677_579]
  decide
private theorem A033677_580 : OMA.S_oeis_a090680.A033677 580 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 580 ∧ 580 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 580 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 580 → (t ∣ 580 ∧ 580 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_580 :
    ∃ p : ℕ, p.Prime ∧ 580 < p ∧ p < 580 + OMA.S_oeis_a090680.A033677 580 := by
  refine ⟨587, by norm_num, by decide, ?_⟩
  rw [A033677_580]
  decide
private theorem A033677_581 : OMA.S_oeis_a090680.A033677 581 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 581 ∧ 581 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 581 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 581 → (t ∣ 581 ∧ 581 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_581 :
    ∃ p : ℕ, p.Prime ∧ 581 < p ∧ p < 581 + OMA.S_oeis_a090680.A033677 581 := by
  refine ⟨587, by norm_num, by decide, ?_⟩
  rw [A033677_581]
  decide
private theorem A033677_582 : OMA.S_oeis_a090680.A033677 582 = 97 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 582 ∧ 582 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 97 ∈ s)
  · have hne : s.Nonempty := ⟨97, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 582 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 582 → (t ∣ 582 ∧ 582 ≤ t * t) → 97 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_582 :
    ∃ p : ℕ, p.Prime ∧ 582 < p ∧ p < 582 + OMA.S_oeis_a090680.A033677 582 := by
  refine ⟨587, by norm_num, by decide, ?_⟩
  rw [A033677_582]
  decide
private theorem A033677_583 : OMA.S_oeis_a090680.A033677 583 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 583 ∧ 583 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 583 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 583 → (t ∣ 583 ∧ 583 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_583 :
    ∃ p : ℕ, p.Prime ∧ 583 < p ∧ p < 583 + OMA.S_oeis_a090680.A033677 583 := by
  refine ⟨587, by norm_num, by decide, ?_⟩
  rw [A033677_583]
  decide
private theorem A033677_584 : OMA.S_oeis_a090680.A033677 584 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 584 ∧ 584 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 584 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 584 → (t ∣ 584 ∧ 584 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_584 :
    ∃ p : ℕ, p.Prime ∧ 584 < p ∧ p < 584 + OMA.S_oeis_a090680.A033677 584 := by
  refine ⟨587, by norm_num, by decide, ?_⟩
  rw [A033677_584]
  decide
private theorem A033677_585 : OMA.S_oeis_a090680.A033677 585 = 39 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 585 ∧ 585 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 39 ∈ s)
  · have hne : s.Nonempty := ⟨39, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 585 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 585 → (t ∣ 585 ∧ 585 ≤ t * t) → 39 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_585 :
    ∃ p : ℕ, p.Prime ∧ 585 < p ∧ p < 585 + OMA.S_oeis_a090680.A033677 585 := by
  refine ⟨587, by norm_num, by decide, ?_⟩
  rw [A033677_585]
  decide
private theorem A033677_586 : OMA.S_oeis_a090680.A033677 586 = 293 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 586 ∧ 586 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 293 ∈ s)
  · have hne : s.Nonempty := ⟨293, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 586 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 586 → (t ∣ 586 ∧ 586 ≤ t * t) → 293 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_586 :
    ∃ p : ℕ, p.Prime ∧ 586 < p ∧ p < 586 + OMA.S_oeis_a090680.A033677 586 := by
  refine ⟨587, by norm_num, by decide, ?_⟩
  rw [A033677_586]
  decide
private theorem A033677_587 : OMA.S_oeis_a090680.A033677 587 = 587 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 587 ∧ 587 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 587 ∈ s)
  · have hne : s.Nonempty := ⟨587, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 587 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 587 → (t ∣ 587 ∧ 587 ≤ t * t) → 587 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_587 :
    ∃ p : ℕ, p.Prime ∧ 587 < p ∧ p < 587 + OMA.S_oeis_a090680.A033677 587 := by
  refine ⟨593, by norm_num, by decide, ?_⟩
  rw [A033677_587]
  decide
private theorem A033677_588 : OMA.S_oeis_a090680.A033677 588 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 588 ∧ 588 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 588 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 588 → (t ∣ 588 ∧ 588 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_588 :
    ∃ p : ℕ, p.Prime ∧ 588 < p ∧ p < 588 + OMA.S_oeis_a090680.A033677 588 := by
  refine ⟨593, by norm_num, by decide, ?_⟩
  rw [A033677_588]
  decide
private theorem A033677_589 : OMA.S_oeis_a090680.A033677 589 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 589 ∧ 589 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 589 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 589 → (t ∣ 589 ∧ 589 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_589 :
    ∃ p : ℕ, p.Prime ∧ 589 < p ∧ p < 589 + OMA.S_oeis_a090680.A033677 589 := by
  refine ⟨593, by norm_num, by decide, ?_⟩
  rw [A033677_589]
  decide
private theorem A033677_590 : OMA.S_oeis_a090680.A033677 590 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 590 ∧ 590 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 590 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 590 → (t ∣ 590 ∧ 590 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_590 :
    ∃ p : ℕ, p.Prime ∧ 590 < p ∧ p < 590 + OMA.S_oeis_a090680.A033677 590 := by
  refine ⟨593, by norm_num, by decide, ?_⟩
  rw [A033677_590]
  decide
private theorem A033677_591 : OMA.S_oeis_a090680.A033677 591 = 197 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 591 ∧ 591 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 197 ∈ s)
  · have hne : s.Nonempty := ⟨197, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 591 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 591 → (t ∣ 591 ∧ 591 ≤ t * t) → 197 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_591 :
    ∃ p : ℕ, p.Prime ∧ 591 < p ∧ p < 591 + OMA.S_oeis_a090680.A033677 591 := by
  refine ⟨593, by norm_num, by decide, ?_⟩
  rw [A033677_591]
  decide
private theorem A033677_592 : OMA.S_oeis_a090680.A033677 592 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 592 ∧ 592 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 592 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 592 → (t ∣ 592 ∧ 592 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_592 :
    ∃ p : ℕ, p.Prime ∧ 592 < p ∧ p < 592 + OMA.S_oeis_a090680.A033677 592 := by
  refine ⟨593, by norm_num, by decide, ?_⟩
  rw [A033677_592]
  decide
private theorem A033677_593 : OMA.S_oeis_a090680.A033677 593 = 593 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 593 ∧ 593 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 593 ∈ s)
  · have hne : s.Nonempty := ⟨593, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 593 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 593 → (t ∣ 593 ∧ 593 ≤ t * t) → 593 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_593 :
    ∃ p : ℕ, p.Prime ∧ 593 < p ∧ p < 593 + OMA.S_oeis_a090680.A033677 593 := by
  refine ⟨599, by norm_num, by decide, ?_⟩
  rw [A033677_593]
  decide
private theorem A033677_594 : OMA.S_oeis_a090680.A033677 594 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 594 ∧ 594 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 594 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 594 → (t ∣ 594 ∧ 594 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_594 :
    ∃ p : ℕ, p.Prime ∧ 594 < p ∧ p < 594 + OMA.S_oeis_a090680.A033677 594 := by
  refine ⟨599, by norm_num, by decide, ?_⟩
  rw [A033677_594]
  decide
private theorem A033677_595 : OMA.S_oeis_a090680.A033677 595 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 595 ∧ 595 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 595 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 595 → (t ∣ 595 ∧ 595 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_595 :
    ∃ p : ℕ, p.Prime ∧ 595 < p ∧ p < 595 + OMA.S_oeis_a090680.A033677 595 := by
  refine ⟨599, by norm_num, by decide, ?_⟩
  rw [A033677_595]
  decide
private theorem A033677_596 : OMA.S_oeis_a090680.A033677 596 = 149 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 596 ∧ 596 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 149 ∈ s)
  · have hne : s.Nonempty := ⟨149, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 596 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 596 → (t ∣ 596 ∧ 596 ≤ t * t) → 149 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_596 :
    ∃ p : ℕ, p.Prime ∧ 596 < p ∧ p < 596 + OMA.S_oeis_a090680.A033677 596 := by
  refine ⟨599, by norm_num, by decide, ?_⟩
  rw [A033677_596]
  decide
private theorem A033677_597 : OMA.S_oeis_a090680.A033677 597 = 199 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 597 ∧ 597 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 199 ∈ s)
  · have hne : s.Nonempty := ⟨199, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 597 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 597 → (t ∣ 597 ∧ 597 ≤ t * t) → 199 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_597 :
    ∃ p : ℕ, p.Prime ∧ 597 < p ∧ p < 597 + OMA.S_oeis_a090680.A033677 597 := by
  refine ⟨599, by norm_num, by decide, ?_⟩
  rw [A033677_597]
  decide
private theorem A033677_598 : OMA.S_oeis_a090680.A033677 598 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 598 ∧ 598 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 598 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 598 → (t ∣ 598 ∧ 598 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_598 :
    ∃ p : ℕ, p.Prime ∧ 598 < p ∧ p < 598 + OMA.S_oeis_a090680.A033677 598 := by
  refine ⟨599, by norm_num, by decide, ?_⟩
  rw [A033677_598]
  decide
private theorem A033677_599 : OMA.S_oeis_a090680.A033677 599 = 599 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 599 ∧ 599 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 599 ∈ s)
  · have hne : s.Nonempty := ⟨599, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 599 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 599 → (t ∣ 599 ∧ 599 ≤ t * t) → 599 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_599 :
    ∃ p : ℕ, p.Prime ∧ 599 < p ∧ p < 599 + OMA.S_oeis_a090680.A033677 599 := by
  refine ⟨601, by norm_num, by decide, ?_⟩
  rw [A033677_599]
  decide
private theorem A033677_600 : OMA.S_oeis_a090680.A033677 600 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 600 ∧ 600 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 600 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 600 → (t ∣ 600 ∧ 600 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_600 :
    ∃ p : ℕ, p.Prime ∧ 600 < p ∧ p < 600 + OMA.S_oeis_a090680.A033677 600 := by
  refine ⟨601, by norm_num, by decide, ?_⟩
  rw [A033677_600]
  decide
private theorem A033677_601 : OMA.S_oeis_a090680.A033677 601 = 601 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 601 ∧ 601 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 601 ∈ s)
  · have hne : s.Nonempty := ⟨601, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 601 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 601 → (t ∣ 601 ∧ 601 ≤ t * t) → 601 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_601 :
    ∃ p : ℕ, p.Prime ∧ 601 < p ∧ p < 601 + OMA.S_oeis_a090680.A033677 601 := by
  refine ⟨607, by norm_num, by decide, ?_⟩
  rw [A033677_601]
  decide
private theorem A033677_602 : OMA.S_oeis_a090680.A033677 602 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 602 ∧ 602 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 602 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 602 → (t ∣ 602 ∧ 602 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_602 :
    ∃ p : ℕ, p.Prime ∧ 602 < p ∧ p < 602 + OMA.S_oeis_a090680.A033677 602 := by
  refine ⟨607, by norm_num, by decide, ?_⟩
  rw [A033677_602]
  decide
private theorem A033677_603 : OMA.S_oeis_a090680.A033677 603 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 603 ∧ 603 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 603 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 603 → (t ∣ 603 ∧ 603 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_603 :
    ∃ p : ℕ, p.Prime ∧ 603 < p ∧ p < 603 + OMA.S_oeis_a090680.A033677 603 := by
  refine ⟨607, by norm_num, by decide, ?_⟩
  rw [A033677_603]
  decide
private theorem A033677_604 : OMA.S_oeis_a090680.A033677 604 = 151 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 604 ∧ 604 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 151 ∈ s)
  · have hne : s.Nonempty := ⟨151, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 604 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 604 → (t ∣ 604 ∧ 604 ≤ t * t) → 151 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_604 :
    ∃ p : ℕ, p.Prime ∧ 604 < p ∧ p < 604 + OMA.S_oeis_a090680.A033677 604 := by
  refine ⟨607, by norm_num, by decide, ?_⟩
  rw [A033677_604]
  decide
private theorem A033677_605 : OMA.S_oeis_a090680.A033677 605 = 55 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 605 ∧ 605 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 55 ∈ s)
  · have hne : s.Nonempty := ⟨55, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 605 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 605 → (t ∣ 605 ∧ 605 ≤ t * t) → 55 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_605 :
    ∃ p : ℕ, p.Prime ∧ 605 < p ∧ p < 605 + OMA.S_oeis_a090680.A033677 605 := by
  refine ⟨607, by norm_num, by decide, ?_⟩
  rw [A033677_605]
  decide
private theorem A033677_606 : OMA.S_oeis_a090680.A033677 606 = 101 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 606 ∧ 606 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 101 ∈ s)
  · have hne : s.Nonempty := ⟨101, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 606 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 606 → (t ∣ 606 ∧ 606 ≤ t * t) → 101 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_606 :
    ∃ p : ℕ, p.Prime ∧ 606 < p ∧ p < 606 + OMA.S_oeis_a090680.A033677 606 := by
  refine ⟨607, by norm_num, by decide, ?_⟩
  rw [A033677_606]
  decide
private theorem A033677_607 : OMA.S_oeis_a090680.A033677 607 = 607 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 607 ∧ 607 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 607 ∈ s)
  · have hne : s.Nonempty := ⟨607, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 607 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 607 → (t ∣ 607 ∧ 607 ≤ t * t) → 607 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_607 :
    ∃ p : ℕ, p.Prime ∧ 607 < p ∧ p < 607 + OMA.S_oeis_a090680.A033677 607 := by
  refine ⟨613, by norm_num, by decide, ?_⟩
  rw [A033677_607]
  decide
private theorem A033677_608 : OMA.S_oeis_a090680.A033677 608 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 608 ∧ 608 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 608 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 608 → (t ∣ 608 ∧ 608 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_608 :
    ∃ p : ℕ, p.Prime ∧ 608 < p ∧ p < 608 + OMA.S_oeis_a090680.A033677 608 := by
  refine ⟨613, by norm_num, by decide, ?_⟩
  rw [A033677_608]
  decide
private theorem A033677_609 : OMA.S_oeis_a090680.A033677 609 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 609 ∧ 609 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 609 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 609 → (t ∣ 609 ∧ 609 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_609 :
    ∃ p : ℕ, p.Prime ∧ 609 < p ∧ p < 609 + OMA.S_oeis_a090680.A033677 609 := by
  refine ⟨613, by norm_num, by decide, ?_⟩
  rw [A033677_609]
  decide
private theorem A033677_610 : OMA.S_oeis_a090680.A033677 610 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 610 ∧ 610 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 610 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 610 → (t ∣ 610 ∧ 610 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_610 :
    ∃ p : ℕ, p.Prime ∧ 610 < p ∧ p < 610 + OMA.S_oeis_a090680.A033677 610 := by
  refine ⟨613, by norm_num, by decide, ?_⟩
  rw [A033677_610]
  decide
private theorem A033677_611 : OMA.S_oeis_a090680.A033677 611 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 611 ∧ 611 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 611 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 611 → (t ∣ 611 ∧ 611 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_611 :
    ∃ p : ℕ, p.Prime ∧ 611 < p ∧ p < 611 + OMA.S_oeis_a090680.A033677 611 := by
  refine ⟨613, by norm_num, by decide, ?_⟩
  rw [A033677_611]
  decide
private theorem A033677_612 : OMA.S_oeis_a090680.A033677 612 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 612 ∧ 612 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 612 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 612 → (t ∣ 612 ∧ 612 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_612 :
    ∃ p : ℕ, p.Prime ∧ 612 < p ∧ p < 612 + OMA.S_oeis_a090680.A033677 612 := by
  refine ⟨613, by norm_num, by decide, ?_⟩
  rw [A033677_612]
  decide
private theorem A033677_613 : OMA.S_oeis_a090680.A033677 613 = 613 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 613 ∧ 613 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 613 ∈ s)
  · have hne : s.Nonempty := ⟨613, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 613 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 613 → (t ∣ 613 ∧ 613 ≤ t * t) → 613 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_613 :
    ∃ p : ℕ, p.Prime ∧ 613 < p ∧ p < 613 + OMA.S_oeis_a090680.A033677 613 := by
  refine ⟨617, by norm_num, by decide, ?_⟩
  rw [A033677_613]
  decide
private theorem A033677_614 : OMA.S_oeis_a090680.A033677 614 = 307 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 614 ∧ 614 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 307 ∈ s)
  · have hne : s.Nonempty := ⟨307, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 614 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 614 → (t ∣ 614 ∧ 614 ≤ t * t) → 307 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_614 :
    ∃ p : ℕ, p.Prime ∧ 614 < p ∧ p < 614 + OMA.S_oeis_a090680.A033677 614 := by
  refine ⟨617, by norm_num, by decide, ?_⟩
  rw [A033677_614]
  decide
private theorem A033677_615 : OMA.S_oeis_a090680.A033677 615 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 615 ∧ 615 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 615 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 615 → (t ∣ 615 ∧ 615 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_615 :
    ∃ p : ℕ, p.Prime ∧ 615 < p ∧ p < 615 + OMA.S_oeis_a090680.A033677 615 := by
  refine ⟨617, by norm_num, by decide, ?_⟩
  rw [A033677_615]
  decide
private theorem A033677_616 : OMA.S_oeis_a090680.A033677 616 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 616 ∧ 616 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 616 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 616 → (t ∣ 616 ∧ 616 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_616 :
    ∃ p : ℕ, p.Prime ∧ 616 < p ∧ p < 616 + OMA.S_oeis_a090680.A033677 616 := by
  refine ⟨617, by norm_num, by decide, ?_⟩
  rw [A033677_616]
  decide
private theorem A033677_617 : OMA.S_oeis_a090680.A033677 617 = 617 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 617 ∧ 617 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 617 ∈ s)
  · have hne : s.Nonempty := ⟨617, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 617 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 617 → (t ∣ 617 ∧ 617 ≤ t * t) → 617 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_617 :
    ∃ p : ℕ, p.Prime ∧ 617 < p ∧ p < 617 + OMA.S_oeis_a090680.A033677 617 := by
  refine ⟨619, by norm_num, by decide, ?_⟩
  rw [A033677_617]
  decide
private theorem A033677_618 : OMA.S_oeis_a090680.A033677 618 = 103 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 618 ∧ 618 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 103 ∈ s)
  · have hne : s.Nonempty := ⟨103, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 618 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 618 → (t ∣ 618 ∧ 618 ≤ t * t) → 103 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_618 :
    ∃ p : ℕ, p.Prime ∧ 618 < p ∧ p < 618 + OMA.S_oeis_a090680.A033677 618 := by
  refine ⟨619, by norm_num, by decide, ?_⟩
  rw [A033677_618]
  decide
private theorem A033677_619 : OMA.S_oeis_a090680.A033677 619 = 619 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 619 ∧ 619 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 619 ∈ s)
  · have hne : s.Nonempty := ⟨619, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 619 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 619 → (t ∣ 619 ∧ 619 ≤ t * t) → 619 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_619 :
    ∃ p : ℕ, p.Prime ∧ 619 < p ∧ p < 619 + OMA.S_oeis_a090680.A033677 619 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_619]
  decide
private theorem A033677_620 : OMA.S_oeis_a090680.A033677 620 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 620 ∧ 620 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 620 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 620 → (t ∣ 620 ∧ 620 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_620 :
    ∃ p : ℕ, p.Prime ∧ 620 < p ∧ p < 620 + OMA.S_oeis_a090680.A033677 620 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_620]
  decide
private theorem A033677_621 : OMA.S_oeis_a090680.A033677 621 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 621 ∧ 621 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 621 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 621 → (t ∣ 621 ∧ 621 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_621 :
    ∃ p : ℕ, p.Prime ∧ 621 < p ∧ p < 621 + OMA.S_oeis_a090680.A033677 621 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_621]
  decide
private theorem A033677_622 : OMA.S_oeis_a090680.A033677 622 = 311 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 622 ∧ 622 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 311 ∈ s)
  · have hne : s.Nonempty := ⟨311, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 622 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 622 → (t ∣ 622 ∧ 622 ≤ t * t) → 311 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_622 :
    ∃ p : ℕ, p.Prime ∧ 622 < p ∧ p < 622 + OMA.S_oeis_a090680.A033677 622 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_622]
  decide
private theorem A033677_623 : OMA.S_oeis_a090680.A033677 623 = 89 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 623 ∧ 623 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 89 ∈ s)
  · have hne : s.Nonempty := ⟨89, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 623 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 623 → (t ∣ 623 ∧ 623 ≤ t * t) → 89 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_623 :
    ∃ p : ℕ, p.Prime ∧ 623 < p ∧ p < 623 + OMA.S_oeis_a090680.A033677 623 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_623]
  decide
private theorem A033677_624 : OMA.S_oeis_a090680.A033677 624 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 624 ∧ 624 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 624 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 624 → (t ∣ 624 ∧ 624 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_624 :
    ∃ p : ℕ, p.Prime ∧ 624 < p ∧ p < 624 + OMA.S_oeis_a090680.A033677 624 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_624]
  decide
private theorem A033677_625 : OMA.S_oeis_a090680.A033677 625 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 625 ∧ 625 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 625 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 625 → (t ∣ 625 ∧ 625 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_625 :
    ∃ p : ℕ, p.Prime ∧ 625 < p ∧ p < 625 + OMA.S_oeis_a090680.A033677 625 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_625]
  decide
private theorem A033677_626 : OMA.S_oeis_a090680.A033677 626 = 313 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 626 ∧ 626 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 313 ∈ s)
  · have hne : s.Nonempty := ⟨313, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 626 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 626 → (t ∣ 626 ∧ 626 ≤ t * t) → 313 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_626 :
    ∃ p : ℕ, p.Prime ∧ 626 < p ∧ p < 626 + OMA.S_oeis_a090680.A033677 626 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_626]
  decide
private theorem A033677_627 : OMA.S_oeis_a090680.A033677 627 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 627 ∧ 627 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 627 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 627 → (t ∣ 627 ∧ 627 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_627 :
    ∃ p : ℕ, p.Prime ∧ 627 < p ∧ p < 627 + OMA.S_oeis_a090680.A033677 627 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_627]
  decide
private theorem A033677_628 : OMA.S_oeis_a090680.A033677 628 = 157 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 628 ∧ 628 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 157 ∈ s)
  · have hne : s.Nonempty := ⟨157, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 628 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 628 → (t ∣ 628 ∧ 628 ≤ t * t) → 157 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_628 :
    ∃ p : ℕ, p.Prime ∧ 628 < p ∧ p < 628 + OMA.S_oeis_a090680.A033677 628 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_628]
  decide
private theorem A033677_629 : OMA.S_oeis_a090680.A033677 629 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 629 ∧ 629 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 629 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 629 → (t ∣ 629 ∧ 629 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_629 :
    ∃ p : ℕ, p.Prime ∧ 629 < p ∧ p < 629 + OMA.S_oeis_a090680.A033677 629 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_629]
  decide
private theorem A033677_630 : OMA.S_oeis_a090680.A033677 630 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 630 ∧ 630 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 630 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 630 → (t ∣ 630 ∧ 630 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_630 :
    ∃ p : ℕ, p.Prime ∧ 630 < p ∧ p < 630 + OMA.S_oeis_a090680.A033677 630 := by
  refine ⟨631, by norm_num, by decide, ?_⟩
  rw [A033677_630]
  decide
private theorem A033677_631 : OMA.S_oeis_a090680.A033677 631 = 631 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 631 ∧ 631 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 631 ∈ s)
  · have hne : s.Nonempty := ⟨631, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 631 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 631 → (t ∣ 631 ∧ 631 ≤ t * t) → 631 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_631 :
    ∃ p : ℕ, p.Prime ∧ 631 < p ∧ p < 631 + OMA.S_oeis_a090680.A033677 631 := by
  refine ⟨641, by norm_num, by decide, ?_⟩
  rw [A033677_631]
  decide
private theorem A033677_632 : OMA.S_oeis_a090680.A033677 632 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 632 ∧ 632 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 632 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 632 → (t ∣ 632 ∧ 632 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_632 :
    ∃ p : ℕ, p.Prime ∧ 632 < p ∧ p < 632 + OMA.S_oeis_a090680.A033677 632 := by
  refine ⟨641, by norm_num, by decide, ?_⟩
  rw [A033677_632]
  decide
private theorem A033677_633 : OMA.S_oeis_a090680.A033677 633 = 211 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 633 ∧ 633 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 211 ∈ s)
  · have hne : s.Nonempty := ⟨211, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 633 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 633 → (t ∣ 633 ∧ 633 ≤ t * t) → 211 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_633 :
    ∃ p : ℕ, p.Prime ∧ 633 < p ∧ p < 633 + OMA.S_oeis_a090680.A033677 633 := by
  refine ⟨641, by norm_num, by decide, ?_⟩
  rw [A033677_633]
  decide
private theorem A033677_634 : OMA.S_oeis_a090680.A033677 634 = 317 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 634 ∧ 634 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 317 ∈ s)
  · have hne : s.Nonempty := ⟨317, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 634 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 634 → (t ∣ 634 ∧ 634 ≤ t * t) → 317 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_634 :
    ∃ p : ℕ, p.Prime ∧ 634 < p ∧ p < 634 + OMA.S_oeis_a090680.A033677 634 := by
  refine ⟨641, by norm_num, by decide, ?_⟩
  rw [A033677_634]
  decide
private theorem A033677_635 : OMA.S_oeis_a090680.A033677 635 = 127 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 635 ∧ 635 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 127 ∈ s)
  · have hne : s.Nonempty := ⟨127, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 635 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 635 → (t ∣ 635 ∧ 635 ≤ t * t) → 127 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_635 :
    ∃ p : ℕ, p.Prime ∧ 635 < p ∧ p < 635 + OMA.S_oeis_a090680.A033677 635 := by
  refine ⟨641, by norm_num, by decide, ?_⟩
  rw [A033677_635]
  decide
private theorem A033677_636 : OMA.S_oeis_a090680.A033677 636 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 636 ∧ 636 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 636 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 636 → (t ∣ 636 ∧ 636 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_636 :
    ∃ p : ℕ, p.Prime ∧ 636 < p ∧ p < 636 + OMA.S_oeis_a090680.A033677 636 := by
  refine ⟨641, by norm_num, by decide, ?_⟩
  rw [A033677_636]
  decide
private theorem A033677_637 : OMA.S_oeis_a090680.A033677 637 = 49 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 637 ∧ 637 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 49 ∈ s)
  · have hne : s.Nonempty := ⟨49, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 637 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 637 → (t ∣ 637 ∧ 637 ≤ t * t) → 49 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_637 :
    ∃ p : ℕ, p.Prime ∧ 637 < p ∧ p < 637 + OMA.S_oeis_a090680.A033677 637 := by
  refine ⟨641, by norm_num, by decide, ?_⟩
  rw [A033677_637]
  decide
private theorem A033677_638 : OMA.S_oeis_a090680.A033677 638 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 638 ∧ 638 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 638 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 638 → (t ∣ 638 ∧ 638 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_638 :
    ∃ p : ℕ, p.Prime ∧ 638 < p ∧ p < 638 + OMA.S_oeis_a090680.A033677 638 := by
  refine ⟨641, by norm_num, by decide, ?_⟩
  rw [A033677_638]
  decide
private theorem A033677_639 : OMA.S_oeis_a090680.A033677 639 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 639 ∧ 639 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 639 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 639 → (t ∣ 639 ∧ 639 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_639 :
    ∃ p : ℕ, p.Prime ∧ 639 < p ∧ p < 639 + OMA.S_oeis_a090680.A033677 639 := by
  refine ⟨641, by norm_num, by decide, ?_⟩
  rw [A033677_639]
  decide
private theorem A033677_640 : OMA.S_oeis_a090680.A033677 640 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 640 ∧ 640 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 640 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 640 → (t ∣ 640 ∧ 640 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_640 :
    ∃ p : ℕ, p.Prime ∧ 640 < p ∧ p < 640 + OMA.S_oeis_a090680.A033677 640 := by
  refine ⟨641, by norm_num, by decide, ?_⟩
  rw [A033677_640]
  decide
private theorem A033677_641 : OMA.S_oeis_a090680.A033677 641 = 641 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 641 ∧ 641 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 641 ∈ s)
  · have hne : s.Nonempty := ⟨641, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 641 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 641 → (t ∣ 641 ∧ 641 ≤ t * t) → 641 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_641 :
    ∃ p : ℕ, p.Prime ∧ 641 < p ∧ p < 641 + OMA.S_oeis_a090680.A033677 641 := by
  refine ⟨643, by norm_num, by decide, ?_⟩
  rw [A033677_641]
  decide
private theorem A033677_642 : OMA.S_oeis_a090680.A033677 642 = 107 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 642 ∧ 642 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 107 ∈ s)
  · have hne : s.Nonempty := ⟨107, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 642 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 642 → (t ∣ 642 ∧ 642 ≤ t * t) → 107 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_642 :
    ∃ p : ℕ, p.Prime ∧ 642 < p ∧ p < 642 + OMA.S_oeis_a090680.A033677 642 := by
  refine ⟨643, by norm_num, by decide, ?_⟩
  rw [A033677_642]
  decide
private theorem A033677_643 : OMA.S_oeis_a090680.A033677 643 = 643 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 643 ∧ 643 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 643 ∈ s)
  · have hne : s.Nonempty := ⟨643, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 643 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 643 → (t ∣ 643 ∧ 643 ≤ t * t) → 643 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_643 :
    ∃ p : ℕ, p.Prime ∧ 643 < p ∧ p < 643 + OMA.S_oeis_a090680.A033677 643 := by
  refine ⟨647, by norm_num, by decide, ?_⟩
  rw [A033677_643]
  decide
private theorem A033677_644 : OMA.S_oeis_a090680.A033677 644 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 644 ∧ 644 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 644 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 644 → (t ∣ 644 ∧ 644 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_644 :
    ∃ p : ℕ, p.Prime ∧ 644 < p ∧ p < 644 + OMA.S_oeis_a090680.A033677 644 := by
  refine ⟨647, by norm_num, by decide, ?_⟩
  rw [A033677_644]
  decide
private theorem A033677_645 : OMA.S_oeis_a090680.A033677 645 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 645 ∧ 645 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 645 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 645 → (t ∣ 645 ∧ 645 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_645 :
    ∃ p : ℕ, p.Prime ∧ 645 < p ∧ p < 645 + OMA.S_oeis_a090680.A033677 645 := by
  refine ⟨647, by norm_num, by decide, ?_⟩
  rw [A033677_645]
  decide
private theorem A033677_646 : OMA.S_oeis_a090680.A033677 646 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 646 ∧ 646 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 646 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 646 → (t ∣ 646 ∧ 646 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_646 :
    ∃ p : ℕ, p.Prime ∧ 646 < p ∧ p < 646 + OMA.S_oeis_a090680.A033677 646 := by
  refine ⟨647, by norm_num, by decide, ?_⟩
  rw [A033677_646]
  decide
private theorem A033677_647 : OMA.S_oeis_a090680.A033677 647 = 647 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 647 ∧ 647 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 647 ∈ s)
  · have hne : s.Nonempty := ⟨647, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 647 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 647 → (t ∣ 647 ∧ 647 ≤ t * t) → 647 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_647 :
    ∃ p : ℕ, p.Prime ∧ 647 < p ∧ p < 647 + OMA.S_oeis_a090680.A033677 647 := by
  refine ⟨653, by norm_num, by decide, ?_⟩
  rw [A033677_647]
  decide
private theorem A033677_648 : OMA.S_oeis_a090680.A033677 648 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 648 ∧ 648 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 648 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 648 → (t ∣ 648 ∧ 648 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_648 :
    ∃ p : ℕ, p.Prime ∧ 648 < p ∧ p < 648 + OMA.S_oeis_a090680.A033677 648 := by
  refine ⟨653, by norm_num, by decide, ?_⟩
  rw [A033677_648]
  decide
private theorem A033677_649 : OMA.S_oeis_a090680.A033677 649 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 649 ∧ 649 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 649 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 649 → (t ∣ 649 ∧ 649 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_649 :
    ∃ p : ℕ, p.Prime ∧ 649 < p ∧ p < 649 + OMA.S_oeis_a090680.A033677 649 := by
  refine ⟨653, by norm_num, by decide, ?_⟩
  rw [A033677_649]
  decide
private theorem A033677_650 : OMA.S_oeis_a090680.A033677 650 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 650 ∧ 650 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 650 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 650 → (t ∣ 650 ∧ 650 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_650 :
    ∃ p : ℕ, p.Prime ∧ 650 < p ∧ p < 650 + OMA.S_oeis_a090680.A033677 650 := by
  refine ⟨653, by norm_num, by decide, ?_⟩
  rw [A033677_650]
  decide
private theorem A033677_651 : OMA.S_oeis_a090680.A033677 651 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 651 ∧ 651 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 651 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 651 → (t ∣ 651 ∧ 651 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_651 :
    ∃ p : ℕ, p.Prime ∧ 651 < p ∧ p < 651 + OMA.S_oeis_a090680.A033677 651 := by
  refine ⟨653, by norm_num, by decide, ?_⟩
  rw [A033677_651]
  decide
private theorem A033677_652 : OMA.S_oeis_a090680.A033677 652 = 163 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 652 ∧ 652 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 163 ∈ s)
  · have hne : s.Nonempty := ⟨163, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 652 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 652 → (t ∣ 652 ∧ 652 ≤ t * t) → 163 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_652 :
    ∃ p : ℕ, p.Prime ∧ 652 < p ∧ p < 652 + OMA.S_oeis_a090680.A033677 652 := by
  refine ⟨653, by norm_num, by decide, ?_⟩
  rw [A033677_652]
  decide
private theorem A033677_653 : OMA.S_oeis_a090680.A033677 653 = 653 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 653 ∧ 653 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 653 ∈ s)
  · have hne : s.Nonempty := ⟨653, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 653 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 653 → (t ∣ 653 ∧ 653 ≤ t * t) → 653 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_653 :
    ∃ p : ℕ, p.Prime ∧ 653 < p ∧ p < 653 + OMA.S_oeis_a090680.A033677 653 := by
  refine ⟨659, by norm_num, by decide, ?_⟩
  rw [A033677_653]
  decide
private theorem A033677_654 : OMA.S_oeis_a090680.A033677 654 = 109 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 654 ∧ 654 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 109 ∈ s)
  · have hne : s.Nonempty := ⟨109, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 654 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 654 → (t ∣ 654 ∧ 654 ≤ t * t) → 109 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_654 :
    ∃ p : ℕ, p.Prime ∧ 654 < p ∧ p < 654 + OMA.S_oeis_a090680.A033677 654 := by
  refine ⟨659, by norm_num, by decide, ?_⟩
  rw [A033677_654]
  decide
private theorem A033677_655 : OMA.S_oeis_a090680.A033677 655 = 131 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 655 ∧ 655 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 131 ∈ s)
  · have hne : s.Nonempty := ⟨131, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 655 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 655 → (t ∣ 655 ∧ 655 ≤ t * t) → 131 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_655 :
    ∃ p : ℕ, p.Prime ∧ 655 < p ∧ p < 655 + OMA.S_oeis_a090680.A033677 655 := by
  refine ⟨659, by norm_num, by decide, ?_⟩
  rw [A033677_655]
  decide
private theorem A033677_656 : OMA.S_oeis_a090680.A033677 656 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 656 ∧ 656 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 656 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 656 → (t ∣ 656 ∧ 656 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_656 :
    ∃ p : ℕ, p.Prime ∧ 656 < p ∧ p < 656 + OMA.S_oeis_a090680.A033677 656 := by
  refine ⟨659, by norm_num, by decide, ?_⟩
  rw [A033677_656]
  decide
private theorem A033677_657 : OMA.S_oeis_a090680.A033677 657 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 657 ∧ 657 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 657 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 657 → (t ∣ 657 ∧ 657 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_657 :
    ∃ p : ℕ, p.Prime ∧ 657 < p ∧ p < 657 + OMA.S_oeis_a090680.A033677 657 := by
  refine ⟨659, by norm_num, by decide, ?_⟩
  rw [A033677_657]
  decide
private theorem A033677_658 : OMA.S_oeis_a090680.A033677 658 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 658 ∧ 658 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 658 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 658 → (t ∣ 658 ∧ 658 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_658 :
    ∃ p : ℕ, p.Prime ∧ 658 < p ∧ p < 658 + OMA.S_oeis_a090680.A033677 658 := by
  refine ⟨659, by norm_num, by decide, ?_⟩
  rw [A033677_658]
  decide
private theorem A033677_659 : OMA.S_oeis_a090680.A033677 659 = 659 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 659 ∧ 659 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 659 ∈ s)
  · have hne : s.Nonempty := ⟨659, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 659 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 659 → (t ∣ 659 ∧ 659 ≤ t * t) → 659 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_659 :
    ∃ p : ℕ, p.Prime ∧ 659 < p ∧ p < 659 + OMA.S_oeis_a090680.A033677 659 := by
  refine ⟨661, by norm_num, by decide, ?_⟩
  rw [A033677_659]
  decide
private theorem A033677_660 : OMA.S_oeis_a090680.A033677 660 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 660 ∧ 660 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 660 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 660 → (t ∣ 660 ∧ 660 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_660 :
    ∃ p : ℕ, p.Prime ∧ 660 < p ∧ p < 660 + OMA.S_oeis_a090680.A033677 660 := by
  refine ⟨661, by norm_num, by decide, ?_⟩
  rw [A033677_660]
  decide
private theorem A033677_661 : OMA.S_oeis_a090680.A033677 661 = 661 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 661 ∧ 661 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 661 ∈ s)
  · have hne : s.Nonempty := ⟨661, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 661 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 661 → (t ∣ 661 ∧ 661 ≤ t * t) → 661 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_661 :
    ∃ p : ℕ, p.Prime ∧ 661 < p ∧ p < 661 + OMA.S_oeis_a090680.A033677 661 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_661]
  decide
private theorem A033677_662 : OMA.S_oeis_a090680.A033677 662 = 331 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 662 ∧ 662 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 331 ∈ s)
  · have hne : s.Nonempty := ⟨331, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 662 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 662 → (t ∣ 662 ∧ 662 ≤ t * t) → 331 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_662 :
    ∃ p : ℕ, p.Prime ∧ 662 < p ∧ p < 662 + OMA.S_oeis_a090680.A033677 662 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_662]
  decide
private theorem A033677_663 : OMA.S_oeis_a090680.A033677 663 = 39 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 663 ∧ 663 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 39 ∈ s)
  · have hne : s.Nonempty := ⟨39, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 663 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 663 → (t ∣ 663 ∧ 663 ≤ t * t) → 39 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_663 :
    ∃ p : ℕ, p.Prime ∧ 663 < p ∧ p < 663 + OMA.S_oeis_a090680.A033677 663 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_663]
  decide
private theorem A033677_664 : OMA.S_oeis_a090680.A033677 664 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 664 ∧ 664 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 664 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 664 → (t ∣ 664 ∧ 664 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_664 :
    ∃ p : ℕ, p.Prime ∧ 664 < p ∧ p < 664 + OMA.S_oeis_a090680.A033677 664 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_664]
  decide
private theorem A033677_665 : OMA.S_oeis_a090680.A033677 665 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 665 ∧ 665 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 665 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 665 → (t ∣ 665 ∧ 665 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_665 :
    ∃ p : ℕ, p.Prime ∧ 665 < p ∧ p < 665 + OMA.S_oeis_a090680.A033677 665 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_665]
  decide
private theorem A033677_666 : OMA.S_oeis_a090680.A033677 666 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 666 ∧ 666 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 666 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 666 → (t ∣ 666 ∧ 666 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_666 :
    ∃ p : ℕ, p.Prime ∧ 666 < p ∧ p < 666 + OMA.S_oeis_a090680.A033677 666 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_666]
  decide
private theorem A033677_667 : OMA.S_oeis_a090680.A033677 667 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 667 ∧ 667 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 667 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 667 → (t ∣ 667 ∧ 667 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_667 :
    ∃ p : ℕ, p.Prime ∧ 667 < p ∧ p < 667 + OMA.S_oeis_a090680.A033677 667 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_667]
  decide
private theorem A033677_668 : OMA.S_oeis_a090680.A033677 668 = 167 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 668 ∧ 668 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 167 ∈ s)
  · have hne : s.Nonempty := ⟨167, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 668 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 668 → (t ∣ 668 ∧ 668 ≤ t * t) → 167 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_668 :
    ∃ p : ℕ, p.Prime ∧ 668 < p ∧ p < 668 + OMA.S_oeis_a090680.A033677 668 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_668]
  decide
private theorem A033677_669 : OMA.S_oeis_a090680.A033677 669 = 223 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 669 ∧ 669 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 223 ∈ s)
  · have hne : s.Nonempty := ⟨223, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 669 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 669 → (t ∣ 669 ∧ 669 ≤ t * t) → 223 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_669 :
    ∃ p : ℕ, p.Prime ∧ 669 < p ∧ p < 669 + OMA.S_oeis_a090680.A033677 669 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_669]
  decide
private theorem A033677_670 : OMA.S_oeis_a090680.A033677 670 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 670 ∧ 670 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 670 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 670 → (t ∣ 670 ∧ 670 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_670 :
    ∃ p : ℕ, p.Prime ∧ 670 < p ∧ p < 670 + OMA.S_oeis_a090680.A033677 670 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_670]
  decide
private theorem A033677_671 : OMA.S_oeis_a090680.A033677 671 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 671 ∧ 671 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 671 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 671 → (t ∣ 671 ∧ 671 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_671 :
    ∃ p : ℕ, p.Prime ∧ 671 < p ∧ p < 671 + OMA.S_oeis_a090680.A033677 671 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_671]
  decide
private theorem A033677_672 : OMA.S_oeis_a090680.A033677 672 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 672 ∧ 672 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 672 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 672 → (t ∣ 672 ∧ 672 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_672 :
    ∃ p : ℕ, p.Prime ∧ 672 < p ∧ p < 672 + OMA.S_oeis_a090680.A033677 672 := by
  refine ⟨673, by norm_num, by decide, ?_⟩
  rw [A033677_672]
  decide
private theorem A033677_673 : OMA.S_oeis_a090680.A033677 673 = 673 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 673 ∧ 673 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 673 ∈ s)
  · have hne : s.Nonempty := ⟨673, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 673 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 673 → (t ∣ 673 ∧ 673 ≤ t * t) → 673 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_673 :
    ∃ p : ℕ, p.Prime ∧ 673 < p ∧ p < 673 + OMA.S_oeis_a090680.A033677 673 := by
  refine ⟨677, by norm_num, by decide, ?_⟩
  rw [A033677_673]
  decide
private theorem A033677_674 : OMA.S_oeis_a090680.A033677 674 = 337 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 674 ∧ 674 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 337 ∈ s)
  · have hne : s.Nonempty := ⟨337, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 674 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 674 → (t ∣ 674 ∧ 674 ≤ t * t) → 337 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_674 :
    ∃ p : ℕ, p.Prime ∧ 674 < p ∧ p < 674 + OMA.S_oeis_a090680.A033677 674 := by
  refine ⟨677, by norm_num, by decide, ?_⟩
  rw [A033677_674]
  decide
private theorem A033677_675 : OMA.S_oeis_a090680.A033677 675 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 675 ∧ 675 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 675 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 675 → (t ∣ 675 ∧ 675 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_675 :
    ∃ p : ℕ, p.Prime ∧ 675 < p ∧ p < 675 + OMA.S_oeis_a090680.A033677 675 := by
  refine ⟨677, by norm_num, by decide, ?_⟩
  rw [A033677_675]
  decide
private theorem A033677_676 : OMA.S_oeis_a090680.A033677 676 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 676 ∧ 676 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 676 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 676 → (t ∣ 676 ∧ 676 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_676 :
    ∃ p : ℕ, p.Prime ∧ 676 < p ∧ p < 676 + OMA.S_oeis_a090680.A033677 676 := by
  refine ⟨677, by norm_num, by decide, ?_⟩
  rw [A033677_676]
  decide
private theorem A033677_677 : OMA.S_oeis_a090680.A033677 677 = 677 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 677 ∧ 677 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 677 ∈ s)
  · have hne : s.Nonempty := ⟨677, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 677 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 677 → (t ∣ 677 ∧ 677 ≤ t * t) → 677 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_677 :
    ∃ p : ℕ, p.Prime ∧ 677 < p ∧ p < 677 + OMA.S_oeis_a090680.A033677 677 := by
  refine ⟨683, by norm_num, by decide, ?_⟩
  rw [A033677_677]
  decide
private theorem A033677_678 : OMA.S_oeis_a090680.A033677 678 = 113 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 678 ∧ 678 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 113 ∈ s)
  · have hne : s.Nonempty := ⟨113, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 678 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 678 → (t ∣ 678 ∧ 678 ≤ t * t) → 113 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_678 :
    ∃ p : ℕ, p.Prime ∧ 678 < p ∧ p < 678 + OMA.S_oeis_a090680.A033677 678 := by
  refine ⟨683, by norm_num, by decide, ?_⟩
  rw [A033677_678]
  decide
private theorem A033677_679 : OMA.S_oeis_a090680.A033677 679 = 97 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 679 ∧ 679 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 97 ∈ s)
  · have hne : s.Nonempty := ⟨97, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 679 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 679 → (t ∣ 679 ∧ 679 ≤ t * t) → 97 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_679 :
    ∃ p : ℕ, p.Prime ∧ 679 < p ∧ p < 679 + OMA.S_oeis_a090680.A033677 679 := by
  refine ⟨683, by norm_num, by decide, ?_⟩
  rw [A033677_679]
  decide
private theorem A033677_680 : OMA.S_oeis_a090680.A033677 680 = 34 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 680 ∧ 680 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 34 ∈ s)
  · have hne : s.Nonempty := ⟨34, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 680 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 680 → (t ∣ 680 ∧ 680 ≤ t * t) → 34 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_680 :
    ∃ p : ℕ, p.Prime ∧ 680 < p ∧ p < 680 + OMA.S_oeis_a090680.A033677 680 := by
  refine ⟨683, by norm_num, by decide, ?_⟩
  rw [A033677_680]
  decide
private theorem A033677_681 : OMA.S_oeis_a090680.A033677 681 = 227 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 681 ∧ 681 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 227 ∈ s)
  · have hne : s.Nonempty := ⟨227, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 681 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 681 → (t ∣ 681 ∧ 681 ≤ t * t) → 227 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_681 :
    ∃ p : ℕ, p.Prime ∧ 681 < p ∧ p < 681 + OMA.S_oeis_a090680.A033677 681 := by
  refine ⟨683, by norm_num, by decide, ?_⟩
  rw [A033677_681]
  decide
private theorem A033677_682 : OMA.S_oeis_a090680.A033677 682 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 682 ∧ 682 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 682 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 682 → (t ∣ 682 ∧ 682 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_682 :
    ∃ p : ℕ, p.Prime ∧ 682 < p ∧ p < 682 + OMA.S_oeis_a090680.A033677 682 := by
  refine ⟨683, by norm_num, by decide, ?_⟩
  rw [A033677_682]
  decide
private theorem A033677_683 : OMA.S_oeis_a090680.A033677 683 = 683 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 683 ∧ 683 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 683 ∈ s)
  · have hne : s.Nonempty := ⟨683, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 683 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 683 → (t ∣ 683 ∧ 683 ≤ t * t) → 683 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_683 :
    ∃ p : ℕ, p.Prime ∧ 683 < p ∧ p < 683 + OMA.S_oeis_a090680.A033677 683 := by
  refine ⟨691, by norm_num, by decide, ?_⟩
  rw [A033677_683]
  decide
private theorem A033677_684 : OMA.S_oeis_a090680.A033677 684 = 36 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 684 ∧ 684 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 36 ∈ s)
  · have hne : s.Nonempty := ⟨36, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 684 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 684 → (t ∣ 684 ∧ 684 ≤ t * t) → 36 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_684 :
    ∃ p : ℕ, p.Prime ∧ 684 < p ∧ p < 684 + OMA.S_oeis_a090680.A033677 684 := by
  refine ⟨691, by norm_num, by decide, ?_⟩
  rw [A033677_684]
  decide
private theorem A033677_685 : OMA.S_oeis_a090680.A033677 685 = 137 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 685 ∧ 685 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 137 ∈ s)
  · have hne : s.Nonempty := ⟨137, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 685 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 685 → (t ∣ 685 ∧ 685 ≤ t * t) → 137 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_685 :
    ∃ p : ℕ, p.Prime ∧ 685 < p ∧ p < 685 + OMA.S_oeis_a090680.A033677 685 := by
  refine ⟨691, by norm_num, by decide, ?_⟩
  rw [A033677_685]
  decide
private theorem A033677_686 : OMA.S_oeis_a090680.A033677 686 = 49 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 686 ∧ 686 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 49 ∈ s)
  · have hne : s.Nonempty := ⟨49, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 686 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 686 → (t ∣ 686 ∧ 686 ≤ t * t) → 49 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_686 :
    ∃ p : ℕ, p.Prime ∧ 686 < p ∧ p < 686 + OMA.S_oeis_a090680.A033677 686 := by
  refine ⟨691, by norm_num, by decide, ?_⟩
  rw [A033677_686]
  decide
private theorem A033677_687 : OMA.S_oeis_a090680.A033677 687 = 229 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 687 ∧ 687 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 229 ∈ s)
  · have hne : s.Nonempty := ⟨229, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 687 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 687 → (t ∣ 687 ∧ 687 ≤ t * t) → 229 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_687 :
    ∃ p : ℕ, p.Prime ∧ 687 < p ∧ p < 687 + OMA.S_oeis_a090680.A033677 687 := by
  refine ⟨691, by norm_num, by decide, ?_⟩
  rw [A033677_687]
  decide
private theorem A033677_688 : OMA.S_oeis_a090680.A033677 688 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 688 ∧ 688 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 688 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 688 → (t ∣ 688 ∧ 688 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_688 :
    ∃ p : ℕ, p.Prime ∧ 688 < p ∧ p < 688 + OMA.S_oeis_a090680.A033677 688 := by
  refine ⟨691, by norm_num, by decide, ?_⟩
  rw [A033677_688]
  decide
private theorem A033677_689 : OMA.S_oeis_a090680.A033677 689 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 689 ∧ 689 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 689 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 689 → (t ∣ 689 ∧ 689 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_689 :
    ∃ p : ℕ, p.Prime ∧ 689 < p ∧ p < 689 + OMA.S_oeis_a090680.A033677 689 := by
  refine ⟨691, by norm_num, by decide, ?_⟩
  rw [A033677_689]
  decide
private theorem A033677_690 : OMA.S_oeis_a090680.A033677 690 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 690 ∧ 690 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 690 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 690 → (t ∣ 690 ∧ 690 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_690 :
    ∃ p : ℕ, p.Prime ∧ 690 < p ∧ p < 690 + OMA.S_oeis_a090680.A033677 690 := by
  refine ⟨691, by norm_num, by decide, ?_⟩
  rw [A033677_690]
  decide
private theorem A033677_691 : OMA.S_oeis_a090680.A033677 691 = 691 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 691 ∧ 691 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 691 ∈ s)
  · have hne : s.Nonempty := ⟨691, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 691 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 691 → (t ∣ 691 ∧ 691 ≤ t * t) → 691 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_691 :
    ∃ p : ℕ, p.Prime ∧ 691 < p ∧ p < 691 + OMA.S_oeis_a090680.A033677 691 := by
  refine ⟨701, by norm_num, by decide, ?_⟩
  rw [A033677_691]
  decide
private theorem A033677_692 : OMA.S_oeis_a090680.A033677 692 = 173 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 692 ∧ 692 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 173 ∈ s)
  · have hne : s.Nonempty := ⟨173, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 692 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 692 → (t ∣ 692 ∧ 692 ≤ t * t) → 173 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_692 :
    ∃ p : ℕ, p.Prime ∧ 692 < p ∧ p < 692 + OMA.S_oeis_a090680.A033677 692 := by
  refine ⟨701, by norm_num, by decide, ?_⟩
  rw [A033677_692]
  decide
private theorem A033677_693 : OMA.S_oeis_a090680.A033677 693 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 693 ∧ 693 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 693 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 693 → (t ∣ 693 ∧ 693 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_693 :
    ∃ p : ℕ, p.Prime ∧ 693 < p ∧ p < 693 + OMA.S_oeis_a090680.A033677 693 := by
  refine ⟨701, by norm_num, by decide, ?_⟩
  rw [A033677_693]
  decide
private theorem A033677_694 : OMA.S_oeis_a090680.A033677 694 = 347 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 694 ∧ 694 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 347 ∈ s)
  · have hne : s.Nonempty := ⟨347, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 694 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 694 → (t ∣ 694 ∧ 694 ≤ t * t) → 347 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_694 :
    ∃ p : ℕ, p.Prime ∧ 694 < p ∧ p < 694 + OMA.S_oeis_a090680.A033677 694 := by
  refine ⟨701, by norm_num, by decide, ?_⟩
  rw [A033677_694]
  decide
private theorem A033677_695 : OMA.S_oeis_a090680.A033677 695 = 139 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 695 ∧ 695 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 139 ∈ s)
  · have hne : s.Nonempty := ⟨139, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 695 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 695 → (t ∣ 695 ∧ 695 ≤ t * t) → 139 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_695 :
    ∃ p : ℕ, p.Prime ∧ 695 < p ∧ p < 695 + OMA.S_oeis_a090680.A033677 695 := by
  refine ⟨701, by norm_num, by decide, ?_⟩
  rw [A033677_695]
  decide
private theorem A033677_696 : OMA.S_oeis_a090680.A033677 696 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 696 ∧ 696 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 696 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 696 → (t ∣ 696 ∧ 696 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_696 :
    ∃ p : ℕ, p.Prime ∧ 696 < p ∧ p < 696 + OMA.S_oeis_a090680.A033677 696 := by
  refine ⟨701, by norm_num, by decide, ?_⟩
  rw [A033677_696]
  decide
private theorem A033677_697 : OMA.S_oeis_a090680.A033677 697 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 697 ∧ 697 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 697 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 697 → (t ∣ 697 ∧ 697 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_697 :
    ∃ p : ℕ, p.Prime ∧ 697 < p ∧ p < 697 + OMA.S_oeis_a090680.A033677 697 := by
  refine ⟨701, by norm_num, by decide, ?_⟩
  rw [A033677_697]
  decide
private theorem A033677_698 : OMA.S_oeis_a090680.A033677 698 = 349 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 698 ∧ 698 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 349 ∈ s)
  · have hne : s.Nonempty := ⟨349, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 698 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 698 → (t ∣ 698 ∧ 698 ≤ t * t) → 349 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_698 :
    ∃ p : ℕ, p.Prime ∧ 698 < p ∧ p < 698 + OMA.S_oeis_a090680.A033677 698 := by
  refine ⟨701, by norm_num, by decide, ?_⟩
  rw [A033677_698]
  decide
private theorem A033677_699 : OMA.S_oeis_a090680.A033677 699 = 233 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 699 ∧ 699 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 233 ∈ s)
  · have hne : s.Nonempty := ⟨233, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 699 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 699 → (t ∣ 699 ∧ 699 ≤ t * t) → 233 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_699 :
    ∃ p : ℕ, p.Prime ∧ 699 < p ∧ p < 699 + OMA.S_oeis_a090680.A033677 699 := by
  refine ⟨701, by norm_num, by decide, ?_⟩
  rw [A033677_699]
  decide
private theorem A033677_700 : OMA.S_oeis_a090680.A033677 700 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 700 ∧ 700 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 700 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 700 → (t ∣ 700 ∧ 700 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_700 :
    ∃ p : ℕ, p.Prime ∧ 700 < p ∧ p < 700 + OMA.S_oeis_a090680.A033677 700 := by
  refine ⟨701, by norm_num, by decide, ?_⟩
  rw [A033677_700]
  decide

private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700

private theorem of_range (n : ℕ) (hlo : 551 ≤ n) (hN : n ≤ 700) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n hlo (Nat.lt_succ_iff.mp h576)
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601)
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676)
  exact block_676_700 n h676 hN

def H1 : Prop := ∀ n : ℕ, 550 < n → n ≤ 700 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

def H2 : Prop := ∀ n : ℕ, 700 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 551 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 700
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1_H2_R1
