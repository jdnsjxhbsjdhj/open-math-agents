import OMAReductions.R_oeis_a341822_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a341822_R1_H2_R1.H1 := by
  intro n l _hn hpw hcase
  refine ⟨l, rfl, hpw, ?_⟩
  intro i j k m hij hjk hkm hik _hjm
  rcases hcase with hlen | hmono
  · have h1 : i.val < j.val := hij
    have h2 : j.val < k.val := hjk
    have h3 : k.val < m.val := hkm
    have h4 : m.val < l.length := m.isLt
    omega
  · have hjk_le : (l.get j).1 ≤ (l.get k).1 := hmono j k hjk
    rw [← hik] at hjk_le
    exact not_lt.mpr hjk_le
