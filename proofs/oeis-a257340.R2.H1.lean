import OMAReductions.R_oeis_a257340_R2
import Mathlib

open OMA.S_oeis_a257340

private lemma eligible_congr {f g : ℕ → ℕ} {n v : ℕ} (h : ∀ j < n, f j = g j) :
    Eligible f n v ↔ Eligible g n v := by
  simp only [Eligible]
  constructor
  · rintro ⟨hv, hne, hcop⟩
    exact ⟨hv, fun j hj => by rw [← h j hj]; exact hne j hj,
      fun j hj hadj => by rw [← h j hj]; exact hcop j hj hadj⟩
  · rintro ⟨hv, hne, hcop⟩
    exact ⟨hv, fun j hj => by rw [h j hj]; exact hne j hj,
      fun j hj hadj => by rw [h j hj]; exact hcop j hj hadj⟩

private lemma eligible_nonempty (g : ℕ → ℕ) (n : ℕ) (hpos : ∀ j < n, 0 < g j) :
    {v : ℕ | Eligible g n v}.Nonempty := by
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes ((Finset.range n).sum g + 1)
  refine ⟨p, hp.pos, ?_, ?_⟩
  · intro j hj
    have hle : g j ≤ (Finset.range n).sum g :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    omega
  · intro j hj _
    have hle : g j ≤ (Finset.range n).sum g :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    have hlt : g j < p := by omega
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdvd =>
      not_le_of_gt hlt (Nat.le_of_dvd (hpos j hj) hdvd)

private noncomputable def greedyPos : ℕ → {x : ℕ // 0 < x} :=
  Nat.lt_wfRel.wf.fix fun n f =>
    if _ : n = 0 then ⟨1, one_pos⟩
    else
      let g : ℕ → ℕ := fun j => if h : j < n then (f j h).1 else 0
      have hne : {v : ℕ | Eligible g n v}.Nonempty :=
        eligible_nonempty g n fun j hj => by simp only [g, dif_pos hj]; exact (f j hj).2
      ⟨sInf {v : ℕ | Eligible g n v}, (Nat.sInf_mem hne).1⟩

private lemma greedyPos_unfold (n : ℕ) :
    greedyPos n =
      if _ : n = 0 then ⟨1, one_pos⟩
      else
        let g : ℕ → ℕ := fun j => if _ : j < n then (greedyPos j).1 else 0
        have hne : {v : ℕ | Eligible g n v}.Nonempty :=
          eligible_nonempty g n fun j hj => by simp only [g, dif_pos hj]; exact (greedyPos j).2
        ⟨sInf {v : ℕ | Eligible g n v}, (Nat.sInf_mem hne).1⟩ :=
  WellFounded.fix_eq _ _ n

theorem OMA.solution : OMA.R_oeis_a257340_R2.H1 := by
  let a : ℕ → ℕ := fun n => (greedyPos n).1
  refine ⟨a, ?_, ?_⟩
  · change (greedyPos 0).1 = 1
    rw [greedyPos_unfold 0]
    rfl
  · intro n hn
    have hpos : ∀ j < n, 0 < a j := fun j _ => (greedyPos j).2
    have hne : {v : ℕ | Eligible a n v}.Nonempty := eligible_nonempty a n hpos
    have han : a n = sInf {v : ℕ | Eligible a n v} := by
      change (greedyPos n).1 = _
      rw [greedyPos_unfold n, dif_neg (Nat.ne_of_gt hn)]
      dsimp only
      congr 1
      ext v
      exact eligible_congr fun j hj => by simp [a, hj]
    rw [han]
    exact ⟨Nat.sInf_mem hne, fun _ hv => Nat.sInf_le hv⟩
