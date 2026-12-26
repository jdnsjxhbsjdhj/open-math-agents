import OMAReductions.R_Erdos1074_erdos_1074_parts_iii_R1

namespace OMA.R_Erdos1074_erdos_1074_parts_iii_R1_H2_R1

open Filter
open scoped Classical Topology

/-- Finite search suffices for Pillai membership. -/
def H1 : Prop :=
  let hits (p : ℕ) : ℕ :=
    ((Finset.range p).filter fun m => 1 ≤ m ∧ ¬ Nat.ModEq m p 1 ∧ p ∣ m.factorial + 1).card
  ∀ p : ℕ, p ∈ Erdos1074.PillaiPrimes ↔ p.Prime ∧ 0 < hits p

/-- Local statistics for each fixed positive multiplicity. -/
def H2 : Prop :=
  let hits (p : ℕ) : ℕ :=
    ((Finset.range p).filter fun m => 1 ≤ m ∧ ¬ Nat.ModEq m p 1 ∧ p ∣ m.factorial + 1).card

  let freq (P : ℕ → Prop) (n : ℕ) : ℝ :=
    (((Finset.range n).filter fun p => p.Prime ∧ P (hits p)).card : ℝ) /
      (((Finset.range n).filter Nat.Prime).card : ℝ)
  ∀ j : ℕ, ∃ a : ℝ, Tendsto (freq (· = j + 1)) atTop (𝓝 a)

/-- Tightness of the witness counts over the primes. -/
def H3 : Prop :=
  let hits (p : ℕ) : ℕ :=
    ((Finset.range p).filter fun m => 1 ≤ m ∧ ¬ Nat.ModEq m p 1 ∧ p ∣ m.factorial + 1).card

  let freq (P : ℕ → Prop) (n : ℕ) : ℝ :=
    (((Finset.range n).filter fun p => p.Prime ∧ P (hits p)).card : ℝ) /
      (((Finset.range n).filter Nat.Prime).card : ℝ)
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ᶠ n in atTop, freq (J < ·) n ≤ ε

theorem finite_search : H1 := by
  intro p
  rw [Finset.card_pos]
  constructor
  · rintro ⟨hp, m, hm, hne, hd⟩
    refine ⟨hp, m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hm, hne, hd⟩⟩
    by_contra! h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_factorial hp.pos h)).mpr hd)
  · rintro ⟨hp, m, h⟩
    exact ⟨hp, m, (Finset.mem_filter.mp h).2⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1074_erdos_1074_parts_iii_R1.H2 := by
  intro bridge localStats tight K hK
  let hits (p : ℕ) : ℕ :=
    ((Finset.range p).filter fun m => 1 ≤ m ∧ ¬ Nat.ModEq m p 1 ∧ p ∣ m.factorial + 1).card

  let freq (P : ℕ → Prop) (n : ℕ) : ℝ :=
    (((Finset.range n).filter fun p => p.Prime ∧ P (hits p)).card : ℝ) /
      (((Finset.range n).filter Nat.Prime).card : ℝ)
  have split_tail (j n : ℕ) :
      freq (j < ·) n = freq (· = j + 1) n + freq (j + 1 < ·) n := by
    let s := (Finset.range n).filter fun p => p.Prime ∧ j < hits p
    have ha : s.filter (fun p => hits p = j + 1) =
        (Finset.range n).filter (fun p => p.Prime ∧ hits p = j + 1) := by
      ext p
      simp only [s, Finset.mem_filter]
      grind
    have hb : s.filter (fun p => ¬ hits p = j + 1) =
        (Finset.range n).filter (fun p => p.Prime ∧ j + 1 < hits p) := by
      ext p
      simp only [s, Finset.mem_filter]
      grind
    have h := Finset.card_filter_add_card_filter_not (s := s) (fun p => hits p = j + 1)
    rw [ha, hb] at h
    unfold freq
    rw [← add_div, ← Nat.cast_add]
    apply congrArg (fun x : ℕ => (x : ℝ) / (((Finset.range n).filter Nat.Prime).card : ℝ))
    unfold s at h
    convert h.symm using 1 <;> congr 5 <;> exact Subsingleton.elim _ _

  let δ : ℝ := 1 / (K : ℝ) / 4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨J, ht⟩ := tight δ hd
  have conv (j : ℕ) : ∃ a : ℝ,
      Tendsto (fun n => freq (0 < ·) n - freq (j < ·) n) atTop (𝓝 a) := by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := localStats j
      refine ⟨a + b, (ha.add hb).congr' (Eventually.of_forall fun n => ?_)⟩
      change freq (0 < ·) n - freq (j < ·) n + freq (· = j + 1) n = _
      rw [split_tail j n]
      ring
  obtain ⟨a, ha⟩ := conv J
  obtain ⟨N, hn⟩ := eventually_atTop.1 (ht.and (Metric.tendsto_nhds.mp ha δ hd))
  refine ⟨N, fun m n hm hn' => ?_⟩
  have bound (r : ℕ) (hr : N ≤ r) : |freq (0 < ·) r - a| ≤ 2 * δ := by
    obtain ⟨hu, hv⟩ := hn r hr
    rw [Real.dist_eq, abs_lt] at hv
    have hl : 0 ≤ freq (J < ·) r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    apply abs_le.mpr
    constructor <;> linarith
  have eqn (P : ℕ → Prop) (h : ∀ p : ℕ, p ∈ Erdos1074.PillaiPrimes ↔ p.Prime ∧ P (hits p)) (r : ℕ) :
      (((Finset.range r).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range r).filter Nat.Prime).card : ℝ) = freq P r := by
    have he : (Finset.range r).filter (· ∈ Erdos1074.PillaiPrimes) =
        (Finset.range r).filter (fun p => p.Prime ∧ P (hits p)) := by
      ext p
      simp only [Finset.mem_filter, h]
    rw [he]
  rw [eqn (0 < ·) bridge m, eqn (0 < ·) bridge n]
  change |freq (0 < ·) m - freq (0 < ·) n| ≤ _
  have bm := abs_le.mp (bound m hm)
  have bn := abs_le.mp (bound n hn')
  unfold δ at bm bn
  apply abs_le.mpr
  constructor <;> linarith

end OMA.R_Erdos1074_erdos_1074_parts_iii_R1_H2_R1
