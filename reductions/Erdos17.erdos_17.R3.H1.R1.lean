import OMAReductions.R_Erdos17_erdos_17_R3

namespace OMA.R_Erdos17_erdos_17_R3_H1_R1

/-- Unrestricted prime plus twice a triangular number, for the initial segment. -/
def H1 : Prop :=
  ∀ t : ℕ, 3 ≤ t → Odd t → ∃ j p : ℕ, p.Prime ∧ t = j * (j + 1) + p

/-- A logarithmic lower bound for representations by prime powers on each
sixth-power interval. Only distinct triangular indices are counted. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, n ^ 6 < t → t ≤ (n + 1) ^ 6 → Odd t →
    ∃ S : Finset ℕ, Nat.log 2 t < S.card ∧ ∀ j ∈ S, j ≤ n + 1 ∧
      ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ t = j * (j + 1) + p ^ k

/-- Distinct positive powers of the same exponent at least two are
separated by more than the square root of the smaller power. -/
def H3 : Prop :=
  ∀ a b k d : ℕ, 1 ≤ a → a < b → 2 ≤ k → d ^ 2 < a ^ k → a ^ k + d < b ^ k

theorem spacing : H3 := by
  intro a b k d ha hab hk hd
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hl : 1 ≤ a ^ l := Nat.one_le_pow l a ha
  simp only [pow_add] at hd ⊢
  have hs : d < a * a ^ l := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    rw [mul_pow] at hh
    have he : a ^ l ≤ (a ^ l) ^ 2 := Nat.le_self_pow (by decide) _
    exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ he) hh)) hd
  calc
    _ < (a + 1) ^ 2 * a ^ l := by nlinarith
    _ ≤ b ^ 2 * b ^ l := by gcongr <;> omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos17_erdos_17_R3.H1 := by
  rintro hsmall ⟨N, hmany⟩ hgap
  let B := N + 4
  refine ⟨B ^ 6, ?_⟩
  intro m hm t ht htm ho
  by_cases h : t ≤ B ^ 6
  · obtain ⟨j, p, hp, he⟩ := hsmall t ht ho
    exact ⟨j, p, by nlinarith, hp, he⟩
  have hex : ∃ i : ℕ, t ≤ (i + 1) ^ 6 :=
    ⟨m, htm.trans (Nat.pow_le_pow_left (by omega) _)⟩
  let n := Nat.find hex
  have hu : t ≤ (n + 1) ^ 6 := Nat.find_spec hex
  have hn : B ≤ n := by
    by_contra! hh
    exact h (hu.trans (Nat.pow_le_pow_left hh _))
  have low : n ^ 6 < t := by
    have hn' : 0 < n := by unfold B at hn; omega
    have hh := Nat.find_min hex (show n - 1 < n by omega)
    rw [Nat.sub_add_cancel hn'] at hh
    omega
  have hnm : n < m := by
    by_contra! hh
    exact low.not_ge (htm.trans (Nat.pow_le_pow_left hh _))
  obtain ⟨S, hc, hw⟩ := hmany n (by unfold B at hn; omega) t low hu ho
  choose p k hp hk he using fun i : S => (hw i i.property).2
  by_contra hf
  have big (i : S) : 2 ≤ k i := by
    by_contra! hi
    have hki := hk i
    exact hf ⟨i, p i, le_trans (hw i i.property).1 hnm, hp i, by
      simpa [show k i = 1 by omega] using he i⟩
  let D := (n + 1) * (n + 2)
  have bound (i : S) : i.val * (i.val + 1) ≤ D :=
    Nat.mul_le_mul (hw i i.property).1 (Nat.succ_le_succ (hw i i.property).1)
  have wide : D ^ 2 + D ≤ n ^ 6 := by
    have hn4 : 4 ≤ n := by unfold B at hn; omega
    have hd : D + 1 ≤ n ^ 3 := by
      unfold D
      nlinarith [Nat.mul_le_mul_right (n ^ 2) hn4]
    have hs := Nat.pow_le_pow_left hd 2
    nlinarith only [hs]
  have mono (i j : S) (e : k i = k j) : p j ≤ p i := by
    by_contra! hij
    have ei := he i
    have ej := he j
    rw [← e] at ej
    have bi := bound i
    have gap := hgap (p i) (p j) (k i) D (hp i).pos hij (big i) (by omega)
    omega
  have inj : Function.Injective k := by
    intro i j e
    have ep := le_antisymm (mono j i e.symm) (mono i j e)
    have ei := he i
    rw [ep, e] at ei
    have ej := he j
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  have kl (i : S) : k i ≤ Nat.log 2 t :=
    Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left (hp i).two_le (k i)).trans
      (by have := he i; omega))
  let f (i : S) : Fin (Nat.log 2 t) := ⟨k i - 1, by have := kl i; have := big i; omega⟩
  have fi : Function.Injective f := by
    intro i j e
    have eq : k i - 1 = k j - 1 := congrArg Fin.val e
    apply inj
    have := big i
    have := big j
    omega
  have card := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_coe, Fintype.card_fin] at card
  exact hc.not_ge card

end OMA.R_Erdos17_erdos_17_R3_H1_R1
