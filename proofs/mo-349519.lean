import OMAStatements.S_mo_349519

open OMA.S_mo_349519

namespace OMA.P349519

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {D : ι → ℤ} {q : ℕ}

theorem neg_sum {N : ℕ} {f : Fin (N + 1) → ℤ} (h : ∀ j, f j < 0) : ∑ j, f j ≤ -(N + 1) := by
  calc ∑ j, f j ≤ ∑ _j : Fin (N + 1), (-1 : ℤ) := Finset.sum_le_sum fun j _ => by have := h j; omega
    _ = -(N + 1) := by simp

theorem vanish (h : ∃ i, -(n i : ℤ) ≤ D i ∧ D i ≤ -1) : H n D q = ∅ := by
  obtain ⟨i, h1, h2⟩ := h
  refine Set.eq_empty_of_forall_notMem ?_
  rintro e ⟨e1, e2, _⟩
  rcases e2 i with h | h
  · have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h j
    rw [e1] at this; omega
  · have := neg_sum h
    rw [e1] at this; omega

theorem nonneg_cells (h : ∀ i, 0 ≤ D i) {e : (i : ι) → Fin (n i + 1) → ℤ} (he : e ∈ H n D q) (i : ι) :
    ∀ j, 0 ≤ e i j := by
  rcases he.2.1 i with h' | h'
  · exact h'
  · have := neg_sum h'
    rw [he.1] at this
    have := h i
    omega

theorem deg_zero (h : ∀ i, 0 ≤ D i) {e : (i : ι) → Fin (n i + 1) → ℤ} (he : e ∈ H n D q) : q = 0 := by
  rw [← he.2.2]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg (not_lt.2 (nonneg_cells h he i 0))]

theorem higher (h : (∃ i, -(n i : ℤ) ≤ D i ∧ D i ≤ -1) ∨ ∀ i, 0 ≤ D i) (hq : 0 < q) : H n D q = ∅ := by
  rcases h with h | h
  · exact vanish h
  · refine Set.eq_empty_of_forall_notMem fun e he => ?_
    have := deg_zero h he
    omega

theorem range_of_vanish {N : ℕ} {D : Unit → ℤ} (h : ∀ q, H (fun _ : Unit => N) D q = ∅) :
    -(N : ℤ) ≤ D () ∧ D () ≤ -1 := by
  by_contra hc
  have h2 : 0 ≤ D () ∨ D () ≤ -(N + 1) := by omega
  rcases h2 with h2 | h2
  · have : (fun (_ : Unit) (j : Fin (N + 1)) => if j = 0 then D () else 0) ∈ H (fun _ : Unit => N) D 0 := by
      refine ⟨fun i => by simp, fun i => .inl fun j => by dsimp only; split_ifs <;> omega, ?_⟩
      simp [not_lt.2 h2]
    rw [h] at this; exact this
  · have : (fun (_ : Unit) (j : Fin (N + 1)) => if j = 0 then D () + N else -1) ∈ H (fun _ : Unit => N) D N := by
      refine ⟨fun i => ?_, fun i => .inr fun j => by dsimp only; split_ifs <;> omega, ?_⟩
      · rw [Fin.sum_univ_succ]
        simp [Fin.succ_ne_zero]
      · have : D () + N < 0 := by omega
        simp [this]
    rw [h] at this; exact this

theorem gap {N m : ℕ} {a : Fin m → Unit → ℤ} (h : Exceptional (fun _ => N) a) {i j : Fin m} (hij : i < j) :
    a i () + 1 ≤ a j () ∧ a j () ≤ a i () + N := by
  have := range_of_vanish (h i j hij)
  simp only [Pi.sub_apply] at this
  omega

theorem grow {N m : ℕ} {a : Fin m → Unit → ℤ} (h : Exceptional (fun _ => N) a) (d : ℕ) :
    ∀ i j : Fin m, (j : ℕ) = i + d → a i () + d ≤ a j () := by
  induction d with
  | zero =>
    intro i j hij
    have : i = j := Fin.ext (by omega)
    subst this; simp
  | succ d ih =>
    intro i j hij
    have hk : (i : ℕ) + d < m := by have := j.2; omega
    have h1 := ih i ⟨i + d, hk⟩ rfl
    have h2 := (gap h (i := ⟨i + d, hk⟩) (j := j) (by rw [Fin.lt_def]; simp only; omega)).1
    push_cast
    omega

theorem pn (N m : ℕ) (a : Fin m → Unit → ℤ) (h : Exceptional (fun _ => N) a) :
    Strong (fun _ => N) a ∧ m ≤ N + 1 ∧ (m = N + 1 → ∃ c : ℤ, ∀ j, a j () = c + (j : ℕ)) := by
  refine ⟨⟨h, fun i j q hq => ?_⟩, ?_, ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hij
    · refine higher (.inr fun u => ?_) hq
      have := gap h hij
      show (0 : ℤ) ≤ a j () - a i ()
      omega
    · exact higher (.inr fun u => by simp) hq
    · exact h j i hij q
  · by_contra hc
    have h1 := grow h (N + 1) ⟨0, by omega⟩ ⟨N + 1, by omega⟩ (by simp)
    have h2 := (gap h (i := ⟨0, by omega⟩) (j := ⟨N + 1, by omega⟩) (by rw [Fin.lt_def]; simp)).2
    push_cast at h1
    omega
  · rintro rfl
    refine ⟨a 0 (), fun j => ?_⟩
    have h1 := grow h j 0 j (by simp)
    have h2 := grow h (N - j) j (Fin.last N) (by simp only [Fin.val_last]; omega)
    have h3 : a (Fin.last N) () ≤ a 0 () + N := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have : Fin.last 0 = 0 := rfl
        rw [this]; simp
      · exact (gap h (i := 0) (j := Fin.last N) (by rw [Fin.lt_def]; simpa using hN)).2
    have h4 : ((N - (j : ℕ) : ℕ) : ℤ) = N - (j : ℕ) := by have := j.2; omega
    rw [h4] at h2
    omega

theorem pn_strong (N : ℕ) (c : ℤ) : Strong (fun _ => N) (fun (j : Fin (N + 1)) (_ : Unit) => c + ((j : ℕ) : ℤ)) := by
  constructor
  · intro i j hij q
    refine vanish ⟨(), ?_⟩
    have := j.2
    rw [Fin.lt_def] at hij
    simp only [Pi.sub_apply]
    omega
  · intro i j q hq
    refine higher ?_ hq
    have h1 := j.2
    have h2 := i.2
    by_cases h : i ≤ j
    · right; intro _; rw [Fin.le_def] at h; simp only [Pi.sub_apply]; omega
    · left; refine ⟨(), ?_⟩; rw [Fin.le_def] at h; simp only [Pi.sub_apply]; omega

theorem box {D E : ι → ℤ} (hD : ∀ i, 0 ≤ D i ∧ D i ≤ n i) (hE : ∀ i, 0 ≤ E i ∧ E i ≤ n i) :
    (D ≠ E → ∑ i, D i ≤ ∑ i, E i → ∀ q, H n (D - E) q = ∅) ∧ ∀ q, 0 < q → H n (E - D) q = ∅ := by
  constructor
  · intro hne hs q
    have : ∃ i, D i < E i := by
      by_contra hc
      push Not at hc
      apply hne
      have h1 := (Finset.sum_eq_sum_iff_of_le fun i _ => hc i).1
        (le_antisymm (Finset.sum_le_sum fun i _ => hc i) hs)
      exact funext fun i => (h1 i (Finset.mem_univ i)).symm
    obtain ⟨i, hi⟩ := this
    refine vanish ⟨i, ?_⟩
    have := hD i
    have := hE i
    simp only [Pi.sub_apply]; omega
  · intro q hq
    refine higher ?_ hq
    by_cases h : ∃ i, E i < D i
    · obtain ⟨i, hi⟩ := h
      left; refine ⟨i, ?_⟩
      have := hD i
      have := hE i
      simp only [Pi.sub_apply]; omega
    · push Not at h
      right; intro i
      have := h i
      simp only [Pi.sub_apply]; omega

theorem p11 (k : ℤ) : Exceptional (fun _ : Fin 2 => 1) ![![0, 0], ![0, 1], ![1, k], ![1, k + 1]] ∧
      (Strong (fun _ : Fin 2 => 1) ![![0, 0], ![0, 1], ![1, k], ![1, k + 1]] ↔ 0 ≤ k) := by
  have hexc : Exceptional (fun _ : Fin 2 => 1) ![![0, 0], ![0, 1], ![1, k], ![1, k + 1]] := by
    intro i j hij q
    refine vanish ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (refine ⟨0, ?_, ?_⟩ <;> (simp; done))
      | (refine ⟨1, ?_, ?_⟩ <;> (simp; done))
  refine ⟨hexc, ?_, ?_⟩
  · intro h
    by_contra hk
    have h1 := h.2 1 2 1 one_pos
    have h2 : (![![1, 0], ![-1, k]] : Fin 2 → Fin 2 → ℤ) ∈ H (fun _ : Fin 2 => 1)
        ((![![0, 0], ![0, 1], ![1, k], ![1, k + 1]] : Fin 4 → Fin 2 → ℤ) 2 -
          (![![0, 0], ![0, 1], ![1, k], ![1, k + 1]] : Fin 4 → Fin 2 → ℤ) 1) 1 := by
      refine ⟨?_, ?_, ?_⟩
      · intro i; fin_cases i
        · simp
        · simp; ring
      · intro i; fin_cases i
        · left; intro j; fin_cases j <;> simp
        · right; intro j; fin_cases j
          · simp
          · simpa using hk
      · rw [Fin.sum_univ_two]; simp
    rw [h1] at h2; exact h2
  · intro hk
    refine ⟨hexc, fun i j q hq => higher ?_ hq⟩
    rw [Fin.exists_fin_two, Fin.forall_fin_two]
    fin_cases i <;> fin_cases j <;> simp <;> omega

end OMA.P349519

open OMA.P349519 in
theorem OMA.solution : type_of% @OMA.S_mo_349519.main := by
  refine ⟨fun ι _ n => ⟨?_, fun q hq => higher (.inr fun i => le_rfl) hq⟩, fun N => ⟨pn N, pn_strong N⟩,
    fun ι _ _ n => ⟨fun D hD E hE => ?_, ?_⟩, p11⟩
  · ext e
    simp only [Set.mem_singleton_iff]
    constructor
    · intro he
      have h1 := nonneg_cells (D := (0 : ι → ℤ)) (fun i => le_rfl) he
      funext i j
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 i j).1 (he.1 i) j (Finset.mem_univ j)
    · rintro rfl
      exact ⟨fun i => by simp, fun i => .inl fun j => le_rfl, by simp⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hD hE
    exact box hD hE
  · rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Int.card_Icc]; omega
