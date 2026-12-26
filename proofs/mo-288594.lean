import OMAStatements.S_mo_288594
import Mathlib

namespace OMA_Helpers

open Cardinal OMA.S_mo_288594

lemma mono {κ lam lam' μ μ' : Cardinal.{0}} (hl : lam' ≤ lam) (hm : μ ≤ μ')
    (h : SqArrow κ lam μ) : SqArrow κ lam' μ' := by
  intro f
  have h1 : #lam'.out ≤ #lam.out := by simpa using hl
  obtain ⟨j⟩ := h1
  obtain ⟨H, hH, hc⟩ := h (fun s => j (f s))
  refine ⟨H, hH, lt_of_lt_of_le ?_ hm⟩
  have h2 : (fun s => j (f s)) '' {s | (s : Set κ.out) ⊆ H}
      = j '' (f '' {s | (s : Set κ.out) ⊆ H}) := by
    rw [Set.image_image]
  rw [h2, mk_image_eq j.injective] at hc
  exact hc

lemma step {κ lam ν μ : Cardinal.{0}} (h : SqArrow κ lam (Order.succ ν))
    (h' : SqArrow κ ν μ) : SqArrow κ lam μ := by
  classical
  intro f
  obtain ⟨H, hH, hc⟩ := h f
  have hc2 : #(f '' {s | (s : Set κ.out) ⊆ H}) ≤ #ν.out := by
    simpa using Order.lt_succ_iff.1 hc
  obtain ⟨j⟩ := hc2
  have h1 : #κ.out = #H := by rw [hH]; simp
  obtain ⟨e⟩ := Cardinal.eq.1 h1
  have hinj : Function.Injective (fun x => (e x : κ.out)) :=
    Subtype.val_injective.comp e.injective
  have hmem : ∀ s : Finset κ.out,
      f (s.image (fun x => (e x : κ.out))) ∈ f '' {s | (s : Set κ.out) ⊆ H} := by
    intro s
    refine ⟨_, ?_, rfl⟩
    intro x hx
    simp only [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact (e y).2
  obtain ⟨H', hH', hc'⟩ := h' (fun s => j ⟨_, hmem s⟩)
  refine ⟨(fun x => (e x : κ.out)) '' H', by rw [mk_image_eq hinj, hH'], ?_⟩
  refine lt_of_le_of_lt ?_ hc'
  set G := (fun s => j ⟨_, hmem s⟩) '' {s | (s : Set κ.out) ⊆ H'} with hG
  have hsub : f '' {s | (s : Set κ.out) ⊆ (fun x => (e x : κ.out)) '' H'}
      ⊆ Subtype.val '' (j ⁻¹' G) := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
    exact ⟨⟨_, hmem t⟩, ⟨t, ht, rfl⟩, rfl⟩
  exact (mk_le_mk_of_subset hsub).trans
    (mk_image_le.trans (mk_preimage_of_injective _ _ j.injective))

lemma P0 : P 0 := by
  intro f
  refine ⟨Set.univ, by simp, ?_⟩
  refine lt_of_le_of_lt (mk_set_le _) ?_
  simp

lemma aleph_nat_succ (n : ℕ) : aleph (n + 1 : ℕ) = Order.succ (aleph n) := by
  rw [← aleph_succ]; simp

lemma Pdec (n : ℕ) (h : P (n + 1)) : P n :=
  mono (aleph_le_aleph.2 (by exact_mod_cast Nat.le_succ n)) le_rfl h

lemma PQ (n : ℕ) (h : P (n + 1)) : Q n :=
  mono le_rfl (aleph_le_aleph.2 (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))) h

lemma PQP (n : ℕ) (h : P n) (hq : Q n) : P (n + 1) := by
  refine step (ν := aleph n) ?_ h
  have := hq
  unfold Q at this
  rwa [← aleph_nat_succ]

lemma P_iff (n : ℕ) : P n ↔ ∀ i < n, Q i := by
  induction n with
  | zero => simp [P0]
  | succ n ih =>
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
      · exact ih.1 (Pdec n h) i h1
      · exact PQ _ h
    · intro h
      exact PQP n (ih.2 fun i hi => h i (by omega)) (h n (by omega))

lemma row_iff : Rowbottom alephω ↔ ∀ n, P n := by
  constructor
  · rintro ⟨-, h⟩ n
    exact h _ (aleph_lt_aleph.2 (Ordinal.natCast_lt_omega0 n))
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← aleph_zero]; exact aleph_lt_aleph.2 Ordinal.omega0_pos
    · intro lam hlam
      have : ∃ n : ℕ, lam ≤ aleph n := by
        by_contra hcon
        push Not at hcon
        have h0 : ℵ₀ ≤ lam := by simpa using (hcon 0).le
        obtain ⟨o, rfl⟩ := mem_range_aleph_iff.2 h0
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (aleph_lt_aleph.1 hlam)
        exact lt_irrefl _ (hcon n)
      obtain ⟨n, hn⟩ := this
      exact mono hn le_rfl (h n)

lemma row_iff' : Rowbottom alephω ↔ ∀ n, Q n := by
  rw [row_iff]
  exact ⟨fun h n => PQ n (h _), fun h n => (P_iff n).2 fun i _ => h i⟩

lemma QJ (n : ℕ) (h : Q n) : Jonsson alephω := by
  intro f
  have h1 : #(aleph (n + 1 : ℕ)).out ≤ #alephω.out := by
    simp only [mk_out]
    exact aleph_le_aleph.2 (Ordinal.natCast_lt_omega0 _).le
  have : Nonempty (aleph (n + 1 : ℕ)).out := by
    rw [← mk_ne_zero_iff, mk_out]; exact (aleph_pos _).ne'
  obtain ⟨j⟩ := h1
  have hs := Function.invFun_surjective j.injective
  obtain ⟨H, hH, hc⟩ := h (fun s => Function.invFun j (f s))
  refine ⟨H, hH, fun hu => ?_⟩
  have h2 : (fun s => Function.invFun j (f s)) '' {s | (s : Set alephω.out) ⊆ H} = Set.univ := by
    rw [← Set.image_image (Function.invFun j) f, hu, Set.image_univ, hs.range_eq]
  rw [h2, mk_univ, mk_out] at hc
  exact lt_irrefl _ hc

lemma RW_eq (m : ℕ) (h : P m) (h' : ¬ P (m + 1)) : RW = m + 1 := by
  apply le_antisymm (Nat.sInf_le h')
  refine le_csInf ⟨_, h'⟩ fun k hk => ?_
  by_contra hlt
  exact hk ((P_iff k).2 fun i hi => (P_iff m).1 h i (by omega))

end OMA_Helpers

open OMA.S_mo_288594 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_288594.main := by
  refine ⟨⟨P0, Pdec⟩, P_iff, ⟨row_iff, row_iff'⟩, ?_, ⟨QJ, ?_, ?_⟩, ?_⟩
  · intro h
    rw [row_iff'] at h
    push Not at h
    have hm : ¬ Q (sInf {n | ¬ Q n}) := Nat.sInf_mem (s := {n | ¬ Q n}) h
    refine RW_eq _ ((P_iff _).2 fun i hi => ?_) fun hp => hm (PQ _ hp)
    by_contra hq
    exact Nat.notMem_of_lt_sInf hi hq
  · intro h
    have h1 : P 1 := by
      by_contra hq
      exact Nat.notMem_of_lt_sInf h hq
    exact QJ 0 (PQ 0 h1)
  · intro h
    exact RW_eq 0 P0 fun hp => h (QJ 0 (PQ 0 hp))
  · intro n
    rw [row_iff', P_iff]
    constructor
    · intro h h1 i _
      exact h h1 i
    · intro h h1 i
      rcases lt_or_ge i n with hi | hi
      · exact h1 i hi
      · exact h h1 i hi
