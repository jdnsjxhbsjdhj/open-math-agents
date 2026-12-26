import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2608_27058_R1_H3_R1_H1_R2_H1

open Finset OMA.S_arxiv_2608_27058

private def signedZigzag (q n : ℕ) : ZMod q :=
  (-1) ^ (n / 2) * (zigzag n : ZMod q)

private def convolution {q : ℕ} (f : ℕ → ZMod q) (n : ℕ) : ZMod q :=
  ∑ k ∈ range (n + 1), (1 + (-1) ^ k) * (n.choose k : ZMod q) * f (n - k)

private def initial (q n : ℕ) : ZMod q :=
  if Even n then 2 * (0 : ZMod q) ^ n else 2




private def Rise {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
  ∀ a b : Fin n, a.val = i → b.val = i + 1 → σ a < σ b

private def Cut {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  (∀ i, i + 1 < k → Rise σ i) ∧
  (∀ i, k ≤ i → i + 1 < n → (Rise σ i ↔ Even i))

private def Up {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  k = 0 ∨ k < n ∧ Rise σ (k - 1)

private noncomputable def partner {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact if Up σ k then if k + 2 ≤ n then k + 2 else k else k - 2

private theorem cut_up {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (hk : Even k) (hc : Cut σ k) (hu : Up σ k) (hr : k + 2 ≤ n) :
    Cut σ (k + 2) ∧ ¬ Up σ (k + 2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    by_cases h : i + 1 < k
    · exact hc.1 i h
    by_cases h' : i = k
    · subst i
      exact (hc.2 k le_rfl (by omega)).2 hk
    · obtain rfl | ⟨_, hbr⟩ := hu
      · omega
      have eq : i = k - 1 := by omega
      simpa only [eq] using hbr
  · exact fun i hi hl => hc.2 i (by omega) hl
  · rintro (h | ⟨hl, hf⟩)
    · omega
    have no : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
    exact no ((hc.2 (k + 1) (by omega) (by omega)).1 (by simpa using hf))

private theorem cut_down {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (hk : Even k) (hc : Cut σ k) (hu : ¬ Up σ k) (hr : k ≤ n) :
    2 ≤ k ∧ Cut σ (k - 2) ∧ Up σ (k - 2) := by
  have nz : k ≠ 0 := fun h => hu (Or.inl h)
  have two : 2 ≤ k := by
    obtain ⟨t, ht⟩ := hk
    omega
  have em : Even (k - 2) := by rw [Nat.even_iff] at hk ⊢; omega
  refine ⟨two, ⟨fun i hi => hc.1 i (by omega), ?_⟩, ?_⟩
  · intro i hi hl
    by_cases standard : k ≤ i
    · exact hc.2 i standard hl
    by_cases endPrefix : i + 1 = k
    · have ne : ¬ Even i := by
        have hi' : i = k - 1 := by omega
        rw [Nat.even_iff] at hk ⊢
        omega
      have na : ¬ Rise σ i := by
        intro asc
        apply hu
        exact Or.inr ⟨by omega, by simpa [show k - 1 = i by omega] using asc⟩
      simp [na, ne]
    · have eq : i = k - 2 := by omega
      exact iff_of_true (hc.1 i (by omega)) (eq ▸ em)
  · by_cases z : k - 2 = 0
    · exact Or.inl z
    · exact Or.inr ⟨by omega, hc.1 _ (by omega)⟩

private theorem rise_all_perm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : ∀ i, i + 1 < n → Rise σ i) : σ = 1 := by
  have hs : StrictMono σ := by
    cases n with
    | zero => exact fun a => Fin.elim0 a
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact h i (by omega) _ _ rfl rfl
  let e : Fin n ≃o Fin n := hs.orderIsoOfSurjective σ σ.surjective
  apply Equiv.ext
  intro i
  change e i = i
  exact Fin.ext (Fin.coe_orderIso_apply e i)

private theorem partner_fixed {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (hk : k ≤ n) (evenK : Even k) (hc : Cut σ k) :
    partner σ k = k ↔ σ = 1 ∧ (n = 0 ∨ Odd n) ∧ k = n - n % 2 := by
  classical
  have ke : k % 2 = 0 := Nat.even_iff.mp evenK
  unfold partner
  by_cases up : Up σ k
  · by_cases room : k + 2 ≤ n
    · simp only [if_pos up, if_pos room]
      constructor
      · omega
      · rintro ⟨_, hn, he⟩
        rcases hn with hz | ho
        · omega
        · have hm := Nat.odd_iff.mp ho
          omega
    · simp only [if_pos up, if_neg room, true_iff]
      have ends : n = k + 1 ∨ n = 0 := by
        rcases up with h0 | ⟨hlt, _⟩ <;> omega
      refine ⟨rise_all_perm ?_, ?_, by omega⟩
      · intro i hi
        by_cases before : i + 1 < k
        · exact hc.1 i before
        · have eq : i = k - 1 := by omega
          rcases up with h0 | ⟨_, hb⟩
          · omega
          · simpa only [eq] using hb
      · rcases ends with h | h
        · exact Or.inr (Nat.odd_iff.mpr (by omega))
        · exact Or.inl h
  · simp only [if_neg up]
    have nz : k ≠ 0 := fun h => up (Or.inl h)
    constructor
    · omega
    · rintro ⟨hs, hn, he⟩
      subst σ
      rcases hn with hz | ho
      · omega
      have hm := Nat.odd_iff.mp ho
      exfalso
      apply up
      exact Or.inr ⟨by omega, by intro a b ha hb; change a < b; exact (Fin.lt_def).2 (by omega)⟩


private noncomputable def cuts {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (fun k => Even k ∧ Cut σ k)

private theorem mem_cuts {n k : ℕ} {σ : Equiv.Perm (Fin n)} :
    k ∈ cuts σ ↔ k ≤ n ∧ Even k ∧ Cut σ k := by
  classical
  simp [cuts]

private theorem partner_properties {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (hm : k ∈ cuts σ) (hf : partner σ k ≠ k) :
    partner σ k ∈ cuts σ ∧ partner σ (partner σ k) = k ∧
    ((-1 : ℤ) ^ (k / 2) + (-1) ^ (partner σ k / 2) = 0) := by
  classical
  obtain ⟨hb, he, hc⟩ := mem_cuts.mp hm
  by_cases up : Up σ k
  · have hr : k + 2 ≤ n := by
      by_contra bad
      exact hf (by simp [partner, up, bad])
    have g : partner σ k = k+2 := by simp [partner, up, hr]
    obtain ⟨hc', hnot⟩ := cut_up he hc up hr
    rw [g]
    refine ⟨mem_cuts.mpr ⟨hr, he.add (by decide), hc'⟩, ?_, ?_⟩
    · simp [partner, hnot]
    · rw [show (k+2)/2 = k/2+1 by omega, pow_succ]
      ring
  · obtain ⟨two, hc', up'⟩ := cut_down he hc up hb
    have g : partner σ k = k-2 := by simp [partner, up]
    have e' : Even (k-2) := by rw [Nat.even_iff] at he ⊢; omega
    have room : k-2+2 ≤ n := by omega
    rw [g]
    refine ⟨mem_cuts.mpr ⟨by omega, e', hc'⟩, ?_, ?_⟩
    · rw [partner, if_pos up', if_pos room]
      omega
    · rw [show k/2 = (k-2)/2+1 by omega, pow_succ]
      ring

/-- Moving a cut by two positions cancels its weight. -/
private theorem cut_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∑ k ∈ cuts σ, (-1 : ℤ) ^ (k/2)) =
      if σ = 1 ∧ (n = 0 ∨ Odd n) then (-1)^ (n/2) else 0 := by
  classical
  let active := (cuts σ).filter (fun k => partner σ k ≠ k)
  let fixed := (cuts σ).filter (fun k => partner σ k = k)
  have cancel : (∑ k ∈ active, (-1 : ℤ) ^ (k/2)) = 0 := by
    apply Finset.sum_involution (fun k _ => partner σ k)
    · intro k hm
      have h := mem_filter.mp hm
      exact (partner_properties h.1 h.2).2.2
    · intro k hm _
      exact (mem_filter.mp hm).2
    · intro k hm
      have h := mem_filter.mp hm
      obtain ⟨mem, back, _⟩ := partner_properties h.1 h.2
      exact mem_filter.mpr ⟨mem, fun same => h.2 (same.symm.trans back)⟩
    · intro k hm
      have h := mem_filter.mp hm
      exact (partner_properties h.1 h.2).2.1
  have split : (∑ k ∈ active, (-1 : ℤ) ^ (k/2)) + (∑ k ∈ fixed, (-1 : ℤ) ^ (k/2)) =
      ∑ k ∈ cuts σ, (-1 : ℤ) ^ (k/2) := by
    simpa [active, fixed] using
      (cuts σ).sum_filter_add_sum_filter_not (fun k => partner σ k ≠ k) (fun k => (-1 : ℤ) ^ (k/2))
  rw [← split, cancel, zero_add]
  by_cases h : σ = 1 ∧ (n = 0 ∨ Odd n)
  · rw [if_pos h]
    have fs : fixed = {n - n % 2} := by
      ext k
      simp only [fixed, mem_filter, mem_singleton]
      constructor
      · rintro ⟨m, g⟩
        obtain ⟨b, e, c⟩ := mem_cuts.mp m
        exact ((partner_fixed b e c).1 g).2.2
      · intro eq
        have e : Even k := by rw [Nat.even_iff]; omega
        have b : k ≤ n := by omega
        have c : Cut σ k := by
          have r : ∀ i, Rise σ i := by
            intro i a b ha hb
            rw [h.1]
            change a < b
            exact Fin.lt_def.mpr (by omega)
          refine ⟨fun i _ => r i, fun i lo hi => ?_⟩
          have no : False := by omega
          exact no.elim
        exact ⟨mem_cuts.mpr ⟨b, e, c⟩, (partner_fixed b e c).2 ⟨h.1, h.2, eq⟩⟩
    rw [fs, sum_singleton, show (n - n % 2)/2 = n/2 by omega]
  · rw [if_neg h]
    have fs : fixed = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hm
      obtain ⟨m, g⟩ := mem_filter.mp hm
      obtain ⟨b, e, c⟩ := mem_cuts.mp m
      obtain ⟨hs, hn, _⟩ := (partner_fixed b e c).1 g
      exact h ⟨hs, hn⟩
    rw [fs, sum_empty]

private def Zig {m : ℕ} (τ : Equiv.Perm (Fin m)) : Prop :=
  ∀ a b : Fin m, b.val = a.val + 1 → (τ a < τ b ↔ Even a.val)

private def Tail {k m : ℕ} (σ : Equiv.Perm (Fin (k+m))) : Prop :=
  ∀ a b : Fin m, b.val = a.val + 1 →
    (σ (Fin.natAdd k a) < σ (Fin.natAdd k b) ↔ Even a.val)

private theorem cut_iff_split {k m : ℕ} (he : Even k) (σ : Equiv.Perm (Fin (k+m))) :
    Cut σ k ↔ StrictMono (σ ∘ Fin.castAdd m) ∧ Tail σ := by
  constructor
  · intro h
    constructor
    · cases k with
      | zero => exact fun a => Fin.elim0 a
      | succ k =>
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        exact h.1 i (by omega) _ _ rfl rfl
    · intro a b hab
      have edge := h.2 (k+a.val) (by omega) (by omega)
      have parity : Even (k + a.val) ↔ Even a.val := by simp [Nat.even_add, he]
      rw [parity] at edge
      constructor
      · intro lt
        apply edge.mp
        intro u v hu hv
        have eu : u = Fin.natAdd k a := Fin.ext hu
        have ev : v = Fin.natAdd k b := Fin.ext (by simp; omega)
        simpa only [eu, ev] using lt
      · intro ea
        exact (edge.mpr ea) _ _ rfl (by simp; omega)
  · rintro ⟨hPrefix, hTail⟩
    constructor
    · intro i hi a b ha hb
      let u : Fin k := ⟨a.val, by omega⟩
      let v : Fin k := ⟨b.val, by omega⟩
      have eu : Fin.castAdd m u = a := Fin.ext rfl
      have ev : Fin.castAdd m v = b := Fin.ext rfl
      simpa only [Function.comp_apply, eu, ev] using hPrefix (show u < v by
        change a.val < b.val
        omega)
    · intro i hk hi
      let a : Fin m := ⟨i-k, by omega⟩
      let b : Fin m := ⟨i+1-k, by omega⟩
      have ea : (Fin.natAdd k a).val = i := by dsimp [a]; omega
      have eb : (Fin.natAdd k b).val = i+1 := by dsimp [b]; omega
      have edge := hTail a b (by dsimp [a,b]; omega)
      have parity : Even a.val ↔ Even i := by
        rw [show a.val = i-k by rfl, Nat.even_sub hk]
        simp [he]
      rw [parity] at edge
      constructor
      · intro r
        exact edge.mp (r _ _ ea eb)
      · intro ei u v hu hv
        have eu : u = Fin.natAdd k a := Fin.ext (hu.trans ea.symm)
        have ev : v = Fin.natAdd k b := Fin.ext (hv.trans eb.symm)
        simpa only [eu, ev] using edge.mpr ei

private theorem powerset_card_eq {α : Type*} {k : ℕ} (s : Set.powersetCard α k) :
    s.val.card = k := s.prop

private theorem complement_card {k m : ℕ} (s : Set.powersetCard (Fin (k+m)) k) :
    s.valᶜ.card = m := by
  rw [card_compl, Fintype.card_fin, (powerset_card_eq s)]
  omega

private def joinPerm {k m : ℕ} (s : Set.powersetCard (Fin (k+m)) k)
    (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (k+m)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl _) τ).trans (finSumEquivOfFinset (powerset_card_eq s) (complement_card s)))

private theorem join_prefix {k m : ℕ} (s : Set.powersetCard (Fin (k+m)) k)
    (τ : Equiv.Perm (Fin m)) (a : Fin k) :
    joinPerm s τ (Fin.castAdd m a) = s.val.orderEmbOfFin (powerset_card_eq s) a := by
  simp only [joinPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
  exact finSumEquivOfFinset_inl (s := s.val) (powerset_card_eq s) (complement_card s) a

private theorem join_tail {k m : ℕ} (s : Set.powersetCard (Fin (k+m)) k)
    (τ : Equiv.Perm (Fin m)) (a : Fin m) :
    joinPerm s τ (Fin.natAdd k a) = s.valᶜ.orderEmbOfFin (complement_card s) (τ a) := by
  simp only [joinPerm, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr]
  exact finSumEquivOfFinset_inr (s := s.val) (powerset_card_eq s) (complement_card s) (τ a)

private theorem join_injective {k m : ℕ} :
    Function.Injective (fun d : Set.powersetCard (Fin (k+m)) k × Equiv.Perm (Fin m) =>
      joinPerm d.1 d.2) := by
  rintro ⟨s, τ⟩ ⟨t, υ⟩ h
  have same : (s.val.orderEmbOfFin (powerset_card_eq s) : Fin k → Fin (k+m)) =
      t.val.orderEmbOfFin (powerset_card_eq t) := by
    funext a
    simpa only [join_prefix] using congrArg (fun f : Equiv.Perm (Fin (k+m)) => f (Fin.castAdd m a)) h
  have st : s = t := by
    apply Subtype.ext
    apply Finset.coe_injective
    calc
      (s.val : Set (Fin (k+m))) = Set.range (s.val.orderEmbOfFin (powerset_card_eq s)) :=
        (range_orderEmbOfFin s.val (powerset_card_eq s)).symm
      _ = Set.range (t.val.orderEmbOfFin (powerset_card_eq t)) := congrArg Set.range same
      _ = (t.val : Set (Fin (k+m))) := range_orderEmbOfFin t.val (powerset_card_eq t)
  subst t
  congr 1
  apply Equiv.ext
  intro a
  apply (s.valᶜ.orderEmbOfFin (complement_card s)).injective
  simpa only [join_tail] using congrArg (fun f : Equiv.Perm (Fin (k+m)) => f (Fin.natAdd k a)) h

private theorem join_surjective_on {k m : ℕ} {σ : Equiv.Perm (Fin (k+m))}
    (hpre : StrictMono (σ ∘ Fin.castAdd m)) :
    ∃ s : Set.powersetCard (Fin (k+m)) k, ∃ τ : Equiv.Perm (Fin m), joinPerm s τ = σ := by
  classical
  let emb : Fin k ↪o Fin (k+m) := OrderEmbedding.ofStrictMono _ hpre
  let s : Set.powersetCard (Fin (k+m)) k := Set.powersetCard.ofFinEmbEquiv emb
  have pre : s.val.orderEmbOfFin (powerset_card_eq s) = emb := by
    exact Set.powersetCard.ofFinEmbEquiv.symm_apply_apply emb
  let iso := s.valᶜ.orderIsoOfFin (complement_card s)
  have suffix_mem (a : Fin m) : σ (Fin.natAdd k a) ∈ s.valᶜ := by
    rw [mem_compl]
    intro h
    change σ (Fin.natAdd k a) ∈ Set.powersetCard.ofFinEmbEquiv emb at h
    obtain ⟨i, hi⟩ := (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range emb _).mp h
    change σ (Fin.castAdd m i) = σ (Fin.natAdd k a) at hi
    have eq := σ.injective hi
    have eqv := congrArg Fin.val eq
    simp at eqv
    omega
  let f (a : Fin m) := iso.symm ⟨σ (Fin.natAdd k a), suffix_mem a⟩
  have hinj : Function.Injective f := by
    intro a b eq
    have h := σ.injective (congrArg Subtype.val (iso.symm.injective eq))
    exact Fin.ext (by have h' := congrArg Fin.val h; simp at h'; exact h')
  let τ := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨s, τ, Equiv.ext fun a => ?_⟩
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective a
  cases u with
  | inl i =>
    rw [finSumFinEquiv_apply_left, join_prefix, pre]
    rfl
  | inr i =>
    rw [finSumFinEquiv_apply_right, join_tail]
    change (iso (iso.symm ⟨σ (Fin.natAdd k i), suffix_mem i⟩)).val = _
    simp

private theorem join_tail_iff {k m : ℕ} (s : Set.powersetCard (Fin (k+m)) k)
    (τ : Equiv.Perm (Fin m)) : Tail (joinPerm s τ) ↔ Zig τ := by
  simp only [Tail, Zig, join_tail, OrderEmbedding.lt_iff_lt]

set_option maxHeartbeats 900000 in
private noncomputable def cutEquiv {k m : ℕ} (he : Even k) :
    (Set.powersetCard (Fin (k+m)) k × {τ : Equiv.Perm (Fin m) // Zig τ}) ≃
      {σ : Equiv.Perm (Fin (k+m)) // Cut σ k} := by
  classical
  let f (d : Set.powersetCard (Fin (k+m)) k × {τ : Equiv.Perm (Fin m) // Zig τ}) :
      {σ : Equiv.Perm (Fin (k+m)) // Cut σ k} :=
    ⟨joinPerm d.1 d.2.val, (cut_iff_split he _).2
      ⟨by
        intro a b hab
        simpa only [Function.comp_apply, join_prefix, OrderEmbedding.lt_iff_lt] using hab,
        (join_tail_iff _ _).2 d.2.prop⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨s, τ⟩ ⟨t, υ⟩ eq
    have hEq : joinPerm s τ.val = joinPerm t υ.val := congrArg Subtype.val eq
    have same : (s, τ.val) = (t, υ.val) := join_injective hEq
    have st : s = t := congrArg Prod.fst same
    have tu : τ.val = υ.val := congrArg Prod.snd same
    exact Prod.ext st (Subtype.ext tu)
  · intro σ
    obtain ⟨hPrefix,hTail⟩ := (cut_iff_split he σ.val).1 σ.prop
    obtain ⟨s, τ, eq⟩ := join_surjective_on hPrefix
    rw [← eq] at hTail
    exact ⟨⟨s, ⟨τ, (join_tail_iff _ _).1 hTail⟩⟩, Subtype.ext eq⟩

private theorem cut_card {n k : ℕ} (hk : k ≤ n) (he : Even k) :
    Nat.card {σ : Equiv.Perm (Fin n) // Cut σ k} =
      n.choose k * OMA.S_arxiv_2608_27058.zigzag (n-k) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  have zCard : Nat.card {τ : Equiv.Perm (Fin m) // Zig τ} =
      OMA.S_arxiv_2608_27058.zigzag m := by
    rw [Nat.card_eq_fintype_card, zigzag]
    refine Fintype.card_of_finset' (p := {τ : Equiv.Perm (Fin m) | Zig τ}) _ ?_
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Zig]
  rw [← Nat.card_congr (cutEquiv he), Nat.card_prod, Set.powersetCard.card, Nat.card_fin, zCard]

private theorem signed_cut_sum (n : ℕ) :
    (∑ k ∈ range (n+1), if Even k then (-1 : ℤ) ^ (k/2) *
      (n.choose k : ℤ) * (OMA.S_arxiv_2608_27058.zigzag (n-k) : ℤ) else 0) =
      if n = 0 ∨ Odd n then (-1)^ (n/2) else 0 := by
  classical
  calc
    _ = ∑ k ∈ range (n+1), ∑ σ : Equiv.Perm (Fin n),
          if Even k ∧ Cut σ k then (-1 : ℤ) ^ (k/2) else 0 := by
      apply sum_congr rfl
      intro k hk
      have bound := Nat.lt_succ_iff.mp (mem_range.mp hk)
      by_cases e : Even k
      · have c := cut_card bound e
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at c
        simp only [e, true_and, if_true, ← sum_filter, sum_const, c, nsmul_eq_mul,
          Nat.cast_mul]
        ring
      · simp [e]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ k ∈ cuts σ, (-1 : ℤ) ^ (k/2) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      simp only [cuts, sum_filter]
    _ = _ := by
      simp only [cut_sum]
      by_cases hn : n = 0 ∨ Odd n
      · simp [hn]
      · simp [hn]

private theorem signed_sum_cast (q n : ℕ) :
    (∑ k ∈ range (n+1), if Even k then (-1 : ZMod q) ^ (k/2) *
      (n.choose k : ZMod q) * (OMA.S_arxiv_2608_27058.zigzag (n-k) : ZMod q) else 0) =
      if n = 0 ∨ Odd n then (-1)^ (n/2) else 0 := by
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (signed_cut_sum n)
  push_cast at h
  exact h

theorem proved_zigzag_recurrence : ∀ q, Odd q → ∀ n, convolution (signedZigzag q) n = initial q n := by
  intro q _ n
  let f (k : ℕ) : ZMod q := if Even k then (-1) ^ (k/2) *
    (n.choose k : ZMod q) * (OMA.S_arxiv_2608_27058.zigzag (n-k) : ZMod q) else 0
  have factor : convolution (signedZigzag q) n =
      (2 * (-1 : ZMod q) ^ (n/2)) * ∑ k ∈ range (n+1), f k := by
    rw [convolution, mul_sum]
    apply sum_congr rfl
    intro k hk
    by_cases ek : Even k
    · have bound := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have eq : (-1 : ZMod q) ^ (n/2) * (-1) ^ (k/2) = (-1) ^ ((n-k)/2) := by
        rw [← pow_add]
        apply neg_one_pow_congr
        have eMod : k % 2 = 0 := Nat.even_iff.mp ek
        have sum : n/2+k/2 = (n-k)/2 + 2*(k/2) := by omega
        rw [sum, Nat.even_add]
        simp
      have key : (-1 : ZMod q) ^ k = 1 := ek.neg_one_pow
      simp only [f, if_pos ek, signedZigzag, key, one_add_one_eq_two]
      calc
        _ = 2 * ((-1 : ZMod q) ^ ((n-k)/2)) *
            ((n.choose k : ZMod q) * (OMA.S_arxiv_2608_27058.zigzag (n-k) : ZMod q)) := by ring
        _ = _ := by rw [← eq]; ring
    · simp [f, ek, neg_one_pow_eq_ite]
  rw [factor, signed_sum_cast q n]
  have powSq : (-1 : ZMod q) ^ (n/2) * (-1) ^ (n/2) = 1 := by
    rw [← pow_add]
    exact (show Even (n/2+n/2) from ⟨_, rfl⟩).neg_one_pow
  by_cases hz : n = 0
  · subst n
    simp [initial]
  by_cases hEven : Even n
  · have hn := Nat.not_odd_iff_even.mpr hEven
    simp [hz, hn, hEven, initial, zero_pow (Nat.pos_of_ne_zero hz).ne']
  · have hn := Nat.not_even_iff_odd.mp hEven
    simp [initial, hn, hEven, mul_assoc, powSq]

end OMA.P_arxiv_2608_27058_R1_H3_R1_H1_R2_H1

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2.H1 :=
  OMA.P_arxiv_2608_27058_R1_H3_R1_H1_R2_H1.proved_zigzag_recurrence
