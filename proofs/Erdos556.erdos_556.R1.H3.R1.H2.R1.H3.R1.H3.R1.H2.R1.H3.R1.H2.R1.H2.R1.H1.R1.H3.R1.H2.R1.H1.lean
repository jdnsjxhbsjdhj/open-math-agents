import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1` (5-way Sharp O-O Oracle)
-/

namespace OddGlobalDiagOO

open SimpleGraph Finset

private lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext; rw [hxy]; simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]; exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℕ) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β] (P : Finset α)
    (g : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ P.biUnion g, f x ≤ ∑ p ∈ P, ∑ x ∈ g p, f x := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_nat (g a) (s.biUnion g) f
    omega

private lemma cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnd : vs.Nodup)
    (hch : vs.IsChain G.Adj)
    (hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega))) :
    cycleGraph vs.length ⊑ G := by
  have : NeZero vs.length := ⟨by omega⟩
  let fn : Fin vs.length → V := fun i => vs[i.val]'i.isLt
  have hinj : Function.Injective fn := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  refine cycleGraph_of_fin_adj hlen fn hinj ?_
  intro i
  have hi := i.isLt
  have hsucc := fin_val_add_one (by omega) i
  by_cases hlt : i.val + 1 < vs.length
  · have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos hlt]
    have hstep := (List.isChain_iff_getElem.mp hch) i.val hlt
    simp only [fn]; convert hstep using 2
  · have hy : i.val = vs.length - 1 := by omega
    have hx : (i + 1).val = 0 := by rw [hsucc, if_neg hlt]
    simp only [fn, hy, hx]; exact hwrap

private lemma isChain_append {V : Type*} {R : V → V → Prop} :
    ∀ (l1 l2 : List V), l1.IsChain R → l2.IsChain R →
      (∀ (h1 : l1 ≠ []) (h2 : l2 ≠ []), R (l1.getLast h1) (l2.head h2)) →
      (l1 ++ l2).IsChain R := by
  intro l1 l2 h1 h2 hmid
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l1.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact (List.isChain_iff_getElem.mp h1) i hlt
  · by_cases heq : i + 1 = l1.length
    · have hi1 : i < l1.length := by omega
      have hne1 : l1 ≠ [] := by intro h; simp [h] at hi1
      have hne2 : l2 ≠ [] := by intro h; simp [h] at hi; omega
      rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
      have hl1 : l1[i] = l1.getLast hne1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      have hl2 : l2[i + 1 - l1.length]'(by omega) = l2.head hne2 := by
        rw [List.head_eq_getElem_zero]; congr 1; omega
      rw [hl1, hl2]; exact hmid hne1 hne2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := (List.isChain_iff_getElem.mp h2) (i - l1.length) (by omega)
      convert hstep using 2; omega

/-- Shared inductive `(+2)`-detour chain between `b 0 < b 1 < ... < b (2*q) < L1` on `(O1, O2)`. -/
private lemma exists_detour_list {V : Type*} {G : SimpleGraph V}
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL12 : L1 ≤ L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (t2 : Fin L2) :
    ∀ (q : ℕ) (b : Fin (2 * q + 1) → ℕ),
      StrictMono b → (hlt : ∀ i, b i < L1) →
      (∀ i, G.Adj (f1 ⟨b i, hlt i⟩) (f2 (t2 + ⟨b i, by have := hlt i; omega⟩))) →
      ∃ dl : List V,
        dl.length = b ⟨2 * q, by omega⟩ - b ⟨0, by omega⟩ + 2 * q ∧
        dl.Nodup ∧ dl.IsChain G.Adj ∧
        (∀ hne : dl ≠ [], dl.head hne = f1 ⟨b ⟨0, by omega⟩, hlt _⟩ ∧
          dl.getLast hne = f2 (t2 + ⟨b ⟨2 * q, by omega⟩, by have := hlt ⟨2 * q, by omega⟩; omega⟩)) ∧
        (∀ w ∈ dl,
          (∃ (u : ℕ) (hu : u < L1), b ⟨0, by omega⟩ ≤ u ∧ u < b ⟨2 * q, by omega⟩ ∧ w = f1 ⟨u, hu⟩) ∨
          (∃ (u : ℕ) (hu : u < L2), b ⟨0, by omega⟩ < u ∧ u ≤ b ⟨2 * q, by omega⟩ ∧ w = f2 (t2 + ⟨u, hu⟩))) := by
  intro q
  induction q with
  | zero =>
    intro b _ _ _
    exact ⟨[], by simp, List.nodup_nil, List.isChain_nil, fun h => absurd rfl h, fun _ h => by simp at h⟩
  | succ q ih =>
    intro b hmono hlt hadj
    let b' : Fin (2 * q + 1) → ℕ := fun i => b ⟨i.val, by omega⟩
    have hmono' : StrictMono b' := fun i j hij => hmono (show (⟨i.val, by omega⟩ : Fin (2 * (q + 1) + 1)) < ⟨j.val, by omega⟩ from hij)
    have hlt' : ∀ i, b' i < L1 := fun i => hlt ⟨i.val, by omega⟩
    have hadj' : ∀ i, G.Adj (f1 ⟨b' i, hlt' i⟩) (f2 (t2 + ⟨b' i, by have := hlt' i; omega⟩)) :=
      fun i => hadj ⟨i.val, by omega⟩
    obtain ⟨dl0, hlen0, hnd0, hch0, hend0, hmem0⟩ := ih b' hmono' hlt' hadj'
    let a0 := b ⟨2 * q, by omega⟩
    let a1 := b ⟨2 * q + 1, by omega⟩
    let a2 := b ⟨2 * q + 2, by omega⟩
    have h01 : a0 < a1 := hmono (show (⟨2 * q, by omega⟩ : Fin _) < ⟨2 * q + 1, by omega⟩ by simp)
    have h12 : a1 < a2 := hmono (show (⟨2 * q + 1, by omega⟩ : Fin _) < ⟨2 * q + 2, by omega⟩ by simp)
    have h0_ge : b ⟨0, by omega⟩ ≤ a0 := by
      by_cases hq0 : q = 0
      · subst hq0; exact le_refl _
      · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
    have ha2_lt : a2 < L1 := hlt ⟨2 * q + 2, by omega⟩
    let seg1 : List V := (List.range (a1 - a0 + 1)).map (fun s => f1 ⟨(a0 + s) % L1, Nat.mod_lt _ (by omega)⟩)
    let seg2 : List V := (List.range (a2 - a1 + 1)).map (fun s => f2 (t2 + ⟨(a1 + s) % L2, Nat.mod_lt _ (by omega)⟩))
    have hseg1_len : seg1.length = a1 - a0 + 1 := by simp [seg1]
    have hseg2_len : seg2.length = a2 - a1 + 1 := by simp [seg2]
    have hseg1_ne : seg1 ≠ [] := by intro h; have := congrArg List.length h; simp [hseg1_len] at this
    have hseg2_ne : seg2 ≠ [] := by intro h; have := congrArg List.length h; simp [hseg2_len] at this
    have hseg1_nd : seg1.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simp only [seg1, List.getElem_map, List.getElem_range] at hij
      have hval := congrArg Fin.val (hf1 hij)
      have hi : i.val < a1 - a0 + 1 := by have := i.isLt; omega
      have hj : j.val < a1 - a0 + 1 := by have := j.isLt; omega
      simp only [Nat.mod_eq_of_lt (by omega : a0 + i.val < L1),
                 Nat.mod_eq_of_lt (by omega : a0 + j.val < L1)] at hval
      exact Fin.ext (by omega)
    have hseg2_nd : seg2.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simp only [seg2, List.getElem_map, List.getElem_range] at hij
      have hval := congrArg Fin.val (add_left_cancel (hf2 hij))
      have hi : i.val < a2 - a1 + 1 := by have := i.isLt; omega
      have hj : j.val < a2 - a1 + 1 := by have := j.isLt; omega
      simp only [Nat.mod_eq_of_lt (by omega : a1 + i.val < L2),
                 Nat.mod_eq_of_lt (by omega : a1 + j.val < L2)] at hval
      exact Fin.ext (by omega)
    have hseg1_ch : seg1.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]; intro i hi
      simp only [seg1, List.length_map, List.length_range] at hi
      simp only [seg1, List.getElem_map, List.getElem_range]
      have hstep : (⟨(a0 + (i + 1)) % L1, Nat.mod_lt _ (by omega)⟩ : Fin L1) =
          ⟨(a0 + i) % L1, Nat.mod_lt _ (by omega)⟩ + 1 := by
        apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : a0 + i < L1),
                   Nat.mod_eq_of_lt (by omega : a0 + (i + 1) < L1)]
        split_ifs <;> omega
      rw [hstep]; exact hcyc1 _
    have hseg2_ch : seg2.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]; intro i hi
      simp only [seg2, List.length_map, List.length_range] at hi
      simp only [seg2, List.getElem_map, List.getElem_range]
      have hstep : t2 + (⟨(a1 + (i + 1)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) =
          (t2 + ⟨(a1 + i) % L2, Nat.mod_lt _ (by omega)⟩) + 1 := by
        rw [add_assoc]; congr 1; apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : a1 + i < L2),
                   Nat.mod_eq_of_lt (by omega : a1 + (i + 1) < L2)]
        split_ifs <;> omega
      rw [hstep]; exact hcyc2 _
    have hseg1_head : seg1.head hseg1_ne = f1 ⟨a0, by omega⟩ := by
      rw [List.head_eq_getElem_zero]; simp only [seg1, List.getElem_map, List.getElem_range, add_zero]
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    have hseg1_last : seg1.getLast hseg1_ne = f1 ⟨a1, by omega⟩ := by
      rw [List.getLast_eq_getElem]; simp only [seg1, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 1; apply Fin.ext; change (a0 + (a1 - a0 + 1 - 1)) % L1 = a1
      rw [show a0 + (a1 - a0 + 1 - 1) = a1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hseg2_head : seg2.head hseg2_ne = f2 (t2 + ⟨a1, by omega⟩) := by
      rw [List.head_eq_getElem_zero]; simp only [seg2, List.getElem_map, List.getElem_range, add_zero]
      congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    have hseg2_last : seg2.getLast hseg2_ne = f2 (t2 + ⟨a2, by omega⟩) := by
      rw [List.getLast_eq_getElem]; simp only [seg2, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 2; apply Fin.ext; change (a1 + (a2 - a1 + 1 - 1)) % L2 = a2
      rw [show a1 + (a2 - a1 + 1 - 1) = a2 by omega, Nat.mod_eq_of_lt (by omega)]
    have hseg12_ch : (seg1 ++ seg2).IsChain G.Adj := by
      apply isChain_append seg1 seg2 hseg1_ch hseg2_ch
      intro _ _; rw [hseg1_last, hseg2_head]
      exact hadj ⟨2 * q + 1, by omega⟩
    have hseg1_mem : ∀ w ∈ seg1, ∃ (u : ℕ) (hu : u < L1), a0 ≤ u ∧ u ≤ a1 ∧ w = f1 ⟨u, hu⟩ := by
      intro w hw
      simp only [seg1, List.mem_map, List.mem_range] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨a0 + s, by omega, by omega, by omega, ?_⟩
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    have hseg2_mem : ∀ w ∈ seg2, ∃ (u : ℕ) (hu : u < L2), a1 ≤ u ∧ u ≤ a2 ∧ w = f2 (t2 + ⟨u, hu⟩) := by
      intro w hw
      simp only [seg2, List.mem_map, List.mem_range] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨a1 + s, by omega, by omega, by omega, ?_⟩
      congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    have hseg12_nd : (seg1 ++ seg2).Nodup := by
      rw [List.nodup_append]; refine ⟨hseg1_nd, hseg2_nd, ?_⟩
      intro x hx y hy heq; subst heq
      obtain ⟨u1, hu1, _, _, rfl⟩ := hseg1_mem x hx
      obtain ⟨u2, hu2, _, _, h2⟩ := hseg2_mem _ hy
      exact hdisj _ _ h2
    have ha2_eq : ∀ h : 2 * (q + 1) < 2 * (q + 1) + 1, b ⟨2 * (q + 1), h⟩ = a2 := fun h => by
      dsimp only [a2]; congr 1
    let dl := dl0 ++ (seg1 ++ seg2)
    refine ⟨dl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha2_eq]
      simp only [dl, List.length_append, hlen0, hseg1_len, hseg2_len, b', a0, a1, a2]
      dsimp only [a0, a1, a2] at h0_ge h01 h12
      omega
    · rw [List.nodup_append]; refine ⟨hnd0, hseg12_nd, ?_⟩
      intro x hx y hy heq; subst heq
      rcases hmem0 x hx with ⟨u0, hu0, _, hu0_lt, rfl⟩ | ⟨u0, hu0, _, hu0_le, rfl⟩
      · rcases List.mem_append.mp hy with hy1 | hy2
        · obtain ⟨u1, hu1, hu1_ge, _, h1⟩ := hseg1_mem _ hy1
          have hfv : u0 = u1 := congrArg Fin.val (hf1 h1)
          dsimp only [b', a0] at hu0_lt hu1_ge; omega
        · obtain ⟨u2, hu2, _, _, h2⟩ := hseg2_mem _ hy2
          exact hdisj _ _ h2
      · rcases List.mem_append.mp hy with hy1 | hy2
        · obtain ⟨u1, hu1, _, _, h1⟩ := hseg1_mem _ hy1
          exact (hdisj _ _ h1.symm).elim
        · obtain ⟨u2, hu2, hu2_ge, _, h2⟩ := hseg2_mem _ hy2
          have hfv : u0 = u2 := congrArg Fin.val (add_left_cancel (hf2 h2))
          dsimp only [b', a0, a1] at hu0_le hu2_ge h01; omega
    · apply isChain_append dl0 (seg1 ++ seg2) hch0 hseg12_ch
      intro hne0 _
      rw [(hend0 hne0).2, List.head_append_of_ne_nil hseg1_ne, hseg1_head]
      exact (hadj ⟨2 * q, by omega⟩).symm
    · intro hne
      constructor
      · by_cases h0 : dl0 = []
        · have hq0 : q = 0 := by
            have := congrArg List.length h0; simp only [List.length_nil, hlen0] at this; omega
          have ha0_eq : a0 = b ⟨0, by omega⟩ := by
            dsimp only [a0]; congr 1; exact Fin.ext (by simp [hq0])
          simp only [dl, h0, List.nil_append, List.head_append_of_ne_nil hseg1_ne, hseg1_head]
          congr 1; exact Fin.ext ha0_eq
        · simp only [dl, List.head_append_of_ne_nil h0, (hend0 h0).1]; rfl
      · have hne12 : seg1 ++ seg2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hseg2_ne
        simp only [dl, List.getLast_append_of_ne_nil _ hne12, List.getLast_append_of_ne_nil _ hseg2_ne, hseg2_last, ha2_eq]
    · intro w hw
      simp only [ha2_eq]
      rcases List.mem_append.mp hw with hw0 | hw12
      · rcases hmem0 w hw0 with ⟨u, hu, h1, h2, rfl⟩ | ⟨u, hu, h1, h2, rfl⟩
        · left; exact ⟨u, hu, h1, by dsimp only [b', a0, a1, a2] at h2 h01 h12 ⊢; omega, rfl⟩
        · right; exact ⟨u, hu, h1, by dsimp only [b', a0, a1, a2] at h2 h01 h12 ⊢; omega, rfl⟩
      · rcases List.mem_append.mp hw12 with hw1 | hw2
        · obtain ⟨u, hu, h1, h2, rfl⟩ := hseg1_mem w hw1
          left; exact ⟨u, hu, by dsimp only [a0] at h0_ge h1; omega, by dsimp only [a1, a2] at h12 h2; omega, rfl⟩
        · obtain ⟨u, hu, h1, h2, rfl⟩ := hseg2_mem w hw2
          right; exact ⟨u, hu, by dsimp only [a0, a1] at h0_ge h01 h1; omega, by dsimp only [a2] at h2; omega, rfl⟩

/-- Lemma 1.1(1): Non-wrapping `O1`-detour (`4 <= 2*r <= L1 - 3`). -/
private lemma detour_nonwrap_O1 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1_lo : 10 ≤ L1) (hL12 : L1 ≤ L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin L2} {r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    {v1 : ℕ} (hv1 : v1 < L1) (hv1_adj : G.Adj (f1 ⟨v1, hv1⟩) (f2 (t1 + ⟨v1, by omega⟩))) :
    ((Finset.range L1).filter (fun v =>
      ∃ hv : v < L1, v1 + 2 * r + 1 ≤ v ∧ G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card ≤ 2 * r - 4 := by
  by_contra hgt
  push Not at hgt
  let S := (Finset.range L1).filter (fun v =>
    ∃ hv : v < L1, v1 + 2 * r + 1 ≤ v ∧ G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))
  let q := r - 2
  have hS_ge : 2 * q + 1 ≤ S.card := by change 2 * r - 4 < S.card at hgt; dsimp only [q]; omega
  let emb := S.orderEmbOfFin rfl
  let b : Fin (2 * q + 1) → ℕ := fun i => emb ⟨i.val, by omega⟩
  have hb_mono : StrictMono b := fun i j hij => emb.strictMono hij
  have hb_mem : ∀ i, b i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl ⟨i.val, by omega⟩
  have hb_lt : ∀ i, b i < L1 := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (hb_mem i)).1
  have hb_ge : ∀ i, v1 + 2 * r + 1 ≤ b i := fun i => (Finset.mem_filter.mp (hb_mem i)).2.2.1
  have hb_adj : ∀ i, G.Adj (f1 ⟨b i, hb_lt i⟩) (f2 (t2 + ⟨b i, by have := hb_lt i; omega⟩)) :=
    fun i => (Finset.mem_filter.mp (hb_mem i)).2.2.2
  obtain ⟨dl, hdl_len, hdl_nd, hdl_ch, hdl_end, hdl_mem⟩ :=
    exists_detour_list hL12 hf1 hf2 hdisj hcyc1 hcyc2 t2 q b hb_mono hb_lt hb_adj
  let b0 := b ⟨0, by omega⟩
  let b2q := b ⟨2 * q, by omega⟩
  have hb0_ge : v1 + 2 * r + 1 ≤ b0 := hb_ge ⟨0, by omega⟩
  have hb0_le_b2q : b0 ≤ b2q := by
    by_cases hq0 : q = 0
    · simp [b0, b2q, hq0]
    · exact le_of_lt (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
  have hb2q_lt : b2q < L1 := hb_lt ⟨2 * q, by omega⟩
  let o2arc : List V := (List.range (b0 - v1 - 2 * r + 1)).map
    (fun s => f2 (t2 + ⟨(v1 + 2 * r + s) % L2, Nat.mod_lt _ (by omega)⟩))
  let P0 : List V := f1 ⟨v1, hv1⟩ :: o2arc
  let Pend : List V := (List.range (L1 - (b2q - v1))).map
    (fun s => f1 (⟨b2q, hb2q_lt⟩ + ⟨s % L1, Nat.mod_lt _ (by omega)⟩))
  have ho2_ne : o2arc ≠ [] := by intro h; have := congrArg List.length h; simp [o2arc] at this
  have hPend_ne : Pend ≠ [] := by intro h; have := congrArg List.length h; simp [Pend] at this; omega
  have hP0_len : P0.length = b0 - v1 - 2 * r + 2 := by simp [P0, o2arc]
  have hPend_len : Pend.length = L1 - (b2q - v1) := by simp [Pend]
  have ho2_mem : ∀ w ∈ o2arc, ∃ (u : ℕ) (hu : u < L2), v1 + 2 * r ≤ u ∧ u ≤ b0 ∧ w = f2 (t2 + ⟨u, hu⟩) := by
    intro w hw; simp only [o2arc, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    refine ⟨v1 + 2 * r + s, by omega, by omega, by omega, ?_⟩
    congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hPend_mem : ∀ w ∈ Pend, ∃ (u : ℕ) (hu : u < L1), (b2q ≤ u ∨ u < v1) ∧ w = f1 ⟨u, hu⟩ := by
    intro w hw; simp only [Pend, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    let x : Fin L1 := ⟨b2q, hb2q_lt⟩ + ⟨s % L1, Nat.mod_lt _ (by omega)⟩
    refine ⟨x.val, x.isLt, ?_, by simp [x]⟩
    have hx : x.val = (b2q + s) % L1 := by
      simp only [x, Fin.val_add, Nat.mod_eq_of_lt (by omega : s < L1)]
    rw [hx]
    by_cases hlt : b2q + s < L1
    · left; rw [Nat.mod_eq_of_lt hlt]; omega
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · intro hmem; obtain ⟨u, hu, _, _, heq⟩ := ho2_mem _ hmem; exact hdisj _ _ heq
    · rw [List.nodup_iff_injective_getElem]; intro i j hij
      simp only [o2arc, List.getElem_map, List.getElem_range] at hij
      have hval := congrArg Fin.val (add_left_cancel (hf2 hij))
      have hi : i.val < b0 - v1 - 2 * r + 1 := by have := i.isLt; simp only [o2arc, List.length_map, List.length_range] at this; exact this
      have hj : j.val < b0 - v1 - 2 * r + 1 := by have := j.isLt; simp only [o2arc, List.length_map, List.length_range] at this; exact this
      simp only [Nat.mod_eq_of_lt (by omega : v1 + 2 * r + i.val < L2),
                 Nat.mod_eq_of_lt (by omega : v1 + 2 * r + j.val < L2)] at hval
      exact Fin.ext (by omega)
  have hPend_nd : Pend.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro i j hij
    simp only [Pend, List.getElem_map, List.getElem_range] at hij
    have hval := congrArg Fin.val (add_left_cancel (hf1 hij))
    have hi : i.val < L1 - (b2q - v1) := by have := i.isLt; simp [Pend] at this; exact this
    have hj : j.val < L1 - (b2q - v1) := by have := j.isLt; simp [Pend] at this; exact this
    simp only [Nat.mod_eq_of_lt (by omega : i.val < L1),
               Nat.mod_eq_of_lt (by omega : j.val < L1)] at hval
    exact Fin.ext hval
  have ho2_ch : o2arc.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [o2arc, List.length_map, List.length_range] at hi
    simp only [o2arc, List.getElem_map, List.getElem_range]
    have hstep : t2 + (⟨(v1 + 2 * r + (i + 1)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) =
        (t2 + ⟨(v1 + 2 * r + i) % L2, Nat.mod_lt _ (by omega)⟩) + 1 := by
      have h1 : (⟨(v1 + 2 * r + (i + 1)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) =
          ⟨(v1 + 2 * r + i) % L2, Nat.mod_lt _ (by omega)⟩ + 1 := by
        apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : v1 + 2 * r + i < L2),
                   Nat.mod_eq_of_lt (by omega : v1 + 2 * r + (i + 1) < L2)]
        split_ifs <;> omega
      rw [h1, ← add_assoc]
    rw [hstep]; exact hcyc2 _
  have hP0_ch : P0.IsChain G.Adj := by
    change ([f1 ⟨v1, hv1⟩] ++ o2arc).IsChain G.Adj
    apply isChain_append [f1 ⟨v1, hv1⟩] o2arc (List.isChain_singleton _) ho2_ch
    intro _ _
    simp only [List.getLast_singleton]
    rw [List.head_eq_getElem_zero]; simp only [o2arc, List.getElem_map, List.getElem_range, add_zero]
    have ht1v : t1 + (⟨v1, by omega⟩ : Fin L2) = t2 + ⟨(v1 + 2 * r) % L2, Nat.mod_lt _ (by omega)⟩ := by
      have hsub : t1 = t2 + ⟨2 * r, by omega⟩ := ht_eq
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add, show t1.val = (t2.val + 2 * r) % L2 from by rw [hsub, Fin.val_add]]
      simp only [Nat.mod_add_mod, Nat.add_mod_mod]
      congr 1; omega
    rw [← ht1v]; exact hv1_adj
  have hPend_ch : Pend.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [Pend, List.length_map, List.length_range] at hi
    simp only [Pend, List.getElem_map, List.getElem_range]
    have hstep : (⟨b2q, hb2q_lt⟩ : Fin L1) + ⟨(i + 1) % L1, Nat.mod_lt _ (by omega)⟩ =
        (⟨b2q, hb2q_lt⟩ + ⟨i % L1, Nat.mod_lt _ (by omega)⟩) + 1 := by
      rw [add_assoc]; congr 1; apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
      simp only [Nat.mod_eq_of_lt (by omega : i < L1), Nat.mod_eq_of_lt (by omega : i + 1 < L1)]
      split_ifs <;> omega
    rw [hstep]; exact hcyc1 _
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 (t2 + ⟨b0, by omega⟩) := by
    simp only [P0, List.getLast_cons ho2_ne]
    rw [List.getLast_eq_getElem]; simp only [o2arc, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    congr 2; apply Fin.ext
    change (v1 + 2 * r + (b0 - v1 - 2 * r + 1 - 1)) % L2 = b0
    rw [show v1 + 2 * r + (b0 - v1 - 2 * r + 1 - 1) = b0 by omega, Nat.mod_eq_of_lt (by omega)]
  have hPend_head : Pend.head hPend_ne = f1 ⟨b2q, hb2q_lt⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [Pend, List.getElem_map, List.getElem_range, Nat.zero_mod]
    congr 1; apply Fin.ext; simp
  have hPend_last_adj : G.Adj (Pend.getLast hPend_ne) (f1 ⟨v1, hv1⟩) := by
    rw [List.getLast_eq_getElem]; simp only [Pend, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    have hnext : (⟨v1, hv1⟩ : Fin L1) = (⟨b2q, hb2q_lt⟩ + ⟨(L1 - (b2q - v1) - 1) % L1, Nat.mod_lt _ (by omega)⟩) + 1 := by
      apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_one']
      simp only [Nat.mod_eq_of_lt (by omega : L1 - (b2q - v1) - 1 < L1),
                 Nat.mod_eq_of_lt (by omega : 1 < L1), Nat.mod_add_mod]
      have hsum : b2q + (L1 - (b2q - v1) - 1) + 1 = L1 + v1 := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hv1]
    rw [hnext]; exact hcyc1 _
  let vs := P0 ++ dl ++ Pend
  have hvs_len : vs.length = L1 - 2 := by
    simp only [vs, List.length_append, hP0_len, hdl_len, hPend_len]
    dsimp only [b0, b2q, q] at hb0_ge hb0_le_b2q hb2q_lt ⊢; omega
  have hvs_nd : vs.Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hP0_nd, hdl_nd, ?_⟩, hPend_nd, ?_⟩
    · intro x hx y hy heq; subst heq
      rcases List.mem_cons.mp hx with rfl | hxo2
      · rcases hdl_mem _ hy with ⟨u, hu, hu1, _, h1⟩ | ⟨u, hu, _, _, h2⟩
        · have hfv : v1 = u := congrArg Fin.val (hf1 h1); dsimp only [b0] at hb0_ge; omega
        · exact hdisj _ _ h2
      · obtain ⟨u0, hu0, _, hu0_le, rfl⟩ := ho2_mem _ hxo2
        rcases hdl_mem _ hy with ⟨u, hu, _, _, h1⟩ | ⟨u, hu, hu1, _, h2⟩
        · exact (hdisj _ _ h1.symm).elim
        · have hfv : u0 = u := congrArg Fin.val (add_left_cancel (hf2 h2)); dsimp only [b0] at hu0_le; omega
    · intro x hx y hy heq; subst heq
      obtain ⟨up, hup, hup_rg, rfl⟩ := hPend_mem _ hy
      rcases List.mem_append.mp hx with hxP0 | hxdl
      · rcases List.mem_cons.mp hxP0 with h1 | hxo2
        · have hfv : up = v1 := congrArg Fin.val (hf1 h1); omega
        · obtain ⟨u0, hu0, _, _, h2⟩ := ho2_mem _ hxo2
          exact hdisj _ _ h2
      · rcases hdl_mem _ hxdl with ⟨u, hu, hu1, hu2, h1⟩ | ⟨u, hu, _, _, h2⟩
        · have hfv : up = u := congrArg Fin.val (hf1 h1); dsimp only [b0, b2q] at hb0_ge hu1 hu2; omega
        · exact hdisj _ _ h2
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (P0 ++ dl) Pend
    · apply isChain_append P0 dl hP0_ch hdl_ch
      intro _ hdl_ne; rw [hP0_last, (hdl_end hdl_ne).1]; exact (hb_adj ⟨0, by omega⟩).symm
    · exact hPend_ch
    · intro hne1 _
      rw [hPend_head]
      by_cases hdl0 : dl = []
      · have hq0 : q = 0 := by
          have := congrArg List.length hdl0; simp only [List.length_nil, hdl_len] at this; omega
        have hb2q_eq : b2q = b0 := by dsimp only [b0, b2q]; congr 1; exact Fin.ext (by simp [hq0])
        simp only [hdl0, List.append_nil, hP0_last]
        have hf1_eq : f1 ⟨b2q, hb2q_lt⟩ = f1 ⟨b0, hb_lt ⟨0, by omega⟩⟩ := by congr 1; exact Fin.ext hb2q_eq
        rw [hf1_eq]; exact (hb_adj ⟨0, by omega⟩).symm
      · rw [List.getLast_append_of_ne_nil _ hdl0, (hdl_end hdl0).2]
        exact (hb_adj ⟨2 * q, by omega⟩).symm
  have hvs_wrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne_vs : vs ≠ [] := by intro h; have hl := congrArg List.length h; rw [hvs_len] at hl; simp at hl; omega
    have hlast : vs[vs.length - 1]'(by omega) = Pend.getLast hPend_ne := by
      rw [← List.getLast_eq_getElem hne_vs]
      exact List.getLast_append_of_ne_nil _ hPend_ne
    have hfirst : vs[0]'(by omega) = f1 ⟨v1, hv1⟩ := by
      rw [← List.head_eq_getElem_zero hne_vs]
      simp [vs, P0]
    rw [hlast, hfirst]; exact hPend_last_adj
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hvs_nd hvs_ch hvs_wrap
  rw [hvs_len] at hcyc
  exact hno hcyc

/-- Lemma 1.1(2): Wrapping `O2`-detour (`Delta + 4 <= 2*r <= L2 - 3`). -/
private lemma detour_wrap_O2 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1_lo : 10 ≤ L1) (hL12 : L1 ≤ L2)
    (hDelta_ev : Even (L2 - L1))
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin L2} {r : ℕ} (hr_lo : L2 - L1 + 4 ≤ 2 * r) (hr_hi : 2 * r ≤ L2 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    {v1 : ℕ} (hv1 : v1 < L1) (hv1_adj : G.Adj (f1 ⟨v1, hv1⟩) (f2 (t1 + ⟨v1, by omega⟩))) :
    ((Finset.range L1).filter (fun v =>
      ∃ hv : v < L1, v1 + 2 * r + 1 - L2 ≤ v ∧ v < v1 ∧
        G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card ≤ 2 * r - (L2 - L1) - 4 := by
  by_contra hgt
  push Not at hgt
  rcases hDelta_ev with ⟨dh, hdh⟩
  let S := (Finset.range L1).filter (fun v =>
    ∃ hv : v < L1, v1 + 2 * r + 1 - L2 ≤ v ∧ v < v1 ∧
      G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))
  let q := r - 2 - dh
  have hS_ge : 2 * q + 1 ≤ S.card := by change 2 * r - (L2 - L1) - 4 < S.card at hgt; dsimp only [q]; omega
  let emb := S.orderEmbOfFin rfl
  let b : Fin (2 * q + 1) → ℕ := fun i => emb ⟨i.val, by omega⟩
  have hb_mono : StrictMono b := fun i j hij => emb.strictMono hij
  have hb_mem : ∀ i, b i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl ⟨i.val, by omega⟩
  have hb_lt : ∀ i, b i < L1 := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (hb_mem i)).1
  have hb_lo : ∀ i, v1 + 2 * r + 1 - L2 ≤ b i := fun i => (Finset.mem_filter.mp (hb_mem i)).2.2.1
  have hb_hi : ∀ i, b i < v1 := fun i => (Finset.mem_filter.mp (hb_mem i)).2.2.2.1
  have hb_adj : ∀ i, G.Adj (f1 ⟨b i, hb_lt i⟩) (f2 (t2 + ⟨b i, by have := hb_lt i; omega⟩)) :=
    fun i => (Finset.mem_filter.mp (hb_mem i)).2.2.2.2
  obtain ⟨dl, hdl_len, hdl_nd, hdl_ch, hdl_end, hdl_mem⟩ :=
    exists_detour_list hL12 hf1 hf2 hdisj hcyc1 hcyc2 t2 q b hb_mono hb_lt hb_adj
  let b0 := b ⟨0, by omega⟩
  let b2q := b ⟨2 * q, by omega⟩
  have hb0_lo : v1 + 2 * r + 1 - L2 ≤ b0 := hb_lo ⟨0, by omega⟩
  have hb0_le_b2q : b0 ≤ b2q := by
    by_cases hq0 : q = 0
    · simp [b0, b2q, hq0]
    · exact le_of_lt (hb_mono (Fin.mk_lt_mk.mpr (by omega)))
  have hb2q_lt_v1 : b2q < v1 := hb_hi ⟨2 * q, by omega⟩
  let arcLen := L2 - (v1 - b0) - 2 * r
  have harc_pos : 1 ≤ arcLen := by omega
  have harc_lt : arcLen + 1 < L2 := by omega
  let o2arc : List V := (List.range (arcLen + 1)).map
    (fun s => f2 (t1 + ⟨v1, by omega⟩ + ⟨s % L2, Nat.mod_lt _ (by omega)⟩))
  let P0 : List V := f1 ⟨v1, hv1⟩ :: o2arc
  let Pend : List V := (List.range (v1 - b2q)).map
    (fun s => f1 ⟨(b2q + s) % L1, Nat.mod_lt _ (by omega)⟩)
  have ho2_ne : o2arc ≠ [] := by intro h; have := congrArg List.length h; simp [o2arc] at this
  have hPend_ne : Pend ≠ [] := by intro h; have := congrArg List.length h; simp [Pend] at this; omega
  have hP0_len : P0.length = arcLen + 2 := by simp [P0, o2arc]
  have hPend_len : Pend.length = v1 - b2q := by simp [Pend]
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · intro hmem
      simp only [o2arc, List.mem_map, List.mem_range] at hmem
      obtain ⟨_, _, heq⟩ := hmem; exact hdisj _ _ heq.symm
    · rw [List.nodup_iff_injective_getElem]; intro i j hij
      simp only [o2arc, List.getElem_map, List.getElem_range] at hij
      have hval := congrArg Fin.val (add_left_cancel (hf2 hij))
      have hi : i.val < arcLen + 1 := by have := i.isLt; simp only [o2arc, List.length_map, List.length_range] at this; exact this
      have hj : j.val < arcLen + 1 := by have := j.isLt; simp only [o2arc, List.length_map, List.length_range] at this; exact this
      simp only [Nat.mod_eq_of_lt (by omega : i.val < L2),
                 Nat.mod_eq_of_lt (by omega : j.val < L2)] at hval
      exact Fin.ext hval
  have hPend_nd : Pend.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro i j hij
    simp only [Pend, List.getElem_map, List.getElem_range] at hij
    have hval := congrArg Fin.val (hf1 hij)
    have hi : i.val < v1 - b2q := by have := i.isLt; simp [Pend] at this; exact this
    have hj : j.val < v1 - b2q := by have := j.isLt; simp [Pend] at this; exact this
    simp only [Nat.mod_eq_of_lt (by omega : b2q + i.val < L1),
               Nat.mod_eq_of_lt (by omega : b2q + j.val < L1)] at hval
    exact Fin.ext (by omega)
  have hPend_mem : ∀ w ∈ Pend, ∃ (u : ℕ) (hu : u < L1), b2q ≤ u ∧ u < v1 ∧ w = f1 ⟨u, hu⟩ := by
    intro w hw; simp only [Pend, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    refine ⟨b2q + s, by omega, by omega, by omega, ?_⟩
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have ho2_ch : o2arc.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [o2arc, List.length_map, List.length_range] at hi
    simp only [o2arc, List.getElem_map, List.getElem_range]
    have hstep : t1 + ⟨v1, by omega⟩ + (⟨(i + 1) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) =
        (t1 + ⟨v1, by omega⟩ + ⟨i % L2, Nat.mod_lt _ (by omega)⟩) + 1 := by
      have h1 : (⟨(i + 1) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) =
          ⟨i % L2, Nat.mod_lt _ (by omega)⟩ + 1 := by
        apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : i < L2), Nat.mod_eq_of_lt (by omega : i + 1 < L2)]
        split_ifs <;> omega
      rw [h1, ← add_assoc]
    rw [hstep]; exact hcyc2 _
  have hP0_ch : P0.IsChain G.Adj := by
    change ([f1 ⟨v1, hv1⟩] ++ o2arc).IsChain G.Adj
    apply isChain_append [f1 ⟨v1, hv1⟩] o2arc (List.isChain_singleton _) ho2_ch
    intro _ _
    simp only [List.getLast_singleton]
    rw [List.head_eq_getElem_zero]; simp only [o2arc, List.getElem_map, List.getElem_range, Nat.zero_mod]
    have hz : (⟨0, Nat.mod_lt 0 (by omega)⟩ : Fin L2) = 0 := Fin.ext rfl
    rw [hz, add_zero]; exact hv1_adj
  have hPend_ch : Pend.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [Pend, List.length_map, List.length_range] at hi
    simp only [Pend, List.getElem_map, List.getElem_range]
    have hstep : (⟨(b2q + (i + 1)) % L1, Nat.mod_lt _ (by omega)⟩ : Fin L1) =
        ⟨(b2q + i) % L1, Nat.mod_lt _ (by omega)⟩ + 1 := by
      apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
      simp only [Nat.mod_eq_of_lt (by omega : b2q + i < L1),
                 Nat.mod_eq_of_lt (by omega : b2q + (i + 1) < L1)]
      split_ifs <;> omega
    rw [hstep]; exact hcyc1 _
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 (t2 + ⟨b0, by omega⟩) := by
    simp only [P0, List.getLast_cons ho2_ne]
    rw [List.getLast_eq_getElem]; simp only [o2arc, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    congr 1
    have harc_lt2 : arcLen + 1 - 1 < L2 := by omega
    apply Fin.ext
    rw [Fin.val_add, Fin.val_add, Fin.val_add, show t1.val = (t2.val + 2 * r) % L2 from by rw [ht_eq, Fin.val_add]]
    simp only [Nat.mod_add_mod, Nat.mod_eq_of_lt harc_lt2]
    have hsum : t2.val + 2 * r + v1 + (arcLen + 1 - 1) = L2 + (t2.val + b0) := by dsimp only [arcLen]; omega
    rw [hsum, Nat.add_mod_left]
  have hPend_head : Pend.head hPend_ne = f1 ⟨b2q, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [Pend, List.getElem_map, List.getElem_range, add_zero]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hPend_last_adj : G.Adj (Pend.getLast hPend_ne) (f1 ⟨v1, hv1⟩) := by
    rw [List.getLast_eq_getElem]; simp only [Pend, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    have hnext : (⟨v1, hv1⟩ : Fin L1) = ⟨(b2q + (v1 - b2q - 1)) % L1, Nat.mod_lt _ (by omega)⟩ + 1 := by
      apply Fin.ext; symm; rw [fin_val_add_one (by omega)]
      simp only [Nat.mod_eq_of_lt (by omega : b2q + (v1 - b2q - 1) < L1)]
      split_ifs <;> omega
    rw [hnext]; exact hcyc1 _
  let vs := P0 ++ dl ++ Pend
  have hvs_len : vs.length = L1 - 2 := by
    simp only [vs, List.length_append, hP0_len, hdl_len, hPend_len]
    dsimp only [arcLen, b0, b2q, q] at hb0_lo hb0_le_b2q hb2q_lt_v1 harc_pos ⊢; omega
  have hvs_nd : vs.Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hP0_nd, hdl_nd, ?_⟩, hPend_nd, ?_⟩
    · intro x hx y hy heq; subst heq
      rcases List.mem_cons.mp hx with rfl | hxo2
      · rcases hdl_mem _ hy with ⟨u, hu, _, hu2, h1⟩ | ⟨u, hu, _, _, h2⟩
        · have hfv : v1 = u := congrArg Fin.val (hf1 h1); dsimp only [b2q] at hb2q_lt_v1 hu2; omega
        · exact hdisj _ _ h2
      · simp only [o2arc, List.mem_map, List.mem_range] at hxo2
        obtain ⟨s, hs, hxo2_eq⟩ := hxo2
        rcases hdl_mem _ hy with ⟨u, hu, _, _, h1⟩ | ⟨u, hu, hu1, hu2, h2⟩
        · exact (hdisj _ _ (h1.symm.trans hxo2_eq.symm)).elim
        · have hv1_lt2 : v1 < L2 := by omega
          have hs_lt2 : s < L2 := by omega
          have heq2 : t1 + ⟨v1, hv1_lt2⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩ = t2 + ⟨u, hu⟩ :=
            hf2 (hxo2_eq.trans h2)
          have h2r_lt2 : 2 * r < L2 := by omega
          have heq2' : t2 + (⟨2 * r, h2r_lt2⟩ + (⟨v1, hv1_lt2⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩)) = t2 + ⟨u, hu⟩ := by
            have h1 : t2 + (⟨2 * r, h2r_lt2⟩ + (⟨v1, hv1_lt2⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩)) =
                t1 + ⟨v1, hv1_lt2⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩ := by
              apply Fin.ext
              rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add,
                  show t1.val = (t2.val + 2 * r) % L2 from by rw [ht_eq, Fin.val_add]]
              simp only [Nat.mod_add_mod, Nat.add_mod_mod]
              congr 1; omega
            exact h1.trans heq2
          have hcanc := add_left_cancel heq2'
          have hval : (2 * r + (v1 + s % L2) % L2) % L2 = u := congrArg Fin.val hcanc
          simp only [Nat.mod_eq_of_lt hs_lt2, Nat.add_mod_mod] at hval
          have hsum_hi : 2 * r + (v1 + s) ≤ L2 + b0 := by dsimp only [arcLen] at hs; omega
          have hsum_lo : v1 + 2 * r ≤ 2 * r + (v1 + s) := by omega
          by_cases hwrap : 2 * r + (v1 + s) < L2
          · rw [Nat.mod_eq_of_lt hwrap] at hval; dsimp only [b0, b2q] at hu1 hu2 hb2q_lt_v1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            dsimp only [b0, b2q] at hu1 hu2 hb2q_lt_v1; omega
    · intro x hx y hy heq; subst heq
      obtain ⟨up, hup, hup1, hup2, rfl⟩ := hPend_mem _ hy
      rcases List.mem_append.mp hx with hxP0 | hxdl
      · rcases List.mem_cons.mp hxP0 with h1 | hxo2
        · have hfv : up = v1 := congrArg Fin.val (hf1 h1); omega
        · simp only [o2arc, List.mem_map, List.mem_range] at hxo2
          obtain ⟨_, _, h2⟩ := hxo2; exact hdisj _ _ h2.symm
      · rcases hdl_mem _ hxdl with ⟨u, hu, _, hu2, h1⟩ | ⟨u, hu, _, _, h2⟩
        · have hfv : up = u := congrArg Fin.val (hf1 h1); dsimp only [b2q] at hup1 hu2; omega
        · exact hdisj _ _ h2
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (P0 ++ dl) Pend
    · apply isChain_append P0 dl hP0_ch hdl_ch
      intro _ hdl_ne; rw [hP0_last, (hdl_end hdl_ne).1]; exact (hb_adj ⟨0, by omega⟩).symm
    · exact hPend_ch
    · intro hne1 _
      rw [hPend_head]
      by_cases hdl0 : dl = []
      · have hq0 : q = 0 := by
          have := congrArg List.length hdl0; simp only [List.length_nil, hdl_len] at this; omega
        have hb2q_eq : b2q = b0 := by dsimp only [b0, b2q]; congr 1; exact Fin.ext (by simp [hq0])
        simp only [hdl0, List.append_nil, hP0_last]
        have hf1_eq : f1 ⟨b2q, by omega⟩ = f1 ⟨b0, hb_lt ⟨0, by omega⟩⟩ := by congr 1; exact Fin.ext hb2q_eq
        rw [hf1_eq]; exact (hb_adj ⟨0, by omega⟩).symm
      · rw [List.getLast_append_of_ne_nil _ hdl0, (hdl_end hdl0).2]
        exact (hb_adj ⟨2 * q, by omega⟩).symm
  have hvs_wrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne_vs : vs ≠ [] := by intro h; have hl := congrArg List.length h; rw [hvs_len] at hl; simp at hl; omega
    have hlast : vs[vs.length - 1]'(by omega) = Pend.getLast hPend_ne := by
      rw [← List.getLast_eq_getElem hne_vs]; exact List.getLast_append_of_ne_nil _ hPend_ne
    have hfirst : vs[0]'(by omega) = f1 ⟨v1, hv1⟩ := by
      rw [← List.head_eq_getElem_zero hne_vs]; simp [vs, P0]
    rw [hlast, hfirst]; exact hPend_last_adj
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hvs_nd hvs_ch hvs_wrap
  rw [hvs_len] at hcyc
  exact hno hcyc

/-- Simultaneous 1-Pivot exclusion (`x_j > 0 -> x_i <= 6*r - Delta - 7`) in the forward direction. -/
private lemma one_pivot_dir {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1_lo : 50 ≤ L1) (hL12 : L1 ≤ L2)
    (hDelta_ev : Even (L2 - L1)) (hDelta_hi : L2 - L1 ≤ 10)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin L2} {r : ℕ} (hr_lo : L2 - L1 + 4 ≤ 2 * r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h1ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card ≤
      6 * r - (L2 - L1) - 7 := by
  obtain ⟨v1, hv1_mem⟩ := h1ne
  have hv1 : v1 < L1 := Finset.mem_range.mp (Finset.mem_filter.mp hv1_mem).1
  have hv1_adj : G.Adj (f1 ⟨v1, hv1⟩) (f2 (t1 + ⟨v1, by omega⟩)) := (Finset.mem_filter.mp hv1_mem).2.2
  let D2 := (Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))
  let lo := v1 + 2 * r + 1 - L2
  let S_pre := Finset.range lo
  let S_wrap := (Finset.range L1).filter (fun v =>
    ∃ hv : v < L1, lo ≤ v ∧ v < v1 ∧ G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))
  let S_mid := Finset.Ico v1 (min L1 (v1 + 2 * r + 1))
  let S_post := (Finset.range L1).filter (fun v =>
    ∃ hv : v < L1, v1 + 2 * r + 1 ≤ v ∧ G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))
  have hsub : D2 ⊆ ((S_pre ∪ S_wrap) ∪ S_mid) ∪ S_post := by
    intro v hv
    have hvL1 : v < L1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    have hvadj := (Finset.mem_filter.mp hv).2.2
    by_cases h1 : v < lo
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr h1)))
    · by_cases h2 : v < v1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvL1, hvL1, by omega, h2, hvadj⟩)))
      · by_cases h3 : v < v1 + 2 * r + 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvL1, hvL1, by omega, hvadj⟩)
  have hc_sub : D2.card ≤ S_pre.card + S_wrap.card + S_mid.card + S_post.card := by
    calc D2.card ≤ (((S_pre ∪ S_wrap) ∪ S_mid) ∪ S_post).card := Finset.card_le_card hsub
      _ ≤ ((S_pre ∪ S_wrap) ∪ S_mid).card + S_post.card := Finset.card_union_le _ _
      _ ≤ (S_pre ∪ S_wrap).card + S_mid.card + S_post.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ S_pre.card + S_wrap.card + S_mid.card + S_post.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have h_wrap := detour_wrap_O2 (by omega) hL12 hDelta_ev hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo (by omega) ht_eq hv1 hv1_adj
  have h_post := detour_nonwrap_O1 (by omega) hL12 hf1 hf2 hdisj hcyc1 hcyc2 hno (by omega) hr_hi ht_eq hv1 hv1_adj
  have h_pre : S_pre.card = lo := Finset.card_range lo
  have h_mid : S_mid.card = min L1 (v1 + 2 * r + 1) - v1 := Nat.card_Ico _ _
  change D2.card ≤ 6 * r - (L2 - L1) - 7
  change S_wrap.card ≤ 2 * r - (L2 - L1) - 4 at h_wrap
  change S_post.card ≤ 2 * r - 4 at h_post
  by_cases hbig : v1 + 2 * r < L2
  · have hlo0 : lo = 0 := by dsimp only [lo]; omega
    omega
  · have hpost0 : S_post.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v hv => by
      have hvL1 := Finset.mem_range.mp hv; rintro ⟨_, hge, _⟩; omega))
    dsimp only [lo] at h_pre
    omega

/-- Cycle reversal flips `(t1 - t2)` to `(t2' - t1') = 2*r` and preserves diagonal sizes. -/
private lemma one_pivot_rev {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1_lo : 50 ≤ L1) (hL12 : L1 ≤ L2)
    (hDelta_ev : Even (L2 - L1)) (hDelta_hi : L2 - L1 ≤ 10)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin L2} {r : ℕ} (hr_lo : L2 - L1 + 4 ≤ 2 * r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h2ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).card ≤
      6 * r - (L2 - L1) - 7 := by
  let r1 : Fin L1 → V := fun i => f1 (⟨L1 - 1, by omega⟩ - i)
  let r2 : Fin L2 → V := fun j => f2 (⟨L2 - 1, by omega⟩ - j)
  have hr1_inj : Function.Injective r1 := fun a b h => sub_right_inj.mp (hf1 h)
  have hr2_inj : Function.Injective r2 := fun a b h => sub_right_inj.mp (hf2 h)
  have hr_disj : ∀ i j, r1 i ≠ r2 j := fun i j => hdisj _ _
  have hr1_cyc : ∀ i : Fin L1, G.Adj (r1 i) (r1 (i + 1)) := by
    intro i; simp only [r1]
    have : (⟨L1 - 1, by omega⟩ : Fin L1) - i = (⟨L1 - 1, by omega⟩ - (i + 1)) + 1 := by abel
    rw [this]; exact (hcyc1 _).symm
  have hr2_cyc : ∀ j : Fin L2, G.Adj (r2 j) (r2 (j + 1)) := by
    intro j; simp only [r2]
    have : (⟨L2 - 1, by omega⟩ : Fin L2) - j = (⟨L2 - 1, by omega⟩ - (j + 1)) + 1 := by abel
    rw [this]; exact (hcyc2 _).symm
  let deltaF : Fin L2 := ⟨L2 - L1, by omega⟩
  let t1' : Fin L2 := deltaF - t1
  let t2' : Fin L2 := deltaF - t2
  have ht'_eq : t2' = t1' + ⟨2 * r, by omega⟩ := by
    simp only [t1', t2', ht_eq]; abel
  have hrev_bij : ∀ (t : Fin L2),
      ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))).card =
      ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 ((deltaF - t) + ⟨v, by omega⟩)))).card := by
    intro t
    refine Finset.card_bij (fun v _ => L1 - 1 - v) ?_ ?_ ?_
    · intro v hv
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      have h1' : (⟨L1 - 1, by omega⟩ : Fin L1) - ⟨L1 - 1 - v, by omega⟩ = ⟨v, hvL1⟩ := by
        symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show (L1 - 1 - v) + v = L1 - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      have h2' : (⟨L2 - 1, by omega⟩ : Fin L2) - ((deltaF - t) + ⟨L1 - 1 - v, by omega⟩) = t + ⟨v, by omega⟩ := by
        have hsum1 : (L2 - L1) + (L1 - 1 - v) < L2 := by omega
        have hsum2 : ((L2 - L1) + (L1 - 1 - v)) + v < L2 := by omega
        have : (⟨L2 - 1, by omega⟩ : Fin L2) = deltaF + ⟨L1 - 1 - v, by omega⟩ + ⟨v, by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF]
          rw [Nat.mod_eq_of_lt hsum1, Nat.mod_eq_of_lt hsum2]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2']; exact hadj
    · intro a ha b hb hab
      have haL := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbL := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
    · intro v' hv'
      have hv'L := Finset.mem_range.mp (Finset.mem_filter.mp hv').1
      have hadj := (Finset.mem_filter.mp hv').2.2
      refine ⟨L1 - 1 - v', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
      have h1' : (⟨L1 - 1, by omega⟩ : Fin L1) - ⟨v', hv'L⟩ = ⟨L1 - 1 - v', by omega⟩ := by
        symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show v' + (L1 - 1 - v') = L1 - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      have h2' : (⟨L2 - 1, by omega⟩ : Fin L2) - ((deltaF - t) + ⟨v', by omega⟩) = t + ⟨L1 - 1 - v', by omega⟩ := by
        have hsum1 : (L2 - L1) + v' < L2 := by omega
        have hsum2 : ((L2 - L1) + v') + (L1 - 1 - v') < L2 := by omega
        have : (⟨L2 - 1, by omega⟩ : Fin L2) = deltaF + ⟨v', by omega⟩ + ⟨L1 - 1 - v', by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF]
          rw [Nat.mod_eq_of_lt hsum1, Nat.mod_eq_of_lt hsum2]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2'] at hadj; exact hadj
  rw [hrev_bij t1]
  have h2ne' : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 (t2' + ⟨v, by omega⟩)))).Nonempty := by
    rw [← Finset.card_pos, ← hrev_bij t2]; exact Finset.card_pos.mpr h2ne
  exact one_pivot_dir hL1_lo hL12 hDelta_ev hDelta_hi hr1_inj hr2_inj hr_disj hr1_cyc hr2_cyc hno hr_lo hr_hi ht'_eq h2ne'

/-- Discrete greedy peak extraction on `Fin L2`. -/
private lemma greedy_peak_sum_bound {L1 L2 : ℕ} [NeZero L2]
    (hL1_lo : 50 ≤ L1) (hL12 : L1 ≤ L2) (hDelta_ev : Even (L2 - L1)) (hDelta_hi : L2 - L1 ≤ 10)
    (x : Fin L2 → ℕ) (hx_le : ∀ i, x i ≤ L1)
    (hpivot : ∀ i j : Fin L2, ∀ r : ℕ,
      (L2 - L1) / 2 + 2 ≤ r → r ≤ (L2 - 1) / 2 →
      ((i - j).val = r ∨ (j - i).val = r) →
      6 * r - (L2 - L1) - 6 ≤ x i → x j = 0) :
    ∑ i : Fin L2, x i ≤ (4 * (L2 - L1) + 12) * L2 := by
  let Delta := L2 - L1
  let k0 := Delta / 2 + 1
  let T := 2 * Delta + 6
  let R : ℕ → ℕ := fun M => (M + Delta + 6) / 6
  have hceil_floor : ∀ A B : ℕ, (A + 1) / 2 + B / 2 ≤ max A B := by intro A B; omega
  have hgreedy : ∀ (m : ℕ) (S : Finset (Fin L2)), S.card ≤ m →
      ∃ (P : Finset (Fin L2)),
        (∀ p ∈ P, p ∈ S ∧ T ≤ x p) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
          max (R (x p)) (R (x q)) + 1 ≤ min (p - q).val (q - p).val) ∧
        (∀ v ∈ S, (∃ p ∈ P, min (p - v).val (v - p).val ≤ k0 ∧ x v ≤ x p) ∨
          (x v < T ∧ ∀ p ∈ P, R (x p) + 1 ≤ min (p - v).val (v - p).val ∨ x v = 0)) := by
    intro m
    induction m with
    | zero =>
      intro S hS
      have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h0; exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro S hS
      let heavy := S.filter (fun v => T ≤ x v)
      by_cases hne : heavy.Nonempty
      · obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image heavy x hne
        have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
        have hpT : T ≤ x p := (Finset.mem_filter.mp hp_mem).2
        let Cl := S.filter (fun v => min (p - v).val (v - p).val ≤ k0)
        let S' := S \ Cl
        have hpCl : p ∈ Cl := Finset.mem_filter.mpr ⟨hpS, by simp⟩
        have hS'_lt : S'.card ≤ m := by
          have hsub : S' ⊆ S.erase p := fun v hv =>
            Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ hpCl), (Finset.mem_sdiff.mp hv).1⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hpS] at this; omega
        obtain ⟨P', hP'_mem, hP'_sep, hP'_cov⟩ := ih S' hS'_lt
        have hR_le_half : ∀ M, M ≤ L1 → R M ≤ (L2 - 1) / 2 := fun M hM => by
          dsimp only [R, Delta]; omega
        have hp_sep_S' : ∀ v ∈ S', 0 < x v → R (x p) + 1 ≤ min (p - v).val (v - p).val := by
          intro v hvS' hxv_pos
          have hvNotCl : ¬ min (p - v).val (v - p).val ≤ k0 := fun h =>
            (Finset.mem_sdiff.mp hvS').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvS').1, h⟩)
          by_contra hlt
          push Not at hlt
          let r := min (p - v).val (v - p).val
          have hr_lo : k0 + 1 ≤ r := by omega
          have hr_hi : r ≤ (L2 - 1) / 2 := le_trans (by omega : r ≤ R (x p)) (hR_le_half (x p) (hx_le p))
          have hdir : (p - v).val = r ∨ (v - p).val = r := (min_choice _ _).imp Eq.symm Eq.symm
          have h6r : 6 * r - Delta - 6 ≤ x p := by dsimp only [R, Delta] at hlt ⊢; omega
          have hxz := hpivot p v r hr_lo hr_hi hdir h6r
          omega
        refine ⟨insert p P', ?_, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact ⟨hpS, hpT⟩
          · exact ⟨(Finset.mem_sdiff.mp (hP'_mem q hq').1).1, (hP'_mem q hq').2⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with hap | ha' <;>
          rcases Finset.mem_insert.mp hb with hbp | hb'
          · exact absurd (hap.trans hbp.symm) hab
          · rw [hap]
            have hbS' := (hP'_mem b hb').1
            have hb_le : x b ≤ x p := hp_max b (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbS').1, (hP'_mem b hb').2⟩)
            have hR_mono : R (x b) ≤ R (x p) := by dsimp only [R]; omega
            have hsep := hp_sep_S' b hbS' (by have := (hP'_mem b hb').2; dsimp only [T] at this; omega)
            rw [max_eq_left hR_mono]; exact hsep
          · rw [hbp]
            have haS' := (hP'_mem a ha').1
            have ha_le : x a ≤ x p := hp_max a (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haS').1, (hP'_mem a ha').2⟩)
            have hR_mono : R (x a) ≤ R (x p) := by dsimp only [R]; omega
            have hsep := hp_sep_S' a haS' (by have := (hP'_mem a ha').2; dsimp only [T] at this; omega)
            rw [max_eq_right hR_mono, min_comm]; exact hsep
          · exact hP'_sep a ha' b hb' hab
        · intro v hvS
          by_cases hvCl : min (p - v).val (v - p).val ≤ k0
          · left
            have hxv_le : x v ≤ x p := by
              by_cases hvT : T ≤ x v
              · exact hp_max v (Finset.mem_filter.mpr ⟨hvS, hvT⟩)
              · omega
            exact ⟨p, Finset.mem_insert_self _ _, hvCl, hxv_le⟩
          · have hvS' : v ∈ S' := Finset.mem_sdiff.mpr ⟨hvS, fun h => hvCl (Finset.mem_filter.mp h).2⟩
            rcases hP'_cov v hvS' with ⟨q, hqP', hq_dist, hq_le⟩ | ⟨hxv_lt, hxv_far⟩
            · left; exact ⟨q, Finset.mem_insert_of_mem hqP', hq_dist, hq_le⟩
            · right; refine ⟨hxv_lt, fun q hq => ?_⟩
              rcases Finset.mem_insert.mp hq with rfl | hq'
              · by_cases h0 : x v = 0
                · exact Or.inr h0
                · exact Or.inl (hp_sep_S' v hvS' (by omega))
              · exact hxv_far q hq'
      · refine ⟨∅, by simp, by simp, ?_⟩
        intro v hvS; right
        have hlt : x v < T := by
          by_contra hge; push Not at hge
          exact hne ⟨v, Finset.mem_filter.mpr ⟨hvS, hge⟩⟩
        exact ⟨hlt, by simp⟩
  obtain ⟨P, hP_mem, hP_sep, hP_cov⟩ := hgreedy L2 Finset.univ (by simp)
  let I : Fin L2 → Finset (Fin L2) := fun p => Finset.univ.filter (fun v => min (p - v).val (v - p).val ≤ k0 ∧ x v ≤ x p)
  let J : Fin L2 → Finset (Fin L2) := fun p =>
    (Finset.range (R (x p) + 1)).image (fun s => p - ⟨R (x p) / 2, by dsimp only [R, Delta]; have := hx_le p; omega⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩)
  let U : Finset (Fin L2) := Finset.univ.filter (fun v => (∀ p ∈ P, v ∉ I p) ∧ 0 < x v)
  have hJ_card : ∀ p ∈ P, (J p).card = R (x p) + 1 := by
    intro p hp
    have hRlt : R (x p) + 1 ≤ L2 := by dsimp only [R, Delta]; have := hx_le p; omega
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have hv := congrArg Fin.val (add_left_cancel hab)
      simp only [Nat.mod_eq_of_lt (by omega : a < L2), Nat.mod_eq_of_lt (by omega : b < L2)] at hv
      exact hv
  have hJ_side : ∀ p ∈ P, ∀ z ∈ J p,
      (p - z).val ≤ R (x p) / 2 ∨ (z - p).val ≤ (R (x p) + 1) / 2 := by
    intro p hp z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hs' := Finset.mem_range.mp hs
    have hRlt : R (x p) < L2 := by dsimp only [R, Delta]; have := hx_le p; omega
    let f2 := R (x p) / 2
    have hsm : (⟨s % L2, Nat.mod_lt s (by omega)⟩ : Fin L2) = ⟨s, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hsm]
    by_cases hle : s ≤ f2
    · left
      have hsub : p - (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) = ⟨f2 - s, by omega⟩ := by
        have h1 : p - (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) = ⟨f2, by omega⟩ - ⟨s, by omega⟩ := by abel
        rw [h1]; symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show s + (f2 - s) = f2 by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; simp only; omega
    · right
      have hsub : (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) - p = ⟨s - f2, by omega⟩ := by
        have h1 : (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) - p = ⟨s, by omega⟩ - ⟨f2, by omega⟩ := by abel
        rw [h1]; symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show f2 + (s - f2) = s by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; simp only; omega
  have htri : ∀ a b c : Fin L2, (a - b).val ≤ (a - c).val + (c - b).val := by
    intro a b c; rw [show a - b = (a - c) + (c - b) by abel, Fin.val_add]; exact Nat.mod_le _ _
  have hJ_disj : (P : Set (Fin L2)).PairwiseDisjoint J := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzp hzq
    have hsep := hP_sep p hp q hq hpq
    rcases hJ_side p hp z hzp with hpL | hpR <;> rcases hJ_side q hq z hzq with hqL | hqR
    · by_cases hle : (p - z).val ≤ (q - z).val
      · have h1 : (q - p).val ≤ (q - z).val := by
          rw [show q - p = (q - z) - (p - z) by abel, Fin.val_sub]
          have := (p - z).isLt; have := (q - z).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ R (x q) / 2 := le_trans (min_le_right _ _) (le_trans h1 hqL)
        omega
      · have h1 : (p - q).val ≤ (p - z).val := by
          rw [show p - q = (p - z) - (q - z) by abel, Fin.val_sub]
          have := (p - z).isLt; have := (q - z).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ R (x p) / 2 := le_trans (min_le_left _ _) (le_trans h1 hpL)
        omega
    · have h1 := htri p q z; have h2 := hceil_floor (R (x q)) (R (x p))
      have : min (p - q).val (q - p).val ≤ max (R (x p)) (R (x q)) := by
        have := min_le_left (p - q).val (q - p).val; omega
      omega
    · have h1 := htri q p z; have h2 := hceil_floor (R (x p)) (R (x q))
      have : min (p - q).val (q - p).val ≤ max (R (x p)) (R (x q)) := by
        have := min_le_right (p - q).val (q - p).val; omega
      omega
    · by_cases hle : (z - p).val ≤ (z - q).val
      · have h1 : (p - q).val ≤ (z - q).val := by
          rw [show p - q = (z - q) - (z - p) by abel, Fin.val_sub]
          have := (z - p).isLt; have := (z - q).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ (R (x q) + 1) / 2 := le_trans (min_le_left _ _) (le_trans h1 hqR)
        omega
      · have h1 : (q - p).val ≤ (z - p).val := by
          rw [show q - p = (z - p) - (z - q) by abel, Fin.val_sub]
          have := (z - p).isLt; have := (z - q).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ (R (x p) + 1) / 2 := le_trans (min_le_right _ _) (le_trans h1 hpR)
        omega
  have hUJ_disj : Disjoint U (P.biUnion J) := by
    rw [Finset.disjoint_left]
    intro v hvU hvJ
    obtain ⟨p, hpP, hvJp⟩ := Finset.mem_biUnion.mp hvJ
    have hv_notI : ∀ q ∈ P, v ∉ I q := (Finset.mem_filter.mp hvU).2.1
    have hv_pos : 0 < x v := (Finset.mem_filter.mp hvU).2.2
    rcases hP_cov v (Finset.mem_univ v) with ⟨q, hqP, hq_dist, hq_le⟩ | ⟨_, hfar⟩
    · exact hv_notI q hqP (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hq_dist, hq_le⟩)
    · rcases hfar p hpP with hdist | h0
      · rcases hJ_side p hpP v hvJp with hL | hR
        · have : min (p - v).val (v - p).val ≤ R (x p) / 2 := le_trans (min_le_left _ _) hL; omega
        · have : min (p - v).val (v - p).val ≤ (R (x p) + 1) / 2 := le_trans (min_le_right _ _) hR; omega
      · omega
  have hpack : U.card + ∑ p ∈ P, (R (x p) + 1) ≤ L2 := by
    have h1 := Finset.card_le_univ (U ∪ P.biUnion J)
    rw [Finset.card_union_of_disjoint hUJ_disj, Finset.card_biUnion hJ_disj, Fintype.card_fin] at h1
    have h2 : ∑ p ∈ P, (J p).card = ∑ p ∈ P, (R (x p) + 1) := Finset.sum_congr rfl hJ_card
    omega
  -- Cluster weight bound via the k0 pairs {p - (k0 - j), p + (j + 1)} at distance k0 + 1!
  have hcl_bound : ∀ p ∈ P, ∑ v ∈ I p, x v ≤ (4 * Delta + 12) * (R (x p) + 1) := by
    intro p hpP
    have hpT : T ≤ x p := (hP_mem p hpP).2
    let M := x p
    let leftV : ℕ → Fin L2 := fun j => p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩
    let rightV : ℕ → Fin L2 := fun j => p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩
    have hI_sub : I p ⊆ insert p (((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)) := by
      intro v hv
      have hv_d := (Finset.mem_filter.mp hv).2.1
      by_cases hvp : v = p
      · exact hvp ▸ Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rcases le_total (p - v).val (v - p).val with hL | hR
        · rw [min_eq_left hL] at hv_d
          have hpos : 1 ≤ (p - v).val := by
            by_contra h0; exact hvp (sub_eq_zero.mp (Fin.ext (by change (p - v).val = 0; omega))).symm
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨k0 - (p - v).val, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [leftV]
          have h1 : (⟨(k0 - (k0 - (p - v).val)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = p - v := by
            apply Fin.ext; change (k0 - (k0 - (p - v).val)) % L2 = (p - v).val
            rw [show k0 - (k0 - (p - v).val) = (p - v).val by omega, Nat.mod_eq_of_lt (p - v).isLt]
          rw [h1]; abel
        · rw [min_eq_right hR] at hv_d
          have hpos : 1 ≤ (v - p).val := by
            by_contra h0; exact hvp (sub_eq_zero.mp (Fin.ext (by change (v - p).val = 0; omega)))
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨(v - p).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [rightV]
          have h1 : (⟨((v - p).val - 1 + 1) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = v - p := by
            apply Fin.ext; change ((v - p).val - 1 + 1) % L2 = (v - p).val
            rw [show (v - p).val - 1 + 1 = (v - p).val by omega, Nat.mod_eq_of_lt (v - p).isLt]
          rw [h1]; abel
    let fcap : Fin L2 → ℕ := fun v => min (x v) M
    have hsum_I : ∑ v ∈ I p, x v ≤ M + ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j)) := by
      have h1 : ∑ v ∈ I p, x v = ∑ v ∈ I p, fcap v :=
        Finset.sum_congr rfl (fun v hv => by
          have hle : x v ≤ M := (Finset.mem_filter.mp hv).2.2
          simp [fcap, hle])
      rw [h1]
      have h2 := Finset.sum_le_sum_of_subset (f := fcap) hI_sub
      have h3 : ∑ v ∈ insert p (((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)), fcap v ≤
          fcap p + ∑ v ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV), fcap v := by
        by_cases hmem : p ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)
        · rw [Finset.insert_eq_of_mem hmem]; omega
        · rw [Finset.sum_insert hmem]
      have h4 : ∑ v ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV), fcap v ≤
          (∑ v ∈ (Finset.range k0).image leftV, fcap v) + (∑ v ∈ (Finset.range k0).image rightV, fcap v) :=
        sum_union_le_nat _ _ fcap
      have h5 : ∑ v ∈ (Finset.range k0).image leftV, fcap v ≤ ∑ j ∈ Finset.range k0, fcap (leftV j) :=
        Finset.sum_image_le_of_nonneg (f := fcap) (fun _ _ => Nat.zero_le _)
      have h6 : ∑ v ∈ (Finset.range k0).image rightV, fcap v ≤ ∑ j ∈ Finset.range k0, fcap (rightV j) :=
        Finset.sum_image_le_of_nonneg (f := fcap) (fun _ _ => Nat.zero_le _)
      rw [Finset.sum_add_distrib]
      have hfp : fcap p = M := by simp [fcap, M]
      omega
    have hpair_le : ∀ j ∈ Finset.range k0, fcap (leftV j) + fcap (rightV j) ≤ M + (2 * Delta + 5) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hdist : (rightV j - leftV j).val = k0 + 1 := by
        have hsub : rightV j - leftV j = ⟨k0 + 1, by dsimp only [k0, Delta]; omega⟩ := by
          simp only [rightV, leftV]
          have h1 : p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ - (p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩) =
              ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ + ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩ := by abel
          have hj1 : j + 1 < L2 := by dsimp only [k0, Delta] at hj' ⊢; omega
          have hj2 : k0 - j < L2 := by dsimp only [k0, Delta] at hj' ⊢; omega
          have hjk : k0 + 1 < L2 := by dsimp only [k0, Delta]; omega
          rw [h1]; apply Fin.ext; rw [Fin.val_add]; simp only
          rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2,
              show j + 1 + (k0 - j) = k0 + 1 by omega, Nat.mod_eq_of_lt hjk]
        rw [hsub]
      by_cases hL : T ≤ x (leftV j)
      · have hR0 : x (rightV j) = 0 :=
          hpivot (leftV j) (rightV j) (k0 + 1) (by dsimp only [k0, Delta]; omega) (by dsimp only [k0, Delta]; omega)
            (Or.inr hdist) (by rcases hDelta_ev with ⟨dh, hdh⟩; dsimp only [k0, Delta, T] at hL ⊢; omega)
        simp only [fcap, hR0, Nat.zero_min, add_zero]; omega
      · by_cases hR : T ≤ x (rightV j)
        · have hL0 : x (leftV j) = 0 :=
            hpivot (rightV j) (leftV j) (k0 + 1) (by dsimp only [k0, Delta]; omega) (by dsimp only [k0, Delta]; omega)
              (Or.inl hdist) (by rcases hDelta_ev with ⟨dh, hdh⟩; dsimp only [k0, Delta, T] at hR ⊢; omega)
          simp only [fcap, hL0, Nat.zero_min, zero_add]; omega
        · simp only [fcap]; dsimp only [T] at hL hR hpT; omega
    have hsum_pairs : ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j)) ≤ k0 * (M + (2 * Delta + 5)) := by
      calc ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j))
          ≤ ∑ _j ∈ Finset.range k0, (M + (2 * Delta + 5)) := Finset.sum_le_sum hpair_le
        _ = k0 * (M + (2 * Delta + 5)) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h6R : M + Delta + 7 ≤ 6 * (R M + 1) := by dsimp only [R]; omega
    rcases hDelta_ev with ⟨dh, hdh⟩
    have hk0_eq : k0 = dh + 1 := by dsimp only [k0, Delta]; omega
    have hD_eq : Delta = 2 * dh := by dsimp only [Delta]; omega
    have halg : 6 * (M + k0 * (M + (2 * Delta + 5))) ≤ 6 * ((4 * Delta + 12) * (R M + 1)) := by
      have hM_lo : 4 * dh + 6 ≤ M := by dsimp only [T, Delta] at hpT; omega
      nlinarith
    have hM_le : M + k0 * (M + (2 * Delta + 5)) ≤ (4 * Delta + 12) * (R M + 1) := by omega
    have hfin : ∑ v ∈ I p, x v ≤ (4 * Delta + 12) * (R M + 1) := by omega
    exact hfin
  -- Final sum over Fin L2: every nonzero v ∈ U ∪ P.biUnion I!
  have hU_le : ∑ v ∈ U, x v ≤ U.card * (4 * Delta + 12) := by
    calc ∑ v ∈ U, x v ≤ ∑ _v ∈ U, (4 * Delta + 12) := Finset.sum_le_sum (fun v hv => by
          have hv_notI := (Finset.mem_filter.mp hv).2.1
          rcases hP_cov v (Finset.mem_univ v) with ⟨q, hqP, hq_d, hq_le⟩ | ⟨hlt, _⟩
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hq_d, hq_le⟩) (hv_notI q hqP)
          · dsimp only [T] at hlt; omega)
      _ = U.card * (4 * Delta + 12) := by rw [Finset.sum_const, smul_eq_mul]
  have hcov_all : (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v) ⊆ U ∪ P.biUnion I := by
    intro v hv
    have hv_pos := (Finset.mem_filter.mp hv).2
    by_cases hI : ∃ p ∈ P, v ∈ I p
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr hI)
    · push Not at hI
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hI, hv_pos⟩)
  have htot : ∑ v : Fin L2, x v = ∑ v ∈ (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v), x v := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun v _ => ?_); split_ifs <;> omega
  have htot_le : ∑ v : Fin L2, x v ≤ (∑ v ∈ U, x v) + ∑ p ∈ P, ∑ v ∈ I p, x v := by
    rw [htot]
    calc ∑ v ∈ (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v), x v
        ≤ ∑ v ∈ U ∪ P.biUnion I, x v := Finset.sum_le_sum_of_subset hcov_all
      _ ≤ (∑ v ∈ U, x v) + ∑ v ∈ P.biUnion I, x v := sum_union_le_nat _ _ _
      _ ≤ (∑ v ∈ U, x v) + ∑ p ∈ P, ∑ v ∈ I p, x v := Nat.add_le_add_left (sum_biUnion_le_nat P I x) _
  have hP_sum : ∑ p ∈ P, ∑ v ∈ I p, x v ≤ (4 * Delta + 12) * ∑ p ∈ P, (R (x p) + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hcl_bound
  calc ∑ v : Fin L2, x v
      ≤ U.card * (4 * Delta + 12) + (4 * Delta + 12) * ∑ p ∈ P, (R (x p) + 1) := by omega
    _ = (4 * Delta + 12) * (U.card + ∑ p ∈ P, (R (x p) + 1)) := by ring
    _ ≤ (4 * Delta + 12) * L2 := Nat.mul_le_mul_left _ hpack

/-- Doubling bijection `j ↦ j + j` on `Fin L2` for odd `L2`. -/
private lemma doubling_bijective {L : ℕ} [NeZero L] (hodd : Odd L) :
    Function.Bijective (fun x : Fin L => x + x) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  rcases hodd with ⟨m, hL⟩
  intro a b hab
  have hv := congrArg Fin.val hab
  rw [Fin.val_add, Fin.val_add] at hv
  have ha := a.isLt; have hb := b.isLt
  have hcase : ∀ x : ℕ, x < L → (x + x) % L = if x + x < L then x + x else x + x - L := by
    intro x hx; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcase a.val ha, hcase b.val hb] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

/-- **Lemma 3b (Unified 1-Pivot Global Diagonal O-O Bound):**
For disjoint odd cycles `O1` (`L1 >= 50`) and `O2` (`L1 <= L2`, `L2 - L1 <= 10`) in a
`C_{L1 - 2}`-free graph `G`: `e(O1, O2) <= (4 * (L2 - L1) + 12) * L2`. -/
theorem global_diag_oo_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (hL1_lo : 50 ≤ L1) (hL12 : L1 ≤ L2) (hodd1 : Odd L1) (hodd2 : Odd L2)
    (hDelta_hi : L2 - L1 ≤ 10)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤
      (4 * (L2 - L1) + 12) * L2 := by
  have hDelta_ev : Even (L2 - L1) := by
    rcases hodd1 with ⟨m1, hm1⟩; rcases hodd2 with ⟨m2, hm2⟩
    exact ⟨m2 - m1, by omega⟩
  let D : Fin L2 → Finset ℕ := fun t =>
    (Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))
  have hcard_eq : (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card =
      ∑ t : Fin L2, (D t).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2 - ⟨p.1.val, by have := p.1.isLt; omega⟩, p.1.val⟩) ?_ ?_ ?_
    · intro p hp
      have hadj := (Finset.mem_filter.mp hp).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p.1.isLt, p.1.isLt, ?_⟩⟩
      simpa using hadj
    · intro p1 _ p2 _ heq
      have h1 : p1.1.val = p2.1.val := congrArg Sigma.snd heq
      have hp1 : p1.1 = p2.1 := Fin.ext h1
      have h2 : p1.2 - ⟨p1.1.val, by have := p1.1.isLt; omega⟩ = p2.2 - ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        congrArg Sigma.fst heq
      have hidx_eq : (⟨p1.1.val, by have := p1.1.isLt; omega⟩ : Fin L2) = ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        Fin.ext h1
      rw [hidx_eq] at h2
      exact Prod.ext hp1 (sub_left_inj.mp h2)
    · intro s hs
      obtain ⟨_, hv⟩ := Finset.mem_sigma.mp hs
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      refine ⟨(⟨s.2, hvL1⟩, s.1 + ⟨s.2, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      ext
      · simp
      · rfl
  let x : Fin L2 → ℕ := fun i => (D (i + i)).card
  have hsum_bij : ∑ t : Fin L2, (D t).card = ∑ i : Fin L2, x i := by
    symm
    exact Fintype.sum_bijective (fun i : Fin L2 => i + i) (doubling_bijective hodd2) _ _ (fun _ => rfl)
  rw [hcard_eq, hsum_bij]
  refine greedy_peak_sum_bound hL1_lo hL12 hDelta_ev hDelta_hi x ?_ ?_
  · intro i
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  · intro i j r hr_lo hr_hi hdir hxi
    by_contra hxj
    have hxj_ne : (D (j + j)).Nonempty := Finset.card_pos.mp (by change 0 < x j; omega)
    have hxi_le : x i ≤ L1 := le_trans (Finset.card_filter_le _ _) (by simp)
    have hr_hi1 : 2 * r ≤ L1 - 3 := by omega
    have hr_lo2 : L2 - L1 + 4 ≤ 2 * r := by
      rcases hDelta_ev with ⟨dh, hdh⟩; omega
    have h2r_lt : 2 * r < L2 := by omega
    have hr_lt : r < L2 := by omega
    rcases hdir with hij | hji
    · have hij' : i = j + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hij)
      have ht_eq : i + i = (j + j) + ⟨2 * r, h2r_lt⟩ := by
        rw [hij']; apply Fin.ext
        rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_rev hL1_lo hL12 hDelta_ev hDelta_hi hf1 hf2 hdisj hcyc1 hcyc2 hno
        hr_lo2 hr_hi1 ht_eq hxj_ne
      change x i ≤ 6 * r - (L2 - L1) - 7 at hbd
      omega
    · have hji' : j = i + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hji)
      have ht_eq : j + j = (i + i) + ⟨2 * r, h2r_lt⟩ := by
        rw [hji']; apply Fin.ext
        rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_dir hL1_lo hL12 hDelta_ev hDelta_hi hf1 hf2 hdisj hcyc1 hcyc2 hno
        hr_lo2 hr_hi1 ht_eq hxj_ne
      change x i ≤ 6 * r - (L2 - L1) - 7 at hbd
      omega

end OddGlobalDiagOO

namespace OddSharpOO

open SimpleGraph Finset

private lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext; rw [hxy]; simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]; exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private lemma cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hchain : vs.IsChain G.Adj)
    (hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega))) :
    cycleGraph vs.length ⊑ G := by
  have hne : NeZero vs.length := ⟨by omega⟩
  apply cycleGraph_of_fin_adj hlen (fun i : Fin vs.length => vs[i.val])
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  · intro i
    have hi := i.isLt
    by_cases hlt : i.val + 1 < vs.length
    · have hadd : (i + 1).val = i.val + 1 := by
        rw [fin_val_add_one (by omega), if_pos hlt]
      simp only [hadd]
      exact (List.isChain_iff_getElem.mp hchain) i.val hlt
    · have hadd : (i + 1).val = 0 := by
        rw [fin_val_add_one (by omega), if_neg hlt]
      have heq : i.val = vs.length - 1 := by omega
      simp only [hadd, heq]; exact hwrap

private lemma isChain_append {V : Type*} {R : V → V → Prop} :
    ∀ (l1 l2 : List V), l1.IsChain R → l2.IsChain R →
      (∀ (h1 : l1 ≠ []) (h2 : l2 ≠ []), R (l1.getLast h1) (l2.head h2)) →
      (l1 ++ l2).IsChain R := by
  intro l1 l2 h1 h2 hlink
  rw [List.isChain_iff_getElem]; intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l1.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact (List.isChain_iff_getElem.mp h1) i hlt
  · by_cases hi1 : i < l1.length
    · have hne1 : l1 ≠ [] := by intro h; simp [h] at hi1
      have hne2 : l2 ≠ [] := by intro h; simp [h] at hi; omega
      rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
      have hlast : l1[i] = l1.getLast hne1 := by
        rw [List.getLast_eq_getElem hne1]; congr 1; omega
      have hhead : l2[i + 1 - l1.length] = l2.head hne2 := by
        rw [List.head_eq_getElem_zero hne2]; congr 1; omega
      rw [hlast, hhead]; exact hlink hne1 hne2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := (List.isChain_iff_getElem.mp h2) (i - l1.length) (by omega)
      convert hstep using 2; omega

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 := hl (l.length - 1 - (i + 1)) (by omega)
  have h2 := h1.symm
  convert h2 using 2; omega

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℕ) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α)
    (I : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ P.biUnion I, f x ≤ ∑ p ∈ P, ∑ x ∈ I p, f x := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_nat _ _ _) (Nat.add_le_add_left ih _)

private lemma doubling_bijective {L : ℕ} [NeZero L] (hodd : Odd L) :
    Function.Bijective (fun x : Fin L => x + x) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  rcases hodd with ⟨m, hL⟩
  intro a b hab
  have hv := congrArg Fin.val hab
  rw [Fin.val_add, Fin.val_add] at hv
  have ha := a.isLt; have hb := b.isLt
  have hcase : ∀ x : ℕ, x < L → (x + x) % L = if x + x < L then x + x else x + x - L := by
    intro x hx; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcase a.val ha, hcase b.val hb] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

/- ### Part 1: Universal 2-Cross-Edge Cycle & 4-Clique Bound (`4 * e(O1, O2) <= L1 * L2`) -/

private def fwdArc {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ) : List V :=
  (List.range len).map (fun s => f ⟨(a + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩)

private lemma fwdArc_len {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ) :
    (fwdArc f a len).length = len := by simp [fwdArc]

private lemma fwdArc_nodup {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V)
    (hf : Function.Injective f) (a len : ℕ) (hlen : len ≤ L) :
    (fwdArc f a len).Nodup := by
  rw [fwdArc, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  have hv : (a + i) % L = (a + j) % L := congrArg Fin.val (hf heq)
  have hme : i ≡ j [MOD L] := Nat.ModEq.add_left_cancel' a hv
  have hmod : i % L = j % L := hme
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod

private lemma fwdArc_chain {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L → V) (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) (a len : ℕ) :
    (fwdArc f a len).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]; intro i hi
  simp only [fwdArc, List.length_map, List.length_range] at hi
  simp only [fwdArc, List.getElem_map, List.getElem_range]
  have hnext : (⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) + 1 =
      ⟨(a + (i + 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_add_mod, Nat.add_assoc]
  rw [← hnext]; exact hcyc _

private lemma fwdArc_head {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ)
    (hne : fwdArc f a len ≠ []) :
    (fwdArc f a len).head hne = f ⟨a % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  rw [List.head_eq_getElem_zero]; simp [fwdArc]

private lemma fwdArc_last {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ)
    (hne : fwdArc f a len ≠ []) :
    (fwdArc f a len).getLast hne = f ⟨(a + (len - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  rw [List.getLast_eq_getElem]; simp [fwdArc]

/-- Two cross-edges `(a1, b1)` and `(a2, b2)` with `a1 ≠ a2`, `b1 ≠ b2` form a cycle of length
`s1 + s2 + 2` for ANY choice of `s1 ∈ {(a2 - a1).val, (a1 - a2).val}` and
`s2 ∈ {(b2 - b1).val, (b1 - b2).val}`. -/
private lemma two_cross_edge_cycle {V : Type*} {G : SimpleGraph V}
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 3 ≤ L1) (hL2 : 3 ≤ L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    {a1 a2 : Fin L1} {b1 b2 : Fin L2}
    (ha : a1 ≠ a2) (hb : b1 ≠ b2)
    (he1 : G.Adj (f1 a1) (f2 b1)) (he2 : G.Adj (f1 a2) (f2 b2))
    {s1 s2 : ℕ} (hs1 : s1 = (a2 - a1).val ∨ s1 = (a1 - a2).val)
    (hs2 : s2 = (b2 - b1).val ∨ s2 = (b1 - b2).val) :
    cycleGraph (s1 + s2 + 2) ⊑ G := by
  have h1_pos : 0 < (a2 - a1).val ∧ 0 < (a1 - a2).val := by
    constructor
    · by_contra h0; exact ha (sub_eq_zero.mp (Fin.ext (by change (a2 - a1).val = 0; omega))).symm
    · by_contra h0; exact ha (sub_eq_zero.mp (Fin.ext (by change (a1 - a2).val = 0; omega)))
  have h2_pos : 0 < (b2 - b1).val ∧ 0 < (b1 - b2).val := by
    constructor
    · by_contra h0; exact hb (sub_eq_zero.mp (Fin.ext (by change (b2 - b1).val = 0; omega))).symm
    · by_contra h0; exact hb (sub_eq_zero.mp (Fin.ext (by change (b1 - b2).val = 0; omega)))
  have hA1 : ∃ A1 : List V, A1.length = s1 + 1 ∧ A1.Nodup ∧ A1.IsChain G.Adj ∧
      (∀ hne : A1 ≠ [], A1.head hne = f1 a1 ∧ A1.getLast hne = f1 a2) ∧
      (∀ w ∈ A1, ∃ i : Fin L1, w = f1 i) := by
    rcases hs1 with rfl | rfl
    · refine ⟨fwdArc f1 a1.val ((a2 - a1).val + 1), fwdArc_len _ _ _,
        fwdArc_nodup f1 hf1 _ _ (by have := (a2 - a1).isLt; omega),
        fwdArc_chain (by omega) f1 hcyc1 _ _, ?_, ?_⟩
      · intro hne; rw [fwdArc_head _ _ _ hne, fwdArc_last _ _ _ hne]
        refine ⟨congrArg f1 (Fin.ext (Nat.mod_eq_of_lt a1.isLt)), congrArg f1 (Fin.ext ?_)⟩
        have hadd := Fin.val_add a1 (a2 - a1)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [fwdArc, List.mem_map] at hw; obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
    · refine ⟨(fwdArc f1 a2.val ((a1 - a2).val + 1)).reverse, by simp [fwdArc_len],
        List.nodup_reverse.mpr (fwdArc_nodup f1 hf1 _ _ (by have := (a1 - a2).isLt; omega)),
        isChain_reverse_symm (fwdArc_chain (by omega) f1 hcyc1 _ _), ?_, ?_⟩
      · intro hne
        have hne' : fwdArc f1 a2.val ((a1 - a2).val + 1) ≠ [] := by intro h; simp [h] at hne
        rw [List.head_reverse, List.getLast_reverse, fwdArc_last _ _ _ hne', fwdArc_head _ _ _ hne']
        refine ⟨congrArg f1 (Fin.ext ?_), congrArg f1 (Fin.ext (Nat.mod_eq_of_lt a2.isLt))⟩
        have hadd := Fin.val_add a2 (a1 - a2)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [List.mem_reverse, fwdArc, List.mem_map] at hw
        obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
  have hA2 : ∃ A2 : List V, A2.length = s2 + 1 ∧ A2.Nodup ∧ A2.IsChain G.Adj ∧
      (∀ hne : A2 ≠ [], A2.head hne = f2 b2 ∧ A2.getLast hne = f2 b1) ∧
      (∀ w ∈ A2, ∃ j : Fin L2, w = f2 j) := by
    rcases hs2 with rfl | rfl
    · refine ⟨(fwdArc f2 b1.val ((b2 - b1).val + 1)).reverse, by simp [fwdArc_len],
        List.nodup_reverse.mpr (fwdArc_nodup f2 hf2 _ _ (by have := (b2 - b1).isLt; omega)),
        isChain_reverse_symm (fwdArc_chain (by omega) f2 hcyc2 _ _), ?_, ?_⟩
      · intro hne
        have hne' : fwdArc f2 b1.val ((b2 - b1).val + 1) ≠ [] := by intro h; simp [h] at hne
        rw [List.head_reverse, List.getLast_reverse, fwdArc_last _ _ _ hne', fwdArc_head _ _ _ hne']
        refine ⟨congrArg f2 (Fin.ext ?_), congrArg f2 (Fin.ext (Nat.mod_eq_of_lt b1.isLt))⟩
        have hadd := Fin.val_add b1 (b2 - b1)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [List.mem_reverse, fwdArc, List.mem_map] at hw
        obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
    · refine ⟨fwdArc f2 b2.val ((b1 - b2).val + 1), fwdArc_len _ _ _,
        fwdArc_nodup f2 hf2 _ _ (by have := (b1 - b2).isLt; omega),
        fwdArc_chain (by omega) f2 hcyc2 _ _, ?_, ?_⟩
      · intro hne; rw [fwdArc_head _ _ _ hne, fwdArc_last _ _ _ hne]
        refine ⟨congrArg f2 (Fin.ext (Nat.mod_eq_of_lt b2.isLt)), congrArg f2 (Fin.ext ?_)⟩
        have hadd := Fin.val_add b2 (b1 - b2)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [fwdArc, List.mem_map] at hw; obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
  obtain ⟨A1, hA1_len, hA1_nd, hA1_ch, hA1_end, hA1_mem⟩ := hA1
  obtain ⟨A2, hA2_len, hA2_nd, hA2_ch, hA2_end, hA2_mem⟩ := hA2
  have hne1 : A1 ≠ [] := by intro h; simp [h] at hA1_len
  have hne2 : A2 ≠ [] := by intro h; simp [h] at hA2_len
  let vs := A1 ++ A2
  have hlen : vs.length = s1 + s2 + 2 := by simp [vs, hA1_len, hA2_len]; omega
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨hA1_nd, hA2_nd, ?_⟩
    intro x hx y hy heq; subst heq
    obtain ⟨i, rfl⟩ := hA1_mem x hx; obtain ⟨j, h2⟩ := hA2_mem _ hy
    exact hdisj i j h2
  have hch : vs.IsChain G.Adj := by
    apply isChain_append A1 A2 hA1_ch hA2_ch
    intro h1 h2; rw [(hA1_end h1).2, (hA2_end h2).1]; exact he2
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne]
    simp only [vs, List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1]
    rw [(hA2_end hne2).2, (hA1_end hne1).1]; exact he1.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rwa [hlen] at hcyc

/-- Universal 4-clique O-O bound: for all odd `13 <= L1 <= L2 <= 2 * L1 - 7` in a `C_{L1 - 2}`-free
graph `G`, `4 * e(O1, O2) <= L1 * L2`. -/
theorem four_clique_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (hL1_lo : 13 ≤ L1) (hL12 : L1 ≤ L2) (hL2_hi : L2 ≤ 2 * L1 - 7)
    (hodd1 : Odd L1) (hodd2 : Odd L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    4 * (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤
      L1 * L2 := by
  have hDelta_ev : (L2 - L1) % 2 = 0 := by
    rcases hodd1 with ⟨m1, rfl⟩; rcases hodd2 with ⟨m2, rfl⟩; omega
  let e : ℕ := (L2 - L1) / 2 + 2
  have he_lo : 2 ≤ e := by dsimp only [e]; omega
  have he_hi : e + 4 ≤ L1 - 1 := by dsimp only [e]; omega
  let E : Finset (Fin L1 × Fin L2) := Finset.univ.filter (fun p => G.Adj (f1 p.1) (f2 p.2))
  let v0 : Fin L1 × Fin L2 := (0, 0)
  let v1 : Fin L1 × Fin L2 := (⟨2, by omega⟩, ⟨L1 - 6, by omega⟩)
  let v2 : Fin L1 × Fin L2 := (⟨L1 - 4 - e, by omega⟩, ⟨L2 - e, by omega⟩)
  let v3 : Fin L1 × Fin L2 := (⟨L1 - 2 - e, by omega⟩, ⟨L1 - 6 - e, by omega⟩)
  let shift : (Fin L1 × Fin L2) → (Fin L1 × Fin L2) → (Fin L1 × Fin L2) :=
    fun v p => (p.1 + v.1, p.2 + v.2)
  have hshift_inj : ∀ v, Function.Injective (shift v) := by
    intro v p q h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))
  -- Helper: if (da, db) has nonzero coords and one of the 4 arc sums equals L1 - 4, then shift v1, v2 disjoint on E.
  have hconf : ∀ (a1 a2 : Fin L1) (b1 b2 : Fin L2),
      a1 ≠ a2 → b1 ≠ b2 →
      ((a2 - a1).val + (b2 - b1).val = L1 - 4 ∨
       (a2 - a1).val + (b1 - b2).val = L1 - 4 ∨
       (a1 - a2).val + (b2 - b1).val = L1 - 4 ∨
       (a1 - a2).val + (b1 - b2).val = L1 - 4) →
      ¬ (G.Adj (f1 a1) (f2 b1) ∧ G.Adj (f1 a2) (f2 b2)) := by
    intro a1 a2 b1 b2 ha hb hsum ⟨he1, he2⟩
    rcases hsum with h | h | h | h
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inl rfl) (Or.inl rfl)
      rw [show (a2 - a1).val + (b2 - b1).val + 2 = L1 - 2 by omega] at hc; exact hno hc
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inl rfl) (Or.inr rfl)
      rw [show (a2 - a1).val + (b1 - b2).val + 2 = L1 - 2 by omega] at hc; exact hno hc
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inr rfl) (Or.inl rfl)
      rw [show (a1 - a2).val + (b2 - b1).val + 2 = L1 - 2 by omega] at hc; exact hno hc
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inr rfl) (Or.inr rfl)
      rw [show (a1 - a2).val + (b1 - b2).val + 2 = L1 - 2 by omega] at hc; exact hno hc
  have hfin_sub_val : ∀ {L : ℕ} [NeZero L] (x y : Fin L),
      (x - y).val = if y.val ≤ x.val then x.val - y.val else L + x.val - y.val := by
    intro L _ x y
    rw [Fin.val_sub]; have hx := x.isLt; have hy := y.isLt
    split_ifs with h
    · rw [show L - y.val + x.val = L + (x.val - y.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [show L - y.val + x.val = L + x.val - y.val by omega, Nat.mod_eq_of_lt (by omega)]
  have hdisj_pair : ∀ (u w : Fin L1 × Fin L2),
      u.1 ≠ w.1 → u.2 ≠ w.2 →
      ((w.1 - u.1).val + (w.2 - u.2).val = L1 - 4 ∨
       (w.1 - u.1).val + (u.2 - w.2).val = L1 - 4 ∨
       (u.1 - w.1).val + (w.2 - u.2).val = L1 - 4 ∨
       (u.1 - w.1).val + (u.2 - w.2).val = L1 - 4) →
      Disjoint (E.image (shift u)) (E.image (shift w)) := by
    intro u w h1 h2 hsum
    rw [Finset.disjoint_left]
    intro z hzu hzw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hzu
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hzw
    have hpE := (Finset.mem_filter.mp hp).2
    have hqE := (Finset.mem_filter.mp hq).2
    have h1_eq : p.1 - q.1 = w.1 - u.1 := by
      have := congrArg Prod.fst hqp; dsimp only [shift] at this
      calc p.1 - q.1 = (p.1 + u.1) - (q.1 + u.1) := by abel
        _ = (q.1 + w.1) - (q.1 + u.1) := by rw [← this]
        _ = w.1 - u.1 := by abel
    have h2_eq : p.2 - q.2 = w.2 - u.2 := by
      have := congrArg Prod.snd hqp; dsimp only [shift] at this
      calc p.2 - q.2 = (p.2 + u.2) - (q.2 + u.2) := by abel
        _ = (q.2 + w.2) - (q.2 + u.2) := by rw [← this]
        _ = w.2 - u.2 := by abel
    have h1'_eq : q.1 - p.1 = u.1 - w.1 := by rw [← neg_sub p.1 q.1, h1_eq, neg_sub]
    have h2'_eq : q.2 - p.2 = u.2 - w.2 := by rw [← neg_sub p.2 q.2, h2_eq, neg_sub]
    have hne1 : q.1 ≠ p.1 := fun h => h1 (sub_eq_zero.mp (by rw [← h1'_eq, h, sub_self]))
    have hne2 : q.2 ≠ p.2 := fun h => h2 (sub_eq_zero.mp (by rw [← h2'_eq, h, sub_self]))
    rw [← h1_eq, ← h2_eq, ← h1'_eq, ← h2'_eq] at hsum
    exact hconf q.1 p.1 q.2 p.2 hne1 hne2 hsum ⟨hqE, hpE⟩
  -- Check all 6 pairs among {v0, v1, v2, v3}!
  have hd01 : Disjoint (E.image (shift v0)) (E.image (shift v1)) := by
    apply hdisj_pair v0 v1
    · intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    · intro h; have := congrArg Fin.val h; simp [v0, v1] at this; omega
    · left; rw [hfin_sub_val, hfin_sub_val]; simp [v0, v1]; omega
  have hd02 : Disjoint (E.image (shift v0)) (E.image (shift v2)) := by
    apply hdisj_pair v0 v2
    · intro h; have := congrArg Fin.val h; simp [v0, v2, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v0, v2, e] at this; omega
    · right; left; rw [hfin_sub_val, hfin_sub_val]; simp [v0, v2, e]; split_ifs <;> omega
  have hd03 : Disjoint (E.image (shift v0)) (E.image (shift v3)) := by
    apply hdisj_pair v0 v3
    · intro h; have := congrArg Fin.val h; simp [v0, v3, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v0, v3, e] at this; omega
    · right; right; left; rw [hfin_sub_val, hfin_sub_val]; simp [v0, v3, e]; split_ifs <;> omega
  have hd12 : Disjoint (E.image (shift v1)) (E.image (shift v2)) := by
    apply hdisj_pair v1 v2
    · intro h; have := congrArg Fin.val h; simp [v1, v2, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v1, v2, e] at this; omega
    · left; rw [hfin_sub_val, hfin_sub_val]; simp [v1, v2, e]; split_ifs <;> omega
  have hd13 : Disjoint (E.image (shift v1)) (E.image (shift v3)) := by
    apply hdisj_pair v1 v3
    · intro h; have := congrArg Fin.val h; simp [v1, v3, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v1, v3, e] at this; omega
    · right; left; rw [hfin_sub_val, hfin_sub_val]; simp [v1, v3, e]; split_ifs <;> omega
  have hd23 : Disjoint (E.image (shift v2)) (E.image (shift v3)) := by
    apply hdisj_pair v2 v3
    · intro h; have := congrArg Fin.val h; simp [v2, v3, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v2, v3, e] at this; omega
    · left; rw [hfin_sub_val, hfin_sub_val]; simp [v2, v3, e]; split_ifs <;> omega
  have hu := Finset.card_le_univ
    (((E.image (shift v0)) ∪ (E.image (shift v1))) ∪ ((E.image (shift v2)) ∪ (E.image (shift v3))))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hd02, hd03⟩, Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩⟩),
      Finset.card_union_of_disjoint hd01, Finset.card_union_of_disjoint hd23,
      Finset.card_image_of_injective _ (hshift_inj v0),
      Finset.card_image_of_injective _ (hshift_inj v1),
      Finset.card_image_of_injective _ (hshift_inj v2),
      Finset.card_image_of_injective _ (hshift_inj v3),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hu
  change 4 * E.card ≤ L1 * L2
  omega

/- ### Part 2: Generalized Zig-Zag Detour Chain -/

/-- General inductive zig-zag chain on `(O1, O2)` for arbitrary strictly increasing `a : Fin (2*q+1) → ℕ`
(on `O1`, `< L1`) and `c : Fin (2*q+1) → ℕ` (on `O2`, `< L2`) with `f1 (a i) ~ f2 (c i)`.
Starts at `f1 (a 0)` and ends at `f2 (c (2*q))` (empty when `q = 0`), with length
`∑ j ∈ Finset.range q, (a (2*j+1) - a (2*j) + (c (2*j+2) - c (2*j+1))) + 2 * q`. -/
private lemma exists_zigzag_even {V : Type*} {G : SimpleGraph V}
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 2 ≤ L1) (hL2 : 2 ≤ L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1))) :
    ∀ (q : ℕ) (a c : Fin (2 * q + 1) → ℕ),
      StrictMono a → StrictMono c →
      (ha : ∀ i, a i < L1) → (hc : ∀ i, c i < L2) →
      (∀ i, G.Adj (f1 ⟨a i, ha i⟩) (f2 ⟨c i, hc i⟩)) →
      ∃ dl : List V,
        dl.length = (∑ j : Fin q,
          (a ⟨2 * j.val + 1, by omega⟩ - a ⟨2 * j.val, by omega⟩ +
           (c ⟨2 * j.val + 2, by omega⟩ - c ⟨2 * j.val + 1, by omega⟩))) + 2 * q ∧
        dl.Nodup ∧ dl.IsChain G.Adj ∧
        (∀ hne : dl ≠ [], dl.head hne = f1 ⟨a ⟨0, by omega⟩, ha _⟩ ∧
          dl.getLast hne = f2 ⟨c ⟨2 * q, by omega⟩, hc _⟩) ∧
        (∀ w ∈ dl,
          (∃ (u : ℕ) (hu : u < L1), a ⟨0, by omega⟩ ≤ u ∧ u < a ⟨2 * q, by omega⟩ ∧ w = f1 ⟨u, hu⟩) ∨
          (∃ (u : ℕ) (hu : u < L2), c ⟨0, by omega⟩ < u ∧ u ≤ c ⟨2 * q, by omega⟩ ∧ w = f2 ⟨u, hu⟩)) := by
  intro q
  induction q with
  | zero =>
    intro a c _ _ _ _ _
    exact ⟨[], by simp, List.nodup_nil, List.isChain_nil, fun h => absurd rfl h, fun _ h => by simp at h⟩
  | succ q ih =>
    intro a c hma hmc ha hc hadj
    let a' : Fin (2 * q + 1) → ℕ := fun i => a ⟨i.val, by omega⟩
    let c' : Fin (2 * q + 1) → ℕ := fun i => c ⟨i.val, by omega⟩
    have hma' : StrictMono a' := fun i j hij => hma (Fin.mk_lt_mk.mpr hij)
    have hmc' : StrictMono c' := fun i j hij => hmc (Fin.mk_lt_mk.mpr hij)
    obtain ⟨dl0, hlen0, hnd0, hch0, hend0, hmem0⟩ :=
      ih a' c' hma' hmc' (fun i => ha _) (fun i => hc _) (fun i => hadj _)
    let a0 := a ⟨2 * q, by omega⟩
    let a1 := a ⟨2 * q + 1, by omega⟩
    let a2 := a ⟨2 * q + 2, by omega⟩
    let c0 := c ⟨2 * q, by omega⟩
    let c1 := c ⟨2 * q + 1, by omega⟩
    let c2 := c ⟨2 * q + 2, by omega⟩
    have ha01 : a0 < a1 := hma (Fin.mk_lt_mk.mpr (by omega))
    have ha12 : a1 < a2 := hma (Fin.mk_lt_mk.mpr (by omega))
    have hc01 : c0 < c1 := hmc (Fin.mk_lt_mk.mpr (by omega))
    have hc12 : c1 < c2 := hmc (Fin.mk_lt_mk.mpr (by omega))
    have ha0_ge : a ⟨0, by omega⟩ ≤ a0 := by
      by_cases hq0 : q = 0
      · subst hq0; exact le_refl _
      · exact le_of_lt (hma (Fin.mk_lt_mk.mpr (by omega)))
    have hc0_ge : c ⟨0, by omega⟩ ≤ c0 := by
      by_cases hq0 : q = 0
      · subst hq0; exact le_refl _
      · exact le_of_lt (hmc (Fin.mk_lt_mk.mpr (by omega)))
    have ha2_lt : a2 < L1 := ha ⟨2 * q + 2, by omega⟩
    have hc2_lt : c2 < L2 := hc ⟨2 * q + 2, by omega⟩
    let seg1 : List V := fwdArc f1 a0 (a1 - a0 + 1)
    let seg2 : List V := fwdArc f2 c1 (c2 - c1 + 1)
    have hseg1_len : seg1.length = a1 - a0 + 1 := fwdArc_len _ _ _
    have hseg2_len : seg2.length = c2 - c1 + 1 := fwdArc_len _ _ _
    have hseg1_ne : seg1 ≠ [] := by intro h; simp [h] at hseg1_len
    have hseg2_ne : seg2 ≠ [] := by intro h; simp [h] at hseg2_len
    have hseg1_nd : seg1.Nodup := fwdArc_nodup f1 hf1 _ _ (by omega)
    have hseg2_nd : seg2.Nodup := fwdArc_nodup f2 hf2 _ _ (by omega)
    have hseg1_ch : seg1.IsChain G.Adj := fwdArc_chain hL1 f1 hcyc1 _ _
    have hseg2_ch : seg2.IsChain G.Adj := fwdArc_chain hL2 f2 hcyc2 _ _
    have hseg1_head : seg1.head hseg1_ne = f1 ⟨a0, by omega⟩ := by
      rw [fwdArc_head _ _ _ hseg1_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hseg1_last : seg1.getLast hseg1_ne = f1 ⟨a1, by omega⟩ := by
      rw [fwdArc_last _ _ _ hseg1_ne]; congr 1; apply Fin.ext
      change (a0 + (a1 - a0 + 1 - 1)) % L1 = a1
      rw [show a0 + (a1 - a0 + 1 - 1) = a1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hseg2_head : seg2.head hseg2_ne = f2 ⟨c1, by omega⟩ := by
      rw [fwdArc_head _ _ _ hseg2_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hseg2_last : seg2.getLast hseg2_ne = f2 ⟨c2, by omega⟩ := by
      rw [fwdArc_last _ _ _ hseg2_ne]; congr 1; apply Fin.ext
      change (c1 + (c2 - c1 + 1 - 1)) % L2 = c2
      rw [show c1 + (c2 - c1 + 1 - 1) = c2 by omega, Nat.mod_eq_of_lt (by omega)]
    have hseg12_ch : (seg1 ++ seg2).IsChain G.Adj := by
      apply isChain_append seg1 seg2 hseg1_ch hseg2_ch
      intro _ _; rw [hseg1_last, hseg2_head]; exact hadj ⟨2 * q + 1, by omega⟩
    have hseg1_mem : ∀ w ∈ seg1, ∃ (u : ℕ) (hu : u < L1), a0 ≤ u ∧ u ≤ a1 ∧ w = f1 ⟨u, hu⟩ := by
      intro w hw; simp only [seg1, fwdArc, List.mem_map, List.mem_range] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨a0 + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hseg2_mem : ∀ w ∈ seg2, ∃ (u : ℕ) (hu : u < L2), c1 ≤ u ∧ u ≤ c2 ∧ w = f2 ⟨u, hu⟩ := by
      intro w hw; simp only [seg2, fwdArc, List.mem_map, List.mem_range] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨c1 + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hseg12_nd : (seg1 ++ seg2).Nodup := by
      rw [List.nodup_append]; refine ⟨hseg1_nd, hseg2_nd, ?_⟩
      intro x hx y hy heq; subst heq
      obtain ⟨u1, hu1, _, _, rfl⟩ := hseg1_mem x hx
      obtain ⟨u2, hu2, _, _, h2⟩ := hseg2_mem _ hy
      exact hdisj _ _ h2
    let dl := dl0 ++ (seg1 ++ seg2)
    refine ⟨dl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [dl, List.length_append, hlen0, hseg1_len, hseg2_len, Fin.val_castSucc, Fin.val_last,
        a', c', a0, a1, c1, c2]
      omega
    · rw [List.nodup_append]; refine ⟨hnd0, hseg12_nd, ?_⟩
      intro x hx y hy heq; subst heq
      rcases hmem0 x hx with ⟨u0, hu0, _, hu0_lt, rfl⟩ | ⟨u0, hu0, _, hu0_le, rfl⟩
      · rcases List.mem_append.mp hy with hy1 | hy2
        · obtain ⟨u1, hu1, hu1_ge, _, h1⟩ := hseg1_mem _ hy1
          have hfv : u0 = u1 := congrArg Fin.val (hf1 h1)
          dsimp only [a', a0] at hu0_lt hu1_ge; omega
        · obtain ⟨u2, hu2, _, _, h2⟩ := hseg2_mem _ hy2
          exact hdisj _ _ h2
      · rcases List.mem_append.mp hy with hy1 | hy2
        · obtain ⟨u1, hu1, _, _, h1⟩ := hseg1_mem _ hy1
          exact (hdisj _ _ h1.symm).elim
        · obtain ⟨u2, hu2, hu2_ge, _, h2⟩ := hseg2_mem _ hy2
          have hfv : u0 = u2 := congrArg Fin.val (hf2 h2)
          dsimp only [c', c0, c1] at hu0_le hu2_ge hc01; omega
    · apply isChain_append dl0 (seg1 ++ seg2) hch0 hseg12_ch
      intro hne0 _
      rw [(hend0 hne0).2, List.head_append_of_ne_nil hseg1_ne, hseg1_head]
      exact (hadj ⟨2 * q, by omega⟩).symm
    · intro hne; constructor
      · by_cases h0 : dl0 = []
        · have hq0 : q = 0 := by
            have := congrArg List.length h0; simp only [List.length_nil, hlen0] at this; omega
          have ha0_eq : a0 = a ⟨0, by omega⟩ := by dsimp only [a0]; congr 1; exact Fin.ext (by simp [hq0])
          simp only [dl, h0, List.nil_append, List.head_append_of_ne_nil hseg1_ne, hseg1_head]
          congr 1; exact Fin.ext ha0_eq
        · simp only [dl, List.head_append_of_ne_nil h0, (hend0 h0).1]; rfl
      · have hne12 : seg1 ++ seg2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hseg2_ne
        simp only [dl, List.getLast_append_of_ne_nil _ hne12, List.getLast_append_of_ne_nil _ hseg2_ne, hseg2_last]
        congr 1
    · have ha2_eq : ∀ h, a ⟨2 * (q + 1), h⟩ = a2 := fun h => congrArg a (Fin.ext (by dsimp only; omega))
      have hc2_eq : ∀ h, c ⟨2 * (q + 1), h⟩ = c2 := fun h => congrArg c (Fin.ext (by dsimp only; omega))
      intro w hw
      simp only [ha2_eq, hc2_eq]
      rcases List.mem_append.mp hw with hw0 | hw12
      · rcases hmem0 w hw0 with ⟨u, hu, h1, h2, rfl⟩ | ⟨u, hu, h1, h2, rfl⟩
        · left; exact ⟨u, hu, h1, by dsimp only [a', a0, a1, a2] at h2 ha01 ha12 ⊢; omega, rfl⟩
        · right; exact ⟨u, hu, h1, by dsimp only [c', c0, c1, c2] at h2 hc01 hc12 ⊢; omega, rfl⟩
      · rcases List.mem_append.mp hw12 with hw1 | hw2
        · obtain ⟨u, hu, h1, h2, rfl⟩ := hseg1_mem w hw1
          left; exact ⟨u, hu, by dsimp only [a0] at ha0_ge h1; omega, by dsimp only [a1, a2] at ha12 h2; omega, rfl⟩
        · obtain ⟨u, hu, h1, h2, rfl⟩ := hseg2_mem w hw2
          right; exact ⟨u, hu, by dsimp only [c0, c1] at hc0_ge hc01 h1; omega, by dsimp only [c2] at h2; omega, rfl⟩

private lemma sum_zigzag_eq : ∀ (q : ℕ) (b : Fin (2 * q + 1) → ℕ), StrictMono b →
    ∑ j : Fin q, (b ⟨2 * j.val + 1, by omega⟩ - b ⟨2 * j.val, by omega⟩ +
      (b ⟨2 * j.val + 2, by omega⟩ - b ⟨2 * j.val + 1, by omega⟩)) =
    b ⟨2 * q, by omega⟩ - b ⟨0, by omega⟩ := by
  intro q
  induction q with
  | zero => intro b _; simp
  | succ t ih =>
    intro b hmono
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i => b ⟨i.val, by omega⟩) (fun i j hij => hmono (Fin.mk_lt_mk.mpr hij))
    have h0 : b ⟨0, by omega⟩ ≤ b ⟨2 * t, by omega⟩ := by
      by_cases ht : t = 0
      · subst ht; exact le_refl _
      · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
    have h1 : b ⟨2 * t, by omega⟩ < b ⟨2 * t + 1, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
    have h2 : b ⟨2 * t + 1, by omega⟩ < b ⟨2 * t + 2, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
    have h2t : b ⟨2 * (t + 1), by omega⟩ = b ⟨2 * t + 2, by omega⟩ := congrArg b (Fin.ext (by dsimp only; omega))
    simp only [Fin.val_castSucc, Fin.val_last] at hih ⊢; rw [h2t]; omega

/- ### Part 3: Sharp Equal-Length O-O Bound (`e(O1, O2) <= 4 * L`) -/

/-- Exact 1-pivot cycle for `L1 = L2 = L` with odd number `2*q + 1 = 2*r - 3` of rungs in `(2*r, L)`. -/
private lemma eq_detour_odd {V : Type*} {G : SimpleGraph V}
    {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G))
    {r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : 2 * r < L)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩))
    (b : Fin (2 * (r - 2) + 1) → ℕ) (hmono : StrictMono b)
    (hlo : 2 * r < b ⟨0, by omega⟩) (hhi : ∀ i, b i < L)
    (hadj : ∀ i, G.Adj (f1 ⟨b i, hhi i⟩) (f2 ⟨b i, hhi i⟩)) : False := by
  let q := r - 2
  have h2q : 2 * q + 1 = 2 * r - 3 := by dsimp only [q]; omega
  obtain ⟨dl, hdl_len, hdl_nd, hdl_ch, hdl_end, hdl_mem⟩ :=
    exists_zigzag_even (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 q b b hmono hmono hhi hhi hadj
  have hdl_sum : dl.length = b ⟨2 * q, by omega⟩ - b ⟨0, by omega⟩ + 2 * q := by
    rw [hdl_len, sum_zigzag_eq q b hmono]
  let b0 := b ⟨0, by omega⟩
  let b2q := b ⟨2 * q, by omega⟩
  have hb0_le : b0 ≤ b2q := by
    by_cases hq0 : q = 0
    · exact le_of_eq (congrArg b (Fin.ext (by simp [hq0])))
    · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
  have hb2q_lt : b2q < L := hhi ⟨2 * q, by omega⟩
  let P0 : List V := f1 ⟨0, by omega⟩ :: fwdArc f2 (2 * r) (b0 - 2 * r + 1)
  let Pend : List V := fwdArc f1 b2q (L - b2q)
  let vs := (P0 ++ dl) ++ Pend
  have hP0_len : P0.length = b0 - 2 * r + 2 := by simp [P0, fwdArc_len]
  have hPend_len : Pend.length = L - b2q := fwdArc_len _ _ _
  have hvs_len : vs.length = L - 2 := by
    simp only [vs, List.length_append, hP0_len, hdl_sum, hPend_len]
    dsimp only [b0, b2q, q] at hb0_le hb2q_lt hlo ⊢; omega
  have hP0_arc_ne : fwdArc f2 (2 * r) (b0 - 2 * r + 1) ≠ [] := by intro h; have := congrArg List.length h; simp [fwdArc_len] at this
  have hPend_ne : Pend ≠ [] := by intro h; have := congrArg List.length h; rw [hPend_len, List.length_nil] at this; omega
  have hP0_mem : ∀ w ∈ P0, w = f1 ⟨0, by omega⟩ ∨ ∃ (u : ℕ) (hu : u < L), 2 * r ≤ u ∧ u ≤ b0 ∧ w = f2 ⟨u, hu⟩ := by
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inl rfl
    · right; simp only [fwdArc, List.mem_map, List.mem_range] at hw'
      obtain ⟨s, hs, rfl⟩ := hw'; refine ⟨2 * r + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hPend_mem : ∀ w ∈ Pend, ∃ (u : ℕ) (hu : u < L), b2q ≤ u ∧ u < L ∧ w = f1 ⟨u, hu⟩ := by
    intro w hw; simp only [Pend, fwdArc, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw; refine ⟨b2q + s, by omega, by omega, by omega, ?_⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f2 hf2 _ _ (by omega)⟩
    intro hmem; simp only [fwdArc, List.mem_map] at hmem; obtain ⟨_, _, h⟩ := hmem; exact hdisj _ _ h.symm
  have hP0_ch : P0.IsChain G.Adj := by
    have : P0 = [f1 ⟨0, by omega⟩] ++ fwdArc f2 (2 * r) (b0 - 2 * r + 1) := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
    intro _ hne; simp only [List.getLast_singleton, fwdArc_head _ _ _ hne]
    rw [show (⟨(2 * r) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨2 * r, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]
    exact hpiv
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 ⟨b0, by omega⟩ := by
    simp only [P0, List.getLast_cons hP0_arc_ne, fwdArc_last _ _ _ hP0_arc_ne]
    congr 1; apply Fin.ext; change (2 * r + (b0 - 2 * r + 1 - 1)) % L = b0
    rw [show 2 * r + (b0 - 2 * r + 1 - 1) = b0 by omega, Nat.mod_eq_of_lt (by omega)]
  have hPend_head : Pend.head hPend_ne = f1 ⟨b2q, by omega⟩ := by
    rw [fwdArc_head _ _ _ hPend_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hPend_last : Pend.getLast hPend_ne = f1 ⟨L - 1, by omega⟩ := by
    rw [fwdArc_last _ _ _ hPend_ne]; congr 1; apply Fin.ext
    change (b2q + (L - b2q - 1)) % L = L - 1
    rw [show b2q + (L - b2q - 1) = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨?_, fwdArc_nodup f1 hf1 _ _ (by omega), ?_⟩
    · rw [List.nodup_append]; refine ⟨hP0_nd, hdl_nd, ?_⟩
      intro x hx y hy heq; subst heq
      rcases hP0_mem x hx with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩
      · rcases hdl_mem _ hy with ⟨u2, hu2, hu2_ge, _, h⟩ | ⟨u2, hu2, _, _, h⟩
        · have hfv : 0 = u2 := congrArg Fin.val (hf1 h); omega
        · exact hdisj _ _ h
      · rcases hdl_mem _ hy with ⟨u2, hu2, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
        · exact hdisj _ _ h.symm
        · have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [b0] at hu1_le; omega
    · intro x hx y hy heq; subst heq
      obtain ⟨up, hup, hup_ge, _, rfl⟩ := hPend_mem _ hy
      rcases List.mem_append.mp hx with hx0 | hxdl
      · rcases hP0_mem _ hx0 with h | ⟨_, _, _, _, h⟩
        · have hfv : up = 0 := congrArg Fin.val (hf1 h); dsimp only [b0, b2q] at hup_ge hb0_le hlo; omega
        · exact hdisj _ _ h
      · rcases hdl_mem _ hxdl with ⟨u, hu, _, hu_lt, h⟩ | ⟨_, _, _, _, h⟩
        · have hfv : up = u := congrArg Fin.val (hf1 h); dsimp only [b2q] at hup_ge; omega
        · exact hdisj _ _ h
  have hch : vs.IsChain G.Adj := by
    apply isChain_append (P0 ++ dl) Pend
    · apply isChain_append P0 dl hP0_ch hdl_ch
      intro _ hne; rw [hP0_last, (hdl_end hne).1]; exact (hadj ⟨0, by omega⟩).symm
    · exact fwdArc_chain (by omega) f1 hcyc1 _ _
    · intro _ _
      rw [hPend_head]
      by_cases hdl0 : dl = []
      · have hq0 : q = 0 := by have := congrArg List.length hdl0; simp [hdl_sum] at this; omega
        have hb_eq : b2q = b0 := by dsimp only [b0, b2q]; congr 1; exact Fin.ext (by simp [hq0])
        simp only [hdl0, List.append_nil, hP0_last]
        have hf : f1 ⟨b2q, by omega⟩ = f1 ⟨b0, by omega⟩ := by congr 1; exact Fin.ext hb_eq
        rw [hf]; exact (hadj ⟨0, by omega⟩).symm
      · rw [List.getLast_append_of_ne_nil _ hdl0, (hdl_end hdl0).2]
        exact (hadj ⟨2 * q, by omega⟩).symm
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := by intro h; have := congrArg List.length h; rw [hvs_len] at this; simp at this; omega
    have hne_p0 : P0 ≠ [] := List.cons_ne_nil _ _
    have hne_p0dl : P0 ++ dl ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0 _
    have hlast : vs.getLast hne = f1 ⟨L - 1, by omega⟩ := by
      simp only [vs, List.getLast_append_of_ne_nil _ hPend_ne, hPend_last]
    have hhead : vs.head hne = f1 ⟨0, by omega⟩ := by
      simp only [vs, List.head_append_of_ne_nil hne_p0dl, List.head_append_of_ne_nil hne_p0, P0, List.head_cons]
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne, hlast, hhead]
    have hstep : (⟨L - 1, by omega⟩ : Fin L) + 1 = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [fin_val_add_one (by omega)]; simp; omega
    rw [← hstep]; exact hcyc1 _
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rw [hvs_len] at hcyc; exact hno hcyc

/-- Unified even-rung 1-end & 2-end cycle for `L1 = L2 = L`:
Given `0 <= x <= r - 3`, `q >= 1`, `2*x + 2*q = 2*r - 4`, and `2*q` rungs `2*r <= w 0 < ... < w (2*q - 1) < L`,
plus `f1 x ~ f2 x`, constructs a simple `C_{L - 2}`! (Covers BOTH `w 0 > 2*r` and `w 0 = 2*r`!) -/
private lemma eq_detour_even_left {V : Type*} {G : SimpleGraph V}
    {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G))
    {r x q : ℕ} (hr_lo : 3 ≤ r) (hr_hi : 2 * r < L)
    (_hx_hi : x ≤ r - 3) (hq_pos : 1 ≤ q) (hbal : 2 * x + 2 * q = 2 * r - 4)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩))
    (hx_adj : G.Adj (f1 ⟨x, by omega⟩) (f2 ⟨x, by omega⟩))
    (w : Fin (2 * q) → ℕ) (hmono : StrictMono w)
    (hlo : 2 * r ≤ w ⟨0, by omega⟩) (hhi : ∀ i, w i < L)
    (hadj : ∀ i, G.Adj (f1 ⟨w i, hhi i⟩) (f2 ⟨w i, hhi i⟩)) : False := by
  let q1 := q - 1
  let b : Fin (2 * q1 + 1) → ℕ := fun i => w ⟨i.val, by omega⟩
  have hmb : StrictMono b := fun i j hij => hmono (Fin.mk_lt_mk.mpr hij)
  obtain ⟨dl0, hdl0_len, hdl0_nd, hdl0_ch, hdl0_end, hdl0_mem⟩ :=
    exists_zigzag_even (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 q1 b b hmb hmb
      (fun i => hhi _) (fun i => hhi _) (fun i => hadj _)
  have hdl0_sum : dl0.length = b ⟨2 * q1, by omega⟩ - b ⟨0, by omega⟩ + 2 * q1 := by
    rw [hdl0_len, sum_zigzag_eq q1 b hmb]
  let w0 := w ⟨0, by omega⟩
  let wp := w ⟨2 * q1, by omega⟩
  let wl := w ⟨2 * q - 1, by omega⟩
  have hw0_le_wp : w0 ≤ wp := by
    by_cases hq1 : q1 = 0
    · exact le_of_eq (congrArg w (Fin.ext (by simp [hq1])))
    · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
  have hwp_lt_wl : wp < wl := hmono (Fin.mk_lt_mk.mpr (by omega))
  have hwl_lt : wl < L := hhi ⟨2 * q - 1, by omega⟩
  -- Build: P0 = O1(0) :: O2(2r..w0), dl = dl0 ++ O1(wp..wl),
  --        P2 = O2(wl..L-1, 0..x), P1 = (O1(1..x)).reverse (empty if x = 0!)
  let P0 : List V := f1 ⟨0, by omega⟩ :: fwdArc f2 (2 * r) (w0 - 2 * r + 1)
  let segL : List V := fwdArc f1 wp (wl - wp + 1)
  let P2 : List V := fwdArc f2 wl (L - wl + x + 1)
  let P1 : List V := (fwdArc f1 1 x).reverse
  let vs := ((P0 ++ dl0) ++ (segL ++ P2)) ++ P1
  have hP0_len : P0.length = w0 - 2 * r + 2 := by simp [P0, fwdArc_len]
  have hsegL_len : segL.length = wl - wp + 1 := fwdArc_len _ _ _
  have hP2_len : P2.length = L - wl + x + 1 := fwdArc_len _ _ _
  have hP1_len : P1.length = x := by simp [P1, fwdArc_len]
  have hvs_len : vs.length = L - 2 := by
    simp only [vs, List.length_append, hP0_len, hdl0_sum, hsegL_len, hP2_len, hP1_len]
    change w0 - 2 * r + 2 + (wp - w0 + 2 * q1) + (wl - wp + 1 + (L - wl + x + 1)) + x = L - 2
    dsimp only [w0, wp, wl, q1] at hlo hw0_le_wp hwp_lt_wl hwl_lt ⊢; omega
  have hP0_arc_ne : fwdArc f2 (2 * r) (w0 - 2 * r + 1) ≠ [] := by
    intro h; have := congrArg List.length h; rw [fwdArc_len, List.length_nil] at this; omega
  have hsegL_ne : segL ≠ [] := by intro h; have := congrArg List.length h; rw [hsegL_len, List.length_nil] at this; omega
  have hP2_ne : P2 ≠ [] := by intro h; have := congrArg List.length h; rw [hP2_len, List.length_nil] at this; omega
  -- Membership characterizations
  have hP0_mem : ∀ v ∈ P0, v = f1 ⟨0, by omega⟩ ∨ ∃ (u : ℕ) (hu : u < L), 2 * r ≤ u ∧ u ≤ w0 ∧ v = f2 ⟨u, hu⟩ := by
    intro v hv; rcases List.mem_cons.mp hv with rfl | hv'
    · exact Or.inl rfl
    · right; simp only [fwdArc, List.mem_map, List.mem_range] at hv'
      obtain ⟨s, hs, rfl⟩ := hv'; refine ⟨2 * r + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hsegL_mem : ∀ v ∈ segL, ∃ (u : ℕ) (hu : u < L), wp ≤ u ∧ u ≤ wl ∧ v = f1 ⟨u, hu⟩ := by
    intro v hv; simp only [segL, fwdArc, List.mem_map, List.mem_range] at hv
    obtain ⟨s, hs, rfl⟩ := hv; refine ⟨wp + s, by omega, by omega, by omega, ?_⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hP2_mem : ∀ v ∈ P2, ∃ (u : ℕ) (hu : u < L), (wl ≤ u ∨ u ≤ x) ∧ v = f2 ⟨u, hu⟩ := by
    intro v hv; simp only [P2, fwdArc, List.mem_map, List.mem_range] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    by_cases hlt : wl + s < L
    · refine ⟨wl + s, hlt, Or.inl (by omega), ?_⟩; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlt)
    · refine ⟨wl + s - L, by omega, Or.inr (by omega), ?_⟩
      congr 1; apply Fin.ext; change (wl + s) % L = wl + s - L
      conv_lhs => rw [show wl + s = L + (wl + s - L) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hP1_mem : ∀ v ∈ P1, ∃ (u : ℕ) (hu : u < L), 1 ≤ u ∧ u ≤ x ∧ v = f1 ⟨u, hu⟩ := by
    intro v hv; simp only [P1, List.mem_reverse, fwdArc, List.mem_map, List.mem_range] at hv
    obtain ⟨s, hs, rfl⟩ := hv; refine ⟨1 + s, by omega, by omega, by omega, ?_⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  -- Nodup
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f2 hf2 _ _ (by omega)⟩
    intro h; simp only [fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hdisj _ _ heq.symm
  have hP0dl_nd : (P0 ++ dl0).Nodup := by
    rw [List.nodup_append]; refine ⟨hP0_nd, hdl0_nd, ?_⟩
    intro a ha b' hb' heq; subst heq
    rcases hP0_mem a ha with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩
    · rcases hdl0_mem _ hb' with ⟨u2, hu2, hu2_ge, _, h⟩ | ⟨u2, hu2, _, _, h⟩
      · have hfv : 0 = u2 := congrArg Fin.val (hf1 h); dsimp only [b] at hu2_ge; omega
      · exact hdisj _ _ h
    · rcases hdl0_mem _ hb' with ⟨u2, hu2, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
      · exact hdisj _ _ h.symm
      · have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [b, w0] at hu1_le hu2_gt; omega
  have hsegP2_nd : (segL ++ P2).Nodup := by
    rw [List.nodup_append]; refine ⟨fwdArc_nodup f1 hf1 _ _ (by omega), fwdArc_nodup f2 hf2 _ _ (by omega), ?_⟩
    intro a ha b' hb' heq; subst heq
    obtain ⟨_, _, _, _, rfl⟩ := hsegL_mem a ha; obtain ⟨_, _, _, h⟩ := hP2_mem _ hb'; exact hdisj _ _ h
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨?_, List.nodup_reverse.mpr (fwdArc_nodup f1 hf1 _ _ (by omega)), ?_⟩
    · rw [List.nodup_append]; refine ⟨hP0dl_nd, hsegP2_nd, ?_⟩
      intro a ha b' hb' heq; subst heq
      rcases List.mem_append.mp ha with ha0 | hadl
      · rcases hP0_mem a ha0 with rfl | ⟨u1, hu1, hu1_ge, hu1_le, rfl⟩
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hsegL_mem _ hb1
            have hfv : 0 = u2 := congrArg Fin.val (hf1 h); dsimp only [w0, wp] at hu2_ge hw0_le_wp hlo; omega
          · obtain ⟨_, _, _, h⟩ := hP2_mem _ hb2; exact hdisj _ _ h
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨_, _, _, _, h⟩ := hsegL_mem _ hb1; exact hdisj _ _ h.symm
          · obtain ⟨u2, hu2, hu2_c, h⟩ := hP2_mem _ hb2
            have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [w0, wp, wl] at hu1_le hw0_le_wp hwp_lt_wl hu2_c
            rcases hu2_c with hge | hle <;> omega
      · rcases hdl0_mem a hadl with ⟨u1, hu1, _, hu1_lt, rfl⟩ | ⟨u1, hu1, hu1_gt, hu1_le, rfl⟩
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hsegL_mem _ hb1
            have hfv : u1 = u2 := congrArg Fin.val (hf1 h); dsimp only [b, wp] at hu1_lt hu2_ge; omega
          · obtain ⟨_, _, _, h⟩ := hP2_mem _ hb2; exact hdisj _ _ h
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨_, _, _, _, h⟩ := hsegL_mem _ hb1; exact hdisj _ _ h.symm
          · obtain ⟨u2, hu2, hu2_c, h⟩ := hP2_mem _ hb2
            have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [b, w0, wp, wl] at hu1_gt hu1_le hlo hwp_lt_wl hu2_c
            rcases hu2_c with hge | hle <;> omega
    · intro a ha b' hb' heq; subst heq
      obtain ⟨u2, hu2, hu2_lo, hu2_hi, rfl⟩ := hP1_mem _ hb'
      rcases List.mem_append.mp ha with ha1 | ha2
      · rcases List.mem_append.mp ha1 with ha0 | hadl
        · rcases hP0_mem _ ha0 with h | ⟨_, _, _, _, h⟩
          · have hfv : u2 = 0 := congrArg Fin.val (hf1 h); omega
          · exact hdisj _ _ h
        · rcases hdl0_mem _ hadl with ⟨u1, hu1, hu1_ge, _, h⟩ | ⟨_, _, _, _, h⟩
          · have hfv : u2 = u1 := congrArg Fin.val (hf1 h); dsimp only [b, w0] at hu1_ge hlo; omega
          · exact hdisj _ _ h
      · rcases List.mem_append.mp ha2 with haS | haP2
        · obtain ⟨u1, hu1, hu1_ge, _, h⟩ := hsegL_mem _ haS
          have hfv : u2 = u1 := congrArg Fin.val (hf1 h); dsimp only [w0, wp] at hu1_ge hw0_le_wp hlo; omega
        · obtain ⟨_, _, _, h⟩ := hP2_mem _ haP2; exact hdisj _ _ h
  -- Endpoints & IsChain
  have hP0_ch : P0.IsChain G.Adj := by
    have : P0 = [f1 ⟨0, by omega⟩] ++ fwdArc f2 (2 * r) (w0 - 2 * r + 1) := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
    intro _ hne; simp only [List.getLast_singleton, fwdArc_head _ _ _ hne]
    rw [show (⟨(2 * r) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨2 * r, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]
    exact hpiv
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 ⟨w0, by omega⟩ := by
    simp only [P0, List.getLast_cons hP0_arc_ne, fwdArc_last _ _ _ hP0_arc_ne]
    congr 1; apply Fin.ext; change (2 * r + (w0 - 2 * r + 1 - 1)) % L = w0
    rw [show 2 * r + (w0 - 2 * r + 1 - 1) = w0 by omega, Nat.mod_eq_of_lt (by omega)]
  have hsegL_head : segL.head hsegL_ne = f1 ⟨wp, by omega⟩ := by
    rw [fwdArc_head _ _ _ hsegL_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hsegL_last : segL.getLast hsegL_ne = f1 ⟨wl, by omega⟩ := by
    rw [fwdArc_last _ _ _ hsegL_ne]; congr 1; apply Fin.ext
    change (wp + (wl - wp + 1 - 1)) % L = wl
    rw [show wp + (wl - wp + 1 - 1) = wl by omega, Nat.mod_eq_of_lt (by omega)]
  have hP2_head : P2.head hP2_ne = f2 ⟨wl, by omega⟩ := by
    rw [fwdArc_head _ _ _ hP2_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hP2_last : P2.getLast hP2_ne = f2 ⟨x, by omega⟩ := by
    rw [fwdArc_last _ _ _ hP2_ne]; congr 1; apply Fin.ext
    change (wl + (L - wl + x + 1 - 1)) % L = x
    rw [show wl + (L - wl + x + 1 - 1) = L + x by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsegP2_ch : (segL ++ P2).IsChain G.Adj := by
    apply isChain_append segL P2 (fwdArc_chain (by omega) f1 hcyc1 _ _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
    intro _ _; rw [hsegL_last, hP2_head]; exact hadj ⟨2 * q - 1, by omega⟩
  have hP0dl_ch : (P0 ++ dl0).IsChain G.Adj := by
    apply isChain_append P0 dl0 hP0_ch hdl0_ch
    intro _ hne; rw [hP0_last, (hdl0_end hne).1]; exact (hadj ⟨0, by omega⟩).symm
  have hbody_ch : ((P0 ++ dl0) ++ (segL ++ P2)).IsChain G.Adj := by
    apply isChain_append (P0 ++ dl0) (segL ++ P2) hP0dl_ch hsegP2_ch
    intro _ _
    rw [List.head_append_of_ne_nil hsegL_ne, hsegL_head]
    by_cases hdl0_e : dl0 = []
    · have hq1_0 : q1 = 0 := by have := congrArg List.length hdl0_e; simp [hdl0_sum] at this; omega
      have hwp_eq : wp = w0 := by dsimp only [w0, wp]; congr 1; exact Fin.ext (by simp [hq1_0])
      simp only [hdl0_e, List.append_nil, hP0_last]
      rw [show f1 ⟨wp, by omega⟩ = f1 ⟨w0, by omega⟩ from congrArg f1 (Fin.ext hwp_eq)]
      exact (hadj ⟨0, by omega⟩).symm
    · rw [List.getLast_append_of_ne_nil _ hdl0_e, (hdl0_end hdl0_e).2]
      exact (hadj ⟨2 * q1, by omega⟩).symm
  have hch : vs.IsChain G.Adj := by
    apply isChain_append ((P0 ++ dl0) ++ (segL ++ P2)) P1 hbody_ch
      (isChain_reverse_symm (fwdArc_chain (by omega) f1 hcyc1 _ _))
    intro _ hP1_ne
    have hx_pos : 1 ≤ x := by by_contra h0; exact hP1_ne (by simp [P1, fwdArc, show x = 0 by omega])
    have hne_sp : segL ++ P2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP2_ne
    rw [List.getLast_append_of_ne_nil _ hne_sp, List.getLast_append_of_ne_nil _ hP2_ne, hP2_last]
    have hP1_head : P1.head hP1_ne = f1 ⟨x, by omega⟩ := by
      have hne' : fwdArc f1 1 x ≠ [] := by intro h; simp [P1, h] at hP1_ne
      simp only [P1, List.head_reverse, fwdArc_last _ _ _ hne']
      congr 1; apply Fin.ext; change (1 + (x - 1)) % L = x
      rw [show 1 + (x - 1) = x by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hP1_head]; exact hx_adj.symm
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne_vs : vs ≠ [] := by intro h; have := congrArg List.length h; rw [hvs_len] at this; simp at this; omega
    rw [← List.getLast_eq_getElem hne_vs, ← List.head_eq_getElem_zero hne_vs]
    have hne_p0 : P0 ≠ [] := List.cons_ne_nil _ _
    have hne_p0dl : P0 ++ dl0 ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0 _
    have hne_body : (P0 ++ dl0) ++ (segL ++ P2) ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0dl _
    have hhead : vs.head hne_vs = f1 ⟨0, by omega⟩ := by
      simp only [vs, List.head_append_of_ne_nil hne_body,
        List.head_append_of_ne_nil hne_p0dl, List.head_append_of_ne_nil hne_p0, P0, List.head_cons]
    rw [hhead]
    by_cases hx0 : x = 0
    · have hP1_nil : P1 = [] := by simp [P1, fwdArc, hx0]
      have hne_sp : segL ++ P2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP2_ne
      simp only [vs, hP1_nil, List.append_nil, List.getLast_append_of_ne_nil _ hne_sp,
        List.getLast_append_of_ne_nil _ hP2_ne, hP2_last]
      have h0eq : (⟨x, by omega⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext hx0
      rw [h0eq]; exact (hx_adj.symm |> fun h => by rwa [h0eq] at h)
    · have hP1_ne : P1 ≠ [] := by intro h; have := congrArg List.length h; rw [hP1_len, List.length_nil] at this; omega
      have hne' : fwdArc f1 1 x ≠ [] := by intro h; simp [P1, h] at hP1_ne
      simp only [vs, List.getLast_append_of_ne_nil _ hP1_ne, P1, List.getLast_reverse, fwdArc_head _ _ _ hne']
      have h1 : (⟨1 % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ + 1 := by
        apply Fin.ext; rw [fin_val_add_one (by omega), if_pos (by dsimp only; omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]; exact (hcyc1 _).symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rw [hvs_len] at hcyc; exact hno hcyc

/-- Single-vertex detour cycle of length `L - 4 + 2 = L - 2` on `C_L`. -/
private lemma single_detour_gap4 {V : Type*} {G : SimpleGraph V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    {f : Fin L → V} (hf : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    (v : V) (hv : ∀ i, f i ≠ v) (a : Fin L)
    (h1 : G.Adj v (f a)) (h2 : G.Adj v (f (a + ⟨4, by omega⟩))) :
    cycleGraph (L - 2) ⊑ G := by
  let A := fwdArc f (a.val + 4) (L - 3)
  let vs := v :: A
  have hA_len : A.length = L - 3 := fwdArc_len _ _ _
  have hvs_len : vs.length = L - 2 := by simp [vs, hA_len]; omega
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; rw [hA_len, List.length_nil] at this; omega
  have hnd : vs.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f hf _ _ (by omega)⟩
    intro h; simp only [A, fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hv _ heq
  have hA_head : A.head hA_ne = f (a + ⟨4, by omega⟩) := by
    rw [fwdArc_head _ _ _ hA_ne]; congr 1
  have hA_last : A.getLast hA_ne = f a := by
    rw [fwdArc_last _ _ _ hA_ne]; congr 1; apply Fin.ext
    change (a.val + 4 + (L - 3 - 1)) % L = a.val
    rw [show a.val + 4 + (L - 3 - 1) = L + a.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
  have hch : vs.IsChain G.Adj := by
    have : vs = [v] ++ A := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f hcyc _ _)
    intro _ _; simp only [List.getLast_singleton]; rw [hA_head]; exact h2
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := List.cons_ne_nil _ _
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne]
    simp only [vs, List.getLast_cons hA_ne, List.head_cons, hA_last]; exact h1.symm
  have hc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rwa [hvs_len] at hc

/-- Exact 1-pivot exclusion for `L1 = L2 = L`: if `f1 0 ~ f2 (2*r)` (`2 <= r <= (L - 1) / 2`),
then `|{i : Fin L | f1 i ~ f2 i}| <= 2 * r - 1`. -/
private lemma one_pivot_equal_norm {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : ℕ} [NeZero L] (hL : 13 ≤ L) (_hodd : Odd L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G))
    {r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : 2 * r < L)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩)) :
    ((Finset.range L).filter (fun v => ∃ hv : v < L, G.Adj (f1 ⟨v, hv⟩) (f2 ⟨v, hv⟩))).card ≤
      2 * r - 1 := by
  let D0 := (Finset.range L).filter (fun v => ∃ hv : v < L, G.Adj (f1 ⟨v, hv⟩) (f2 ⟨v, hv⟩))
  -- 1. r - 2 and r + 2 are forbidden in D0!
  have hforb_m : r - 2 ∉ D0 := by
    intro hmem
    have hadj : G.Adj (f1 ⟨r - 2, by omega⟩) (f2 ⟨r - 2, by omega⟩) := (Finset.mem_filter.mp hmem).2.2
    by_cases hr2 : r = 2
    · subst hr2
      exact hno (single_detour_gap4 (by omega) hf2 hcyc2 (f1 ⟨0, by omega⟩)
        (fun j h => hdisj _ _ h.symm) ⟨0, by omega⟩ hadj (by simpa using hpiv))
    · have ha : (⟨0, by omega⟩ : Fin L) ≠ ⟨r - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
      have hb : (⟨2 * r, by omega⟩ : Fin L) ≠ ⟨r - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
      have h1 : ((⟨r - 2, by omega⟩ : Fin L) - ⟨0, by omega⟩).val = r - 2 := by
        rw [Fin.val_sub]; simp [Nat.mod_eq_of_lt (by omega : r - 2 < L)]
      have h2 : ((⟨r - 2, by omega⟩ : Fin L) - ⟨2 * r, by omega⟩).val = L - r - 2 := by
        rw [Fin.val_sub]; dsimp only
        rw [show L - 2 * r + (r - 2) = L - r - 2 by omega, Nat.mod_eq_of_lt (by omega)]
      have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb hpiv hadj
        (Or.inl h1.symm) (Or.inl h2.symm)
      rw [show r - 2 + (L - r - 2) + 2 = L - 2 by omega] at hc; exact hno hc
  have hforb_p : r + 2 ∉ D0 := by
    intro hmem
    have hadj : G.Adj (f1 ⟨r + 2, by omega⟩) (f2 ⟨r + 2, by omega⟩) := (Finset.mem_filter.mp hmem).2.2
    by_cases hr2 : r = 2
    · subst hr2
      exact hno (single_detour_gap4 (by omega) hf1 hcyc1 (f2 ⟨4, by omega⟩)
        (fun i h => hdisj _ _ h) ⟨0, by omega⟩ hpiv.symm (by simpa using hadj.symm))
    · have ha : (⟨0, by omega⟩ : Fin L) ≠ ⟨r + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
      have hb : (⟨2 * r, by omega⟩ : Fin L) ≠ ⟨r + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
      have h1 : ((⟨0, by omega⟩ : Fin L) - ⟨r + 2, by omega⟩).val = L - r - 2 := by
        rw [Fin.val_sub]; dsimp only
        rw [show L - (r + 2) + 0 = L - r - 2 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2 : ((⟨2 * r, by omega⟩ : Fin L) - ⟨r + 2, by omega⟩).val = r - 2 := by
        rw [Fin.val_sub]; dsimp only
        rw [show L - (r + 2) + 2 * r = L + (r - 2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb hpiv hadj
        (Or.inr h1.symm) (Or.inr h2.symm)
      rw [show L - r - 2 + (r - 2) + 2 = L - 2 by omega] at hc; exact hno hc
  -- 2. Partition D0 into Core = {r-1, r, r+1} and Rest = A ∪ B' ∪ Spost
  let A := D0.filter (fun v => v + 3 ≤ r)
  let B' := D0.filter (fun v => r + 3 ≤ v ∧ v ≤ 2 * r)
  let Spost := D0.filter (fun v => 2 * r < v)
  let Core := Finset.Icc (r - 1) (r + 1)
  have hsub : D0 ⊆ Core ∪ (A ∪ (B' ∪ Spost)) := by
    intro v hv
    have hvL : v < L := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    by_cases h1 : v + 3 ≤ r
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h1⟩))
    · by_cases h2 : v = r - 2
      · subst h2; exact absurd hv hforb_m
      · by_cases h3 : v ≤ r + 1
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
        · by_cases h4 : v = r + 2
          · subst h4; exact absurd hv hforb_p
          · by_cases h5 : v ≤ 2 * r
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, by omega, h5⟩)))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, by omega⟩)))
  have hCore_card : Core.card = 3 := by simp [Core]; omega
  have hD0_le : D0.card ≤ 3 + A.card + B'.card + Spost.card := by
    calc D0.card ≤ (Core ∪ (A ∪ (B' ∪ Spost))).card := Finset.card_le_card hsub
      _ ≤ Core.card + (A ∪ (B' ∪ Spost)).card := Finset.card_union_le _ _
      _ ≤ Core.card + (A.card + (B' ∪ Spost).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ Core.card + (A.card + (B'.card + Spost.card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ = 3 + A.card + B'.card + Spost.card := by omega
  -- 3. Bound Spost.card <= 2 * r - 4
  have hSpost_le : Spost.card ≤ 2 * r - 4 := by
    by_contra hgt; push Not at hgt
    let eS := Spost.orderEmbOfFin rfl
    let b : Fin (2 * (r - 2) + 1) → ℕ := fun i => eS ⟨i.val, by omega⟩
    have hmb : StrictMono b := fun i j hij => eS.strictMono (Fin.mk_lt_mk.mpr hij)
    have hbm : ∀ i, b i ∈ Spost := fun i => Finset.orderEmbOfFin_mem Spost rfl _
    exact eq_detour_odd hL hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo hr_hi hpiv b hmb
      (Finset.mem_filter.mp (hbm ⟨0, by omega⟩)).2
      (fun i => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hbm i)).1).1)
      (fun i => (Finset.mem_filter.mp (Finset.mem_filter.mp (hbm i)).1).2.2)
  -- If r = 2, A = B' = Spost = ∅!
  by_cases hr2 : r = 2
  · have hA0 : A.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v _ => by omega))
    have hB0 : B'.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v _ => by omega))
    have hS0 : Spost.card = 0 := by omega
    change D0.card ≤ 2 * r - 1; omega
  have hr3 : 3 ≤ r := by omega
  -- 4. 1-end left exclusion: if x ∈ A and 2*(r - 2 - x) <= Spost.card, False!
  have hleft_forb : ∀ x ∈ A, Spost.card < 2 * (r - 2 - x) := by
    intro x hx
    have hx_le : x ≤ r - 3 := by have := (Finset.mem_filter.mp hx).2; omega
    have hx_adj : G.Adj (f1 ⟨x, by omega⟩) (f2 ⟨x, by omega⟩) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
    by_contra hge; push Not at hge
    let q := r - 2 - x
    let eS := Spost.orderEmbOfFin rfl
    let w : Fin (2 * q) → ℕ := fun i => eS ⟨i.val, by omega⟩
    have hmw : StrictMono w := fun i j hij => eS.strictMono (Fin.mk_lt_mk.mpr hij)
    have hwm : ∀ i, w i ∈ Spost := fun i => Finset.orderEmbOfFin_mem Spost rfl _
    exact eq_detour_even_left hL hf1 hf2 hdisj hcyc1 hcyc2 hno hr3 hr_hi hx_le (by dsimp only [q]; omega)
      (by dsimp only [q]; omega) hpiv hx_adj w hmw
      (le_of_lt (Finset.mem_filter.mp (hwm ⟨0, by omega⟩)).2)
      (fun i => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hwm i)).1).1)
      (fun i => (Finset.mem_filter.mp (Finset.mem_filter.mp (hwm i)).1).2.2)
  -- 5. 1-end right exclusion by involution g1(i) = f2(2r - i), g2(j) = f1(2r - j)!
  have hright_forb : ∀ y ∈ B', Spost.card < 2 * (r - 2 - (2 * r - y)) := by
    intro y hy
    have hy_lo : r + 3 ≤ y := (Finset.mem_filter.mp hy).2.1
    have hy_hi : y ≤ 2 * r := (Finset.mem_filter.mp hy).2.2
    have hy_adj : G.Adj (f1 ⟨y, by omega⟩) (f2 ⟨y, by omega⟩) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2
    by_contra hge; push Not at hge
    let g1 : Fin L → V := fun i => f2 (⟨2 * r, by omega⟩ - i)
    let g2 : Fin L → V := fun j => f1 (⟨2 * r, by omega⟩ - j)
    have hg1 : Function.Injective g1 := fun a b h => sub_right_inj.mp (hf2 h)
    have hg2 : Function.Injective g2 := fun a b h => sub_right_inj.mp (hf1 h)
    have hgdisj : ∀ i j, g1 i ≠ g2 j := fun i j h => hdisj _ _ h.symm
    have hg1_cyc : ∀ i : Fin L, G.Adj (g1 i) (g1 (i + 1)) := by
      intro i; simp only [g1]
      rw [show (⟨2 * r, by omega⟩ : Fin L) - i = (⟨2 * r, by omega⟩ - (i + 1)) + 1 by abel]
      exact (hcyc2 _).symm
    have hg2_cyc : ∀ j : Fin L, G.Adj (g2 j) (g2 (j + 1)) := by
      intro j; simp only [g2]
      rw [show (⟨2 * r, by omega⟩ : Fin L) - j = (⟨2 * r, by omega⟩ - (j + 1)) + 1 by abel]
      exact (hcyc1 _).symm
    have hgpiv : G.Adj (g1 ⟨0, by omega⟩) (g2 ⟨2 * r, by omega⟩) := by
      simp only [g1, g2, show (⟨2 * r, by omega⟩ : Fin L) - ⟨0, by omega⟩ = ⟨2 * r, by omega⟩ from
        Fin.ext (by rw [Fin.val_sub]; simp [Nat.mod_eq_of_lt (by omega : 2 * r < L)]),
        sub_self]
      exact hpiv.symm
    let x := 2 * r - y
    have hgx_adj : G.Adj (g1 ⟨x, by omega⟩) (g2 ⟨x, by omega⟩) := by
      have hsub : (⟨2 * r, by omega⟩ : Fin L) - ⟨x, by omega⟩ = ⟨y, by omega⟩ := by
        apply Fin.ext; rw [Fin.val_sub]; dsimp only [x]
        rw [show L - (2 * r - y) + 2 * r = L + y by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [g1, g2, hsub]; exact hy_adj.symm
    let Spost' := Spost.image (fun v => L + 2 * r - v)
    have hSpost'_card : Spost'.card = Spost.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      dsimp only at hab
      have ha1 := (Finset.mem_filter.mp ha).2
      have hb1 := (Finset.mem_filter.mp hb).2
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      omega
    let q := r - 2 - x
    let eS := Spost'.orderEmbOfFin rfl
    let w : Fin (2 * q) → ℕ := fun i => eS ⟨i.val, by omega⟩
    have hmw : StrictMono w := fun i j hij => eS.strictMono (Fin.mk_lt_mk.mpr hij)
    have hwm : ∀ i, w i ∈ Spost' := fun i => Finset.orderEmbOfFin_mem Spost' rfl _
    have hw_prop : ∀ i, 2 * r < w i ∧ w i < L ∧ G.Adj (g1 ⟨w i, by
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (hwm i)
        have hv1 := (Finset.mem_filter.mp hv).2
        have hv2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        omega⟩) (g2 ⟨w i, by
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (hwm i)
        have hv1 := (Finset.mem_filter.mp hv).2
        have hv2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        omega⟩) := by
      intro i
      obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (hwm i)
      have hv1 := (Finset.mem_filter.mp hv).2
      have hv2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      have hvadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
      refine ⟨by omega, by omega, ?_⟩
      have hsub : (⟨2 * r, by omega⟩ : Fin L) - ⟨w i, by omega⟩ = ⟨v, hv2⟩ := by
        apply Fin.ext; rw [Fin.val_sub]; dsimp only
        rw [show L - w i + 2 * r = v by omega, Nat.mod_eq_of_lt hv2]
      simp only [g1, g2, hsub]; exact hvadj.symm
    exact eq_detour_even_left hL hg1 hg2 hgdisj hg1_cyc hg2_cyc hno hr3 hr_hi (by dsimp only [x]; omega)
      (by dsimp only [q, x]; omega) (by dsimp only [q, x]; omega) hgpiv hgx_adj w hmw
      (le_of_lt (hw_prop ⟨0, by omega⟩).1) (fun i => (hw_prop i).2.1) (fun i => (hw_prop i).2.2)
  -- 6. Combine! Let h = Spost.card / 2!
  let h := Spost.card / 2
  have hA_sub : A ⊆ Finset.range (r - 2 - h) := by
    intro x hx; rw [Finset.mem_range]
    have h1 := hleft_forb x hx
    have h2 := (Finset.mem_filter.mp hx).2
    dsimp only [h] at *; omega
  have hB_sub : B'.image (fun y => 2 * r - y) ⊆ Finset.range (r - 2 - h) := by
    intro b hb; rw [Finset.mem_range]
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have h1 := hright_forb y hy
    have h2 := (Finset.mem_filter.mp hy).2
    dsimp only [h] at *; omega
  have hB_img_card : (B'.image (fun y => 2 * r - y)).card = B'.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    dsimp only at hab
    have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb).2; omega
  have hA_le : A.card ≤ r - 2 - h := le_trans (Finset.card_le_card hA_sub) (by simp)
  have hB_le : B'.card ≤ r - 2 - h := by
    rw [← hB_img_card]; exact le_trans (Finset.card_le_card hB_sub) (by simp)
  change D0.card ≤ 2 * r - 1
  by_cases hev : Spost.card % 2 = 0
  · dsimp only [h] at hA_le hB_le; omega
  · -- Spost.card = 2*h + 1 (odd)! If A.card + B'.card + Spost.card >= 2*r - 3, equality holds everywhere!
    by_contra hgt
    have hA_eq : A.card = r - 2 - h := by dsimp only [h] at hA_le hB_le; omega
    have hB_eq : B'.card = r - 2 - h := by dsimp only [h] at hA_le hB_le; omega
    have hr_gt_h : h + 3 ≤ r := by dsimp only [h] at hA_eq; omega
    have hA_full : A = Finset.range (r - 2 - h) :=
      Finset.eq_of_subset_of_card_le hA_sub (by rw [Finset.card_range, hA_eq])
    have hB_full : B'.image (fun y => 2 * r - y) = Finset.range (r - 2 - h) :=
      Finset.eq_of_subset_of_card_le hB_sub (by rw [Finset.card_range, hB_img_card, hB_eq])
    -- Hence x = r - 3 - h ∈ A AND 2*r ∈ B' (since 0 ∈ B'.image (2*r - ·))!
    have hx_in : r - 3 - h ∈ A := by rw [hA_full, Finset.mem_range]; omega
    have h0_in : 0 ∈ B'.image (fun y => 2 * r - y) := by rw [hB_full, Finset.mem_range]; omega
    obtain ⟨y0, hy0, hy0_eq⟩ := Finset.mem_image.mp h0_in
    have hy0_val : y0 = 2 * r := by have := (Finset.mem_filter.mp hy0).2; omega
    have h2r_adj : G.Adj (f1 ⟨2 * r, by omega⟩) (f2 ⟨2 * r, by omega⟩) := by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0).1).2.2
      rwa [show (⟨y0, by omega⟩ : Fin L) = ⟨2 * r, by omega⟩ from Fin.ext hy0_val] at this
    have hx_adj : G.Adj (f1 ⟨r - 3 - h, by omega⟩) (f2 ⟨r - 3 - h, by omega⟩) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx_in).1).2.2
    -- Apply eq_detour_even_left with x = r - 3 - h, q = h + 1, and w = (2*r) :: Spost!
    let eS := Spost.orderEmbOfFin rfl
    let w : Fin (2 * (h + 1)) → ℕ := fun i =>
      if hi0 : i.val = 0 then 2 * r else eS ⟨i.val - 1, by dsimp only [h]; omega⟩
    have hmw : StrictMono w := by
      intro i j hij
      dsimp only [w]
      split_ifs with h1 h2 h2
      · omega
      · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Spost rfl _)).2
      · omega
      · exact eS.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hwhi : ∀ i, w i < L := by
      intro i; dsimp only [w]; split_ifs with h1
      · omega
      · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.orderEmbOfFin_mem Spost rfl _)).1).1
    have hwadj : ∀ i, G.Adj (f1 ⟨w i, hwhi i⟩) (f2 ⟨w i, hwhi i⟩) := by
      intro i; dsimp only [w]; split_ifs with h1
      · exact h2r_adj
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.orderEmbOfFin_mem Spost rfl _)).1).2.2
    exact eq_detour_even_left hL hf1 hf2 hdisj hcyc1 hcyc2 hno hr3 hr_hi (by omega) (by omega)
      (by omega) hpiv hx_adj w hmw (by simp [w]) hwhi hwadj

/-- Shift-invariant 1-pivot exclusion for `L1 = L2 = L`: for `2 <= r <= (L - 1) / 2`,
if `t1 = t2 + 2*r` and `D(t1)` is nonempty, then `|D(t2)| <= 2 * r - 1`. -/
private lemma one_pivot_equal_dir {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : ℕ} [NeZero L] (hL : 13 ≤ L) (hodd : Odd L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G))
    {t1 t2 : Fin L} {r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : 2 * r < L)
    (ht_eq : t1 = t2 + ⟨2 * r, hr_hi⟩)
    (h1ne : ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t1 + v)))).Nonempty) :
    ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t2 + v)))).card ≤
      2 * r - 1 := by
  obtain ⟨v1, hv1⟩ := h1ne
  have hv1_adj : G.Adj (f1 v1) (f2 (t1 + v1)) := (Finset.mem_filter.mp hv1).2
  let g1 : Fin L → V := fun i => f1 (v1 + i)
  let g2 : Fin L → V := fun j => f2 (t2 + v1 + j)
  have hg1 : Function.Injective g1 := fun a b h => add_left_cancel (hf1 h)
  have hg2 : Function.Injective g2 := fun a b h => add_left_cancel (hf2 h)
  have hgdisj : ∀ i j, g1 i ≠ g2 j := fun i j => hdisj _ _
  have hg1_cyc : ∀ i : Fin L, G.Adj (g1 i) (g1 (i + 1)) := fun i => by
    simp only [g1, ← add_assoc]; exact hcyc1 _
  have hg2_cyc : ∀ j : Fin L, G.Adj (g2 j) (g2 (j + 1)) := fun j => by
    simp only [g2, ← add_assoc]; exact hcyc2 _
  have hgpiv : G.Adj (g1 ⟨0, by omega⟩) (g2 ⟨2 * r, hr_hi⟩) := by
    have h1 : v1 + (⟨0, by omega⟩ : Fin L) = v1 := by
      have : (⟨0, by omega⟩ : Fin L) = 0 := Fin.ext rfl
      rw [this, add_zero]
    have h2 : t2 + v1 + ⟨2 * r, hr_hi⟩ = t1 + v1 := by rw [ht_eq]; abel
    simp only [g1, g2, h1, h2]; exact hv1_adj
  have hcard : ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t2 + v)))).card =
      ((Finset.range L).filter (fun v => ∃ hv : v < L, G.Adj (g1 ⟨v, hv⟩) (g2 ⟨v, hv⟩))).card := by
    refine Finset.card_bij (fun v _ => (v - v1).val) ?_ ?_ ?_
    · intro v hv
      have hadj := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (v - v1).isLt, (v - v1).isLt, ?_⟩
      simp only [g1, g2, Fin.eta, add_sub_cancel, show t2 + v1 + (v - v1) = t2 + v by abel]
      exact hadj
    · intro a _ b _ hab; exact sub_left_inj.mp (Fin.ext hab)
    · intro u hu
      have huL := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have hadj := (Finset.mem_filter.mp hu).2.2
      refine ⟨v1 + ⟨u, huL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa only [g1, g2, add_assoc] using hadj
  rw [hcard]
  exact one_pivot_equal_norm hL hodd hg1 hg2 hgdisj hg1_cyc hg2_cyc hno hr_lo hr_hi hgpiv

/-- Reverse direction for `L1 = L2 = L`: if `t1 = t2 + 2*r` and `D(t2)` is nonempty, `|D(t1)| <= 2 * r - 1`. -/
private lemma one_pivot_equal_rev {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : ℕ} [NeZero L] (hL : 13 ≤ L) (hodd : Odd L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G))
    {t1 t2 : Fin L} {r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : 2 * r < L)
    (ht_eq : t1 = t2 + ⟨2 * r, hr_hi⟩)
    (h2ne : ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t2 + v)))).Nonempty) :
    ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t1 + v)))).card ≤
      2 * r - 1 := by
  -- Swap f1 and f2: f1(v) ~ f2(t + v) <=> f2(u) ~ f1((-t) + u)!
  have hswap : ∀ t : Fin L,
      ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t + v)))).card =
      ((Finset.univ : Finset (Fin L)).filter (fun u => G.Adj (f2 u) (f1 ((-t) + u)))).card := by
    intro t
    refine Finset.card_bij (fun v _ => t + v) ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [show (-t) + (t + v) = v by abel]; exact (Finset.mem_filter.mp hv).2.symm
    · intro a _ b _ hab; exact add_left_cancel hab
    · intro u hu
      refine ⟨(-t) + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
      rw [show t + ((-t) + u) = u by abel]; exact (Finset.mem_filter.mp hu).2.symm
  rw [hswap t1]
  have h2ne' : ((Finset.univ : Finset (Fin L)).filter (fun u => G.Adj (f2 u) (f1 ((-t2) + u)))).Nonempty := by
    rw [← Finset.card_pos, ← hswap t2]; exact Finset.card_pos.mpr h2ne
  have ht' : -t2 = (-t1) + ⟨2 * r, hr_hi⟩ := by rw [ht_eq]; abel
  exact one_pivot_equal_dir hL hodd hf2 hf1 (fun i j h => hdisj j i h.symm) hcyc2 hcyc1 hno
    hr_lo hr_hi ht' h2ne'

/-- Shared greedy peak packing on `Fin L2`: given parameters `k0, T, C` and radius function `R : ℕ → ℕ`
satisfying exclusion and local cluster density `<= C`, proves `∑ i, x i <= C * L2`. -/
private lemma greedy_peak_pack {L2 : ℕ} [NeZero L2] (hL2 : 13 ≤ L2)
    (k0 T C : ℕ) (hk0 : 1 ≤ k0) (h2k0 : 2 * k0 + 1 < L2) (hT_pos : 1 ≤ T) (hT_le : T - 1 ≤ C)
    (R : ℕ → ℕ) (x : Fin L2 → ℕ)
    (hR_mono : ∀ a b, a ≤ b → R a ≤ R b)
    (hR_hi : ∀ i, R (x i) ≤ (L2 - 1) / 2)
    (hpivot : ∀ i j : Fin L2, ∀ r : ℕ,
      k0 + 1 ≤ r → r ≤ R (x i) → ((i - j).val = r ∨ (j - i).val = r) → x j = 0)
    (hpair_ex : ∀ i j : Fin L2, ((i - j).val = k0 + 1 ∨ (j - i).val = k0 + 1) → T ≤ x i → x j = 0)
    (hclust : ∀ p : Fin L2, T ≤ x p → x p + k0 * max (x p) (2 * (T - 1)) ≤ C * (R (x p) + 1)) :
    ∑ i : Fin L2, x i ≤ C * L2 := by
  have hceil_floor : ∀ A B : ℕ, (A + 1) / 2 + B / 2 ≤ max A B := by intro A B; omega
  have hgreedy : ∀ (m : ℕ) (S : Finset (Fin L2)), S.card ≤ m →
      ∃ (P : Finset (Fin L2)),
        (∀ p ∈ P, p ∈ S ∧ T ≤ x p) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
          max (R (x p)) (R (x q)) + 1 ≤ min (p - q).val (q - p).val) ∧
        (∀ v ∈ S, (∃ p ∈ P, min (p - v).val (v - p).val ≤ k0 ∧ x v ≤ x p) ∨
          (x v < T ∧ ∀ p ∈ P, R (x p) + 1 ≤ min (p - v).val (v - p).val ∨ x v = 0)) := by
    intro m
    induction m with
    | zero =>
      intro S hS; have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst h0
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro S hS
      let heavy := S.filter (fun v => T ≤ x v)
      by_cases hne : heavy.Nonempty
      · obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image heavy x hne
        have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
        have hpT : T ≤ x p := (Finset.mem_filter.mp hp_mem).2
        let Cl := S.filter (fun v => min (p - v).val (v - p).val ≤ k0)
        let S' := S \ Cl
        have hpCl : p ∈ Cl := Finset.mem_filter.mpr ⟨hpS, by simp⟩
        have hS'_lt : S'.card ≤ m := by
          have hsub : S' ⊆ S.erase p := fun v hv =>
            Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ hpCl), (Finset.mem_sdiff.mp hv).1⟩
          have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hpS] at this; omega
        obtain ⟨P', hP'_mem, hP'_sep, hP'_cov⟩ := ih S' hS'_lt
        have hp_sep_S' : ∀ v ∈ S', 0 < x v → R (x p) + 1 ≤ min (p - v).val (v - p).val := by
          intro v hvS' hxv_pos
          have hvNotCl : ¬ min (p - v).val (v - p).val ≤ k0 := fun h =>
            (Finset.mem_sdiff.mp hvS').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvS').1, h⟩)
          by_contra hlt; push Not at hlt
          let r := min (p - v).val (v - p).val
          have hdir : (p - v).val = r ∨ (v - p).val = r := (min_choice _ _).imp Eq.symm Eq.symm
          have hxz := hpivot p v r (by omega) (by omega) hdir
          omega
        refine ⟨insert p P', ?_, ?_, ?_⟩
        · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact ⟨hpS, hpT⟩
          · exact ⟨(Finset.mem_sdiff.mp (hP'_mem q hq').1).1, (hP'_mem q hq').2⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with hap | ha' <;>
          rcases Finset.mem_insert.mp hb with hbp | hb'
          · exact absurd (hap.trans hbp.symm) hab
          · rw [hap]
            have hbS' := (hP'_mem b hb').1
            have hb_le : x b ≤ x p := hp_max b (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbS').1, (hP'_mem b hb').2⟩)
            rw [max_eq_left (hR_mono _ _ hb_le)]
            exact hp_sep_S' b hbS' (by have := (hP'_mem b hb').2; omega)
          · rw [hbp]
            have haS' := (hP'_mem a ha').1
            have ha_le : x a ≤ x p := hp_max a (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haS').1, (hP'_mem a ha').2⟩)
            rw [max_eq_right (hR_mono _ _ ha_le), min_comm]
            exact hp_sep_S' a haS' (by have := (hP'_mem a ha').2; omega)
          · exact hP'_sep a ha' b hb' hab
        · intro v hvS
          by_cases hvCl : min (p - v).val (v - p).val ≤ k0
          · left
            have hxv_le : x v ≤ x p := by
              by_cases hvT : T ≤ x v
              · exact hp_max v (Finset.mem_filter.mpr ⟨hvS, hvT⟩)
              · omega
            exact ⟨p, Finset.mem_insert_self _ _, hvCl, hxv_le⟩
          · have hvS' : v ∈ S' := Finset.mem_sdiff.mpr ⟨hvS, fun h => hvCl (Finset.mem_filter.mp h).2⟩
            rcases hP'_cov v hvS' with ⟨q, hqP', hq_dist, hq_le⟩ | ⟨hxv_lt, hxv_far⟩
            · left; exact ⟨q, Finset.mem_insert_of_mem hqP', hq_dist, hq_le⟩
            · right; refine ⟨hxv_lt, fun q hq => ?_⟩
              rcases Finset.mem_insert.mp hq with rfl | hq'
              · by_cases h0 : x v = 0
                · exact Or.inr h0
                · exact Or.inl (hp_sep_S' v hvS' (by omega))
              · exact hxv_far q hq'
      · refine ⟨∅, by simp, by simp, ?_⟩
        intro v hvS; right
        have hlt : x v < T := by
          by_contra hge; push Not at hge; exact hne ⟨v, Finset.mem_filter.mpr ⟨hvS, hge⟩⟩
        exact ⟨hlt, by simp⟩
  obtain ⟨P, hP_mem, hP_sep, hP_cov⟩ := hgreedy L2 Finset.univ (by simp)
  let I : Fin L2 → Finset (Fin L2) := fun p => Finset.univ.filter (fun v => min (p - v).val (v - p).val ≤ k0 ∧ x v ≤ x p)
  let J : Fin L2 → Finset (Fin L2) := fun p =>
    (Finset.range (R (x p) + 1)).image (fun s =>
      p - ⟨R (x p) / 2, by have := hR_hi p; omega⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩)
  let U : Finset (Fin L2) := Finset.univ.filter (fun v => (∀ p ∈ P, v ∉ I p) ∧ 0 < x v)
  have hJ_card : ∀ p ∈ P, (J p).card = R (x p) + 1 := by
    intro p _
    have hRlt : R (x p) + 1 ≤ L2 := by have := hR_hi p; omega
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have hv := congrArg Fin.val (add_left_cancel hab)
      simp only [Nat.mod_eq_of_lt (by omega : a < L2), Nat.mod_eq_of_lt (by omega : b < L2)] at hv
      exact hv
  have hJ_side : ∀ p ∈ P, ∀ z ∈ J p,
      (p - z).val ≤ R (x p) / 2 ∨ (z - p).val ≤ (R (x p) + 1) / 2 := by
    intro p _ z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hs' := Finset.mem_range.mp hs
    have hRlt : R (x p) < L2 := by have := hR_hi p; omega
    let f2 := R (x p) / 2
    have hsm : (⟨s % L2, Nat.mod_lt s (by omega)⟩ : Fin L2) = ⟨s, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hsm]
    by_cases hle : s ≤ f2
    · left
      have hsub : p - (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) = ⟨f2 - s, by omega⟩ := by
        have h1 : p - (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) = ⟨f2, by omega⟩ - ⟨s, by omega⟩ := by abel
        rw [h1]; symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show s + (f2 - s) = f2 by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; simp only; omega
    · right
      have hsub : (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) - p = ⟨s - f2, by omega⟩ := by
        have h1 : (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) - p = ⟨s, by omega⟩ - ⟨f2, by omega⟩ := by abel
        rw [h1]; symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show f2 + (s - f2) = s by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; simp only; omega
  have htri : ∀ a b c : Fin L2, (a - b).val ≤ (a - c).val + (c - b).val := by
    intro a b c; rw [show a - b = (a - c) + (c - b) by abel, Fin.val_add]; exact Nat.mod_le _ _
  have hJ_disj : (P : Set (Fin L2)).PairwiseDisjoint J := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzp hzq
    have hsep := hP_sep p hp q hq hpq
    rcases hJ_side p hp z hzp with hpL | hpR <;> rcases hJ_side q hq z hzq with hqL | hqR
    · by_cases hle : (p - z).val ≤ (q - z).val
      · have h1 : (q - p).val ≤ (q - z).val := by
          rw [show q - p = (q - z) - (p - z) by abel, Fin.val_sub]
          have := (p - z).isLt; have := (q - z).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ R (x q) / 2 := le_trans (min_le_right _ _) (le_trans h1 hqL)
        omega
      · have h1 : (p - q).val ≤ (p - z).val := by
          rw [show p - q = (p - z) - (q - z) by abel, Fin.val_sub]
          have := (p - z).isLt; have := (q - z).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ R (x p) / 2 := le_trans (min_le_left _ _) (le_trans h1 hpL)
        omega
    · have h1 := htri p q z; have h2 := hceil_floor (R (x q)) (R (x p))
      have : min (p - q).val (q - p).val ≤ max (R (x p)) (R (x q)) := by
        have := min_le_left (p - q).val (q - p).val; omega
      omega
    · have h1 := htri q p z; have h2 := hceil_floor (R (x p)) (R (x q))
      have : min (p - q).val (q - p).val ≤ max (R (x p)) (R (x q)) := by
        have := min_le_right (p - q).val (q - p).val; omega
      omega
    · by_cases hle : (z - p).val ≤ (z - q).val
      · have h1 : (p - q).val ≤ (z - q).val := by
          rw [show p - q = (z - q) - (z - p) by abel, Fin.val_sub]
          have := (z - p).isLt; have := (z - q).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ (R (x q) + 1) / 2 := le_trans (min_le_left _ _) (le_trans h1 hqR)
        omega
      · have h1 : (q - p).val ≤ (z - p).val := by
          rw [show q - p = (z - p) - (z - q) by abel, Fin.val_sub]
          have := (z - p).isLt; have := (z - q).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ (R (x p) + 1) / 2 := le_trans (min_le_right _ _) (le_trans h1 hpR)
        omega
  have hUJ_disj : Disjoint U (P.biUnion J) := by
    rw [Finset.disjoint_left]; intro v hvU hvJ
    obtain ⟨p, hpP, hvJp⟩ := Finset.mem_biUnion.mp hvJ
    have hv_notI := (Finset.mem_filter.mp hvU).2.1
    have hv_pos := (Finset.mem_filter.mp hvU).2.2
    rcases hP_cov v (Finset.mem_univ v) with ⟨q, hqP, hq_dist, hq_le⟩ | ⟨_, hfar⟩
    · exact hv_notI q hqP (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hq_dist, hq_le⟩)
    · rcases hfar p hpP with hdist | h0
      · rcases hJ_side p hpP v hvJp with hL | hR
        · have : min (p - v).val (v - p).val ≤ R (x p) / 2 := le_trans (min_le_left _ _) hL; omega
        · have : min (p - v).val (v - p).val ≤ (R (x p) + 1) / 2 := le_trans (min_le_right _ _) hR; omega
      · omega
  have hpack : U.card + ∑ p ∈ P, (R (x p) + 1) ≤ L2 := by
    have h1 := Finset.card_le_univ (U ∪ P.biUnion J)
    rw [Finset.card_union_of_disjoint hUJ_disj, Finset.card_biUnion hJ_disj, Fintype.card_fin] at h1
    have h2 : ∑ p ∈ P, (J p).card = ∑ p ∈ P, (R (x p) + 1) := Finset.sum_congr rfl hJ_card
    omega
  have hcl_bound : ∀ p ∈ P, ∑ v ∈ I p, x v ≤ C * (R (x p) + 1) := by
    intro p hpP
    have hpT : T ≤ x p := (hP_mem p hpP).2
    let M := x p
    let leftV : ℕ → Fin L2 := fun j => p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩
    let rightV : ℕ → Fin L2 := fun j => p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩
    have hI_sub : I p ⊆ insert p (((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)) := by
      intro v hv
      have hv_d := (Finset.mem_filter.mp hv).2.1
      by_cases hvp : v = p
      · exact hvp ▸ Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rcases le_total (p - v).val (v - p).val with hL | hR
        · rw [min_eq_left hL] at hv_d
          have hpos : 1 ≤ (p - v).val := by
            by_contra h0; exact hvp (sub_eq_zero.mp (Fin.ext (by change (p - v).val = 0; omega))).symm
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨k0 - (p - v).val, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [leftV]
          have h1 : (⟨(k0 - (k0 - (p - v).val)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = p - v := by
            apply Fin.ext; change (k0 - (k0 - (p - v).val)) % L2 = (p - v).val
            rw [show k0 - (k0 - (p - v).val) = (p - v).val by omega, Nat.mod_eq_of_lt (p - v).isLt]
          rw [h1]; abel
        · rw [min_eq_right hR] at hv_d
          have hpos : 1 ≤ (v - p).val := by
            by_contra h0; exact hvp (sub_eq_zero.mp (Fin.ext (by change (v - p).val = 0; omega)))
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨(v - p).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [rightV]
          have h1 : (⟨((v - p).val - 1 + 1) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = v - p := by
            apply Fin.ext; change ((v - p).val - 1 + 1) % L2 = (v - p).val
            rw [show (v - p).val - 1 + 1 = (v - p).val by omega, Nat.mod_eq_of_lt (v - p).isLt]
          rw [h1]; abel
    let fcap : Fin L2 → ℕ := fun v => min (x v) M
    have hsum_I : ∑ v ∈ I p, x v ≤ M + ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j)) := by
      have h1 : ∑ v ∈ I p, x v = ∑ v ∈ I p, fcap v :=
        Finset.sum_congr rfl (fun v hv => by have hle : x v ≤ M := (Finset.mem_filter.mp hv).2.2; simp [fcap, hle])
      rw [h1]
      have h2 := Finset.sum_le_sum_of_subset (f := fcap) hI_sub
      have h3 : ∑ v ∈ insert p (((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)), fcap v ≤
          fcap p + ∑ v ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV), fcap v := by
        by_cases hmem : p ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)
        · rw [Finset.insert_eq_of_mem hmem]; omega
        · rw [Finset.sum_insert hmem]
      have h4 := sum_union_le_nat ((Finset.range k0).image leftV) ((Finset.range k0).image rightV) fcap
      have h5 := Finset.sum_image_le_of_nonneg (s := Finset.range k0) (g := leftV) (f := fcap) (fun _ _ => Nat.zero_le _)
      have h6 := Finset.sum_image_le_of_nonneg (s := Finset.range k0) (g := rightV) (f := fcap) (fun _ _ => Nat.zero_le _)
      rw [Finset.sum_add_distrib]
      have hfp : fcap p = M := by simp [fcap, M]
      omega
    have hpair_le : ∀ j ∈ Finset.range k0, fcap (leftV j) + fcap (rightV j) ≤ max M (2 * (T - 1)) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hdist : (rightV j - leftV j).val = k0 + 1 := by
        have hsub : rightV j - leftV j = ⟨k0 + 1, by omega⟩ := by
          simp only [rightV, leftV]
          rw [show p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ - (p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩) =
              ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ + ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩ by abel]
          apply Fin.ext; rw [Fin.val_add]; simp only
          rw [Nat.mod_eq_of_lt (by omega : j + 1 < L2), Nat.mod_eq_of_lt (by omega : k0 - j < L2),
              show j + 1 + (k0 - j) = k0 + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
      by_cases hL : T ≤ x (leftV j)
      · have hR0 : x (rightV j) = 0 := hpair_ex (leftV j) (rightV j) (Or.inr hdist) hL
        simp only [fcap, hR0, Nat.zero_min, add_zero]; omega
      · by_cases hR : T ≤ x (rightV j)
        · have hL0 : x (leftV j) = 0 := hpair_ex (rightV j) (leftV j) (Or.inl hdist) hR
          simp only [fcap, hL0, Nat.zero_min, zero_add]; omega
        · simp only [fcap]; omega
    have hsum_pairs : ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j)) ≤ k0 * max M (2 * (T - 1)) := by
      calc ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j))
          ≤ ∑ _j ∈ Finset.range k0, max M (2 * (T - 1)) := Finset.sum_le_sum hpair_le
        _ = k0 * max M (2 * (T - 1)) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_trans (le_trans hsum_I (Nat.add_le_add_left hsum_pairs M)) (hclust p hpT)
  have hU_le : ∑ v ∈ U, x v ≤ U.card * C := by
    calc ∑ v ∈ U, x v ≤ ∑ _v ∈ U, C := Finset.sum_le_sum (fun v hv => by
          have hv_notI := (Finset.mem_filter.mp hv).2.1
          rcases hP_cov v (Finset.mem_univ v) with ⟨q, hqP, hq_d, hq_le⟩ | ⟨hlt, _⟩
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hq_d, hq_le⟩) (hv_notI q hqP)
          · omega)
      _ = U.card * C := by rw [Finset.sum_const, smul_eq_mul]
  have hcov_all : (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v) ⊆ U ∪ P.biUnion I := by
    intro v hv
    by_cases hI : ∃ p ∈ P, v ∈ I p
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr hI)
    · push Not at hI
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hI, (Finset.mem_filter.mp hv).2⟩)
  have htot : ∑ v : Fin L2, x v = ∑ v ∈ (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v), x v := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun v _ => ?_); split_ifs <;> omega
  have htot_le : ∑ v : Fin L2, x v ≤ (∑ v ∈ U, x v) + ∑ p ∈ P, ∑ v ∈ I p, x v := by
    rw [htot]
    calc ∑ v ∈ (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v), x v
        ≤ ∑ v ∈ U ∪ P.biUnion I, x v := Finset.sum_le_sum_of_subset hcov_all
      _ ≤ (∑ v ∈ U, x v) + ∑ v ∈ P.biUnion I, x v := sum_union_le_nat _ _ _
      _ ≤ (∑ v ∈ U, x v) + ∑ p ∈ P, ∑ v ∈ I p, x v := Nat.add_le_add_left (sum_biUnion_le_nat P I x) _
  have hP_sum : ∑ p ∈ P, ∑ v ∈ I p, x v ≤ C * ∑ p ∈ P, (R (x p) + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hcl_bound
  calc ∑ v : Fin L2, x v
      ≤ U.card * C + C * ∑ p ∈ P, (R (x p) + 1) := by omega
    _ = C * (U.card + ∑ p ∈ P, (R (x p) + 1)) := by ring
    _ ≤ C * L2 := Nat.mul_le_mul_left _ hpack

/-- **Sharp Equal-Length O-O Bound:** For disjoint odd cycles `O1, O2` of equal length `L >= 13`
in a `C_{L - 2}`-free graph `G`: `e(O1, O2) <= 4 * L`. -/
theorem equal_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : ℕ} [NeZero L] (hL : 13 ≤ L) (hodd : Odd L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L × Fin L => G.Adj (f1 p.1) (f2 p.2))).card ≤ 4 * L := by
  let D : Fin L → Finset (Fin L) := fun t =>
    Finset.univ.filter (fun v => G.Adj (f1 v) (f2 (t + v)))
  have hcard_eq : (Finset.univ.filter (fun p : Fin L × Fin L => G.Adj (f1 p.1) (f2 p.2))).card =
      ∑ t : Fin L, (D t).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_
    · intro p hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using (Finset.mem_filter.mp hp).2
    · intro p1 _ p2 _ h
      have h1 : p1.1 = p2.1 := congrArg Sigma.snd h
      have h2 : p1.2 - p1.1 = p2.2 - p2.1 := congrArg Sigma.fst h
      rw [h1] at h2; exact Prod.ext h1 (sub_left_inj.mp h2)
    · intro s hs
      have hadj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
      exact ⟨(s.2, s.1 + s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, by ext <;> simp⟩
  let x : Fin L → ℕ := fun i => (D (i + i)).card
  have hsum_bij : ∑ t : Fin L, (D t).card = ∑ i : Fin L, x i := by
    symm; exact Fintype.sum_bijective (fun i : Fin L => i + i) (doubling_bijective hodd) _ _ (fun _ => rfl)
  rw [hcard_eq, hsum_bij]
  have hx_le : ∀ i, x i ≤ L := fun i => le_trans (Finset.card_filter_le _ _) (by simp)
  have hpiv : ∀ i j : Fin L, ∀ r : ℕ, 2 ≤ r → r ≤ (L - 1) / 2 →
      ((i - j).val = r ∨ (j - i).val = r) → 2 * r ≤ x i → x j = 0 := by
    intro i j r hr_lo hr_hi hdir hxi
    by_contra hxj
    have hxj_ne : (D (j + j)).Nonempty := Finset.card_pos.mp (by change 0 < x j; omega)
    have h2r_lt : 2 * r < L := by rcases hodd with ⟨m, rfl⟩; omega
    have hr_lt : r < L := by omega
    rcases hdir with hij | hji
    · have hij' : i = j + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hij)
      have ht_eq : i + i = (j + j) + ⟨2 * r, h2r_lt⟩ := by
        rw [hij']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_equal_rev hL hodd hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo h2r_lt ht_eq hxj_ne
      change x i ≤ 2 * r - 1 at hbd; omega
    · have hji' : j = i + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hji)
      have ht_eq : j + j = (i + i) + ⟨2 * r, h2r_lt⟩ := by
        rw [hji']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_equal_dir hL hodd hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo h2r_lt ht_eq hxj_ne
      change x i ≤ 2 * r - 1 at hbd; omega
  refine greedy_peak_pack hL 1 4 4 (by omega) (by omega) (by omega) (by omega)
    (fun M => min ((L - 1) / 2) (M / 2)) x (fun a b hab => by omega) (fun i => by omega)
    (fun i j r hlo hhi hdir => hpiv i j r hlo (le_trans hhi (min_le_left _ _)) hdir (by omega))
    (fun i j hdir hxi => hpiv i j 2 (by omega) (by omega) hdir hxi) ?_
  intro p hpT
  have hpL := hx_le p
  rcases hodd with ⟨m, rfl⟩
  omega

/- ### Part 4: Sharp Gap-2 O-O Bound (`e(O1, O2) <= 12 * L2` when `L2 = L1 + 2`) -/

/-- Unified zig-zag cycle for `L2 = L1 + 2` with `m` rungs in `P_A` (`c i = a i`) followed by
`2*q + 1 - m` rungs in `P_B` (`c i = a i + 2`), all in `(2*r, L1)`.
Total length is `L1 - 2*r + 2*q + 2` if `m = 2*q + 1` or `m` is odd, and `L1 - 2*r + 2*q + 4` if `m` is even! -/
private lemma gap2_detour_post {V : Type*} {G : SimpleGraph V}
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 2)] (hL1 : 13 ≤ L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {r q m : ℕ} (hr_lo : 3 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (hm_le : m ≤ 2 * q + 1)
    (hbal : if m = 2 * q + 1 ∨ m % 2 = 1 then 2 * q + 1 = 2 * r - 3 else 2 * q + 1 = 2 * r - 5)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩))
    (a : Fin (2 * q + 1) → ℕ) (hma : StrictMono a)
    (hlo : 2 * r < a ⟨0, by omega⟩) (hhi : ∀ i, a i < L1)
    (hadj : ∀ i, G.Adj (f1 ⟨a i, hhi i⟩) (f2 ⟨if i.val < m then a i else a i + 2, by
      have := hhi i; split_ifs <;> omega⟩)) : False := by
  let c : Fin (2 * q + 1) → ℕ := fun i => if i.val < m then a i else a i + 2
  have hmc : StrictMono c := by
    intro i j hij; dsimp only [c]
    have hlt := hma hij
    split_ifs <;> omega
  have hc_lt : ∀ i, c i < L1 + 2 := fun i => by dsimp only [c]; have := hhi i; split_ifs <;> omega
  obtain ⟨dl, hdl_len, hdl_nd, hdl_ch, hdl_end, hdl_mem⟩ :=
    exists_zigzag_even (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 q a c hma hmc hhi hc_lt hadj
  -- Compute exact telescoping sum for dl.length + (c 0 - 2*r)!
  have hsum_step : ∀ j : Fin q,
      a ⟨2 * j.val + 1, by omega⟩ - a ⟨2 * j.val, by omega⟩ +
      (c ⟨2 * j.val + 2, by omega⟩ - c ⟨2 * j.val + 1, by omega⟩) =
      (a ⟨2 * j.val + 2, by omega⟩ - a ⟨2 * j.val, by omega⟩) +
      (if 2 * j.val + 1 < m ∧ m ≤ 2 * j.val + 2 then 2 else 0) := by
    intro j; dsimp only [c]
    have h1 := hma (show (⟨2 * j.val, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have h2 := hma (show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    split_ifs <;> omega
  have hsum_a : ∑ j : Fin q, (a ⟨2 * j.val + 2, by omega⟩ - a ⟨2 * j.val, by omega⟩) =
      a ⟨2 * q, by omega⟩ - a ⟨0, by omega⟩ := by
    have h1 := sum_zigzag_eq q a hma
    rw [← h1]
    apply Finset.sum_congr rfl; intro j _
    have h01 := hma (show (⟨2 * j.val, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have h12 := hma (show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  have hsum_jump : (∑ j : Fin q, if 2 * j.val + 1 < m ∧ m ≤ 2 * j.val + 2 then 2 else 0) +
      (if 0 < m then 0 else 2) = if m = 2 * q + 1 ∨ m % 2 = 1 then 0 else 2 := by
    by_cases hcase : m = 2 * q + 1 ∨ m % 2 = 1
    · rw [if_pos hcase]
      have hm_pos : 0 < m := by rcases hcase with rfl | h <;> omega
      rw [if_pos hm_pos, add_zero]
      apply Finset.sum_eq_zero; intro j _; split_ifs with h
      · rcases hcase with rfl | hodd <;> omega
      · rfl
    · rw [if_neg hcase]
      by_cases hm0 : m = 0
      · subst hm0; rw [if_neg (by omega)]
        have h0 : ∑ j : Fin q, (if 2 * j.val + 1 < 0 ∧ 0 ≤ 2 * j.val + 2 then 2 else 0) = 0 :=
          Finset.sum_eq_zero (fun j _ => by simp)
        omega
      · rw [if_pos (by omega), add_zero]
        have hm_ev : m % 2 = 0 ∧ 2 ≤ m ∧ m ≤ 2 * q := by omega
        let j0 : Fin q := ⟨m / 2 - 1, by omega⟩
        rw [Finset.sum_eq_single j0]
        · simp only [j0]; split_ifs <;> omega
        · intro j _ hne; split_ifs with h
          · exact absurd (Fin.ext (by dsimp only [j0]; omega)) hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ j0) h
  have hdl_exact : dl.length + (c ⟨0, by omega⟩ - 2 * r) =
      (a ⟨2 * q, by omega⟩ - 2 * r) + 2 * q + (if m = 2 * q + 1 ∨ m % 2 = 1 then 0 else 2) := by
    have hrew : (∑ j : Fin q, (a ⟨2 * j.val + 1, by omega⟩ - a ⟨2 * j.val, by omega⟩ +
        (c ⟨2 * j.val + 2, by omega⟩ - c ⟨2 * j.val + 1, by omega⟩))) =
        (a ⟨2 * q, by omega⟩ - a ⟨0, by omega⟩) +
        ∑ j : Fin q, (if 2 * j.val + 1 < m ∧ m ≤ 2 * j.val + 2 then 2 else 0) := by
      rw [← hsum_a, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => hsum_step j)
    have hc0 : c ⟨0, by omega⟩ - 2 * r = (a ⟨0, by omega⟩ - 2 * r) + (if 0 < m then 0 else 2) := by
      dsimp only [c]; split_ifs <;> omega
    have ha0_le : a ⟨0, by omega⟩ ≤ a ⟨2 * q, by omega⟩ := by
      by_cases hq0 : q = 0
      · exact le_of_eq (congrArg a (Fin.ext (by simp [hq0])))
      · exact le_of_lt (hma (Fin.mk_lt_mk.mpr (by omega)))
    rw [hdl_len, hrew, hc0]; omega
  let a0 := a ⟨0, by omega⟩
  let a2q := a ⟨2 * q, by omega⟩
  let c0 := c ⟨0, by omega⟩
  let c2q := c ⟨2 * q, by omega⟩
  have ha0_le : a0 ≤ a2q := by
    by_cases hq0 : q = 0
    · exact le_of_eq (congrArg a (Fin.ext (by simp [hq0])))
    · exact le_of_lt (hma (Fin.mk_lt_mk.mpr (by omega)))
  have hc0_gt : 2 * r < c0 := by dsimp only [c0, c]; split_ifs <;> omega
  have ha2q_lt : a2q < L1 := hhi ⟨2 * q, by omega⟩
  have hc0_lt : c0 < L1 + 2 := hc_lt ⟨0, by omega⟩
  let P0 : List V := f1 ⟨0, by omega⟩ :: fwdArc f2 (2 * r) (c0 - 2 * r + 1)
  let Pend : List V := fwdArc f1 a2q (L1 - a2q)
  let vs := (P0 ++ dl) ++ Pend
  have hP0_len : P0.length = c0 - 2 * r + 2 := by simp [P0, fwdArc_len]
  have hPend_len : Pend.length = L1 - a2q := fwdArc_len _ _ _
  have hvs_len : vs.length = L1 - 2 := by
    simp only [vs, List.length_append, hP0_len, hPend_len]
    dsimp only [a0, a2q, c0] at ha0_le ha2q_lt hc0_gt hc0_lt ⊢
    split_ifs at hbal hdl_exact <;> omega
  have hP0_arc_ne : fwdArc f2 (2 * r) (c0 - 2 * r + 1) ≠ [] := by
    intro h; have := congrArg List.length h; rw [fwdArc_len, List.length_nil] at this; omega
  have hPend_ne : Pend ≠ [] := by intro h; have := congrArg List.length h; rw [hPend_len, List.length_nil] at this; omega
  have hP0_mem : ∀ w ∈ P0, w = f1 ⟨0, by omega⟩ ∨ ∃ (u : ℕ) (hu : u < L1 + 2), 2 * r ≤ u ∧ u ≤ c0 ∧ w = f2 ⟨u, hu⟩ := by
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inl rfl
    · right; simp only [fwdArc, List.mem_map, List.mem_range] at hw'
      obtain ⟨s, hs, rfl⟩ := hw'; refine ⟨2 * r + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hPend_mem : ∀ w ∈ Pend, ∃ (u : ℕ) (hu : u < L1), a2q ≤ u ∧ u < L1 ∧ w = f1 ⟨u, hu⟩ := by
    intro w hw; simp only [Pend, fwdArc, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw; refine ⟨a2q + s, by omega, by omega, by omega, ?_⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f2 hf2 _ _ (by omega)⟩
    intro h; simp only [fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hdisj _ _ heq.symm
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨?_, fwdArc_nodup f1 hf1 _ _ (by omega), ?_⟩
    · rw [List.nodup_append]; refine ⟨hP0_nd, hdl_nd, ?_⟩
      intro x hx y hy heq; subst heq
      rcases hP0_mem x hx with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩
      · rcases hdl_mem _ hy with ⟨u2, hu2, hu2_ge, _, h⟩ | ⟨_, _, _, _, h⟩
        · have hfv : 0 = u2 := congrArg Fin.val (hf1 h); omega
        · exact hdisj _ _ h
      · rcases hdl_mem _ hy with ⟨_, _, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
        · exact hdisj _ _ h.symm
        · have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [c0] at hu1_le; omega
    · intro x hx y hy heq; subst heq
      obtain ⟨up, hup, hup_ge, _, rfl⟩ := hPend_mem _ hy
      rcases List.mem_append.mp hx with hx0 | hxdl
      · rcases hP0_mem _ hx0 with h | ⟨_, _, _, _, h⟩
        · have hfv : up = 0 := congrArg Fin.val (hf1 h); dsimp only [a0, a2q] at hup_ge ha0_le hlo; omega
        · exact hdisj _ _ h
      · rcases hdl_mem _ hxdl with ⟨u, hu, _, hu_lt, h⟩ | ⟨_, _, _, _, h⟩
        · have hfv : up = u := congrArg Fin.val (hf1 h); dsimp only [a2q] at hup_ge; omega
        · exact hdisj _ _ h
  have hP0_ch : P0.IsChain G.Adj := by
    have : P0 = [f1 ⟨0, by omega⟩] ++ fwdArc f2 (2 * r) (c0 - 2 * r + 1) := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
    intro _ hne; simp only [List.getLast_singleton, fwdArc_head _ _ _ hne]
    rw [show (⟨(2 * r) % (L1 + 2), Nat.mod_lt _ (by omega)⟩ : Fin (L1 + 2)) = ⟨2 * r, by omega⟩ from
      Fin.ext (Nat.mod_eq_of_lt (by omega))]
    exact hpiv
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 ⟨c0, hc0_lt⟩ := by
    simp only [P0, List.getLast_cons hP0_arc_ne, fwdArc_last _ _ _ hP0_arc_ne]
    congr 1; apply Fin.ext; change (2 * r + (c0 - 2 * r + 1 - 1)) % (L1 + 2) = c0
    rw [show 2 * r + (c0 - 2 * r + 1 - 1) = c0 by omega, Nat.mod_eq_of_lt hc0_lt]
  have hPend_head : Pend.head hPend_ne = f1 ⟨a2q, ha2q_lt⟩ := by
    rw [fwdArc_head _ _ _ hPend_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt ha2q_lt)
  have hPend_last : Pend.getLast hPend_ne = f1 ⟨L1 - 1, by omega⟩ := by
    rw [fwdArc_last _ _ _ hPend_ne]; congr 1; apply Fin.ext
    change (a2q + (L1 - a2q - 1)) % L1 = L1 - 1
    rw [show a2q + (L1 - a2q - 1) = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hch : vs.IsChain G.Adj := by
    apply isChain_append (P0 ++ dl) Pend
    · apply isChain_append P0 dl hP0_ch hdl_ch
      intro _ hne; rw [hP0_last, (hdl_end hne).1]; exact (hadj ⟨0, by omega⟩).symm
    · exact fwdArc_chain (by omega) f1 hcyc1 _ _
    · intro _ _; rw [hPend_head]
      by_cases hdl0 : dl = []
      · have hq0 : q = 0 := by have := congrArg List.length hdl0; simp [hdl_len] at this; omega
        have ha_eq : a2q = a0 := by dsimp only [a0, a2q]; congr 1; exact Fin.ext (by simp [hq0])
        simp only [hdl0, List.append_nil, hP0_last]
        rw [show f1 ⟨a2q, ha2q_lt⟩ = f1 ⟨a0, by omega⟩ from congrArg f1 (Fin.ext ha_eq)]
        exact (hadj ⟨0, by omega⟩).symm
      · rw [List.getLast_append_of_ne_nil _ hdl0, (hdl_end hdl0).2]
        exact (hadj ⟨2 * q, by omega⟩).symm
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := by intro h; have := congrArg List.length h; rw [hvs_len] at this; simp at this; omega
    have hne_p0 : P0 ≠ [] := List.cons_ne_nil _ _
    have hne_p0dl : P0 ++ dl ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0 _
    have hlast : vs.getLast hne = f1 ⟨L1 - 1, by omega⟩ := by
      simp only [vs, List.getLast_append_of_ne_nil _ hPend_ne, hPend_last]
    have hhead : vs.head hne = f1 ⟨0, by omega⟩ := by
      simp only [vs, List.head_append_of_ne_nil hne_p0dl, List.head_append_of_ne_nil hne_p0, P0, List.head_cons]
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne, hlast, hhead]
    have hstep : (⟨L1 - 1, by omega⟩ : Fin L1) + 1 = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [fin_val_add_one (by omega)]; simp; omega
    rw [← hstep]; exact hcyc1 _
  have hc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rw [hvs_len] at hc; exact hno hc

/-- Single-vertex detour cycle of length `L2 - 6 + 2 = L2 - 4 = L1 - 2` on `C_{L1+2}`. -/
private lemma single_detour_gap6 {V : Type*} {G : SimpleGraph V}
    {L : ℕ} [NeZero L] (hL : 11 ≤ L)
    {f : Fin L → V} (hf : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    (v : V) (hv : ∀ i, f i ≠ v) (a : Fin L)
    (h1 : G.Adj v (f a)) (h2 : G.Adj v (f (a + ⟨6, by omega⟩))) :
    cycleGraph (L - 4) ⊑ G := by
  let A := fwdArc f (a.val + 6) (L - 5)
  let vs := v :: A
  have hA_len : A.length = L - 5 := fwdArc_len _ _ _
  have hvs_len : vs.length = L - 4 := by simp [vs, hA_len]; omega
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; rw [hA_len, List.length_nil] at this; omega
  have hnd : vs.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f hf _ _ (by omega)⟩
    intro h; simp only [A, fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hv _ heq
  have hA_head : A.head hA_ne = f (a + ⟨6, by omega⟩) := by
    rw [fwdArc_head _ _ _ hA_ne]; congr 1
  have hA_last : A.getLast hA_ne = f a := by
    rw [fwdArc_last _ _ _ hA_ne]; congr 1; apply Fin.ext
    change (a.val + 6 + (L - 5 - 1)) % L = a.val
    rw [show a.val + 6 + (L - 5 - 1) = L + a.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
  have hch : vs.IsChain G.Adj := by
    have : vs = [v] ++ A := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f hcyc _ _)
    intro _ _; simp only [List.getLast_singleton]; rw [hA_head]; exact h2
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := List.cons_ne_nil _ _
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne]
    simp only [vs, List.getLast_cons hA_ne, List.head_cons, hA_last]; exact h1.symm
  have hc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rwa [hvs_len] at hc

/-- Sharp 1-pivot exclusion for `L2 = L1 + 2`: `|D(t2)| <= 4 * r - 4` for `3 <= r <= (L1 - 3) / 2`. -/
private lemma one_pivot_gap2_dir {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 2)] (hL1 : 13 ≤ L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin (L1 + 2)} {r : ℕ} (hr_lo : 3 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h1ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card ≤
      4 * r - 4 := by
  obtain ⟨v1, hv1_m⟩ := h1ne
  have hv1 : v1 < L1 := Finset.mem_range.mp (Finset.mem_filter.mp hv1_m).1
  have hv1_adj : G.Adj (f1 ⟨v1, hv1⟩) (f2 (t1 + ⟨v1, by omega⟩)) := (Finset.mem_filter.mp hv1_m).2.2
  -- Shift f1 by v1 and f2 by t2 + v1!
  let g1 : Fin L1 → V := fun i => f1 (⟨v1, hv1⟩ + i)
  let g2 : Fin (L1 + 2) → V := fun j => f2 (t2 + ⟨v1, by omega⟩ + j)
  have hg1 : Function.Injective g1 := fun a b h => add_left_cancel (hf1 h)
  have hg2 : Function.Injective g2 := fun a b h => add_left_cancel (hf2 h)
  have hgdisj : ∀ i j, g1 i ≠ g2 j := fun i j => hdisj _ _
  have hg1_cyc : ∀ i : Fin L1, G.Adj (g1 i) (g1 (i + 1)) := fun i => by
    simp only [g1, ← add_assoc]; exact hcyc1 _
  have hg2_cyc : ∀ j : Fin (L1 + 2), G.Adj (g2 j) (g2 (j + 1)) := fun j => by
    simp only [g2, ← add_assoc]; exact hcyc2 _
  have hgpiv : G.Adj (g1 ⟨0, by omega⟩) (g2 ⟨2 * r, by omega⟩) := by
    have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨0, by omega⟩ = ⟨v1, hv1⟩ := Fin.ext (by rw [Fin.val_add]; simp [Nat.mod_eq_of_lt hv1])
    have h2 : t2 + ⟨v1, by omega⟩ + ⟨2 * r, by omega⟩ = t1 + ⟨v1, by omega⟩ := by rw [ht_eq]; abel
    simp only [g1, g2, h1, h2]; exact hv1_adj
  let cut := L1 - v1
  let D := (Finset.range L1).filter (fun i =>
    ∃ hi : i < L1, G.Adj (g1 ⟨i, hi⟩) (g2 ⟨if i < cut then i else i + 2, by split_ifs <;> omega⟩))
  have hcard : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card =
      D.card := by
    refine Finset.card_bij (fun v _ => if v1 ≤ v then v - v1 else L1 + v - v1) ?_ ?_ ?_
    · intro v hv
      have hvL := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      by_cases hge : v1 ≤ v
      · simp only [if_pos hge]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
        simp only [if_pos (by dsimp only [cut]; omega : v - v1 < cut)]
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨v - v1, by omega⟩ = ⟨v, hvL⟩ := by
          apply Fin.ext; rw [Fin.val_add]; simp only [show v1 + (v - v1) = v by omega, Nat.mod_eq_of_lt hvL]
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨v - v1, by omega⟩ = t2 + ⟨v, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
          simp only [show v1 + (v - v1) = v by omega, Nat.mod_eq_of_lt (by omega : v < L1 + 2)]
        simp only [g1, g2, h1, h2]; exact hadj
      · simp only [if_neg hge]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
        simp only [if_neg (by dsimp only [cut]; omega : ¬ L1 + v - v1 < cut)]
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨L1 + v - v1, by omega⟩ = ⟨v, hvL⟩ := by
          apply Fin.ext; rw [Fin.val_add]
          simp only [show v1 + (L1 + v - v1) = L1 + v by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hvL]
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨L1 + v - v1 + 2, by omega⟩ = t2 + ⟨v, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
          simp only [show v1 + (L1 + v - v1 + 2) = (L1 + 2) + v by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : v < L1 + 2)]
        simp only [g1, g2, h1, h2]; exact hadj
    · intro a ha b hb hab
      have haL := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbL := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      split_ifs at hab <;> omega
    · intro i hi
      have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hadj := (Finset.mem_filter.mp hi).2.2
      by_cases hlt : i < cut
      · simp only [if_pos hlt] at hadj
        refine ⟨v1 + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [cut] at hlt; omega),
          by dsimp only [cut] at hlt; omega, ?_⟩, by simp⟩
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨i, hiL⟩ = ⟨v1 + i, by dsimp only [cut] at hlt; omega⟩ :=
          Fin.ext (by rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega))
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨i, by omega⟩ = t2 + ⟨v1 + i, by dsimp only [cut] at hlt; omega⟩ := by
          rw [add_assoc]; congr 1
          exact Fin.ext (by rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega))
        simpa only [g1, g2, h1, h2] using hadj
      · simp only [if_neg hlt] at hadj
        refine ⟨v1 + i - L1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [cut] at hlt; omega),
          by dsimp only [cut] at hlt; omega, ?_⟩, by rw [if_neg (by dsimp only [cut] at hlt; omega)]; omega⟩
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨i, hiL⟩ = ⟨v1 + i - L1, by dsimp only [cut] at hlt; omega⟩ := by
          apply Fin.ext; rw [Fin.val_add]; change (v1 + i) % L1 = v1 + i - L1
          conv_lhs => rw [show v1 + i = L1 + (v1 + i - L1) by dsimp only [cut] at hlt; omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega)]
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨i + 2, by omega⟩ = t2 + ⟨v1 + i - L1, by dsimp only [cut] at hlt; omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (v1 + (i + 2)) % (L1 + 2) = v1 + i - L1
          conv_lhs => rw [show v1 + (i + 2) = (L1 + 2) + (v1 + i - L1) by dsimp only [cut] at hlt; omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega)]
        simpa only [g1, g2, h1, h2] using hadj
  rw [hcard]
  let Mid := D.filter (fun i => i ≤ 2 * r)
  let Post := D.filter (fun i => 2 * r < i)
  have hD_split : D.card = Mid.card + Post.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := D) (p := fun i => i ≤ 2 * r)
    have h2 : D.filter (fun i => ¬ i ≤ 2 * r) = Post := by
      ext i; simp only [Post, Finset.mem_filter]; constructor <;> (rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩)
    rw [← h2]; exact h1.symm
  -- 1. Mid.card <= 2 * r (at least one forbidden element in [0, 2*r]!)
  have hMid_le : Mid.card ≤ 2 * r := by
    have hforb : ∃ u ≤ 2 * r, u ∉ Mid := by
      by_cases hcut : r - 3 < cut
      · refine ⟨r - 3, by omega, fun hmem => ?_⟩
        have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.2
        simp only [if_pos hcut] at hadj
        by_cases hr3 : r = 3
        · subst hr3
          have hc := single_detour_gap6 (by omega) hg2 hg2_cyc (g1 ⟨0, by omega⟩)
            (fun j h => hgdisj _ _ h.symm) ⟨0, by omega⟩ hadj (by simpa using hgpiv)
          rw [show L1 + 2 - 4 = L1 - 2 by omega] at hc; exact hno hc
        · have ha : (⟨0, by omega⟩ : Fin L1) ≠ ⟨r - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hb : (⟨2 * r, by omega⟩ : Fin (L1 + 2)) ≠ ⟨r - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have h1 : ((⟨r - 3, by omega⟩ : Fin L1) - ⟨0, by omega⟩).val = r - 3 := by
            rw [Fin.val_sub]; simp [Nat.mod_eq_of_lt (by omega : r - 3 < L1)]
          have h2 : ((⟨r - 3, by omega⟩ : Fin (L1 + 2)) - ⟨2 * r, by omega⟩).val = L1 - r - 1 := by
            rw [Fin.val_sub]; dsimp only
            rw [show L1 + 2 - 2 * r + (r - 3) = L1 - r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have hc := two_cross_edge_cycle (by omega) (by omega) hg1 hg2 hgdisj hg1_cyc hg2_cyc ha hb hgpiv hadj
            (Or.inl h1.symm) (Or.inl h2.symm)
          rw [show r - 3 + (L1 - r - 1) + 2 = L1 - 2 by omega] at hc; exact hno hc
      · refine ⟨r + 1, by omega, fun hmem => ?_⟩
        have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.2
        simp only [if_neg (by omega : ¬ r + 1 < cut)] at hadj
        by_cases hr3 : r = 3
        · subst hr3
          exact hno (single_detour_gap4 (by omega) hg1 hg1_cyc (g2 ⟨6, by omega⟩)
            (fun i h => hgdisj _ _ h) ⟨0, by omega⟩ hgpiv.symm (by simpa using hadj.symm))
        · have ha : (⟨0, by omega⟩ : Fin L1) ≠ ⟨r + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
          have hb : (⟨2 * r, by omega⟩ : Fin (L1 + 2)) ≠ ⟨r + 3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have h1 : ((⟨0, by omega⟩ : Fin L1) - ⟨r + 1, by omega⟩).val = L1 - r - 1 := by
            rw [Fin.val_sub]; dsimp only
            rw [show L1 - (r + 1) + 0 = L1 - r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have h2 : ((⟨2 * r, by omega⟩ : Fin (L1 + 2)) - ⟨r + 3, by omega⟩).val = r - 3 := by
            rw [Fin.val_sub]; dsimp only
            rw [show L1 + 2 - (r + 3) + 2 * r = (L1 + 2) + (r - 3) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have hc := two_cross_edge_cycle (by omega) (by omega) hg1 hg2 hgdisj hg1_cyc hg2_cyc ha hb hgpiv hadj
            (Or.inr h1.symm) (Or.inr h2.symm)
          rw [show L1 - r - 1 + (r - 3) + 2 = L1 - 2 by omega] at hc; exact hno hc
    obtain ⟨u, hu_le, hu_not⟩ := hforb
    have hsub : Mid ⊆ (Finset.range (2 * r + 1)).erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hu_not (h ▸ hx), Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
    omega
  -- 2. Post.card <= 2 * r - 4!
  have hPost_le : Post.card ≤ 2 * r - 4 := by
    by_contra hgt; push Not at hgt
    let PA := Post.filter (fun i => i < cut)
    let PB := Post.filter (fun i => ¬ i < cut)
    have hPAB : PA.card + PB.card = Post.card := Finset.card_filter_add_card_filter_not _
    let eA := PA.orderEmbOfFin rfl
    let eB := PB.orderEmbOfFin rfl
    have hbuild : ∀ (q m : ℕ), m ≤ PA.card → (2 * q + 1 - m) ≤ PB.card → m ≤ 2 * q + 1 →
        (if m = 2 * q + 1 ∨ m % 2 = 1 then 2 * q + 1 = 2 * r - 3 else 2 * q + 1 = 2 * r - 5) → False := by
      intro q m hmA hmB hm_le hbal
      let a : Fin (2 * q + 1) → ℕ := fun i =>
        if hi : i.val < m then eA ⟨i.val, by omega⟩ else eB ⟨i.val - m, by omega⟩
      have hma : StrictMono a := by
        intro i j hij; dsimp only [a]
        split_ifs with h1 h2 h2
        · exact eA.strictMono (Fin.mk_lt_mk.mpr hij)
        · have hA1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PA rfl ⟨i.val, by omega⟩)).2
          have hB2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PB rfl ⟨j.val - m, by omega⟩)).2
          change eA ⟨i.val, by omega⟩ < eB ⟨j.val - m, by omega⟩
          dsimp only [eA, eB]; omega
        · omega
        · exact eB.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hlo : 2 * r < a ⟨0, by omega⟩ := by
        dsimp only [a]; split_ifs with h1
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PA rfl _)).1).2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PB rfl _)).1).2
      have hhi : ∀ i, a i < L1 := by
        intro i; dsimp only [a]; split_ifs with h1
        · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PA rfl _)).1).1).1
        · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PB rfl _)).1).1).1
      have hadj : ∀ i, G.Adj (g1 ⟨a i, hhi i⟩) (g2 ⟨if i.val < m then a i else a i + 2, by
          have := hhi i; split_ifs <;> omega⟩) := by
        intro i; dsimp only [a]; split_ifs with h1
        · have hm := Finset.orderEmbOfFin_mem PA rfl ⟨i.val, by omega⟩
          have hlt := (Finset.mem_filter.mp hm).2
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2.2
          simpa only [if_pos hlt] using ha
        · have hm := Finset.orderEmbOfFin_mem PB rfl ⟨i.val - m, by omega⟩
          have hnlt := (Finset.mem_filter.mp hm).2
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2.2
          simpa only [if_neg hnlt] using ha
      exact gap2_detour_post hL1 hg1 hg2 hgdisj hg1_cyc hg2_cyc hno hr_lo hr_hi hm_le hbal hgpiv a hma hlo hhi hadj
    by_cases hA_big : 2 * r - 3 ≤ PA.card
    · exact hbuild (r - 2) (2 * r - 3) hA_big (by omega) (by omega) (by rw [if_pos (Or.inl (by omega))]; omega)
    · by_cases hB_big : 2 * r - 5 ≤ PB.card
      · exact hbuild (r - 3) 0 (by omega) (by omega) (by omega) (by rw [if_neg (by omega)]; omega)
      · by_cases hA_odd : PA.card % 2 = 1
        · exact hbuild (r - 2) PA.card (le_refl _) (by omega) (by omega) (by rw [if_pos (Or.inr hA_odd)]; omega)
        · -- PA.card is even, PA.card <= 2*r - 4, PB.card <= 2*r - 6, PA + PB >= 2*r - 3 => r >= 4 and PB >= 1!
          let m := min PA.card (2 * r - 6)
          have hm_ev : m % 2 = 0 := by
            dsimp only [m]; rcases min_choice PA.card (2 * r - 6) with h | h <;> rw [h] <;> omega
          exact hbuild (r - 3) m (min_le_left _ _) (by dsimp only [m]; omega) (by dsimp only [m]; omega)
            (by rw [if_neg (by dsimp only [m] at *; omega)]; omega)
  omega

/-- Reverse direction for `L2 = L1 + 2`: `|D(t1)| <= 4 * r - 4` when `D(t2)` is nonempty. -/
private lemma one_pivot_gap2_rev {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 2)] (hL1 : 13 ≤ L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin (L1 + 2)} {r : ℕ} (hr_lo : 3 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h2ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).card ≤
      4 * r - 4 := by
  let r1 : Fin L1 → V := fun i => f1 (⟨L1 - 1, by omega⟩ - i)
  let r2 : Fin (L1 + 2) → V := fun j => f2 (⟨L1 + 1, by omega⟩ - j)
  have hr1_inj : Function.Injective r1 := fun a b h => sub_right_inj.mp (hf1 h)
  have hr2_inj : Function.Injective r2 := fun a b h => sub_right_inj.mp (hf2 h)
  have hr_disj : ∀ i j, r1 i ≠ r2 j := fun i j => hdisj _ _
  have hr1_cyc : ∀ i : Fin L1, G.Adj (r1 i) (r1 (i + 1)) := by
    intro i; simp only [r1]
    rw [show (⟨L1 - 1, by omega⟩ : Fin L1) - i = (⟨L1 - 1, by omega⟩ - (i + 1)) + 1 by abel]
    exact (hcyc1 _).symm
  have hr2_cyc : ∀ j : Fin (L1 + 2), G.Adj (r2 j) (r2 (j + 1)) := by
    intro j; simp only [r2]
    rw [show (⟨L1 + 1, by omega⟩ : Fin (L1 + 2)) - j = (⟨L1 + 1, by omega⟩ - (j + 1)) + 1 by abel]
    exact (hcyc2 _).symm
  let deltaF : Fin (L1 + 2) := ⟨2, by omega⟩
  let t1' : Fin (L1 + 2) := deltaF - t1
  let t2' : Fin (L1 + 2) := deltaF - t2
  have ht'_eq : t2' = t1' + ⟨2 * r, by omega⟩ := by simp only [t1', t2', ht_eq]; abel
  have hrev_bij : ∀ (t : Fin (L1 + 2)),
      ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))).card =
      ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 ((deltaF - t) + ⟨v, by omega⟩)))).card := by
    intro t
    refine Finset.card_bij (fun v _ => L1 - 1 - v) ?_ ?_ ?_
    · intro v hv
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      have h1' : (⟨L1 - 1, by omega⟩ : Fin L1) - ⟨L1 - 1 - v, by omega⟩ = ⟨v, hvL1⟩ := by
        symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show (L1 - 1 - v) + v = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2' : (⟨L1 + 1, by omega⟩ : Fin (L1 + 2)) - ((deltaF - t) + ⟨L1 - 1 - v, by omega⟩) = t + ⟨v, by omega⟩ := by
        have : (⟨L1 + 1, by omega⟩ : Fin (L1 + 2)) = deltaF + ⟨L1 - 1 - v, by omega⟩ + ⟨v, by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF]
          rw [Nat.mod_eq_of_lt (by omega : 2 + (L1 - 1 - v) < L1 + 2),
              Nat.mod_eq_of_lt (by omega : 2 + (L1 - 1 - v) + v < L1 + 2)]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2']; exact hadj
    · intro a ha b hb hab
      have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; omega
    · intro v' hv'
      have hv'L := Finset.mem_range.mp (Finset.mem_filter.mp hv').1
      have hadj := (Finset.mem_filter.mp hv').2.2
      refine ⟨L1 - 1 - v', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
      have h1' : (⟨L1 - 1, by omega⟩ : Fin L1) - ⟨v', hv'L⟩ = ⟨L1 - 1 - v', by omega⟩ := by
        symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show v' + (L1 - 1 - v') = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2' : (⟨L1 + 1, by omega⟩ : Fin (L1 + 2)) - ((deltaF - t) + ⟨v', by omega⟩) = t + ⟨L1 - 1 - v', by omega⟩ := by
        have : (⟨L1 + 1, by omega⟩ : Fin (L1 + 2)) = deltaF + ⟨v', by omega⟩ + ⟨L1 - 1 - v', by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF]
          rw [Nat.mod_eq_of_lt (by omega : 2 + v' < L1 + 2),
              Nat.mod_eq_of_lt (by omega : 2 + v' + (L1 - 1 - v') < L1 + 2)]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2'] at hadj; exact hadj
  rw [hrev_bij t1]
  have h2ne' : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 (t2' + ⟨v, by omega⟩)))).Nonempty := by
    rw [← Finset.card_pos, ← hrev_bij t2]; exact Finset.card_pos.mpr h2ne
  exact one_pivot_gap2_dir hL1 hr1_inj hr2_inj hr_disj hr1_cyc hr2_cyc hno hr_lo hr_hi ht'_eq h2ne'

/-- **Sharp Gap-2 O-O Bound:** For disjoint odd cycles `O1` (length `L1 >= 13`) and `O2` (length `L1 + 2`)
in a `C_{L1 - 2}`-free graph `G`: `e(O1, O2) <= 12 * (L1 + 2)`. -/
theorem gap2_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 2)] (hL1 : 13 ≤ L1) (hodd1 : Odd L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 2) => G.Adj (f1 p.1) (f2 p.2))).card ≤
      12 * (L1 + 2) := by
  have hodd2 : Odd (L1 + 2) := by rcases hodd1 with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
  let D : Fin (L1 + 2) → Finset ℕ := fun t =>
    (Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))
  have hcard_eq : (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 2) => G.Adj (f1 p.1) (f2 p.2))).card =
      ∑ t : Fin (L1 + 2), (D t).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2 - ⟨p.1.val, by have := p.1.isLt; omega⟩, p.1.val⟩) ?_ ?_ ?_
    · intro p hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p.1.isLt, p.1.isLt, ?_⟩⟩
      simpa using (Finset.mem_filter.mp hp).2
    · intro p1 _ p2 _ heq
      have h1 : p1.1.val = p2.1.val := congrArg Sigma.snd heq
      have h2 : p1.2 - ⟨p1.1.val, by have := p1.1.isLt; omega⟩ = p2.2 - ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        congrArg Sigma.fst heq
      have hidx : (⟨p1.1.val, by have := p1.1.isLt; omega⟩ : Fin (L1 + 2)) = ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        Fin.ext h1
      rw [hidx] at h2; exact Prod.ext (Fin.ext h1) (sub_left_inj.mp h2)
    · intro s hs
      obtain ⟨_, hv⟩ := Finset.mem_sigma.mp hs
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      exact ⟨(⟨s.2, hvL1⟩, s.1 + ⟨s.2, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, by ext <;> simp⟩
  let x : Fin (L1 + 2) → ℕ := fun i => (D (i + i)).card
  have hsum_bij : ∑ t : Fin (L1 + 2), (D t).card = ∑ i : Fin (L1 + 2), x i := by
    symm; exact Fintype.sum_bijective (fun i : Fin (L1 + 2) => i + i) (doubling_bijective hodd2) _ _ (fun _ => rfl)
  rw [hcard_eq, hsum_bij]
  have hx_le : ∀ i, x i ≤ L1 := fun i => le_trans (Finset.card_filter_le _ _) (by simp)
  have hpiv : ∀ i j : Fin (L1 + 2), ∀ r : ℕ, 3 ≤ r → 2 * r ≤ L1 - 3 →
      ((i - j).val = r ∨ (j - i).val = r) → 4 * r - 3 ≤ x i → x j = 0 := by
    intro i j r hr_lo hr_hi hdir hxi
    by_contra hxj
    have hxj_ne : (D (j + j)).Nonempty := Finset.card_pos.mp (by change 0 < x j; omega)
    have h2r_lt : 2 * r < L1 + 2 := by omega
    have hr_lt : r < L1 + 2 := by omega
    rcases hdir with hij | hji
    · have hij' : i = j + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hij)
      have ht_eq : i + i = (j + j) + ⟨2 * r, h2r_lt⟩ := by
        rw [hij']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_gap2_rev hL1 hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo hr_hi ht_eq hxj_ne
      change x i ≤ 4 * r - 4 at hbd; omega
    · have hji' : j = i + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hji)
      have ht_eq : j + j = (i + i) + ⟨2 * r, h2r_lt⟩ := by
        rw [hji']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_gap2_dir hL1 hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo hr_hi ht_eq hxj_ne
      change x i ≤ 4 * r - 4 at hbd; omega
  refine greedy_peak_pack (by omega) 2 9 12 (by omega) (by omega) (by omega) (by omega)
    (fun M => (M + 3) / 4) x (fun a b hab => by omega)
    (fun i => by have := hx_le i; omega)
    (fun i j r hlo hhi hdir => hpiv i j r hlo (by have := hx_le i; omega) hdir (by omega))
    (fun i j hdir hxi => hpiv i j 3 (by omega) (by omega) hdir (by omega)) ?_
  intro p hpT
  -- x p + 2 * max (x p) 16 <= 12 * ((x p + 3) / 4 + 1) for ALL x p >= 9!
  omega

/- ### Part 5: Sharp Gap-4 O-O Bound (`L2 = L1 + 4`) -/

/-- Single-vertex detour cycle of length `L - 8 + 2 = L - 6 = L1 - 2` on `C_{L1+4}`. -/
private lemma single_detour_gap8 {V : Type*} {G : SimpleGraph V}
    {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    {f : Fin L → V} (hf : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    (v : V) (hv : ∀ i, f i ≠ v) (a : Fin L)
    (h1 : G.Adj v (f a)) (h2 : G.Adj v (f (a + ⟨8, by omega⟩))) :
    cycleGraph (L - 6) ⊑ G := by
  let A := fwdArc f (a.val + 8) (L - 7)
  let vs := v :: A
  have hA_len : A.length = L - 7 := fwdArc_len _ _ _
  have hvs_len : vs.length = L - 6 := by simp [vs, hA_len]; omega
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; rw [hA_len, List.length_nil] at this; omega
  have hnd : vs.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f hf _ _ (by omega)⟩
    intro h; simp only [A, fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hv _ heq
  have hA_head : A.head hA_ne = f (a + ⟨8, by omega⟩) := by
    rw [fwdArc_head _ _ _ hA_ne]; congr 1
  have hA_last : A.getLast hA_ne = f a := by
    rw [fwdArc_last _ _ _ hA_ne]; congr 1; apply Fin.ext
    change (a.val + 8 + (L - 7 - 1)) % L = a.val
    rw [show a.val + 8 + (L - 7 - 1) = L + a.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
  have hch : vs.IsChain G.Adj := by
    have : vs = [v] ++ A := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f hcyc _ _)
    intro _ _; simp only [List.getLast_singleton]; rw [hA_head]; exact h2
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := List.cons_ne_nil _ _
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne]
    simp only [vs, List.getLast_cons hA_ne, List.head_cons, hA_last]; exact h1.symm
  have hc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rwa [hvs_len] at hc

/-- Generalized post-detour cycle for `L2 = L1 + 4` with `m` pre-cut and `(2*q+1 - m)` post-cut edges. -/
private lemma gap4_detour_post {V : Type*} {G : SimpleGraph V}
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 4)] (hL1 : 13 ≤ L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 4) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 4), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {r q m : ℕ} (hr_lo : 4 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (hm_le : m ≤ 2 * q + 1)
    (hbal : if m = 2 * q + 1 ∨ m % 2 = 1 then 2 * q + 1 = 2 * r - 3 else 2 * q + 1 = 2 * r - 7)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩))
    (a : Fin (2 * q + 1) → ℕ) (hma : StrictMono a)
    (hlo : 2 * r < a ⟨0, by omega⟩) (hhi : ∀ i, a i < L1)
    (hadj : ∀ i, G.Adj (f1 ⟨a i, hhi i⟩) (f2 ⟨if i.val < m then a i else a i + 4, by
      have := hhi i; split_ifs <;> omega⟩)) : False := by
  let c : Fin (2 * q + 1) → ℕ := fun i => if i.val < m then a i else a i + 4
  have hmc : StrictMono c := by
    intro i j hij; dsimp only [c]
    have hlt := hma hij
    split_ifs <;> omega
  have hc_lt : ∀ i, c i < L1 + 4 := fun i => by dsimp only [c]; have := hhi i; split_ifs <;> omega
  obtain ⟨dl, hdl_len, hdl_nd, hdl_ch, hdl_end, hdl_mem⟩ :=
    exists_zigzag_even (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 q a c hma hmc hhi hc_lt hadj
  have hsum_step : ∀ j : Fin q,
      a ⟨2 * j.val + 1, by omega⟩ - a ⟨2 * j.val, by omega⟩ +
      (c ⟨2 * j.val + 2, by omega⟩ - c ⟨2 * j.val + 1, by omega⟩) =
      (a ⟨2 * j.val + 2, by omega⟩ - a ⟨2 * j.val, by omega⟩) +
      (if 2 * j.val + 1 < m ∧ m ≤ 2 * j.val + 2 then 4 else 0) := by
    intro j; dsimp only [c]
    have h1 := hma (show (⟨2 * j.val, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have h2 := hma (show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    split_ifs <;> omega
  have hsum_a : ∑ j : Fin q, (a ⟨2 * j.val + 2, by omega⟩ - a ⟨2 * j.val, by omega⟩) =
      a ⟨2 * q, by omega⟩ - a ⟨0, by omega⟩ := by
    have h1 := sum_zigzag_eq q a hma
    rw [← h1]
    apply Finset.sum_congr rfl; intro j _
    have h01 := hma (show (⟨2 * j.val, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have h12 := hma (show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  have hsum_jump : (∑ j : Fin q, if 2 * j.val + 1 < m ∧ m ≤ 2 * j.val + 2 then 4 else 0) +
      (if 0 < m then 0 else 4) = if m = 2 * q + 1 ∨ m % 2 = 1 then 0 else 4 := by
    by_cases hcase : m = 2 * q + 1 ∨ m % 2 = 1
    · rw [if_pos hcase]
      have hm_pos : 0 < m := by rcases hcase with rfl | h <;> omega
      rw [if_pos hm_pos, add_zero]
      apply Finset.sum_eq_zero; intro j _; split_ifs with h
      · rcases hcase with rfl | hodd <;> omega
      · rfl
    · rw [if_neg hcase]
      by_cases hm0 : m = 0
      · subst hm0; rw [if_neg (by omega)]
        have h0 : ∑ j : Fin q, (if 2 * j.val + 1 < 0 ∧ 0 ≤ 2 * j.val + 2 then 4 else 0) = 0 :=
          Finset.sum_eq_zero (fun j _ => by simp)
        omega
      · rw [if_pos (by omega), add_zero]
        have hm_ev : m % 2 = 0 ∧ 2 ≤ m ∧ m ≤ 2 * q := by omega
        let j0 : Fin q := ⟨m / 2 - 1, by omega⟩
        rw [Finset.sum_eq_single j0]
        · simp only [j0]; split_ifs <;> omega
        · intro j _ hne; split_ifs with h
          · exact absurd (Fin.ext (by dsimp only [j0]; omega)) hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ j0) h
  have hdl_exact : dl.length + (c ⟨0, by omega⟩ - 2 * r) =
      (a ⟨2 * q, by omega⟩ - 2 * r) + 2 * q + (if m = 2 * q + 1 ∨ m % 2 = 1 then 0 else 4) := by
    have hrew : (∑ j : Fin q, (a ⟨2 * j.val + 1, by omega⟩ - a ⟨2 * j.val, by omega⟩ +
        (c ⟨2 * j.val + 2, by omega⟩ - c ⟨2 * j.val + 1, by omega⟩))) =
        (a ⟨2 * q, by omega⟩ - a ⟨0, by omega⟩) +
        ∑ j : Fin q, (if 2 * j.val + 1 < m ∧ m ≤ 2 * j.val + 2 then 4 else 0) := by
      rw [← hsum_a, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => hsum_step j)
    have hc0 : c ⟨0, by omega⟩ - 2 * r = (a ⟨0, by omega⟩ - 2 * r) + (if 0 < m then 0 else 4) := by
      dsimp only [c]; split_ifs <;> omega
    have ha0_le : a ⟨0, by omega⟩ ≤ a ⟨2 * q, by omega⟩ := by
      by_cases hq0 : q = 0
      · exact le_of_eq (congrArg a (Fin.ext (by simp [hq0])))
      · exact le_of_lt (hma (Fin.mk_lt_mk.mpr (by omega)))
    rw [hdl_len, hrew, hc0]; omega
  let a0 := a ⟨0, by omega⟩
  let a2q := a ⟨2 * q, by omega⟩
  let c0 := c ⟨0, by omega⟩
  have ha0_le : a0 ≤ a2q := by
    by_cases hq0 : q = 0
    · exact le_of_eq (congrArg a (Fin.ext (by simp [hq0])))
    · exact le_of_lt (hma (Fin.mk_lt_mk.mpr (by omega)))
  have hc0_gt : 2 * r < c0 := by dsimp only [c0, c]; split_ifs <;> omega
  have ha2q_lt : a2q < L1 := hhi ⟨2 * q, by omega⟩
  have hc0_lt : c0 < L1 + 4 := hc_lt ⟨0, by omega⟩
  let P0 : List V := f1 ⟨0, by omega⟩ :: fwdArc f2 (2 * r) (c0 - 2 * r + 1)
  let Pend : List V := fwdArc f1 a2q (L1 - a2q)
  let vs := (P0 ++ dl) ++ Pend
  have hP0_len : P0.length = c0 - 2 * r + 2 := by simp [P0, fwdArc_len]
  have hPend_len : Pend.length = L1 - a2q := fwdArc_len _ _ _
  have hvs_len : vs.length = L1 - 2 := by
    simp only [vs, List.length_append, hP0_len, hPend_len]
    dsimp only [a0, a2q, c0] at ha0_le ha2q_lt hc0_gt hc0_lt ⊢
    split_ifs at hbal hdl_exact <;> omega
  have hP0_arc_ne : fwdArc f2 (2 * r) (c0 - 2 * r + 1) ≠ [] := by
    intro h; have := congrArg List.length h; rw [fwdArc_len, List.length_nil] at this; omega
  have hPend_ne : Pend ≠ [] := by intro h; have := congrArg List.length h; rw [hPend_len, List.length_nil] at this; omega
  have hP0_mem : ∀ w ∈ P0, w = f1 ⟨0, by omega⟩ ∨ ∃ (u : ℕ) (hu : u < L1 + 4), 2 * r ≤ u ∧ u ≤ c0 ∧ w = f2 ⟨u, hu⟩ := by
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inl rfl
    · right; simp only [fwdArc, List.mem_map, List.mem_range] at hw'
      obtain ⟨s, hs, rfl⟩ := hw'; refine ⟨2 * r + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hPend_mem : ∀ w ∈ Pend, ∃ (u : ℕ) (hu : u < L1), a2q ≤ u ∧ u < L1 ∧ w = f1 ⟨u, hu⟩ := by
    intro w hw; simp only [Pend, fwdArc, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw; refine ⟨a2q + s, by omega, by omega, by omega, ?_⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f2 hf2 _ _ (by omega)⟩
    intro h; simp only [fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hdisj _ _ heq.symm
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨?_, fwdArc_nodup f1 hf1 _ _ (by omega), ?_⟩
    · rw [List.nodup_append]; refine ⟨hP0_nd, hdl_nd, ?_⟩
      intro x hx y hy heq; subst heq
      rcases hP0_mem x hx with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩
      · rcases hdl_mem _ hy with ⟨u2, hu2, hu2_ge, _, h⟩ | ⟨_, _, _, _, h⟩
        · have hfv : 0 = u2 := congrArg Fin.val (hf1 h); omega
        · exact hdisj _ _ h
      · rcases hdl_mem _ hy with ⟨_, _, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
        · exact hdisj _ _ h.symm
        · have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [c0] at hu1_le; omega
    · intro x hx y hy heq; subst heq
      obtain ⟨up, hup, hup_ge, _, rfl⟩ := hPend_mem _ hy
      rcases List.mem_append.mp hx with hx0 | hxdl
      · rcases hP0_mem _ hx0 with h | ⟨_, _, _, _, h⟩
        · have hfv : up = 0 := congrArg Fin.val (hf1 h); dsimp only [a0, a2q] at hup_ge ha0_le hlo; omega
        · exact hdisj _ _ h
      · rcases hdl_mem _ hxdl with ⟨u, hu, _, hu_lt, h⟩ | ⟨_, _, _, _, h⟩
        · have hfv : up = u := congrArg Fin.val (hf1 h); dsimp only [a2q] at hup_ge; omega
        · exact hdisj _ _ h
  have hP0_ch : P0.IsChain G.Adj := by
    have : P0 = [f1 ⟨0, by omega⟩] ++ fwdArc f2 (2 * r) (c0 - 2 * r + 1) := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
    intro _ hne; simp only [List.getLast_singleton, fwdArc_head _ _ _ hne]
    rw [show (⟨(2 * r) % (L1 + 4), Nat.mod_lt _ (by omega)⟩ : Fin (L1 + 4)) = ⟨2 * r, by omega⟩ from
      Fin.ext (Nat.mod_eq_of_lt (by omega))]
    exact hpiv
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 ⟨c0, hc0_lt⟩ := by
    simp only [P0, List.getLast_cons hP0_arc_ne, fwdArc_last _ _ _ hP0_arc_ne]
    congr 1; apply Fin.ext; change (2 * r + (c0 - 2 * r + 1 - 1)) % (L1 + 4) = c0
    rw [show 2 * r + (c0 - 2 * r + 1 - 1) = c0 by omega, Nat.mod_eq_of_lt hc0_lt]
  have hPend_head : Pend.head hPend_ne = f1 ⟨a2q, ha2q_lt⟩ := by
    rw [fwdArc_head _ _ _ hPend_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt ha2q_lt)
  have hPend_last : Pend.getLast hPend_ne = f1 ⟨L1 - 1, by omega⟩ := by
    rw [fwdArc_last _ _ _ hPend_ne]; congr 1; apply Fin.ext
    change (a2q + (L1 - a2q - 1)) % L1 = L1 - 1
    rw [show a2q + (L1 - a2q - 1) = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hch : vs.IsChain G.Adj := by
    apply isChain_append (P0 ++ dl) Pend
    · apply isChain_append P0 dl hP0_ch hdl_ch
      intro _ hne; rw [hP0_last, (hdl_end hne).1]; exact (hadj ⟨0, by omega⟩).symm
    · exact fwdArc_chain (by omega) f1 hcyc1 _ _
    · intro _ _; rw [hPend_head]
      by_cases hdl0 : dl = []
      · have hq0 : q = 0 := by have := congrArg List.length hdl0; simp [hdl_len] at this; omega
        have ha_eq : a2q = a0 := by dsimp only [a0, a2q]; congr 1; exact Fin.ext (by simp [hq0])
        simp only [hdl0, List.append_nil, hP0_last]
        rw [show f1 ⟨a2q, ha2q_lt⟩ = f1 ⟨a0, by omega⟩ from congrArg f1 (Fin.ext ha_eq)]
        exact (hadj ⟨0, by omega⟩).symm
      · rw [List.getLast_append_of_ne_nil _ hdl0, (hdl_end hdl0).2]
        exact (hadj ⟨2 * q, by omega⟩).symm
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := by intro h; have := congrArg List.length h; rw [hvs_len] at this; simp at this; omega
    have hne_p0 : P0 ≠ [] := List.cons_ne_nil _ _
    have hne_p0dl : P0 ++ dl ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0 _
    have hlast : vs.getLast hne = f1 ⟨L1 - 1, by omega⟩ := by
      simp only [vs, List.getLast_append_of_ne_nil _ hPend_ne, hPend_last]
    have hhead : vs.head hne = f1 ⟨0, by omega⟩ := by
      simp only [vs, List.head_append_of_ne_nil hne_p0dl, List.head_append_of_ne_nil hne_p0, P0, List.head_cons]
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne, hlast, hhead]
    have hstep : (⟨L1 - 1, by omega⟩ : Fin L1) + 1 = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [fin_val_add_one (by omega)]; simp; omega
    rw [← hstep]; exact hcyc1 _
  have hc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rw [hvs_len] at hc; exact hno hc

/-- Sharp 1-pivot exclusion for `L2 = L1 + 4`: `|D(t2)| <= 4 * r - 4` for `4 <= r <= (L1 - 3) / 2`. -/
private lemma one_pivot_gap4_dir {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 4)] (hL1 : 13 ≤ L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 4) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 4), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin (L1 + 4)} {r : ℕ} (hr_lo : 4 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h1ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card ≤
      4 * r - 4 := by
  obtain ⟨v1, hv1_m⟩ := h1ne
  have hv1 : v1 < L1 := Finset.mem_range.mp (Finset.mem_filter.mp hv1_m).1
  have hv1_adj : G.Adj (f1 ⟨v1, hv1⟩) (f2 (t1 + ⟨v1, by omega⟩)) := (Finset.mem_filter.mp hv1_m).2.2
  let g1 : Fin L1 → V := fun i => f1 (⟨v1, hv1⟩ + i)
  let g2 : Fin (L1 + 4) → V := fun j => f2 (t2 + ⟨v1, by omega⟩ + j)
  have hg1 : Function.Injective g1 := fun a b h => add_left_cancel (hf1 h)
  have hg2 : Function.Injective g2 := fun a b h => add_left_cancel (hf2 h)
  have hgdisj : ∀ i j, g1 i ≠ g2 j := fun i j => hdisj _ _
  have hg1_cyc : ∀ i : Fin L1, G.Adj (g1 i) (g1 (i + 1)) := fun i => by
    simp only [g1, ← add_assoc]; exact hcyc1 _
  have hg2_cyc : ∀ j : Fin (L1 + 4), G.Adj (g2 j) (g2 (j + 1)) := fun j => by
    simp only [g2, ← add_assoc]; exact hcyc2 _
  have hgpiv : G.Adj (g1 ⟨0, by omega⟩) (g2 ⟨2 * r, by omega⟩) := by
    have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨0, by omega⟩ = ⟨v1, hv1⟩ := Fin.ext (by rw [Fin.val_add]; simp [Nat.mod_eq_of_lt hv1])
    have h2 : t2 + ⟨v1, by omega⟩ + ⟨2 * r, by omega⟩ = t1 + ⟨v1, by omega⟩ := by rw [ht_eq]; abel
    simp only [g1, g2, h1, h2]; exact hv1_adj
  let cut := L1 - v1
  let D := (Finset.range L1).filter (fun i =>
    ∃ hi : i < L1, G.Adj (g1 ⟨i, hi⟩) (g2 ⟨if i < cut then i else i + 4, by split_ifs <;> omega⟩))
  have hcard : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card =
      D.card := by
    refine Finset.card_bij (fun v _ => if v1 ≤ v then v - v1 else L1 + v - v1) ?_ ?_ ?_
    · intro v hv
      have hvL := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      by_cases hge : v1 ≤ v
      · simp only [if_pos hge]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
        simp only [if_pos (by dsimp only [cut]; omega : v - v1 < cut)]
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨v - v1, by omega⟩ = ⟨v, hvL⟩ := by
          apply Fin.ext; rw [Fin.val_add]; simp only [show v1 + (v - v1) = v by omega, Nat.mod_eq_of_lt hvL]
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨v - v1, by omega⟩ = t2 + ⟨v, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
          simp only [show v1 + (v - v1) = v by omega, Nat.mod_eq_of_lt (by omega : v < L1 + 4)]
        simp only [g1, g2, h1, h2]; exact hadj
      · simp only [if_neg hge]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
        simp only [if_neg (by dsimp only [cut]; omega : ¬ L1 + v - v1 < cut)]
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨L1 + v - v1, by omega⟩ = ⟨v, hvL⟩ := by
          apply Fin.ext; rw [Fin.val_add]
          simp only [show v1 + (L1 + v - v1) = L1 + v by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hvL]
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨L1 + v - v1 + 4, by omega⟩ = t2 + ⟨v, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
          simp only [show v1 + (L1 + v - v1 + 4) = (L1 + 4) + v by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : v < L1 + 4)]
        simp only [g1, g2, h1, h2]; exact hadj
    · intro a ha b hb hab
      have haL := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbL := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      split_ifs at hab <;> omega
    · intro i hi
      have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hadj := (Finset.mem_filter.mp hi).2.2
      by_cases hlt : i < cut
      · simp only [if_pos hlt] at hadj
        refine ⟨v1 + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [cut] at hlt; omega),
          by dsimp only [cut] at hlt; omega, ?_⟩, by simp⟩
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨i, hiL⟩ = ⟨v1 + i, by dsimp only [cut] at hlt; omega⟩ :=
          Fin.ext (by rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega))
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨i, by omega⟩ = t2 + ⟨v1 + i, by dsimp only [cut] at hlt; omega⟩ := by
          rw [add_assoc]; congr 1
          exact Fin.ext (by rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega))
        simpa only [g1, g2, h1, h2] using hadj
      · simp only [if_neg hlt] at hadj
        refine ⟨v1 + i - L1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [cut] at hlt; omega),
          by dsimp only [cut] at hlt; omega, ?_⟩, by rw [if_neg (by dsimp only [cut] at hlt; omega)]; omega⟩
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨i, hiL⟩ = ⟨v1 + i - L1, by dsimp only [cut] at hlt; omega⟩ := by
          apply Fin.ext; rw [Fin.val_add]; change (v1 + i) % L1 = v1 + i - L1
          conv_lhs => rw [show v1 + i = L1 + (v1 + i - L1) by dsimp only [cut] at hlt; omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega)]
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨i + 4, by omega⟩ = t2 + ⟨v1 + i - L1, by dsimp only [cut] at hlt; omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (v1 + (i + 4)) % (L1 + 4) = v1 + i - L1
          conv_lhs => rw [show v1 + (i + 4) = (L1 + 4) + (v1 + i - L1) by dsimp only [cut] at hlt; omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega)]
        simpa only [g1, g2, h1, h2] using hadj
  rw [hcard]
  let Mid := D.filter (fun i => i ≤ 2 * r)
  let Post := D.filter (fun i => 2 * r < i)
  have hD_split : D.card = Mid.card + Post.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := D) (p := fun i => i ≤ 2 * r)
    have h2 : D.filter (fun i => ¬ i ≤ 2 * r) = Post := by
      ext i; simp only [Post, Finset.mem_filter]; constructor <;> (rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩)
    rw [← h2]; exact h1.symm
  have hMid_le : Mid.card ≤ 2 * r := by
    have hforb : ∃ u ≤ 2 * r, u ∉ Mid := by
      by_cases hcut : r - 4 < cut
      · refine ⟨r - 4, by omega, fun hmem => ?_⟩
        have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.2
        simp only [if_pos hcut] at hadj
        by_cases hr4 : r = 4
        · subst hr4
          have hc := single_detour_gap8 (by omega) hg2 hg2_cyc (g1 ⟨0, by omega⟩)
            (fun j h => hgdisj _ _ h.symm) ⟨0, by omega⟩ hadj (by simpa using hgpiv)
          rw [show L1 + 4 - 6 = L1 - 2 by omega] at hc; exact hno hc
        · have ha : (⟨0, by omega⟩ : Fin L1) ≠ ⟨r - 4, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hb : (⟨2 * r, by omega⟩ : Fin (L1 + 4)) ≠ ⟨r - 4, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have h1 : ((⟨r - 4, by omega⟩ : Fin L1) - ⟨0, by omega⟩).val = r - 4 := by
            rw [Fin.val_sub]; simp [Nat.mod_eq_of_lt (by omega : r - 4 < L1)]
          have h2 : ((⟨r - 4, by omega⟩ : Fin (L1 + 4)) - ⟨2 * r, by omega⟩).val = L1 - r := by
            rw [Fin.val_sub]; dsimp only
            rw [show L1 + 4 - 2 * r + (r - 4) = L1 - r by omega, Nat.mod_eq_of_lt (by omega)]
          have hc := two_cross_edge_cycle (by omega) (by omega) hg1 hg2 hgdisj hg1_cyc hg2_cyc ha hb hgpiv hadj
            (Or.inl h1.symm) (Or.inl h2.symm)
          rw [show r - 4 + (L1 - r) + 2 = L1 - 2 by omega] at hc; exact hno hc
      · refine ⟨r, by omega, fun hmem => ?_⟩
        have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.2
        simp only [if_neg (by omega : ¬ r < cut)] at hadj
        by_cases hr4 : r = 4
        · subst hr4
          exact hno (single_detour_gap4 (by omega) hg1 hg1_cyc (g2 ⟨8, by omega⟩)
            (fun i h => hgdisj _ _ h) ⟨0, by omega⟩ hgpiv.symm (by simpa using hadj.symm))
        · have ha : (⟨0, by omega⟩ : Fin L1) ≠ ⟨r, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hb : (⟨2 * r, by omega⟩ : Fin (L1 + 4)) ≠ ⟨r + 4, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have h1 : ((⟨0, by omega⟩ : Fin L1) - ⟨r, by omega⟩).val = L1 - r := by
            rw [Fin.val_sub]; dsimp only
            rw [show L1 - r + 0 = L1 - r by omega, Nat.mod_eq_of_lt (by omega)]
          have h2 : ((⟨2 * r, by omega⟩ : Fin (L1 + 4)) - ⟨r + 4, by omega⟩).val = r - 4 := by
            rw [Fin.val_sub]; dsimp only
            rw [show L1 + 4 - (r + 4) + 2 * r = (L1 + 4) + (r - 4) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have hc := two_cross_edge_cycle (by omega) (by omega) hg1 hg2 hgdisj hg1_cyc hg2_cyc ha hb hgpiv hadj
            (Or.inr h1.symm) (Or.inr h2.symm)
          rw [show L1 - r + (r - 4) + 2 = L1 - 2 by omega] at hc; exact hno hc
    obtain ⟨u, hu_le, hu_not⟩ := hforb
    have hsub : Mid ⊆ (Finset.range (2 * r + 1)).erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hu_not (h ▸ hx), Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
    omega
  have hPost_le : Post.card ≤ 2 * r - 4 := by
    by_contra hgt; push Not at hgt
    let PA := Post.filter (fun i => i < cut)
    let PB := Post.filter (fun i => ¬ i < cut)
    have hPAB : PA.card + PB.card = Post.card := Finset.card_filter_add_card_filter_not _
    let eA := PA.orderEmbOfFin rfl
    let eB := PB.orderEmbOfFin rfl
    have hbuild : ∀ (q m : ℕ), m ≤ PA.card → (2 * q + 1 - m) ≤ PB.card → m ≤ 2 * q + 1 →
        (if m = 2 * q + 1 ∨ m % 2 = 1 then 2 * q + 1 = 2 * r - 3 else 2 * q + 1 = 2 * r - 7) → False := by
      intro q m hmA hmB hm_le hbal
      let a : Fin (2 * q + 1) → ℕ := fun i =>
        if hi : i.val < m then eA ⟨i.val, by omega⟩ else eB ⟨i.val - m, by omega⟩
      have hma : StrictMono a := by
        intro i j hij; dsimp only [a]
        split_ifs with h1 h2 h2
        · exact eA.strictMono (Fin.mk_lt_mk.mpr hij)
        · have hA1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PA rfl ⟨i.val, by omega⟩)).2
          have hB2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PB rfl ⟨j.val - m, by omega⟩)).2
          change eA ⟨i.val, by omega⟩ < eB ⟨j.val - m, by omega⟩
          dsimp only [eA, eB]; omega
        · omega
        · exact eB.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hlo : 2 * r < a ⟨0, by omega⟩ := by
        dsimp only [a]; split_ifs with h1
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PA rfl _)).1).2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PB rfl _)).1).2
      have hhi : ∀ i, a i < L1 := by
        intro i; dsimp only [a]; split_ifs with h1
        · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PA rfl _)).1).1).1
        · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PB rfl _)).1).1).1
      have hadj : ∀ i, G.Adj (g1 ⟨a i, hhi i⟩) (g2 ⟨if i.val < m then a i else a i + 4, by
          have := hhi i; split_ifs <;> omega⟩) := by
        intro i; dsimp only [a]; split_ifs with h1
        · have hm := Finset.orderEmbOfFin_mem PA rfl ⟨i.val, by omega⟩
          have hlt := (Finset.mem_filter.mp hm).2
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2.2
          simpa only [if_pos hlt] using ha
        · have hm := Finset.orderEmbOfFin_mem PB rfl ⟨i.val - m, by omega⟩
          have hnlt := (Finset.mem_filter.mp hm).2
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2.2
          simpa only [if_neg hnlt] using ha
      exact gap4_detour_post hL1 hg1 hg2 hgdisj hg1_cyc hg2_cyc hno hr_lo hr_hi hm_le hbal hgpiv a hma hlo hhi hadj
    by_cases hA_big : 2 * r - 3 ≤ PA.card
    · exact hbuild (r - 2) (2 * r - 3) hA_big (by omega) (by omega) (by rw [if_pos (Or.inl (by omega))]; omega)
    · by_cases hB_big : 2 * r - 7 ≤ PB.card
      · exact hbuild (r - 4) 0 (by omega) (by omega) (by omega) (by rw [if_neg (by omega)]; omega)
      · by_cases hA_odd : PA.card % 2 = 1
        · exact hbuild (r - 2) PA.card (le_refl _) (by omega) (by omega) (by rw [if_pos (Or.inr hA_odd)]; omega)
        · let m := min PA.card (2 * r - 8)
          have hm_ev : m % 2 = 0 := by
            dsimp only [m]; rcases min_choice PA.card (2 * r - 8) with h | h <;> rw [h] <;> omega
          exact hbuild (r - 4) m (min_le_left _ _) (by dsimp only [m]; omega) (by dsimp only [m]; omega)
            (by rw [if_neg (by dsimp only [m] at *; omega)]; omega)
  omega

/-- Reverse direction for `L2 = L1 + 4`: `|D(t1)| <= 4 * r - 4` when `D(t2)` is nonempty. -/
private lemma one_pivot_gap4_rev {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 4)] (hL1 : 13 ≤ L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 4) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 4), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin (L1 + 4)} {r : ℕ} (hr_lo : 4 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h2ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).card ≤
      4 * r - 4 := by
  let r1 : Fin L1 → V := fun i => f1 (⟨L1 - 1, by omega⟩ - i)
  let r2 : Fin (L1 + 4) → V := fun j => f2 (⟨L1 + 3, by omega⟩ - j)
  have hr1_inj : Function.Injective r1 := fun a b h => sub_right_inj.mp (hf1 h)
  have hr2_inj : Function.Injective r2 := fun a b h => sub_right_inj.mp (hf2 h)
  have hr_disj : ∀ i j, r1 i ≠ r2 j := fun i j => hdisj _ _
  have hr1_cyc : ∀ i : Fin L1, G.Adj (r1 i) (r1 (i + 1)) := by
    intro i; simp only [r1]
    rw [show (⟨L1 - 1, by omega⟩ : Fin L1) - i = (⟨L1 - 1, by omega⟩ - (i + 1)) + 1 by abel]
    exact (hcyc1 _).symm
  have hr2_cyc : ∀ j : Fin (L1 + 4), G.Adj (r2 j) (r2 (j + 1)) := by
    intro j; simp only [r2]
    rw [show (⟨L1 + 3, by omega⟩ : Fin (L1 + 4)) - j = (⟨L1 + 3, by omega⟩ - (j + 1)) + 1 by abel]
    exact (hcyc2 _).symm
  let deltaF : Fin (L1 + 4) := ⟨4, by omega⟩
  let t1' : Fin (L1 + 4) := deltaF - t1
  let t2' : Fin (L1 + 4) := deltaF - t2
  have ht'_eq : t2' = t1' + ⟨2 * r, by omega⟩ := by simp only [t1', t2', ht_eq]; abel
  have hrev_bij : ∀ (t : Fin (L1 + 4)),
      ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))).card =
      ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 ((deltaF - t) + ⟨v, by omega⟩)))).card := by
    intro t
    refine Finset.card_bij (fun v _ => L1 - 1 - v) ?_ ?_ ?_
    · intro v hv
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      have h1' : (⟨L1 - 1, by omega⟩ : Fin L1) - ⟨L1 - 1 - v, by omega⟩ = ⟨v, hvL1⟩ := by
        symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show (L1 - 1 - v) + v = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2' : (⟨L1 + 3, by omega⟩ : Fin (L1 + 4)) - ((deltaF - t) + ⟨L1 - 1 - v, by omega⟩) = t + ⟨v, by omega⟩ := by
        have : (⟨L1 + 3, by omega⟩ : Fin (L1 + 4)) = deltaF + ⟨L1 - 1 - v, by omega⟩ + ⟨v, by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF]
          rw [Nat.mod_eq_of_lt (by omega : 4 + (L1 - 1 - v) < L1 + 4),
              Nat.mod_eq_of_lt (by omega : 4 + (L1 - 1 - v) + v < L1 + 4)]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2']; exact hadj
    · intro a ha b hb hab
      have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; omega
    · intro v' hv'
      have hv'L := Finset.mem_range.mp (Finset.mem_filter.mp hv').1
      have hadj := (Finset.mem_filter.mp hv').2.2
      refine ⟨L1 - 1 - v', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
      have h1' : (⟨L1 - 1, by omega⟩ : Fin L1) - ⟨v', hv'L⟩ = ⟨L1 - 1 - v', by omega⟩ := by
        symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show v' + (L1 - 1 - v') = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2' : (⟨L1 + 3, by omega⟩ : Fin (L1 + 4)) - ((deltaF - t) + ⟨v', by omega⟩) = t + ⟨L1 - 1 - v', by omega⟩ := by
        have : (⟨L1 + 3, by omega⟩ : Fin (L1 + 4)) = deltaF + ⟨v', by omega⟩ + ⟨L1 - 1 - v', by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF]
          rw [Nat.mod_eq_of_lt (by omega : 4 + v' < L1 + 4),
              Nat.mod_eq_of_lt (by omega : 4 + v' + (L1 - 1 - v') < L1 + 4)]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2'] at hadj; exact hadj
  rw [hrev_bij t1]
  have h2ne' : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 (t2' + ⟨v, by omega⟩)))).Nonempty := by
    rw [← Finset.card_pos, ← hrev_bij t2]; exact Finset.card_pos.mpr h2ne
  exact one_pivot_gap4_dir hL1 hr1_inj hr2_inj hr_disj hr1_cyc hr2_cyc hno hr_lo hr_hi ht'_eq h2ne'

/-- **Sharp Gap-4 O-O Bound:** For disjoint odd cycles `O1` (length `L1 >= 13`) and `O2` (length `L1 + 4`)
in a `C_{L1 - 2}`-free graph `G`: `e(O1, O2) <= 18 * (L1 + 4)`. -/
theorem gap4_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 4)] (hL1 : 13 ≤ L1) (hodd1 : Odd L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 4) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 4), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 4) => G.Adj (f1 p.1) (f2 p.2))).card ≤
      18 * (L1 + 4) := by
  have hodd2 : Odd (L1 + 4) := by rcases hodd1 with ⟨m, rfl⟩; exact ⟨m + 2, by omega⟩
  let D : Fin (L1 + 4) → Finset ℕ := fun t =>
    (Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))
  have hcard_eq : (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 4) => G.Adj (f1 p.1) (f2 p.2))).card =
      ∑ t : Fin (L1 + 4), (D t).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2 - ⟨p.1.val, by have := p.1.isLt; omega⟩, p.1.val⟩) ?_ ?_ ?_
    · intro p hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p.1.isLt, p.1.isLt, ?_⟩⟩
      simpa using (Finset.mem_filter.mp hp).2
    · intro p1 _ p2 _ heq
      have h1 : p1.1.val = p2.1.val := congrArg Sigma.snd heq
      have h2 : p1.2 - ⟨p1.1.val, by have := p1.1.isLt; omega⟩ = p2.2 - ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        congrArg Sigma.fst heq
      have hidx : (⟨p1.1.val, by have := p1.1.isLt; omega⟩ : Fin (L1 + 4)) = ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        Fin.ext h1
      rw [hidx] at h2; exact Prod.ext (Fin.ext h1) (sub_left_inj.mp h2)
    · intro s hs
      obtain ⟨_, hv⟩ := Finset.mem_sigma.mp hs
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      exact ⟨(⟨s.2, hvL1⟩, s.1 + ⟨s.2, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, by ext <;> simp⟩
  let x : Fin (L1 + 4) → ℕ := fun i => (D (i + i)).card
  have hsum_bij : ∑ t : Fin (L1 + 4), (D t).card = ∑ i : Fin (L1 + 4), x i := by
    symm; exact Fintype.sum_bijective (fun i : Fin (L1 + 4) => i + i) (doubling_bijective hodd2) _ _ (fun _ => rfl)
  rw [hcard_eq, hsum_bij]
  have hx_le : ∀ i, x i ≤ L1 := fun i => le_trans (Finset.card_filter_le _ _) (by simp)
  have hpiv : ∀ i j : Fin (L1 + 4), ∀ r : ℕ, 4 ≤ r → 2 * r ≤ L1 - 3 →
      ((i - j).val = r ∨ (j - i).val = r) → 4 * r - 3 ≤ x i → x j = 0 := by
    intro i j r hr_lo hr_hi hdir hxi
    by_contra hxj
    have hxj_ne : (D (j + j)).Nonempty := Finset.card_pos.mp (by change 0 < x j; omega)
    have h2r_lt : 2 * r < L1 + 4 := by omega
    have hr_lt : r < L1 + 4 := by omega
    rcases hdir with hij | hji
    · have hij' : i = j + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hij)
      have ht_eq : i + i = (j + j) + ⟨2 * r, h2r_lt⟩ := by
        rw [hij']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_gap4_rev hL1 hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo hr_hi ht_eq hxj_ne
      change x i ≤ 4 * r - 4 at hbd; omega
    · have hji' : j = i + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hji)
      have ht_eq : j + j = (i + i) + ⟨2 * r, h2r_lt⟩ := by
        rw [hji']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_gap4_dir hL1 hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo hr_hi ht_eq hxj_ne
      change x i ≤ 4 * r - 4 at hbd; omega
  refine greedy_peak_pack (by omega) 3 13 18 (by omega) (by omega) (by omega) (by omega)
    (fun M => (M + 3) / 4) x (fun a b hab => by omega)
    (fun i => by have := hx_le i; omega)
    (fun i j r hlo hhi hdir => hpiv i j r hlo (by have := hx_le i; omega) hdir (by omega))
    (fun i j hdir hxi => hpiv i j 4 (by omega) (by omega) hdir (by omega)) ?_
  intro p hpT
  -- x p + 3 * max (x p) 24 <= 18 * ((x p + 3) / 4 + 1) for ALL x p >= 13!
  omega

end OddSharpOO

namespace OddProof2BSubAOO

open SimpleGraph Finset

private lemma equal_oo_bound_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 13 ≤ L1) (hodd1 : Odd L1) (heq : L2 = L1)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 4 * L2 := by
  subst heq
  exact OddSharpOO.equal_oo_bound hL1 hodd1 hf1 hf2 hdisj hcyc1 hcyc2 hno

private lemma gap2_oo_bound_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 13 ≤ L1) (hodd1 : Odd L1) (heq : L2 = L1 + 2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 12 * L2 := by
  subst heq
  exact OddSharpOO.gap2_oo_bound hL1 hodd1 hf1 hf2 hdisj hcyc1 hcyc2 hno

private lemma gap4_oo_bound_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 13 ≤ L1) (hodd1 : Odd L1) (heq : L2 = L1 + 4)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 18 * L2 := by
  subst heq
  exact OddSharpOO.gap4_oo_bound hL1 hodd1 hf1 hf2 hdisj hcyc1 hcyc2 hno

end OddProof2BSubAOO

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro m L1 L2 _ _ G _ f1 f2 hL1 hL12 hL2_hi ho1 ho2 hd hf1 hf2 hno
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact @OddGlobalDiagOO.global_diag_oo_bound _ _ _ G _ L1 L2 _ _
      hL1 hL12 ho1 ho2 hL2_hi f1 f2 f1.injective f2.injective hd hf1 hf2 hno
  · intro heq
    exact OddProof2BSubAOO.equal_oo_bound_eq (by omega) ho1 heq f1.injective f2.injective hd hf1 hf2 hno
  · intro heq
    exact OddProof2BSubAOO.gap2_oo_bound_eq (by omega) ho1 heq f1.injective f2.injective hd hf1 hf2 hno
  · intro heq
    exact OddProof2BSubAOO.gap4_oo_bound_eq (by omega) ho1 heq f1.injective f2.injective hd hf1 hf2 hno
  · exact @OddSharpOO.four_clique_oo_bound _ _ G _ L1 L2 _ _
      (by omega) hL12 (by omega) ho1 ho2 f1 f2 f1.injective f2.injective hd hf1 hf2 hno
