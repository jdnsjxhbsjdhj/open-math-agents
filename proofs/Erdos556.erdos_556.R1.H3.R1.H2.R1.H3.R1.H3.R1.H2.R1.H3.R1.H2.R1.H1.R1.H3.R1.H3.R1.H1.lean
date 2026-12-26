import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1` (O-O Oracle: GlobalDiag + FourClique)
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

end OddSharpOO


theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro m L1 L2 _ _ G _ f1 f2 hL1 hL12 hL2_hi ho1 ho2 hd hf1 hf2 hno
  refine ⟨?_, ?_⟩
  · exact @OddGlobalDiagOO.global_diag_oo_bound _ _ _ G _ L1 L2 _ _
      hL1 hL12 ho1 ho2 hL2_hi f1 f2 f1.injective f2.injective hd hf1 hf2 hno
  · exact @OddSharpOO.four_clique_oo_bound _ _ G _ L1 L2 _ _
      (by omega) hL12 (by omega) ho1 ho2 f1 f2 f1.injective f2.injective hd hf1 hf2 hno
