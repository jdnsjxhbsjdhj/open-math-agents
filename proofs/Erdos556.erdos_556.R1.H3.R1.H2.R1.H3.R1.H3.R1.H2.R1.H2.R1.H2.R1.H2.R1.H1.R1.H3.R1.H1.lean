import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-
Leaf Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1` (`P_2` common-neighbor cross-degree oracle):
Proves `3 * min(d(u, O1), d(v, O1)) <= L1 + 4` (`d1 >= 2`) and `3 * (d(u, O1) + d(v, O1)) <= 2 * L1`
(`d1 >= 4`) via `OddCycleLibC1.thm_p2_pair_bound_4` and `OddCycleLibC1.thm_p2_d4_bound`.
-/


namespace OddCycleLibC1

open SimpleGraph Finset

/- ### Section 1: Minimal Cycle-from-List Helpers -/

private theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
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
        apply Fin.ext
        rw [hxy]
        simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]
    exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private theorem cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V} {U : Set V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hmem : ∀ x ∈ vs, x ∈ U)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < vs.length), G.Adj vs[i] vs[i + 1])
    (hwrap : G.Adj vs[vs.length - 1] vs[0]) :
    cycleGraph vs.length ⊑ G.induce U := by
  have hne : NeZero vs.length := ⟨by omega⟩
  let g : Fin vs.length → ↑U := fun i => ⟨vs[i.val], hmem vs[i.val] (List.getElem_mem _)⟩
  apply cycleGraph_of_fin_adj hlen g
  · intro a b hab
    have hval : vs[a.val] = vs[b.val] := congrArg Subtype.val hab
    have hidx : a.val = b.val := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact Fin.ext hidx
  · intro i
    show G.Adj vs[i.val] vs[(i + 1).val]
    have hi := i.isLt
    by_cases hlt : i.val + 1 < vs.length
    · have hadd : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        exact Nat.mod_eq_of_lt hlt
      simp only [hadd]
      exact hchain i.val hlt
    · have hadd : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        have : i.val + 1 = vs.length := by omega
        rw [this, Nat.mod_self]
      have heq : i.val = vs.length - 1 := by omega
      simp only [hadd, heq]
      exact hwrap

private lemma mod_eq_cancel_add {L a i j : ℕ} (hi : i < L) (hj : j < L)
    (h : (a + i) % L = (a + j) % L) : i = j := by
  have hme : i ≡ j [MOD L] := Nat.ModEq.add_left_cancel' a h
  have hmod : i % L = j % L := hme
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

private def cycArc {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) : List V :=
  (List.range len).map (fun i => f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩)

private lemma cycArc_length {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) :
    (cycArc f a len).length = len := by simp [cycArc]

private lemma cycArc_getElem {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len i : ℕ)
    (hi : i < (cycArc f a len).length) :
    (cycArc f a len)[i] = f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simp [cycArc]

private lemma cycArc_nodup {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) (hlen : len ≤ L) :
    (cycArc f a len).Nodup := by
  rw [cycArc, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  exact mod_eq_cancel_add (by omega) (by omega) (congrArg Fin.val (f.injective heq))

private lemma cycArc_chain {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L ↪ V) (hadj : ∀ j : Fin L, G.Adj (f j) (f (j + 1))) (a len : ℕ) :
    (cycArc f a len).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [cycArc_length] at hi
  simp only [cycArc_getElem]
  have hnext : (⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) + 1 =
      ⟨(a + (i + 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [← hnext]
  exact hadj _

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 := hl (l.length - 1 - (i + 1)) (by omega)
  have h2 := h1.symm
  convert h2 using 2; omega

private lemma isChain_append {V : Type*} {G : SimpleGraph V} (A B : List V)
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (hlink : ∀ (hneA : A ≠ []) (hneB : B ≠ []), G.Adj (A.getLast hneA) (B.head hneB)) :
    (A ++ B).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hA hB ⊢
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < A.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hA i h1
  · by_cases h2 : i < A.length
    · have hiA : i = A.length - 1 := by omega
      have hiB : i + 1 - A.length = 0 := by omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have hneA : A ≠ [] := by intro h; simp [h] at h2
      have hneB : B ≠ [] := by intro h; simp [h] at hi; omega
      have hL1 : A[i] = A.getLast hneA := by simp only [hiA]; exact (List.getLast_eq_getElem hneA).symm
      have hH2 : B[i + 1 - A.length] = B.head hneB := by simp only [hiB]; exact (List.head_eq_getElem_zero hneB).symm
      rw [hL1, hH2]
      exact hlink hneA hneB
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have : i + 1 - A.length = (i - A.length) + 1 := by omega
      simp only [this]
      exact hB (i - A.length) (by omega)

/- ### Section 2: Single-Vertex Detour & External Degree Bounds (`Lemma 1`) -/

private lemma single_vertex_detour_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (v : V) (hvU : v ∈ U) (hv_out : ∀ j, f j ≠ v)
    (x : Fin L) (s : ℕ) (hs_lo : 2 ≤ s) (hs_hi : s ≤ L - 1)
    (h1 : G.Adj v (f x))
    (h2 : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (L - s + 2) ⊑ G.induce U := by
  let A := cycArc f (x.val + s) (L - s + 1)
  let vs := v :: A
  have hlen : vs.length = L - s + 2 := by simp [vs, A, cycArc_length]
  have hnodup : vs.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, cycArc_nodup f _ _ (by omega)⟩
    intro hvA
    simp only [A, cycArc, List.mem_map] at hvA
    obtain ⟨_, _, heq⟩ := hvA
    exact hv_out _ heq
  have hvs_mem : ∀ w ∈ vs, w ∈ U := by
    intro w hw
    simp only [vs, List.mem_cons, A, cycArc, List.mem_map] at hw
    rcases hw with rfl | ⟨_, _, rfl⟩
    · exact hvU
    · exact hmem _
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; simp [A, cycArc_length] at this
  have hA_head : A.head hA_ne = f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A, cycArc_getElem, Nat.add_zero]
  have hA_last : A.getLast hA_ne = f x := by
    rw [List.getLast_eq_getElem]; simp only [A, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    have hsum : x.val + s + (L - s + 1 - 1) = L + x.val := by omega
    simp only [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]
  have hvs_ch : vs.IsChain G.Adj := by
    have : vs = [v] ++ A := rfl
    rw [this]
    apply isChain_append [v] A (List.isChain_singleton v) (cycArc_chain (by omega) f hadj _ _)
    intro _ _; simp only [List.getLast_singleton, hA_head]; exact h2
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := List.cons_ne_nil v A
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs, List.getLast_cons hA_ne, List.head_cons, hA_last]
    exact h1.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma card_parity_avoid_window_le_two (d : ℕ) (hd_even : d % 2 = 0) (hd_ge : 2 ≤ d)
    (S : Finset ℕ) (hsub : ∀ a ∈ S, a < d + 6)
    (hpar : ∀ a ∈ S, ∀ b ∈ S, a % 2 = b % 2)
    (havoid : ∀ a ∈ S, ∀ b ∈ S, a < b → ¬ (4 ≤ b - a ∧ b - a ≤ d + 2 ∧ (b - a) % 2 = 0)) :
    S.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  let e := S.orderEmbOfFin rfl
  let a := e ⟨0, by omega⟩
  let b := e ⟨1, by omega⟩
  let c := e ⟨2, by omega⟩
  have ha : a ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, by omega⟩
  have hb : b ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨1, by omega⟩
  have hc : c ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨2, by omega⟩
  have hab : a < b := e.strictMono (by show 0 < 1; omega)
  have hbc : b < c := e.strictMono (by show 1 < 2; omega)
  have hac : a < c := lt_trans hab hbc
  have haW := hsub a ha; have hbW := hsub b hb; have hcW := hsub c hc
  have hpab := hpar a ha b hb; have hpbc := hpar b hb c hc
  have h1 := havoid a ha b hb hab
  have h2 := havoid b hb c hc hbc
  have h3 := havoid a ha c hc hac
  omega

/-- External degree bound (`Lemma 1`): `2 * d(v, O) <= L - 1` AND `(d + 6) * d(v, O) <= 4 * L`. -/
theorem external_deg_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {k d L : ℕ} [NeZero L]
    (hk : 5 ≤ k) (hd_even : d % 2 = 0) (hd_ge : 2 ≤ d) (hL_eq : L = 2 * k + 1 + d)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U))
    (v : V) (hvU : v ∈ U) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    2 * A.card ≤ L - 1 ∧ (d + 6) * A.card ≤ 4 * L := by
  intro A
  have havoid : ∀ x ∈ A, ∀ s : ℕ, 4 ≤ s → s ≤ d + 2 → s % 2 = 0 →
      ¬ (⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) ∈ A := by
    intro x hx s hs_lo hs_hi hs_ev hxs
    have hxA : G.Adj v (f x) := (Finset.mem_filter.mp hx).2
    have hxsA : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := (Finset.mem_filter.mp hxs).2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj v hvU hv_out x s (by omega) (by omega) hxA hxsA
    exact hno (L - s + 2) ⟨(L - s + 1) / 2, by omega⟩ (by omega) (by omega) hcyc
  have hpart1 : 2 * A.card ≤ L - 1 := by
    let A4 := A.image (fun x : Fin L => (⟨(x.val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L))
    have hdisj : Disjoint A A4 := by
      rw [Finset.disjoint_left]
      intro y hyA hyA4
      simp only [A4, Finset.mem_image] at hyA4
      obtain ⟨x, hxA, rfl⟩ := hyA4
      exact havoid x hxA 4 (by omega) (by omega) (by omega) hyA
    have hinj : Function.Injective (fun x : Fin L => (⟨(x.val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L)) := by
      intro a b hab
      have hv : (a.val + 4) % L = (b.val + 4) % L := congrArg Fin.val hab
      have hcomm : (4 + a.val) % L = (4 + b.val) % L := by rwa [Nat.add_comm 4 a.val, Nat.add_comm 4 b.val]
      exact Fin.ext (mod_eq_cancel_add a.isLt b.isLt hcomm)
    have hleL : 2 * A.card ≤ L := by
      have hu := Finset.card_le_univ (A ∪ A4)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
          Fintype.card_fin] at hu
      omega
    omega
  have hpart2 : (d + 6) * A.card ≤ 4 * L := by
    let inW : Fin L → Fin L → Prop := fun t x => (x - t).val < d + 6
    have hwin_le4 : ∀ t : Fin L, (A.filter (inW t)).card ≤ 4 := by
      intro t
      let Bt := A.filter (inW t)
      let Off := Bt.image (fun x => (x - t).val)
      have hOff_card : Off.card = Bt.card := by
        apply Finset.card_image_of_injOn
        intro a _ b _ hab
        exact sub_left_inj.mp (Fin.ext hab)
      have hpar_le2 : ∀ par : ℕ, (Off.filter (fun i => i % 2 = par)).card ≤ 2 := by
        intro par
        apply card_parity_avoid_window_le_two d hd_even hd_ge
        · intro a ha
          simp only [Off, Bt, Finset.mem_filter, Finset.mem_image] at ha
          obtain ⟨⟨x, hx, rfl⟩, _⟩ := ha
          exact hx.2
        · intro a ha b hb
          rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
        · intro a ha b hb hab ⟨hlo, hhi, hev⟩
          simp only [Off, Bt, Finset.mem_filter, Finset.mem_image] at ha hb
          obtain ⟨⟨x, hx, rfl⟩, _⟩ := ha
          obtain ⟨⟨y, hy, rfl⟩, _⟩ := hb
          have hxA := hx.1
          have hyA := hy.1
          have hy_eq : y = ⟨(x.val + ((y - t).val - (x - t).val)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            have h1 : y = x + (y - t - (x - t)) := by abel
            have h2 : (y - t - (x - t)).val = (y - t).val - (x - t).val := by
              rw [Fin.val_sub]
              have hlt1 := (y - t).isLt; have hlt2 := (x - t).isLt
              have : L - (x - t).val + (y - t).val = L + ((y - t).val - (x - t).val) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            apply Fin.ext
            have hadd := Fin.val_add x (y - t - (x - t))
            rw [← h1, h2] at hadd; exact hadd
          have hy_in : (⟨(x.val + ((y - t).val - (x - t).val)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) ∈ A := by
            rwa [← hy_eq]
          exact havoid x hxA ((y - t).val - (x - t).val) hlo hhi hev hy_in
      have hsplit : Off.card =
          (Off.filter (fun i => i % 2 = 0)).card + (Off.filter (fun i => i % 2 = 1)).card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Off) (p := fun i => i % 2 = 0)
        have h2 : Off.filter (fun i => ¬ i % 2 = 0) = Off.filter (fun i => i % 2 = 1) := by
          ext i; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩)
        rw [← h2]; exact h1.symm
      have h0 := hpar_le2 0
      have h1 := hpar_le2 1
      change Bt.card ≤ 4
      omega
    have hdouble : ∑ t : Fin L, (A.filter (inW t)).card =
        ∑ x ∈ A, ((Finset.univ : Finset (Fin L)).filter (fun t => inW t x)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    have hx_cnt : ∀ x ∈ A, ((Finset.univ : Finset (Fin L)).filter (fun t => inW t x)).card = d + 6 := by
      intro x _
      let g : ℕ → Fin L := fun i => x - ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩
      have heq : (Finset.univ : Finset (Fin L)).filter (fun t => inW t x) = (Finset.range (d + 6)).image g := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, g, inW]
        constructor
        · intro hlt
          refine ⟨(x - t).val, hlt, ?_⟩
          have hm : (⟨(x - t).val % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = x - t :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hm]; abel
        · rintro ⟨i, hi, rfl⟩
          have hs : x - (x - ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩) = ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by abel
          rw [hs]; simp only [Nat.mod_eq_of_lt (by omega : i < L)]; exact hi
      rw [heq, Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have h1 : (⟨a % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨b % L, Nat.mod_lt _ (NeZero.pos L)⟩ :=
          sub_right_inj.mp hab
        have h2 := congrArg Fin.val h1
        simp only [Nat.mod_eq_of_lt (by omega : a < L), Nat.mod_eq_of_lt (by omega : b < L)] at h2
        exact h2
    have hlhs : (d + 6) * A.card = ∑ t : Fin L, (A.filter (inW t)).card := by
      rw [hdouble, Finset.sum_congr rfl hx_cnt, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hlhs]
    calc ∑ t : Fin L, (A.filter (inW t)).card
        ≤ ∑ _t : Fin L, 4 := Finset.sum_le_sum (fun t _ => hwin_le4 t)
      _ = 4 * L := by simp [Nat.mul_comm]
  exact ⟨hpart1, hpart2⟩

/- ### Section 3: 2-Vertex Non-Crossing (3,3) and Crossing (k1+k2=6) `C_{L-2}` Lemmas -/

private lemma non_crossing_33_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v)
    (x y : Fin L) (hd_lo : 3 ≤ (y - x).val) (hd_hi : (y - x).val ≤ L - 3)
    (hu1 : G.Adj u (f x)) (hu2 : G.Adj u (f (x + 3)))
    (hv1 : G.Adj v (f y)) (hv2 : G.Adj v (f (y + 3))) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let d := (y - x).val
  let g : Fin L ↪ V := ⟨fun i => f (x + i), fun a b h => add_left_cancel (f.injective h)⟩
  have hg_mem : ∀ j, g j ∈ U := fun j => hmem _
  have hg_adj : ∀ j, G.Adj (g j) (g (j + 1)) := by
    intro j; show G.Adj (f (x + j)) (f (x + (j + 1))); rw [← add_assoc]; exact hadj _
  have hgu_out : ∀ j, g j ≠ u := fun j => hu_out (x + j)
  have hgv_out : ∀ j, g j ≠ v := fun j => hv_out (x + j)
  have hgu0 : G.Adj u (g ⟨0, by omega⟩) := by
    show G.Adj u (f (x + ⟨0, by omega⟩))
    rwa [show x + (⟨0, by omega⟩ : Fin L) = x by apply Fin.ext; simp]
  have hgu3 : G.Adj u (g ⟨3, by omega⟩) := by
    show G.Adj u (f (x + ⟨3, by omega⟩))
    have : x + (⟨3, by omega⟩ : Fin L) = x + 3 := by
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 3 < L)]
    rwa [this]
  have hgv0 : G.Adj v (g ⟨d, by omega⟩) := by
    show G.Adj v (f (x + ⟨d, by omega⟩))
    have : x + (⟨d, by omega⟩ : Fin L) = y := by
      have : (⟨d, by omega⟩ : Fin L) = y - x := Fin.ext rfl
      rw [this, add_sub_cancel]
    rwa [this]
  have hgv3 : G.Adj v (g ⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    show G.Adj v (f (x + ⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    have h1 : (⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = (y - x) + 3 := by
      apply Fin.ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < L), d]
    have h2 : x + ((y - x) + 3) = y + 3 := by abel
    rwa [h1, h2]
  let A1 := cycArc g 3 (d - 2)
  let A2 := cycArc g (d + 3) (L - d - 2)
  let vs := (u :: A1) ++ (v :: A2)
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, cycArc_length]; omega
  have hnodup : vs.Nodup := by
    rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
    refine ⟨⟨?_, cycArc_nodup g _ _ (by omega)⟩, ⟨?_, cycArc_nodup g _ _ (by omega)⟩, ?_⟩
    · intro h; simp only [A1, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgu_out _ heq
    · intro h; simp only [A2, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgv_out _ heq
    · intro a ha b hb hab; subst hab
      simp only [List.mem_cons, A1, A2, cycArc, List.mem_map, List.mem_range] at ha hb
      rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with heq | ⟨j, hj, heq⟩
      · exact huv heq
      · exact hgu_out _ heq
      · exact hgv_out _ heq
      · have hv_eq : (d + 3 + j) % L = (3 + i) % L := congrArg Fin.val (g.injective heq)
        rw [Nat.mod_eq_of_lt (by omega : 3 + i < L)] at hv_eq
        by_cases hlt : d + 3 + j < L
        · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
        · have hmod : (d + 3 + j) % L = d + 3 + j - L := by
            have h3 : d + 3 + j = L + (d + 3 + j - L) := by omega
            conv_lhs => rw [h3]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hv_eq; omega
  have hvs_mem : ∀ w ∈ vs, w ∈ U := by
    intro w hw
    simp only [vs, List.mem_append, List.mem_cons, A1, A2, cycArc, List.mem_map] at hw
    rcases hw with (rfl | ⟨_, _, rfl⟩) | (rfl | ⟨_, _, rfl⟩)
    · exact huU
    · exact hg_mem _
    · exact hvU
    · exact hg_mem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this; omega
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this; omega
  have hA1_head : A1.head hA1_ne = g ⟨3, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A1, cycArc_getElem, Nat.add_zero]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA1_last : A1.getLast hA1_ne = g ⟨d, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A1, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show 3 + (d - 2 - 1) = d by omega, Nat.mod_eq_of_lt (by omega : d < L)]
  have hA2_head : A2.head hA2_ne = g ⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A2, cycArc_getElem, Nat.add_zero]
  have hA2_last : A2.getLast hA2_ne = g ⟨0, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A2, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show d + 3 + (L - d - 2 - 1) = L by omega, Nat.mod_self]
  have hch1 : (u :: A1).IsChain G.Adj := by
    change ([u] ++ A1).IsChain G.Adj
    apply isChain_append [u] A1 (List.isChain_singleton u) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _; simp only [List.getLast_singleton, hA1_head]; exact hgu3
  have hch2 : (v :: A2).IsChain G.Adj := by
    change ([v] ++ A2).IsChain G.Adj
    apply isChain_append [v] A2 (List.isChain_singleton v) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _; simp only [List.getLast_singleton, hA2_head]; exact hgv3
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (u :: A1) (v :: A2) hch1 hch2
    intro _ _; simp only [List.getLast_cons hA1_ne, List.head_cons, hA1_last]; exact hgv0.symm
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne1 : u :: A1 ≠ [] := List.cons_ne_nil u A1
    have hne2 : v :: A2 ≠ [] := List.cons_ne_nil v A2
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1]
    simp only [List.getLast_cons hA2_ne, List.head_cons, hA2_last]
    exact hgu0.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma crossing_6_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v)
    (k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hk_sum : k1 + k2 = 6)
    (y1 y2 : Fin L) (hd_lo : k1 ≤ (y2 - y1).val) (hd_hi : (y2 - y1).val ≤ L - k2)
    (hv1 : G.Adj v (f y1)) (hu1 : G.Adj u (f ⟨(y1.val + k1) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    (hv2 : G.Adj v (f y2)) (hu2 : G.Adj u (f ⟨(y2.val + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let d := (y2 - y1).val
  let g : Fin L ↪ V := ⟨fun i => f (y1 + i), fun a b h => add_left_cancel (f.injective h)⟩
  have hg_mem : ∀ j, g j ∈ U := fun j => hmem _
  have hg_adj : ∀ j, G.Adj (g j) (g (j + 1)) := by
    intro j; show G.Adj (f (y1 + j)) (f (y1 + (j + 1))); rw [← add_assoc]; exact hadj _
  have hgu_out : ∀ j, g j ≠ u := fun j => hu_out (y1 + j)
  have hgv_out : ∀ j, g j ≠ v := fun j => hv_out (y1 + j)
  have hgv0 : G.Adj v (g ⟨0, by omega⟩) := by
    show G.Adj v (f (y1 + ⟨0, by omega⟩))
    rwa [show y1 + (⟨0, by omega⟩ : Fin L) = y1 by apply Fin.ext; simp]
  have hgu1 : G.Adj u (g ⟨k1, by omega⟩) := by
    show G.Adj u (f (y1 + ⟨k1, by omega⟩))
    have : y1 + (⟨k1, by omega⟩ : Fin L) = ⟨(y1.val + k1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      apply Fin.ext; simp [Fin.val_add]
    rwa [this]
  have hgv2 : G.Adj v (g ⟨d, by omega⟩) := by
    show G.Adj v (f (y1 + ⟨d, by omega⟩))
    have : y1 + (⟨d, by omega⟩ : Fin L) = y2 := by
      have : (⟨d, by omega⟩ : Fin L) = y2 - y1 := Fin.ext rfl; rw [this, add_sub_cancel]
    rwa [this]
  have hgu2 : G.Adj u (g ⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    show G.Adj u (f (y1 + ⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    have h1 : y1 + (⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) =
        ⟨(y2.val + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      have hy2 : y2 = y1 + ⟨d, by omega⟩ := by
        have : (⟨d, by omega⟩ : Fin L) = y2 - y1 := Fin.ext rfl; rw [this, add_sub_cancel]
      have hy2v : y2.val = (y1.val + d) % L := by
        have := Fin.val_add y1 ⟨d, by omega⟩; rwa [← hy2] at this
      apply Fin.ext
      simp only [Fin.val_add, hy2v, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rwa [h1]
  let A1 := cycArc g (d + k2) (L - d - k2 + 1)
  let A2 := (cycArc g k1 (d - k1 + 1)).reverse
  let vs := (u :: A1) ++ (v :: A2)
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, cycArc_length]; omega
  have hnodup : vs.Nodup := by
    rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
    refine ⟨⟨?_, cycArc_nodup g _ _ (by omega)⟩,
            ⟨?_, List.nodup_reverse.mpr (cycArc_nodup g _ _ (by omega))⟩, ?_⟩
    · intro h; simp only [A1, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgu_out _ heq
    · intro h; simp only [A2, List.mem_reverse, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgv_out _ heq
    · intro a ha b hb hab; subst hab
      simp only [List.mem_cons, A1, A2, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at ha hb
      rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with heq | ⟨j, hj, heq⟩
      · exact huv heq
      · exact hgu_out _ heq
      · exact hgv_out _ heq
      · have hv_eq : (k1 + j) % L = (d + k2 + i) % L := congrArg Fin.val (g.injective heq)
        rw [Nat.mod_eq_of_lt (by omega : k1 + j < L)] at hv_eq
        by_cases hlt : d + k2 + i < L
        · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
        · have hmod : (d + k2 + i) % L = 0 := by
            have : d + k2 + i = L := by omega
            rw [this, Nat.mod_self]
          rw [hmod] at hv_eq; omega
  have hvs_mem : ∀ w ∈ vs, w ∈ U := by
    intro w hw
    simp only [vs, List.mem_append, List.mem_cons, A1, A2, List.mem_reverse, cycArc, List.mem_map] at hw
    rcases hw with (rfl | ⟨_, _, rfl⟩) | (rfl | ⟨_, _, rfl⟩)
    · exact huU
    · exact hg_mem _
    · exact hvU
    · exact hg_mem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this
  have hA1_head : A1.head hA1_ne = g ⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A1, cycArc_getElem, Nat.add_zero]
  have hA1_last : A1.getLast hA1_ne = g ⟨0, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A1, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show d + k2 + (L - d - k2 + 1 - 1) = L by omega, Nat.mod_self]
  have hA2_head : A2.head hA2_ne = g ⟨d, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A2, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show k1 + (d - k1 + 1 - 1 - 0) = d by omega, Nat.mod_eq_of_lt (by omega : d < L)]
  have hA2_last : A2.getLast hA2_ne = g ⟨k1, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A2, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show d - k1 + 1 - 1 - (d - k1 + 1 - 1) = 0 by omega, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega : k1 < L)]
  have hch1 : (u :: A1).IsChain G.Adj := by
    change ([u] ++ A1).IsChain G.Adj
    apply isChain_append [u] A1 (List.isChain_singleton u) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _; simp only [List.getLast_singleton, hA1_head]; exact hgu2
  have hch2 : (v :: A2).IsChain G.Adj := by
    change ([v] ++ A2).IsChain G.Adj
    apply isChain_append [v] A2 (List.isChain_singleton v)
      (isChain_reverse_symm (cycArc_chain (by omega) g hg_adj _ _))
    intro _ _; simp only [List.getLast_singleton, hA2_head]; exact hgv2
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (u :: A1) (v :: A2) hch1 hch2
    intro _ _; simp only [List.getLast_cons hA1_ne, List.head_cons, hA1_last]; exact hgv0.symm
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne1 : u :: A1 ≠ [] := List.cons_ne_nil u A1
    have hne2 : v :: A2 ≠ [] := List.cons_ne_nil v A2
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1]
    simp only [List.getLast_cons hA2_ne, List.head_cons, hA2_last]
    exact hgu1.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

/- ### Section 4: Zero-Exhaustion Theorem C1 on `ZMod L` (`8 * min(|A|, |B|) <= 3 * L + 25`) -/

/-- Zero-exhaustion start-block charging on `ZMod L`: if `A' ⊆ ZMod L` (`L >= 13`) avoids `+3` and `+4`,
then for any `q1 ∈ {1, 2}, q2 ∈ {2, 3}` (`q1 ≠ q2`), `5 * |A'| <= 3 * |A' ∪ (A' + q1) ∪ (A' + q2)|`. -/
private lemma start_block_charging_zmod_strong {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A' : Finset (ZMod L))
    (hno3 : ∀ x ∈ A', x + 3 ∉ A') (hno4 : ∀ x ∈ A', x + 4 ∉ A')
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A'.card + (if q2 = 3 ∧ A'.Nonempty then 1 else 0) ≤
      3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := by
  let S := A'.filter (fun x => x - 1 ∉ A' ∧ x - 2 ∉ A')
  let blk : ZMod L → Finset (ZMod L) := fun s => A'.filter (fun x => x = s ∨ x = s + 1 ∨ x = s + 2)
  let Qblk : ZMod L → Finset (ZMod L) := fun s => blk s ∪ (blk s).image (· + q1) ∪ (blk s).image (· + q2)
  have hcover : A' ⊆ S.biUnion blk := by
    intro x hx
    rw [Finset.mem_biUnion]
    by_cases h2 : x - 2 ∈ A'
    · refine ⟨x - 2, ?_, ?_⟩
      · simp only [S, Finset.mem_filter]
        refine ⟨h2, fun h3 => hno3 (x - 2 - 1) h3 (by convert hx using 1; ring),
                    fun h4 => hno4 (x - 2 - 2) h4 (by convert hx using 1; ring)⟩
      · exact Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inr (by ring))⟩
    · by_cases h1 : x - 1 ∈ A'
      · refine ⟨x - 1, ?_, ?_⟩
        · simp only [S, Finset.mem_filter]
          refine ⟨h1, fun h11 => h2 (by convert h11 using 1; ring),
                      fun h12 => hno3 (x - 1 - 2) h12 (by convert hx using 1; ring)⟩
        · exact Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inl (by ring))⟩
      · refine ⟨x, Finset.mem_filter.mpr ⟨hx, h1, h2⟩, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
  have hQdisj : (S : Set (ZMod L)).PairwiseDisjoint Qblk := by
    intro s1 hs1 s2 hs2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hmem_Q : ∀ s ∈ S, z ∈ Qblk s → ∃ a ∈ blk s, ∃ q : ZMod L, (q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) ∧ z = a + q := by
      intro s _ hz
      simp only [Qblk, Finset.mem_union, Finset.mem_image] at hz
      rcases hz with (h0 | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
      · exact ⟨z, h0, 0, Or.inl rfl, (add_zero z).symm⟩
      · exact ⟨a, ha, q1, by rcases hq1 with rfl | rfl <;> simp, rfl⟩
      · exact ⟨a, ha, q2, by rcases hq2 with rfl | rfl <;> simp, rfl⟩
    obtain ⟨a1, ha1, r1, hr1, hz_eq1⟩ := hmem_Q s1 hs1 hz1
    obtain ⟨a2, ha2, r2, hr2, hz_eq2⟩ := hmem_Q s2 hs2 hz2
    have hno_close : ∀ (s u : ZMod L), s ∈ S → u ∈ S → s ≠ u →
        ∀ x ∈ blk s, ∀ y ∈ blk u, y ≠ x ∧ y ≠ x + 1 ∧ y ≠ x + 2 ∧ y ≠ x + 3 := by
      intro s u hs hu hsu x hx y hy
      have hxA := (Finset.mem_filter.mp hx).1; have hyA := (Finset.mem_filter.mp hy).1
      have hxo := (Finset.mem_filter.mp hx).2; have hyo := (Finset.mem_filter.mp hy).2
      have hsA := (Finset.mem_filter.mp hs).1; have huA := (Finset.mem_filter.mp hu).1
      have hsno := (Finset.mem_filter.mp hs).2; have huno := (Finset.mem_filter.mp hu).2
      have h3 : y ≠ x + 3 := fun h => hno3 x hxA (h ▸ hyA)
      have hdiff_cases : ∀ (d : ZMod L), (d = 0 ∨ d = 1 ∨ d = 2) → y = x + d → False := by
        intro d hd hyx
        have hus : u - s = 0 ∨ u - s = 1 ∨ u - s = 2 ∨ u - s = 3 ∨ u - s = 4 ∨
                   s - u = 1 ∨ s - u = 2 := by
          rcases hxo with rfl | rfl | rfl <;> rcases hyo with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
          all_goals
            first
            | (left; linear_combination hyx)
            | (right; left; linear_combination hyx)
            | (right; right; left; linear_combination hyx)
            | (right; right; right; left; linear_combination hyx)
            | (right; right; right; right; left; linear_combination hyx)
            | (right; right; right; right; right; left; linear_combination -hyx)
            | (right; right; right; right; right; right; linear_combination -hyx)
        rcases hus with h | h | h | h | h | h | h
        · exact hsu (sub_eq_zero.mp h).symm
        · exact huno.1 (by convert hsA using 1; linear_combination h)
        · exact huno.2 (by convert hsA using 1; linear_combination h)
        · exact hno3 s hsA (by convert huA using 1; linear_combination -h)
        · exact hno4 s hsA (by convert huA using 1; linear_combination -h)
        · exact hsno.1 (by convert huA using 1; linear_combination h)
        · exact hsno.2 (by convert huA using 1; linear_combination h)
      exact ⟨fun h => hdiff_cases 0 (Or.inl rfl) (by simpa using h),
             hdiff_cases 1 (Or.inr (Or.inl rfl)),
             hdiff_cases 2 (Or.inr (Or.inr rfl)), h3⟩
    have h12 := hno_close s1 s2 hs1 hs2 hne a1 ha1 a2 ha2
    have h21 := hno_close s2 s1 hs2 hs1 hne.symm a2 ha2 a1 ha1
    have heq : a1 + r1 = a2 + r2 := hz_eq1.symm.trans hz_eq2
    rcases hr1 with rfl | rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact h12.1 (by linear_combination -heq)
      | exact h12.2.1 (by linear_combination -heq)
      | exact h12.2.2.1 (by linear_combination -heq)
      | exact h12.2.2.2 (by linear_combination -heq)
      | exact h21.2.1 (by linear_combination heq)
      | exact h21.2.2.1 (by linear_combination heq)
      | exact h21.2.2.2 (by linear_combination heq)
  have hlocal : ∀ s ∈ S, 5 * (blk s).card + (if q2 = 3 then 1 else 0) ≤ 3 * (Qblk s).card := by
    intro s hs
    have hsA : s ∈ A' := (Finset.mem_filter.mp hs).1
    have hs_in : s ∈ blk s := Finset.mem_filter.mpr ⟨hsA, Or.inl rfl⟩
    have hinj6 : Set.InjOn (fun i : ℕ => s + (i : ZMod L)) ((Finset.range 6) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have h0 : (a : ZMod L) = (b : ZMod L) := add_left_cancel hab
      have hv := congrArg ZMod.val h0
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hcard_from : ∀ T : Finset ℕ, (∀ i ∈ T, i < 6) → (∀ i ∈ T, s + (i : ZMod L) ∈ Qblk s) →
        T.card ≤ (Qblk s).card := by
      intro T hT6 hTQ
      exact Finset.card_le_card_of_injOn _ (fun i hi => hTQ i hi)
        (hinj6.mono (fun i hi => Finset.mem_range.mpr (hT6 i hi)))
    have hmem_add : ∀ x ∈ blk s, x ∈ Qblk s ∧ x + q1 ∈ Qblk s ∧ x + q2 ∈ Qblk s := by
      intro x hx
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx),
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)),
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
    have hne23 : (2 : ZMod L) ≠ 3 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega),
          show (3 : ZMod L).val = 3 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)] at hv
      omega
    by_cases h1 : s + 1 ∈ A' <;> by_cases h2 : s + 2 ∈ A'
    · have hblk_le : (blk s).card ≤ 3 := by
        have hsub : blk s ⊆ {s, s + 1, s + 2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]; exact (Finset.mem_filter.mp hx).2
        calc (blk s).card ≤ ({s, s + 1, s + 2} : Finset (ZMod L)).card := Finset.card_le_card hsub
          _ ≤ 3 := by
            have := Finset.card_insert_le s {s + 1, s + 2}
            have := Finset.card_le_two (a := s + 1) (b := s + 2); omega
      have hs1 : s + 1 ∈ blk s := Finset.mem_filter.mpr ⟨h1, Or.inr (Or.inl rfl)⟩
      have hs2 : s + 2 ∈ blk s := Finset.mem_filter.mpr ⟨h2, Or.inr (Or.inr rfl)⟩
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ5 : 5 ≤ (Qblk s).card := by simpa using hT
        rw [if_neg hne23]; omega
      · have hT := hcard_from {0, 1, 2, 3, 4, 5} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add s hs_in).2.2 using 1; norm_num
          · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ6 : 6 ≤ (Qblk s).card := by simpa using hT
        rw [if_pos rfl]; omega
      · exact absurd rfl hq12
      · have hT := hcard_from {0, 1, 2, 3, 4, 5} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add s hs_in).2.2 using 1; norm_num
          · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ6 : 6 ≤ (Qblk s).card := by simpa using hT
        rw [if_pos rfl]; omega
    · have hblk_le : (blk s).card ≤ 2 := by
        have hsub : blk s ⊆ {s, s + 1} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (Finset.mem_filter.mp hx).1 h2
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hs1 : s + 1 ∈ blk s := Finset.mem_filter.mpr ⟨h1, Or.inr (Or.inl rfl)⟩
      have hQ4 : 4 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
        · have hT := hcard_from {0, 1, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
      split_ifs <;> omega
    · have hblk_le : (blk s).card ≤ 2 := by
        have hsub : blk s ⊆ {s, s + 2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Finset.mem_filter.mp hx).1 h1
          · exact Or.inr rfl
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hs2 : s + 2 ∈ blk s := Finset.mem_filter.mpr ⟨h2, Or.inr (Or.inr rfl)⟩
      have hQ4 : 4 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring)
          simpa using hT
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring)
          simpa using hT
      split_ifs <;> omega
    · have hblk_le : (blk s).card ≤ 1 := by
        have hsub : blk s ⊆ {s} := by
          intro x hx; simp only [Finset.mem_singleton]
          rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
          · rfl
          · exact absurd (Finset.mem_filter.mp hx).1 h1
          · exact absurd (Finset.mem_filter.mp hx).1 h2
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hQ3 : 3 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
        · have hT := hcard_from {0, 1, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
      split_ifs <;> omega
  have hQsub : S.biUnion Qblk ⊆ A' ∪ A'.image (· + q1) ∪ A'.image (· + q2) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨s, _, hzs⟩ := hz
    simp only [Qblk, Finset.mem_union, Finset.mem_image] at hzs ⊢
    rcases hzs with (h0 | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.mp h0).1)
    · exact Or.inl (Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩)
    · exact Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩
  have hbonus : (if q2 = 3 ∧ A'.Nonempty then 1 else 0) ≤ ∑ _s ∈ S, (if q2 = 3 then 1 else 0) := by
    split_ifs with h1 h2
    · obtain ⟨x, hx⟩ := h1.2
      obtain ⟨s, hs, _⟩ := Finset.mem_biUnion.mp (hcover hx)
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨s, hs⟩
      simpa using hpos
    · exact absurd h1.1 h2
    · simp
    · simp
  calc 5 * A'.card + (if q2 = 3 ∧ A'.Nonempty then 1 else 0)
      ≤ 5 * (S.biUnion blk).card + ∑ _s ∈ S, (if q2 = 3 then 1 else 0) :=
        Nat.add_le_add (Nat.mul_le_mul_left 5 (Finset.card_le_card hcover)) hbonus
    _ ≤ 5 * (∑ s ∈ S, (blk s).card) + ∑ _s ∈ S, (if q2 = 3 then 1 else 0) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 5 Finset.card_biUnion_le) _
    _ = ∑ s ∈ S, (5 * (blk s).card + (if q2 = 3 then 1 else 0)) := by
        rw [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ∑ s ∈ S, 3 * (Qblk s).card := Finset.sum_le_sum hlocal
    _ = 3 * ∑ s ∈ S, (Qblk s).card := (Finset.mul_sum _ _ _).symm
    _ = 3 * (S.biUnion Qblk).card := by rw [Finset.card_biUnion hQdisj]
    _ ≤ 3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := Nat.mul_le_mul_left 3 (Finset.card_le_card hQsub)

private def inList6 (b0 b3 b4 b7 b8 b10 : Bool) : List ℕ :=
  (if b0 then [0] else []) ++ [2] ++ (if b3 then [3] else []) ++ (if b4 then [4] else []) ++
  [5] ++ (if b7 then [7] else []) ++ (if b8 then [8] else []) ++ (if b10 then [10] else [])

private def ok6 (b0 b3 b4 b7 b8 b10 : Bool) : Bool :=
  let L := inList6 b0 b3 b4 b7 b8 b10
  L.all (fun i =>
    !(L.contains (i + 4)) &&
    (!(L.contains (i + 3)) || i == 2 || i == 4 || i == 5))

private def qCnt6 (b0 b3 b4 b7 b8 b10 : Bool) (q1 q2 : ℕ) : ℕ :=
  let L := inList6 b0 b3 b4 b7 b8 b10
  ((List.range 14).filter (fun j =>
    L.contains j || (q1 ≤ j && L.contains (j - q1)) || (q2 ≤ j && L.contains (j - q2)))).length

private lemma inList6_nodup (b0 b3 b4 b7 b8 b10 : Bool) :
    (inList6 b0 b3 b4 b7 b8 b10).Nodup := by
  cases b0 <;> cases b3 <;> cases b4 <;> cases b7 <;> cases b8 <;> cases b10 <;> decide

private lemma mem_inList6_imp (b0 b3 b4 b7 b8 b10 : Bool) (i : ℕ)
    (h : i ∈ inList6 b0 b3 b4 b7 b8 b10) :
    (b0 = true ∧ i = 0) ∨ i = 2 ∨ (b3 = true ∧ i = 3) ∨ (b4 = true ∧ i = 4) ∨
    i = 5 ∨ (b7 = true ∧ i = 7) ∨ (b8 = true ∧ i = 8) ∨ (b10 = true ∧ i = 10) := by
  revert h
  cases b0 <;> cases b3 <;> cases b4 <;> cases b7 <;> cases b8 <;> cases b10 <;>
    simp [inList6]

private lemma qCnt6_eq_card (b0 b3 b4 b7 b8 b10 : Bool) (Iin : Finset ℕ) (n1 n2 : ℕ)
    (hmem : ∀ i, i ∈ inList6 b0 b3 b4 b7 b8 b10 ↔ i ∈ Iin) :
    qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 =
      ((Finset.range 14).filter (fun j =>
        j ∈ Iin ∨ (n1 ≤ j ∧ j - n1 ∈ Iin) ∨ (n2 ≤ j ∧ j - n2 ∈ Iin))).card := by
  dsimp only [qCnt6]
  let L6 := inList6 b0 b3 b4 b7 b8 b10
  let pred : ℕ → Bool := fun j =>
    L6.contains j || (n1 ≤ j && L6.contains (j - n1)) || (n2 ≤ j && L6.contains (j - n2))
  have hnd : ((List.range 14).filter pred).Nodup := List.Nodup.filter pred List.nodup_range
  change ((List.range 14).filter pred).length = _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext j
  simp only [pred, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem]
  change (j < 14 ∧ ((j ∈ L6 ∨ n1 ≤ j ∧ j - n1 ∈ L6) ∨ n2 ≤ j ∧ j - n2 ∈ L6)) ↔ _
  simp only [L6, hmem]; tauto

private lemma fin6_charging_check :
    ∀ b0 b3 b4 b7 b8 b10 : Bool,
      ok6 b0 b3 b4 b7 b8 b10 = true →
      5 * (inList6 b0 b3 b4 b7 b8 b10).length ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 1 2 + 2 ∧
      5 * (inList6 b0 b3 b4 b7 b8 b10).length + 1 ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 1 3 ∧
      5 * (inList6 b0 b3 b4 b7 b8 b10).length + 1 ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 2 3 := by decide

/-- Full Component Charging Lemma (`THEOREM_C_ALPHA_CROSSING_PROOF.md` Step 3):
for any nonempty dist-4-free `A ⊆ ZMod L` (`L >= 13`) whose `H3(A)` is either empty or contained in
`{y0, y0 + 2, y0 + 3}` for some `y0 ∈ H3(A)`:
- `5 * |A| <= 3 * |A + {0, 1, 2}| + 2`
- `5 * |A| + 1 <= 3 * |A + {0, 1, 3}|` and `5 * |A| + 1 <= 3 * |A + {0, 2, 3}|`. -/
private lemma full_component_charging_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A : Finset (ZMod L)) (hAne : A.Nonempty)
    (hno4 : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ y0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = y0 ∨ x = y0 + 2 ∨ x = y0 + 3)
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A.card + (if q2 = 3 then 1 else 0) ≤
      3 * (A ∪ A.image (· + q1) ∪ A.image (· + q2)).card + (if q2 = 2 then 2 else 0) := by
  rcases hH3 with hemp | ⟨y0, hy0, hH3_sub⟩
  · have hno3 : ∀ x ∈ A, x + 3 ∉ A := fun x hx hx3 => by
      have hmem : x ∈ A.filter (fun z => z + 3 ∈ A) := Finset.mem_filter.mpr ⟨hx, hx3⟩
      rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty x)
    have h1 := start_block_charging_zmod_strong hL A hno3 hno4 q1 q2 hq1 hq2 hq12
    simp only [hAne, and_true] at h1
    split_ifs at h1 ⊢ <;> omega
  · have hy0A : y0 ∈ A := (Finset.mem_filter.mp hy0).1
    have hy3A : y0 + 3 ∈ A := (Finset.mem_filter.mp hy0).2
    let loI : ℕ := if y0 - 2 ∈ A then 0 else 2
    let hiI : ℕ := if y0 + 6 ∈ A then (if y0 + 8 ∈ A then 10 else 8) else (if y0 + 5 ∈ A then 7 else 5)
    let pos : ℕ → ZMod L := fun i => y0 - 2 + (i : ZMod L)
    have hspan_lt : hiI + 4 - loI ≤ L := by
      by_cases h13 : 14 ≤ L
      · dsimp only [loI, hiI]; split_ifs <;> omega
      · have hL13 : L = 13 := by omega
        by_contra hbig
        have hlo0 : loI = 0 := by dsimp only [loI, hiI] at hbig ⊢; split_ifs at hbig ⊢ <;> omega
        have hhi10 : hiI = 10 := by dsimp only [loI, hiI] at hbig ⊢; split_ifs at hbig ⊢ <;> omega
        have hm2 : y0 - 2 ∈ A := by
          by_contra h; dsimp only [loI] at hlo0; rw [if_neg h] at hlo0; omega
        have hp8 : y0 + 8 ∈ A := by
          by_contra h; dsimp only [hiI] at hhi10; split_ifs at hhi10 <;> omega
        have h8_3 : (y0 + 8) + 3 = y0 - 2 := by
          have h13z : (13 : ZMod L) = 0 := by
            have h1 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
            have h2 : ((13 : ℕ) : ZMod L) = ((L : ℕ) : ZMod L) := congrArg (Nat.cast : ℕ → ZMod L) hL13.symm
            simpa using h2.trans h1
          linear_combination h13z
        have h8H3 : y0 + 8 ∈ A.filter (fun x => x + 3 ∈ A) := Finset.mem_filter.mpr ⟨hp8, h8_3 ▸ hm2⟩
        rcases hH3_sub _ h8H3 with h | h | h
        · have h80 : (8 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h80
          rw [show (8 : ZMod L).val = 8 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 8) (by omega),
              ZMod.val_zero] at hv; omega
        · have h60 : (6 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h60
          rw [show (6 : ZMod L).val = 6 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 6) (by omega),
              ZMod.val_zero] at hv; omega
        · have h50 : (5 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h50
          rw [show (5 : ZMod L).val = 5 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 5) (by omega),
              ZMod.val_zero] at hv; omega
    have hpos_inj : Set.InjOn pos ((Finset.Icc loI (hiI + 3)) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have h0 : (a : ZMod L) = (b : ZMod L) := add_left_cancel hab
      rcases le_total a b with hle | hle
      · have hd : ((b - a : ℕ) : ZMod L) = 0 := by
          rw [Nat.cast_sub hle]; linear_combination -h0
        have hv := congrArg ZMod.val hd
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      · have hd : ((a - b : ℕ) : ZMod L) = 0 := by
          rw [Nat.cast_sub hle]; linear_combination h0
        have hv := congrArg ZMod.val hd
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    let W_in : Finset (ZMod L) := (Finset.Icc loI hiI).image pos
    let A_in : Finset (ZMod L) := A ∩ W_in
    let A_out : Finset (ZMod L) := A \ A_in
    have hdisj_io : Disjoint A_in A_out := disjoint_sdiff_self_right
    have hunion_io : A_in ∪ A_out = A := Finset.union_sdiff_of_subset Finset.inter_subset_left
    have hne_z : ∀ c : ℕ, 1 ≤ c → c < L → (c : ZMod L) ≠ 0 := by
      intro c hc1 hcl h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hcl, ZMod.val_zero] at hv; omega
    have hnot_h3 : ∀ z : ZMod L, z ≠ y0 → z ≠ y0 + 2 → z ≠ y0 + 3 → z + 3 ∈ A → z ∉ A := by
      intro z h0 h2 h3 hz3 hz
      rcases hH3_sub z (Finset.mem_filter.mpr ⟨hz, hz3⟩) with rfl | rfl | rfl
      · exact h0 rfl
      · exact h2 rfl
      · exact h3 rfl
    have hgap_left : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → pos loI - (k : ZMod L) ∉ A := by
      intro k hk1 hk3
      dsimp only [loI, pos]
      split_ifs with hm2
      · have hsimp : y0 - 2 + ((0 : ℕ) : ZMod L) - (k : ZMod L) = y0 - ((k + 2 : ℕ) : ZMod L) := by push_cast; ring
        rw [hsimp]
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · refine hnot_h3 _ (fun h => hne_z 3 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 6 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hy0A using 1; norm_num
        · intro h4; exact hno4 (y0 - 4) (by convert h4 using 1; norm_num) (by convert hy0A using 1; ring)
        · refine hnot_h3 _ (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 7 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 8 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hm2 using 1; norm_num; ring
      · have hsimp : y0 - 2 + ((2 : ℕ) : ZMod L) - (k : ZMod L) = y0 - (k : ZMod L) := by push_cast; ring
        rw [hsimp]
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · intro h1; exact hno4 (y0 - 1) (by simpa using h1) (by convert hy3A using 1; ring)
        · simpa using hm2
        · refine hnot_h3 _ (fun h => hne_z 3 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 6 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hy0A using 1; norm_num
    have hgap_right : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → pos hiI + (k : ZMod L) ∉ A := by
      intro k hk1 hk3
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      dsimp only [hiI, pos]
      split_ifs with h6 h8 h5
      · rcases hk_cases with rfl | rfl | rfl
        · intro h9; exact hnot_h3 (y0 + 6)
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 4 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h9 using 1; norm_num; ring) h6
        · intro h10; exact hno4 (y0 + 6) h6 (by convert h10 using 1; norm_num; ring)
        · intro h11; exact hnot_h3 (y0 + 8)
            (fun h => hne_z 8 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 5 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h11 using 1; norm_num; ring) h8
      · rcases hk_cases with rfl | rfl | rfl
        · intro h7; exact hno4 (y0 + 3) hy3A (by convert h7 using 1; norm_num; ring)
        · intro h8'; exact h8 (by convert h8' using 1; norm_num; ring)
        · intro h9; exact hnot_h3 (y0 + 6)
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 4 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h9 using 1; norm_num; ring) h6
      · rcases hk_cases with rfl | rfl | rfl
        · intro h6'; exact h6 (by convert h6' using 1; norm_num; ring)
        · intro h7; exact hno4 (y0 + 3) hy3A (by convert h7 using 1; norm_num; ring)
        · intro h8'; exact hnot_h3 (y0 + 5)
            (fun h => hne_z 5 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 2 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h8' using 1; norm_num; ring) h5
      · rcases hk_cases with rfl | rfl | rfl
        · intro h4; exact hno4 y0 hy0A (by convert h4 using 1; norm_num; ring)
        · intro h5'; exact h5 (by convert h5' using 1; norm_num; ring)
        · intro h6'; exact h6 (by convert h6' using 1; norm_num; ring)
    have hAout_no3 : ∀ x ∈ A_out, x + 3 ∉ A_out := by
      intro x hx hx3
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hx3A : x + 3 ∈ A := (Finset.mem_sdiff.mp hx3).1
      have hxnot : x ∉ A_in := (Finset.mem_sdiff.mp hx).2
      have hW_mem : ∀ i : ℕ, loI ≤ i → i ≤ hiI → pos i ∈ W_in := fun i h1 h2 =>
        Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
      have hlo_le2 : loI ≤ 2 := by dsimp only [loI]; split_ifs <;> omega
      have h5_le_hi : 5 ≤ hiI := by dsimp only [hiI]; split_ifs <;> omega
      rcases hH3_sub x (Finset.mem_filter.mpr ⟨hxA, hx3A⟩) with rfl | rfl | rfl
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 2 hlo_le2 (by omega) using 1; dsimp only [pos]; norm_num⟩)
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 4 (by omega) (by omega) using 1; dsimp only [pos]; norm_num; ring⟩)
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 5 (by omega) h5_le_hi using 1; dsimp only [pos]; norm_num; ring⟩)
    have hAout_no4 : ∀ x ∈ A_out, x + 4 ∉ A_out := fun x hx hx4 =>
      hno4 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx4).1
    let Qop : Finset (ZMod L) → Finset (ZMod L) := fun X => X ∪ X.image (· + q1) ∪ X.image (· + q2)
    have hQdisj_io : Disjoint (Qop A_in) (Qop A_out) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hmemQ : ∀ X : Finset (ZMod L), z ∈ Qop X → ∃ x ∈ X, ∃ r : ℕ, r ≤ 3 ∧ z = x + (r : ZMod L) := by
        intro X hz
        simp only [Qop, Finset.mem_union, Finset.mem_image] at hz
        rcases hz with (h0 | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
        · exact ⟨z, h0, 0, by omega, by simp⟩
        · rcases hq1 with rfl | rfl
          · exact ⟨x, hx, 1, by omega, by norm_num⟩
          · exact ⟨x, hx, 2, by omega, by norm_num⟩
        · rcases hq2 with rfl | rfl
          · exact ⟨x, hx, 2, by omega, by norm_num⟩
          · exact ⟨x, hx, 3, by omega, by norm_num⟩
      obtain ⟨x1, hx1, r1, hr1, hz_eq1⟩ := hmemQ A_in hz1
      obtain ⟨x2, hx2, r2, hr2, hz_eq2⟩ := hmemQ A_out hz2
      have hx2A : x2 ∈ A := (Finset.mem_sdiff.mp hx2).1
      have hx2not : x2 ∉ W_in := fun hw => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mpr ⟨hx2A, hw⟩)
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx1).2
      simp only [Finset.mem_Icc] at hi1
      have hx2_eq : x2 = pos i1 + (r1 : ZMod L) - (r2 : ZMod L) := by linear_combination hz_eq1 - hz_eq2
      by_cases hge : r2 ≤ i1 + r1
      · let j := i1 + r1 - r2
        have hx2_pos : x2 = pos j := by
          rw [hx2_eq]; dsimp only [pos, j]
          rw [Nat.cast_sub hge, Nat.cast_add]; ring
        by_cases hj_lo : j < loI
        · have hk1 : 1 ≤ loI - j := by omega
          have hk3 : loI - j ≤ 3 := by omega
          have hcast : ((loI - j : ℕ) : ZMod L) = (loI : ZMod L) - (j : ZMod L) := Nat.cast_sub (by omega)
          have heq : x2 = pos loI - ((loI - j : ℕ) : ZMod L) := by
            rw [hx2_pos, hcast]; dsimp only [pos]; ring
          exact hgap_left (loI - j) hk1 hk3 (heq ▸ hx2A)
        · by_cases hj_hi : j ≤ hiI
          · exact hx2not (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩, hx2_pos.symm⟩)
          · have hk1 : 1 ≤ j - hiI := by omega
            have hk3 : j - hiI ≤ 3 := by omega
            have hcast : ((j - hiI : ℕ) : ZMod L) = (j : ZMod L) - (hiI : ZMod L) := Nat.cast_sub (by omega)
            have heq : x2 = pos hiI + ((j - hiI : ℕ) : ZMod L) := by
              rw [hx2_pos, hcast]; dsimp only [pos]; ring
            exact hgap_right (j - hiI) hk1 hk3 (heq ▸ hx2A)
      · have hk1 : 1 ≤ loI + r2 - (i1 + r1) := by omega
        have hk3 : loI + r2 - (i1 + r1) ≤ 3 := by omega
        have hcast : ((loI + r2 - (i1 + r1) : ℕ) : ZMod L) = (loI : ZMod L) + (r2 : ZMod L) - ((i1 : ZMod L) + (r1 : ZMod L)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
        have heq : x2 = pos loI - ((loI + r2 - (i1 + r1) : ℕ) : ZMod L) := by
          rw [hx2_eq, hcast]; dsimp only [pos]; ring
        exact hgap_left (loI + r2 - (i1 + r1)) hk1 hk3 (heq ▸ hx2A)
    have h_out : 5 * A_out.card ≤ 3 * (Qop A_out).card := by
      have h1 := start_block_charging_zmod_strong hL A_out hAout_no3 hAout_no4 q1 q2 hq1 hq2 hq12
      change 5 * A_out.card + _ ≤ 3 * (Qop A_out).card at h1
      omega
    -- Bound A_in via fin6_charging_check (only 6 free booleans)!
    let Iin : Finset ℕ := (Finset.Icc loI hiI).filter (fun i => pos i ∈ A)
    have hAin_card : A_in.card = Iin.card := by
      symm
      refine Finset.card_bij (fun i _ => pos i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩⟩
      · intro a ha b hb hab
        exact hpos_inj
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2; omega⟩)
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2; omega⟩) hab
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_inter.mp hz).1⟩, rfl⟩
    have h2in : 2 ∈ Iin := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩,
       by dsimp only [pos]; convert hy0A using 1; norm_num⟩
    have h5in : 5 ∈ Iin := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩,
       by dsimp only [pos]; convert hy3A using 1; norm_num; ring⟩
    have h1out : 1 ∉ Iin := fun h => hno4 (pos 1) (Finset.mem_filter.mp h).2 (by dsimp only [pos]; convert hy3A using 1; norm_num; ring)
    have h6out : 6 ∉ Iin := fun h => hno4 y0 hy0A (by have h' := (Finset.mem_filter.mp h).2; dsimp only [pos] at h'; convert h' using 1; norm_num; ring)
    have h9out : 9 ∉ Iin := fun h => hno4 (y0 + 3) hy3A (by have h' := (Finset.mem_filter.mp h).2; dsimp only [pos] at h'; convert h' using 1; norm_num; ring)
    let b0 := decide (0 ∈ Iin); let b3 := decide (3 ∈ Iin); let b4 := decide (4 ∈ Iin)
    let b7 := decide (7 ∈ Iin); let b8 := decide (8 ∈ Iin); let b10 := decide (10 ∈ Iin)
    let L6 := inList6 b0 b3 b4 b7 b8 b10
    have hL6_nodup : L6.Nodup := inList6_nodup b0 b3 b4 b7 b8 b10
    have hL6_mem : ∀ i : ℕ, i ∈ L6 ↔ i ∈ Iin := by
      intro i
      have hi11 : i ∈ Iin → i ≤ 10 := fun h => by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
        dsimp only [hiI] at this; split_ifs at this <;> omega
      constructor
      · intro h
        have hcases := mem_inList6_imp b0 b3 b4 b7 b8 b10 i h
        rcases hcases with ⟨hb, rfl⟩ | rfl | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | rfl | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩
        · exact of_decide_eq_true hb
        · exact h2in
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
        · exact h5in
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
      · intro hi
        have hle := hi11 hi
        dsimp only [L6, inList6]
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hb : b0 = true := decide_eq_true hi; simp [hb]
        · exact absurd hi h1out
        · simp
        · have hb : b3 = true := decide_eq_true hi; simp [hb]
        · have hb : b4 = true := decide_eq_true hi; simp [hb]
        · simp
        · exact absurd hi h6out
        · have hb : b7 = true := decide_eq_true hi; simp [hb]
        · have hb : b8 = true := decide_eq_true hi; simp [hb]
        · exact absurd hi h9out
        · have hb : b10 = true := decide_eq_true hi; simp [hb]
    have hL6_len : L6.length = Iin.card := by
      rw [← List.toFinset_card_of_nodup hL6_nodup]
      congr 1; ext i; rw [List.mem_toFinset, hL6_mem]
    have hok6 : ok6 b0 b3 b4 b7 b8 b10 = true := by
      dsimp only [ok6]
      rw [List.all_eq_true]
      intro i hi
      have hiIn : i ∈ Iin := (hL6_mem i).mp hi
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.contains_eq_mem,
        decide_eq_false_iff_not, beq_iff_eq]
      constructor
      · intro h4
        have h4I : i + 4 ∈ Iin := (hL6_mem (i + 4)).mp h4
        exact hno4 (pos i) (Finset.mem_filter.mp hiIn).2
          (by have h' := (Finset.mem_filter.mp h4I).2; dsimp only [pos] at h' ⊢; convert h' using 1; push_cast; ring)
      · by_cases h3 : i + 3 ∈ L6
        · have h3I : i + 3 ∈ Iin := (hL6_mem (i + 3)).mp h3
          have hH3i : pos i ∈ A.filter (fun x => x + 3 ∈ A) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiIn).2,
              by have h' := (Finset.mem_filter.mp h3I).2; dsimp only [pos] at h' ⊢; convert h' using 1; push_cast; ring⟩
          have hi_in_icc : i ∈ Finset.Icc loI (hiI + 3) :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hiIn).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiIn).1).2; omega⟩
          rcases hH3_sub (pos i) hH3i with h | h | h
          · left; left; right
            have h2icc : 2 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h2icc (by rw [h]; dsimp only [pos]; norm_num)
          · left; right
            have h4icc : 4 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h4icc (by rw [h]; dsimp only [pos]; norm_num; ring)
          · right
            have h5icc : 5 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h5icc (by rw [h]; dsimp only [pos]; norm_num; ring)
        · left; left; left; exact h3
    have hchk := fin6_charging_check b0 b3 b4 b7 b8 b10 hok6
    have hpopQ_le : ∀ (n1 n2 : ℕ), q1 = (n1 : ZMod L) → q2 = (n2 : ZMod L) → n1 ≤ 3 → n2 ≤ 3 →
        qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 ≤ (Qop A_in).card := by
      intro n1 n2 hn1 hn2 hn1_le hn2_le
      let Jq : Finset ℕ := (Finset.range 14).filter (fun j =>
        j ∈ Iin ∨ (n1 ≤ j ∧ j - n1 ∈ Iin) ∨ (n2 ≤ j ∧ j - n2 ∈ Iin))
      have hJq_eq : qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 = Jq.card :=
        qCnt6_eq_card b0 b3 b4 b7 b8 b10 Iin n1 n2 hL6_mem
      rw [hJq_eq]
      have hJq_icc : ∀ j ∈ Jq, j ∈ Finset.Icc loI (hiI + 3) := by
        intro j hj
        have hor := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_Icc]
        rcases hor with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1; omega
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1; omega
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1; omega
      have hmaps : Set.MapsTo pos (Jq : Set ℕ) (Qop A_in : Set (ZMod L)) := by
        intro j hj
        have hor := (Finset.mem_filter.mp hj).2
        have hmem_Ain : ∀ i ∈ Iin, pos i ∈ A_in := fun i hi =>
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩⟩
        simp only [Finset.mem_coe, Qop, Finset.mem_union, Finset.mem_image]
        rcases hor with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl (hmem_Ain j h0))
        · exact Or.inl (Or.inr ⟨pos (j - n1), hmem_Ain _ h2, by dsimp only [pos]; rw [hn1, Nat.cast_sub h1]; ring⟩)
        · exact Or.inr ⟨pos (j - n2), hmem_Ain _ h2, by dsimp only [pos]; rw [hn2, Nat.cast_sub h1]; ring⟩
      exact Finset.card_le_card_of_injOn pos hmaps (hpos_inj.mono (fun j hj => hJq_icc j hj))
    have h_in : 5 * A_in.card + (if q2 = 3 then 1 else 0) ≤
        3 * (Qop A_in).card + (if q2 = 2 then 2 else 0) := by
      have hlen_eq : A_in.card = (inList6 b0 b3 b4 b7 b8 b10).length := by
        rw [hAin_card, ← hL6_len]
      have hne23 : (2 : ZMod L) ≠ 3 := by
        intro h; have hv := congrArg ZMod.val h
        rw [show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega),
            show (3 : ZMod L).val = 3 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)] at hv; omega
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hq := hpopQ_le 1 2 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_neg hne23, if_pos rfl]; omega
      · have hq := hpopQ_le 1 3 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_pos rfl, if_neg hne23.symm]; omega
      · exact absurd rfl hq12
      · have hq := hpopQ_le 2 3 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_pos rfl, if_neg hne23.symm]; omega
    have hA_card_eq : A.card = A_in.card + A_out.card := by
      rw [← hunion_io, Finset.card_union_of_disjoint hdisj_io]
    have hQsub : Qop A_in ∪ Qop A_out ⊆ Qop A := by
      intro z hz
      have hmono : ∀ X : Finset (ZMod L), X ⊆ A → Qop X ⊆ Qop A := fun X hXA =>
        Finset.union_subset_union (Finset.union_subset_union hXA (Finset.image_subset_image hXA))
          (Finset.image_subset_image hXA)
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact hmono A_in Finset.inter_subset_left h1
      · exact hmono A_out Finset.sdiff_subset h2
    have hQ_card_ge : (Qop A_in).card + (Qop A_out).card ≤ (Qop A).card := by
      rw [← Finset.card_union_of_disjoint hQdisj_io]
      exact Finset.card_le_card hQsub
    change 5 * A.card + (if q2 = 3 then 1 else 0) ≤ 3 * (Qop A).card + (if q2 = 2 then 2 else 0)
    omega

/-- Pure `ZMod L` asymmetric Theorem C1 core (`5 * |A| + 3 * |B| <= 3 * L + 25` when `|H3(A)| <= 2`). -/

private lemma zmod_val_small {L : ℕ} [NeZero L] (n : ℕ) (hn : n < L) :
    ((n : ℕ) : ZMod L).val = n := ZMod.val_natCast_of_lt hn

private lemma mod_eq_imp_sum {L a b c : ℕ} (ha : a < L) (hb : b < L) (_hc : c < L)
    (h : (a + b) % L = c) : a + b = c ∨ a + b = L + c := by
  rcases Nat.lt_or_ge (a + b) L with hlt | hge
  · left; rw [Nat.mod_eq_of_lt hlt] at h; omega
  · right
    have h1 : a + b = L + (a + b - L) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
    omega

private lemma thm_c1_asym_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hA_no4 : ∀ x ∈ A, x + 4 ∉ A) (hB_no4 : ∀ x ∈ B, x + 4 ∉ B)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ y0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = y0 ∨ x = y0 + 2 ∨ x = y0 + 3)
    (hcr : ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A →
      ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    5 * A.card + 3 * B.card ≤ 3 * L + 14 := by
  by_cases hAemp : A = ∅
  · subst hAemp
    have hB_le : B.card ≤ L := by simpa [ZMod.card] using Finset.card_le_univ B
    simp; omega
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
  let Sk : ℕ → Finset (ZMod L) := fun k => B.filter (fun y => y + (k : ZMod L) ∈ A)
  -- Helper: (z - w).val + (w - z).val = L when z ≠ w
  have hval_neg : ∀ z w : ZMod L, z ≠ w → (z - w).val + (w - z).val = L := by
    intro z w hne
    have hpos1 : 0 < (z - w).val := by
      by_contra h0; exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega)))
    have hpos2 : 0 < (w - z).val := by
      by_contra h0; exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega))).symm
    have hsum : ((z - w).val + (w - z).val) % L = 0 := by
      rw [← ZMod.val_add, show (z - w) + (w - z) = 0 by ring, ZMod.val_zero]
    have hlt1 := ZMod.val_lt (z - w); have hlt2 := ZMod.val_lt (w - z)
    have hcases := mod_eq_imp_sum hlt1 hlt2 (by omega) hsum
    omega
  -- Bound |S_3| <= 3
  have hS3 : (Sk 3).card ≤ 3 := by
    by_cases hemp : Sk 3 = ∅
    · simp [hemp]
    · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let T := (Sk 3).image (fun y : ZMod L => (y - y0 + 2).val)
      have hT_card : T.card = (Sk 3).card := by
        apply Finset.card_image_of_injOn
        intro a _ b _ hab
        have : a - y0 + 2 = b - y0 + 2 := (ZMod.val_injective L) hab
        linear_combination this
      have hT_sub : ∀ a ∈ T, a < 5 := by
        intro a ha
        simp only [T, Finset.mem_image] at ha
        obtain ⟨y, hy, rfl⟩ := ha
        have h1 := hcr 3 3 (by omega) (by omega) rfl y0 (Finset.mem_filter.mp hy0).1 (Finset.mem_filter.mp hy0).2
          y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
        have hlt := ZMod.val_lt (y - y0)
        rw [ZMod.val_add, show (2 : ZMod L).val = 2 from by simpa using zmod_val_small (L := L) 2 (by omega)]
        by_cases hsm : (y - y0).val < 3
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hbig : L - 2 ≤ (y - y0).val := by omega
          rw [show (y - y0).val + 2 = L + ((y - y0).val + 2 - L) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      have hT_diam : ∀ a ∈ T, ∀ b ∈ T, a < b → b - a ≤ 2 := by
        intro a ha b hb hab
        simp only [T, Finset.mem_image] at ha hb
        obtain ⟨y1, hy1, rfl⟩ := ha; obtain ⟨y2, hy2, rfl⟩ := hb
        have ha5 := hT_sub _ (Finset.mem_image.mpr ⟨y1, hy1, rfl⟩)
        have hb5 := hT_sub _ (Finset.mem_image.mpr ⟨y2, hy2, rfl⟩)
        have h1 := hcr 3 3 (by omega) (by omega) rfl y1 (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy1).2
          y2 (Finset.mem_filter.mp hy2).1 (Finset.mem_filter.mp hy2).2
        have hsub : (y2 - y1).val = (y2 - y0 + 2).val - (y1 - y0 + 2).val := by
          have heq : y2 - y1 = (y2 - y0 + 2) - (y1 - y0 + 2) := by ring
          have hadd : ((y1 - y0 + 2).val + (y2 - y1).val) % L = (y2 - y0 + 2).val := by
            rw [← ZMod.val_add]; congr 1; ring
          have hlt := ZMod.val_lt (y2 - y1)
          have hcases := mod_eq_imp_sum (by omega) hlt (by omega) hadd
          omega
        omega
      by_contra hgt3
      push Not at hgt3
      let e := T.orderEmbOfFin rfl
      have h0 : e ⟨0, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨0, by omega⟩
      have h3 : e ⟨3, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨3, by omega⟩
      have s01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (by show 0 < 1; omega)
      have s12 : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ := e.strictMono (by show 1 < 2; omega)
      have s23 : e ⟨2, by omega⟩ < e ⟨3, by omega⟩ := e.strictMono (by show 2 < 3; omega)
      have hd := hT_diam _ h0 _ h3 (by omega)
      omega
  -- Bounds on a1, a5 when both S1, S5 nonempty
  let a1 := (Sk 1 \ Sk 3).card
  let a5 := (Sk 5 \ Sk 3).card
  let a2 := (Sk 2 \ Sk 3).card
  let a4 := (Sk 4 \ Sk 3).card
  have ha15 : (Sk 1 = ∅ ∨ Sk 5 = ∅) ∨ (a1 ≤ 1 ∧ a5 ≤ 1) := by
    by_cases h1e : Sk 1 = ∅
    · exact Or.inl (Or.inl h1e)
    · by_cases h5e : Sk 5 = ∅
      · exact Or.inl (Or.inr h5e)
      · right
        obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr h1e
        obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr h5e
        refine ⟨?_, ?_⟩
        · let T1 := (Sk 1 \ Sk 3).image (fun x : ZMod L => (x - y0).val)
          have hT1_card : T1.card = a1 := by
            apply Finset.card_image_of_injOn
            intro a _ b _ hab; have := (ZMod.val_injective L) hab; linear_combination this
          have hT1_mem : ∀ t ∈ T1, t = 1 ∨ t = 3 := by
            intro t ht
            simp only [T1, Finset.mem_image, Finset.mem_sdiff] at ht
            obtain ⟨x, ⟨hx1, hx3⟩, rfl⟩ := ht
            have hno_cr := hcr 1 5 (by omega) (by omega) rfl x (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx1).2
              y0 (Finset.mem_filter.mp hy0).1 (Finset.mem_filter.mp hy0).2
            have hy0B := (Finset.mem_filter.mp hy0).1; have hy0A := (Finset.mem_filter.mp hy0).2
            have hxB := (Finset.mem_filter.mp hx1).1; have hxA := (Finset.mem_filter.mp hx1).2
            have hne0 : (x - y0).val ≠ 0 := by
              intro h0
              have hxy : x = y0 := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
              rw [hxy] at hxA
              exact hA_no4 (y0 + 1) (by simpa using hxA) (by convert hy0A using 1; norm_num; ring)
            have hle4 : (x - y0).val ≤ 4 := by
              have hne : x ≠ y0 := fun h => hne0 (by rw [h, sub_self, ZMod.val_zero])
              have hsum := hval_neg x y0 hne
              have hlt := ZMod.val_lt (x - y0)
              by_contra hgt4; exact hno_cr ⟨by omega, by omega⟩
            have hne2 : (x - y0).val ≠ 2 := by
              intro h2
              have hxy : x - y0 = 2 := (ZMod.val_injective L) (by rw [h2]; symm; simpa using zmod_val_small (L := L) 2 (by omega))
              have hx3' : x + (3 : ZMod L) ∈ A := by convert hy0A using 1; norm_num; linear_combination hxy
              exact hx3 (Finset.mem_filter.mpr ⟨hxB, hx3'⟩)
            have hne4 : (x - y0).val ≠ 4 := by
              intro h4
              have hxy : x - y0 = 4 := (ZMod.val_injective L) (by rw [h4]; symm; simpa using zmod_val_small (L := L) 4 (by omega))
              exact hB_no4 y0 hy0B (by convert hxB using 1; linear_combination -hxy)
            omega
          by_contra hgt1
          push Not at hgt1
          have h1in : 1 ∈ T1 := by
            by_contra hn1
            have hsub : T1 ⊆ {3} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT1_mem t ht with rfl | rfl
              · exact absurd ht hn1
              · rfl
            have := Finset.card_le_card hsub; simp at this; omega
          have h3in : 3 ∈ T1 := by
            by_contra hn3
            have hsub : T1 ⊆ {1} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT1_mem t ht with rfl | rfl
              · rfl
              · exact absurd ht hn3
            have := Finset.card_le_card hsub; simp at this; omega
          simp only [T1, Finset.mem_image, Finset.mem_sdiff] at h1in h3in
          obtain ⟨x1, ⟨hx1_1, hx1_n3⟩, h1eq⟩ := h1in
          obtain ⟨x3, ⟨hx3_1, _⟩, h3eq⟩ := h3in
          have hx1_eq : x1 - y0 = 1 := (ZMod.val_injective L) (by rw [h1eq]; symm; simpa using zmod_val_small (L := L) 1 (by omega))
          have hx3_eq : x3 - y0 = 3 := (ZMod.val_injective L) (by rw [h3eq]; symm; simpa using zmod_val_small (L := L) 3 (by omega))
          have hx1_3A : x1 + (3 : ZMod L) ∈ A := by
            convert (Finset.mem_filter.mp hx3_1).2 using 1; norm_num; linear_combination hx1_eq - hx3_eq
          exact hx1_n3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx1_1).1, hx1_3A⟩)
        · let T5 := (Sk 5 \ Sk 3).image (fun y : ZMod L => (x0 - y).val)
          have hT5_card : T5.card = a5 := by
            apply Finset.card_image_of_injOn
            intro a _ b _ hab; have := (ZMod.val_injective L) hab; linear_combination -this
          have hT5_mem : ∀ t ∈ T5, t = 1 ∨ t = 3 := by
            intro t ht
            simp only [T5, Finset.mem_image, Finset.mem_sdiff] at ht
            obtain ⟨y, ⟨hy5, hy3⟩, rfl⟩ := ht
            have hno_cr := hcr 1 5 (by omega) (by omega) rfl x0 (Finset.mem_filter.mp hx0).1 (Finset.mem_filter.mp hx0).2
              y (Finset.mem_filter.mp hy5).1 (Finset.mem_filter.mp hy5).2
            have hx0B := (Finset.mem_filter.mp hx0).1; have hx0A := (Finset.mem_filter.mp hx0).2
            have hyB := (Finset.mem_filter.mp hy5).1; have hyA := (Finset.mem_filter.mp hy5).2
            have hne0 : (x0 - y).val ≠ 0 := by
              intro h0
              have hxy : x0 = y := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
              rw [hxy] at hx0A
              exact hA_no4 (y + 1) (by simpa using hx0A) (by convert hyA using 1; norm_num; ring)
            have hle4 : (x0 - y).val ≤ 4 := by
              have hne : x0 ≠ y := fun h => hne0 (by rw [h, sub_self, ZMod.val_zero])
              have hsum := hval_neg x0 y hne
              have hlt := ZMod.val_lt (x0 - y)
              by_contra hgt4; exact hno_cr ⟨by omega, by omega⟩
            have hne2 : (x0 - y).val ≠ 2 := by
              intro h2
              have hxy : x0 - y = 2 := (ZMod.val_injective L) (by rw [h2]; symm; simpa using zmod_val_small (L := L) 2 (by omega))
              have hy3' : y + (3 : ZMod L) ∈ A := by convert hx0A using 1; norm_num; linear_combination -hxy
              exact hy3 (Finset.mem_filter.mpr ⟨hyB, hy3'⟩)
            have hne4 : (x0 - y).val ≠ 4 := by
              intro h4
              have hxy : x0 - y = 4 := (ZMod.val_injective L) (by rw [h4]; symm; simpa using zmod_val_small (L := L) 4 (by omega))
              exact hB_no4 y hyB (by convert hx0B using 1; linear_combination -hxy)
            omega
          by_contra hgt1
          push Not at hgt1
          have h1in : 1 ∈ T5 := by
            by_contra hn1
            have hsub : T5 ⊆ {3} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT5_mem t ht with rfl | rfl
              · exact absurd ht hn1
              · rfl
            have := Finset.card_le_card hsub; simp at this; omega
          have h3in : 3 ∈ T5 := by
            by_contra hn3
            have hsub : T5 ⊆ {1} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT5_mem t ht with rfl | rfl
              · rfl
              · exact absurd ht hn3
            have := Finset.card_le_card hsub; simp at this; omega
          simp only [T5, Finset.mem_image, Finset.mem_sdiff] at h1in h3in
          obtain ⟨y1, ⟨hy1_5, hy1_n3⟩, h1eq⟩ := h1in
          obtain ⟨y3, ⟨hy3_5, _⟩, h3eq⟩ := h3in
          have hy1_eq : x0 - y1 = 1 := (ZMod.val_injective L) (by rw [h1eq]; symm; simpa using zmod_val_small (L := L) 1 (by omega))
          have hy3_eq : x0 - y3 = 3 := (ZMod.val_injective L) (by rw [h3eq]; symm; simpa using zmod_val_small (L := L) 3 (by omega))
          have hy1_3A : y1 + (3 : ZMod L) ∈ A := by
            convert (Finset.mem_filter.mp hy3_5).2 using 1; norm_num; linear_combination -hy1_eq + hy3_eq
          exact hy1_n3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy1_5).1, hy1_3A⟩)
  -- Bound min(a2, a4) <= 1
  have ha24 : a2 ≤ 1 ∨ a4 ≤ 1 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h2ge, h4ge⟩ := hboth
    obtain ⟨x1, hx1, x2, hx2, hxne⟩ : ∃ x1 ∈ Sk 2 \ Sk 3, ∃ x2 ∈ Sk 2 \ Sk 3, x1 ≠ x2 := by
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (Sk 2 \ Sk 3).card)
      obtain ⟨x2, hx2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx1]; omega : 0 < ((Sk 2 \ Sk 3).erase x1).card)
      exact ⟨x1, hx1, x2, (Finset.mem_erase.mp hx2').2, (Finset.mem_erase.mp hx2').1.symm⟩
    obtain ⟨y1, hy1, y2, hy2, hyne⟩ : ∃ y1 ∈ Sk 4 \ Sk 3, ∃ y2 ∈ Sk 4 \ Sk 3, y1 ≠ y2 := by
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (Sk 4 \ Sk 3).card)
      obtain ⟨y2, hy2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1]; omega : 0 < ((Sk 4 \ Sk 3).erase y1).card)
      exact ⟨y1, hy1, y2, (Finset.mem_erase.mp hy2').2, (Finset.mem_erase.mp hy2').1.symm⟩
    have hpair_xy : ∀ x ∈ Sk 2 \ Sk 3, ∀ y ∈ Sk 4 \ Sk 3,
        (x - y + 1).val = 0 ∨ (x - y + 1).val = 1 ∨ (x - y + 1).val = 3 ∨ (x - y + 1).val = 4 := by
      intro x hx y hy
      have hx2 := (Finset.mem_sdiff.mp hx).1; have hxn3 := (Finset.mem_sdiff.mp hx).2
      have hy4 := (Finset.mem_sdiff.mp hy).1
      have hno_cr := hcr 2 4 (by omega) (by omega) rfl x (Finset.mem_filter.mp hx2).1 (Finset.mem_filter.mp hx2).2
        y (Finset.mem_filter.mp hy4).1 (Finset.mem_filter.mp hy4).2
      have hle4 : (x - y + 1).val ≤ 4 := by
        have hlt := ZMod.val_lt (y - x)
        have hsm : (y - x).val ≤ 1 ∨ L - 3 ≤ (y - x).val := by omega
        have hadd : ((x - y + 1).val + (y - x).val) % L = 1 := by
          rw [← ZMod.val_add, show (x - y + 1) + (y - x) = 1 by ring, ZMod.val_one'' (by omega : L ≠ 1)]
        have hlt1 := ZMod.val_lt (x - y + 1)
        have hcases := mod_eq_imp_sum hlt1 hlt (by omega) hadd
        omega
      have hne2 : (x - y + 1).val ≠ 2 := by
        intro h2
        have hxy : x - y + 1 = 2 := (ZMod.val_injective L) (by rw [h2]; symm; simpa using zmod_val_small (L := L) 2 (by omega))
        have hx3A : x + (3 : ZMod L) ∈ A := by
          convert (Finset.mem_filter.mp hy4).2 using 1; norm_num; linear_combination hxy
        exact hxn3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx2).1, hx3A⟩)
      omega
    have hgap_x : ∀ a ∈ Sk 2 \ Sk 3, ∀ b ∈ Sk 2 \ Sk 3, a ≠ b →
        b ≠ a + 1 ∧ a ≠ b + 1 ∧ b ≠ a + 4 ∧ a ≠ b + 4 := by
      intro a ha b hb _
      have ha2 := (Finset.mem_sdiff.mp ha).1; have han3 := (Finset.mem_sdiff.mp ha).2
      have hb2 := (Finset.mem_sdiff.mp hb).1; have hbn3 := (Finset.mem_sdiff.mp hb).2
      refine ⟨fun h => han3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha2).1, by
                convert (Finset.mem_filter.mp hb2).2 using 1; norm_num; linear_combination -h⟩),
              fun h => hbn3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb2).1, by
                convert (Finset.mem_filter.mp ha2).2 using 1; norm_num; linear_combination -h⟩),
              fun h => hB_no4 a (Finset.mem_filter.mp ha2).1 (h ▸ (Finset.mem_filter.mp hb2).1),
              fun h => hB_no4 b (Finset.mem_filter.mp hb2).1 (h ▸ (Finset.mem_filter.mp ha2).1)⟩
    have hgap_y : ∀ a ∈ Sk 4 \ Sk 3, ∀ b ∈ Sk 4 \ Sk 3, a ≠ b →
        b ≠ a + 1 ∧ a ≠ b + 1 ∧ b ≠ a + 4 ∧ a ≠ b + 4 := by
      intro a ha b hb _
      have ha4 := (Finset.mem_sdiff.mp ha).1; have han3 := (Finset.mem_sdiff.mp ha).2
      have hb4 := (Finset.mem_sdiff.mp hb).1; have hbn3 := (Finset.mem_sdiff.mp hb).2
      refine ⟨fun h => hbn3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb4).1, by
                convert (Finset.mem_filter.mp ha4).2 using 1; norm_num; linear_combination h⟩),
              fun h => han3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha4).1, by
                convert (Finset.mem_filter.mp hb4).2 using 1; norm_num; linear_combination h⟩),
              fun h => hB_no4 a (Finset.mem_filter.mp ha4).1 (h ▸ (Finset.mem_filter.mp hb4).1),
              fun h => hB_no4 b (Finset.mem_filter.mp hb4).1 (h ▸ (Finset.mem_filter.mp ha4).1)⟩
    have p11 := hpair_xy x1 hx1 y1 hy1
    have p21 := hpair_xy x2 hx2 y1 hy1
    have p12 := hpair_xy x1 hx1 y2 hy2
    have p22 := hpair_xy x2 hx2 y2 hy2
    have gx := hgap_x x1 hx1 x2 hx2 hxne
    have gy := hgap_y y1 hy1 y2 hy2 hyne
    have hsum4 : ((x1 - y1 + 1).val + (x2 - y2 + 1).val) % L =
                 ((x1 - y2 + 1).val + (x2 - y1 + 1).val) % L := by
      rw [← ZMod.val_add, ← ZMod.val_add]; congr 1; ring
    have hval_step : ∀ (u w : ZMod L) (c : ℕ), c < 5 → u.val < 5 → w.val = u.val + c → w = u + (c : ZMod L) := by
      intro u w c hc hu hw
      apply (ZMod.val_injective L)
      rw [hw, ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hdx_ne : (x2 - y1 + 1).val ≠ (x1 - y1 + 1).val ∧
                  (x2 - y1 + 1).val ≠ (x1 - y1 + 1).val + 1 ∧
                  (x1 - y1 + 1).val ≠ (x2 - y1 + 1).val + 1 ∧
                  (x2 - y1 + 1).val ≠ (x1 - y1 + 1).val + 4 ∧
                  (x1 - y1 + 1).val ≠ (x2 - y1 + 1).val + 4 := by
      refine ⟨fun h => hxne (by have := (ZMod.val_injective L) h; linear_combination -this),
              fun h => gx.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gx.2.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gx.2.2.1 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gx.2.2.2 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this)⟩
    have hdy_ne : (x1 - y2 + 1).val ≠ (x1 - y1 + 1).val ∧
                  (x1 - y2 + 1).val ≠ (x1 - y1 + 1).val + 1 ∧
                  (x1 - y1 + 1).val ≠ (x1 - y2 + 1).val + 1 ∧
                  (x1 - y2 + 1).val ≠ (x1 - y1 + 1).val + 4 ∧
                  (x1 - y1 + 1).val ≠ (x1 - y2 + 1).val + 4 := by
      refine ⟨fun h => hyne (by have := (ZMod.val_injective L) h; linear_combination this),
              fun h => gy.2.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gy.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gy.2.2.2 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gy.2.2.1 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this)⟩
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsum4
    omega
  -- Combine full_component_charging_zmod on A with (ka, kb)!
  have hfinish : ∀ (ka kb : ℕ), (ka = 1 ∨ ka = 5) → (kb = 2 ∨ kb = 4) →
      3 * ((Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3) +
        (if (ka = 1 ∧ kb = 2) ∨ (ka = 5 ∧ kb = 4) then 2 else 0) ≤
        14 + (if (ka = 1 ∧ kb = 4) ∨ (ka = 5 ∧ kb = 2) then 1 else 0) →
      5 * A.card + 3 * B.card ≤ 3 * L + 14 := by
    intro ka kb hka hkb hbudget
    let AP := A.image (fun x => x - (ka : ZMod L)) ∪
              A.image (fun x => x - (kb : ZMod L)) ∪
              A.image (fun x => x - (3 : ZMod L))
    have hB_AP : (B ∩ AP).card ≤ (Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3 := by
      have hsub : B ∩ AP ⊆ (Sk ka \ Sk 3) ∪ ((Sk kb \ Sk 3) ∪ Sk 3) := by
        intro y hy
        simp only [Finset.mem_inter, AP, Finset.mem_union, Finset.mem_image] at hy
        obtain ⟨hyB, hAP⟩ := hy
        by_cases hy3 : y ∈ Sk 3
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hy3)
        · rcases hAP with (⟨x, hxA, hxeq⟩ | ⟨x, hxA, hxeq⟩) | ⟨x, hxA, hxeq⟩
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyB, by convert hxA using 1; linear_combination -hxeq⟩, hy3⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyB, by convert hxA using 1; linear_combination -hxeq⟩, hy3⟩))
          · exact absurd (Finset.mem_filter.mpr ⟨hyB, by convert hxA using 1; norm_num; linear_combination -hxeq⟩) hy3
      calc (B ∩ AP).card ≤ ((Sk ka \ Sk 3) ∪ ((Sk kb \ Sk 3) ∪ Sk 3)).card := Finset.card_le_card hsub
        _ ≤ (Sk ka \ Sk 3).card + ((Sk kb \ Sk 3) ∪ Sk 3).card := Finset.card_union_le _ _
        _ ≤ (Sk ka \ Sk 3).card + ((Sk kb \ Sk 3).card + (Sk 3).card) := by
            have := Finset.card_union_le (Sk kb \ Sk 3) (Sk 3); omega
        _ ≤ (Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3 := by omega
    have hB_plus_AP : B.card + AP.card ≤ L + ((Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3) := by
      have hu := Finset.card_union_add_card_inter B AP
      have hleL : (B ∪ AP).card ≤ L := by
        have := Finset.card_le_univ (B ∪ AP); simpa [ZMod.card] using this
      omega
    have h5A_le : 5 * A.card + (if (ka = 1 ∧ kb = 4) ∨ (ka = 5 ∧ kb = 2) then 1 else 0) ≤
        3 * AP.card + (if (ka = 1 ∧ kb = 2) ∨ (ka = 5 ∧ kb = 4) then 2 else 0) := by
      have hshift_card : ∀ (m0 q1 q2 : ZMod L),
          (q1 = 1 ∨ q1 = 2) → (q2 = 2 ∨ q2 = 3) → q1 ≠ q2 →
          (∀ x ∈ A, x - m0 ∈ AP ∧ x + q1 - m0 ∈ AP ∧ x + q2 - m0 ∈ AP) →
          5 * A.card + (if q2 = 3 then 1 else 0) ≤ 3 * AP.card + (if q2 = 2 then 2 else 0) := by
        intro m0 q1 q2 hq1 hq2 hq12 hmem_sh
        let Qset := A ∪ A.image (· + q1) ∪ A.image (· + q2)
        have h1 := full_component_charging_zmod hL A hAne hA_no4 hH3 q1 q2 hq1 hq2 hq12
        have hmaps : Set.MapsTo (fun z : ZMod L => z - m0) (Qset : Set (ZMod L)) (AP : Set (ZMod L)) := by
          intro z hz
          simp only [Finset.mem_coe, Qset, Finset.mem_union, Finset.mem_image] at hz ⊢
          rcases hz with (hx | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
          · exact (hmem_sh z hx).1
          · exact (hmem_sh x hx).2.1
          · exact (hmem_sh x hx).2.2
        have hinj : Set.InjOn (fun z : ZMod L => z - m0) (Qset : Set (ZMod L)) :=
          fun a _ b _ h => sub_left_inj.mp h
        have hle := Finset.card_le_card_of_injOn _ hmaps hinj
        dsimp only [Qset] at hle
        omega
      have hne_z : ∀ a b : ℕ, a < b → b < 5 → (a : ZMod L) ≠ (b : ZMod L) := by
        intro a b hab hb h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have hne23 : (2 : ZMod L) ≠ 3 := by simpa using hne_z 2 3 (by omega) (by omega)
      rcases hka with rfl | rfl <;> rcases hkb with rfl | rfl
      · have h := hshift_card 3 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_neg hne23, if_pos rfl] at h; simpa using h
      · have h := hshift_card 4 1 3 (Or.inl rfl) (Or.inr rfl) (by simpa using hne_z 1 3 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_pos rfl, if_neg hne23.symm] at h; simpa using h
      · have h := hshift_card 5 2 3 (Or.inr rfl) (Or.inr rfl) (by simpa using hne_z 2 3 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_pos rfl, if_neg hne23.symm] at h; simpa using h
      · have h := hshift_card 5 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)⟩)
        rw [if_neg hne23, if_pos rfl] at h; simpa using h
    omega
  rcases ha15 with (h1e | h5e) | ⟨ha1_le, ha5_le⟩ <;> rcases ha24 with ha2_le | ha4_le
  · exact hfinish 1 2 (Or.inl rfl) (Or.inl rfl) (by simp [h1e]; omega)
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp [h1e]; omega)
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp [h5e]; omega)
  · exact hfinish 5 4 (Or.inr rfl) (Or.inr rfl) (by simp [h5e]; omega)
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp; omega)
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp; omega)

/-- Tight Theorem C1 (`+14`): `8 * min(d(u, O), d(v, O)) <= 3 * L + 14` for all `L >= 13`. -/
theorem thm_c1_pair_bound_14 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 14 := by
  intro Afin Bfin
  -- Lift neighborhoods to ZMod L via z ↦ ⟨z.val, ZMod.val_lt z⟩
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  let Az := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u (f (toFin z)))
  let Bz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v (f (toFin z)))
  have hcard_eq : ∀ (w : V), ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj w (f x))).card =
      ((Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj w (f (toFin z)))).card := by
    intro w
    refine Finset.card_bij (fun (x : Fin L) _ => (x.val : ZMod L)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : toFin (x.val : ZMod L) = x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
      rwa [heq]
    · intro a _ b _ h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv
      exact Fin.ext hv
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨toFin z, hz, by simp [toFin]⟩
  have hAcard : Afin.card = Az.card := hcard_eq u
  have hBcard : Bfin.card = Bz.card := hcard_eq v
  -- Bridge ZMod L arithmetic to Fin L for single-vertex, non-crossing, and crossing lemmas
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have htoFin_sub : ∀ (z w : ZMod L), (toFin z - toFin w).val = (z - w).val := by
    intro z w
    have h1 : toFin z = toFin w + ⟨(z - w).val, ZMod.val_lt _⟩ := by
      apply Fin.ext; dsimp only [toFin]; rw [Fin.val_add, ← ZMod.val_add]; congr 1; ring
    have h2 : toFin z - toFin w = ⟨(z - w).val, ZMod.val_lt _⟩ := by rw [h1]; abel
    rw [h2]
  have hno4 : ∀ (w : V), w ∈ U → (∀ j, f j ≠ w) →
      let Wz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj w (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro w hwU hw_out Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx4).2
    have h4 : toFin (x + 4) = ⟨((toFin x).val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      simpa using htoFin_add x 4
    rw [h4] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj w hwU hw_out (toFin x) 4 (by omega) (by omega) h1 h2
    rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno hcyc
  have hcr_gen : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
    intro u0 v0 hu0 hv0 huv0 hu0_out hv0_out Au Bv k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A ⟨hlo, hhi⟩
    have hv1 := (Finset.mem_filter.mp hy1).2
    have hu1 := (Finset.mem_filter.mp hy1A).2
    have hv2 := (Finset.mem_filter.mp hy2).2
    have hu2 := (Finset.mem_filter.mp hy2A).2
    rw [htoFin_add] at hu1 hu2
    rw [← htoFin_sub] at hlo hhi
    exact hno (crossing_6_cycle (by omega) f hmem hadj u0 v0 hu0 hv0 huv0 hu0_out hv0_out
      k1 k2 hk1 hk2 hks (toFin y1) (toFin y2) hlo hhi hv1 hu1 hv2 hu2)
  -- Either H3(Bz) = ∅ or H3(Az) fits in {x0, x0 + 2, x0 + 3}!
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  by_cases hBemp : H3B = ∅
  · have h1 := thm_c1_asym_zmod hL_ge Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out) (Or.inl hBemp)
      (hcr_gen v u hvU huU huv.symm hv_out hu_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hA_struct : H3A = ∅ ∨
        ∃ x0 ∈ H3A, ∀ x ∈ H3A, x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
      by_cases hAemp : H3A = ∅
      · exact Or.inl hAemp
      · right
        let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
        have hT_ne : T.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hAemp).image _
        have hT_sub : ∀ a ∈ T, a < 5 := by
          intro a ha
          simp only [T, Finset.mem_image] at ha
          obtain ⟨x, hx, rfl⟩ := ha
          have hnc : ¬ (3 ≤ (y0 - x).val ∧ (y0 - x).val ≤ L - 3) := by
            intro ⟨hlo, hhi⟩
            have hu1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            have hu2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
            have hv1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0).1).2
            have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0).2).2
            have h3eq : ∀ z : ZMod L, toFin (z + 3) = toFin z + 3 := by
              intro z; apply Fin.ext; dsimp only [toFin]
              have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
              have hf3 : (3 : Fin L).val = 3 := by change 3 % L = 3; exact Nat.mod_eq_of_lt (by omega)
              rw [ZMod.val_add, Fin.val_add, hz3, hf3]
            rw [h3eq] at hu2 hv2
            rw [← htoFin_sub] at hlo hhi
            exact hno (non_crossing_33_cycle (by omega) f hmem hadj u v huU hvU huv hu_out hv_out
              (toFin x) (toFin y0) hlo hhi hu1 hu2 hv1 hv2)
          have hlt := ZMod.val_lt (y0 - x)
          have hadd : ((x - y0 + 2).val + (y0 - x).val) % L = 2 := by
            rw [← ZMod.val_add, show (x - y0 + 2) + (y0 - x) = 2 by ring]
            simpa using zmod_val_small (L := L) 2 (by omega)
          have hlt1 := ZMod.val_lt (x - y0 + 2)
          have hcases := mod_eq_imp_sum hlt1 hlt (by omega) hadd
          omega
        have hT_no_adj : ∀ a ∈ T, ∀ b ∈ T, a < b → b - a ≠ 1 ∧ b - a ≠ 4 := by
          intro a ha b hb hab
          simp only [T, Finset.mem_image] at ha hb
          obtain ⟨x1, hx1, rfl⟩ := ha; obtain ⟨x2, hx2, rfl⟩ := hb
          have hx1A := (Finset.mem_filter.mp hx1).1
          have hx2A := (Finset.mem_filter.mp hx2).1
          have hx2_3A := (Finset.mem_filter.mp hx2).2
          have h1lt := hT_sub _ (Finset.mem_image.mpr ⟨x1, hx1, rfl⟩)
          have h2lt := hT_sub _ (Finset.mem_image.mpr ⟨x2, hx2, rfl⟩)
          refine ⟨fun h1 => ?_, fun h4 => ?_⟩
          · have hstep : x2 = x1 + 1 := by
              have : x2 - y0 + 2 = (x1 - y0 + 2) + 1 := (ZMod.val_injective L) (by
                rw [ZMod.val_add (x1 - y0 + 2) 1, ZMod.val_one'' (by omega : L ≠ 1), Nat.mod_eq_of_lt (by omega)]; omega)
              linear_combination this
            exact hno4 u huU hu_out x1 hx1A (by convert hx2_3A using 1; rw [hstep]; ring)
          · have hstep : x2 = x1 + 4 := by
              have : x2 - y0 + 2 = (x1 - y0 + 2) + 4 := (ZMod.val_injective L) (by
                have hz4 : (4 : ZMod L).val = 4 := by simpa using zmod_val_small (L := L) 4 (by omega)
                rw [ZMod.val_add (x1 - y0 + 2) 4, hz4, Nat.mod_eq_of_lt (by omega)]; omega)
              linear_combination this
            exact hno4 u huU hu_out x1 hx1A (hstep ▸ hx2A)
        let m0 := T.min' hT_ne
        have hm0_mem : m0 ∈ T := Finset.min'_mem T hT_ne
        obtain ⟨x0, hx0, hx0_eq⟩ := Finset.mem_image.mp hm0_mem
        refine ⟨x0, hx0, ?_⟩
        intro x hx
        have htx : (x - y0 + 2).val ∈ T := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hle : m0 ≤ (x - y0 + 2).val := Finset.min'_le T _ htx
        have hlt5 := hT_sub _ htx
        have hm5 := hT_sub _ hm0_mem
        by_cases heq : (x - y0 + 2).val = m0
        · left
          have : x - y0 + 2 = x0 - y0 + 2 := (ZMod.val_injective L) (heq.trans hx0_eq.symm)
          linear_combination this
        · have hno14 := hT_no_adj m0 hm0_mem _ htx (by omega)
          have hdiff : (x - y0 + 2).val - m0 = 2 ∨ (x - y0 + 2).val - m0 = 3 := by omega
          rcases hdiff with hd2 | hd3
          · right; left
            have : x - y0 + 2 = (x0 - y0 + 2) + 2 := (ZMod.val_injective L) (by
              have hz2 : (2 : ZMod L).val = 2 := by simpa using zmod_val_small (L := L) 2 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 2, hx0_eq, hz2, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
          · right; right
            have : x - y0 + 2 = (x0 - y0 + 2) + 3 := (ZMod.val_injective L) (by
              have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 3, hx0_eq, hz3, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
    have h1 := thm_c1_asym_zmod hL_ge Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out) hA_struct
      (hcr_gen u v huU hvU huv hu_out hv_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega

/-- Main Theorem C1 (`+25` compatibility wrapper): `8 * min(d(u, O), d(v, O)) <= 3 * L + 25`. -/
theorem thm_c1_pair_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 25 := by
  have h := thm_c1_pair_bound_14 hL_ge f hmem hadj hno u v huU hvU huv hu_out hv_out
  dsimp only at h ⊢; omega

/- ### Section 6: `P_2` (`u - w - v`) Pair Bounds (`3 * min <= L + 4` for `d >= 2`, `3 * (|A|+|B|) <= 2 * L` for `d >= 4`) -/

private lemma p2_detour_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v)
    (x : Fin L) (s : ℕ) (hs_lo : 2 ≤ s) (hs_hi : s ≤ L - 1)
    (h1 : G.Adj u (f x))
    (h2 : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (L - s + 4) ⊑ G.induce U := by
  let A := cycArc f (x.val + s) (L - s + 1)
  let vs := u :: w :: v :: A
  have hlen : vs.length = L - s + 4 := by simp [vs, A, cycArc_length]
  have hnotA : ∀ z : V, (∀ j, f j ≠ z) → z ∉ A := by
    intro z hz hmemA
    simp only [A, cycArc, List.mem_map] at hmemA
    obtain ⟨_, _, heq⟩ := hmemA
    exact hz _ heq
  have hnodup : vs.Nodup := by
    simp only [vs, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨huw, huv, hnotA u hu_out⟩, ⟨hwv, hnotA w hw_out⟩, hnotA v hv_out, cycArc_nodup f _ _ (by omega)⟩
  have hvs_mem : ∀ z ∈ vs, z ∈ U := by
    intro z hz
    simp only [vs, List.mem_cons, A, cycArc, List.mem_map] at hz
    rcases hz with rfl | rfl | rfl | ⟨_, _, rfl⟩
    · exact huU
    · exact hwU
    · exact hvU
    · exact hmem _
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; simp [A, cycArc_length] at this
  have hA_head : A.head hA_ne = f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A, cycArc_getElem, Nat.add_zero]
  have hA_last : A.getLast hA_ne = f x := by
    rw [List.getLast_eq_getElem]; simp only [A, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    have hsum : x.val + s + (L - s + 1 - 1) = L + x.val := by omega
    simp only [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]
  have hvs_ch : vs.IsChain G.Adj := by
    have h123 : ([u, w, v] : List V).IsChain G.Adj := by
      simp [hadj_uw, hadj_wv]
    have : vs = [u, w, v] ++ A := rfl
    rw [this]
    apply isChain_append [u, w, v] A h123 (cycArc_chain (by omega) f hadj _ _)
    intro _ _; simp only [List.getLast_cons, List.getLast_singleton, hA_head]; exact h2
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := List.cons_ne_nil u _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    have hne2 : (v :: A) ≠ [] := List.cons_ne_nil v A
    have hne3 : (w :: v :: A) ≠ [] := List.cons_ne_nil w (v :: A)
    simp only [vs, List.getLast_cons hne3, List.getLast_cons hne2, List.getLast_cons hA_ne, List.head_cons, hA_last]
    exact h1.symm
  have hcyc := cycleGraph_of_nodup_list (U := U) vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma zmod_eq_add_nat_of_val {L : ℕ} [NeZero L] (a b : ZMod L) (k : ℕ) (hk : k < L)
    (h : (a - b).val = k) : a = b + (k : ZMod L) := by
  have hsub : a - b = (k : ZMod L) := (ZMod.val_injective L) (by rw [h, ZMod.val_natCast_of_lt hk])
  linear_combination hsub

private lemma p2_shift_expansion_ge {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A : Finset (ZMod L)) (hno4A : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3)
    (s1 s2 : ℕ) (hs1 : s1 = 1 ∨ s1 = 5) (hs2 : s2 = 2 ∨ s2 = 4) :
    let P := A.image (fun a => a - (s1 : ZMod L)) ∪ A.image (fun a => a - (s2 : ZMod L)) ∪
             A.image (fun a => a - 3) ∪ A.image (fun a => a - 6)
    2 * A.card ≤ P.card + 1 := by
  intro P
  let Q := P.image (fun z => z + 6)
  have hQcard : Q.card = P.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hA0 : A ⊆ Q := by
    intro a ha
    refine Finset.mem_image.mpr ⟨a - 6, ?_, by ring⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hA3 : A.image (fun a => a + 3) ⊆ Q := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨a - 3, ?_, by ring⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  have hAq : ∀ q : ℕ, (q = 6 - s1 ∨ q = 6 - s2) → ∀ a ∈ A, a + (q : ZMod L) ∈ Q := by
    intro q hq a ha
    rcases hq with rfl | rfl
    · refine Finset.mem_image.mpr ⟨a - (s1 : ZMod L), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      · rcases hs1 with rfl | rfl <;> norm_num <;> ring
    · refine Finset.mem_image.mpr ⟨a - (s2 : ZMod L), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      · rcases hs2 with rfl | rfl <;> norm_num <;> ring
  let H3 := A.filter (fun x => x + 3 ∈ A)
  let U0 := A ∪ A.image (fun a => a + 3)
  have hU0_sub : U0 ⊆ Q := Finset.union_subset hA0 hA3
  have hU0_card : U0.card + H3.card = 2 * A.card := by
    have h1 := Finset.card_union_add_card_inter A (A.image (fun a => a + 3))
    have h2 : (A.image (fun a => a + 3)).card = A.card :=
      Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have h3 : (A ∩ A.image (fun a => a + 3)).card = H3.card := by
      refine Finset.card_bij (fun z _ => z - 3) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_inter] at hz
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hz.2
        have haz : z - 3 = a := by linear_combination haeq.symm
        rw [haz]; exact Finset.mem_filter.mpr ⟨ha, haeq.symm ▸ hz.1⟩
      · intro a _ b _ h; linear_combination h
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        exact ⟨x + 3, Finset.mem_inter.mpr ⟨hxf.2, Finset.mem_image.mpr ⟨x, hxf.1, rfl⟩⟩, by ring⟩
    dsimp only [U0]; rw [h2, h3] at h1; omega
  have hU0_le : U0.card ≤ Q.card := Finset.card_le_card hU0_sub
  by_cases hH3_le1 : H3.card ≤ 1
  · omega
  · rcases hH3 with hE | ⟨x0, hx0, hx0_all⟩
    · have hE' : H3 = ∅ := hE
      rw [hE', Finset.card_empty] at hH3_le1; omega
    · have hx0A : x0 ∈ A := (Finset.mem_filter.mp hx0).1
      have hx0_3A : x0 + 3 ∈ A := (Finset.mem_filter.mp hx0).2
      have hnot_both : ¬ (x0 + 2 ∈ H3 ∧ x0 + 3 ∈ H3) := by
        intro ⟨h2, h3⟩
        have ha2 : x0 + 2 ∈ A := (Finset.mem_filter.mp h2).1
        have ha6 : (x0 + 3) + 3 ∈ A := (Finset.mem_filter.mp h3).2
        exact hno4A (x0 + 2) ha2 (by convert ha6 using 1; ring)
      have hH3_le2 : H3.card ≤ 2 := by
        by_cases h2 : x0 + 2 ∈ H3
        · have hsub : H3 ⊆ {x0, x0 + 2} := by
            intro x hx
            rcases hx0_all x hx with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd ⟨h2, hx⟩ hnot_both
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        · have hsub : H3 ⊆ {x0, x0 + 3} := by
            intro x hx
            rcases hx0_all x hx with rfl | rfl | rfl
            · simp
            · exact absurd hx h2
            · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      -- Show there exists a witness z ∈ Q \ U0 so U0.card + 1 ≤ Q.card!
      have hex_wit : ∃ z ∈ Q, z ∉ U0 := by
        have hnotU0 : ∀ z : ZMod L, z ∉ A → z - 3 ∉ A → z ∉ U0 := by
          intro z hz1 hz2 hmem
          rcases Finset.mem_union.mp hmem with hA | hA3'
          · exact hz1 hA
          · obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hA3'
            exact hz2 (by convert ha using 1; linear_combination -haeq)
        by_cases h2 : x0 + 2 ∈ H3
        · have ha2 : x0 + 2 ∈ A := (Finset.mem_filter.mp h2).1
          have ha5 : x0 + 5 ∈ A := by convert (Finset.mem_filter.mp h2).2 using 1; ring
          refine ⟨x0 + 4, ?_, hnotU0 _ (hno4A x0 hx0A) ?_⟩
          · rcases hs2 with rfl | rfl
            · exact hAq 4 (Or.inr rfl) x0 hx0A
            · convert hAq 2 (Or.inr rfl) (x0 + 2) ha2 using 1; norm_num; ring
          · intro h1
            have h1' : x0 + 1 ∈ A := by convert h1 using 1; ring
            exact hno4A (x0 + 1) h1' (by convert ha5 using 1; ring)
        · have h3 : x0 + 3 ∈ H3 := by
            by_contra h3
            have hsub : H3 ⊆ {x0} := by
              intro x hx
              rcases hx0_all x hx with rfl | rfl | rfl
              · simp
              · exact absurd hx h2
              · exact absurd hx h3
            have := Finset.card_le_card hsub; simp at this; omega
          have ha6 : x0 + 6 ∈ A := by convert (Finset.mem_filter.mp h3).2 using 1; ring
          have hno2 : x0 + 2 ∉ A := fun hm => hno4A (x0 + 2) hm (by convert ha6 using 1; ring)
          have hno4 : x0 + 4 ∉ A := hno4A x0 hx0A
          have hno7 : x0 + 7 ∉ A := fun hm => hno4A (x0 + 3) hx0_3A (by convert hm using 1; ring)
          rcases hs1 with rfl | rfl
          · rcases hs2 with rfl | rfl
            · -- Q has 4, 5
              by_cases h1 : x0 + 1 ∈ A
              · refine ⟨x0 + 5, ?_, hnotU0 _ (fun hm => hno4A (x0 + 1) h1 (by convert hm using 1; ring)) (by convert hno2 using 1; ring)⟩
                exact hAq 5 (Or.inl rfl) x0 hx0A
              · refine ⟨x0 + 4, ?_, hnotU0 _ hno4 (by convert h1 using 1; ring)⟩
                exact hAq 4 (Or.inr rfl) x0 hx0A
            · -- Q has 2, 5
              by_cases h5 : x0 + 5 ∈ A
              · refine ⟨x0 + 7, ?_, hnotU0 _ hno7 (by convert hno4 using 1; ring)⟩
                convert hAq 2 (Or.inr rfl) (x0 + 5) h5 using 1; norm_num; ring
              · refine ⟨x0 + 5, ?_, hnotU0 _ h5 (by convert hno2 using 1; ring)⟩
                exact hAq 5 (Or.inl rfl) x0 hx0A
          · -- Q has 1 (and 2 or 4)
            by_cases h1 : x0 + 1 ∈ A
            · refine ⟨x0 + 5, ?_, hnotU0 _ (fun hm => hno4A (x0 + 1) h1 (by convert hm using 1; ring)) (by convert hno2 using 1; ring)⟩
              rcases hs2 with rfl | rfl
              · convert hAq 4 (Or.inr rfl) (x0 + 1) h1 using 1; norm_num; ring
              · convert hAq 2 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring
            · refine ⟨x0 + 4, ?_, hnotU0 _ hno4 (by convert h1 using 1; ring)⟩
              convert hAq 1 (Or.inl rfl) (x0 + 3) hx0_3A using 1; norm_num; ring
      obtain ⟨z, hzQ, hzU0⟩ := hex_wit
      have hss : insert z U0 ⊆ Q := Finset.insert_subset_iff.mpr ⟨hzQ, hU0_sub⟩
      have hcard := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem hzU0] at hcard
      omega

private lemma p2_cr_window {L : ℕ} [NeZero L] (hL : 13 ≤ L) (k1 k2 : ℕ)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hks : k1 + k2 = 6)
    (y1 y2 : ZMod L) (hncr : ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    (y2 - y1 + ((k2 - 1 : ℕ) : ZMod L)).val < 5 := by
  have hlt := ZMod.val_lt (y2 - y1)
  have hk2_val : (((k2 - 1 : ℕ) : ZMod L)).val = k2 - 1 := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.val_add, hk2_val]
  by_cases h1 : (y2 - y1).val < k1
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have h2 : L - k2 < (y2 - y1).val := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma p2_min_P4_inter_le_3 {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hno6 : ∀ y ∈ B, y + 6 ∉ A ∧ y - 6 ∉ A)
    (hcr : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    ∃ s1 s2 : ℕ, (s1 = 1 ∨ s1 = 5) ∧ (s2 = 2 ∨ s2 = 4) ∧
      (B.filter (fun y => y + (s1 : ZMod L) ∈ A) ∪
       B.filter (fun y => y + (s2 : ZMod L) ∈ A) ∪
       B.filter (fun y => y + 3 ∈ A)).card ≤ 3 := by
  let S : ℕ → Finset (ZMod L) := fun k => B.filter (fun y => y + (k : ZMod L) ∈ A)
  have hS_mem : ∀ k y, y ∈ S k ↔ y ∈ B ∧ y + (k : ZMod L) ∈ A := fun k y => Finset.mem_filter
  have hS_win : ∀ k1 k2, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ S k1, ∀ y2 ∈ S k2, (y2 - y1 + ((k2 - 1 : ℕ) : ZMod L)).val < 5 := by
    intro k1 k2 hk1 hk2 hks y1 hy1 y2 hy2
    exact p2_cr_window hL k1 k2 hk1 hk2 hks y1 y2
      (hcr k1 k2 hk1 hk2 hks y1 (hS_mem k1 y1 |>.mp hy1).1 (hS_mem k1 y1 |>.mp hy1).2
        y2 (hS_mem k2 y2 |>.mp hy2).1 (hS_mem k2 y2 |>.mp hy2).2)
  have hS3_sub : ∀ z ∈ S 3, ∀ w ∈ S 3, (w - z + 2).val < 5 := fun z hz w hw => by
    simpa using hS_win 3 3 (by omega) (by omega) rfl z hz w hw
  have hS3_le3 : (S 3).card ≤ 3 := by
    by_cases hE : S 3 = ∅
    · simp [hE]
    · obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      -- Take min of (w - z0 + 2).val over w ∈ S 3
      let T := (S 3).image (fun w => (w - z0 + 2).val)
      have hTne : T.Nonempty := ⟨_, Finset.mem_image.mpr ⟨z0, hz0, rfl⟩⟩
      let m0 := T.min' hTne
      obtain ⟨w0, hw0, hw0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
      have hsub : S 3 ⊆ {w0, w0 + 1, w0 + 2} := by
        intro w hw
        have hlt := hS3_sub w0 hw0 w hw
        have hle : m0 ≤ (w - z0 + 2).val := Finset.min'_le T _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
        have hm5 : m0 < 5 := by dsimp only [m0]; rw [← hw0_eq]; exact hS3_sub z0 hz0 w0 hw0
        have hw5 : (w - z0 + 2).val < 5 := hS3_sub z0 hz0 w hw
        have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
        have hdiff : (w - w0).val = (w - z0 + 2).val - m0 := by
          have heq : w - w0 = (w - z0 + 2) - (w0 - z0 + 2) := by ring
          rw [heq]
          have hadd : ((w - z0 + 2) - (w0 - z0 + 2) + (w0 - z0 + 2)).val = (w - z0 + 2).val := by
            congr 1; ring
          rw [ZMod.val_add, hw0_eq] at hadd
          have hlt1 := ZMod.val_lt ((w - z0 + 2) - (w0 - z0 + 2))
          by_cases hsm : ((w - z0 + 2) - (w0 - z0 + 2)).val + m0 < L
          · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
            -- Impossible because (w - w0 + 2).val < 5!
            have hlt' : (w - w0 + 2).val < 5 := hlt
            rw [heq] at hlt'
            rw [ZMod.val_add, h2v] at hlt'
            by_cases hsm2 : ((w - z0 + 2) - (w0 - z0 + 2)).val + 2 < L
            · rw [Nat.mod_eq_of_lt hsm2] at hlt'; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'; omega
        have hval_le2 : (w - w0).val ≤ 2 := by
          rw [ZMod.val_add, h2v, Nat.mod_eq_of_lt (by omega)] at hlt; omega
        have : (w - w0).val = 0 ∨ (w - w0).val = 1 ∨ (w - w0).val = 2 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases this with h0 | h1 | h2
        · left; simpa using zmod_eq_add_nat_of_val w w0 0 (by omega) h0
        · right; left; simpa using zmod_eq_add_nat_of_val w w0 1 (by omega) h1
        · right; right; simpa using zmod_eq_add_nat_of_val w w0 2 (by omega) h2
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
  -- Fact B: For any y1 ∈ S 1 and y5 ∈ S 5, (y1 - y5).val ∈ {1, 2, 3}!
  have h15_diff : ∀ y1 ∈ S 1, ∀ y5 ∈ S 5, (y1 - y5).val = 1 ∨ (y1 - y5).val = 2 ∨ (y1 - y5).val = 3 := by
    intro y1 hy1 y5 hy5
    have hw := hS_win 5 1 (by omega) (by omega) rfl y5 hy5 y1 hy1
    simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hw
    have h1B := (hS_mem 1 y1).mp hy1; have h5B := (hS_mem 5 y5).mp hy5
    have hne0 : (y1 - y5).val ≠ 0 := by
      intro h0
      have heq : y1 = y5 := by simpa using zmod_eq_add_nat_of_val y1 y5 0 (by omega) h0
      rw [heq] at h1B
      exact hno4A (y5 + 1) (by simpa using h1B.2) (by convert h5B.2 using 1; norm_num; ring)
    have hne4 : (y1 - y5).val ≠ 4 := by
      intro h4
      have heq : y1 = y5 + 4 := by simpa using zmod_eq_add_nat_of_val y1 y5 4 (by omega) h4
      exact hno4B y5 h5B.1 (heq ▸ h1B.1)
    omega
  -- Fact B2: min(|S 1|, |S 5|) ≤ 1!
  have h15_min : (S 1).card ≤ 1 ∨ (S 5).card ≤ 1 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨y5a, hy5a⟩ := Finset.card_pos.mp (by omega : 0 < (S 5).card)
    obtain ⟨y5b, hy5b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy5a]; omega : 0 < ((S 5).erase y5a).card)
    have hne5 : y5b ≠ y5a := (Finset.mem_erase.mp hy5b).1
    have hy5b' : y5b ∈ S 5 := (Finset.mem_erase.mp hy5b).2
    obtain ⟨y1a, hy1a⟩ := Finset.card_pos.mp (by omega : 0 < (S 1).card)
    obtain ⟨y1b, hy1b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1a]; omega : 0 < ((S 1).erase y1a).card)
    have hne1 : y1b ≠ y1a := (Finset.mem_erase.mp hy1b).1
    have hy1b' : y1b ∈ S 1 := (Finset.mem_erase.mp hy1b).2
    have hno_step1 : ∀ u ∈ S 5, u + 1 ∉ S 5 := by
      intro u hu hu1
      exact (hno6 u ((hS_mem 5 u).mp hu).1).1 (by convert ((hS_mem 5 (u + 1)).mp hu1).2 using 1; norm_num; ring)
    have hdiff_ab : (y1a - y5a).val = 1 ∨ (y1a - y5a).val = 2 ∨ (y1a - y5a).val = 3 := h15_diff y1a hy1a y5a hy5a
    have hdiff_bb : (y1a - y5b).val = 1 ∨ (y1a - y5b).val = 2 ∨ (y1a - y5b).val = 3 := h15_diff y1a hy1a y5b hy5b'
    -- So y5b = y5a + 2 or y5a = y5b + 2!
    have hcase5 : y5b = y5a + 2 ∨ y5a = y5b + 2 := by
      rcases hdiff_ab with ha | ha | ha <;> rcases hdiff_bb with hb | hb | hb
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
          linear_combination e1 - e2) hne5
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          have : y5a = y5b + 1 := by linear_combination e2 - e1
          rw [this] at hy5a; exact hy5a) (hno_step1 y5b hy5b')
      · right
        have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
        have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
        norm_num at e1 e2; linear_combination e2 - e1
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
          have : y5b = y5a + 1 := by linear_combination e1 - e2
          rw [this] at hy5b'; exact hy5b') (hno_step1 y5a hy5a)
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          linear_combination e1 - e2) hne5
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
          have : y5a = y5b + 1 := by linear_combination e2 - e1
          rw [this] at hy5a; exact hy5a) (hno_step1 y5b hy5b')
      · left
        have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
        have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
        norm_num at e1 e2; linear_combination e1 - e2
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          have : y5b = y5a + 1 := by linear_combination e1 - e2
          rw [this] at hy5b'; exact hy5b') (hno_step1 y5a hy5a)
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
          linear_combination e1 - e2) hne5
    have huniq1 : ∀ u ∈ S 5, u + 2 ∈ S 5 → ∀ z ∈ S 1, z = u + 3 := by
      intro u hu hu2 z hz
      have h1 := h15_diff z hz u hu
      have h2 := h15_diff z hz (u + 2) hu2
      have hsub : (z - (u + 2)).val + 2 = (z - u).val ∨ (z - u).val + L = (z - (u + 2)).val + 2 := by
        have hadd : ((z - (u + 2)) + 2).val = (z - u).val := by congr 1; ring
        have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
        rw [ZMod.val_add, h2v] at hadd
        by_cases hsm : (z - (u + 2)).val + 2 < L
        · left; rw [Nat.mod_eq_of_lt hsm] at hadd; exact hadd
        · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
      have h3 : (z - u).val = 3 := by omega
      simpa using zmod_eq_add_nat_of_val z u 3 (by omega) h3
    rcases hcase5 with h | h
    · exact hne1 ((huniq1 y5a hy5a (h ▸ hy5b') y1b hy1b').trans (huniq1 y5a hy5a (h ▸ hy5b') y1a hy1a).symm)
    · exact hne1 ((huniq1 y5b hy5b' (h ▸ hy5a) y1b hy1b').trans (huniq1 y5b hy5b' (h ▸ hy5a) y1a hy1a).symm)
  -- Now split on min(|S 2|, |S 4|) == 0, == 1, or >= 2!
  by_cases h24_0 : (S 2).card = 0 ∨ (S 4).card = 0
  · -- Subcase 1: S 2 = ∅ or S 4 = ∅!
    have hex2 : ∃ s2, (s2 = 2 ∨ s2 = 4) ∧ S s2 = ∅ := by
      rcases h24_0 with h | h
      · exact ⟨2, Or.inl rfl, Finset.card_eq_zero.mp h⟩
      · exact ⟨4, Or.inr rfl, Finset.card_eq_zero.mp h⟩
    obtain ⟨s2, hs2, hSs2⟩ := hex2
    by_cases h15_0 : (S 1).card = 0 ∨ (S 5).card = 0
    · rcases h15_0 with h | h
      · refine ⟨1, s2, Or.inl rfl, hs2, ?_⟩
        change (S 1 ∪ S s2 ∪ S 3).card ≤ 3
        rw [Finset.card_eq_zero.mp h, hSs2]; simp; exact hS3_le3
      · refine ⟨5, s2, Or.inr rfl, hs2, ?_⟩
        change (S 5 ∪ S s2 ∪ S 3).card ≤ 3
        rw [Finset.card_eq_zero.mp h, hSs2]; simp; exact hS3_le3
    · push Not at h15_0
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (S 1).card)
      obtain ⟨y5, hy5⟩ := Finset.card_pos.mp (by omega : 0 < (S 5).card)
      have hd := h15_diff y1 hy1 y5 hy5
      -- d = 1 => y5 ∈ S 2 and y1 ∈ S 4; d = 3 => y1 ∈ S 2 and y5 ∈ S 4; both contradict S s2 = ∅!
      have hd2 : (y1 - y5).val = 2 := by
        rcases hd with h1 | h2 | h3
        · exfalso
          have heq : y1 = y5 + 1 := by simpa using zmod_eq_add_nat_of_val y1 y5 1 (by omega) h1
          have hy5_S2 : y5 ∈ S 2 := (hS_mem 2 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
            by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
          have hy1_S4 : y1 ∈ S 4 := (hS_mem 4 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
            by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
          rcases hs2 with rfl | rfl
          · exact Finset.notMem_empty _ (hSs2 ▸ hy5_S2)
          · exact Finset.notMem_empty _ (hSs2 ▸ hy1_S4)
        · exact h2
        · exfalso
          have heq : y1 = y5 + 3 := by simpa using zmod_eq_add_nat_of_val y1 y5 3 (by omega) h3
          have hy1_S2 : y1 ∈ S 2 := (hS_mem 2 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
            by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
          have hy5_S4 : y5 ∈ S 4 := (hS_mem 4 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
            by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
          rcases hs2 with rfl | rfl
          · exact Finset.notMem_empty _ (hSs2 ▸ hy1_S2)
          · exact Finset.notMem_empty _ (hSs2 ▸ hy5_S4)
      have heq : y1 = y5 + 2 := by simpa using zmod_eq_add_nat_of_val y1 y5 2 (by omega) hd2
      have hy1_S3 : y1 ∈ S 3 := (hS_mem 3 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
        by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
      have hy5_S3 : y5 ∈ S 3 := (hS_mem 3 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
        by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
      rcases h15_min with h1le | h5le
      · have hS1_eq : S 1 = {y1} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (S 1).card = 1)
          have : y1 = a := Finset.mem_singleton.mp (ha ▸ hy1); rwa [← this] at ha
        refine ⟨1, s2, Or.inl rfl, hs2, ?_⟩
        change (S 1 ∪ S s2 ∪ S 3).card ≤ 3
        rw [hS1_eq, hSs2, Finset.union_empty]
        have : ({y1} ∪ S 3) = S 3 := Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy1_S3)
        rw [this]; exact hS3_le3
      · have hS5_eq : S 5 = {y5} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (S 5).card = 1)
          have : y5 = a := Finset.mem_singleton.mp (ha ▸ hy5); rwa [← this] at ha
        refine ⟨5, s2, Or.inr rfl, hs2, ?_⟩
        change (S 5 ∪ S s2 ∪ S 3).card ≤ 3
        rw [hS5_eq, hSs2, Finset.union_empty]
        have : ({y5} ∪ S 3) = S 3 := Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy5_S3)
        rw [this]; exact hS3_le3
  · -- Both S 2 and S 4 are nonempty!
    push Not at h24_0
    by_cases h24_1 : (S 2).card ≤ 1 ∨ (S 4).card ≤ 1
    · -- Subcase 2: min(|S 2|, |S 4|) = 1!
      have hex1 : ∃ s1, (s1 = 1 ∨ s1 = 5) ∧ (S s1).card ≤ 1 := by
        rcases h15_min with h | h
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨5, Or.inr rfl, h⟩
      have hex2 : ∃ s2, (s2 = 2 ∨ s2 = 4) ∧ (S s2).card = 1 := by
        rcases h24_1 with h | h
        · exact ⟨2, Or.inl rfl, by omega⟩
        · exact ⟨4, Or.inr rfl, by omega⟩
      obtain ⟨s1, hs1, hcs1⟩ := hex1
      obtain ⟨s2, hs2, hcs2⟩ := hex2
      by_cases hS3_1 : (S 3).card ≤ 1
      · refine ⟨s1, s2, hs1, hs2, ?_⟩
        change (S s1 ∪ S s2 ∪ S 3).card ≤ 3
        have h1 := Finset.card_union_le (S s1 ∪ S s2) (S 3)
        have h2 := Finset.card_union_le (S s1) (S s2)
        omega
      · -- |S 3| >= 2! Pick two distinct elements z1, z2 ∈ S 3 with z2 = z1 + 1 or z2 = z1 + 2!
        obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (S 3).card)
        obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz1]; omega : 0 < ((S 3).erase z1).card)
        have hz_ne : z2 ≠ z1 := (Finset.mem_erase.mp hz2).1
        have hz2' : z2 ∈ S 3 := (Finset.mem_erase.mp hz2).2
        have hwin := hS3_sub z1 hz1 z2 hz2'
        have hstep : z2 = z1 + 1 ∨ z2 = z1 + 2 ∨ z1 = z2 + 1 ∨ z1 = z2 + 2 := by
          have hv := hwin
          have : (z2 - z1 + 2).val = 0 ∨ (z2 - z1 + 2).val = 1 ∨ (z2 - z1 + 2).val = 2 ∨
                 (z2 - z1 + 2).val = 3 ∨ (z2 - z1 + 2).val = 4 := by omega
          rcases this with h0 | h1 | h2 | h3 | h4
          · right; right; right
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 0 (by omega) (by convert h0 using 2; ring)
            norm_num at e; linear_combination -e
          · right; right; left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 1 (by omega) (by convert h1 using 2; ring)
            norm_num at e; linear_combination -e
          · exfalso
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 2 (by omega) (by convert h2 using 2; ring)
            norm_num at e; exact hz_ne (by linear_combination e)
          · left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
          · right; left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 4 (by omega) (by convert h4 using 2; ring)
            norm_num at e; linear_combination e
        have hS3_ne3 : (S 3).card = 2 := by
          by_contra hne2
          have h3 : (S 3).card = 3 := by omega
          -- If |S 3| = 3, then S 3 = {w0, w0 + 1, w0 + 2}, forcing w0+1, w0+2 ∈ S 2 AND w0, w0+1 ∈ S 4!
          let T := (S 3).image (fun w => (w - z1 + 2).val)
          have hTne : T.Nonempty := ⟨_, Finset.mem_image.mpr ⟨z1, hz1, rfl⟩⟩
          let m0 := T.min' hTne
          obtain ⟨w0, hw0, hw0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
          have hsub3 : S 3 ⊆ {w0, w0 + 1, w0 + 2} := by
            intro w hw
            have hlt := hS3_sub w0 hw0 w hw
            have hle : m0 ≤ (w - z1 + 2).val := Finset.min'_le T _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
            have hm5 : m0 < 5 := by dsimp only [m0]; rw [← hw0_eq]; exact hS3_sub z1 hz1 w0 hw0
            have hw5 : (w - z1 + 2).val < 5 := hS3_sub z1 hz1 w hw
            have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
            have hdiff : (w - w0).val = (w - z1 + 2).val - m0 := by
              have heq : w - w0 = (w - z1 + 2) - (w0 - z1 + 2) := by ring
              rw [heq]
              have hadd : ((w - z1 + 2) - (w0 - z1 + 2) + (w0 - z1 + 2)).val = (w - z1 + 2).val := by congr 1; ring
              rw [ZMod.val_add, hw0_eq] at hadd
              have hlt1 := ZMod.val_lt ((w - z1 + 2) - (w0 - z1 + 2))
              by_cases hsm : ((w - z1 + 2) - (w0 - z1 + 2)).val + m0 < L
              · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
                have hlt' : (w - w0 + 2).val < 5 := hlt; rw [heq] at hlt'
                rw [ZMod.val_add, h2v] at hlt'
                by_cases hsm2 : ((w - z1 + 2) - (w0 - z1 + 2)).val + 2 < L
                · rw [Nat.mod_eq_of_lt hsm2] at hlt'; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'; omega
            have hval_le2 : (w - w0).val ≤ 2 := by
              rw [ZMod.val_add, h2v, Nat.mod_eq_of_lt (by omega)] at hlt; omega
            have : (w - w0).val = 0 ∨ (w - w0).val = 1 ∨ (w - w0).val = 2 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with h0 | h1 | h2
            · left; simpa using zmod_eq_add_nat_of_val w w0 0 (by omega) h0
            · right; left; simpa using zmod_eq_add_nat_of_val w w0 1 (by omega) h1
            · right; right; simpa using zmod_eq_add_nat_of_val w w0 2 (by omega) h2
          have hcard_tri : ({w0, w0 + 1, w0 + 2} : Finset (ZMod L)).card = 3 := by
            have h01 : w0 ≠ w0 + 1 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have h02 : w0 ≠ w0 + 2 := fun h => by
              have : (2 : ZMod L) = 0 := by linear_combination -h
              have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
              have := congrArg ZMod.val this; rw [h2v, ZMod.val_zero] at this; omega
            have h12 : w0 + 1 ≠ w0 + 2 := fun h => h01 (by linear_combination h)
            simp [h01, h02, h12]
          have hS3_eq : S 3 = {w0, w0 + 1, w0 + 2} := Finset.eq_of_subset_of_card_le hsub3 (by omega)
          have hw0_1 : w0 + 1 ∈ S 3 := hS3_eq ▸ by simp
          have hw0_2 : w0 + 2 ∈ S 3 := hS3_eq ▸ by simp
          have hS2_ge2 : 2 ≤ (S 2).card := by
            have h1 : w0 + 1 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp hw0_1).1,
              by convert ((hS_mem 3 _).mp hw0).2 using 1; norm_num; ring⟩
            have h2 : w0 + 2 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp hw0_2).1,
              by convert ((hS_mem 3 _).mp hw0_1).2 using 1; norm_num; ring⟩
            have hne : w0 + 1 ≠ w0 + 2 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have hsub : {w0 + 1, w0 + 2} ⊆ S 2 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
          have hS4_ge2 : 2 ≤ (S 4).card := by
            have h1 : w0 ∈ S 4 := (hS_mem 4 _).mpr ⟨((hS_mem 3 _).mp hw0).1,
              by convert ((hS_mem 3 _).mp hw0_1).2 using 1; norm_num; ring⟩
            have h2 : w0 + 1 ∈ S 4 := (hS_mem 4 _).mpr ⟨((hS_mem 3 _).mp hw0_1).1,
              by convert ((hS_mem 3 _).mp hw0_2).2 using 1; norm_num; ring⟩
            have hne : w0 ≠ w0 + 1 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have hsub : {w0, w0 + 1} ⊆ S 4 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
          rcases hs2 with rfl | rfl <;> omega
        -- Now |S 3| = 2, and either adj (diff 1 => S s2 ⊆ S 3!) or gap 2 (diff 2 => S s1 ⊆ S 3!)
        have hstep1_ok : ∀ a ∈ S 3, a + 1 ∈ S 3 →
            (S s1 ∪ S s2 ∪ S 3).card ≤ 3 := by
          intro a ha ha1
          have ha_S4 : a ∈ S 4 := (hS_mem 4 a).mpr ⟨((hS_mem 3 a).mp ha).1,
            by convert ((hS_mem 3 _).mp ha1).2 using 1; norm_num; ring⟩
          have ha1_S2 : a + 1 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp ha1).1,
            by convert ((hS_mem 3 a).mp ha).2 using 1; norm_num; ring⟩
          have hSs2_sub : S s2 ⊆ S 3 := by
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcs2
            rcases hs2 with rfl | rfl
            · have : a + 1 = u := Finset.mem_singleton.mp (hu ▸ ha1_S2)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha1
            · have : a = u := Finset.mem_singleton.mp (hu ▸ ha_S4)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha
          have hu_eq : S s1 ∪ S s2 ∪ S 3 = S s1 ∪ S 3 := by
            ext x; simp only [Finset.mem_union]; constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (hSs2_sub h)
              · exact Or.inr h
            · rintro (h | h); exact Or.inl (Or.inl h); exact Or.inr h
          rw [hu_eq]
          have := Finset.card_union_le (S s1) (S 3); omega
        have hstep2_ok : ∀ a ∈ S 3, a + 2 ∈ S 3 →
            (S s1 ∪ S s2 ∪ S 3).card ≤ 3 := by
          intro a ha ha2
          have ha_S5 : a ∈ S 5 := (hS_mem 5 a).mpr ⟨((hS_mem 3 a).mp ha).1,
            by convert ((hS_mem 3 _).mp ha2).2 using 1; norm_num; ring⟩
          have ha2_S1 : a + 2 ∈ S 1 := (hS_mem 1 _).mpr ⟨((hS_mem 3 _).mp ha2).1,
            by convert ((hS_mem 3 a).mp ha).2 using 1; norm_num; ring⟩
          have hSs1_sub : S s1 ⊆ S 3 := by
            have hpos : 0 < (S s1).card := by
              rcases hs1 with rfl | rfl
              · exact Finset.card_pos.mpr ⟨_, ha2_S1⟩
              · exact Finset.card_pos.mpr ⟨_, ha_S5⟩
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : (S s1).card = 1)
            rcases hs1 with rfl | rfl
            · have : a + 2 = u := Finset.mem_singleton.mp (hu ▸ ha2_S1)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha2
            · have : a = u := Finset.mem_singleton.mp (hu ▸ ha_S5)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha
          have hu_eq : S s1 ∪ S s2 ∪ S 3 = S s2 ∪ S 3 := by
            ext x; simp only [Finset.mem_union]; constructor
            · rintro ((h | h) | h)
              · exact Or.inr (hSs1_sub h)
              · exact Or.inl h
              · exact Or.inr h
            · rintro (h | h); exact Or.inl (Or.inr h); exact Or.inr h
          rw [hu_eq]
          have := Finset.card_union_le (S s2) (S 3); omega
        refine ⟨s1, s2, hs1, hs2, ?_⟩
        rcases hstep with rfl | rfl | rfl | rfl
        · exact hstep1_ok z1 hz1 hz2'
        · exact hstep2_ok z1 hz1 hz2'
        · exact hstep1_ok z2 hz2' hz1
        · exact hstep2_ok z2 hz2' hz1
    · -- Subcase 3: |S 2| >= 2 AND |S 4| >= 2!
      push Not at h24_1
      obtain ⟨y4a, hy4a⟩ := Finset.card_pos.mp (by omega : 0 < (S 4).card)
      obtain ⟨y4b, hy4b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy4a]; omega : 0 < ((S 4).erase y4a).card)
      have hne4 : y4b ≠ y4a := (Finset.mem_erase.mp hy4b).1
      have hy4b' : y4b ∈ S 4 := (Finset.mem_erase.mp hy4b).2
      obtain ⟨x2a, hx2a⟩ := Finset.card_pos.mp (by omega : 0 < (S 2).card)
      -- Every y ∈ S 4 satisfies (y - x2a + 3).val < 5, and diff of any two in S 4 cannot be 2 (hno6) or 4 (hno4B)!
      have h4_no2 : ∀ u ∈ S 4, u + 2 ∉ S 4 := fun u hu hu2 =>
        (hno6 u ((hS_mem 4 u).mp hu).1).1 (by convert ((hS_mem 4 _).mp hu2).2 using 1; norm_num; ring)
      have h4_no4 : ∀ u ∈ S 4, u + 4 ∉ S 4 := fun u hu hu4 =>
        hno4B u ((hS_mem 4 u).mp hu).1 ((hS_mem 4 _).mp hu4).1
      -- Pick min of (y - x2a + 3).val in S 4 -> y0!
      let T4 := (S 4).image (fun y => (y - x2a + 3).val)
      have hT4ne : T4.Nonempty := ⟨_, Finset.mem_image.mpr ⟨y4a, hy4a, rfl⟩⟩
      let m4 := T4.min' hT4ne
      obtain ⟨y0, hy0, hy0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T4 hT4ne)
      have hS4_diff : ∀ y ∈ S 4, y = y0 ∨ y = y0 + 1 ∨ y = y0 + 3 := by
        intro y hy
        have hlt_y : (y - x2a + 3).val < 5 := by simpa using hS_win 2 4 (by omega) (by omega) rfl x2a hx2a y hy
        have hlt_0 : m4 < 5 := by dsimp only [m4]; rw [← hy0_eq]; simpa using hS_win 2 4 (by omega) (by omega) rfl x2a hx2a y0 hy0
        have hle : m4 ≤ (y - x2a + 3).val := Finset.min'_le T4 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
        have hsub : (y - y0).val = (y - x2a + 3).val - m4 := by
          have heq : y - y0 = (y - x2a + 3) - (y0 - x2a + 3) := by ring
          rw [heq]
          have hadd : ((y - x2a + 3) - (y0 - x2a + 3) + (y0 - x2a + 3)).val = (y - x2a + 3).val := by congr 1; ring
          rw [ZMod.val_add, hy0_eq] at hadd
          by_cases hsm : ((y - x2a + 3) - (y0 - x2a + 3)).val + m4 < L
          · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
          · have hlt_v := ZMod.val_lt ((y - x2a + 3) - (y0 - x2a + 3))
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
        have : (y - y0).val = 0 ∨ (y - y0).val = 1 ∨ (y - y0).val = 2 ∨ (y - y0).val = 3 ∨ (y - y0).val = 4 := by omega
        rcases this with h0 | h1 | h2 | h3 | h4
        · left; simpa using zmod_eq_add_nat_of_val y y0 0 (by omega) h0
        · right; left; simpa using zmod_eq_add_nat_of_val y y0 1 (by omega) h1
        · exact absurd (by simpa [zmod_eq_add_nat_of_val y y0 2 (by omega) h2] using hy) (h4_no2 y0 hy0)
        · right; right; simpa using zmod_eq_add_nat_of_val y y0 3 (by omega) h3
        · exact absurd (by simpa [zmod_eq_add_nat_of_val y y0 4 (by omega) h4] using hy) (h4_no4 y0 hy0)
      have hS4_not13 : ¬ (y0 + 1 ∈ S 4 ∧ y0 + 3 ∈ S 4) := fun ⟨h1, h3⟩ =>
        h4_no2 (y0 + 1) h1 (by convert h3 using 1; ring)
      by_cases hy01 : y0 + 1 ∈ S 4
      · -- Case 3a: S 4 = {y0, y0 + 1}! Pick P = {5, 4, 3, 6} -> S 5 = {y0} ⊆ S 4, and S 3 \ {y0, y0+1} has size ≤ 1!
        have hS4_eq : S 4 ⊆ {y0, y0 + 1} := by
          intro y hy; rcases hS4_diff y hy with rfl | rfl | rfl
          · simp
          · simp
          · exact absurd ⟨hy01, hy⟩ hS4_not13
        have hy0B : y0 ∈ B := ((hS_mem 4 y0).mp hy0).1
        have hy01B : y0 + 1 ∈ B := ((hS_mem 4 _).mp hy01).1
        have hy04A : y0 + 4 ∈ A := ((hS_mem 4 y0).mp hy0).2
        have hy05A : y0 + 5 ∈ A := by convert ((hS_mem 4 _).mp hy01).2 using 1; norm_num; ring
        have hy0_S5 : y0 ∈ S 5 := (hS_mem 5 y0).mpr ⟨hy0B, hy05A⟩
        have hy01_S3 : y0 + 1 ∈ S 3 := (hS_mem 3 _).mpr ⟨hy01B, by convert hy04A using 1; norm_num; ring⟩
        -- Every x ∈ S 2 satisfies (x - y0).val ∈ {0, 1, 2, 3}!
        have hS2_in : ∀ x ∈ S 2, x = y0 ∨ x = y0 + 1 ∨ x = y0 + 2 ∨ x = y0 + 3 := by
          intro x hx
          have h1 := hS_win 4 2 (by omega) (by omega) rfl y0 hy0 x hx
          have h2 := hS_win 4 2 (by omega) (by omega) rfl (y0 + 1) hy01 x hx
          simp only [show (2 - 1 : ℕ) = 1 by omega, Nat.cast_one] at h1 h2
          -- h1: (x - y0 + 1).val < 5; h2: (x - (y0 + 1) + 1).val = (x - y0).val < 5!
          have h2' : (x - y0).val < 5 := by convert h2 using 2; ring
          have h1' : (x - y0).val ≠ 4 := by
            intro h4
            rw [ZMod.val_add, h4, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          have : (x - y0).val = 0 ∨ (x - y0).val = 1 ∨ (x - y0).val = 2 ∨ (x - y0).val = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · left; simpa using zmod_eq_add_nat_of_val x y0 0 (by omega) h0
          · right; left; simpa using zmod_eq_add_nat_of_val x y0 1 (by omega) h1
          · right; right; left; simpa using zmod_eq_add_nat_of_val x y0 2 (by omega) h2
          · right; right; right; simpa using zmod_eq_add_nat_of_val x y0 3 (by omega) h3
        -- Show S 5 ⊆ {y0} using |S 2| >= 2 (forces an element of S 1 in {y0+1, y0+2, y0+3})!
        have hS5_sub : S 5 ⊆ {y0} := by
          -- First find some x1 ∈ S 2 with x1 ≠ y0, so x1 ∈ {y0+1, y0+2, y0+3}!
          obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by
            have h1 := Finset.card_erase_le (s := S 2) (a := y0)
            by_cases hm : y0 ∈ S 2
            · rw [Finset.card_erase_of_mem hm]; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega : 0 < ((S 2).erase y0).card)
          have hx1_ne : x1 ≠ y0 := (Finset.mem_erase.mp hx1).1
          have hx1' : x1 ∈ S 2 := (Finset.mem_erase.mp hx1).2
          have hno5_m1 : y0 - 1 ∉ S 5 := fun h =>
            (hno6 (y0 - 1) ((hS_mem 5 _).mp h).1).1 (by convert hy05A using 1; ring)
          have hno5_p1 : y0 + 1 ∉ S 5 := fun h =>
            (hno6 y0 hy0B).1 (by convert ((hS_mem 5 _).mp h).2 using 1; norm_num; ring)
          have hno5_p2 : y0 + 2 ∉ S 5 := fun h =>
            (hno6 (y0 + 1) hy01B).1 (by convert ((hS_mem 5 _).mp h).2 using 1; norm_num; ring)
          have hno5_m3 : y0 - 3 ∉ S 5 := fun h =>
            hno4B (y0 - 3) ((hS_mem 5 _).mp h).1 (by convert hy01B using 1; ring)
          -- Helper: if u ∈ S 1 and u = y0 + 3, every z ∈ S 5 has z = y0 (since z ∈ {y0, y0+1, y0+2}!)
          -- If u ∈ S 1 and u = y0 + 2 (and y0+2 ∈ B), z ∈ {y0-1, y0, y0+1} -> z = y0!
          -- If u ∈ S 1 and u = y0 + 1 (and y0+2 ∈ B), z ∈ {y0-2, y0-1, y0} and y0-2 ∉ B (dist 4 from y0+2)!
          have hS5_of_S1 : ∀ u ∈ S 1, (u = y0 + 3 ∨ (u = y0 + 2 ∧ y0 + 2 ∈ B) ∨ (u = y0 + 1 ∧ y0 + 2 ∈ B)) →
              S 5 ⊆ {y0} := by
            intro u hu hcase z hz
            rw [Finset.mem_singleton]
            have hd := h15_diff u hu z hz
            rcases hcase with rfl | ⟨rfl, hB2⟩ | ⟨rfl, hB2⟩
            · rcases hd with h1 | h2 | h3
              · exfalso; exact hno5_p2 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 3) z 1 (by omega) h1
                  have : z = y0 + 2 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso; exact hno5_p1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 3) z 2 (by omega) h2
                  have : z = y0 + 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · have e := zmod_eq_add_nat_of_val (y0 + 3) z 3 (by omega) h3
                norm_num at e; linear_combination -e
            · rcases hd with h1 | h2 | h3
              · exfalso; exact hno5_p1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 2) z 1 (by omega) h1
                  have : z = y0 + 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · have e := zmod_eq_add_nat_of_val (y0 + 2) z 2 (by omega) h2
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 2) z 3 (by omega) h3
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
            · rcases hd with h1 | h2 | h3
              · have e := zmod_eq_add_nat_of_val (y0 + 1) z 1 (by omega) h1
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 1) z 2 (by omega) h2
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso
                have e := zmod_eq_add_nat_of_val (y0 + 1) z 3 (by omega) h3
                have hz2 : z + 4 = y0 + 2 := by norm_num at e; linear_combination -e
                exact hno4B z ((hS_mem 5 z).mp hz).1 (hz2 ▸ hB2)
          by_cases h3 : y0 + 3 ∈ S 2
          · exact hS5_of_S1 (y0 + 3) ((hS_mem 1 _).mpr ⟨((hS_mem 2 _).mp h3).1, by convert hy04A using 1; norm_num; ring⟩) (Or.inl rfl)
          · by_cases h2 : y0 + 2 ∈ S 2
            · have hB2 : y0 + 2 ∈ B := ((hS_mem 2 _).mp h2).1
              -- Other element of S 2 must be y0 or y0 + 1!
              obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h2]; omega : 0 < ((S 2).erase (y0 + 2)).card)
              have hx2_ne : x2 ≠ y0 + 2 := (Finset.mem_erase.mp hx2).1
              have hx2' : x2 ∈ S 2 := (Finset.mem_erase.mp hx2).2
              rcases hS2_in x2 hx2' with hx2_eq | hx2_eq | hx2_eq | hx2_eq
              · exact hS5_of_S1 (y0 + 1) ((hS_mem 1 _).mpr ⟨hy01B, by convert ((hS_mem 2 _).mp hx2').2 using 1; rw [hx2_eq]; norm_num; ring⟩)
                  (Or.inr (Or.inr ⟨rfl, hB2⟩))
              · exact hS5_of_S1 (y0 + 2) ((hS_mem 1 _).mpr ⟨hB2, by convert ((hS_mem 2 _).mp hx2').2 using 1; rw [hx2_eq]; norm_num; ring⟩)
                  (Or.inr (Or.inl ⟨rfl, hB2⟩))
              · exact absurd hx2_eq hx2_ne
              · exact absurd (hx2_eq ▸ hx2') h3
            · -- Neither y0+2 nor y0+3 in S 2, so S 2 = {y0, y0 + 1}!
              have h0_in : y0 ∈ S 2 := by
                by_contra h0
                have hsub : S 2 ⊆ {y0 + 1} := by
                  intro x hx; rcases hS2_in x hx with rfl | rfl | rfl | rfl
                  · exact absurd hx h0
                  · simp
                  · exact absurd hx h2
                  · exact absurd hx h3
                have := Finset.card_le_card hsub; simp at this; omega
              have h1_in : y0 + 1 ∈ S 2 := by
                rcases hS2_in x1 hx1' with rfl | rfl | rfl | rfl
                · exact absurd rfl hx1_ne
                · exact hx1'
                · exact absurd hx1' h2
                · exact absurd hx1' h3
              -- Here y0+2 ∈ A (from y0 ∈ S 2) and y0+3 ∈ A (from y0+1 ∈ S 2)!
              -- So y0+1 ∈ S 1! Every z ∈ S 5 satisfies (y0+1 - z).val ∈ {1,2,3} => z ∈ {y0, y0-1, y0-2}.
              -- y0-1 ∉ S 5 (hno5_m1), and y0-2 ∉ S 5 because (y0-2)+5 = y0+3 ∈ A AND y0-2 ∈ B, wait: (y0-2)+6 = y0+4 ∈ A (hno6)!!
              intro z hz; rw [Finset.mem_singleton]
              have hy01_S1 : y0 + 1 ∈ S 1 := (hS_mem 1 _).mpr ⟨hy01B, by convert ((hS_mem 2 _).mp h0_in).2 using 1; norm_num; ring⟩
              rcases h15_diff (y0 + 1) hy01_S1 z hz with h1 | h2' | h3'
              · have e := zmod_eq_add_nat_of_val (y0 + 1) z 1 (by omega) h1
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 1) z 2 (by omega) h2'
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso
                have e := zmod_eq_add_nat_of_val (y0 + 1) z 3 (by omega) h3'
                have hz6 : z + 6 = y0 + 4 := by norm_num at e; linear_combination -e
                exact (hno6 z ((hS_mem 5 z).mp hz).1).1 (hz6 ▸ hy04A)
        -- Every z ∈ S 3 satisfies z ∈ {y0-1, y0, y0+1, y0+2}, and ¬ (y0-1 ∈ S 3 ∧ y0+2 ∈ S 3)!
        have hS3_in : ∀ z ∈ S 3, z = y0 - 1 ∨ z = y0 ∨ z = y0 + 1 ∨ z = y0 + 2 := by
          intro z hz
          have hw := hS3_sub (y0 + 1) hy01_S3 z hz
          have hw' : (z - y0 + 1).val < 5 := by convert hw using 2; ring
          have hne4 : (z - y0 + 1).val ≠ 4 := by
            intro h4
            have ez : z = y0 + 3 := by
              have e := zmod_eq_add_nat_of_val (z + 1) y0 4 (by omega) (by convert h4 using 2; ring)
              norm_num at e; linear_combination e
            exact (hno6 y0 hy0B).1 (by convert ((hS_mem 3 z).mp hz).2 using 1; rw [ez]; norm_num; ring)
          have : (z - y0 + 1).val = 0 ∨ (z - y0 + 1).val = 1 ∨ (z - y0 + 1).val = 2 ∨ (z - y0 + 1).val = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 0 (by omega) (by convert h0 using 2; ring)
            norm_num at e; linear_combination e
          · right; left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 1 (by omega) (by convert h1 using 2; ring)
            norm_num at e; linear_combination e
          · right; right; left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 2 (by omega) (by convert h2 using 2; ring)
            norm_num at e; linear_combination e
          · right; right; right
            have e := zmod_eq_add_nat_of_val (z + 1) y0 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
        have hS3_notm1p2 : ¬ (y0 - 1 ∈ S 3 ∧ y0 + 2 ∈ S 3) := by
          intro ⟨hm1, hp2⟩
          have hw := hS3_sub (y0 - 1) hm1 (y0 + 2) hp2
          have h5 : ((y0 + 2) - (y0 - 1) + 2 : ZMod L) = (5 : ZMod L) := by ring
          have h5v : (5 : ZMod L).val = 5 := by simpa using ZMod.val_natCast_of_lt (by omega : 5 < L)
          rw [h5, h5v] at hw; omega
        refine ⟨5, 4, Or.inr rfl, Or.inr rfl, ?_⟩
        by_cases hm1 : y0 - 1 ∈ S 3
        · have hsub : S 5 ∪ S 4 ∪ S 3 ⊆ {y0 - 1, y0, y0 + 1} := by
            intro z hz
            rcases Finset.mem_union.mp hz with h54 | h3
            · rcases Finset.mem_union.mp h54 with h5 | h4
              · have := hS5_sub h5; simp at this; simp [this]
              · have := hS4_eq h4; simp at this ⊢; rcases this with rfl | rfl <;> simp
            · rcases hS3_in z h3 with rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd ⟨hm1, h3⟩ hS3_notm1p2
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
        · have hsub : S 5 ∪ S 4 ∪ S 3 ⊆ {y0, y0 + 1, y0 + 2} := by
            intro z hz
            rcases Finset.mem_union.mp hz with h54 | h3
            · rcases Finset.mem_union.mp h54 with h5 | h4
              · have := hS5_sub h5; simp at this; simp [this]
              · have := hS4_eq h4; simp at this ⊢; rcases this with rfl | rfl <;> simp
            · rcases hS3_in z h3 with rfl | rfl | rfl | rfl
              · exact absurd h3 hm1
              · simp
              · simp
              · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
      · -- Case 3b: S 4 = {y0, y0 + 3}! Pick P = {1, 2, 3, 6} -> S 1 ∪ S 2 ∪ S 3 ⊆ {y0+1, y0+2, y0+3}!
        have hy03 : y0 + 3 ∈ S 4 := by
          by_contra h3
          have hsub : S 4 ⊆ {y0} := by
            intro y hy; rcases hS4_diff y hy with rfl | rfl | rfl
            · simp
            · exact absurd hy hy01
            · exact absurd hy h3
          have := Finset.card_le_card hsub; simp at this; omega
        have hy0B : y0 ∈ B := ((hS_mem 4 y0).mp hy0).1
        have hy03B : y0 + 3 ∈ B := ((hS_mem 4 _).mp hy03).1
        have hy04A : y0 + 4 ∈ A := ((hS_mem 4 y0).mp hy0).2
        have hy07A : y0 + 7 ∈ A := by convert ((hS_mem 4 _).mp hy03).2 using 1; norm_num; ring
        have hS2_sub : S 2 ⊆ {y0 + 2, y0 + 3} := by
          intro x hx
          have h1 := hS_win 4 2 (by omega) (by omega) rfl y0 hy0 x hx
          have h2 := hS_win 4 2 (by omega) (by omega) rfl (y0 + 3) hy03 x hx
          simp only [show (2 - 1 : ℕ) = 1 by omega, Nat.cast_one] at h1 h2
          -- h1: (x - y0 + 1).val < 5; h2: (x - y0 - 2).val < 5!
          have hsub : (x - y0 + 1).val = (x - (y0 + 3) + 1).val + 3 ∨
              (x - (y0 + 3) + 1).val + 3 = (x - y0 + 1).val + L := by
            have hadd : ((x - (y0 + 3) + 1) + 3).val = (x - y0 + 1).val := by congr 1; ring
            have h3v : (3 : ZMod L).val = 3 := by simpa using ZMod.val_natCast_of_lt (by omega : 3 < L)
            rw [ZMod.val_add, h3v] at hadd
            by_cases hsm : (x - (y0 + 3) + 1).val + 3 < L
            · left; rw [Nat.mod_eq_of_lt hsm] at hadd; exact hadd.symm
            · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
          have hv : (x - y0 + 1).val = 3 ∨ (x - y0 + 1).val = 4 := by omega
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hv with h3 | h4
          · left
            have e := zmod_eq_add_nat_of_val (x + 1) y0 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
          · right
            have e := zmod_eq_add_nat_of_val (x + 1) y0 4 (by omega) (by convert h4 using 2; ring)
            norm_num at e; linear_combination e
        have hy02_S2 : y0 + 2 ∈ S 2 := by
          by_contra h2
          have hsub : S 2 ⊆ {y0 + 3} := by
            intro x hx; have := hS2_sub hx; simp at this ⊢; rcases this with rfl | rfl
            · exact absurd hx h2
            · rfl
          have := Finset.card_le_card hsub; simp at this; omega
        have hy03_S2 : y0 + 3 ∈ S 2 := by
          by_contra h3
          have hsub : S 2 ⊆ {y0 + 2} := by
            intro x hx; have := hS2_sub hx; simp at this ⊢; rcases this with rfl | rfl
            · rfl
            · exact absurd hx h3
          have := Finset.card_le_card hsub; simp at this; omega
        have hy05A : y0 + 5 ∈ A := by convert ((hS_mem 2 _).mp hy03_S2).2 using 1; norm_num; ring
        have hy0_S5 : y0 ∈ S 5 := (hS_mem 5 y0).mpr ⟨hy0B, hy05A⟩
        have hy02_S3 : y0 + 2 ∈ S 3 := (hS_mem 3 _).mpr ⟨((hS_mem 2 _).mp hy02_S2).1, by convert hy05A using 1; norm_num; ring⟩
        refine ⟨1, 2, Or.inl rfl, Or.inl rfl, ?_⟩
        have hsub : S 1 ∪ S 2 ∪ S 3 ⊆ {y0 + 1, y0 + 2, y0 + 3} := by
          intro z hz
          rcases Finset.mem_union.mp hz with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · -- z ∈ S 1: by h15_diff with y0 ∈ S 5, z ∈ {y0+1, y0+2, y0+3}!
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases h15_diff z h1 y0 hy0_S5 with d1 | d2 | d3
              · left; simpa using zmod_eq_add_nat_of_val z y0 1 (by omega) d1
              · right; left; simpa using zmod_eq_add_nat_of_val z y0 2 (by omega) d2
              · right; right; simpa using zmod_eq_add_nat_of_val z y0 3 (by omega) d3
            · have := hS2_sub h2; simp at this ⊢; rcases this with rfl | rfl <;> simp
          · -- z ∈ S 3: by hS3_sub with y0+2 ∈ S 3, (z - y0).val < 5; z=y0 forbidden (y0+3, y0+7 ∈ A), z=y0+4 forbidden (y0, y0+4 ∈ B)!
            have hw := hS3_sub (y0 + 2) hy02_S3 z h3
            have hw' : (z - y0).val < 5 := by convert hw using 2; ring
            have hne0 : (z - y0).val ≠ 0 := fun h0 => by
              have ez : z = y0 := by simpa using zmod_eq_add_nat_of_val z y0 0 (by omega) h0
              exact hno4A (y0 + 3) (by convert ((hS_mem 3 z).mp h3).2 using 1; rw [ez]; norm_num) (by convert hy07A using 1; ring)
            have hne4 : (z - y0).val ≠ 4 := fun h4 => by
              have ez : z = y0 + 4 := by simpa using zmod_eq_add_nat_of_val z y0 4 (by omega) h4
              exact hno4B y0 hy0B (ez ▸ ((hS_mem 3 z).mp h3).1)
            have : (z - y0).val = 1 ∨ (z - y0).val = 2 ∨ (z - y0).val = 3 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with d1 | d2 | d3
            · left; simpa using zmod_eq_add_nat_of_val z y0 1 (by omega) d1
            · right; left; simpa using zmod_eq_add_nat_of_val z y0 2 (by omega) d2
            · right; right; simpa using zmod_eq_add_nat_of_val z y0 3 (by omega) d3
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_three

/-- **Theorem P2 (`d >= 2`):** If `u ≠ v` outside `O` (`L >= 13`) share a common neighbor `w`
outside `O` (`u ~ w ~ v`, a `P_2` in `S`) and `G[U]` has no `C_{L-2}`, then
`3 * min(d(u, O), d(v, O)) <= L + 4`. -/
theorem thm_p2_pair_bound_4 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    3 * min A.card B.card ≤ L + 4 := by
  intro Afin Bfin
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  let Az := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u (f (toFin z)))
  let Bz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v (f (toFin z)))
  have hcard_eq : ∀ (z0 : V), ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card =
      ((Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))).card := by
    intro z0
    refine Finset.card_bij (fun (x : Fin L) _ => (x.val : ZMod L)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : toFin (x.val : ZMod L) = x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
      rwa [heq]
    · intro a _ b _ h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv
      exact Fin.ext hv
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨toFin z, hz, by simp [toFin]⟩
  have hAcard : Afin.card = Az.card := hcard_eq u
  have hBcard : Bfin.card = Bz.card := hcard_eq v
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have htoFin_sub : ∀ (z1 z2 : ZMod L), (toFin z1 - toFin z2).val = (z1 - z2).val := by
    intro z1 z2
    have h1 : toFin z1 = toFin z2 + ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by
      apply Fin.ext; dsimp only [toFin]; rw [Fin.val_add, ← ZMod.val_add]; congr 1; ring
    have h2 : toFin z1 - toFin z2 = ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by rw [h1]; abel
    rw [h2]
  have hno4 : ∀ (z0 : V), z0 ∈ U → (∀ j, f j ≠ z0) →
      let Wz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro z0 hzU hz_out Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx4).2
    have h4 : toFin (x + 4) = ⟨((toFin x).val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add x 4
    rw [h4] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hz_out (toFin x) 4 (by omega) (by omega) h1 h2
    rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno hcyc
  have hno6_dir : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → u0 ≠ w → w ≠ v0 →
      (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) → G.Adj u0 w → G.Adj w v0 →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au := by
    intro u0 v0 hu0 hv0 huv0 hu0w hwv0 hu0o hv0o h1w h2w Au Bv y hy
    have hv_y := (Finset.mem_filter.mp hy).2
    refine ⟨fun h6 => ?_, fun hm6 => ?_⟩
    · have hu_y6 := (Finset.mem_filter.mp h6).2
      have hadd6 : toFin (y + 6) = ⟨((toFin y).val + 6) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add y 6
      rw [hadd6] at hu_y6
      have hcyc := p2_detour_cycle (by omega) f hmem hadj v0 w u0 hv0 hwU hu0 huv0.symm hwv0.symm hu0w.symm
        hv0o hw_out hu0o h2w.symm h1w.symm (toFin y) 6 (by omega) (by omega) hv_y hu_y6
      rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno hcyc
    · have hu_ym6 := (Finset.mem_filter.mp hm6).2
      have hadd6 : toFin y = ⟨((toFin (y - 6)).val + 6) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
        have := htoFin_add (y - 6) 6; simp only [Nat.cast_ofNat, sub_add_cancel] at this; exact this
      rw [hadd6] at hv_y
      have hcyc := p2_detour_cycle (by omega) f hmem hadj u0 w v0 hu0 hwU hv0 huv0 hu0w hwv0
        hu0o hw_out hv0o h1w h2w (toFin (y - 6)) 6 (by omega) (by omega) hu_ym6 hv_y
      rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno hcyc
  have hcr_gen : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
    intro u0 v0 hu0 hv0 huv0 hu0_out hv0_out Au Bv k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A ⟨hlo, hhi⟩
    have hv1 := (Finset.mem_filter.mp hy1).2
    have hu1 := (Finset.mem_filter.mp hy1A).2
    have hv2 := (Finset.mem_filter.mp hy2).2
    have hu2 := (Finset.mem_filter.mp hy2A).2
    rw [htoFin_add] at hu1 hu2
    rw [← htoFin_sub] at hlo hhi
    exact hno (crossing_6_cycle (by omega) f hmem hadj u0 v0 hu0 hv0 huv0 hu0_out hv0_out
      k1 k2 hk1 hk2 hks (toFin y1) (toFin y2) hlo hhi hv1 hu1 hv2 hu2)
  -- Helper combining expansion + intersection bound on any oriented pair (Au, Bv)
  have hfinish : ∀ (Au Bv : Finset (ZMod L)),
      (∀ x ∈ Au, x + 4 ∉ Au) → (∀ y ∈ Bv, y + 4 ∉ Bv) →
      (∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au) →
      (Au.filter (fun x => x + 3 ∈ Au) = ∅ ∨
        ∃ x0 ∈ Au.filter (fun x => x + 3 ∈ Au),
          ∀ x ∈ Au.filter (fun x => x + 3 ∈ Au), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) →
      2 * Au.card + Bv.card ≤ L + 4 := by
    intro Au Bv h4A h4B h6 hH3 hcr
    obtain ⟨s1, s2, hs1, hs2, hinter⟩ := p2_min_P4_inter_le_3 hL_ge Au Bv h4A h4B h6 hcr
    have hexp := p2_shift_expansion_ge hL_ge Au h4A hH3 s1 s2 hs1 hs2
    let P := Au.image (fun a => a - (s1 : ZMod L)) ∪ Au.image (fun a => a - (s2 : ZMod L)) ∪
             Au.image (fun a => a - 3) ∪ Au.image (fun a => a - 6)
    have hBI_sub : Bv ∩ P ⊆
        Bv.filter (fun y => y + (s1 : ZMod L) ∈ Au) ∪
        Bv.filter (fun y => y + (s2 : ZMod L) ∈ Au) ∪
        Bv.filter (fun y => y + 3 ∈ Au) := by
      intro y hy
      obtain ⟨hyB, hyP⟩ := Finset.mem_inter.mp hy
      rcases Finset.mem_union.mp hyP with h123 | h6m
      · rcases Finset.mem_union.mp h123 with h12 | h3m
        · rcases Finset.mem_union.mp h12 with h1m | h2m
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h1m
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩))
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2m
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩))
        · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h3m
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩)
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h6m
        exact absurd (by convert ha using 1; linear_combination -hae) (h6 y hyB).1
    have hBI_le : (Bv ∩ P).card ≤ 3 := le_trans (Finset.card_le_card hBI_sub) hinter
    have hu := Finset.card_union_add_card_inter Bv P
    have hleL : (Bv ∪ P).card ≤ L := by have := Finset.card_le_univ (Bv ∪ P); rwa [ZMod.card] at this
    change 2 * Au.card ≤ P.card + 1 at hexp
    omega
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  by_cases hBemp : H3B = ∅
  · have h1 := hfinish Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out)
      (hno6_dir v u hvU huU huv.symm hwv.symm huw.symm hv_out hu_out hadj_wv.symm hadj_uw.symm)
      (Or.inl hBemp) (hcr_gen v u hvU huU huv.symm hv_out hu_out)
    omega
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hA_struct : H3A = ∅ ∨
        ∃ x0 ∈ H3A, ∀ x ∈ H3A, x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
      by_cases hAemp : H3A = ∅
      · exact Or.inl hAemp
      · right
        let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
        have hT_ne : T.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hAemp).image _
        have hT_sub : ∀ a ∈ T, a < 5 := by
          intro a ha
          simp only [T, Finset.mem_image] at ha
          obtain ⟨x, hx, rfl⟩ := ha
          have hnc : ¬ (3 ≤ (y0 - x).val ∧ (y0 - x).val ≤ L - 3) := by
            intro ⟨hlo, hhi⟩
            have hu1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            have hu2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
            have hv1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0).1).2
            have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0).2).2
            have h3eq : ∀ z : ZMod L, toFin (z + 3) = toFin z + 3 := by
              intro z; apply Fin.ext; dsimp only [toFin]
              have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
              have hf3 : (3 : Fin L).val = 3 := by change 3 % L = 3; exact Nat.mod_eq_of_lt (by omega)
              rw [ZMod.val_add, Fin.val_add, hz3, hf3]
            rw [h3eq] at hu2 hv2
            rw [← htoFin_sub] at hlo hhi
            exact hno (non_crossing_33_cycle (by omega) f hmem hadj u v huU hvU huv hu_out hv_out
              (toFin x) (toFin y0) hlo hhi hu1 hu2 hv1 hv2)
          have hlt := ZMod.val_lt (y0 - x)
          have hadd : ((x - y0 + 2).val + (y0 - x).val) % L = 2 := by
            rw [← ZMod.val_add, show (x - y0 + 2) + (y0 - x) = 2 by ring]
            simpa using zmod_val_small (L := L) 2 (by omega)
          have hlt1 := ZMod.val_lt (x - y0 + 2)
          have hcases := mod_eq_imp_sum hlt1 hlt (by omega) hadd
          omega
        have hT_no_adj : ∀ a ∈ T, ∀ b ∈ T, a < b → b - a ≠ 1 ∧ b - a ≠ 4 := by
          intro a ha b hb hab
          simp only [T, Finset.mem_image] at ha hb
          obtain ⟨x1, hx1, rfl⟩ := ha; obtain ⟨x2, hx2, rfl⟩ := hb
          have hx1A := (Finset.mem_filter.mp hx1).1
          have hx2A := (Finset.mem_filter.mp hx2).1
          have hx2_3A := (Finset.mem_filter.mp hx2).2
          have h1lt := hT_sub _ (Finset.mem_image.mpr ⟨x1, hx1, rfl⟩)
          have h2lt := hT_sub _ (Finset.mem_image.mpr ⟨x2, hx2, rfl⟩)
          refine ⟨fun h1 => ?_, fun h4 => ?_⟩
          · have hstep : x2 = x1 + 1 := by
              have : x2 - y0 + 2 = (x1 - y0 + 2) + 1 := (ZMod.val_injective L) (by
                rw [ZMod.val_add (x1 - y0 + 2) 1, ZMod.val_one'' (by omega : L ≠ 1), Nat.mod_eq_of_lt (by omega)]; omega)
              linear_combination this
            exact hno4 u huU hu_out x1 hx1A (by convert hx2_3A using 1; rw [hstep]; ring)
          · have hstep : x2 = x1 + 4 := by
              have : x2 - y0 + 2 = (x1 - y0 + 2) + 4 := (ZMod.val_injective L) (by
                have hz4 : (4 : ZMod L).val = 4 := by simpa using zmod_val_small (L := L) 4 (by omega)
                rw [ZMod.val_add (x1 - y0 + 2) 4, hz4, Nat.mod_eq_of_lt (by omega)]; omega)
              linear_combination this
            exact hno4 u huU hu_out x1 hx1A (hstep ▸ hx2A)
        let m0 := T.min' hT_ne
        have hm0_mem : m0 ∈ T := Finset.min'_mem T hT_ne
        obtain ⟨x0, hx0, hx0_eq⟩ := Finset.mem_image.mp hm0_mem
        refine ⟨x0, hx0, ?_⟩
        intro x hx
        have htx : (x - y0 + 2).val ∈ T := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hle : m0 ≤ (x - y0 + 2).val := Finset.min'_le T _ htx
        have hlt5 := hT_sub _ htx
        have hm5 := hT_sub _ hm0_mem
        by_cases heq : (x - y0 + 2).val = m0
        · left
          have : x - y0 + 2 = x0 - y0 + 2 := (ZMod.val_injective L) (heq.trans hx0_eq.symm)
          linear_combination this
        · have hno14 := hT_no_adj m0 hm0_mem _ htx (by omega)
          have hdiff : (x - y0 + 2).val - m0 = 2 ∨ (x - y0 + 2).val - m0 = 3 := by omega
          rcases hdiff with hd2 | hd3
          · right; left
            have : x - y0 + 2 = (x0 - y0 + 2) + 2 := (ZMod.val_injective L) (by
              have hz2 : (2 : ZMod L).val = 2 := by simpa using zmod_val_small (L := L) 2 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 2, hx0_eq, hz2, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
          · right; right
            have : x - y0 + 2 = (x0 - y0 + 2) + 3 := (ZMod.val_injective L) (by
              have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 3, hx0_eq, hz3, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
    have h1 := hfinish Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out)
      (hno6_dir u v huU hvU huv huw hwv hu_out hv_out hadj_uw hadj_wv)
      hA_struct (hcr_gen u v huU hvU huv hu_out hv_out)
    omega

/-- Compact Bellman-Ford potential on 8-bit sliding window `(a0,a1,a2,a3,b0,b1,b2,b3)` for `d >= 4` `P_2`. -/
private def p2d4Phi (s : ℕ) : ℤ :=
  match s with
  | 8 => 1 | 12 => 2 | 17 => 2 | 19 => 2 | 22 => 1 | 35 => 1 | 38 => 3 | 40 => 1
  | 44 => 3 | 49 => 2 | 50 => 1 | 51 => 4 | 52 => 1 | 54 => 4 | 67 => 1 | 68 => 2
  | 70 => 3 | 72 => 2 | 76 => 5 | 97 => 1 | 98 => 3 | 99 => 4 | 100 => 3 | 102 => 6
  | 104 => 3 | 108 => 6 | 128 => 1 | 130 => 1 | 132 => 2 | 134 => 3 | 136 => 4 | 140 => 5
  | 192 => 2 | 194 => 3 | 196 => 5 | 198 => 6 | 200 => 5 | 204 => 8
  | _ => 0

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private def p2d4State (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) : ℕ :=
  b2n a0 + 2 * b2n a1 + 4 * b2n a2 + 8 * b2n a3 +
  16 * b2n b0 + 32 * b2n b1 + 64 * b2n b2 + 128 * b2n b3

private lemma p2d4_step_check :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 a4 b4 : Bool,
      (!(a0 && a2) && !(a1 && a3) && !(a0 && a3) && !(a2 && a4) && !(a1 && a4) &&
       !(b0 && b2) && !(b1 && b3) && !(b0 && b3) && !(b2 && b4) && !(b1 && b4) &&
       !(a0 && b3) && !(b0 && a3) && !(a1 && b4) && !(a0 && b4) && !(b1 && a4) && !(b0 && a4)) = true →
      3 * ((b2n a4 : ℤ) + (b2n b4 : ℤ)) - 2 ≤
        p2d4Phi (p2d4State a1 a2 a3 a4 b1 b2 b3 b4) - p2d4Phi (p2d4State a0 a1 a2 a3 b0 b1 b2 b3) := by
  decide

/-- **Theorem P2 (`d >= 4`, zero error term!):** If `u ≠ v` outside `O` (`L >= 11` odd) share a common
neighbor `w` outside `O` and `G[U]` has neither `C_{L-2}` nor `C_{L-4}`, then
`3 * (d(u, O) + d(v, O)) <= 2 * L` (hence `3 * min(d(u, O), d(v, O)) <= L`). -/
theorem thm_p2_d4_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 11 ≤ L) (hL_odd : Odd L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hno4c : ¬ (cycleGraph (L - 4) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    3 * (A.card + B.card) ≤ 2 * L := by
  intro Afin Bfin
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  -- Doubling map t ↦ 2 * t on ZMod L is a bijection because L is odd!
  have h2_inv : ∃ inv2 : ZMod L, 2 * inv2 = 1 := by
    rcases hL_odd with ⟨m, rfl⟩
    refine ⟨((m + 1 : ℕ) : ZMod (2 * m + 1)), ?_⟩
    have h1 : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
        (((2 * m + 1) + 1 : ℕ) : ZMod (2 * m + 1)) := by push_cast; ring
    rw [h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  obtain ⟨inv2, hinv2⟩ := h2_inv
  let dbl : ZMod L ≃ ZMod L :=
    { toFun := fun t => 2 * t
      invFun := fun t => inv2 * t
      left_inv := fun t => by calc inv2 * (2 * t) = (2 * inv2) * t := by ring
        _ = 1 * t := by rw [hinv2]
        _ = t := one_mul t
      right_inv := fun t => by calc 2 * (inv2 * t) = (2 * inv2) * t := by ring
        _ = 1 * t := by rw [hinv2]
        _ = t := one_mul t }
  let aB : ZMod L → Bool := fun t => decide (G.Adj u (f (toFin (2 * t))))
  let bB : ZMod L → Bool := fun t => decide (G.Adj v (f (toFin (2 * t))))
  have hno_self : ∀ (z0 : V) (hzU : z0 ∈ U) (hzo : ∀ j, f j ≠ z0) (s : ℕ),
      (s = 4 ∨ s = 6) → ∀ z : ZMod L, ¬ (G.Adj z0 (f (toFin z)) ∧ G.Adj z0 (f (toFin (z + (s : ZMod L))))) := by
    intro z0 hzU hzo s hs z ⟨h1, h2⟩
    rw [htoFin_add] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hzo (toFin z) s (by omega) (by omega) h1 h2
    rcases hs with rfl | rfl
    · rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno2 hcyc
    · rw [show L - 6 + 2 = L - 4 by omega] at hcyc; exact hno4c hcyc
  have hno_cross : ∀ (s : ℕ), (s = 6 ∨ s = 8) → ∀ z : ZMod L,
      ¬ (G.Adj u (f (toFin z)) ∧ G.Adj v (f (toFin (z + (s : ZMod L))))) ∧
      ¬ (G.Adj v (f (toFin z)) ∧ G.Adj u (f (toFin (z + (s : ZMod L))))) := by
    intro s hs z
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj u w v huU hwU hvU huv huw hwv
        hu_out hw_out hv_out hadj_uw hadj_wv (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4c hcyc
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj v w u hvU hwU huU huv.symm hwv.symm huw.symm
        hv_out hw_out hu_out hadj_wv.symm hadj_uw.symm (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4c hcyc
  have hstep : ∀ t : ZMod L,
      3 * ((b2n (aB (t + 4)) : ℤ) + (b2n (bB (t + 4)) : ℤ)) - 2 ≤
        p2d4Phi (p2d4State (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4))
                           (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4))) -
        p2d4Phi (p2d4State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3))
                           (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3))) := by
    intro t
    apply p2d4_step_check
    have ha_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3) → !(aB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [aB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj u (f (toFin (2 * x))) := by
        by_contra hn; simp [hn] at h
      have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by
        by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl
      · exact hno_self u huU hu_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self u huU hu_out 6 (Or.inr rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hb_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3) → !(bB x && bB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [bB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
      have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl
      · exact hno_self v hvU hv_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self v hvU hv_out 6 (Or.inr rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hab_step : ∀ (x : ZMod L) (d : ℕ), (d = 3 ∨ d = 4) →
        !(aB x && bB (x + (d : ZMod L))) = true ∧ !(bB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      constructor
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj u (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr rfl) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr rfl) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have c1 : !(aB t && aB (t + 2)) = true := by simpa using ha_step t 2 (Or.inl rfl)
    have c2 : !(aB (t + 1) && aB (t + 3)) = true := by
      have h := ha_step (t + 1) 2 (Or.inl rfl)
      rwa [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h
    have c3 : !(aB t && aB (t + 3)) = true := by simpa using ha_step t 3 (Or.inr rfl)
    have c4 : !(aB (t + 2) && aB (t + 4)) = true := by
      have h := ha_step (t + 2) 2 (Or.inl rfl)
      rwa [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c5 : !(aB (t + 1) && aB (t + 4)) = true := by
      have h := ha_step (t + 1) 3 (Or.inr rfl)
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c6 : !(bB t && bB (t + 2)) = true := by simpa using hb_step t 2 (Or.inl rfl)
    have c7 : !(bB (t + 1) && bB (t + 3)) = true := by
      have h := hb_step (t + 1) 2 (Or.inl rfl)
      rwa [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h
    have c8 : !(bB t && bB (t + 3)) = true := by simpa using hb_step t 3 (Or.inr rfl)
    have c9 : !(bB (t + 2) && bB (t + 4)) = true := by
      have h := hb_step (t + 2) 2 (Or.inl rfl)
      rwa [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c10 : !(bB (t + 1) && bB (t + 4)) = true := by
      have h := hb_step (t + 1) 3 (Or.inr rfl)
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c11 : !(aB t && bB (t + 3)) = true := by simpa using (hab_step t 3 (Or.inl rfl)).1
    have c12 : !(bB t && aB (t + 3)) = true := by simpa using (hab_step t 3 (Or.inl rfl)).2
    have c13 : !(aB (t + 1) && bB (t + 4)) = true := by
      have h := (hab_step (t + 1) 3 (Or.inl rfl)).1
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c14 : !(aB t && bB (t + 4)) = true := by simpa using (hab_step t 4 (Or.inr rfl)).1
    have c15 : !(bB (t + 1) && aB (t + 4)) = true := by
      have h := (hab_step (t + 1) 3 (Or.inl rfl)).2
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c16 : !(bB t && aB (t + 4)) = true := by simpa using (hab_step t 4 (Or.inr rfl)).2
    simp only [Bool.decide_eq_true] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]; rfl
  let Φ : ZMod L → ℤ := fun t =>
    p2d4Phi (p2d4State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3))
                       (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)))
  have hsum_le : ∑ t : ZMod L, (3 * ((b2n (aB (t + 4)) : ℤ) + (b2n (bB (t + 4)) : ℤ)) - 2) ≤
      ∑ t : ZMod L, (Φ (t + 1) - Φ t) := by
    refine Finset.sum_le_sum (fun t _ => ?_)
    have h := hstep t
    dsimp only [Φ]
    have e1 : t + 1 + 1 = t + 2 := by ring
    have e2 : t + 1 + 2 = t + 3 := by ring
    have e3 : t + 1 + 3 = t + 4 := by ring
    rw [e1, e2, e3]; exact h
  have htele : ∑ t : ZMod L, (Φ (t + 1) - Φ t) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ t : ZMod L, Φ (t + 1) = ∑ t : ZMod L, Φ t :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
    rw [hshift, sub_self]
  have hsum_card : ∀ (z0 : V), (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 4)))))) : ℤ)) =
      (((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card : ℤ) := by
    intro z0
    have hshift : (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 4)))))) : ℤ)) =
        ∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * t))))) : ℤ) :=
      Fintype.sum_equiv (Equiv.addRight (4 : ZMod L)) _ _ (fun _ => rfl)
    rw [hshift]
    have hdbl : (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * t))))) : ℤ)) =
        ∑ z : ZMod L, (b2n (decide (G.Adj z0 (f (toFin z)))) : ℤ) :=
      Fintype.sum_equiv dbl _ _ (fun _ => rfl)
    rw [hdbl]
    let toFinEquiv : ZMod L ≃ Fin L :=
      { toFun := toFin
        invFun := fun x => (x.val : ZMod L)
        left_inv := fun z => ZMod.natCast_zmod_val z
        right_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt) }
    have hfin : (∑ z : ZMod L, (b2n (decide (G.Adj z0 (f (toFin z)))) : ℤ)) =
        ∑ x : Fin L, (b2n (decide (G.Adj z0 (f x))) : ℤ) :=
      Fintype.sum_equiv toFinEquiv _ _ (fun _ => rfl)
    rw [hfin]
    have hite : ∀ x : Fin L, (b2n (decide (G.Adj z0 (f x))) : ℤ) = if G.Adj z0 (f x) then 1 else 0 := by
      intro x; by_cases h : G.Adj z0 (f x) <;> simp [b2n, h]
    simp_rw [hite, Finset.sum_boole]
  rw [htele, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card] at hsum_le
  have hAeq := hsum_card u
  have hBeq := hsum_card v
  dsimp only [aB, bB] at hsum_le
  rw [hAeq, hBeq] at hsum_le
  simp only [nsmul_eq_mul] at hsum_le
  zify; linarith

end OddCycleLibC1

namespace OddProofP2Oracle

open SimpleGraph Finset


private lemma copy_univ_iff_local {V : Type*} {G : SimpleGraph V} {L : ℕ} :
    SimpleGraph.cycleGraph L ⊑ G.induce (Set.univ : Set V) ↔ SimpleGraph.cycleGraph L ⊑ G := by
  constructor
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => (c x).val, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => ⟨c x, Set.mem_univ _⟩, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (congrArg Subtype.val h)⟩⟩

private def fin_emb_cast {V : Type*} {L L' : ℕ} (h : L = L') (f : Fin L ↪ V) : Fin L' ↪ V :=
  ⟨fun i => f ⟨i.val, h ▸ i.isLt⟩, fun a b hab => Fin.ext (congrArg (Fin.val : Fin L → ℕ) (f.injective hab))⟩


lemma solve_p2 : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro n m hn hodd hm_lo hm_hi G _ L1 hne1 f1 hL1_lo hL1_hi hL1_odd hf1 hmin1 u w v huO hwO hvO huv huw hwv
  have hu_out : ∀ j : Fin L1, f1 j ≠ u := fun j hj => huO ⟨j, hj⟩
  have hw_out : ∀ j : Fin L1, f1 j ≠ w := fun j hj => hwO ⟨j, hj⟩
  have hv_out : ∀ j : Fin L1, f1 j ≠ v := fun j hj => hvO ⟨j, hj⟩
  have hne_uw : u ≠ w := G.ne_of_adj huw
  have hne_wv : w ≠ v := G.ne_of_adj hwv
  have hno2 : ¬ (cycleGraph (L1 - 2) ⊑ G.induce (Set.univ : Set (Fin m))) := by
    intro hc
    refine hmin1 (L1 - 2) (by omega) (by omega) ?_ (copy_univ_iff_local.mp hc)
    rcases hL1_odd with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · exact @OddCycleLibC1.thm_p2_pair_bound_4 _ G _ Set.univ L1 hne1 (by omega) f1
      (fun _ => Set.mem_univ _) hf1 hno2 u w v (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      huv hne_uw hne_wv hu_out hw_out hv_out huw hwv
  · intro hL4
    have hno4 : ¬ (cycleGraph (L1 - 4) ⊑ G.induce (Set.univ : Set (Fin m))) := by
      intro hc
      refine hmin1 (L1 - 4) (by omega) (by omega) ?_ (copy_univ_iff_local.mp hc)
      rcases hL1_odd with ⟨j, hj⟩; exact ⟨j - 2, by omega⟩
    exact @OddCycleLibC1.thm_p2_d4_bound _ G _ Set.univ L1 hne1 (by omega) hL1_odd f1
      (fun _ => Set.mem_univ _) hf1 hno2 hno4 u w v (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      huv hne_uw hne_wv hu_out hw_out hv_out huw hwv

end OddProofP2Oracle

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OddProofP2Oracle.solve_p2
