import OMAReductions.R_mo_324422_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Hall.Finite

private lemma bipartite_double_count {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (hST : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ T) :
    ∑ u ∈ S, G.degree u ≤ ∑ v ∈ T, G.degree v := by
  classical
  calc ∑ u ∈ S, G.degree u
      = ∑ u ∈ S, (T.filter (G.Adj u)).card := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext v
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => ⟨hST u hu v h, h⟩, fun h => h.2⟩
    _ = ∑ u ∈ S, ∑ v ∈ T, if G.Adj u v then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
    _ = ∑ v ∈ T, ∑ u ∈ S, if G.Adj u v then 1 else 0 := Finset.sum_comm
    _ = ∑ v ∈ T, (S.filter (G.Adj v)).card := by
          refine Finset.sum_congr rfl fun v _ => by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun u _ => by
              simp only [G.adj_comm]
    _ ≤ ∑ v ∈ T, G.degree v := by
          have hle_sum : ∀ U : Finset V,
              ∑ v ∈ U, (S.filter (G.Adj v)).card ≤ ∑ v ∈ U, G.degree v := by
            intro U
            induction U using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              refine Nat.add_le_add ?_ ih
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card fun u hu => by
                simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu ⊢
                exact hu.2
          exact hle_sum T

private lemma exists_perfect_matching {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (col : V → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (hreg : G.IsRegularOfDegree (Δ + 1)) :
    ∃ mate : V → V, (∀ v, G.Adj v (mate v)) ∧ ∀ v, mate (mate v) = v := by
  classical
  let A := {v : V // col v = false}
  let B := {v : V // col v = true}
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion fun a => G.neighborFinset a.1).card := by
    intro s
    have hle := bipartite_double_count G (s.image Subtype.val)
      (s.biUnion fun a => G.neighborFinset a.1) (by
        intro u hu v huv
        rw [Finset.mem_image] at hu
        obtain ⟨a, ha, rfl⟩ := hu
        rw [Finset.mem_biUnion]
        exact ⟨a, ha, (SimpleGraph.mem_neighborFinset G a.1 v).mpr huv⟩)
    simp only [hreg.degree_eq, Finset.sum_const, smul_eq_mul,
      Finset.card_image_of_injective _ Subtype.coe_injective] at hle
    exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using hle) (Nat.succ_pos Δ)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun a : A => G.neighborFinset a.1)).mp hall
  have hf_adj : ∀ a : A, G.Adj a.1 (f a) := fun a =>
    (SimpleGraph.mem_neighborFinset G a.1 (f a)).mp (hf_mem a)
  have hf_col : ∀ a : A, col (f a) = true := by
    intro a
    have h := hcol a.1 (f a) (hf_adj a)
    rw [a.2] at h
    cases hc : col (f a) <;> simp_all
  let f' : A → B := fun a => ⟨f a, hf_col a⟩
  have hf'_inj : Function.Injective f' := fun a₁ a₂ h => hf_inj (congrArg Subtype.val h)
  have hcard_eq : Fintype.card A = Fintype.card B := by
    let SA : Finset V := Finset.univ.filter (fun v => col v = false)
    let SB : Finset V := Finset.univ.filter (fun v => col v = true)
    have hAB : SA.card ≤ SB.card := by
      have h := bipartite_double_count G SA SB (by
        intro u hu v huv
        simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hc := hcol u v huv
        rw [hu] at hc
        cases hcv : col v <;> simp_all)
      simp only [hreg.degree_eq, Finset.sum_const, smul_eq_mul] at h
      exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using h) (Nat.succ_pos Δ)
    have hBA : SB.card ≤ SA.card := by
      have h := bipartite_double_count G SB SA (by
        intro u hu v huv
        simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hc := hcol u v huv
        rw [hu] at hc
        cases hcv : col v <;> simp_all)
      simp only [hreg.degree_eq, Finset.sum_const, smul_eq_mul] at h
      exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using h) (Nat.succ_pos Δ)
    have hSA : Fintype.card A = SA.card := Fintype.card_subtype _
    have hSB : Fintype.card B = SB.card := Fintype.card_subtype _
    omega
  have hf'_bij : Function.Bijective f' :=
    (Fintype.bijective_iff_injective_and_card f').mpr ⟨hf'_inj, hcard_eq⟩
  let e : A ≃ B := Equiv.ofBijective f' hf'_bij
  let mate : V → V := fun v =>
    if h : col v = false then (e ⟨v, h⟩).1
    else (e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩).1
  refine ⟨mate, ?_, ?_⟩
  · intro v
    by_cases h : col v = false
    · have hm : mate v = (e ⟨v, h⟩).1 := dif_pos h
      rw [hm]
      exact hf_adj ⟨v, h⟩
    · have hm : mate v = (e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩).1 := dif_neg h
      rw [hm]
      have h2 := hf_adj (e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩)
      have heq : (e (e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩)).1 = v :=
        congrArg Subtype.val (e.apply_symm_apply _)
      change G.Adj (e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩).1
        (e (e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩)).1 at h2
      rw [heq] at h2
      exact h2.symm
  · intro v
    by_cases h : col v = false
    · have hm : mate v = (e ⟨v, h⟩).1 := dif_pos h
      rw [hm]
      have ht : col (e ⟨v, h⟩).1 = true := (e ⟨v, h⟩).2
      have hnf : ¬ col (e ⟨v, h⟩).1 = false := by rw [ht]; decide
      have hm2 : mate (e ⟨v, h⟩).1 =
          (e.symm ⟨(e ⟨v, h⟩).1, Bool.eq_true_of_not_eq_false hnf⟩).1 := dif_neg hnf
      rw [hm2]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨v, h⟩)
    · have hm : mate v = (e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩).1 := dif_neg h
      rw [hm]
      have hf : col (e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩).1 = false :=
        (e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩).2
      have hm2 : mate (e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩).1 =
          (e ⟨(e.symm ⟨v, Bool.eq_true_of_not_eq_false h⟩).1, hf⟩).1 := dif_pos hf
      rw [hm2]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨v, Bool.eq_true_of_not_eq_false h⟩)

private lemma konig_bipartite (Δ : ℕ) :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (col : V → Bool), (∀ u v, G.Adj u v → col u ≠ col v) →
      G.IsRegularOfDegree Δ →
      ∃ c : Sym2 V → Fin (Δ + 2),
        (∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
          (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) ∧
        ∀ e ∈ G.edgeSet, (c e).val < Δ := by
  induction Δ with
  | zero =>
    intro V _ G _ col _ hreg
    refine ⟨fun _ => ⟨0, by omega⟩, ?_, ?_⟩
    · intro e _ he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hpos : 0 < G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
          exact ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr he⟩
        have h0 : G.degree u = 0 := hreg u
        omega
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hpos : 0 < G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
          exact ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr he⟩
        have h0 : G.degree u = 0 := hreg u
        omega
  | succ Δ ih =>
    intro V _ G _ col hcol hreg
    classical
    obtain ⟨mate, hmate_adj, hmate_invol⟩ := exists_perfect_matching G Δ col hcol hreg
    let G' : SimpleGraph V := {
      Adj u v := G.Adj u v ∧ v ≠ mate u
      symm := ⟨fun u v ⟨huv, hne⟩ => ⟨huv.symm, fun heq => hne (by
        rw [heq, hmate_invol])⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => h.ne rfl⟩
    }
    have hreg' : G'.IsRegularOfDegree Δ := by
      intro u
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : G'.neighborFinset u = (G.neighborFinset u).erase (mate u) := by
        ext v
        simp only [G', SimpleGraph.mem_neighborFinset, Finset.mem_erase, and_comm]
      rw [hsub, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u (mate u)).mpr (hmate_adj u)),
        SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      omega
    have hcol' : ∀ u v, G'.Adj u v → col u ≠ col v := fun u v h => hcol u v h.1
    obtain ⟨c', hc'_prop, hc'_bound⟩ := ih G' col hcol' hreg'
    let isM (e : Sym2 V) : Prop := ∃ v, e = s(v, mate v)
    have hmem_isM {e : Sym2 V} {v : V} (hm : isM e) (hv : v ∈ e) : e = s(v, mate v) := by
      obtain ⟨w, rfl⟩ := hm
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · rfl
      · rw [hmate_invol, Sym2.eq_swap]
    have hG'_of_notM {e : Sym2 V} (he : e ∈ G.edgeSet) (hn : ¬ isM e) : e ∈ G'.edgeSet := by
      induction e using Sym2.inductionOn with
      | _ u v =>
        refine ⟨he, fun h => hn ⟨u, ?_⟩⟩
        change v = mate u at h
        rw [h]
    let c (e : Sym2 V) : Fin (Δ + 1 + 2) :=
      if isM e then ⟨Δ, by omega⟩
      else ⟨(c' e).val, by have := (c' e).isLt; omega⟩
    refine ⟨c, ?_, ?_⟩
    · intro e f he hf hne ⟨v, hve, hvf⟩ heq
      by_cases hme : isM e <;> by_cases hmf : isM f
      · exact hne ((hmem_isM hme hve).trans (hmem_isM hmf hvf).symm)
      · have hval : Δ = (c' f).val := by
          have := congrArg Fin.val heq
          simpa [c, hme, hmf] using this
        have hlt := hc'_bound f (hG'_of_notM hf hmf)
        omega
      · have hval : (c' e).val = Δ := by
          have := congrArg Fin.val heq
          simpa [c, hme, hmf] using this
        have hlt := hc'_bound e (hG'_of_notM he hme)
        omega
      · have hval : (c' e).val = (c' f).val := by
          have := congrArg Fin.val heq
          simpa [c, hme, hmf] using this
        exact hc'_prop e f (hG'_of_notM he hme) (hG'_of_notM hf hmf) hne ⟨v, hve, hvf⟩
          (Fin.ext hval)
    · intro e he
      by_cases hme : isM e
      · simp only [c, hme, ↓reduceIte]
        omega
      · simp only [c, hme, ↓reduceIte]
        have := hc'_bound e (hG'_of_notM he hme)
        omega

theorem OMA.solution : OMA.R_mo_324422_R1_H2_R1.H1 := by
  intro V _ G _ Δ hreg _ hbip
  obtain ⟨a⟩ := hbip
  let col : V → Bool := fun v => decide ((a v).val = 1)
  have hcol : ∀ u v, G.Adj u v → col u ≠ col v := by
    intro u v huv heq
    apply a.valid huv
    apply Fin.ext
    have hu := (a u).isLt
    have hv := (a v).isLt
    have : ((a u).val = 1) ↔ ((a v).val = 1) := by
      simpa [col] using congrArg (· = true) heq
    omega
  exact konig_bipartite Δ G col hcol hreg
