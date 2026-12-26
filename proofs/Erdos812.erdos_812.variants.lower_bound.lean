import FormalConjectures.ErdosProblems.«812»

section
open Finset SimpleGraph

private def GR (v a b : ℕ) : Prop := ∀ G : SimpleGraph (Fin v), ¬(G.CliqueFree a ∧ Gᶜ.CliqueFree b)
private noncomputable def R (a b : ℕ) : ℕ := sInf {v | GR v a b}

private lemma key {v a : ℕ} {G : SimpleGraph (Fin v)} {c : Finset (Fin v) → Bool} {b : Bool}
    (h : ∀ x y, x ≠ y → (G.Adj x y ↔ c {x, y} = b)) {S : Finset (Fin v)} :
    G.IsNClique a S ↔ #S = a ∧ ∀ e ⊆ S, #e = 2 → c e = b := by
  rw [isNClique_iff, and_comm]
  refine and_congr_right fun _ => ⟨fun hc e he h2 => ?_, fun hc x hx y hy hxy =>
    (h x y hxy).2 (hc _ (insert_subset hx (singleton_subset_iff.2 hy)) (card_pair hxy))⟩
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
  exact (h x y hxy).1 (hc (he (by simp)) (he (by simp)) hxy)

private noncomputable def cG {v : ℕ} (G : SimpleGraph (Fin v)) (e : Finset (Fin v)) : Bool := by
  classical exact decide (G.IsClique (e : Set (Fin v)))

private lemma col {v : ℕ} (G : SimpleGraph (Fin v)) (b : Bool) :
    ∀ x y, x ≠ y → ((if b then G else Gᶜ).Adj x y ↔ cG G {x, y} = b) := by
  cases b <;> simp +contextual [cG, compl_adj]

private lemma ne (a b : ℕ) : {v | GR v a b}.Nonempty := ⟨(b + a).choose b, fun G ⟨h1, h2⟩ => by
  obtain ⟨S, -, hS, h⟩ | ⟨S, -, hS, h⟩ := Combinatorics.Diagonal.hasRamseyProperty_choose b a (cG G) univ (by simp)
  · exact h2 S ((key (col G false)).2 ⟨hS, h⟩)
  · exact h1 S ((key (col G true)).2 ⟨hS, h⟩)⟩

private lemma cLt {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : ℕ} (h1 : G.CliqueFree a) (h2 : Gᶜ.CliqueFree b) :
    Fintype.card V < R a b := by
  by_contra! h
  let e := (Fin.castLEEmb h).trans (Fintype.equivFin V).symm.toEmbedding
  exact Nat.sInf_mem (ne a b) (G.comap e) ⟨h1.comap (Embedding.comap e G).isContained, h2.comap (Embedding.complEquiv (Embedding.comap e G)).isContained⟩

private lemma rs (a b : ℕ) : R a b = R b a := congrArg sInf (Set.ext fun _ =>
  ⟨fun h G hG => h Gᶜ (by simpa [and_comm] using hG), fun h G hG => h Gᶜ (by simpa [and_comm] using hG)⟩)

private lemma hyp (n : ℕ) : Combinatorics.hypergraphRamsey 2 n = R n n := by
  classical
  refine congrArg sInf (Set.ext fun v => ⟨fun h G hG => ?_, fun h c => ?_⟩)
  · obtain ⟨S, hS, b, hb⟩ := h (cG G)
    cases b
    · exact hG.2 S ((key (col G false)).2 ⟨hS, hb⟩)
    · exact hG.1 S ((key (col G true)).2 ⟨hS, hb⟩)
  · have := h (fromRel fun x y => c {x, y})
    simp only [CliqueFree, not_and_or, not_forall, not_not] at this
    obtain ⟨S, hS⟩ | ⟨S, hS⟩ := this
    · have := (key (c := c) (b := true) fun x y hxy => by simp [hxy, pair_comm]).1 hS; exact ⟨S, this.1, true, this.2⟩
    · have := (key (c := c) (b := false) fun x y hxy => by simp [hxy, compl_adj, pair_comm]).1 hS; exact ⟨S, this.1, false, this.2⟩

private def arV {r : ℕ} (G : SimpleGraph (Fin r)) : SimpleGraph (Fin r ⊕ Fin 1) := (Gᶜ.sum ⊥)ᶜ

private lemma crit (k t : ℕ) (ht : 2 ≤ t) : ∃ (r : ℕ) (G : SimpleGraph (Fin r)) (i : Fin k ↪ Fin r),
    r + 1 = R (k + 2) t ∧ G.CliqueFree (k + 2) ∧ Gᶜ.CliqueFree t ∧ ∀ j z, j ≠ z → G.Adj (i j) (i z) := by
  have : 0 < R (k + 2) t := cLt (V := Fin 0) (G := ⊥) (cliqueFree_of_card_lt (by simp)) (cliqueFree_of_card_lt (by simp; omega))
  obtain ⟨G, hG, hGc⟩ : ∃ G : SimpleGraph (Fin (R (k + 2) t - 1)), G.CliqueFree (k + 2) ∧ Gᶜ.CliqueFree t := by
    simpa [GR] using Nat.notMem_of_lt_sInf (show R (k + 2) t - 1 < R (k + 2) t by omega)
  have hk : ¬G.CliqueFree k := fun h => by
    have r1 : (arV G).CliqueFree (k + 2) := fun S hS =>
      (h.mono (Nat.le_succ k)).mono (m := k + 1) (n := #S.toLeft) (by
        have := S.card_toLeft_add_card_toRight
        have : #S.toRight ≤ 1 := by simpa using card_le_univ S.toRight
        have := hS.card_eq; omega)
        S.toLeft ⟨fun x hx y hy hxy => by simpa [arV, compl_adj, hxy] using hS.isClique (mem_toLeft.1 hx) (mem_toLeft.1 hy) (by simpa using hxy), rfl⟩
    have r2 : (arV G)ᶜ.CliqueFree t := fun S hS => by
      have hr : S.toRight = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => by
        have := card_le_card (show S ⊆ {.inr x} from fun y hy => mem_singleton.2 (by by_contra hne; cases y <;> simpa [arV] using hS.isClique hy (mem_toRight.1 hx) hne))
        rw [hS.card_eq, card_singleton] at this; omega
      exact hGc S.toLeft ⟨fun x hx y hy hxy => by simpa [arV] using hS.isClique (mem_toLeft.1 hx) (mem_toLeft.1 hy) (by simpa using hxy),
        by simpa [hr, hS.card_eq] using S.card_toLeft_add_card_toRight⟩
    have := cLt r1 r2; simp at this; omega
  exact ⟨_, G, (topEmbeddingOfNotCliqueFree hk).toEmbedding, by omega, hG, hGc, fun _ _ h => (topEmbeddingOfNotCliqueFree hk).map_adj_iff.2 h⟩

private def en {k : ℕ} (G : SimpleGraph α) (i : Fin k ↪ α) : SimpleGraph (α ⊕ (Fin (k + 1) ⊕ Fin k)) where
  Adj a b := match a, b with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr (.inl b) | .inr (.inl b), .inl a => ∃ z : Fin k, a = i z ∧ b = z.castSucc
    | .inl a, .inr (.inr w) | .inr (.inr w), .inl a => G.Adj a (i w)
    | .inr (.inl b), .inr (.inl c) => b ≠ c
    | .inr (.inr w), .inr (.inr z) => w ≠ z
    | .inr (.inl b), .inr (.inr w) | .inr (.inr w), .inr (.inl b) => b ≠ w.castSucc
  symm := ⟨fun a b h => by rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> first | exact h | exact G.adj_symm h | exact Ne.symm h⟩
  loopless := ⟨by
    rintro (a | (b | w))
    · exact G.irrefl
    · exact fun h => h rfl
    · exact fun h => h rfl⟩

private lemma eCF {k : ℕ} (G : SimpleGraph α) (i : Fin k ↪ α) (hi : ∀ j z, j ≠ z → G.Adj (i j) (i z)) (hG : G.CliqueFree (k + 2)) :
    (en G i).CliqueFree (k + 2) := by
  classical
  rintro s ⟨hc, hsC⟩
  let A := s.toLeft; let B := s.toRight.toLeft; let W := s.toRight.toRight
  have hC : #A + #B + #W = k + 2 := by have := card_toLeft_add_card_toRight (u := s); have := card_toLeft_add_card_toRight (u := s.toRight); dsimp [A, B, W]; omega
  have mA {a} (ha : a ∈ A) : Sum.inl a ∈ s := mem_toLeft.1 ha
  have mB {b} (hb : b ∈ B) : Sum.inr (Sum.inl b) ∈ s := mem_toRight.1 (mem_toLeft.1 hb)
  have mW {w} (hw : w ∈ W) : Sum.inr (Sum.inr w) ∈ s := mem_toRight.1 (mem_toRight.1 hw)
  have hAB {a b} (ha : a ∈ A) (hb : b ∈ B) : ∃ z : Fin k, a = i z ∧ b = z.castSucc := hc (mA ha) (mB hb) (by simp)
  have hAW {a w} (ha : a ∈ A) (hw : w ∈ W) : G.Adj a (i w) := hc (mA ha) (mW hw) (by simp)
  have hBW {b w} (hb : b ∈ B) (hw : w ∈ W) : b ≠ w.castSucc := hc (mB hb) (mW hw) (by simp)
  by_cases hAn : A.Nonempty
  · by_cases hBn : B.Nonempty
    · obtain ⟨a, ha⟩ := hAn; obtain ⟨b, hb⟩ := hBn; obtain ⟨z, haz, hbz⟩ := hAB ha hb
      have hAc : #A ≤ 1 := by
        simpa using card_le_card (show A ⊆ {a} from fun a' ha' => by
          obtain ⟨j, haj, hbj⟩ := hAB ha' hb; exact mem_singleton.2 ((haj.trans (congrArg i (Fin.castSucc_injective _ (hbj.symm.trans hbz)))).trans haz.symm))
      have hBc : #B ≤ 1 := by
        simpa using card_le_card (show B ⊆ {b} from fun b' hb' => by
          obtain ⟨j, haj, hbj⟩ := hAB ha hb'; exact mem_singleton.2 ((hbj.trans (congrArg Fin.castSucc (i.injective (haj.symm.trans haz)))).trans hbz.symm))
      have hWc := card_le_univ (insert z W); rw [card_insert_of_notMem (fun hw => hBW hb hw hbz), Fintype.card_fin] at hWc; omega
    · have hBc : #B = 0 := card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hBn)
      have hDisj : Disjoint A (W.map i) := disjoint_left.2 fun a ha haw => by obtain ⟨w, hw, rfl⟩ := mem_map.1 haw; exact G.irrefl (hAW ha hw)
      refine hG (A ∪ W.map i) ⟨fun x hx y hy hne => ?_, by rw [card_union_of_disjoint hDisj, card_map]; omega⟩
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hc (mA hx) (mA hy) fun h => hne (Sum.inl.inj h)
      · obtain ⟨w, hw, rfl⟩ := mem_map.1 hy; exact hAW hx hw
      · obtain ⟨v, hv, rfl⟩ := mem_map.1 hx; exact G.adj_symm (hAW hy hv)
      · obtain ⟨v, _, rfl⟩ := mem_map.1 hx; obtain ⟨w, _, rfl⟩ := mem_map.1 hy; exact hi v w fun h => hne (congrArg i h)
  · have hAc : #A = 0 := card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hAn)
    have hDisj : Disjoint B (W.map Fin.castSuccEmb) := disjoint_left.2 fun b hb hbw => by obtain ⟨w, hw, rfl⟩ := mem_map.1 hbw; exact hBW hb hw rfl
    have hBWc := card_le_univ (B ∪ W.map Fin.castSuccEmb); rw [card_union_of_disjoint hDisj, card_map, Fintype.card_fin] at hBWc; omega

private lemma eCCF {k : ℕ} (G : SimpleGraph α) (i : Fin k ↪ α) {t : ℕ} (hG : Gᶜ.CliqueFree t) : (en G i)ᶜ.CliqueFree (t + 1) := by
  classical
  intro S hS
  let A := S.toLeft; let B := S.toRight.toLeft; let W := S.toRight.toRight
  have hcard : #A + #B + #W = t + 1 := by have := card_toLeft_add_card_toRight (u := S); have := card_toLeft_add_card_toRight (u := S.toRight); have := hS.card_eq; dsimp [A, B, W]; omega
  have mA {a} (ha : a ∈ A) : Sum.inl a ∈ S := by simpa [A] using ha
  have mB {b} (hb : b ∈ B) : Sum.inr (Sum.inl b) ∈ S := by simpa [B] using hb
  have mW {w} (hw : w ∈ W) : Sum.inr (Sum.inr w) ∈ S := by simpa [W] using hw
  have hA : Gᶜ.IsClique (A : Set α) := fun a ha a' ha' hne => (compl_adj G a a').2 ⟨hne, (hS.isClique (mA ha) (mA ha') (by simpa using hne)).2⟩
  have hB : #B ≤ 1 := card_le_one.2 fun b hb b' hb' => by by_contra hne; exact (hS.isClique (mB hb) (mB hb') (by simpa using hne)).2 hne
  have hW : #W ≤ 1 := card_le_one.2 fun w hw w' hw' => by by_contra hne; exact (hS.isClique (mW hw) (mW hw') (by simpa using hne)).2 hne
  have clt {U : Finset α} (hU : Gᶜ.IsClique (U : Set α)) : #U < t := by by_contra! h; exact hG.mono h U ⟨hU, rfl⟩
  have := clt hA
  obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < #B); obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < #W)
  have hbw : b = w.castSucc := not_not.1 (hS.isClique (mB hb) (mW hw) (by simp)).2
  have hnm : i w ∉ A := fun hi => (hS.isClique (mA hi) (mB hb) (by simp)).2 ⟨w, rfl, hbw⟩
  have hins : Gᶜ.IsClique (↑(insert (i w) A) : Set α) := by
    rw [coe_insert]; exact hA.insert fun a ha hne => (compl_adj G (i w) a).2 ⟨hne, fun hadj => (hS.isClique (mA ha) (mW hw) (by simp)).2 hadj.symm⟩
  have := clt hins; rw [card_insert_of_notMem hnm] at this; omega

theorem OMA.solution : type_of% @Erdos812.erdos_812.variants.lower_bound := fun n hn => by
  have step k t (ht : 2 ≤ t) : R (k + 2) t + (2 * k + 1) ≤ R (k + 2) (t + 1) := by
    obtain ⟨r, G, i, hr, hG, hGc, hi⟩ := crit k t ht
    have := cLt (eCF G i hi hG) (eCCF G i hGc); simp at this; omega
  have h₁ := step (n - 2) n hn; have h₂ := step (n - 1) n hn
  rw [show n - 2 + 2 = n by omega] at h₁; rw [show n - 1 + 2 = n + 1 by omega, rs] at h₂
  rw [hyp, hyp]; omega

end
