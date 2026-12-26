import FormalConjectures.ErdosProblems.«626»

-- Reduction Erdos626.erdos_626.variants.h_even_conjecture.R3 of Erdős Problem 626 — h even conjecture
-- Credit: @Ethant35

/-!
# Short cycles and binary edge labels

Author: Ethan

The lower bound follows by a simultaneous choice of one side of each label.
The upper bound follows by greedy colouring from a minimum degree obstruction.
-/

namespace OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3

open SimpleGraph Finset Filter
open Classical

/-- The finite Moore bound in the form needed for greedy colouring.
If all the degrees in T exceed d, a tree of depth k should give more than d^k vertices. -/
def H1 : Prop :=
  ∀ k n d : ℕ, 1 ≤ k → n ≤ d ^ k → ∀ G : SimpleGraph (Fin n),
    ((2 * k : ℕ) : ℕ∞) < G.egirth → ∀ T : Finset (Fin n), T.Nonempty →
      ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ d

/-- A labelled host. Each edge asks for a particular side of one binary choice.
Every short cycle makes conflicting requests. Each t-set sees at least B
different choices, enough to cover all t-sets by a union bound. -/
def H2 : Prop :=
  ∀ m : ℕ, Even m → 4 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ r t B : ℕ, 0 < t ∧ B ≤ r ∧ n.choose t < 2 ^ B ∧
      (n : ℝ) ^ (2 / ((m : ℝ) + 2) - ε) * t ≤ n ∧
    ∃ (G : SimpleGraph (Fin n)) (key : Sym2 (Fin n) → Fin r) (side : Sym2 (Fin n) → Bool),
      (∀ v (w : G.Walk v v), w.IsCycle → w.length ≤ m →
        ∃ e ∈ w.edges, ∃ f ∈ w.edges, key e = key f ∧ side e ≠ side f) ∧
      (∀ S : Finset (Fin n), S.card = t →
        ∃ I : Finset (Fin r), I.card = B ∧ ∀ i ∈ I,
          ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ key s(u, v) = i)

/-- The bad assignments for a fixed set agree on all its witnessed coordinates.
Restricting to the other coordinates is therefore injective. -/
lemma restriction_bound {r : ℕ} (I : Finset (Fin r)) (D : Finset (Fin r → Bool))
    (h : ∀ a ∈ D, ∀ b ∈ D, ∀ i ∈ I, a i = b i) :
    D.card ≤ 2 ^ (r - I.card) := by
  let restrict : ↥D → (↥(Iᶜ) → Bool) := fun a i => a.val i.val
  have hinj : Function.Injective restrict := by
    intro a b hab
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · exact h _ a.property _ b.property i hi
    · exact congrFun hab ⟨i, mem_compl.2 hi⟩
  simpa [Fintype.card_fun, Finset.card_compl] using Fintype.card_le_of_injective restrict hinj

lemma choose_sides {n r t B : ℕ} (G : SimpleGraph (Fin n))
    (key : Sym2 (Fin n) → Fin r) (side : Sym2 (Fin n) → Bool)
    (hB : B ≤ r) (hcount : n.choose t < 2 ^ B)
    (hspread : ∀ S : Finset (Fin n), S.card = t →
      ∃ I : Finset (Fin r), I.card = B ∧ ∀ i ∈ I,
        ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ key s(u, v) = i) :
    ∃ a : Fin r → Bool, ∀ S : Finset (Fin n), S.card = t →
      ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ a (key s(u, v)) = side s(u, v) := by
  let D (S : Finset (Fin n)) := univ.filter fun a : Fin r → Bool =>
    ¬ ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ a (key s(u, v)) = side s(u, v)
  let P := (univ : Finset (Fin n)).powersetCard t
  have hd (S : Finset (Fin n)) (hS : S ∈ P) : (D S).card ≤ 2 ^ (r - B) := by
    obtain ⟨I, hI, hhit⟩ := hspread S (mem_powersetCard.1 hS).2
    rw [← hI]
    apply restriction_bound I
    intro a ha b hb i hi
    obtain ⟨u, hu, v, hv, huv, hkey⟩ := hhit i hi
    have hne (z : Fin r → Bool) (hz : z ∈ D S) : z i ≠ side s(u, v) := by
      intro h
      exact (mem_filter.1 hz).2 ⟨u, hu, v, hv, huv, by rw [hkey, h]⟩
    have ha' := hne a ha
    have hb' := hne b hb
    revert ha' hb'
    cases a i <;> cases b i <;> cases side s(u, v) <;> decide
  have hu : (P.biUnion D).card < (univ : Finset (Fin r → Bool)).card := by
    calc
      _ ≤ ∑ S ∈ P, (D S).card := card_biUnion_le
      _ ≤ ∑ _S ∈ P, 2 ^ (r - B) := sum_le_sum hd
      _ = n.choose t * 2 ^ (r - B) := by simp [P, card_powersetCard]
      _ < 2 ^ B * 2 ^ (r - B) := Nat.mul_lt_mul_of_pos_right hcount (by positivity)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hB]; simp
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hu
  refine ⟨a, fun S hS => ?_⟩
  by_contra hbad
  exact ha (mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hS⟩,
    mem_filter.2 ⟨mem_univ _, hbad⟩⟩)

/-- In the selected spanning graph a short cycle would force a bit to take both values. -/
lemma select_graph {m n r t B : ℕ} (G : SimpleGraph (Fin n))
    (key : Sym2 (Fin n) → Fin r) (side : Sym2 (Fin n) → Bool)
    (hB : B ≤ r) (hcount : n.choose t < 2 ^ B)
    (hcycle : ∀ v (w : G.Walk v v), w.IsCycle → w.length ≤ m →
      ∃ e ∈ w.edges, ∃ f ∈ w.edges, key e = key f ∧ side e ≠ side f)
    (hspread : ∀ S : Finset (Fin n), S.card = t →
      ∃ I : Finset (Fin r), I.card = B ∧ ∀ i ∈ I,
        ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ key s(u, v) = i) :
    ∃ H : SimpleGraph (Fin n), (m : ℕ∞) < H.egirth ∧
      ∀ S : Finset (Fin n), S.card = t → ∃ u ∈ S, ∃ v ∈ S, H.Adj u v := by
  obtain ⟨a, ha⟩ := choose_sides G key side hB hcount hspread
  let H := fromEdgeSet {e | e ∈ G.edgeSet ∧ a (key e) = side e}
  have hsub : H ≤ G := by
    intro u v h
    exact (G.mem_edgeSet).1 ((fromEdgeSet_adj _).1 h).1.1
  have hside {e} (he : e ∈ H.edgeSet) : a (key e) = side e := by
    unfold H at he
    rw [edgeSet_fromEdgeSet] at he
    exact he.1.2
  refine ⟨H, ?_, ?_⟩
  · apply lt_of_lt_of_le (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self m))
    apply le_egirth.2
    intro v w hw
    apply ENat.natCast_le_natCast.2
    by_contra! hlen
    obtain ⟨e, he, f, hf, hef, hne⟩ :=
      hcycle v (w.mapLe hsub) (hw.mapLe hsub) (by simpa using Nat.le_of_lt_succ hlen)
    rw [Walk.edges_mapLe_eq_edges] at he hf
    exact hne ((hside (w.edges_subset_edgeSet he)).symm.trans
      ((congrArg a hef).trans (hside (w.edges_subset_edgeSet hf))))
  · intro S hS
    obtain ⟨u, hu, v, hv, huv, hbit⟩ := ha S hS
    exact ⟨u, hu, v, hv, (fromEdgeSet_adj _).2 ⟨⟨(G.mem_edgeSet).2 huv, hbit⟩, huv.ne⟩⟩

/-- A proper colouring has fewer than t vertices in every colour class. -/
lemma lower_from_hits {m n t : ℕ} (H : SimpleGraph (Fin n))
    (hg : (m : ℕ∞) < H.egirth)
    (hh : ∀ S : Finset (Fin n), S.card = t → ∃ u ∈ S, ∃ v ∈ S, H.Adj u v) :
    n ≤ Erdos626.h m n * t := by
  let c := H.chromaticNumber.toNat
  have hfin : H.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, H.colorable_of_fintype⟩
  have hc : H.chromaticNumber = (c : ℕ∞) := (ENat.natCast_toNat hfin).symm
  have hbound : c ≤ Erdos626.h m n := by
    unfold Erdos626.h
    refine le_csSup ⟨n, ?_⟩ ⟨H, hg, hc⟩
    rintro d ⟨G, _, hd⟩
    have h := G.chromaticNumber_le_card
    rw [hd, Fintype.card_fin] at h
    exact_mod_cast h
  obtain ⟨C⟩ : H.Colorable c := H.colorable_chromaticNumber_of_fintype
  have hsmall (i : Fin c) : (univ.filter (fun v => C v = i)).card ≤ t := by
    by_contra! h
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq h.le
    obtain ⟨u, hu, v, hv, huv⟩ := hh S hcard
    exact C.valid huv (((mem_filter.1 (hS hu)).2).trans (mem_filter.1 (hS hv)).2.symm)
  calc
    n = ∑ i : Fin c, (univ.filter (fun v => C v = i)).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    _ ≤ ∑ _i : Fin c, t := sum_le_sum fun i _ => hsmall i
    _ = c * t := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hbound

lemma lower (hh : H2) {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 / ((m : ℝ) + 2) - ε) ≤ Erdos626.h m n := by
  by_cases h4 : 4 ≤ m
  · filter_upwards [hh m hm h4 ε he] with n hn
    obtain ⟨r, t, B, ht, hB, hcount, hscale, G, key, side, hg, hs⟩ := hn
    obtain ⟨H, hH, hhit⟩ := select_graph G key side hB hcount hg hs
    apply (mul_le_mul_iff_left₀ (show 0 < (t : ℝ) by exact_mod_cast ht)).mp
    exact hscale.trans (by exact_mod_cast lower_from_hits H hH hhit)
  · obtain ⟨k, hk⟩ := hm
    have hm' : m = 2 := by omega
    rw [hm']
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Erdos626.h_of_le_two _ _ (by decide)]
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
      (show 2 / ((↑(2 : ℕ) : ℝ) + 2) - ε ≤ 1 by norm_num; linarith)

-- The low-degree greedy step follows the sparse case of GirthFleet.color_bound
-- by @senamakel in the merged proof of the odd bound, also used here:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos626.erdos_626.variants.h_even_conjecture.R1.H1.lean (via LTS Wiki)
lemma greedy {n d : ℕ} (G : SimpleGraph (Fin n))
    (hs : ∀ T : Finset (Fin n), T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ d) :
    G.Colorable (d + 1) := by
  have colour : ∀ T : Finset (Fin n), ∃ c : Fin n → Fin (d + 1),
      ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → c u ≠ c v := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      rcases T.eq_empty_or_nonempty with rfl | hT
      · exact ⟨fun _ => 0, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := hs T hT
      obtain ⟨c, hc⟩ := ih (T.erase v) (erase_ssubset hv)
      have hlt : ((T.filter (G.Adj v)).image c).card < (univ : Finset (Fin (d + 1))).card := by
        simpa only [card_univ, Fintype.card_fin] using
          Nat.lt_succ_of_le (card_image_le.trans hdeg)
      obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
      refine ⟨Function.update c v i, ?_⟩
      intro u hu w hw ha
      by_cases huv : u = v
      · subst u
        rw [Function.update_self, Function.update_of_ne ha.ne.symm]
        intro h
        exact hi (h.symm ▸ mem_image_of_mem c (mem_filter.2 ⟨hw, ha⟩))
      by_cases hwv : w = v
      · subst w
        rw [Function.update_self, Function.update_of_ne huv]
        intro h
        exact hi (h ▸ mem_image_of_mem c (mem_filter.2 ⟨hu, ha.symm⟩))
      rw [Function.update_of_ne huv, Function.update_of_ne hwv]
      exact hc u (mem_erase.2 ⟨huv, hu⟩) w (mem_erase.2 ⟨hwv, hw⟩) ha
  obtain ⟨c, hc⟩ := colour univ
  exact ⟨Coloring.mk c (fun {u v} h => hc u (mem_univ _) v (mem_univ _) h)⟩

lemma finite_upper (hh : H1) {k n d : ℕ} (hk : 1 ≤ k) (hn : n ≤ d ^ k) :
    Erdos626.h (2 * k) n ≤ d + 1 := by
  unfold Erdos626.h
  apply csSup_le'
  rintro c ⟨G, hg, hc⟩
  have hcol := (greedy G (hh k n d hk hn G hg)).chromaticNumber_le
  rw [hc] at hcol
  exact_mod_cast hcol

lemma upper (hh : H1) {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Erdos626.h m n : ℝ) ≤ (n : ℝ) ^ (2 / (m : ℝ) + ε) := by
  obtain ⟨k, hk⟩ := hm
  have hk1 : 1 ≤ k := by omega
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk1
  have hm' : m = 2 * k := by omega
  have heq : 2 / (m : ℝ) = 1 / (k : ℝ) := by
    rw [hm']
    push_cast
    field_simp
  have hlarge : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ≤ (n : ℝ) ^ ε :=
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [hlarge, eventually_ge_atTop 1] with n hε hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let x := (n : ℝ) ^ (1 / (k : ℝ))
  let d := ⌈x⌉₊
  have hx : 1 ≤ x := Real.one_le_rpow hn1 (by positivity)
  have hdx : x ≤ (d : ℝ) := Nat.le_ceil _
  have hd : n ≤ d ^ k := by
    have hp : x ^ k = (n : ℝ) := by
      unfold x
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, one_div, inv_mul_cancel₀ hk0.ne',
        Real.rpow_one]
    have hb := pow_le_pow_left₀ (show 0 ≤ x by linarith) hdx k
    rw [hp] at hb
    exact_mod_cast hb
  have hd' : (d : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  rw [heq, hm', Real.rpow_add hn0]
  calc
    (Erdos626.h (2 * k) n : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast finite_upper hh hk1 hd
    _ ≤ x * 3 := by linarith
    _ ≤ x * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hε (by linarith)

theorem main : H1 → H2 → type_of% @Erdos626.erdos_626.variants.h_even_conjecture := by
  intro hdeg hhost m hm hm2 ε he
  exact (lower hhost hm hm2 he).and (upper hdeg hm hm2 he)

end OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3
