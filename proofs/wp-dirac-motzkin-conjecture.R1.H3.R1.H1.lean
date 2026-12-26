import OMAReductions.R_wp_dirac_motzkin_conjecture_R1_H3_R1

/-!
# Proof of Elementary Structural Regimes for Dirac-Motzkin (`n ≥ 26`)

Unconditionally proves `OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1.H1`, establishing
`S.card / 2 ≤ ordinaryLines S` for non-collinear planar point sets `S` with `26 ≤ S.card`
in all three elementary structural regimes:

1. **High-collinearity regime** (`S.card ≤ 2 * L.card` for some collinear `L ⊆ S`):
   take two points `p ≠ q` of `L`, let `M` be the points of `S` on the line `pq` and `R` the
   others (`1 ≤ r = R.card ≤ M.card`). For `u ∈ R`, each `w ∈ R.erase u` blocks at most one
   point of `M` (the lines `uw` and `pq` meet at most once), so at least `M.card + 1 - r` points
   `v ∈ M` give an ordinary pair `{v, u}`. These pairs are distinct, hence
   `ordinaryLines S ≥ r * (M.card + 1 - r) ≥ M.card ≥ S.card / 2`.
2. **Unique-rich-line regime** (all collinear triples of `S` lie on a single collinear `L ⊆ S`):
   pick `u ∈ S \ L`; every pair `{v, u}` with `v ∈ S.erase u` is ordinary, giving
   `ordinaryLines S ≥ S.card - 1 ≥ S.card / 2`.
3. **Sparse-collinearity regime** (`3 * T₃(S) + S.card / 2 ≤ S.card.choose 2`):
   every non-ordinary pair lies in `U.powersetCard 2` for some collinear triple `U`, so at least
   `S.card.choose 2 - 3 * T₃(S) ≥ S.card / 2` pairs are ordinary.
-/

namespace OMA.DiracMotzkinElementaryRegimes

open OMA.S_wp_dirac_motzkin_conjecture

variable {p q u v w r a b : EuclideanSpace ℝ (Fin 2)}

/-- A point `u` off the line `pq` is not collinear with two distinct points of that line. -/
lemma off_line (hu : u ∉ line[ℝ, p, q]) (hv : v ∈ line[ℝ, p, q]) (hr : r ∈ line[ℝ, p, q])
    (h : r ≠ v) : ¬Collinear ℝ {r, v, u} := fun hc =>
  hu (affineSpan_pair_le_of_mem_of_mem hr hv
    (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h))

/-- The line through `w` and a point `u` off the line `pq` meets that line at most once. -/
lemma meet_once (hu : u ∉ line[ℝ, p, q]) (hw : w ≠ u) (ha : a ∈ line[ℝ, p, q])
    (hb : b ∈ line[ℝ, p, q]) (h₁ : Collinear ℝ {w, a, u}) (h₂ : Collinear ℝ {w, b, u}) :
    a = b :=
  of_not_not fun h => off_line hu hb ha h (collinear_triple_of_mem_affineSpan_pair
    (h₁.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hw)
    (h₂.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hw)
    (right_mem_affineSpan_pair ..))

/-- A family of ordinary pairs of `S` has at most `ordinaryLines S` members. -/
lemma card_le_ordinaryLines {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {A : Finset (Finset (EuclideanSpace ℝ (Fin 2)))}
    (h : ∀ T ∈ A, T ∈ S.powersetCard 2 ∧ ∀ r ∈ S, Collinear ℝ (insert r (T : Set _)) → r ∈ T) :
    A.card ≤ ordinaryLines S := by
  classical
  exact Finset.card_le_card_of_injOn _ (fun T hT => by simpa using h T hT)
    Finset.coe_injective.injOn

end OMA.DiracMotzkinElementaryRegimes

theorem OMA.solution : OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1.H1 :=
  by
  classical
  rintro S hS hcard (⟨L, hLS, hLcol, hLcard⟩ | ⟨L, hLS, hLcol, huniq⟩ | hsparse)
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < L.card)
    let M := S.filter (· ∈ line[ℝ, p, q])
    let R := S.filter (· ∉ line[ℝ, p, q])
    let B u := (R.erase u).biUnion fun w => M.filter fun v => Collinear ℝ {w, v, u}
    have hM : L.card ≤ M.card := Finset.card_le_card fun x hx =>
      Finset.mem_filter.2 ⟨hLS hx, hLcol.mem_affineSpan_of_mem_of_ne hp hq hx hpq⟩
    have hMR : M.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
    have hR : 0 < R.card := Finset.card_pos.2 <| Finset.nonempty_iff_ne_empty.2 fun h => hS <|
      (collinear_iff_of_mem (Finset.mem_coe.2 (hLS hp))).2 ⟨q -ᵥ p, fun x hx =>
        (mem_affineSpan_pair_iff_exists_lineMap_eq.1 <| not_not.1 <|
          Finset.filter_eq_empty_iff.1 h hx).imp fun r h => by rw [← h, AffineMap.lineMap_apply]⟩
    have hB : ∀ u ∈ R, (B u).card ≤ (R.erase u).card * 1 := fun u hu =>
      Finset.card_biUnion_le_card_mul _ _ _ fun w hw => Finset.card_le_one.2 fun a ha b hb => by
        simp only [M, Finset.mem_filter] at ha hb
        exact DiracMotzkinElementaryRegimes.meet_once (Finset.mem_filter.1 hu).2
          (Finset.mem_erase.1 hw).1 ha.1.2 hb.1.2 ha.2 hb.2
    have h1 := Finset.card_nsmul_le_sum R (fun u => (M \ B u).card) (M.card + 1 - R.card)
      fun u hu => le_trans (by have := hB u hu; rw [Finset.card_erase_of_mem hu] at this; omega)
        (Finset.le_card_sdiff (B u) M)
    have := Nat.add_sub_one_le_mul (a := R.card) (b := M.card + 1 - R.card) (by omega) (by omega)
    rw [smul_eq_mul] at h1
    refine le_trans ?_ (DiracMotzkinElementaryRegimes.card_le_ordinaryLines
      (A := (R.sigma fun u => M \ B u).image fun x => {x.2, x.1}) fun T hT => ?_)
    · rw [Finset.card_image_of_injOn, Finset.card_sigma]
      · omega
      · rintro ⟨u, v⟩ hx ⟨u', v'⟩ hy e
        have h1 := (Finset.ext_iff.1 e u).1 (by simp)
        have h2 := (Finset.ext_iff.1 e v).1 (by simp)
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_filter, M, R,
          Finset.mem_insert, Finset.mem_singleton] at hx hy h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hT
      simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_filter, M, R] at hx
      obtain ⟨⟨huS, hu⟩, ⟨hvS, hv⟩, hvB⟩ := hx
      refine ⟨Finset.mem_powersetCard.2 ⟨by simp [Finset.insert_subset_iff, huS, hvS],
        Finset.card_pair fun h => hu (h ▸ hv)⟩, fun r hr hc => ?_⟩
      have hc' : Collinear ℝ {r, x.2, x.1} := by simpa using hc
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      by_cases hrl : r ∈ line[ℝ, p, q]
      · exact DiracMotzkinElementaryRegimes.off_line hu hv hrl h.1 hc'
      · exact hvB (Finset.mem_biUnion.2 ⟨r, Finset.mem_erase.2 ⟨h.2, Finset.mem_filter.2 ⟨hr, hrl⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hvS, hv⟩, hc'⟩⟩)
  · obtain ⟨u, hu, huL⟩ := Finset.not_subset.1 fun h : S ⊆ L => hS (hLcol.subset h)
    refine le_trans ?_ (DiracMotzkinElementaryRegimes.card_le_ordinaryLines
      (A := (S.erase u).image fun v => {v, u}) fun T hT => ?_)
    · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hu]
      · omega
      · exact fun a ha b _ e => (Finset.insert_inj (by simpa using (Finset.mem_erase.1 ha).1)).1 e
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hT
      obtain ⟨hvu, hvS⟩ := Finset.mem_erase.1 hv
      refine ⟨Finset.mem_powersetCard.2 ⟨by simp [Finset.insert_subset_iff, hvS, hu],
        Finset.card_pair hvu⟩, fun r hr hc => ?_⟩
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact huL (huniq r hr v hvS u hu h.1 hvu h.2 (by simpa using hc)).2.2
  · set C := (S.powersetCard 3).filter fun U : Finset (EuclideanSpace ℝ (Fin 2)) =>
      Collinear ℝ (U : Set (EuclideanSpace ℝ (Fin 2)))
    refine le_trans ?_ (le_trans
      (Finset.le_card_sdiff (C.biUnion (·.powersetCard 2)) (S.powersetCard 2))
      (DiracMotzkinElementaryRegimes.card_le_ordinaryLines fun T hT => ?_))
    · have := Finset.card_biUnion_le_card_mul C (·.powersetCard 2) 3 fun U hU => by
        rw [Finset.card_powersetCard, (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hU).1).2]
        decide
      rw [Finset.card_powersetCard]
      omega
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hT
      obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 h1
      exact ⟨h1, fun r hr hc => of_not_not fun h => h2 (Finset.mem_biUnion.2 ⟨insert r T,
        Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.insert_subset hr h3,
          by rw [Finset.card_insert_of_notMem h, h4]⟩, by simpa using hc⟩,
        Finset.mem_powersetCard.2 ⟨Finset.subset_insert r T, h4⟩⟩)⟩
