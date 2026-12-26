import OMAReductions.R_Erdos1083_erdos_1083_R1

/-!
# From sparse isotropic lines to distinct distances in three dimensions

Following Tidor, Yu and Zakharov, arXiv:2608.14454, Proposition 3.21 and
Theorem 13.10. We work in product coordinates before their invertible linear
change of variables. Equal lengths give a line in the product with equal
speeds in its two projections. The first projection alone bounds how many
points of the product lie on it.

We replace the algebraic curve condition by an elementary condition on
concentric spheres. On an irreducible curve of degree k through the center,
each positive radius contributes at most 2k points by Bézout. This motivates
the last sparsity assumption in H3. The argument below obtains that assumption
directly by counting fibers, without needing a theory of algebraic curves.
-/

namespace OMA.R_Erdos1083_erdos_1083_R1_H1_R1

open Filter Finset EuclideanGeometry
open scoped Classical

/-- Beck's theorem in the regime of sublinear collinearity. A positive fraction
of ordered pairs span lines containing at most a fixed number of points. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset (ℝ^3), P.card = n →
    (∀ Q : Finset (ℝ^3), Q ⊆ P → Collinear ℝ (Q : Set (ℝ^3)) →
      (Q.card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) →
    ∃ B : Finset ((ℝ^3) × (ℝ^3)), B ⊆ P.offDiag ∧ n ^ 2 ≤ C * B.card ∧
      ∀ a ∈ B, (P.filter fun x =>
        x ∈ Set.range (fun t : ℝ => AffineMap.lineMap a.1 a.2 t)).card ≤ C

/-- The planar and spherical Guth–Katz energy estimate with a power loss.
Only nonzero distances occur in this count. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ Q : Finset (ℝ^3), Q.card = m →
    (Coplanar ℝ (Q : Set (ℝ^3)) ∨ Cospherical (Q : Set (ℝ^3))) →
    (((Q.offDiag ×ˢ Q.offDiag).filter fun z =>
      dist z.1.1 z.1.2 = dist z.2.1 z.2.2).card : ℝ) ≤ (m : ℝ) ^ 3 * (m : ℝ) ^ δ

/-- Count distinct isotropic lines meeting the product in between two and C
points under plane, sphere and concentric sphere sparsity. -/
def H3 : Prop :=
  ∀ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ P : Finset (ℝ^3), P.card = n →
    (∀ Q : Finset (ℝ^3), Q ⊆ P →
      (Coplanar ℝ (Q : Set (ℝ^3)) ∨ Cospherical (Q : Set (ℝ^3))) →
      (Q.card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) →
    (∀ Q : Finset (ℝ^3), Q ⊆ P → ∀ p ∈ Q, ∀ k : ℕ, 0 < k →
      (∀ r : ℝ, (Q.filter fun x => dist p x = r).card ≤ 2 * k) →
      (Q.card : ℝ) ≤ k * (n : ℝ) ^ ((2 : ℝ) / 3)) →
    ∀ L : Finset (Set ((ℝ^3) × (ℝ^3))),
      (∀ ℓ ∈ L, ((P ×ˢ P).filter fun x => x ∈ ℓ).card ≤ C ∧
        ∃ a ∈ P.offDiag, ∃ b ∈ P.offDiag, dist a.1 a.2 = dist b.1 b.2 ∧
          ℓ = Set.range (fun t : ℝ =>
            (AffineMap.lineMap a.1 a.2 t, AffineMap.lineMap b.1 b.2 t))) →
      (L.card : ℝ) ≤ (n : ℝ) ^ ((10 : ℝ) / 3) * (n : ℝ) ^ δ

/-- Cauchy–Schwarz for collisions of any map whose values lie in a given set. -/
lemma collision_bound {α β : Type} [DecidableEq β] (B : Finset α) (D : Finset β)
    (f : α → β) (hf : ∀ a ∈ B, f a ∈ D) :
    B.card ^ 2 ≤ D.card * ((B ×ˢ B).filter fun z => f z.1 = f z.2).card := by
  let E := (B ×ˢ B).filter fun z => f z.1 = f z.2
  have he : ∀ z ∈ E, f z.1 ∈ D :=
    fun z hz => hf _ (mem_product.mp (mem_filter.mp hz).1).1
  have hsum : E.card = ∑ r ∈ D, (B.filter fun a => f a = r).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (s := E) (t := D) (f := fun z : α × α => f z.1) he]
    apply sum_congr rfl
    intro r _
    rw [sq, ← card_product]
    congr 1
    ext z
    simp only [E, mem_filter, mem_product]
    grind
  change B.card ^ 2 ≤ D.card * E.card
  rw [hsum, card_eq_sum_card_fiberwise hf]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) D (fun _ => 1)
    (fun r => (B.filter fun a => f a = r).card)

/-- Restricting the source pairs is allowed even when we count all distances of P. -/
lemma energy_bound (P : Finset (ℝ^3)) (B : Finset ((ℝ^3) × (ℝ^3))) (hB : B ⊆ P.offDiag) :
    B.card ^ 2 ≤ distinctDistances P * ((B ×ˢ B).filter fun z =>
      dist z.1.1 z.1.2 = dist z.2.1 z.2.2).card := by
  exact collision_bound B (distanceSet P) (fun a => dist a.1 a.2)
    (fun a ha => mem_image_of_mem _ (hB ha))

/-- A product line projects injectively to the line of the first pair. -/
lemma projection_bound (P : Finset (ℝ^3)) (a b : (ℝ^3) × (ℝ^3)) (ha : a.1 ≠ a.2) :
    ((P ×ˢ P).filter fun x => x ∈ Set.range (fun t : ℝ =>
      (AffineMap.lineMap a.1 a.2 t, AffineMap.lineMap b.1 b.2 t))).card ≤
      (P.filter fun x => x ∈ Set.range (fun t : ℝ => AffineMap.lineMap a.1 a.2 t)).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    obtain ⟨hP, t, rfl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_product.mp hP).1, t, rfl⟩
  · intro x hx y hy he
    obtain ⟨t, rfl⟩ := (mem_filter.mp hx).2
    obtain ⟨u, rfl⟩ := (mem_filter.mp hy).2
    have htu : t = u := AffineMap.lineMap_injective ℝ ha he
    rw [htu]

/-- An ordered equal-length quadruple determines its product line. The two
endpoints on that line recover the quadruple, giving multiplicity at most C². -/
lemma product_bound (P : Finset (ℝ^3)) (B : Finset ((ℝ^3) × (ℝ^3))) (hB : B ⊆ P.offDiag)
    (C : ℕ) (hC : ∀ a ∈ B, (P.filter fun x =>
      x ∈ Set.range (fun t : ℝ => AffineMap.lineMap a.1 a.2 t)).card ≤ C)
    (T : ℝ) (hL : ∀ L : Finset (Set ((ℝ^3) × (ℝ^3))),
      (∀ ℓ ∈ L, ((P ×ˢ P).filter fun x => x ∈ ℓ).card ≤ C ∧
        ∃ a ∈ P.offDiag, ∃ b ∈ P.offDiag, dist a.1 a.2 = dist b.1 b.2 ∧
          ℓ = Set.range (fun t : ℝ =>
            (AffineMap.lineMap a.1 a.2 t, AffineMap.lineMap b.1 b.2 t))) →
      (L.card : ℝ) ≤ T) :
    (B.card : ℝ) ^ 2 ≤ distinctDistances P * ((C : ℝ) ^ 2 * T) := by
  let E := (B ×ˢ B).filter fun z => dist z.1.1 z.1.2 = dist z.2.1 z.2.2
  let F := fun z : ((ℝ^3) × (ℝ^3)) × ((ℝ^3) × (ℝ^3)) =>
    Set.range (fun t : ℝ =>
      (AffineMap.lineMap z.1.1 z.1.2 t, AffineMap.lineMap z.2.1 z.2.2 t))
  have good : ∀ ℓ ∈ E.image F, ((P ×ˢ P).filter fun x => x ∈ ℓ).card ≤ C ∧
      ∃ a ∈ P.offDiag, ∃ b ∈ P.offDiag, dist a.1 a.2 = dist b.1 b.2 ∧
        ℓ = Set.range (fun t : ℝ =>
          (AffineMap.lineMap a.1 a.2 t, AffineMap.lineMap b.1 b.2 t)) := by
    intro ℓ hℓ
    obtain ⟨⟨a,b⟩, hz, rfl⟩ := mem_image.mp hℓ
    obtain ⟨hab, hd⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact ⟨(projection_bound P a b (mem_offDiag.mp (hB ha)).2.2).trans (hC a ha),
      a, hB ha, b, hB hb, hd, rfl⟩
  have hcount : E.card ≤ C ^ 2 * (E.image F).card := by
    apply card_le_mul_card_image
    intro ℓ hℓ
    let S := (P ×ˢ P).filter fun x => x ∈ ℓ
    have hs : S.card ≤ C := (good ℓ hℓ).1
    refine le_trans (b := (S ×ˢ S).card) ?_ (by rw [card_product, sq]; exact Nat.mul_le_mul hs hs)
    apply card_le_card_of_injOn (fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    · intro z hz
      obtain ⟨he, hl⟩ := mem_filter.mp hz
      obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp he).1
      obtain ⟨ha₁,ha₂,_⟩ := mem_offDiag.mp (hB ha)
      obtain ⟨hb₁,hb₂,_⟩ := mem_offDiag.mp (hB hb)
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha₁,hb₁⟩, ?_⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨ha₂,hb₂⟩, ?_⟩⟩
      · rw [← hl]
        exact ⟨0, by simp⟩
      · rw [← hl]
        exact ⟨1, by simp⟩
    · intro x _ y _ h
      simp only [Prod.ext_iff] at h ⊢
      tauto
  have hn : B.card ^ 2 ≤ distinctDistances P * (C ^ 2 * (E.image F).card) :=
    (energy_bound P B hB).trans (Nat.mul_le_mul_left _ hcount)
  calc
    _ ≤ (distinctDistances P : ℝ) * ((C : ℝ) ^ 2 * ((E.image F).card : ℝ)) := by exact_mod_cast hn
    _ ≤ _ := by gcongr; exact hL _ good

/-- The energy estimate on a structured subset gives a nearly linear
lower bound for the number of distances of the ambient set. -/
lemma structured_bound (P Q : Finset (ℝ^3)) (hQ : Q ⊆ P) (hm : 2 ≤ Q.card)
    (δ : ℝ) (hδ : 0 < δ)
    (he : (((Q.offDiag ×ˢ Q.offDiag).filter fun z =>
      dist z.1.1 z.1.2 = dist z.2.1 z.2.2).card : ℝ) ≤
        (Q.card : ℝ) ^ 3 * (Q.card : ℝ) ^ δ) :
    (Q.card : ℝ) ≤ 4 * distinctDistances P * (P.card : ℝ) ^ δ := by
  have hpair : Q.card ^ 2 ≤ 2 * Q.offDiag.card := by
    rw [offDiag_card, sq]
    have := Nat.mul_le_mul_right Q.card hm
    omega
  have hsq : (Q.card : ℝ) ^ 2 ≤ 2 * (Q.offDiag.card : ℝ) := by exact_mod_cast hpair
  have hen : (Q.offDiag.card : ℝ) ^ 2 ≤
      distinctDistances P * ((Q.card : ℝ) ^ 3 * (Q.card : ℝ) ^ δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (distinctDistances P)))
    exact_mod_cast energy_bound P Q.offDiag (offDiag_mono hQ)
  have hp : 0 < (Q.card : ℝ) := by exact_mod_cast (by omega : 0 < Q.card)
  apply (mul_le_mul_iff_left₀ (pow_pos hp 3)).mp
  calc
    _ = ((Q.card : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (Q.offDiag.card : ℝ)) ^ 2 := by gcongr
    _ = 4 * (Q.offDiag.card : ℝ) ^ 2 := by ring
    _ ≤ 4 * (distinctDistances P * ((Q.card : ℝ) ^ 3 * (Q.card : ℝ) ^ δ)) := by gcongr
    _ = 4 * distinctDistances P * (Q.card : ℝ) ^ δ * (Q.card : ℝ) ^ 3 := by ring
    _ ≤ _ := by
      have hc : (Q.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hQ
      gcongr

/-- Concentric spheres about p cover Q. The radius zero costs at most one
extra value, which is absorbed by the existence of a nonzero distance in P. -/
lemma radial_bound (P Q : Finset (ℝ^3)) (hP : 2 ≤ P.card) (hQ : Q ⊆ P)
    (p : ℝ^3) (hp : p ∈ Q) (k : ℕ)
    (hk : ∀ r : ℝ, (Q.filter fun x => dist p x = r).card ≤ 2 * k) :
    (Q.card : ℝ) ≤ k * (4 * (distinctDistances P : ℝ)) := by
  have hmap : ∀ x ∈ Q, dist p x ∈ insert 0 (distanceSet P) := by
    intro x hx
    by_cases h : p = x
    · simp [h]
    exact mem_insert_of_mem (mem_image.mpr
      ⟨(p,x), mem_offDiag.mpr ⟨hQ hp, hQ hx, h⟩, rfl⟩)
  have hd : 0 < (distanceSet P).card := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hP
    exact card_pos.mpr ⟨dist a b, mem_image.mpr
      ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,hab⟩, rfl⟩⟩
  have ht : (insert 0 (distanceSet P)).card ≤ 2 * (distanceSet P).card :=
    (card_insert_le _ _).trans (by omega)
  have hn : Q.card ≤ k * (4 * distinctDistances P) := by
    calc
      _ ≤ 2 * k * (insert 0 (distanceSet P)).card :=
        card_le_mul_card_image_of_maps_to (f := dist p) hmap _ (fun r _ => hk r)
      _ ≤ 2 * k * (2 * (distanceSet P).card) := Nat.mul_le_mul_left _ ht
      _ = _ := by unfold distinctDistances; ring
  exact_mod_cast hn

/-- Cancel the incidence exponent against the fourth power from the two
independent ordered pairs. -/
lemma cancel_powers (n C b D δ : ℝ) (hn : 0 < n) (hD : 0 ≤ D)
    (hc : C ^ 4 ≤ n ^ δ) (hb : n ^ 2 ≤ C * b)
    (he : b ^ 2 ≤ D * (C ^ 2 * (n ^ ((10 : ℝ) / 3) * n ^ δ))) :
    n ^ ((2 : ℝ) / 3) ≤ D * n ^ (δ + δ) := by
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hn ((10 : ℝ) / 3))).mp
  calc
    _ = (n ^ 2) ^ 2 := by
      rw [← Real.rpow_add hn, show (2 : ℝ) / 3 + 10 / 3 = (↑(4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
    _ ≤ (C * b) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hb 2
    _ = C ^ 2 * b ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * (D * (C ^ 2 * (n ^ ((10 : ℝ) / 3) * n ^ δ))) :=
      mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = C ^ 4 * (D * n ^ δ * n ^ ((10 : ℝ) / 3)) := by ring
    _ ≤ n ^ δ * (D * n ^ δ * n ^ ((10 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [Real.rpow_add hn]; ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1083_erdos_1083_R1.H1 := by
  intro hbeck hsurface hlines ε hε
  obtain ⟨C, hC⟩ := hbeck
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hsum : δ + δ = ε := add_halves ε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hsurface δ hδ)
  have grow : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    fun _ ha => (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, hlines C δ hδ, eventually_ge_atTop 2,
    (grow δ hδ).eventually_ge_atTop 4, (grow δ hδ).eventually_ge_atTop ((C : ℝ) ^ 4),
    (grow (2 / 3) (by norm_num)).eventually_ge_atTop (↑(max M 2) : ℝ)]
    with n hbeckn hlinesn hn hfour hconst hlarge
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (ℝ^3) n
  have hne : {m : ℕ | ∃ P : Finset (ℝ^3), P.card = n ∧ distinctDistances P = m}.Nonempty :=
    ⟨distinctDistances S, S, hS, rfl⟩
  obtain ⟨P, hP, hmin⟩ := Nat.sInf_mem hne
  change distinctDistances P = minimalDistinctDistances (ℝ^3) n at hmin
  rw [← hmin]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_contra! hbad
  have hsmall : (distinctDistances P : ℝ) * (n : ℝ) ^ ε < (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h := mul_lt_mul_of_pos_right hbad (Real.rpow_pos_of_pos hnpos ε)
    rwa [← Real.rpow_add hnpos, sub_add_cancel] at h
  have hscale : 4 * (distinctDistances P : ℝ) * (n : ℝ) ^ δ ≤
      (distinctDistances P : ℝ) * (n : ℝ) ^ ε := by
    calc
      _ ≤ (n : ℝ) ^ δ * (distinctDistances P : ℝ) * (n : ℝ) ^ δ := by gcongr
      _ = _ := by rw [← hsum, Real.rpow_add hnpos]; ring
  have sparse : ∀ Q : Finset (ℝ^3), Q ⊆ P →
      (Coplanar ℝ (Q : Set (ℝ^3)) ∨ Cospherical (Q : Set (ℝ^3))) →
      (Q.card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    intro Q hQ hgeom
    by_cases hm : max M 2 ≤ Q.card
    · have he := hM Q.card (by omega) Q rfl hgeom
      have h := structured_bound P Q hQ (by omega) δ hδ he
      rw [hP] at h
      exact h.trans (hscale.trans hsmall.le)
    · exact le_trans (by exact_mod_cast le_of_not_ge hm) hlarge
  have radial : ∀ Q : Finset (ℝ^3), Q ⊆ P → ∀ p ∈ Q, ∀ k : ℕ, 0 < k →
      (∀ r : ℝ, (Q.filter fun x => dist p x = r).card ≤ 2 * k) →
      (Q.card : ℝ) ≤ k * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    intro Q hQ p hp k _ hk
    apply (radial_bound P Q (by omega) hQ p hp k hk).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    exact (le_mul_of_one_le_right (by positivity) (show 1 ≤ (n : ℝ) ^ δ by linarith)).trans
      (hscale.trans hsmall.le)
  obtain ⟨B, hB, hsize, hthin⟩ := hbeckn P hP
    (fun Q hQ hcol => sparse Q hQ (.inl hcol.coplanar))
  have he := product_bound P B hB C hthin _ (hlinesn P hP sparse radial)
  have h := cancel_powers n C B.card (distinctDistances P) δ hnpos (by positivity)
    hconst (by exact_mod_cast hsize) he
  rw [hsum] at h
  exact hsmall.not_ge h

end OMA.R_Erdos1083_erdos_1083_R1_H1_R1
