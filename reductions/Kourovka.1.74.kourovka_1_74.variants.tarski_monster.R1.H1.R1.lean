import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R1.H1`, after Klyachko,
Olshanskii and Osin, On topologizable and non-topologizable groups (arXiv:1210.7895), Section 4.
Credit: @bigdegenenergy

- `H1`: the graded small cancellation core. There is a prime `p` and a nonempty family of normal
  subgroups `N` of the free group on two letters, each with quotient of exponent `p`, such that
  (a) finitely many elements outside `N` also avoid some strictly larger normal subgroup, and
  (b) for each pair `u, v` and each finite set outside `N`, a larger member of the family still
  avoids the set, and modulo it `u, v` lie in one cyclic subgroup or generate everything.
  In the source, the family is the set of kernels of `F₂ → G(∞, J)` for finite `J`:
  (a) is Lemma 4.7, (b) is Lemma 4.3 (c) for a cofinite set with Lemma 4.5.
- `H2`: Markov's topologizability criterion for countable groups (1946).
- `main`: a generic (Rasiowa-Sikorski) limit of the family is an infinite group of exponent `p`
  in which each pair is cyclic or generates, and no finite system of inequations isolates `1`.
  No topology, no Cantor space, and no infinite group is mentioned in `H1`.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1

/-- Graded small cancellation core (Klyachko-Olshanskii-Osin, Lemmas 4.3, 4.5 and 4.7), stated
with normal subgroups of the free group on two letters. -/
def H1 : Prop :=
  ∃ (p : ℕ) (𝒩 : Set (Subgroup (FreeGroup (Fin 2)))), p.Prime ∧ 𝒩.Nonempty ∧
    (∀ N ∈ 𝒩, N.Normal ∧ ∀ x : FreeGroup (Fin 2), x ^ p ∈ N) ∧
    (∀ N ∈ 𝒩, ∀ W : Finset (FreeGroup (Fin 2)), (∀ w ∈ W, w ∉ N) →
      ∃ M : Subgroup (FreeGroup (Fin 2)), M.Normal ∧ N < M ∧ ∀ w ∈ W, w ∉ M) ∧
    (∀ N ∈ 𝒩, ∀ W : Finset (FreeGroup (Fin 2)), (∀ w ∈ W, w ∉ N) →
      ∀ u v : FreeGroup (Fin 2), ∃ M ∈ 𝒩, N ≤ M ∧ (∀ w ∈ W, w ∉ M) ∧
        ((∃ z : FreeGroup (Fin 2), u ∈ Subgroup.zpowers z ⊔ M ∧ v ∈ Subgroup.zpowers z ⊔ M) ∨
          Subgroup.closure {u, v} ⊔ M = ⊤))

/-- Markov's topologizability criterion: a countable group in which no finite system of
one-variable inequations satisfied by `1` has `1` as its only solution admits a non-discrete
Hausdorff group topology. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Countable G →
    (∀ S : Finset (FreeGroup (Option G)),
      (∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD 1) w ≠ 1) →
      ∃ g : G, g ≠ 1 ∧ ∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD g) w ≠ 1) →
    ∃ (_ : TopologicalSpace G), IsTopologicalGroup G ∧ T2Space G ∧ ¬ DiscreteTopology G

lemma ev_congr {F : Type} [Group F] (M : Subgroup F) [M.Normal] (g : F) (hg : g ∈ M)
    (w : FreeGroup (Option F)) :
    FreeGroup.lift (fun o : Option F => o.getD g) w ∈ M ↔
      FreeGroup.lift (fun o : Option F => o.getD 1) w ∈ M := by
  have h : (QuotientGroup.mk' M).comp (FreeGroup.lift (fun o : Option F => o.getD g)) =
      (QuotientGroup.mk' M).comp (FreeGroup.lift (fun o : Option F => o.getD 1)) := by
    apply FreeGroup.ext_hom
    intro o
    cases o with
    | none => simpa using hg
    | some a => simp
  have h1 := DFunLike.congr_fun h w
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply] at h1
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.eq_one_iff (N := M), h1]

lemma ev_out {F : Type} [Group F] (N : Subgroup F) [N.Normal] (u : F)
    (w : FreeGroup (Option (F ⧸ N))) :
    QuotientGroup.mk' N (FreeGroup.lift (fun o : Option F => o.getD u)
        (FreeGroup.map (Option.map Quotient.out) w)) =
      FreeGroup.lift (fun o : Option (F ⧸ N) => o.getD (QuotientGroup.mk' N u)) w := by
  have h : ((QuotientGroup.mk' N).comp (FreeGroup.lift (fun o : Option F => o.getD u))).comp
      (FreeGroup.map (Option.map Quotient.out)) =
      FreeGroup.lift (fun o : Option (F ⧸ N) => o.getD (QuotientGroup.mk' N u)) := by
    apply FreeGroup.ext_hom
    intro o
    cases o with
    | none => simp
    | some a => simp
  exact DFunLike.congr_fun h w

/-- The generic limit. -/
lemma generic_limit {F : Type} [Group F] [Countable F] (𝒩 : Set (Subgroup F))
    (hne : 𝒩.Nonempty) (hnorm : ∀ N ∈ 𝒩, N.Normal)
    (hres : ∀ N ∈ 𝒩, ∀ W : Finset F, (∀ w ∈ W, w ∉ N) →
      ∃ M : Subgroup F, M.Normal ∧ N < M ∧ ∀ w ∈ W, w ∉ M)
    (hpair : ∀ N ∈ 𝒩, ∀ W : Finset F, (∀ w ∈ W, w ∉ N) →
      ∀ u v : F, ∃ M ∈ 𝒩, N ≤ M ∧ (∀ w ∈ W, w ∉ M) ∧
        ((∃ z : F, u ∈ Subgroup.zpowers z ⊔ M ∧ v ∈ Subgroup.zpowers z ⊔ M) ∨
          Subgroup.closure {u, v} ⊔ M = ⊤)) :
    ∃ N : Subgroup F, N.Normal ∧ (∃ N₀ ∈ 𝒩, N₀ ≤ N) ∧
      (∀ u v : F, (∃ z : F, u ∈ Subgroup.zpowers z ⊔ N ∧ v ∈ Subgroup.zpowers z ⊔ N) ∨
          Subgroup.closure {u, v} ⊔ N = ⊤) ∧
      (∀ S : Finset (FreeGroup (Option F)),
        (∀ w ∈ S, FreeGroup.lift (fun o : Option F => o.getD 1) w ∉ N) →
        ∃ g : F, g ∉ N ∧ ∀ w ∈ S, FreeGroup.lift (fun o : Option F => o.getD g) w ∉ N) := by
  classical
  let P := {s : Subgroup F × Finset F // s.1 ∈ 𝒩 ∧ ∀ w ∈ s.2, w ∉ s.1}
  letI : Encodable ((F × F) ⊕ Finset (FreeGroup (Option F))) := Encodable.ofCountable _
  let D : (F × F) ⊕ Finset (FreeGroup (Option F)) → Order.Cofinal P := fun t =>
    match t with
    | Sum.inl (u, v) =>
      { carrier := {s | (∃ z : F, u ∈ Subgroup.zpowers z ⊔ s.1.1 ∧
            v ∈ Subgroup.zpowers z ⊔ s.1.1) ∨ Subgroup.closure {u, v} ⊔ s.1.1 = ⊤}
        isCofinal := by
          rintro ⟨⟨N, W⟩, hN, hW⟩
          obtain ⟨M, hM, hNM, hWM, h⟩ := hpair N hN W hW u v
          exact ⟨⟨(M, W), hM, hWM⟩, h, ⟨hNM, le_rfl⟩⟩ }
    | Sum.inr S =>
      { carrier := {s | (∃ w ∈ S, FreeGroup.lift (fun o : Option F => o.getD 1) w ∈ s.1.1) ∨
            ∃ g ∈ s.1.2, ∀ w ∈ S, FreeGroup.lift (fun o : Option F => o.getD g) w ∈ s.1.2}
        isCofinal := by
          rintro ⟨⟨N, W⟩, hN, hW⟩
          by_cases hS : ∃ w ∈ S, FreeGroup.lift (fun o : Option F => o.getD 1) w ∈ N
          · exact ⟨⟨(N, W), hN, hW⟩, Or.inl hS, le_rfl⟩
          · push Not at hS
            obtain ⟨M, hMn, hNM, hM⟩ := hres N hN
              (S.image (FreeGroup.lift (fun o : Option F => o.getD 1))) (by
                intro w hw
                obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
                exact hS w' hw')
            obtain ⟨g, hgM, hgN⟩ := SetLike.exists_of_lt hNM
            refine ⟨⟨(N, W ∪ insert g
              (S.image (FreeGroup.lift (fun o : Option F => o.getD g)))), hN, ?_⟩, Or.inr
                ⟨g, ?_, ?_⟩, ⟨le_rfl, ?_⟩⟩
            · intro w hw
              rcases Finset.mem_union.mp hw with hw | hw
              · exact hW w hw
              · rcases Finset.mem_insert.mp hw with rfl | hw
                · exact hgN
                · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
                  intro hmem
                  exact hM _ (Finset.mem_image_of_mem _ hw')
                    ((ev_congr M g hgM w').mp (hNM.le hmem))
            · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            · intro w hw
              exact Finset.mem_union_right _
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw))
            · exact Finset.subset_union_left }
  obtain ⟨N₀, hN₀⟩ := hne
  let s₀ : P := ⟨(N₀, ∅), hN₀, by simp⟩
  let I := Order.idealOfCofinals s₀ D
  have hdir : ∀ s ∈ I, ∀ t ∈ I, ∃ r ∈ I, s ≤ r ∧ t ≤ r := fun s hs t ht => I.directed s hs t ht
  have hs₀ : s₀ ∈ I := Order.mem_idealOfCofinals s₀ D
  let N : Subgroup F :=
    { carrier := {x | ∃ s ∈ I, x ∈ s.1.1}
      one_mem' := ⟨s₀, hs₀, one_mem _⟩
      mul_mem' := by
        rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
        obtain ⟨r, hr, hsr, htr⟩ := hdir s hs t ht
        exact ⟨r, hr, mul_mem (hsr.1 hx) (htr.1 hy)⟩
      inv_mem' := by
        rintro x ⟨s, hs, hx⟩
        exact ⟨s, hs, inv_mem hx⟩ }
  have hle : ∀ s ∈ I, s.1.1 ≤ N := fun s hs x hx => ⟨s, hs, hx⟩
  have havoid : ∀ s ∈ I, ∀ w ∈ s.1.2, w ∉ N := by
    rintro s hs w hw ⟨t, ht, hwt⟩
    obtain ⟨r, hr, hsr, htr⟩ := hdir s hs t ht
    exact r.2.2 w (hsr.2 hw) (htr.1 hwt)
  refine ⟨N, ⟨?_⟩, ⟨N₀, hN₀, hle s₀ hs₀⟩, ?_, ?_⟩
  · rintro x ⟨s, hs, hx⟩ g
    exact ⟨s, hs, (hnorm _ s.2.1).conj_mem x hx g⟩
  · intro u v
    obtain ⟨s, hsD, hs⟩ := Order.cofinal_meets_idealOfCofinals s₀ D (Sum.inl (u, v))
    rcases hsD with ⟨z, hu, hv⟩ | h
    · exact Or.inl ⟨z, sup_le_sup_left (hle s hs) _ hu, sup_le_sup_left (hle s hs) _ hv⟩
    · exact Or.inr (top_le_iff.mp (h ▸ sup_le_sup_left (hle s hs) _))
  · intro S hS
    obtain ⟨s, hsD, hs⟩ := Order.cofinal_meets_idealOfCofinals s₀ D (Sum.inr S)
    rcases hsD with ⟨w, hw, h⟩ | ⟨g, hg, h⟩
    · exact absurd (hle s hs h) (hS w hw)
    · exact ⟨g, havoid s hs g hg, fun w hw => havoid s hs _ (h w hw)⟩

lemma card_of_two_gen {G : Type} [Group G] (p : ℕ) (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1)
    (htwo : ∀ x y : G, (∃ z : G, x ∈ Subgroup.zpowers z ∧ y ∈ Subgroup.zpowers z) ∨
      Subgroup.closure ({x, y} : Set G) = ⊤)
    (H : Subgroup G) (hbot : H ≠ ⊥) (htop : H ≠ ⊤) : Nat.card H = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨x, hxH⟩, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
  have hx1 : x ≠ 1 := fun h => hx (Subtype.ext h)
  have hord : ∀ g : G, g ≠ 1 → Nat.card (Subgroup.zpowers g) = p := fun g hg => by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (hexp g) hg
  have hH : H = Subgroup.zpowers x := by
    refine le_antisymm (fun y hy => ?_) (Subgroup.zpowers_le.mpr hxH)
    rcases htwo x y with ⟨z, hxz, hyz⟩ | h
    · have hz1 : z ≠ 1 := by
        rintro rfl
        exact hx1 (by simpa using hxz)
      haveI : Finite (Subgroup.zpowers z) :=
        Nat.finite_of_card_ne_zero (by rw [hord z hz1]; exact hp.ne_zero)
      have heq : Subgroup.zpowers x = Subgroup.zpowers z :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxz)
          (by rw [hord x hx1, hord z hz1])
      rw [heq]
      exact hyz
    · exfalso
      apply htop
      rw [eq_top_iff, ← h, Subgroup.closure_le]
      rintro a (rfl | rfl)
      · exact hxH
      · exact hy
  rw [hH]
  exact hord x hx1

lemma infinite_of_markov {G : Type} [Group G]
    (hM : ∀ S : Finset (FreeGroup (Option G)),
      (∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD 1) w ≠ 1) →
      ∃ g : G, g ≠ 1 ∧ ∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD g) w ≠ 1) :
    Infinite G := by
  classical
  by_contra hfin
  haveI : Finite G := not_infinite_iff_finite.mp hfin
  letI : Fintype G := Fintype.ofFinite G
  obtain ⟨g, hg1, hg⟩ := hM ((Finset.univ.filter (fun a : G => a ≠ 1)).image
    (fun a => FreeGroup.of none * (FreeGroup.of (some a))⁻¹)) (by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      have ha1 : a ≠ 1 := by simpa using ha
      simpa using ha1)
  exact hg _ (Finset.mem_image_of_mem _ (by simpa using hg1)) (by simp)

theorem main : H1 → H2 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1.H1 := by
  intro h1 h2
  obtain ⟨p, 𝒩, hp, hne, hN, hres, hpair⟩ := h1
  obtain ⟨N, hNn, ⟨N₀, hN₀, hN₀N⟩, htwo, hmark⟩ :=
    generic_limit 𝒩 hne (fun N h => (hN N h).1) hres hpair
  haveI := hNn
  let G := FreeGroup (Fin 2) ⧸ N
  let π : FreeGroup (Fin 2) →* G := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hker : ∀ x, π x = 1 ↔ x ∈ N := fun x => QuotientGroup.eq_one_iff x
  have hmapN : N.map π = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mpr ((hker x).mpr hx)
  have hexp : ∀ g : G, g ^ p = 1 := by
    intro g
    obtain ⟨x, rfl⟩ := hπ g
    rw [← map_pow]
    exact (hker _).mpr (hN₀N ((hN N₀ hN₀).2 x))
  have htwo' : ∀ x y : G, (∃ z : G, x ∈ Subgroup.zpowers z ∧ y ∈ Subgroup.zpowers z) ∨
      Subgroup.closure ({x, y} : Set G) = ⊤ := by
    intro x y
    obtain ⟨u, rfl⟩ := hπ x
    obtain ⟨v, rfl⟩ := hπ y
    rcases htwo u v with ⟨z, hu, hv⟩ | h
    · have hz : (Subgroup.zpowers z ⊔ N).map π = Subgroup.zpowers (π z) := by
        rw [Subgroup.map_sup, hmapN, sup_bot_eq, MonoidHom.map_zpowers]
      exact Or.inl ⟨π z, hz ▸ Subgroup.mem_map_of_mem π hu, hz ▸ Subgroup.mem_map_of_mem π hv⟩
    · right
      have h3 := congrArg (Subgroup.map π) h
      rw [Subgroup.map_sup, hmapN, sup_bot_eq, MonoidHom.map_closure, Set.image_pair,
        Subgroup.map_top_of_surjective π hπ] at h3
      exact h3
  have hM : ∀ S : Finset (FreeGroup (Option G)),
      (∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD 1) w ≠ 1) →
      ∃ g : G, g ≠ 1 ∧ ∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD g) w ≠ 1 := by
    classical
    intro S hS
    obtain ⟨g, hg, h⟩ := hmark (S.image (FreeGroup.map (Option.map Quotient.out))) (by
      intro w hw
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
      intro hmem
      apply hS w' hw'
      have h4 := ev_out N 1 w'
      rw [map_one] at h4
      rw [← h4]
      exact (hker _).mpr hmem)
    refine ⟨π g, fun h0 => hg ((hker g).mp h0), fun w hw h0 => ?_⟩
    apply h _ (Finset.mem_image_of_mem _ hw)
    rw [← hker]
    exact (ev_out N g w).trans h0
  haveI hinf : Infinite G := infinite_of_markov hM
  obtain ⟨τ, hτ, hT2, hnd⟩ := h2 G hπ.countable hM
  refine ⟨G, inferInstance, ⟨hinf, p, hp, card_of_two_gen p hp hexp htwo'⟩, nhds (1 : G),
    fun U hU => mem_of_mem_nhds hU, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    have hc : Filter.Tendsto (fun q : G × G => q.1 * q.2) (nhds ((1 : G), (1 : G))) (nhds 1) := by
      have := (continuous_mul (M := G)).tendsto ((1 : G), (1 : G))
      simpa using this
    have h5 := hc hU
    rw [Filter.mem_map, nhds_prod_eq, Filter.mem_prod_self_iff] at h5
    obtain ⟨V, hV, hVU⟩ := h5
    exact ⟨V, hV, fun x hx y hy => hVU (Set.mk_mem_prod hx hy)⟩
  · intro U hU
    have hc := (continuous_inv (G := G)).tendsto 1
    rw [inv_one] at hc
    exact hc hU
  · intro g U hU
    have hc : Continuous (fun x : G => g * x * g⁻¹) := by fun_prop
    have h6 := hc.tendsto 1
    rw [mul_one, mul_inv_cancel] at h6
    exact h6 hU
  · intro h7
    apply hnd
    apply discreteTopology_of_isOpen_singleton_one
    rw [isOpen_singleton_iff_nhds_eq_pure]
    exact h7
  · obtain ⟨a, ha⟩ := exists_ne (1 : G)
    exact ⟨{a}ᶜ, isOpen_compl_singleton.mem_nhds (by simpa using ha.symm),
      fun h8 => (h8 ▸ Set.mem_univ a : a ∈ ({a}ᶜ : Set G)) rfl⟩

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1
