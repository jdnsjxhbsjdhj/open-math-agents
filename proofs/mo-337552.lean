import OMAStatements.S_mo_337552
import Mathlib

namespace OMA.P_mo_337552

open OMA.S_mo_337552

lemma delta1_exists {G P D Pic : Type _} [Group G]
    [AddCommGroup P] [AddCommGroup D] [AddCommGroup Pic]
    [DistribMulAction G P] [DistribMulAction G D] [DistribMulAction G Pic]
    (j : P →+ D) (π : D →+ Pic)
    (hj : ∀ (g : G) (a : P), j (g • a) = g • j a) (hπ : ∀ (g : G) (a : D), π (g • a) = g • π a)
    (hj_inj : Function.Injective j) (hπ_surj : Function.Surjective π)
    (hex : ∀ d, π d = 0 ↔ ∃ p, j p = d)
    (hH1D : ∀ c : Z1 G D, c ∈ B1Sub G D) :
    ∃ (δ₁ : fixedSub G Pic →+ H1 G P)
      (ι : (fixedSub G D ⧸ (mapFixed j hj).range) →+ fixedSub G Pic),
      (∀ (x : fixedSub G Pic) (d : D), π d = x.1 →
        ∃ p : Z1 G P, (∀ g, j (p.1 g) = g • d - d) ∧ δ₁ x = QuotientAddGroup.mk p) ∧
      Function.Injective ι ∧ ι.range = δ₁.ker ∧ Function.Surjective δ₁ ∧
      (∀ d : fixedSub G D, ι (QuotientAddGroup.mk d) = mapFixed π hπ d) := by
  choose t ht using hπ_surj
  have liftP : ∀ (x : fixedSub G Pic) (d : D), π d = x.1 →
      ∃ p : Z1 G P, ∀ g, j (p.1 g) = g • d - d := by
    intro x d hd
    choose c hc using fun g : G => (hex (g • d - d)).mp (by rw [map_sub, hπ, hd, x.2 g, sub_self])
    exact ⟨⟨c, fun g h => hj_inj (by simp only [map_add, hj, hc, smul_sub, mul_smul]; abel)⟩, hc⟩
  let f : fixedSub G Pic → H1 G P := fun x => QuotientAddGroup.mk (liftP x _ (ht x.1)).choose
  have hspec : ∀ (x : fixedSub G Pic) (d : D), π d = x.1 →
      ∃ p : Z1 G P, (∀ g, j (p.1 g) = g • d - d) ∧ f x = QuotientAddGroup.mk p := by
    intro x d hd
    obtain ⟨p, hp⟩ := liftP x d hd
    have hp₀ := (liftP x _ (ht x.1)).choose_spec
    obtain ⟨pΔ, hpΔ⟩ := (hex (t x.1 - d)).mp (by rw [map_sub, ht, hd, sub_self])
    refine ⟨p, hp, QuotientAddGroup.eq.2 ⟨-pΔ, fun g => hj_inj ?_⟩⟩
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
      map_add, map_neg, map_sub, hj, hp₀, hp, smul_neg, hpΔ, smul_sub]
    abel
  let δ₁ : fixedSub G Pic →+ H1 G P := AddMonoidHom.mk' f fun x y => by
    obtain ⟨px, hpx, hfx⟩ := hspec x _ (ht x.1)
    obtain ⟨py, hpy, hfy⟩ := hspec y _ (ht y.1)
    obtain ⟨pxy, hpxy, hfxy⟩ := hspec (x + y) (t x.1 + t y.1) (by simp [ht])
    rw [hfxy, hfx, hfy, ← QuotientAddGroup.mk_add]
    congr 1
    ext g
    exact hj_inj (by
      simp only [AddSubgroup.coe_add, Pi.add_apply, map_add, hpxy, hpx, hpy, smul_add]
      abel)
  have hι_ker : (mapFixed j hj).range ≤ (mapFixed π hπ).ker := by
    rintro _ ⟨p, rfl⟩
    exact Subtype.ext ((hex (j p.1)).2 ⟨p.1, rfl⟩)
  let ι : (fixedSub G D ⧸ (mapFixed j hj).range) →+ fixedSub G Pic :=
    QuotientAddGroup.lift (mapFixed j hj).range (mapFixed π hπ) hι_ker
  refine ⟨δ₁, ι, hspec, ?_, le_antisymm ?_ fun x (hx : f x = 0) => ?_, ?_, fun _ => rfl⟩
  · -- ι injective
    refine (QuotientAddGroup.injective_lift_iff _ _ _).2
      (hι_ker.antisymm fun d (hd : mapFixed π hπ d = 0) => ?_)
    obtain ⟨p, hp⟩ := (hex d.1).mp (congrArg Subtype.val hd)
    exact ⟨⟨p, fun g => hj_inj (by rw [hj, hp, d.2 g])⟩, Subtype.ext hp⟩
  · -- ι.range ≤ δ₁.ker
    rintro _ ⟨⟨d⟩, rfl⟩
    obtain ⟨p, hp, hfx⟩ := hspec (mapFixed π hπ d) d.1 rfl
    show f (mapFixed π hπ d) = 0
    rw [hfx, QuotientAddGroup.eq_zero_iff]
    exact ⟨0, fun g => hj_inj (by simp [hp, d.2 g])⟩
  · -- δ₁.ker ≤ ι.range
    obtain ⟨p, hp, hfx⟩ := hspec x _ (ht x.1)
    rw [hfx, QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨p₀, hp₀⟩ := hx
    refine ⟨QuotientAddGroup.mk ⟨t x.1 - j p₀, fun g => ?_⟩, Subtype.ext ?_⟩
    · rw [smul_sub, sub_eq_sub_iff_sub_eq_sub, ← hp g, hp₀ g, map_sub, hj]
    · show π (t x.1 - j p₀) = x.1
      rw [map_sub, ht, (hex (j p₀)).mpr ⟨p₀, rfl⟩, sub_zero]
  · -- δ₁ surjective
    intro z
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨d, hd⟩ := hH1D ⟨fun g => j (p.1 g), fun g h => by simp only [p.2 g h, map_add, hj]⟩
    have hfix : π d ∈ fixedSub G Pic := fun g => by
      rw [← hπ, ← sub_eq_zero, ← map_sub, ← hd g]
      exact (hex _).2 ⟨_, rfl⟩
    obtain ⟨p', hp', hfx⟩ := hspec ⟨π d, hfix⟩ d rfl
    refine ⟨⟨π d, hfix⟩, hfx.trans ?_⟩
    congr 1
    ext g
    exact hj_inj ((hp' g).trans (hd g).symm)

lemma delta2_exists {G U M P : Type _} [Group G]
    [AddCommGroup U] [AddCommGroup M] [AddCommGroup P]
    [DistribMulAction G U] [DistribMulAction G M] [DistribMulAction G P]
    (i : U →+ M) (q : M →+ P)
    (hi : ∀ (g : G) (a : U), i (g • a) = g • i a) (hq : ∀ (g : G) (a : M), q (g • a) = g • q a)
    (hi_inj : Function.Injective i) (hq_surj : Function.Surjective q)
    (hex : ∀ m, q m = 0 ↔ ∃ u, i u = m)
    (hH1M : ∀ c : Z1 G M, c ∈ B1Sub G M) :
    ∃ δ₂ : H1 G P →+ H2 G U,
      (∀ (p : Z1 G P) (m : G → M), (∀ g, q (m g) = p.1 g) →
        ∃ u : Z2 G U, (∀ g h, i (u.1 (g, h)) = g • m h - m (g * h) + m g) ∧
          δ₂ (QuotientAddGroup.mk p) = QuotientAddGroup.mk u) ∧
      Function.Injective δ₂ ∧ δ₂.range = (mapH2 i hi).ker := by
  choose s hs using hq_surj
  have liftU : ∀ (p : Z1 G P) (m : G → M), (∀ g, q (m g) = p.1 g) →
      ∃ u : Z2 G U, ∀ g h, i (u.1 (g, h)) = g • m h - m (g * h) + m g := by
    intro p m hm
    choose c hc using fun g h : G => (hex (g • m h - m (g * h) + m g)).mp (by
      rw [map_add, map_sub, hq, hm h, hm (g * h), hm g, p.2 g h]
      abel)
    exact ⟨⟨fun x => c x.1 x.2, fun g h k => hi_inj (by
      simp only [map_zero, map_sub, map_add, hi, hc, smul_add, smul_sub, mul_smul, mul_assoc]
      abel)⟩, hc⟩
  let fZ : Z1 G P → H2 G U := fun p => QuotientAddGroup.mk (liftU p _ fun g => hs (p.1 g)).choose
  have hspecZ : ∀ (p : Z1 G P) (m : G → M), (∀ g, q (m g) = p.1 g) →
      ∃ u : Z2 G U, (∀ g h, i (u.1 (g, h)) = g • m h - m (g * h) + m g) ∧
        fZ p = QuotientAddGroup.mk u := by
    intro p m hm
    obtain ⟨u, hu⟩ := liftU p m hm
    have hu₀ := (liftU p _ fun g => hs (p.1 g)).choose_spec
    choose v hv using fun g => (hex (s (p.1 g) - m g)).mp (by rw [map_sub, hs, hm, sub_self])
    refine ⟨u, hu, QuotientAddGroup.eq.2 ⟨fun g => -v g, fun g h => hi_inj ?_⟩⟩
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
      map_add, map_sub, map_neg, hi, hu₀, hu, hv, smul_neg, smul_sub]
    abel
  let δZ : Z1 G P →+ H2 G U := AddMonoidHom.mk' fZ fun p₁ p₂ => by
    obtain ⟨u₁, hu₁, hf₁⟩ := hspecZ p₁ _ fun g => hs (p₁.1 g)
    obtain ⟨u₂, hu₂, hf₂⟩ := hspecZ p₂ _ fun g => hs (p₂.1 g)
    obtain ⟨u₁₂, hu₁₂, hf₁₂⟩ := hspecZ (p₁ + p₂) (fun g => s (p₁.1 g) + s (p₂.1 g))
      fun g => by simp [hs]
    rw [hf₁₂, hf₁, hf₂, ← QuotientAddGroup.mk_add]
    congr 1
    ext ⟨g, h⟩
    exact hi_inj (by
      simp only [AddSubgroup.coe_add, Pi.add_apply, map_add, hu₁₂, hu₁, hu₂, smul_add]
      abel)
  have hker_B1 : B1Sub G P ≤ δZ.ker := by
    rintro p ⟨x, hx⟩
    obtain ⟨u, hu, hf⟩ := hspecZ p (fun g => g • s x - s x) fun g => by
      rw [map_sub, hq, hs, hx g]
    show fZ p = 0
    rw [hf, QuotientAddGroup.eq_zero_iff]
    exact ⟨0, fun g h => hi_inj (by simp [hu, smul_sub, mul_smul])⟩
  let δ₂ : H1 G P →+ H2 G U := QuotientAddGroup.lift (B1Sub G P) δZ hker_B1
  refine ⟨δ₂, hspecZ, ?_, le_antisymm ?_ fun w hw => ?_⟩
  · -- δ₂ injective
    rw [injective_iff_map_eq_zero]
    rintro ⟨p⟩ hz
    obtain ⟨u, hu, hf⟩ := hspecZ p _ fun g => hs (p.1 g)
    change fZ p = 0 at hz
    rw [hf, QuotientAddGroup.eq_zero_iff] at hz
    obtain ⟨v, hv⟩ := hz
    obtain ⟨x, hx⟩ := hH1M ⟨fun g => s (p.1 g) - i (v g), fun g h => by
      have h1 := hu g h
      rw [hv g h, map_add, map_sub, hi] at h1
      simp only [smul_sub]
      linear_combination (norm := abel) h1⟩
    refine (QuotientAddGroup.eq_zero_iff p).2 ⟨q x, fun g => ?_⟩
    simpa [hs, hq, (hex (i (v g))).2 ⟨v g, rfl⟩] using congrArg q (hx g)
  · -- δ₂.range ≤ (mapH2 i hi).ker
    rintro _ ⟨⟨p⟩, rfl⟩
    obtain ⟨u, hu, hf⟩ := hspecZ p _ fun g => hs (p.1 g)
    show mapH2 i hi (fZ p) = 0
    rw [hf]
    exact (QuotientAddGroup.eq_zero_iff (mapZ2 i hi u)).2 ⟨fun g => s (p.1 g), hu⟩
  · -- (mapH2 i hi).ker ≤ δ₂.range
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective w
    obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff (mapZ2 i hi u)).1 hw
    change ∀ g h, i (u.1 (g, h)) = g • m h - m (g * h) + m g at hm
    let p : Z1 G P := ⟨fun g => q (m g), fun g h => by
      have h0 := (hex _).2 ⟨_, hm g h⟩
      rw [map_add, map_sub, hq] at h0
      linear_combination (norm := abel) -h0⟩
    obtain ⟨u', hu', hf⟩ := hspecZ p m fun _ => rfl
    refine ⟨p, hf.trans ?_⟩
    congr 1
    ext ⟨g, h⟩
    exact hi_inj (by rw [hu' g h, hm g h])

end OMA.P_mo_337552

theorem OMA.solution : type_of% @OMA.S_mo_337552.main := by
  intro G U M P D Pic _ _ _ _ _ _ _ _ _ _ _ i q j π hi hq hj hπ
    hi_inj hq_surj hex1 hj_inj hπ_surj hex2 hH1U hH1M hH1D
  obtain ⟨δ₁, ι, hspec₁, hι_inj, hι_rng, hδ₁_surj, hι_mk⟩ :=
    OMA.P_mo_337552.delta1_exists j π hj hπ hj_inj hπ_surj hex2 hH1D
  obtain ⟨δ₂, hspec₂, hδ₂_inj, hδ₂_rng⟩ :=
    OMA.P_mo_337552.delta2_exists i q hi hq hi_inj hq_surj hex1 hH1M
  have hker : (δ₂.comp δ₁).ker = (OMA.S_mo_337552.mapFixed π hπ).range := by
    rw [AddMonoidHom.ker_comp_of_injective _ _ hδ₂_inj, ← hι_rng]
    ext
    constructor
    · rintro ⟨⟨d⟩, rfl⟩; exact ⟨d, (hι_mk d).symm⟩
    · rintro ⟨d, rfl⟩; exact ⟨d, hι_mk d⟩
  have hrng : (δ₂.comp δ₁).range = (OMA.S_mo_337552.mapH2 i hi).ker := by
    rw [← hδ₂_rng]
    ext w
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨δ₁ x, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hδ₁_surj y
      exact ⟨x, rfl⟩
  refine ⟨fun p => ?_, δ₁, δ₂, ι, hspec₁, hspec₂, hι_inj, hι_rng, hδ₁_surj, hδ₂_inj, hδ₂_rng, hker,
    hrng, hker ▸ hrng ▸ ⟨QuotientAddGroup.quotientKerEquivRange _⟩, fun H x => ?_⟩
  · -- P^G = q(M^G)
    obtain ⟨m, hm⟩ := hq_surj p.1
    choose c hc using fun g : G => (hex1 (g • m - m)).mp (by rw [map_sub, hq, hm, p.2 g, sub_self])
    obtain ⟨u, hu⟩ := hH1U ⟨c, fun g h => hi_inj (by
      simp only [map_add, hi, hc, smul_sub, mul_smul]; abel)⟩
    refine ⟨⟨m - i u, fun g => ?_⟩, ?_⟩
    · rw [smul_sub, sub_eq_sub_iff_sub_eq_sub, ← hc, ← hi, ← map_sub]
      exact congrArg i (hu g)
    · rw [map_sub, hm, (hex1 (i u)).mpr ⟨u, rfl⟩, sub_zero]
  · -- restriction to H
    have hmem : δ₂ (δ₁ x) ∈ (OMA.S_mo_337552.mapH2 i hi).ker := hrng ▸ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (δ₂ (δ₁ x))
    rw [← hu] at hmem ⊢
    obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff (OMA.S_mo_337552.mapZ2 i hi u)).1 hmem
    exact (QuotientAddGroup.eq_zero_iff (OMA.S_mo_337552.mapZ2 (G := H) i (fun g a => hi g.1 a)
      (OMA.S_mo_337552.resZ2 H u))).2 ⟨fun g => m g.1, fun g h => hm g.1 h.1⟩
