import FormalConjectures.Wikipedia.EllipticCurveRank

-- Credit: @bigdegenenergy

/-!
Reduction R2 of EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.

Decomposes Bhargava-Shankar Theorem 4 (density at least 83.75 percent of rational elliptic
curves ordered by naive height have rank 0 or 1) without an abstract existential Selmer
function, using the canonical 5-descent quotient E(Q)/5E(Q) and the 5-torsion of the
Tate-Shafarevich group Sha(E)[5] from FormalConjecturesForMathlib:
- H1: Mordell-Weil finite generation of E(Q) over Z.
- H2: Finiteness of Sha(E)[5] for every rational elliptic curve E.
- H3: Bhargava-Shankar Theorem 1 (asymptotic average of |E(Q)/5E(Q)| * |Sha(E)[5]| is at most 6).
- H4: Bhargava-Shankar Theorem 6 with Dokchitser-Dokchitser 5-parity (odd 5-Selmer rank
      has lower density at least 11/40 = 0.275).
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter
open scoped BigOperators

/-- Mordell-Weil theorem over Q: E(Q) is finitely generated as a Z-module. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve, Module.Finite ℤ E.toWeierstrass.Point

/-- Finiteness of the 5-torsion of the Tate-Shafarevich group Sha(E)[5]. -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve, Finite {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}

/-- Bhargava-Shankar Theorem 1: the average size of the 5-Selmer group
|Sel_5(E)| = |E(Q)/5E(Q)| * |Sha(E)[5]| is at most 6. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    let sel5Card : RatEllipticCurve → ℕ := fun E =>
      Nat.card (E.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
      Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}
    (∑ᶠ E : heightLE H, (sel5Card E.1 : ℝ)) / (heightLE H).ncard ≤ 6 + ε

/-- Bhargava-Shankar Theorem 6 and Dokchitser-Dokchitser 5-parity: at least 11/40 = 0.275 of
rational elliptic curves ordered by naive height have odd 5-Selmer rank. -/
def H4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    let sel5Rank : RatEllipticCurve → ℕ := fun E =>
      Nat.log 5 (Nat.card (E.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
        Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0})
    ((11 / 40 : ℝ) - ε) * ((heightLE H).ncard : ℝ) ≤
      ({E ∈ heightLE H | Odd (sel5Rank E)}.ncard : ℝ)

lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  have himg : (f '' heightLE H) ⊆ S := by
    rintro _ ⟨E, hE, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have hA : E.A.natAbs ≤ H := by
      have ha1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    have hB : E.B.natAbs ≤ H := by
      have hb1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (hS.subset himg).of_finite_image hinj.injOn

lemma heightLE_nonempty (H : ℕ) (hH : 4 ≤ H) : (heightLE H).Nonempty := by
  let E₀ : RatEllipticCurve :=
    { A := 1
      B := 0
      reduced := by
        intro p hp ⟨hdvd1, _⟩
        have hle : p ^ 4 ≤ 1 := by
          exact_mod_cast Int.le_of_dvd (by norm_num) hdvd1
        have h1lt : 1 < p ^ 4 := one_lt_pow₀ hp.one_lt (by decide : 4 ≠ 0)
        omega
      Δ_ne_zero := by norm_num }
  refine ⟨E₀, ?_⟩
  change max (4 * (1 : ℤ).natAbs ^ 3) (27 * (0 : ℤ).natAbs ^ 2) ≤ H
  norm_num
  exact hH

lemma finite_quot_five_of_finite (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Finite (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) := by
  let N : Submodule ℤ G := LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  let Q := G ⧸ N
  have h5 : ∀ y : Q, (5 : ℤ) • y = 0 := by
    intro y
    obtain ⟨g, rfl⟩ := N.mkQ_surjective y
    rw [← N.mkQ.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨g, rfl⟩
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℤ Q)
  let f : (s → Fin 5) → Q := fun c => ∑ x : s, (c x : ℤ) • x.1
  refine Finite.of_surjective f ?_
  intro y
  have hy : y ∈ Submodule.span ℤ (s : Set Q) := by rw [hs]; trivial
  obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hy
  let c : s → Fin 5 := fun x => ⟨(g x.1 % 5).toNat, by omega⟩
  refine ⟨c, ?_⟩
  dsimp [f]
  have hterm : ∀ x : s, (c x : ℤ) • x.1 = g x.1 • x.1 := by
    intro x
    have hrem : (c x : ℤ) = g x.1 % 5 := by
      change (((g x.1 % 5).toNat : ℕ) : ℤ) = g x.1 % 5
      omega
    have hdiv : g x.1 = 5 * (g x.1 / 5) + g x.1 % 5 := by omega
    calc (c x : ℤ) • x.1
        = (g x.1 % 5) • x.1 := by rw [hrem]
      _ = (5 * (g x.1 / 5) + g x.1 % 5) • x.1 := by
          rw [add_smul, mul_smul, smul_comm, h5 x.1, smul_zero, zero_add]
      _ = g x.1 • x.1 := by rw [← hdiv]
  calc ∑ x : s, (c x : ℤ) • x.1
      = ∑ x : s, g x.1 • x.1 := Finset.sum_congr rfl fun x _ => hterm x
    _ = ∑ x ∈ s, g x • x := Finset.sum_coe_sort s (fun x => g x • x)
    _ = y := hg

lemma five_pow_finrank_le_card_quot (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    5 ^ Module.finrank ℤ G ≤
      Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) := by
  let N : Submodule ℤ G := LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  have : Finite (G ⧸ N) := finite_quot_five_of_finite G
  let F := G ⧸ Submodule.torsion ℤ G
  have : Module.Finite ℤ F := inferInstance
  have : Module.IsTorsionFree ℤ F := Submodule.QuotientTorsion.instIsTorsionFree
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let r : ℕ := Module.finrank ℤ F
  have hr : r = Module.finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let b : Module.Basis (Fin r) ℤ F := Module.finBasis ℤ F
  let φ : G →ₗ[ℤ] (Fin r → ZMod 5) :=
    { toFun := fun g i => (b.equivFun ((Submodule.torsion ℤ G).mkQ g) i : ZMod 5)
      map_add' := fun g₁ g₂ => by
        ext i
        simp only [map_add, Pi.add_apply, Int.cast_add]
      map_smul' := fun c g => by
        ext i
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul,
          RingHom.id_apply] }
  have h5z : (5 : ZMod 5) = 0 := by decide
  have hker : N ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    change (φ ((5 : ℤ) • g)) i = 0
    rw [φ.map_smul]
    simp [zsmul_eq_mul, h5z]
  let ψ : (G ⧸ N) →ₗ[ℤ] (Fin r → ZMod 5) := N.liftQ φ hker
  have hsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨g, hg⟩ :=
      (Submodule.torsion ℤ G).mkQ_surjective (b.equivFun.symm (fun i => ((v i).val : ℤ)))
    refine ⟨N.mkQ g, ?_⟩
    change φ g = v
    ext i
    change (b.equivFun ((Submodule.torsion ℤ G).mkQ g) i : ZMod 5) = v i
    rw [hg, b.equivFun.apply_symm_apply]
    exact ZMod.natCast_zmod_val (v i)
  have hcard := Nat.card_le_card_of_surjective ψ hsurj
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  rw [hr] at hcard
  exact hcard

private lemma charge (r s : ℕ) (hrs : r ≤ s) :
    25 + 4 * (if Odd s then 1 else 0) - 24 * (if r = 0 ∨ r = 1 then 1 else 0) ≤
      (5 : ℝ) ^ s := by
  by_cases hr : r = 0 ∨ r = 1
  · simp only [hr, if_true]
    by_cases hs : Odd s
    · have hs1 : 1 ≤ s := by
        by_contra! hn
        have : s = 0 := by omega
        simp [this] at hs
      rw [if_pos hs]
      calc _ = (5 : ℝ) ^ (1 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs1
    · rw [if_neg hs]
      calc _ = (5 : ℝ) ^ (0 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.zero_le s)
  · simp only [hr, if_false, mul_zero, sub_zero]
    have h2 : 2 ≤ s := by omega
    by_cases hs : Odd s
    · have h3 : 3 ≤ s := by
        by_contra! hn
        have heq : s = 2 := by omega
        subst s
        exact (by decide : ¬ Odd (2 : ℕ)) hs
      rw [if_pos hs]
      calc _ ≤ (5 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) h3
    · rw [if_neg hs]
      calc _ = (5 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) h2

private lemma rank_le_sel5Rank_and_pow_le (E : RatEllipticCurve)
    (hmw : Module.Finite ℤ E.toWeierstrass.Point)
    (hsha : Finite {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}) :
    let sel5Card : ℕ :=
      Nat.card (E.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
      Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}
    E.rank ≤ Nat.log 5 sel5Card ∧ (5 : ℝ) ^ Nat.log 5 sel5Card ≤ (sel5Card : ℝ) := by
  intro sel5Card
  have hq : 5 ^ E.rank ≤
      Nat.card (E.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) :=
    five_pow_finrank_le_card_quot E.toWeierstrass.Point
  have hne : Nonempty {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0} :=
    ⟨⟨0, by simp⟩⟩
  have hshapos : 1 ≤ Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0} :=
    Nat.card_pos
  have hpow : 5 ^ E.rank ≤ sel5Card := by
    simpa [sel5Card] using Nat.mul_le_mul hq hshapos
  have hne0 : sel5Card ≠ 0 := by
    have : 0 < 5 ^ E.rank := by positivity
    omega
  refine ⟨Nat.le_log_of_pow_le (by norm_num : 1 < 5) hpow, ?_⟩
  exact_mod_cast Nat.pow_log_le_self 5 hne0

theorem main : H1 → H2 → H3 → H4 →
    type_of% @EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one := by
  classical
  intro hmw hsha hmean hodd
  let sel5Card : RatEllipticCurve → ℕ := fun E =>
    Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
    Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}
  let sel5Rank : RatEllipticCurve → ℕ := fun E => Nat.log 5 (sel5Card E)
  let d : ℕ → ℝ :=
    fun H => ({E ∈ heightLE H | E.rank = 0 ∨ E.rank = 1}.ncard / (heightLE H).ncard : ℝ)
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop d := by
    refine Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := (1 : ℝ)) ?_
    filter_upwards with H
    apply div_le_one_of_le₀ _ (by positivity)
    have hsub : {E ∈ heightLE H | E.rank = 0 ∨ E.rank = 1} ⊆ heightLE H := fun _ hE => hE.1
    exact_mod_cast Set.ncard_le_ncard hsub (heightLE_finite H)
  have hbound : ∀ δ : ℝ, 0 < δ → (0.8375 : ℝ) - δ ≤ atTop.liminf d := by
    intro δ hδ
    refine Filter.le_liminf_of_le hcob ?_
    filter_upwards [hmean δ hδ, hodd δ hδ, eventually_ge_atTop 4] with H hHmean hHodd hH4
    have hfin : (heightLE H).Finite := heightLE_finite H
    have hne : (heightLE H).Nonempty := heightLE_nonempty H hH4
    let T := hfin.toFinset
    have hT : (T : Set RatEllipticCurve) = heightLE H := Set.Finite.coe_toFinset hfin
    have hcardH : (heightLE H).ncard = T.card := Set.ncard_eq_toFinset_card _ hfin
    have hTpos : (0 : ℝ) < (T.card : ℝ) := by
      have : 0 < (heightLE H).ncard := (Set.ncard_pos hfin).mpr hne
      rw [hcardH] at this
      exact_mod_cast this
    let G := T.filter fun E => E.rank = 0 ∨ E.rank = 1
    let O := T.filter fun E => Odd (sel5Rank E)
    have hGset : (G : Set RatEllipticCurve) = {E ∈ heightLE H | E.rank = 0 ∨ E.rank = 1} := by
      ext E
      simp [G, T]
    have hOset : (O : Set RatEllipticCurve) = {E ∈ heightLE H | Odd (sel5Rank E)} := by
      ext E
      simp [O, T]
    have hGcard : {E ∈ heightLE H | E.rank = 0 ∨ E.rank = 1}.ncard = G.card := by
      rw [← hGset, Set.ncard_coe_finset]
    have hOcard : {E ∈ heightLE H | Odd (sel5Rank E)}.ncard = O.card := by
      rw [← hOset, Set.ncard_coe_finset]
    have hsum_eq : (∑ᶠ E : heightLE H, (sel5Card E.1 : ℝ)) = ∑ E ∈ T, (sel5Card E : ℝ) := by
      rw [finsum_set_coe_eq_finsum_mem (f := fun E => (sel5Card E : ℝ)),
        finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hmeanT : (∑ E ∈ T, (sel5Card E : ℝ)) ≤ (6 + δ) * (T.card : ℝ) := by
      change (∑ᶠ E : heightLE H, (sel5Card E.1 : ℝ)) / (heightLE H).ncard ≤ 6 + δ at hHmean
      rw [hsum_eq, hcardH] at hHmean
      exact (div_le_iff₀ hTpos).mp hHmean
    have hoddT : ((11 / 40 : ℝ) - δ) * (T.card : ℝ) ≤ (O.card : ℝ) := by
      change ((11 / 40 : ℝ) - δ) * ((heightLE H).ncard : ℝ) ≤
        ({E ∈ heightLE H | Odd (sel5Rank E)}.ncard : ℝ) at hHodd
      rw [hcardH, hOcard] at hHodd
      exact hHodd
    have hOdds : (∑ E ∈ T, if Odd (sel5Rank E) then (1 : ℝ) else 0) = (O.card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [O]
    have hGoods : (∑ E ∈ T, if E.rank = 0 ∨ E.rank = 1 then (1 : ℝ) else 0) = (G.card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [G]
    let weight (E : RatEllipticCurve) : ℝ :=
      25 + 4 * (if Odd (sel5Rank E) then 1 else 0) -
        24 * (if E.rank = 0 ∨ E.rank = 1 then 1 else 0)
    have hWsum : (∑ E ∈ T, weight E) =
        25 * (T.card : ℝ) + 4 * (O.card : ℝ) - 24 * (G.card : ℝ) := by
      dsimp [weight]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hOdds, hGoods]
      simp [mul_comm]
    have hcost : 25 * (T.card : ℝ) + 4 * (O.card : ℝ) - 24 * (G.card : ℝ) ≤
        ∑ E ∈ T, (sel5Card E : ℝ) := by
      rw [← hWsum]
      refine Finset.sum_le_sum fun E _ => ?_
      obtain ⟨hrle, hpowle⟩ := rank_le_sel5Rank_and_pow_le E (hmw E) (hsha E)
      exact (charge E.rank (sel5Rank E) hrle).trans hpowle
    have hGineq : ((0.8375 : ℝ) - δ) * (T.card : ℝ) ≤ (G.card : ℝ) := by
      have hT0 : (0 : ℝ) ≤ T.card := hTpos.le
      nlinarith [hcost, hmeanT, hoddT, hδ, hT0]
    show (0.8375 : ℝ) - δ ≤ d H
    dsimp [d]
    rw [hcardH, hGcard]
    exact (le_div_iff₀ hTpos).mpr hGineq
  change (0.8375 : ℝ) ≤ atTop.liminf d
  by_contra! hlt
  have hδ : (0 : ℝ) < (0.8375 - atTop.liminf d) / 2 := by linarith
  have hle := hbound ((0.8375 - atTop.liminf d) / 2) hδ
  linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2
