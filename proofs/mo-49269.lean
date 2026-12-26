import OMAStatements.S_mo_49269
-- Earlier partial proof by: claude-opus-5-6
open OMA.S_mo_49269

/-!
We write H for the tower subgroup. Restriction and reduction modulo T give a
map from rational cocycles to the generator-fixed part S of the discrete
Selmer group. Pairing all Qp-multiples with the characters of S gives a
Qp-linear map on Selmer classes. Its kernel consists exactly of inflations
from the cyclotomic quotient.

The dimension bound follows by rank-nullity. To detect vanishing it suffices
to produce a single class outside the kernel whenever the rational dual of S
is nonzero. We construct a compatible sequence in S, lift it to H and extend
the resulting cocycle to the full group. Finite dimension of the rational dual
is used in the construction of the sequence.
-/

universe u

namespace OMA.S_mo_49269_aux
open Module Filter Topology Polynomial
open scoped TensorProduct

theorem baer (p : ℕ) [Fact p.Prime] : Module.Baer ℤ_[p] (Divisible p) := by
  intro I g
  set a := Submodule.IsPrincipal.generator I with ha_def
  have ha : I = Ideal.span {a} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have haI : a ∈ I := ha ▸ Submodule.mem_span_singleton_self a
  by_cases ha0 : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    rw [ha, ha0, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    have : (⟨c • (0 : ℤ_[p]), hx⟩ : I) = 0 := by ext; simp
    simp only [smul_zero] at this ⊢
    rw [LinearMap.zero_apply]
    have h0 : (⟨0, by simp at hx ⊢⟩ : I) = 0 := rfl
    rw [h0, map_zero]
  · obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (g ⟨a, haI⟩)
    refine ⟨LinearMap.toSpanSingleton ℤ_[p] _ (Submodule.Quotient.mk (q / (a : ℚ_[p]))),
      fun x hx => ?_⟩
    have hx' := hx
    rw [ha, Submodule.mem_span_singleton] at hx'
    obtain ⟨c, rfl⟩ := hx'
    have : (⟨c • a, hx⟩ : I) = c • ⟨a, haI⟩ := rfl
    rw [LinearMap.toSpanSingleton_apply, this, LinearMap.map_smul g, ← hq,
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
    congr 1
    have ha' : (a : ℚ_[p]) ≠ 0 := by rwa [Ne, PadicInt.coe_eq_zero]
    simp only [Algebra.smul_def, PadicInt.algebraMap_apply, PadicInt.coe_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
    field_simp

theorem range_sub_one {R S Q : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    [AddCommGroup Q] [Module R Q] (hQ : Module.Baer R Q) (U : Module.End R S)
    (φ : S →ₗ[R] Q) (hφ : ∀ s ∈ LinearMap.ker (U - 1), φ s = 0) :
    ∃ ψ : S →ₗ[R] Q, ψ ∘ₗ (U - 1) = φ := by
  set V := U - 1 with hV
  have hle : LinearMap.ker V ≤ LinearMap.ker φ := fun s hs => hφ s hs
  let χ : LinearMap.range V →ₗ[R] Q :=
    (LinearMap.ker V).liftQ φ hle ∘ₗ V.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := hQ.extension_property (LinearMap.range V).subtype
    Subtype.val_injective χ
  refine ⟨ψ, LinearMap.ext fun s => ?_⟩
  have h1 : ψ (V s) = χ ⟨V s, LinearMap.mem_range_self V s⟩ := by
    rw [← hψ]; rfl
  rw [LinearMap.comp_apply, h1]
  simp only [χ, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem eigenspace_finrank (p : ℕ) [Fact p.Prime] {S : Type*} [AddCommGroup S]
    [Module ℤ_[p] S] (U : Module.End ℤ_[p] S)
    [FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] (S →ₗ[ℤ_[p]] Divisible p))] :
    finrank ℚ_[p]
        (Module.End.eigenspace (LinearMap.baseChange ℚ_[p] (LinearMap.lcomp ℤ_[p] (Divisible p) U)) 1) =
      finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] (LinearMap.ker (U - 1) →ₗ[ℤ_[p]] Divisible p)) := by
  set F := LinearMap.lcomp ℤ_[p] (Divisible p) U with hF
  set G := F - 1 with hG
  set res := LinearMap.lcomp ℤ_[p] (Divisible p) (LinearMap.ker (U - 1)).subtype with hres
  have hGapp : ∀ ψ : S →ₗ[ℤ_[p]] Divisible p, G ψ = ψ ∘ₗ (U - 1) := by
    intro ψ; ext s; simp [hG, hF]
  have hex : Function.Exact G res := by
    intro φ
    constructor
    · intro h
      have hφ : ∀ s ∈ LinearMap.ker (U - 1), φ s = 0 := by
        intro s hs
        have := LinearMap.congr_fun h ⟨s, hs⟩
        simpa [hres] using this
      obtain ⟨ψ, hψ⟩ := range_sub_one (baer p) U φ hφ
      exact ⟨ψ, by rw [hGapp, hψ]⟩
    · rintro ⟨ψ, rfl⟩
      ext ⟨s, hs⟩
      rw [hGapp]
      simp only [hres, LinearMap.lcomp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.zero_apply]
      rw [LinearMap.mem_ker] at hs
      rw [hs, map_zero]
  have hsurj : Function.Surjective res := by
    intro χ
    obtain ⟨ψ, hψ⟩ := (baer p).extension_property (LinearMap.ker (U - 1)).subtype
      Subtype.val_injective χ
    exact ⟨ψ, hψ⟩
  have hexT := lTensor_exact ℚ_[p] hex hsurj
  have hsurjT := LinearMap.lTensor_surjective ℚ_[p] hsurj
  set bG := LinearMap.baseChange ℚ_[p] G with hbG
  set bres := LinearMap.baseChange ℚ_[p] res with hbres
  have hexB : Function.Exact bG bres := by
    rw [hbG, hbres, LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact hexT
  have hsurjB : Function.Surjective bres := by
    rw [hbres, LinearMap.baseChange_eq_ltensor]; exact hsurjT
  have heig : Module.End.eigenspace (LinearMap.baseChange ℚ_[p] F) 1 = LinearMap.ker bG := by
    rw [Module.End.eigenspace_def, one_smul, hbG, hG, LinearMap.baseChange_sub,
      LinearMap.baseChange_one]
  have : Module.Finite ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] (LinearMap.ker (U - 1) →ₗ[ℤ_[p]] Divisible p)) :=
    Module.Finite.of_surjective bres hsurjB
  have h1 := LinearMap.finrank_range_add_finrank_ker bG
  have h2 := LinearMap.finrank_range_add_finrank_ker bres
  have hker : LinearMap.ker bres = LinearMap.range bG := LinearMap.exact_iff.mp hexB
  have hran : LinearMap.range bres = ⊤ := LinearMap.range_eq_top.mpr hsurjB
  rw [hker] at h2
  rw [hran, finrank_top] at h2
  rw [heig]
  omega


theorem order_eq {p : ℕ} [Fact p.Prime] (P : Polynomial ℚ_[p]) (hP : P ≠ 0) (e L : ℚ_[p] → ℚ_[p])
    (z : ℚ_[p]) (he : AnalyticAt ℚ_[p] e z) (hez : e z ≠ 0)
    (hL : ∀ᶠ s in 𝓝 z, L s = e s * P.eval (1 + (s - z))) :
    analyticOrderAt L z = (P.rootMultiplicity 1 : ℕ∞) := by
  set m := P.rootMultiplicity 1 with hm
  set Q := P /ₘ (Polynomial.X - Polynomial.C 1) ^ m with hQ
  have hPQ : (Polynomial.X - Polynomial.C 1) ^ m * Q = P := pow_mul_divByMonic_rootMultiplicity_eq P 1
  have hQ1 : Q.eval 1 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hP
  have hlin : AnalyticAt ℚ_[p] (fun s : ℚ_[p] => 1 + (s - z)) z :=
    analyticAt_const.add (analyticAt_id.sub analyticAt_const)
  have hQan : AnalyticAt ℚ_[p] (fun s => Q.eval (1 + (s - z))) z := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hlin.aeval_polynomial Q
  set g : ℚ_[p] → ℚ_[p] := fun s => e s * Q.eval (1 + (s - z)) with hgdef
  have hg : AnalyticAt ℚ_[p] g z := he.mul hQan
  have hgz : g z ≠ 0 := by simp [hgdef, hez, hQ1]
  have hF : AnalyticAt ℚ_[p] (fun s => (s - z) ^ m • g s) z :=
    ((analyticAt_id.sub analyticAt_const).pow m).smul hg
  have hLF : L =ᶠ[𝓝 z] fun s => (s - z) ^ m • g s := by
    filter_upwards [hL] with s hs
    rw [hs, ← hPQ]
    simp only [hgdef, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul, add_sub_cancel_left]
    ring
  rw [analyticOrderAt_congr hLF]
  exact hF.analyticOrderAt_eq_natCast.mpr ⟨g, hg, hgz, Filter.Eventually.of_forall fun _ => rfl⟩

end OMA.S_mo_49269_aux

-- A coordinate on the cyclotomic quotient. Reduction modulo p² detects
-- torsion, and the Mahler expansion interpolates powers of a principal unit.

open OMA.S_mo_49269
namespace OMA.Cycl
noncomputable section
open Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem tiny_root (x : ℤ_[p]) (hx : PadicInt.toZModPow 2 x = 1)
    (n : ℕ) (hn : 0 < n) (h : x ^ n = 1) : x = 1 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn1 : n = 1
    · simpa [hn1] using h
    obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hm' : m < q * m := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hm
    apply ih m hm' x hx hm
    by_contra hx'
    have he := geom_sum_mul (x ^ m) q
    rw [← pow_mul, Nat.mul_comm m, h, sub_self] at he
    have hz := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hx')
    apply_fun PadicInt.toZModPow (p := p) 2 at hz
    simp [hx] at hz
    have hd : p ^ 2 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hpq := (Nat.dvd_prime hq).mp (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd)
    rcases hpq with h1 | rfl
    · exact hp.out.ne_one h1
    · have hh : p ^ 2 ∣ p ^ 1 := by simpa using hd
      exact (by decide : ¬ (2 : ℕ) ≤ 1) ((Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hh)

def expo (p : ℕ) := Nat.card (ZMod (p ^ 2))ˣ

theorem expo_pos : 0 < expo p := Nat.card_pos

theorem expo_mod (x : ℤ_[p]ˣ) : PadicInt.toZModPow 2 (x ^ expo p).val = 1 := by
  let y := Units.map (PadicInt.toZModPow (p := p) 2).toMonoidHom x
  have hy : y ^ expo p = 1 := pow_card_eq_one'
  apply_fun Units.val at hy
  rw [Units.val_pow_eq_pow_val, map_pow]
  rw [Units.val_pow_eq_pow_val] at hy
  exact hy

theorem torsion_iff (x : ℤ_[p]ˣ) :
    x ∈ CommGroup.torsion ℤ_[p]ˣ ↔ x ^ expo p = 1 := by
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine ⟨?_, fun h => ⟨_, expo_pos, h⟩⟩
  rintro ⟨k, hk, he⟩
  apply Units.ext
  apply tiny_root _ (expo_mod x) k hk
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm, pow_mul, he, one_pow, Units.val_one]

variable (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime]

theorem memH (g : G K) : g ∈ tower K p ↔ (cyclo K p g) ^ expo p = 1 :=
  torsion_iff _

theorem cycCont : Continuous (cyclo K p) :=
  cyclotomicCharacter.continuous p K (AlgebraicClosure K)

theorem closedH : IsClosed (tower K p : Set (G K)) := by
  have eq : (tower K p : Set (G K)) = {g | (cyclo K p g) ^ expo p = 1} :=
    Set.ext (memH K p)
  rw [eq]
  exact isClosed_eq ((cycCont K p).pow _) continuous_const

variable [NumberField K]

theorem cyc_ne : ∃ g : G K, g ∉ tower K p := by
  have hp0 := hp.out.pos
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  have : IsAlgClosure ℚ (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  let L := AlgebraicClosure K
  let B := K →ₐ[ℚ] L
  let k := Nat.card (Equiv.Perm B)
  have hk : 0 < k := Nat.card_pos
  let a := p + 1
  have ha : 1 < a := Nat.lt_succ_of_le hp.out.one_le
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (a ^ (k * expo p)) hp.out.one_lt
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p ^ j)
  have hcop : a.Coprime (p ^ j) := (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)).pow_right _
  have hc : IsConjRoot ℚ (ζ ^ a) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hζ (by positivity),
      ← Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime a hcop) (by positivity)]
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  let e : Equiv.Perm B :=
    { toFun := fun f => σ.toAlgHom.comp f
      invFun := fun f => σ.symm.toAlgHom.comp f
      left_inv := fun f => by ext x; exact σ.symm_apply_apply _
      right_inv := fun f => by ext x; exact σ.apply_symm_apply _ }
  have he (i : ℕ) (f : B) (x : K) : ((e ^ i) f) x = (σ ^ i) (f x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply]
      exact congrArg σ ih
  have hfix (x : K) : (σ ^ k) (algebraMap K L x) = algebraMap K L x := by
    have h1 := he k (IsScalarTower.toAlgHom ℚ K L) x
    rw [show e ^ k = 1 from pow_card_eq_one'] at h1
    exact h1.symm
  let g : G K := AlgEquiv.ofRingEquiv (f := (σ ^ k).toRingEquiv) hfix
  refine ⟨g, fun h => ?_⟩
  have hχ : cyclo K p (g ^ expo p) = 1 := by rw [map_pow, ← memH]; exact h
  have hact : (g ^ expo p) ζ = ζ ^ ((cyclo K p (g ^ expo p)).val.toZModPow j).val :=
    cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (G K) (AlgebraicClosure K) (g ^ expo p)) ζ hζ.pow_eq_one
  have hj1 : 1 < p ^ j := (one_lt_pow₀ ha (Nat.mul_pos hk (expo_pos (p := p))).ne').trans hj
  rw [hχ, Units.val_one, map_one, ZMod.val_one'' hj1.ne', pow_one] at hact
  have hpow (i : ℕ) : (σ ^ i) ζ = ζ ^ (a ^ i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hσ, ← pow_mul, ← pow_succ']
  have hg (i : ℕ) : (g ^ i) ζ = (σ ^ (k * i)) ζ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, Nat.mul_succ, Nat.add_comm, pow_add, AlgEquiv.mul_apply]
      rfl
  rw [hg, hpow] at hact
  have hgt : 1 < a ^ (k * expo p) := one_lt_pow₀ ha (Nat.mul_pos hk (expo_pos (p := p))).ne'
  have h1 : ζ ^ (a ^ (k * expo p) - 1) = 1 := by
    apply mul_right_cancel₀ (hζ.ne_zero (by positivity))
    rw [← pow_succ, Nat.sub_add_cancel hgt.le, hact, one_mul]
  have hdiv := (hζ.pow_eq_one_iff_dvd _).mp h1
  have := Nat.le_of_dvd (by omega) hdiv
  omega


theorem pow_embed (x : ℤ_[p]) (hx : ‖x - 1‖ < 1)
    (hinf : ∀ m : ℕ, 0 < m → x ^ m ≠ 1) :
    ∃ f : ℤ_[p] → ℤ_[p], Continuous f ∧ Function.Injective f ∧ f 0 = 1 ∧ f 1 = x ∧
      ∀ a b, f (a + b) = f a * f b := by
  let f := PadicInt.mahlerSeries (p := p) (fun n => (x - 1) ^ n)
  have hn (n : ℕ) : f n = x ^ n := by
    have h := PadicInt.mahlerSeries_apply_nat (p := p)
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx) (le_refl n)
    have he := add_pow (x - 1) 1 n
    rw [sub_add_cancel] at he
    rw [he]
    simpa [f, nsmul_eq_mul, mul_comm] using h
  have hf : Continuous f := f.continuous
  have h0 : f 0 = 1 := by simpa using hn 0
  have h1 : f 1 = x := by simpa using hn 1
  have hadd : ∀ a b, f (a + b) = f a * f b := by
    apply PadicInt.denseRange_natCast.induction_on₂ (p := fun a b => f (a + b) = f a * f b)
    · exact isClosed_eq (hf.comp (continuous_fst.add continuous_snd))
        ((hf.comp continuous_fst).mul (hf.comp continuous_snd))
    · intro a b
      rw [← Nat.cast_add, hn, hn, hn, pow_add]
  refine ⟨f, hf, ?_, h0, h1, hadd⟩
  intro a b hab
  have hk : f (a - b) = 1 := by
    rw [sub_eq_add_neg, hadd, hab, ← hadd, add_neg_cancel, h0]
  by_contra hone
  have hnz := sub_ne_zero.mpr hone
  have hm (y : ℤ_[p]) : f (y * (a - b)) = 1 := by
    refine PadicInt.denseRange_natCast.induction_on (p := fun y => f (y * (a - b)) = 1)
      y (isClosed_eq (hf.comp (continuous_id.mul continuous_const)) continuous_const) ?_
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, hk, ih, one_mul]
  have hy := hm ((PadicInt.unitCoeff hnz)⁻¹).val
  have hu := PadicInt.unitCoeff_spec hnz
  set v := (a - b).valuation
  set w := PadicInt.unitCoeff hnz
  rw [hu] at hy
  rw [← mul_assoc, Units.inv_mul, one_mul, ← Nat.cast_pow, hn] at hy
  exact hinf _ (pow_pos hp.out.pos v) hy

theorem cyclo_coordinate (γ : G K)
    (hγ : Dense {g : G K | ∃ m : ℤ, g * (γ ^ m)⁻¹ ∈ tower K p}) :
    ∃ l : G K → ℤ_[p], Continuous l ∧ l γ = 1 ∧ (∀ a b, l (a * b) = l a + l b) ∧
      (∀ g, l g = 0 ↔ g ∈ tower K p) := by
  have hn : γ ∉ tower K p := by
    intro h
    obtain ⟨g,hg⟩ := cyc_ne K p
    apply hg
    apply closure_minimal _ (closedH K p) (hγ g)
    rintro y ⟨m,hm⟩
    simpa using (tower K p).mul_mem hm ((tower K p).zpow_mem h m)
  let χ : G K →* ℤ_[p]ˣ := (powMonoidHom (α := ℤ_[p]ˣ) (expo p)).comp (cyclo K p)
  have hχ : Continuous (fun g => (χ g).val) :=
    Units.continuous_val.comp ((cycCont K p).pow _)
  have hχker (g : G K) : χ g = 1 ↔ g ∈ tower K p := (memH K p g).symm
  have hsmall : ‖(χ γ).val - 1‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd]
    have hf : (χ γ).val - 1 ∈ RingHom.ker (PadicInt.toZModPow 2) := by
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
      exact expo_mod _
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hf
    exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hf
  have hi (m : ℕ) (hm : 0 < m) (he : (χ γ).val ^ m = 1) : False := by
    apply hn
    rw [tower, Subgroup.mem_comap, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    refine ⟨expo p * m, Nat.mul_pos expo_pos hm, ?_⟩
    rw [pow_mul]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact he
  obtain ⟨f, hf, hinj, h0, h1, hadd⟩ := pow_embed p _ hsmall hi
  have hm (m : ℤ) : f m = (χ (γ ^ m)).val := by
    induction m using Int.induction_on with
    | zero => simp [h0]
    | succ m ih =>
      rw [Int.cast_add, Int.cast_one, hadd, ih, h1, zpow_add, zpow_one, map_mul, Units.val_mul]
    | pred m ih =>
      apply mul_right_cancel₀ (χ γ).ne_zero
      rw [← h1, ← hadd, Int.cast_sub, Int.cast_one, sub_add_cancel, ih, h1, ← Units.val_mul,
        ← map_mul, zpow_sub, zpow_one, inv_mul_cancel_right]
  have hr (g : G K) : (χ g).val ∈ Set.range f := by
    apply closure_minimal _ ((isCompact_range hf).isClosed.preimage hχ) (hγ g)
    rintro y ⟨m,hy⟩
    rw [← hχker, map_mul, map_inv, mul_inv_eq_one] at hy
    exact ⟨m, (hm m).trans (congrArg Units.val hy.symm)⟩
  choose l hl using hr
  refine ⟨l, (hf.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr ?_,
    hinj ((hl γ).trans h1.symm), ?_, ?_⟩
  · have he : f ∘ l = fun g => (χ g).val := funext hl
    rw [he]; exact hχ
  · intro a b; apply hinj; rw [hadd, hl, hl, hl, map_mul, Units.val_mul]
  · intro g; rw [← hinj.eq_iff, hl, h0, ← hχker, ← Units.val_one (α := ℤ_[p]), Units.ext_iff]

end
end OMA.Cycl

-- Put the evaluation topology on the algebraic dual. Use compactness of
-- T to lift compatible reductions, and finite dimension to close coboundaries.

open OMA.S_mo_49269
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
variable {p d : ℕ} [hp : Fact p.Prime]

def ev (f : W p d) : (Fin d → ℚ_[p]) → ℚ_[p] := fun x => f x

instance topW : TopologicalSpace (W p d) :=
  TopologicalSpace.induced ev inferInstance

theorem contW {Y : Type*} [TopologicalSpace Y] {f : Y → W p d} :
    Continuous f ↔ ∀ x, Continuous (fun y => f y x) :=
  continuous_induced_rng.trans continuous_pi_iff

instance sepW : T2Space (W p d) :=
  (show IsEmbedding (ev (p := p) (d := d)) from
    ⟨⟨rfl⟩, fun _ _ h => LinearMap.ext (congrFun h)⟩).t2Space

instance groupW : IsTopologicalAddGroup (W p d) where
  continuous_add := contW.mpr fun x =>
    ((contW.mp continuous_fst) x).add ((contW.mp continuous_snd) x)
  continuous_neg := contW.mpr fun x => ((contW.mp continuous_id) x).neg

instance smulW : ContinuousSMul ℚ_[p] (W p d) where
  continuous_smul := contW.mpr fun x =>
    continuous_fst.mul ((contW.mp continuous_snd) x)


theorem castSm {E : Type*} [AddCommGroup E] [Module ℤ_[p] E] [Module ℚ_[p] E]
    [IsScalarTower ℤ_[p] ℚ_[p] E] (a : ℤ_[p]) (x : E) :
    (a : ℚ_[p]) • x = a • x := IsScalarTower.algebraMap_smul ℚ_[p] a x

theorem castP {E : Type*} [AddCommGroup E] [Module ℤ_[p] E] [Module ℚ_[p] E]
    [IsScalarTower ℤ_[p] ℚ_[p] E] (x : E) :
    (p : ℚ_[p]) • x = (p : ℤ_[p]) • x := by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

def den (p : ℕ) [Fact p.Prime] (k : ℕ) : ℚ_[p] := ((p : ℚ_[p]) ^ k)⁻¹

theorem pne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero

theorem pmul (k : ℕ) : (p : ℚ_[p]) * den p (k+1) = den p k := by
  unfold den
  rw [pow_succ, mul_inv_rev, mul_inv_cancel_left₀ pne]

theorem psmul (k : ℕ) : (p : ℤ_[p]) • den p (k+1) = den p k := by
  rw [← castP, smul_eq_mul, pmul]

theorem pzero : Tendsto (fun k : ℕ => (p : ℚ_[p]) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one

theorem factor (x : ℚ_[p]) : ∃ k : ℕ, ∃ a : ℤ_[p], x = a • den p k := by
  have h := (pzero (p := p)).mul_const x
  rw [zero_mul] at h
  obtain ⟨k,hk⟩ := (h.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℚ_[p])‖ < 1))).exists
  let a : ℤ_[p] := ⟨_,hk.le⟩
  refine ⟨k,a,?_⟩
  rw [← castSm, smul_eq_mul, den]
  change x = ((p : ℚ_[p]) ^ k * x) * _
  rw [mul_comm _ x, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k pne), mul_one]

variable {E : Type*} [AddCommGroup E] [Module ℤ_[p] E] [Module ℚ_[p] E]
  [IsScalarTower ℤ_[p] ℚ_[p] E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℚ_[p] E] [T2Space E] [FiniteDimensional ℚ_[p] E]

theorem latCompact (T : Submodule ℤ_[p] E) [T.IsLattice ℚ_[p]] :
    IsCompact (T : Set E) := by
  let b := Module.finBasis ℤ_[p] T
  let f := fun a : Fin (finrank ℤ_[p] T) → ℤ_[p] =>
    ∑ i, (a i : ℚ_[p]) • (b i).val
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_subtype_val.comp (continuous_apply i)).smul continuous_const
  have hr : (T : Set E) = Set.range f := by
    ext x
    constructor
    · intro hx
      refine ⟨b.equivFun ⟨x,hx⟩, ?_⟩
      have hh := congrArg T.subtype (b.sum_equivFun ⟨x,hx⟩)
      simpa only [f, map_sum, map_smul, Submodule.subtype_apply, castSm] using hh
    · rintro ⟨a, rfl⟩
      exact T.sum_mem fun i _ => by rw [castSm]; exact T.smul_mem _ (b i).property
  rw [hr]
  exact isCompact_range hf

theorem latOpen (T : Submodule ℤ_[p] E) [T.IsLattice ℚ_[p]] :
    (T : Set E) ∈ 𝓝 (0 : E) := by
  let b := Module.finBasis ℤ_[p] T
  let c := b.extendOfIsLattice ℚ_[p]
  have h : ∀ᶠ x in 𝓝 (0 : E), ∀ i, ‖c.equivFun x i‖ < 1 := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun x => ‖c.equivFun x i‖) :=
      ((continuous_apply i).comp c.equivFun.toLinearMap.continuous_of_finiteDimensional).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  refine h.mono fun x hx => ?_
  change x ∈ T
  rw [← c.sum_equivFun x]
  apply T.sum_mem
  intro i _
  let a : ℤ_[p] := ⟨_, (hx i).le⟩
  change (a : ℚ_[p]) • c i ∈ T
  rw [castSm]
  apply T.smul_mem
  simp [c]

theorem shrink {T : Set E} (hc : IsCompact T) {U : Set E} (hu : U ∈ 𝓝 (0 : E)) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ T, (p : ℚ_[p]) ^ k • x ∈ U := by
  refine pzero.eventually (hc.eventually_forall_of_forall_eventually
    (P := fun t : ℚ_[p] => fun x : E => t • x ∈ U) ?_)
  intro x _
  exact continuous_smul.continuousAt.eventually (by simpa using hu)

theorem scaled_zero {T : Set E} (hc : IsCompact T) {x : E}
    (h : ∀ k, den p k • x ∈ T) : x = 0 := by
  have ht := (hc.isVonNBounded ℚ_[p]).smul_tendsto_zero
    (Eventually.of_forall h) (pzero (p := p))
  have he : ((fun k : ℕ => (p : ℚ_[p]) ^ k) • fun k => den p k • x) = fun _ => x := by
    ext1 k
    exact smul_inv_smul₀ (pow_ne_zero k pne) x
  rw [he] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

theorem compatible {T : Submodule ℤ_[p] E} (hc : IsCompact (T : Set E)) (a : ℕ → E)
    (ha : ∀ k, (p : ℤ_[p]) • a (k+1) - a k ∈ T) :
    ∃ x : E, ∀ k, den p k • x - a k ∈ T := by
  let s := fun k => {x : E | den p k • x - a k ∈ T}
  have hs (k) : s (k+1) ⊆ s k := by
    intro x hx
    have hy := T.add_mem (T.smul_mem (p : ℤ_[p]) (show den p (k+1) • x - a (k+1) ∈ T from hx)) (ha k)
    rw [smul_sub, ← castP, smul_smul, pmul, sub_add_sub_cancel] at hy
    exact hy
  have hn (k) : (s k).Nonempty := by
    refine ⟨(p : ℚ_[p]) ^ k • a k, ?_⟩
    change den p k • _ - a k ∈ T
    rw [den, inv_smul_smul₀ (pow_ne_zero _ pne), sub_self]
    exact T.zero_mem
  have h0 : s 0 = (fun x => x + a 0) '' (T : Set E) := by
    ext x
    simp only [s, den, pow_zero, inv_one, one_smul, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun h => ⟨_,h, sub_add_cancel _ _⟩, by rintro ⟨y, hy, rfl⟩; simpa⟩
  have hclosed (k) : IsClosed (s k) :=
    hc.isClosed.preimage ((continuous_const.smul continuous_id).sub continuous_const)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s hs hn
    (by rw [h0]; exact hc.image (continuous_id.add continuous_const)) hclosed
  exact ⟨x, Set.mem_iInter.mp hx⟩


theorem modCont {Y : Type*} [TopologicalSpace Y] (T : Submodule ℤ_[p] E)
    [T.IsLattice ℚ_[p]] {c : Y → E} (hc : Continuous c) :
    IsLocallyConstant (fun y => T.mkQ (c y)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have ht : Tendsto (fun z => c z - c y) (𝓝 y) (𝓝 0) :=
    (hc.sub continuous_const).tendsto' _ _ (sub_self _)
  filter_upwards [ht.eventually (latOpen T)] with z hz
  exact (Submodule.Quotient.eq T).mpr hz

theorem modLift {Y : Type*} [TopologicalSpace Y] (T : Submodule ℤ_[p] E)
    [T.IsLattice ℚ_[p]] {c : Y → E} (hc : Continuous c) :
    ∃ e : Y → E, IsLocallyConstant e ∧ ∀ y, c y - e y ∈ T := by
  choose f hf using (Submodule.Quotient.mk_surjective T)
  refine ⟨_, (modCont T hc).comp f, fun y => ?_⟩
  exact (Submodule.Quotient.eq T).mp (hf (T.mkQ (c y))).symm

theorem of_modCont {Y : Type*} [TopologicalSpace Y] (T : Submodule ℤ_[p] E)
    (hc : IsCompact (T : Set E)) {c : Y → E}
    (h : ∀ k, IsLocallyConstant (fun y => T.mkQ (den p k • c y))) : Continuous c := by
  rw [continuous_iff_continuousAt]
  intro y
  suffices ht : Tendsto (fun z => c z - c y) (𝓝 y) (𝓝 0) by
    simpa [ContinuousAt] using ht.add_const (c y)
  intro U hU
  obtain ⟨k,hk⟩ := (shrink (p := p) hc hU).exists
  change ∀ᶠ z in 𝓝 y, c z - c y ∈ U
  filter_upwards [(h k).eventually_eq y] with z hz
  have hm : den p k • (c z - c y) ∈ T := by
    rw [smul_sub]; exact (Submodule.Quotient.eq T).mp hz
  simpa only [den, smul_inv_smul₀ (pow_ne_zero _ pne)] using hk _ hm

theorem closed_cob {I : Type*} (T : Submodule ℤ_[p] E) (hc : IsCompact (T : Set E))
    (P : Submodule ℚ_[p] E) (A : I → Module.End ℚ_[p] E) (c : I → E)
    (h : ∀ k, ∃ b, ∀ i, ∃ a ∈ P, den p k • c i - A i b - a ∈ T) :
    ∃ b, ∀ i, c i - A i b ∈ P := by
  have hP : IsClosed (P : Set E) := P.closed_of_finiteDimensional
  have : T2Space (E ⧸ P) := by infer_instance
  let F : E →ₗ[ℚ_[p]] (I → E ⧸ P) := LinearMap.pi fun i => P.mkQ ∘ₗ A i
  choose b hb using h
  choose a ha ht using hb
  let f := fun k => F ((p : ℚ_[p]) ^ k • b k)
  have hf : Tendsto f atTop (𝓝 (fun i => P.mkQ (c i))) := by
    rw [tendsto_pi_nhds]
    intro i
    have hh := (hc.isVonNBounded ℚ_[p]).smul_tendsto_zero
      (Eventually.of_forall fun k => ht k i) (pzero (p := p))
    have hh' := (P.mkQ.continuous_of_finiteDimensional.tendsto _).comp
      (tendsto_const_nhds (x := c i) |>.sub hh)
    rw [sub_zero] at hh'
    refine hh'.congr' (Eventually.of_forall fun k => ?_)
    change P.mkQ (c i - (p : ℚ_[p]) ^ k • (den p k • c i - A i (b k) - a k i)) =
      P.mkQ (A i ((p : ℚ_[p]) ^ k • b k))
    rw [smul_sub, smul_sub, den, smul_inv_smul₀ (pow_ne_zero _ pne),
      sub_sub, sub_sub_cancel, map_smul]
    simp [map_add, map_smul, show P.mkQ (a k i) = 0 from (Submodule.Quotient.mk_eq_zero P).mpr (ha k i)]
  have hr := F.range.closed_of_finiteDimensional.mem_of_tendsto hf
    (Eventually.of_forall fun k => LinearMap.mem_range_self F _)
  obtain ⟨b,hb'⟩ := hr
  refine ⟨b, fun i => ?_⟩
  exact (Submodule.Quotient.eq P).mp (congrFun hb' i).symm

end
end OMA.Ctl

-- Continuous or algebraic characters on the discrete group have target Qp/Zp.
-- A compatible family of their values recovers a unique scalar in Qp.

open OMA.S_mo_49269 OMA.S_mo_49269_aux
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime]
abbrev Zl (p : ℕ) [Fact p.Prime] := (Algebra.linearMap ℤ_[p] ℚ_[p]).range
abbrev proj (p : ℕ) [Fact p.Prime] := (Zl p).mkQ

theorem Zcompact : IsCompact ((Zl p) : Set ℚ_[p]) :=
  isCompact_range (show Continuous (algebraMap ℤ_[p] ℚ_[p]) from continuous_subtype_val)

theorem outside : proj p (den p 1) ≠ 0 := by
  intro h
  obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero (Zl p)).mp h
  change (a : ℚ_[p]) = den p 1 at ha
  have h1 := a.property
  change ‖(a : ℚ_[p])‖ ≤ 1 at h1
  rw [ha, den, pow_one, norm_inv] at h1
  exact (one_lt_inv₀ (norm_pos_iff.mpr pne) |>.mpr Padic.norm_p_lt_one).not_ge h1

theorem Qeq {x y : ℚ_[p]} (h : ∀ q, proj p (q * x) = proj p (q * y)) : x = y := by
  apply sub_eq_zero.mp
  apply scaled_zero (p := p) Zcompact
  intro k
  rw [smul_eq_mul, mul_sub]
  exact (Submodule.Quotient.eq (Zl p)).mp (h _)

theorem tateQ (g : ℚ_[p] →ₗ[ℤ_[p]] Divisible p) :
    ∃ x, ∀ q : ℚ_[p], proj p (q * x) = g q := by
  choose a ha using fun k => Submodule.Quotient.mk_surjective (Zl p) (g (den p k))
  have hh (k) : (p : ℤ_[p]) • a (k+1) - a k ∈ Zl p := by
    apply (Submodule.Quotient.eq (Zl p)).mp
    rw [Submodule.Quotient.mk_smul, ha, ha, ← map_smul, psmul]
  obtain ⟨x,hx⟩ := compatible Zcompact a hh
  refine ⟨x, fun q => ?_⟩
  obtain ⟨k,r,rfl⟩ := factor q
  rw [smul_mul_assoc, map_smul, map_smul]
  exact congrArg (r • ·) (((Submodule.Quotient.eq (Zl p)).mpr (hx k)).trans (ha k))

variable {S : Type*} [AddCommGroup S] [Module ℤ_[p] S]

theorem separates {x : S} (hx : x ≠ 0) :
    ∃ φ : S →ₗ[ℤ_[p]] Divisible p, φ x ≠ 0 := by
  let f := LinearMap.toSpanSingleton ℤ_[p] S x
  let g := LinearMap.toSpanSingleton ℤ_[p] (Divisible p) (proj p (den p 1))
  have hle : LinearMap.ker f ≤ LinearMap.ker g := by
    intro r hr
    change r • x = 0 at hr
    have hn : ¬IsUnit r := by
      rintro ⟨u,rfl⟩
      apply hx
      simpa using congrArg (fun y => (u⁻¹ : ℤ_[p]ˣ) • y) (show u • x = 0 from hr)
    have hd : r ∈ IsLocalRing.maximalIdeal ℤ_[p] := hn
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hd
    obtain ⟨a, rfl⟩ := hd
    change ((p : ℤ_[p]) * a) • proj p (den p 1) = 0
    rw [mul_comm, mul_smul, ← map_smul, psmul]
    have he : proj p (den p 0) = 0 := (Submodule.Quotient.mk_eq_zero (Zl p)).mpr
      ⟨1, by simp [den]⟩
    rw [he, smul_zero]
  let χ := (LinearMap.ker f).liftQ g hle ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨φ,hφ⟩ := (baer p).extension_property f.range.subtype Subtype.val_injective χ
  have hg : φ (f 1) = g 1 := by
    have he := LinearMap.congr_fun hφ ⟨f 1,LinearMap.mem_range_self f 1⟩
    simp only [χ, LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image] at he
    exact he
  simp only [f, g, LinearMap.toSpanSingleton_apply, one_smul] at hg
  exact ⟨φ,hg ▸ outside⟩

abbrev PX (p : ℕ) [Fact p.Prime] (S : Type*) [AddCommGroup S] [Module ℤ_[p] S] :=
  ℚ_[p] ⊗[ℤ_[p]] (S →ₗ[ℤ_[p]] Divisible p)

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [IsScalarTower ℤ_[p] ℚ_[p] V]

theorem pairMap (r : V →ₗ[ℤ_[p]] S) :
    ∃ F : V →ₗ[ℚ_[p]] Module.Dual ℚ_[p] (PX p S),
      ∀ v, F v = 0 ↔ ∀ q : ℚ_[p], r (q • v) = 0 := by
  choose a ha using fun v (φ : S →ₗ[ℤ_[p]] Divisible p) =>
    tateQ (φ ∘ₗ r ∘ₗ (LinearMap.toSpanSingleton ℚ_[p] V v).restrictScalars ℤ_[p])
  have spec (v : V) (φ : S →ₗ[ℤ_[p]] Divisible p) (q : ℚ_[p]) :
      proj p (q * a v φ) = φ (r (q • v)) := ha v φ q
  let b (v : V) : (S →ₗ[ℤ_[p]] Divisible p) →ₗ[ℤ_[p]] ℚ_[p] :=
    { toFun := a v
      map_add' := fun φ ψ => Qeq fun q => by
        rw [mul_add, map_add, spec, spec, spec, LinearMap.add_apply]
      map_smul' := fun t φ => Qeq fun q => by
        rw [RingHom.id_apply, mul_smul_comm, map_smul, spec, spec, LinearMap.smul_apply] }
  let f (v : V) : Module.Dual ℚ_[p] (PX p S) :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℚ_[p] _ (b v))
  have app (v : V) (x : ℚ_[p]) (φ : S →ₗ[ℤ_[p]] Divisible p) :
      f v (x ⊗ₜ[ℤ_[p]] φ) = x * a v φ := rfl
  let F : V →ₗ[ℚ_[p]] Module.Dual ℚ_[p] (PX p S) :=
    { toFun := f
      map_add' := fun v w => TensorProduct.AlgebraTensorModule.ext fun x φ => by
        rw [LinearMap.add_apply, app, app, app, ← mul_add]
        exact congrArg (x * ·) (Qeq fun q => by rw [mul_add, map_add, spec, spec, spec,
          smul_add, map_add, map_add])
      map_smul' := fun t v => TensorProduct.AlgebraTensorModule.ext fun x φ => by
        rw [RingHom.id_apply, LinearMap.smul_apply, app, app, smul_eq_mul, mul_left_comm]
        exact congrArg (x * ·) (Qeq fun q => by rw [← mul_assoc, spec, spec, smul_smul]) }
  refine ⟨F, fun v => ⟨fun hv q => ?_, fun hv => ?_⟩⟩
  · by_contra he
    obtain ⟨φ,hφ⟩ := separates (p := p) he
    apply hφ
    rw [← spec]
    have hz := LinearMap.congr_fun hv (q ⊗ₜ[ℤ_[p]] φ)
    change q * a v φ = 0 at hz
    rw [hz, map_zero]
  · apply TensorProduct.AlgebraTensorModule.ext
    intro x φ
    have hz : a v φ = 0 := Qeq fun q => by rw [spec, hv, map_zero, mul_zero, map_zero]
    change x * a v φ = 0
    rw [hz, mul_zero]

end
end OMA.Ctl

-- An unbounded p-primary group has a character with unbounded image.
-- Its kernel has smaller rational dual dimension. A bounded kernel allows
-- lifts of a divisible sequence after multiplying by its exponent.

open OMA.S_mo_49269 OMA.S_mo_49269_aux
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
open scoped TensorProduct nonZeroDivisors
variable {p : ℕ} [hp : Fact p.Prime]
variable {S : Type*} [AddCommGroup S] [Module ℤ_[p] S]

theorem kill_le {m n : ℕ} (hle : m ≤ n) {x : S} (h : (p : ℤ_[p]) ^ m • x = 0) :
    (p : ℤ_[p]) ^ n • x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm, pow_add, mul_smul, h, smul_zero]

theorem unboundedDual (ht : ∀ x : S, ∃ m : ℕ, (p : ℤ_[p]) ^ m • x = 0)
    (hu : ∀ k : ℕ, ∃ x : S, (p : ℤ_[p]) ^ k • x ≠ 0) :
    ∃ φ : S →ₗ[ℤ_[p]] Divisible p, ∀ k : ℕ, ∃ x, (p : ℤ_[p]) ^ k • φ x ≠ 0 := by
  let Y := ℕ × (S →ₗ[ℤ_[p]] Divisible p)
  have step (s : Y) : ∃ t : Y, s.1 < t.1 ∧
      (∀ x, (p : ℤ_[p]) ^ s.1 • x = 0 → t.2 x = s.2 x) ∧
      ∃ x, (p : ℤ_[p]) ^ t.1 • x = 0 ∧ (p : ℤ_[p]) ^ s.1 • t.2 x ≠ 0 := by
    obtain ⟨x,hx⟩ := hu (s.1+s.1)
    obtain ⟨m,hm⟩ := ht x
    have hmn : s.1 < m := by
      by_contra! he
      exact hx (kill_le (by omega) hm)
    by_cases hs : (p : ℤ_[p]) ^ s.1 • s.2 x = 0
    · obtain ⟨ψ,hψ⟩ := separates (p := p) hx
      refine ⟨⟨m,s.2 + (p : ℤ_[p]) ^ s.1 • ψ⟩,hmn,?_,x,hm,?_⟩
      · intro y hy
        simp only [LinearMap.add_apply, LinearMap.smul_apply, ← map_smul, hy, map_zero, add_zero]
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, hs, zero_add,
          ← mul_smul, ← pow_add, ← map_smul]
        exact hψ
    · exact ⟨⟨m,s.2⟩,hmn,fun _ _ => rfl,x,hm,hs⟩
  choose next hn using step
  let a (k : ℕ) := next^[k] (⟨0,0⟩ : Y)
  have ha (i : ℕ) : a (i+1) = next (a i) := Function.iterate_succ_apply' _ _ _
  have hinc : StrictMono (fun i => (a i).1) :=
    strictMono_nat_of_lt_succ fun i => by rw [ha]; exact (hn (a i)).1
  have hst (x : S) (n : ℕ) (hx : (p : ℤ_[p]) ^ (a n).1 • x = 0) :
      ∀ m ≥ n, (a m).2 x = (a n).2 x := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ i hi ih => rw [ha, (hn (a i)).2.1 x (kill_le (hinc.monotone hi) hx), ih]
  have he (x : S) : ∃ y, ∀ᶠ n in atTop, (a n).2 x = y := by
    obtain ⟨k,hk⟩ := ht x
    exact ⟨_, eventually_atTop.2 ⟨k,hst x k (kill_le hinc.le_apply hk)⟩⟩
  choose f hf using he
  let φ : S →ₗ[ℤ_[p]] Divisible p :=
    { toFun := f
      map_add' := fun x y => by
        obtain ⟨n,hn1,hn2,hn3⟩ := ((hf (x+y)).and ((hf x).and (hf y))).exists
        rw [← hn1, ← hn2, ← hn3, map_add]
      map_smul' := fun r x => by
        obtain ⟨n,hn1,hn2⟩ := ((hf (r • x)).and (hf x)).exists
        rw [← hn1, ← hn2, map_smul, RingHom.id_apply] }
  refine ⟨φ, fun k => ?_⟩
  obtain ⟨x,hx,hne⟩ := (hn (a k)).2.2
  rw [← ha] at hx hne
  obtain ⟨n,hn1,hn2⟩ := ((hf x).and (eventually_ge_atTop (k+1))).exists
  refine ⟨x, fun h => hne ?_⟩
  rw [← hst x (k+1) hx n hn2, hn1]
  exact kill_le hinc.le_apply h

theorem unboundedOnto (φ : S →ₗ[ℤ_[p]] Divisible p)
    (hu : ∀ k : ℕ, ∃ x, (p : ℤ_[p]) ^ k • φ x ≠ 0) :
    Function.Surjective φ := by
  intro z
  obtain ⟨q,rfl⟩ := Submodule.Quotient.mk_surjective (Zl p) z
  obtain ⟨k,a,rfl⟩ := factor q
  obtain ⟨x,hx⟩ := hu k
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective (Zl p) (φ x)
  rw [← hy, ← Submodule.Quotient.mk_smul, ← castSm, PadicInt.coe_pow, PadicInt.coe_natCast,
    smul_eq_mul, Ne, Submodule.Quotient.mk_eq_zero] at hx
  have hn : 1 < ‖(p : ℚ_[p]) ^ k * y‖ := by
    by_contra! he
    exact hx ⟨⟨_,he⟩,rfl⟩
  have hy0 : y ≠ 0 := by intro h; norm_num [h] at hn
  let b : ℤ_[p] := ⟨((p : ℚ_[p]) ^ k * y)⁻¹, by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ hn.le⟩
  refine ⟨a • b • x, ?_⟩
  rw [map_smul, map_smul, ← hy, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
  congr 2
  rw [← castSm b, smul_eq_mul]
  change ((p : ℚ_[p]) ^ k * y)⁻¹ * y = _
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy0, mul_one]; rfl

theorem dualNonzero (φ : S →ₗ[ℤ_[p]] Divisible p)
    (hu : ∀ k : ℕ, ∃ x, (p : ℤ_[p]) ^ k • φ x ≠ 0) :
    (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] φ ≠ 0 := by
  intro hz
  obtain ⟨a,ha⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[p])
    (TensorProduct.mk ℤ_[p] ℚ_[p] (S →ₗ[ℤ_[p]] Divisible p) 1)).mp hz
  have ha0 : a.val ≠ 0 := nonZeroDivisors.ne_zero a.property
  obtain ⟨x,hx⟩ := hu a.val.valuation
  have he : a.val • φ x = 0 := LinearMap.congr_fun ha x
  have h := PadicInt.unitCoeff_spec ha0
  set u := PadicInt.unitCoeff ha0
  set k := a.val.valuation
  rw [h, mul_smul] at he
  have he' : u • ((p : ℤ_[p]) ^ k • φ x) = 0 := he
  exact hx (by simpa using congrArg (fun y => u⁻¹ • y) he')

theorem res_onto (N : Submodule ℤ_[p] S) :
    Function.Surjective (LinearMap.baseChange ℚ_[p]
      (LinearMap.lcomp ℤ_[p] (Divisible p) N.subtype)) := by
  rw [LinearMap.baseChange_eq_ltensor]
  apply LinearMap.lTensor_surjective
  exact fun ψ => (baer p).extension_property N.subtype Subtype.val_injective ψ


theorem nonzeroUnbounded [Nontrivial (PX p S)] (k : ℕ) :
    ∃ x : S, (p : ℤ_[p]) ^ k • x ≠ 0 := by
  by_contra! h
  obtain ⟨z,hz⟩ := exists_ne (0 : PX p S)
  apply hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | add x y hx hy => rw [hx, hy, zero_add]
  | tmul q φ =>
    have he : (p : ℤ_[p]) ^ k • φ = 0 := by
      ext x
      rw [LinearMap.smul_apply, ← map_smul, h, map_zero, LinearMap.zero_apply]
    have heq : q = (p : ℤ_[p]) ^ k • (den p k * q) := by
      rw [← castSm, PadicInt.coe_pow, PadicInt.coe_natCast, smul_eq_mul, den,
        mul_inv_cancel_left₀ (pow_ne_zero _ pne)]
    rw [heq, TensorProduct.smul_tmul, he, TensorProduct.tmul_zero]

theorem getChainAux (n : ℕ) (ht : ∀ x : S, ∃ m : ℕ, (p : ℤ_[p]) ^ m • x = 0)
    (hu : ∀ k : ℕ, ∃ x : S, (p : ℤ_[p]) ^ k • x ≠ 0)
    [FiniteDimensional ℚ_[p] (PX p S)] (hb : finrank ℚ_[p] (PX p S) ≤ n) :
    ∃ x : ℕ → S, x 0 ≠ 0 ∧ ∀ k, (p : ℤ_[p]) • x (k+1) = x k := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    obtain ⟨φ,hφ⟩ := unboundedDual ht hu
    by_cases h : ∀ k : ℕ, ∃ x : φ.ker, (p : ℤ_[p]) ^ k • x ≠ 0
    · let F : PX p S →ₗ[ℚ_[p]] PX p φ.ker := LinearMap.baseChange ℚ_[p]
        (LinearMap.lcomp ℤ_[p] (Divisible p) φ.ker.subtype)
      have hsur : Function.Surjective F := res_onto φ.ker
      have : FiniteDimensional ℚ_[p] (PX p φ.ker) := Module.Finite.of_surjective F hsur
      have he : (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] φ ∈ F.ker := by
        rw [LinearMap.mem_ker]
        have hz : LinearMap.lcomp ℤ_[p] (Divisible p) φ.ker.subtype φ = 0 :=
          LinearMap.ext fun x => x.property
        unfold F; rw [LinearMap.baseChange_tmul, hz, TensorProduct.tmul_zero]
      have hk : 0 < finrank ℚ_[p] F.ker :=
        Submodule.one_le_finrank_iff.mpr (fun hz => dualNonzero φ hφ (by simpa [hz] using he))
      have hdim := F.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at hdim
      have ht' (x : φ.ker) : ∃ m : ℕ, (p : ℤ_[p]) ^ m • x = 0 := by
        obtain ⟨m,hm⟩ := ht x
        exact ⟨m,Subtype.ext hm⟩
      obtain ⟨x,hx,hx'⟩ := ih (finrank ℚ_[p] (PX p φ.ker)) (by omega) ht' h le_rfl
      exact ⟨fun k => (x k).val,fun hz => hx (Subtype.ext hz), fun k => congrArg Subtype.val (hx' k)⟩
    · push Not at h
      obtain ⟨m,hm⟩ := h
      choose y hy using fun k => unboundedOnto φ hφ (proj p (den p k))
      have hd (k) : (p : ℤ_[p]) • y (k+1) - y k ∈ φ.ker := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hy, hy, ← map_smul, psmul, sub_self]
      refine ⟨fun k => (p : ℤ_[p]) ^ m • y (k+(m+1)), ?_, fun k => ?_⟩
      · change (p : ℤ_[p]) ^ m • y (0+(m+1)) ≠ 0
        rw [zero_add]
        intro hz
        have he := congrArg φ hz
        rw [map_smul, map_zero, hy, ← map_smul, ← castSm, PadicInt.coe_pow,
          PadicInt.coe_natCast, smul_eq_mul, den, pow_succ, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ pne), one_mul] at he
        exact outside (p := p) (by simpa [den] using he)
      · have hh : (p : ℤ_[p]) ^ m • ((p : ℤ_[p]) • y (k + (m+1) + 1) - y (k+(m+1))) = 0 :=
          congrArg Subtype.val (hm ⟨_, hd (k+(m+1))⟩)
        rw [smul_sub, smul_comm, sub_eq_zero] at hh
        dsimp only
        rw [show k + 1 + (m+1) = k + (m+1) + 1 by omega]
        exact hh

end
end OMA.Ctl

-- Extract the cocycle and local conditions from the spans in the statement.

open OMA.S_mo_49269
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
variable {K : Type*} [Field K] {p d : ℕ} [hp : Fact p.Prime]
  {ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])} {n : ℤ} (D : Datum ρ n)

theorem stable_map (g : G K) {x y : W p d} (h : x - y ∈ D.T) :
    act ρ n g x - act ρ n g y ∈ D.T := by
  rw [← map_sub]; exact D.stable g _ h

theorem tCompact : IsCompact (D.T : Set (W p d)) := by
  have := D.lattice
  exact latCompact D.T

theorem tOpen : (D.T : Set (W p d)) ∈ 𝓝 (0 : W p d) := by
  have := D.lattice
  exact latOpen D.T

theorem aMul (g h : G K) (x : W p d) :
    act ρ n (g * h) x = act ρ n g (act ρ n h x) := by
  simp only [act, map_mul, mul_zpow, Units.val_mul, PadicInt.coe_mul, LinearMap.smul_apply,
    Module.End.mul_apply, map_smul, mul_smul]
  rw [smul_comm]

theorem aOne (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ) (x : W p d) :
    act ρ n 1 x = x := by simp only [act, map_one, one_zpow, Units.val_one, PadicInt.coe_one, one_smul, Module.End.one_apply]

theorem aSc (g : G K) (a : ℤ_[p]) (x : W p d) :
    act ρ n g (a • x) = a • act ρ n g x := by
  rw [← castSm, map_smul, castSm]

include D in
theorem aCont (x : W p d) : Continuous (fun g => act ρ n g x) := by
  apply contW.mpr
  intro y
  have h1 : Continuous (fun g : G K => ((cyclo K p g ^ (1-n)).val : ℚ_[p])) :=
    (show Continuous (fun a : ℤ_[p] => (a : ℚ_[p])) from continuous_subtype_val).comp (Units.continuous_val.comp ((OMA.Cycl.cycCont K p).zpow _))
  exact h1.mul (x.continuous_of_finiteDimensional.comp ((D.continuous y).comp continuous_inv))

def delta (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ) (g : G K) :
    Module.End ℚ_[p] (W p d) := act ρ n g - 1

theorem del (g : G K) (x : W p d) : delta ρ n g x = act ρ n g x - x := rfl

def Cross (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ)
    (c : G K → W p d) : Prop :=
  ∀ g h, c (g*h) = c g + act ρ n g (c h)

def CrossH (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ)
    (c : tower K p → W p d) : Prop :=
  ∀ g h, c (g*h) = c g + act ρ n g.val (c h)

def Loc (c : tower K p → W p d) : Prop :=
  ∀ v : Place K, ∃ b : W p d, ∀ g : tower K p, inertia v g.val →
    c g - delta ρ n g.val b ∈ D.plus v

def Good (c : G K → W p d) : Prop :=
  Continuous c ∧ Cross ρ n c ∧ Loc D (fun g => c g.val)

def GoodT (c : tower K p → W p d) : Prop :=
  IsLocallyConstant c ∧
    (∀ g h, c (g*h) - c g - act ρ n g.val (c h) ∈ D.T) ∧
    ∀ v : Place K, ∃ b : W p d, ∀ g : tower K p, inertia v g.val →
      ∃ a ∈ D.plus v, c g - delta ρ n g.val b - a ∈ D.T

theorem addDiff {A : Type*} [AddCommGroup A] (x y z w : A) :
    x + y - (z + w) = (x-z) + (y-w) := by abel

theorem rZ {c : G K → W p d} : c ∈ rationalZ D ↔ Good D c := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      refine ⟨contW.mpr hx.1,hx.2.1,fun v => ?_⟩
      obtain ⟨b,hb⟩ := hx.2.2 v
      exact ⟨b,fun g => hb g.val g.property⟩
    | zero =>
      exact ⟨continuous_const,fun g h => by simp,fun v => ⟨0,fun g _ => by simp⟩⟩
    | add x y _ _ hx hy =>
      refine ⟨hx.1.add hy.1,fun g h => ?_,fun v => ?_⟩
      · simp only [Pi.add_apply, hx.2.1 g h, hy.2.1 g h, map_add]; abel
      · obtain ⟨a,ha⟩ := hx.2.2 v
        obtain ⟨b,hb⟩ := hy.2.2 v
        refine ⟨a+b, fun g hg => ?_⟩
        simp only [Pi.add_apply, map_add, addDiff]
        exact (D.plus v).add_mem (ha g hg) (hb g hg)
    | smul a x _ hx =>
      refine ⟨continuous_const.smul hx.1,fun g h => ?_,fun v => ?_⟩
      · simp only [Pi.smul_apply, hx.2.1 g h, smul_add, map_smul]
      · obtain ⟨b,hb⟩ := hx.2.2 v
        refine ⟨a • b,fun g hg => ?_⟩
        simp only [Pi.smul_apply, map_smul, ← smul_sub]
        exact (D.plus v).smul_mem a (hb g hg)
  · rintro ⟨hc,hc',hl⟩
    apply Submodule.subset_span
    refine ⟨contW.mp hc, hc', fun v => ?_⟩
    obtain ⟨b,hb⟩ := hl v
    exact ⟨b, fun g hg => hb ⟨g,hg⟩⟩

theorem rB {c : G K → W p d} :
    c ∈ rationalB ρ n ↔ ∃ b, ∀ g, c g = delta ρ n g b := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0,fun g => (map_zero _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,fun g => by rw [Pi.add_apply,ha,hb,map_add]⟩
    | smul a x _ hx =>
      obtain ⟨b,hb⟩ := hx
      exact ⟨a • b,fun g => by rw [Pi.smul_apply,hb,map_smul]⟩
  · exact fun h => Submodule.subset_span h

theorem tB {c : tower K p → W p d} :
    c ∈ towerB D ↔ ∃ b, ∀ g, c g - delta ρ n g.val b ∈ D.T := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0,fun g => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      refine ⟨a+b,fun g => ?_⟩
      rw [Pi.add_apply, map_add, addDiff]
      exact D.T.add_mem (ha g) (hb g)
    | smul a x _ hx =>
      obtain ⟨b,hb⟩ := hx
      refine ⟨a • b,fun g => ?_⟩
      rw [Pi.smul_apply, del, aSc, ← smul_sub, ← smul_sub]
      exact D.T.smul_mem _ (hb g)
  · exact fun h => Submodule.subset_span h

theorem tZ {c : tower K p → W p d} : c ∈ towerZ D ↔ GoodT D c := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero =>
      exact ⟨IsLocallyConstant.const _,fun g h => by simp,
        fun v => ⟨0,fun g _ => ⟨0,(D.plus v).zero_mem,by simp⟩⟩⟩
    | add x y _ _ hx hy =>
      refine ⟨hx.1.comp₂ hy.1 (· + ·),fun g h => ?_,fun v => ?_⟩
      · simp only [Pi.add_apply, map_add, addDiff]
        exact D.T.add_mem (hx.2.1 g h) (hy.2.1 g h)
      · obtain ⟨a,ha⟩ := hx.2.2 v
        obtain ⟨b,hb⟩ := hy.2.2 v
        refine ⟨a+b,fun g hg => ?_⟩
        obtain ⟨s,hs,hs'⟩ := ha g hg
        obtain ⟨t,ht,ht'⟩ := hb g hg
        refine ⟨s+t, (D.plus v).add_mem hs ht,?_⟩
        rw [Pi.add_apply, map_add, addDiff, addDiff]
        exact D.T.add_mem hs' ht'
    | smul a x _ hx =>
      refine ⟨hx.1.comp (a • ·),fun g h => ?_,fun v => ?_⟩
      · simp only [Pi.smul_apply, aSc, ← smul_sub]
        exact D.T.smul_mem _ (hx.2.1 g h)
      · obtain ⟨b,hb⟩ := hx.2.2 v
        refine ⟨a • b,fun g hg => ?_⟩
        obtain ⟨s,hs,hs'⟩ := hb g hg
        refine ⟨a • s,by rw [← castSm]; exact (D.plus v).smul_mem _ hs,?_⟩
        rw [Pi.smul_apply, del, aSc, ← smul_sub, ← smul_sub, ← smul_sub]
        exact D.T.smul_mem _ hs'
  · exact fun h => Submodule.subset_span h

end
end OMA.Ctl

-- Reduction modulo the lattice and restriction to H. Covariance accounts
-- for the generator action on the discrete quotient.

open OMA.S_mo_49269
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
variable {K : Type*} [Field K] {p d : ℕ} [hp : Fact p.Prime]
  {ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])} {n : ℤ} (D : Datum ρ n)

abbrev tc : towerZ D →ₗ[ℤ_[p]] SelmerInf D :=
  ((towerB D).comap (towerZ D).subtype).mkQ

abbrev rc : rationalZ D →ₗ[ℚ_[p]] Selmer D :=
  ((rationalB ρ n).comap (rationalZ D).subtype).mkQ

theorem tEq (x y : towerZ D) : tc D x = tc D y ↔
    ∃ b, ∀ h : tower K p, x.val h - y.val h - delta ρ n h.val b ∈ D.T :=
  (Submodule.Quotient.eq _).trans (tB D)

theorem tZero (x : towerZ D) : tc D x = 0 ↔
    ∃ b, ∀ h : tower K p, x.val h - delta ρ n h.val b ∈ D.T :=
  (Submodule.Quotient.mk_eq_zero _).trans (tB D)

theorem rZero (x : rationalZ D) : rc D x = 0 ↔
    ∃ b, ∀ g, x.val g = delta ρ n g b :=
  (Submodule.Quotient.mk_eq_zero _).trans rB

theorem rEq (x y : rationalZ D) : rc D x = rc D y ↔
    ∃ b, ∀ g, x.val g - y.val g = delta ρ n g b :=
  (Submodule.Quotient.eq _).trans rB

theorem tRestrict (c : tower K p → W p d) (hcont : Continuous c)
    (hcross : CrossH ρ n c) (hloc : Loc D c) :
    ∃ e : towerZ D, ∀ h, c h - e.val h ∈ D.T := by
  have := D.lattice
  obtain ⟨e,he,he'⟩ := modLift D.T hcont
  refine ⟨⟨e, (tZ D).mpr ⟨he, fun g h => ?_, fun v => ?_⟩⟩, he'⟩
  · have ht := D.T.sub_mem (D.T.add_mem (he' g) (stable_map D g.val (he' h))) (he' (g*h))
    rw [hcross g h] at ht
    convert ht using 1
    abel
  · obtain ⟨b,hb⟩ := hloc v
    refine ⟨b,fun g hg => ⟨_,hb g hg,?_⟩⟩
    rw [sub_sub_sub_cancel_right]
    simpa using D.T.neg_mem (he' g)

theorem deltaCross (b : W p d) : Cross ρ n (fun g => delta ρ n g b) := by
  intro g h
  simp only [del, aMul, map_sub]
  abel

theorem deltaGood (b : W p d) : Good D (fun g => delta ρ n g b) :=
  ⟨(aCont D b).sub continuous_const,deltaCross b,
    fun v => ⟨b,fun g _ => by simp⟩⟩

theorem restrictGood (c : G K → W p d) (hc : Good D c) :
    ∃ e : towerZ D, ∀ h, c h.val - e.val h ∈ D.T :=
  tRestrict D (fun h => c h.val) (hc.1.comp continuous_subtype_val)
    (fun g h => hc.2.1 g.val h.val) hc.2.2

theorem tZeroLift (c : tower K p → W p d) (e : towerZ D)
    (h : ∀ g, c g - e.val g ∈ D.T) :
    tc D e = 0 ↔ ∃ b, ∀ g : tower K p, c g - delta ρ n g.val b ∈ D.T := by
  rw [tZero]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun g => ?_⟩
    simpa only [sub_add_sub_cancel] using D.T.add_mem (h g) (hb g)
  · rintro ⟨b,hb⟩
    refine ⟨b,fun g => ?_⟩
    simpa only [sub_sub_sub_cancel_left] using D.T.sub_mem (hb g) (h g)

def conjH (p : ℕ) [Fact p.Prime] (γ : G K) (h : tower K p) : tower K p :=
  ⟨γ⁻¹ * h.val * γ, by
    change cyclo K p (γ⁻¹ * h.val * γ) ∈ CommGroup.torsion ℤ_[p]ˣ
    rw [map_mul, map_mul, map_inv, mul_comm (cyclo K p γ)⁻¹,
      mul_assoc, inv_mul_cancel, mul_one]
    exact h.property⟩

theorem conjVal (γ : G K) (h : tower K p) :
    (conjH p γ h).val = γ⁻¹ * h.val * γ := rfl

def Spec (γ : G K) (U : Module.End ℤ_[p] (SelmerInf D)) : Prop :=
  ∀ c : towerZ D, ∃ e : towerZ D,
    (∀ h k : tower K p, γ⁻¹ * h.val * γ = k.val →
      e.val h - act ρ n γ (c.val k) ∈ D.T) ∧ U (tc D c) = tc D e

theorem tFix (γ : G K) (U : Module.End ℤ_[p] (SelmerInf D)) (hs : Spec D γ U)
    (e : towerZ D) : U (tc D e) = tc D e ↔
    ∃ b, ∀ h : tower K p, act ρ n γ (e.val (conjH p γ h)) - e.val h - delta ρ n h.val b ∈ D.T := by
  obtain ⟨y,hy,hU⟩ := hs e
  rw [hU, tEq]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun h => ?_⟩
    convert D.T.sub_mem (hb h) (hy h (conjH p γ h) rfl) using 1
    abel
  · rintro ⟨b,hb⟩
    refine ⟨b,fun h => ?_⟩
    convert D.T.add_mem (hb h) (hy h (conjH p γ h) rfl) using 1
    abel

theorem crossCov {c : G K → W p d} (hc : Cross ρ n c) (g h : G K) :
    act ρ n g (c (g⁻¹ * h * g)) - c h = delta ρ n h (c g) := by
  have he := hc g (g⁻¹ * h * g)
  rw [← mul_assoc, mul_inv_cancel_left, hc h g] at he
  rw [del]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, ← he, add_comm])

theorem restrictFixed (γ : G K) (U : Module.End ℤ_[p] (SelmerInf D)) (hs : Spec D γ U)
    (c : rationalZ D) (e : towerZ D) (h : ∀ g, c.val g.val - e.val g ∈ D.T) :
    U (tc D e) = tc D e := by
  rw [tFix D γ U hs]
  refine ⟨c.val γ,fun g => ?_⟩
  have hc := ((rZ D).mp c.property).2.1
  rw [← crossCov hc]
  have he := D.T.sub_mem (h g) (stable_map D γ (h (conjH p γ g)))
  rw [conjVal] at he
  convert he using 1
  abel

theorem restrictMap (γ : G K) (U : Module.End ℤ_[p] (SelmerInf D)) (hs : Spec D γ U) :
    ∃ r : rationalZ D →ₗ[ℤ_[p]] LinearMap.ker (U - 1), ∀ c,
      ∃ e : towerZ D, (∀ g, c.val g.val - e.val g ∈ D.T) ∧ (r c).val = tc D e := by
  choose e he using fun c : rationalZ D => restrictGood D c.val ((rZ D).mp c.property)
  have h (c : rationalZ D) : tc D (e c) ∈ LinearMap.ker (U - 1) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact restrictFixed D γ U hs c (e c) (he c)
  let r : rationalZ D →ₗ[ℤ_[p]] LinearMap.ker (U - 1) :=
    { toFun := fun c => ⟨_,h c⟩
      map_add' := fun c d => by
        apply Subtype.ext
        change tc D (e (c+d)) = tc D (e c) + tc D (e d)
        rw [← map_add, tEq]
        refine ⟨0,fun g => ?_⟩
        rw [map_zero, sub_zero]
        have hh := D.T.sub_mem (D.T.add_mem (he c g) (he d g)) (he (c+d) g)
        simp only [Submodule.coe_add,Pi.add_apply] at hh ⊢
        convert hh using 1
        abel
      map_smul' := fun a c => by
        apply Subtype.ext
        change tc D (e (a • c)) = a • tc D (e c)
        rw [← map_smul, tEq]
        refine ⟨0,fun g => ?_⟩
        rw [map_zero, sub_zero]
        have hh := D.T.sub_mem (D.T.smul_mem a (he c g)) (he (a • c) g)
        rw [smul_sub, Submodule.coe_smul_of_tower, Pi.smul_apply, sub_sub_sub_cancel_left] at hh
        exact hh }
  exact ⟨r,fun c => ⟨e c,he c,rfl⟩⟩

end
end OMA.Ctl

-- Adjust each successive lift by a coboundary to obtain compatible functions.
-- Passing to the limit recovers the rational cocycle and its local witnesses.

open OMA.S_mo_49269
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
variable {K : Type*} [Field K] {p d : ℕ} [hp : Fact p.Prime]
  {ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])} {n : ℤ} (D : Datum ρ n)

theorem towerTorsion [NumberField K] (x : SelmerInf D) :
    ∃ m : ℕ, (p : ℤ_[p]) ^ m • x = 0 := by
  have : CompactSpace (tower K p) := isCompact_iff_compactSpace.mp (OMA.Cycl.closedH K p).isCompact
  obtain ⟨e,he⟩ := (show Function.Surjective (tc D) from Submodule.mkQ_surjective _) x
  have hc := ((tZ D).mp e.property).1.continuous
  obtain ⟨m,hm⟩ := (shrink (p := p) (isCompact_range hc) (tOpen D)).exists
  refine ⟨m,?_⟩
  rw [← he, ← map_smul, tZero]
  refine ⟨0,fun g => ?_⟩
  rw [map_zero, sub_zero]
  change (p : ℤ_[p]) ^ m • e.val g ∈ D.T
  rw [← castSm, PadicInt.coe_pow, PadicInt.coe_natCast]
  exact hm _ ⟨g,rfl⟩

theorem tSurj : Function.Surjective (tc D) :=
  Submodule.mkQ_surjective _

theorem adjust (x : towerZ D) (s : SelmerInf D) (hs : (p : ℤ_[p]) • s = tc D x) :
    ∃ y : towerZ D, tc D y = s ∧
      ∀ h, (p : ℤ_[p]) • y.val h - x.val h ∈ D.T := by
  obtain ⟨z,hz⟩ := tSurj D s
  rw [← hz, ← map_smul, tEq] at hs
  obtain ⟨b,hb⟩ := hs
  let w := (p : ℚ_[p])⁻¹ • b
  obtain ⟨e,he⟩ := restrictGood D _ (deltaGood D w)
  have he0 : tc D e = 0 := (tZero D e).mpr ⟨w,fun g => by simpa using D.T.neg_mem (he g)⟩
  refine ⟨z-e, by rw [map_sub, he0, sub_zero, hz], fun g => ?_⟩
  have h := D.T.add_mem (hb g) (D.T.smul_mem (p : ℤ_[p]) (he g))
  have hdelta : (p : ℤ_[p]) • delta ρ n g.val w = delta ρ n g.val b := by
    rw [← castP, ← map_smul, show (p : ℚ_[p]) • w = b from smul_inv_smul₀ pne b]
  simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_sub, hdelta] at h
  simp only [Submodule.coe_sub, Pi.sub_apply, smul_sub]
  convert h using 1
  abel

theorem repChain (s : ℕ → SelmerInf D) (hs : ∀ k, (p : ℤ_[p]) • s (k+1) = s k) :
    ∃ e : ℕ → towerZ D, (∀ k, tc D (e k) = s k) ∧
      ∀ k h, (p : ℤ_[p]) • (e (k+1)).val h - (e k).val h ∈ D.T := by
  let Y (k : ℕ) := {e : towerZ D // tc D e = s k}
  obtain ⟨x,hx⟩ := tSurj D (s 0)
  have step (k : ℕ) (y : Y k) : ∃ z : Y (k+1),
      ∀ h, (p : ℤ_[p]) • z.val.val h - y.val.val h ∈ D.T := by
    obtain ⟨z,hz,h⟩ := adjust D y.val _ ((hs k).trans y.property.symm)
    exact ⟨⟨z,hz⟩,h⟩
  choose next hn using step
  let f : ∀ k, Y k := Nat.rec (motive := Y) ⟨x,hx⟩ next
  exact ⟨fun k => (f k).val,fun k => (f k).property,fun k => hn k (f k)⟩

def Cov (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ)
    (c : tower K p → W p d) (g : G K) (b : W p d) : Prop :=
  ∀ h, act ρ n g (c (conjH p g h)) - c h = delta ρ n h.val b

def BoundH (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ)
    (c : tower K p → W p d) : Prop :=
  ∃ b, ∀ h : tower K p, c h = delta ρ n h.val b

theorem closeH (c : tower K p → W p d)
    (h : ∀ k, ∃ b, ∀ g : tower K p, den p k • c g - delta ρ n g.val b ∈ D.T) :
    BoundH ρ n c := by
  have H := closed_cob D.T (tCompact D) ⊥ (fun g : tower K p => delta ρ n g.val) c
    (fun k => by
      obtain ⟨b,hb⟩ := h k
      exact ⟨b,fun g => ⟨0,Submodule.zero_mem _,by simpa only [sub_zero] using hb g⟩⟩)
  simpa only [BoundH, Submodule.mem_bot, sub_eq_zero] using H

theorem liftChain (γ : G K) (U : Module.End ℤ_[p] (SelmerInf D)) (hu : Spec D γ U)
    (s : ℕ → LinearMap.ker (U-1)) (hs0 : s 0 ≠ 0)
    (hs : ∀ k, (p : ℤ_[p]) • s (k+1) = s k) :
    ∃ c : tower K p → W p d, Continuous c ∧ CrossH ρ n c ∧ Loc D c ∧
      (∃ b, Cov ρ n c γ b) ∧ ¬ BoundH ρ n c := by
  obtain ⟨e,he,hp'⟩ := repChain D (fun k => (s k).val) (fun k => congrArg Subtype.val (hs k))
  choose c hc using fun h => compatible (tCompact D) (fun k => (e k).val h) (fun k => hp' k h)
  have hz (k) := (tZ D).mp (e k).property
  have hfix (k) : U (tc D (e k)) = tc D (e k) := by
    rw [he]
    exact sub_eq_zero.mp (show U (s k).val - (s k).val = 0 from (s k).property)
  refine ⟨c,?_,?_,?_,?_,?_⟩
  · apply of_modCont D.T (tCompact D)
    intro k
    have hq : (fun h => D.T.mkQ (den p k • c h)) = D.T.mkQ ∘ (e k).val :=
      funext fun h => (Submodule.Quotient.eq D.T).mpr (hc h k)
    rw [hq]
    exact (hz k).1.comp _
  · intro g h
    apply sub_eq_zero.mp
    apply scaled_zero (p := p) (tCompact D)
    intro k
    have h1 := D.T.sub_mem (hc (g*h) k) (D.T.add_mem (hc g k) (stable_map D g.val (hc h k)))
    have h2 := D.T.add_mem h1 ((hz k).2.1 g h)
    rw [map_smul] at h2
    change den p k • (c (g*h) - (c g + act ρ n g.val (c h))) ∈ D.T
    rw [smul_sub, smul_add]
    convert h2 using 1
    abel
  · intro v
    let I := {g : tower K p // inertia v g.val}
    have hh (k) : ∃ b, ∀ i : I, ∃ a ∈ D.plus v,
        den p k • c i.val - delta ρ n i.val.val b - a ∈ D.T := by
      obtain ⟨b,hb⟩ := (hz k).2.2 v
      refine ⟨b,fun i => ?_⟩
      obtain ⟨a,ha,ht⟩ := hb i.val i.property
      refine ⟨a,ha,?_⟩
      convert D.T.add_mem (hc i.val k) ht using 1
      abel
    obtain ⟨b,hb⟩ := closed_cob D.T (tCompact D) (D.plus v)
      (fun i : I => delta ρ n i.val.val) (fun i => c i.val) hh
    exact ⟨b,fun g hg => hb ⟨g,hg⟩⟩
  · apply closeH D (fun g => act ρ n γ (c (conjH p γ g)) - c g)
    intro k
    obtain ⟨b,hb⟩ := (tFix D γ U hu (e k)).mp (hfix k)
    refine ⟨b,fun g => ?_⟩
    have ht := D.T.add_mem (D.T.sub_mem (stable_map D γ (hc (conjH p γ g) k)) (hc g k)) (hb g)
    rw [map_smul] at ht
    simp only [smul_sub]
    convert ht using 1
    abel
  · rintro ⟨b,hb⟩
    apply hs0
    apply Subtype.ext
    change (s 0).val = 0
    rw [← he 0, tZero]
    refine ⟨b,fun g => ?_⟩
    simpa only [den, pow_zero, inv_one, one_smul, hb, neg_sub] using D.T.neg_mem (hc g 0)

end
end OMA.Ctl

-- Normality of H and irreducibility force the H-fixed subspace to be zero
-- or the entire representation.

open OMA.S_mo_49269
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
variable {K : Type*} [Field K] {p d : ℕ} [hp : Fact p.Prime]
  {ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])} {n : ℤ} (D : Datum ρ n)

def DenseGen (p : ℕ) [Fact p.Prime] (γ : G K) : Prop :=
  Dense {g : G K | ∃ m : ℤ, g * (γ ^ m)⁻¹ ∈ tower K p}

theorem gen_ind {γ : G K} (hγ : DenseGen p γ)
    (P : G K → Prop) (hclose : IsClosed {g | P g})
    (hH : ∀ h : tower K p, P h.val) (hg : P γ)
    (hm : ∀ g h, P g → P h → P (g*h)) (hi : ∀ g, P g → P g⁻¹)
    (g : G K) : P g := by
  let S : Subgroup (G K) :=
    { carrier := {x | P x}
      mul_mem' := hm _ _
      one_mem' := hH 1
      inv_mem' := hi _ }
  apply closure_minimal _ hclose (hγ g)
  rintro y ⟨m,hy⟩
  have hh := hm _ _ (hH ⟨_,hy⟩) (show P (γ ^ m) from S.zpow_mem hg m)
  simpa using hh

theorem invariant_alt (N : Submodule ℚ_[p] (W p d))
    (hN : ∀ g x, x ∈ N → act ρ n g x ∈ N) (hirr : ρ.IsIrreducible) : N = ⊥ ∨ N = ⊤ := by
  let S : Subrepresentation ρ :=
    { toSubmodule := N.dualCoannihilator
      apply_mem_toSubmodule := by
        intro g x hx
        rw [Submodule.mem_dualCoannihilator] at hx ⊢
        intro f hf
        have h := hx _ (hN g⁻¹ f hf)
        have hu : (((cyclo K p g⁻¹ ^ (1 - n)).val : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
          rw [Ne, PadicInt.coe_eq_zero]
          exact Units.ne_zero _
        simp only [act, LinearMap.smul_apply, Representation.dual_apply,
          Module.Dual.transpose_apply, inv_inv, smul_eq_mul] at h
        exact (mul_eq_zero.mp h).resolve_left hu }
  have hh : N.dualCoannihilator.dualAnnihilator = N := Subspace.dualCoannihilator_dualAnnihilator_eq
  rcases hirr.eq_bot_or_eq_top S with h | h
  · have hs : N.dualCoannihilator = ⊥ := congrArg Subrepresentation.toSubmodule h
    rw [hs, Submodule.dualAnnihilator_bot] at hh
    exact Or.inr hh.symm
  · have hs : N.dualCoannihilator = ⊤ := congrArg Subrepresentation.toSubmodule h
    rw [hs, Submodule.dualAnnihilator_top] at hh
    exact Or.inl hh.symm

def dH (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ) :
    W p d →ₗ[ℚ_[p]] (tower K p → W p d) :=
  LinearMap.pi (fun h => delta ρ n h.val)

theorem memDH (x : W p d) :
    x ∈ (dH ρ n).ker ↔ ∀ h : tower K p, act ρ n h.val x = x := by
  rw [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun h => sub_eq_zero

theorem fixedMem (x : W p d) : x ∈ fixed ρ n ↔ ∀ g : G K, act ρ n g x = x := by
  rw [fixed, Submodule.mem_iInf]
  exact forall_congr' fun g => sub_eq_zero

theorem conjComm (g : G K) (h : tower K p) (x : W p d) :
    act ρ n g (act ρ n (conjH p g h).val x) = act ρ n h.val (act ρ n g x) := by
  rw [← aMul, ← aMul, conjVal, ← mul_assoc, mul_inv_cancel_left]

include D in
theorem dH_alt : (dH ρ n).ker = ⊥ ∨ (∀ h : tower K p, ∀ x, act ρ n h.val x = x) := by
  have hi : ∀ g x, x ∈ (dH ρ n).ker → act ρ n g x ∈ (dH ρ n).ker := by
    intro g x hx
    rw [memDH] at hx ⊢
    intro h
    rw [← conjComm, hx]
  rcases invariant_alt _ hi D.irreducible with he | he
  · exact Or.inl he
  · exact Or.inr fun h x => (memDH x).mp (he ▸ Submodule.mem_top) h

include D in
theorem fix_alt : fixed ρ n = ⊥ ∨ (∀ g : G K, ∀ x, act ρ n g x = x) := by
  have hi : ∀ g x, x ∈ fixed ρ n → act ρ n g x ∈ fixed ρ n := by
    intro g x hx
    rwa [(fixedMem x).mp hx]
  rcases invariant_alt _ hi D.irreducible with he | he
  · exact Or.inl he
  · exact Or.inr fun g x => (fixedMem x).mp (he ▸ Submodule.mem_top) g

end
end OMA.Ctl

-- If there are no H-fixed vectors, the covariance witness is unique.
-- The closed embedding of coboundaries makes it continuous in g.

open OMA.S_mo_49269
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
variable {K : Type*} [Field K] {p d : ℕ} [hp : Fact p.Prime]
  {ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])} {n : ℤ} (D : Datum ρ n)

include D in
theorem jointCont {Y : Type*} [TopologicalSpace Y] {f : Y → G K} {v : Y → W p d}
    (hf : Continuous f) (hv : Continuous v) :
    Continuous (fun y => act ρ n (f y) (v y)) := by
  let b := Module.finBasis ℚ_[p] (W p d)
  have he : (fun y => act ρ n (f y) (v y)) =
      fun y => ∑ i, b.equivFun (v y) i • act ρ n (f y) (b i) := by
    funext y
    simp only [← map_smul, ← map_sum, b.sum_equivFun]
  rw [he]
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (b.equivFun.toLinearMap.continuous_of_finiteDimensional.comp hv)).smul
    ((aCont D _).comp hf)

theorem conjCont (h : tower K p) :
    Continuous (fun g : G K => conjH p g h) :=
  ((continuous_inv.mul continuous_const).mul continuous_id).subtype_mk _

theorem conjMul (g k : G K) (h : tower K p) :
    conjH p (g*k) h = conjH p k (conjH p g h) := by
  apply Subtype.ext
  simp only [conjVal, mul_inv_rev, mul_assoc]

theorem deltaComm (g : G K) (h : tower K p) (x : W p d) :
    act ρ n g (delta ρ n (conjH p g h).val x) = delta ρ n h.val (act ρ n g x) := by
  rw [del, map_sub, conjComm, del]

def defect (ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])) (n : ℤ)
    (c : tower K p → W p d) (g : G K) : tower K p → W p d :=
  fun h => act ρ n g (c (conjH p g h)) - c h

variable {c : tower K p → W p d}

include D in
theorem defectCont (hc : Continuous c) : Continuous (defect ρ n c) := by
  apply continuous_pi
  intro h
  exact (jointCont D continuous_id (hc.comp (conjCont h))).sub continuous_const

theorem defectMul (c : tower K p → W p d) (g k : G K) (h : tower K p) :
    defect ρ n c (g*k) h = defect ρ n c g h + act ρ n g (defect ρ n c k (conjH p g h)) := by
  simp only [defect, conjMul, aMul, map_sub]
  abel

theorem covMul {g k : G K} {a b : W p d}
    (hg : Cov ρ n c g a) (hk : Cov ρ n c k b) : Cov ρ n c (g*k) (a + act ρ n g b) := by
  intro h
  change defect ρ n c (g*k) h = _
  rw [defectMul, show defect ρ n c g h = _ from hg h,
    show defect ρ n c k (conjH p g h) = _ from hk _, deltaComm, map_add]

theorem covInv {g : G K} {a : W p d} (hg : Cov ρ n c g a) :
    Cov ρ n c g⁻¹ (-(act ρ n g⁻¹ a)) := by
  intro h
  have h1 : defect ρ n c 1 h = 0 := by
    have he : conjH p 1 h = h := Subtype.ext (by simp [conjVal])
    simp only [defect, he, aOne, sub_self]
  have he := defectMul (ρ := ρ) (n := n) c g⁻¹ g h
  rw [inv_mul_cancel, h1, show defect ρ n c g (conjH p g⁻¹ h) = _ from hg _,
    deltaComm] at he
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left he.symm

theorem covH (hc : CrossH ρ n c) (g : tower K p) : Cov ρ n c g.val (c g) := by
  intro h
  have he := hc g (conjH p g.val h)
  have hh : g * conjH p g.val h = h * g := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, conjVal, ← mul_assoc, mul_inv_cancel_left, Subgroup.coe_mul]
  rw [hh, hc h g] at he
  rw [del]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, ← he, add_comm])

theorem covIff (g : G K) (b : W p d) :
    Cov ρ n c g b ↔ dH ρ n b = defect ρ n c g :=
  ⟨fun h => funext fun i => (h i).symm,fun h i => (congrFun h i).symm⟩

include D in
theorem covAll {γ : G K} (hγ : DenseGen p γ)
    (hc : Continuous c) (hz : CrossH ρ n c) (hγc : ∃ b, Cov ρ n c γ b) :
    ∀ g, ∃ b, Cov ρ n c g b := by
  apply gen_ind hγ (fun g => ∃ b, Cov ρ n c g b) _ (fun h => ⟨_,covH hz h⟩) hγc
  · rintro g k ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_,covMul ha hb⟩
  · rintro g ⟨a,ha⟩
    exact ⟨_,covInv ha⟩
  · simp only [covIff]
    exact (dH ρ n).range.closed_of_finiteDimensional.preimage (defectCont D hc)

include D in
theorem descendFree {γ : G K} (hγ : DenseGen p γ)
    (hc : Continuous c) (hz : CrossH ρ n c) (hγc : ∃ b, Cov ρ n c γ b)
    (hf : (dH ρ n).ker = ⊥) :
    ∃ f : G K → W p d, Continuous f ∧ Cross ρ n f ∧ ∀ h : tower K p, f h.val = c h := by
  choose f h using covAll D hγ hc hz hγc
  have hu (g : G K) (v : W p d) (hv : Cov ρ n c g v) : f g = v :=
    LinearMap.ker_eq_bot.mp hf (((covIff g _).mp (h g)).trans ((covIff g _).mp hv).symm)
  refine ⟨f,?_,fun g k => hu _ _ (covMul (h g) (h k)),fun k => hu _ _ (covH hz k)⟩
  have he : (dH ρ n) ∘ f = defect ρ n c := funext fun g => (covIff g _).mp (h g)
  rw [(LinearMap.isClosedEmbedding_of_injective hf).isEmbedding.continuous_iff,he]
  exact defectCont D hc

end
end OMA.Ctl

-- The overlap of H and the closure of the generator powers admits
-- p-power roots in H, so every continuous additive cocycle kills it.

open OMA.S_mo_49269
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
variable {K : Type*} [Field K] {p d : ℕ} [hp : Fact p.Prime]
  {ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])} {n : ℤ} (D : Datum ρ n)

structure Coord (p : ℕ) [Fact p.Prime] (γ : G K) where
  l : G K → ℤ_[p]
  cont : Continuous l
  gen : l γ = 1
  add : ∀ g h, l (g*h) = l g + l h
  ker : ∀ g, l g = 0 ↔ g ∈ tower K p

abbrev cycGroup (γ : G K) := (Subgroup.zpowers γ).topologicalClosure

instance cycCompact [NumberField K] (γ : G K) : CompactSpace (cycGroup γ) :=
  isCompact_iff_compactSpace.mp (Subgroup.zpowers γ).isClosed_topologicalClosure.isCompact

variable {γ : G K}

theorem Coord.powL (l : Coord p γ) (g : G K) (n : ℕ) : l.l (g ^ n) = (n : ℤ_[p]) * l.l g := by
  induction n with
  | zero => simpa using (l.ker 1).mpr (tower K p).one_mem
  | succ n ih => rw [pow_succ, l.add, ih, Nat.cast_succ, add_mul, one_mul]

theorem Coord.zpowL (l : Coord p γ) (m : ℤ) : l.l (γ ^ m) = m := by
  have h0 := (l.ker 1).mpr (tower K p).one_mem
  have hi (g : G K) : l.l g⁻¹ = - l.l g :=
    eq_neg_of_add_eq_zero_left (by rw [← l.add, inv_mul_cancel,h0])
  cases m with
  | ofNat n => simp [l.powL, l.gen]
  | negSucc n => simp [zpow_negSucc, hi, l.powL, l.gen]

theorem cycFactors [NumberField K] (l : Coord p γ) :
    Function.Surjective (fun z : tower K p × cycGroup γ => z.1.val * z.2.val) := by
  have hf : Continuous (fun x : cycGroup γ => l.l x.val) := l.cont.comp continuous_subtype_val
  intro g
  have hr : l.l g ∈ Set.range (fun x : cycGroup γ => l.l x.val) := by
    apply closure_minimal _ (isCompact_range hf).isClosed (PadicInt.denseRange_intCast (l.l g))
    rintro _ ⟨m,rfl⟩
    exact ⟨⟨_, (Subgroup.zpowers γ).le_topologicalClosure ⟨m,rfl⟩⟩,l.zpowL m⟩
  obtain ⟨x,hx⟩ := hr
  have hh : g * x.val⁻¹ ∈ tower K p := by
    rw [← l.ker, l.add, ← hx, ← l.add, mul_inv_cancel]
    exact (l.ker 1).mpr (tower K p).one_mem
  exact ⟨(⟨_,hh⟩,x),inv_mul_cancel_right g x.val⟩

theorem cycRoots [NumberField K] (l : Coord p γ) (g : tower K p) (hg : g.val ∈ cycGroup γ)
    (k : ℕ) : ∃ h : tower K p, h ^ (p ^ k) = g := by
  let r := (p : ℝ) ^ (-(k : ℤ))
  have hr : 0 < r := zpow_pos (Nat.cast_pos.mpr hp.out.pos) _
  have hc : IsClosed ({x : G K | r ≤ ‖l.l x‖} ∪ Set.range (fun y : G K => y ^ (p ^ k))) :=
    (isClosed_le continuous_const l.cont.norm).union
      (isCompact_range (continuous_id.pow (p ^ k))).isClosed
  have ha : (Subgroup.zpowers γ : Set (G K)) ⊆
      {x : G K | r ≤ ‖l.l x‖} ∪ Set.range (fun y : G K => y ^ (p ^ k)) := by
    rintro _ ⟨m,rfl⟩
    by_cases h : r ≤ ‖l.l (γ ^ m)‖
    · exact Or.inl h
    have hh := (not_le.mp h).le
    rw [l.zpowL] at hh
    obtain ⟨a,ha⟩ := (PadicInt.norm_int_le_pow_iff_dvd (p := p) (k := m) (n := k)).mp hh
    refine Or.inr ⟨γ ^ a, ?_⟩
    change (γ ^ a) ^ (p ^ k) = γ ^ m
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_pow, mul_comm, ← ha]
  have hb := closure_minimal ha hc hg
  rcases hb with h | ⟨y,hy⟩
  · change r ≤ ‖l.l g.val‖ at h
    rw [(l.ker _).mpr g.property,norm_zero] at h
    exact absurd h (not_le.mpr hr)
  · have hy0 := (l.ker _).mpr g.property
    rw [← hy,l.powL,Nat.cast_pow] at hy0
    have hyH : y ∈ tower K p := (l.ker y).mp
      ((mul_eq_zero.mp hy0).resolve_left (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)))
    exact ⟨⟨y,hyH⟩,Subtype.ext hy⟩

variable {c : tower K p → W p d}

theorem killCyc [NumberField K] (l : Coord p γ) (hc : Continuous c)
    (hz : CrossH ρ n c) (ht : ∀ h : tower K p, ∀ x, act ρ n h.val x = x) :
    ∀ h : tower K p, h.val ∈ cycGroup γ → c h = 0 := by
  have : CompactSpace (tower K p) := isCompact_iff_compactSpace.mp (OMA.Cycl.closedH K p).isCompact
  have h1 : c 1 = 0 := by
    have h := hz 1 1
    rw [ht,one_mul] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  have hpow (y : tower K p) (m : ℕ) : c (y ^ m) = (m : ℚ_[p]) • c y := by
    induction m with
    | zero => simp [h1]
    | succ m ih => rw [pow_succ, hz, ht, ih, Nat.cast_succ, add_smul, one_smul]
  intro h hh
  apply scaled_zero (p := p) (isCompact_range hc)
  intro k
  obtain ⟨y,hy⟩ := cycRoots l h hh k
  refine ⟨y,?_⟩
  rw [← hy, hpow,Nat.cast_pow, den, inv_smul_smul₀ (pow_ne_zero _ pne)]

end
end OMA.Ctl

-- If H acts trivially, extend by zero on the closure of the generator
-- powers. The quotient map from the product gives continuity.

open OMA.S_mo_49269
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
variable {K : Type*} [Field K] [NumberField K] {p d : ℕ} [hp : Fact p.Prime]
  {ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])} {n : ℤ} (D : Datum ρ n)
  {γ : G K} {c : tower K p → W p d}

include D in
theorem descendTriv (l : Coord p γ) (hγ : DenseGen p γ) (hc : Continuous c)
    (hz : CrossH ρ n c) (hγc : ∃ b, Cov ρ n c γ b)
    (ht : ∀ h : tower K p, ∀ x, act ρ n h.val x = x) :
    ∃ f : G K → W p d, Continuous f ∧ Cross ρ n f ∧ ∀ h : tower K p, f h.val = c h := by
  have hh (h k : tower K p) : c (h*k) = c h + c k := by rw [hz, ht]
  have heq (g : G K) (h : tower K p) : c (conjH p g⁻¹ h) = act ρ n g (c h) := by
    obtain ⟨b,hb⟩ := covAll D hγ hc hz hγc g
    have he := hb (conjH p g⁻¹ h)
    have hi : conjH p g (conjH p g⁻¹ h) = h := by
      rw [← conjMul, inv_mul_cancel]
      exact Subtype.ext (by simp [conjVal])
    rw [hi,del,ht,sub_self,sub_eq_zero] at he
    exact he.symm
  let π : tower K p × cycGroup γ → G K := fun z => z.1.val * z.2.val
  have hsur : Function.Surjective π := cycFactors l
  choose r hr using (show Function.Surjective π from hsur)
  let f : G K → W p d := fun g => c (r g).1
  have hspec (h : tower K p) (x : cycGroup γ) : f (h.val*x.val) = c h := by
    let y := r (h.val*x.val)
    have hxy : y.1.val * y.2.val = h.val*x.val := hr _
    have hval : (h⁻¹ * y.1).val = x.val * y.2.val⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, eq_mul_inv_iff_mul_eq, mul_assoc, hxy, inv_mul_cancel_left]
    have hy := killCyc l hc hz ht (h⁻¹*y.1)
      (by rw [hval]; exact (cycGroup γ).mul_mem x.property ((cycGroup γ).inv_mem y.2.property))
    change c y.1 = c h
    calc
      _ = c (h * (h⁻¹ * y.1)) := by rw [mul_inv_cancel_left]
      _ = c h := by rw [hh,hy,add_zero]
  have : CompactSpace (tower K p) := isCompact_iff_compactSpace.mp (OMA.Cycl.closedH K p).isCompact
  refine ⟨f,?_,?_,fun h => by simpa using hspec h 1⟩
  · have hπ : Continuous π :=
      (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
    rw [(hπ.isClosedMap.isQuotientMap hπ hsur).continuous_iff]
    have he : f ∘ π = c ∘ Prod.fst := funext fun z => hspec z.1 z.2
    rw [he]
    exact hc.comp continuous_fst
  · intro g k
    obtain ⟨⟨h,x⟩, rfl⟩ := hsur g
    obtain ⟨⟨j,y⟩, rfl⟩ := hsur k
    change f (h.val*x.val*(j.val*y.val)) = f (h.val*x.val) + act ρ n (h.val*x.val) (f (j.val*y.val))
    have he : h.val*x.val*(j.val*y.val) =
        (h * conjH p x.val⁻¹ j).val * (x*y).val := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, conjVal, inv_inv]
      group
    rw [he, hspec, hspec, hspec, hh, heq, aMul, ht]

theorem descend (l : Coord p γ) (hγ : DenseGen p γ) (hc : Continuous c)
    (hz : CrossH ρ n c) (hl : Loc D c) (hγc : ∃ b, Cov ρ n c γ b) :
    ∃ f : rationalZ D, ∀ h : tower K p, f.val h.val = c h := by
  have he : ∃ f : G K → W p d, Continuous f ∧ Cross ρ n f ∧ ∀ h : tower K p, f h.val = c h := by
    rcases dH_alt D with ha | ha
    · exact descendFree D hγ hc hz hγc ha
    · exact descendTriv D l hγ hc hz hγc ha
  obtain ⟨f,hf,hf',hfe⟩ := he
  exact ⟨⟨f,(rZ D).mpr ⟨hf,hf',by rwa [show (fun h : tower K p => f h.val) = c from funext hfe]⟩⟩,hfe⟩

end
end OMA.Ctl

-- Identify classes which restrict to coboundaries with the image of
-- the global fixed vectors under multiplication by the cyclotomic coordinate.

open OMA.S_mo_49269
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
variable {K : Type*} [Field K] {p d : ℕ} [hp : Fact p.Prime]
  {ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])} {n : ℤ} (D : Datum ρ n)
  {γ : G K}

theorem crossExt (hγ : DenseGen p γ) {c f : G K → W p d} (hc : Continuous c)
    (hf : Continuous f) (hz : Cross ρ n c) (hz' : Cross ρ n f)
    (hH : ∀ h : tower K p, c h.val = f h.val) (hg : c γ = f γ) : c = f := by
  apply funext
  apply gen_ind hγ (fun g => c g = f g) (isClosed_eq hc hf) hH hg
  · intro g k h1 h2; rw [hz,hz',h1,h2]
  · intro g h
    have h1 := hz g⁻¹ g
    have h2 := hz' g⁻¹ g
    rw [inv_mul_cancel, show c 1 = f 1 from hH 1,h] at h1
    rw [inv_mul_cancel] at h2
    exact add_right_cancel (h1.symm.trans h2)

include D in
theorem deltaSurj (hγ : DenseGen p γ) (h0 : fixed ρ n = ⊥)
    (ht : ∀ h : tower K p, ∀ x, act ρ n h.val x = x) :
    Function.Surjective (delta ρ n γ) := by
  rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h : x ∈ fixed ρ n := by
    rw [fixedMem]
    apply gen_ind hγ (fun g => act ρ n g x = x) (isClosed_eq (aCont D x) continuous_const)
      (fun k => ht k x) (sub_eq_zero.mp hx)
    · intro g k hg hk
      rw [aMul, hk, hg]
    · intro g hg
      calc
        _ = act ρ n g⁻¹ (act ρ n g x) := by rw [hg]
        _ = x := by rw [← aMul, inv_mul_cancel, aOne]
  simpa [h0] using h

include D in
theorem restricted_cob (hγ : DenseGen p γ) (h0 : fixed ρ n = ⊥)
    {c : G K → W p d} (hc : Continuous c) (hz : Cross ρ n c)
    (hb : BoundH ρ n (fun h => c h.val)) : ∃ b, ∀ g, c g = delta ρ n g b := by
  obtain ⟨b,hb⟩ := hb
  change ∀ h : tower K p, c h.val = delta ρ n h.val b at hb
  have hex : ∃ a, (∀ g : tower K p, c g.val = delta ρ n g.val a) ∧ c γ = delta ρ n γ a := by
    rcases dH_alt D with h | h
    · refine ⟨b,hb,?_⟩
      apply sub_eq_zero.mp
      apply LinearMap.ker_eq_bot'.mp h
      ext1 g
      change delta ρ n g.val (c γ - delta ρ n γ b) = 0
      rw [map_sub, ← crossCov hz, ← conjVal, hb, hb, deltaComm, del (g := γ), map_sub, sub_self]
    · obtain ⟨a,ha⟩ := deltaSurj D hγ h0 h (c γ)
      refine ⟨a,fun g => ?_,ha.symm⟩
      simp only [hb,del,h,sub_self]
  obtain ⟨a,ha,hag⟩ := hex
  exact ⟨a,congrFun (crossExt hγ hc (deltaGood D a).1 hz (deltaCross a) ha hag)⟩

def infl (l : Coord p γ) (x : fixed ρ n) : G K → W p d :=
  fun g => (l.l g : ℚ_[p]) • x.val

theorem inflGood (l : Coord p γ) (x : fixed ρ n) : Good D (infl l x) := by
  refine ⟨?_,fun g k => ?_,fun v => ⟨0,fun g _ => ?_⟩⟩
  · exact ((show Continuous (fun a : ℤ_[p] => (a : ℚ_[p])) from
      continuous_subtype_val).comp l.cont).smul continuous_const
  · simp only [infl, l.add, PadicInt.coe_add, add_smul, map_smul,
      (fixedMem _).mp x.property]
  · simp [infl, (l.ker g.val).mpr g.property]

def inflMap (l : Coord p γ) : fixed ρ n →ₗ[ℚ_[p]] rationalZ D where
  toFun x := ⟨infl l x, (rZ D).mpr (inflGood D l x)⟩
  map_add' x y := by
    apply Subtype.ext
    funext g
    exact smul_add _ x.val y.val
  map_smul' a x := by
    apply Subtype.ext
    funext g
    exact smul_comm (l.l g : ℚ_[p]) a x.val

def inflation (l : Coord p γ) : fixed ρ n →ₗ[ℚ_[p]] Selmer D :=
  rc D ∘ₗ inflMap D l

theorem inflInj (l : Coord p γ) : Function.Injective (inflation D l) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rcases fix_alt D with ht | ht
  · exact Subtype.ext (show x.val = 0 by simpa [ht] using x.property)
  · obtain ⟨a,ha⟩ := (rZero D _).mp hx
    apply Subtype.ext
    have he : (l.l γ : ℚ_[p]) • x.val = delta ρ n γ a := ha γ
    simpa [l.gen,del,ht] using he

theorem inflRange (l : Coord p γ) (hγ : DenseGen p γ) (c : rationalZ D) :
    rc D c ∈ LinearMap.range (inflation D l) ↔ BoundH ρ n (fun h => c.val h.val) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨b,hb⟩ := (rEq D c (inflMap D l x)).mp hx.symm
    refine ⟨b,fun g => ?_⟩
    have hzero : (inflMap D l x).val g.val = 0 := by
      change (l.l g.val : ℚ_[p]) • x.val = 0
      rw [(l.ker _).mpr g.property,PadicInt.coe_zero,zero_smul]
    simpa only [hzero,sub_zero] using hb g.val
  · intro hb
    obtain ⟨hc,hz,_⟩ := (rZ D).mp c.property
    rcases fix_alt D with h | h
    · have h0 := (rZero D c).mpr (restricted_cob D hγ h hc hz hb)
      exact ⟨0,by rw [map_zero,h0]⟩
    · let x : fixed ρ n := ⟨c.val γ, (fixedMem _).mpr (fun g => h g _)⟩
      have hg := inflGood D l x
      obtain ⟨b,hb⟩ := hb
      change ∀ h : tower K p, c.val h.val = delta ρ n h.val b at hb
      have he : c.val = infl l x := by
        apply crossExt hγ hc hg.1 hz hg.2.1
        · intro g
          rw [hb g, del, h, sub_self]
          simp only [infl, (l.ker _).mpr g.property, PadicInt.coe_zero,zero_smul]
        · simp [infl,l.gen,x]
      exact ⟨x,congrArg (rc D) (Subtype.ext he.symm)⟩

end
end OMA.Ctl

-- Compare dimensions by pairing with the rationalized dual of the fixed
-- tower classes. A single nonzero lift gives the strict inequality.

open OMA.S_mo_49269
namespace OMA.Ctl
noncomputable section
open Module Filter Topology
open scoped TensorProduct
variable {K : Type*} [Field K] {p d : ℕ} [hp : Fact p.Prime]
  {ρ : Representation ℚ_[p] (G K) (Fin d → ℚ_[p])} {n : ℤ} (D : Datum ρ n)
  {γ : G K}

theorem quotientPair {V S : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [AddCommGroup S] [Module ℤ_[p] S]
    (B : Submodule ℚ_[p] V) (P : V → Prop) (r : V →ₗ[ℤ_[p]] S)
    (h : ∀ v, (∀ q : ℚ_[p], r (q • v) = 0) ↔ P v) (hB : ∀ v ∈ B, P v) :
    ∃ F : (V ⧸ B) →ₗ[ℚ_[p]] Module.Dual ℚ_[p] (PX p S),
      ∀ v, F (B.mkQ v) = 0 ↔ P v := by
  obtain ⟨f,hf⟩ := pairMap r
  have hker : B ≤ f.ker := fun v hv => (hf v).mpr ((h v).mpr (hB v hv))
  exact ⟨B.liftQ f hker,fun v => (hf v).trans (h v)⟩

set_option maxHeartbeats 2000000 in
theorem zeroCriterion (U : Module.End ℤ_[p] (SelmerInf D))
    (r : rationalZ D →ₗ[ℤ_[p]] LinearMap.ker (U - 1))
    (hr : ∀ c, ∃ e : towerZ D, (∀ g, c.val g.val - e.val g ∈ D.T) ∧ (r c).val = tc D e)
    (z : rationalZ D) :
    (∀ q : ℚ_[p], r (q • z) = 0) ↔ BoundH ρ n (fun h => z.val h.val) := by
  constructor
  · intro hz
    apply closeH D
    intro k
    obtain ⟨e,he,hr'⟩ := hr (den p k • z)
    have he0 : tc D e = 0 := hr'.symm.trans (congrArg Subtype.val (hz (den p k)))
    exact (tZeroLift D (fun g => den p k • z.val g.val) e he).mp he0
  · rintro ⟨b,hb⟩ q
    change ∀ g : tower K p, z.val g.val = delta ρ n g.val b at hb
    obtain ⟨e,he,hr'⟩ := hr (q • z)
    apply Subtype.ext
    rw [hr']
    apply (tZeroLift D (fun g => q • z.val g.val) e he).mpr
    refine ⟨q • b,fun g => ?_⟩
    change q • z.val g.val - delta ρ n g.val (q • b) ∈ D.T
    rw [hb g, map_smul, sub_self]
    exact D.T.zero_mem

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem resKernel (U : Module.End ℤ_[p] (SelmerInf D)) (hs : Spec D γ U) :
    ∃ F : Selmer D →ₗ[ℚ_[p]] Module.Dual ℚ_[p] (PX p (LinearMap.ker (U-1))),
      ∀ z : rationalZ D, F (rc D z) = 0 ↔ BoundH ρ n (fun h => z.val h.val) := by
  obtain ⟨r,hr⟩ := restrictMap D γ U hs
  have hB (z : rationalZ D) (hz : z ∈ (rationalB ρ n).comap (rationalZ D).subtype) :
      BoundH ρ n (fun h => z.val h.val) := by
    obtain ⟨b,hb⟩ := rB.mp (show z.val ∈ rationalB ρ n from hz)
    exact ⟨b,fun g => hb g.val⟩
  exact quotientPair (p := p) (V := ↥(rationalZ D)) (S := ↥(LinearMap.ker (U-1)))
    ((rationalB ρ n).comap (rationalZ D).subtype)
    (fun z => BoundH ρ n (fun h => z.val h.val)) r (zeroCriterion D U r hr) hB

theorem hasChain {S : Type*} [AddCommGroup S] [Module ℤ_[p] S]
    (ht : ∀ x : S, ∃ m : ℕ, (p : ℤ_[p]) ^ m • x = 0)
    [FiniteDimensional ℚ_[p] (PX p S)] [Nontrivial (PX p S)] :
    ∃ x : ℕ → S, x 0 ≠ 0 ∧ ∀ k, (p : ℤ_[p]) • x (k+1) = x k :=
  getChainAux (p := p) (S := S) (finrank ℚ_[p] (PX p S)) ht
    (nonzeroUnbounded (p := p) (S := S)) le_rfl

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem fixedChain [NumberField K] (U : Module.End ℤ_[p] (SelmerInf D))
    [FiniteDimensional ℚ_[p] (PX p (LinearMap.ker (U-1)))]
    [Nontrivial (PX p (LinearMap.ker (U-1)))] :
    ∃ s : ℕ → LinearMap.ker (U-1), s 0 ≠ 0 ∧ ∀ k, (p : ℤ_[p]) • s (k+1) = s k := by
  have ht (s : LinearMap.ker (U-1)) : ∃ k : ℕ, (p : ℤ_[p]) ^ k • s = 0 := by
    obtain ⟨k,hk⟩ := towerTorsion D s.val
    exact ⟨k,Subtype.ext hk⟩
  exact hasChain (p := p) (S := ↥(LinearMap.ker (U-1))) ht

set_option maxHeartbeats 2000000 in
theorem nonBounded [NumberField K] (l : Coord p γ) (hγ : DenseGen p γ)
    (U : Module.End ℤ_[p] (SelmerInf D)) (hs : Spec D γ U)
    (ch : ∃ s : ℕ → LinearMap.ker (U-1), s 0 ≠ 0 ∧ ∀ k, (p : ℤ_[p]) • s (k+1) = s k) :
    ∃ z : rationalZ D, ¬ BoundH ρ n (fun h => z.val h.val) := by
  obtain ⟨s,hs0,hp'⟩ := ch
  obtain ⟨c,hc,hz,hl,hg,hb⟩ := liftChain D γ U hs s hs0 hp'
  obtain ⟨z,hz'⟩ := descend D l hγ hc hz hl hg
  refine ⟨z,?_⟩
  rwa [show (fun h : tower K p => z.val h.val) = c from funext hz']

theorem rankLemma {A B V : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]
    [Module ℚ_[p] A] [Module ℚ_[p] B] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] A] [FiniteDimensional ℚ_[p] B]
    (i : A →ₗ[ℚ_[p]] V) (f : V →ₗ[ℚ_[p]] Module.Dual ℚ_[p] B)
    (hi : Function.Injective i) (hex : f.ker = i.range)
    (hne : Nontrivial B → ∃ v, f v ≠ 0) :
    FiniteDimensional ℚ_[p] V ∧
    finrank ℚ_[p] A ≤ finrank ℚ_[p] V ∧
    (0 < finrank ℚ_[p] B ↔ finrank ℚ_[p] A < finrank ℚ_[p] V) ∧
    finrank ℚ_[p] V - finrank ℚ_[p] A ≤ finrank ℚ_[p] B := by
  have he : Function.Exact i f.rangeRestrict :=
    LinearMap.exact_iff.mpr (f.ker_rangeRestrict.trans hex)
  have hV := Module.Finite.of_exact he f.surjective_rangeRestrict
  have hdim := f.finrank_range_add_finrank_ker
  rw [hex, LinearMap.finrank_range_of_inj hi] at hdim
  have hle := f.range.finrank_le
  rw [Subspace.dual_finrank_eq] at hle
  refine ⟨hV,by omega,⟨fun h => ?_,by omega⟩,by omega⟩
  obtain ⟨v,hv⟩ := hne (Module.finrank_pos_iff.mp h)
  have hpos : 0 < finrank ℚ_[p] f.range :=
    Submodule.one_le_finrank_iff.mpr (fun hh => hv (by
      have hmem := f.mem_range_self v
      simpa [hh] using hmem))
  omega

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem control [NumberField K] (l : Coord p γ) (hγ : DenseGen p γ)
    (U : Module.End ℤ_[p] (SelmerInf D)) (hs : Spec D γ U)
    (hx : FiniteDimensional ℚ_[p] (X D)) :
    FiniteDimensional ℚ_[p] (Selmer D) ∧
    finrank ℚ_[p] (fixed ρ n) ≤ finrank ℚ_[p] (Selmer D) ∧
    (0 < finrank ℚ_[p] (PX p (LinearMap.ker (U-1))) ↔
      finrank ℚ_[p] (fixed ρ n) < finrank ℚ_[p] (Selmer D)) ∧
    finrank ℚ_[p] (Selmer D) - finrank ℚ_[p] (fixed ρ n) ≤
      finrank ℚ_[p] (PX p (LinearMap.ker (U-1))) := by
  have : FiniteDimensional ℚ_[p] (PX p (LinearMap.ker (U-1))) :=
    Module.Finite.of_surjective _ (res_onto (LinearMap.ker (U-1)))
  obtain ⟨F,hF⟩ := resKernel D U hs
  apply rankLemma (inflation D l) F (inflInj D l)
  · ext x
    obtain ⟨z,rfl⟩ := (show Function.Surjective (rc D) from Submodule.mkQ_surjective _) x
    rw [LinearMap.mem_ker, hF, inflRange D l hγ]
  · intro hn
    obtain ⟨z,hz⟩ := nonBounded D l hγ U hs (fixedChain D U)
    exact ⟨rc D z,fun he => hz ((hF z).mp he)⟩

end
end OMA.Ctl

-- Evaluate the local characteristic identity at 1 and bound geometric
-- multiplicity by root multiplicity.

open OMA.S_mo_49269 OMA.S_mo_49269_aux OMA.Ctl
open Module Filter Topology

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_49269.main := by
  intro p _ K _ _ d ρ n D L hLMC
  obtain ⟨U, ⟨γ,hγ,hs⟩, hX, e, he, hen, hL⟩ := hLMC
  obtain ⟨l,hl,hlγ,hadd,hker⟩ := OMA.Cycl.cyclo_coordinate K p γ hγ
  let coord : Coord p γ := ⟨l,hl,hlγ,hadd,hker⟩
  obtain ⟨hfin,hle,hpos,hbound⟩ := control D coord hγ U hs hX
  have : Module.Finite ℚ_[p] (X D) := hX
  have : Module.Free ℚ_[p] (X D) := Module.Free.of_divisionRing _ _
  refine ⟨hfin, ?_⟩
  dsimp only
  unfold characteristic at hL
  set f := dualAction D U with hf
  have hdim : finrank ℚ_[p] (f.eigenspace 1) = finrank ℚ_[p] (PX p (LinearMap.ker (U-1))) :=
    eigenspace_finrank p U
  have hord := order_eq f.charpoly (LinearMap.charpoly_monic f).ne_zero e L (n : ℚ_[p]) he hen hL
  have hLn : L n = e n * f.charpoly.eval 1 := by
    simpa using hL.self_of_nhds
  have hroot : f.charpoly.eval 1 = 0 ↔ 0 < finrank ℚ_[p] (f.eigenspace 1) := by
    rw [← Polynomial.IsRoot.def, ← Module.End.hasEigenvalue_iff_isRoot_charpoly,
      Module.End.hasEigenvalue_iff, Nat.pos_iff_ne_zero]
    exact not_congr Submodule.finrank_eq_zero.symm
  refine ⟨hle, ?_, ?_⟩
  · rw [hLn, mul_eq_zero, or_iff_right hen, hroot, hdim]
    exact hpos
  · rw [hord]
    have hmult := LinearMap.finrank_eigenspace_le f 1
    rw [hdim] at hmult
    exact_mod_cast hbound.trans hmult
