import OMAStatements.S_mo_221703

namespace OMA.P_mo_221703

open OMA.S_mo_221703
open Filter
open scoped Topology

/- The contracting group and matrix transport are adapted from the merged
Green100 operator norm reductions R1.H1.R1 and R1.H3. They formalize the
ingredients of Eckhardt, arXiv:2608.28772, Theorem 3.1 and Example 3.2. -/

namespace WitnessAndTransport
def H1 : Prop := ∃ G : Type, ∃ _ : Group G, ∃ _ : Countable G, ∃ Γ : Subgroup G,
  Group.FG Γ ∧ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : Γ →* E ≃ₗᵢ[ℂ] E) (c : Γ → E), (∀ g h, c (g*h) = c g + ρ g (c h)) →
    ∃ v : E, ∀ g, c g = ρ g v - v) ∧
  ∃ t : G, (∀ g ∈ Γ, t*g*t⁻¹ ∈ Γ) ∧ ∃ g ∈ Γ, t⁻¹*g*t ∉ Γ

def H3 : Prop := ∀ (G : Type) [Group G] [Countable G] (Γ : Subgroup G),
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : Γ →* E ≃ₗᵢ[ℂ] E) (c : Γ → E), (∀ g h, c (g*h) = c g + ρ g (c h)) →
    ∃ v : E, ∀ g, c g = ρ g v - v) →
  ∀ t : G, (∀ g ∈ Γ, t*g*t⁻¹ ∈ Γ) →
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : G →* E ≃ₗᵢ[ℂ] E), (∃ n : ℕ → ℕ, ∃ U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ,
    (∀ g h, Tendsto (fun j => opDist (U j (g*h)) (U j g*U j h)) atTop (𝓝 0)) ∧
    ∀ (A : Finset G) (z : G → ℂ) (b : ℝ),
      (∀ᶠ j in atTop, ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (∑ g ∈ A, z g • (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ))‖ ≤ b) →
      ∀ v : E, ‖∑ g ∈ A, z g • ρ g v‖ ≤ b*‖v‖) →
    ∀ v : E, (∀ g ∈ Γ, ρ (t*g*t⁻¹) v = v) → ∀ g ∈ Γ, ρ g v = v


end WitnessAndTransport

section
-- Credit: @marcusbuffett
namespace ContractingGroup

/-- The affine lattice in Eckhardt, Example 3.2: the integral special linear
group in dimension three acts on the translation lattice, and the resulting
semidirect product is finitely generated and has the Hilbert fixed point property. -/
def H1 : Prop := ∃ L : Type, ∃ _ : Group L, ∃ _ : Countable L,
  ∃ a : L →* MulAut (Multiplicative (Fin 3 → ℤ)),
  let B := Multiplicative (Fin 3 → ℤ) ⋊[a] L
  Group.FG B ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : B →* E ≃ₗᵢ[ℂ] E) (c : B → E), (∀ g h, c (g*h) = c g + ρ g (c h)) →
    ∃ v : E, ∀ g, c g = ρ g v - v

/-- Ascending HNN extensions place every proper self-embedding of a
countable group inside a countable group as a contracting conjugation. -/
def H2 : Prop := ∀ (B : Type) [Group B] [Countable B] (φ : B →* B),
  Function.Injective φ → ¬Function.Surjective φ →
  ∃ G : Type, ∃ _ : Group G, ∃ _ : Countable G, ∃ i : B →* G,
  Function.Injective i ∧ ∃ t : G, (∀ x : B, t*i x*t⁻¹ = i (φ x)) ∧
    ∃ x : B, t⁻¹*i x*t ∉ i.range

/-- Doubling the translation coordinates gives a proper self-embedding for
any action on the free abelian lattice of rank three. -/
def H3 : Prop := ∀ (L : Type) [Group L] (a : L →* MulAut (Multiplicative (Fin 3 → ℤ))),
  let B := Multiplicative (Fin 3 → ℤ) ⋊[a] L
  ∃ φ : B →* B, Function.Injective φ ∧ ¬Function.Surjective φ

theorem combine : H1 → H2 → H3 → WitnessAndTransport.H1 := by
  rintro ⟨L,groupL,countL,a,fg,fix⟩ extendGroup dilate
  let B := Multiplicative (Fin 3 → ℤ) ⋊[a] L
  letI : Countable L := countL
  letI : Countable (Multiplicative (Fin 3 → ℤ)) := by change Countable (Fin 3 → ℤ); infer_instance
  letI : Countable B := (SemidirectProduct.equivProd (φ := a)).injective.countable
  obtain ⟨φ,inj,proper⟩ := dilate L a
  obtain ⟨G,_,_,i,inj',t,conj,g,hg⟩ := extendGroup B φ inj proper
  let e : B ≃* i.range := MonoidHom.ofInjective inj'
  letI : Group.FG B := fg
  refine ⟨G,inferInstance,inferInstance,i.range,inferInstance,?_,t,?_,i g,⟨g,rfl⟩,hg⟩
  · intro E _ _ _ ρ c hc
    obtain ⟨v,hv⟩ := fix E (ρ.comp e.toMonoidHom) (fun a ↦ c (e a))
      (fun a b ↦ by simpa only [map_mul,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] using hc (e a) (e b))
    exact ⟨v, fun a ↦ by simpa only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,e.apply_symm_apply] using hv (e.symm a)⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨φ x,(conj x).symm⟩

end ContractingGroup
end

section
/-!
Reduction of `Green100.green_100.variants.operator_norm.R1.H1.R1.H1` (Property (FH) and finite
generation of `ℤ³ ⋊ SL(3, ℤ)`) to two classical theorems:
1. `H1`: Carter-Keller (1983) bounded elementary generation of `SL(3, ℤ)` by transvections.
2. `H2`: Burger (1991) / Shalom (1999) relative Property (FH) for `(SL(2, ℤ) ⋊ ℤ², ℤ²)`.

In `main`, we construct the natural action of `SL(3, ℤ)` on `Multiplicative (Fin 3 → ℤ)`,
prove `Countable` and `Group.FG` of `B = ℤ³ ⋊ SL(3, ℤ)` from `H1`, embed five copies of
`ℤ² ⋊ SL(2, ℤ)` into `B` (two lattice blocks and three cyclically conjugated upper-column blocks)
to uniformly bound any 1-cocycle on `ℤ³` and on all six elementary root subgroups via `H2`,
extend the uniform bound to all of `B` via `H1`, and deduce existence of a fixed point by the
Bruhat-Tits Chebyshev center theorem on Hilbert spaces.
-/

open Filter
open scoped Topology

namespace IntegralAffineFixedPoint

/- Carter-Keller (1983): bounded generation of SL(3, ℤ) by elementary transvections. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ A : Matrix.SpecialLinearGroup (Fin 3) ℤ,
    ∃ l : List (Fin 3 × Fin 3 × ℤ),
      l.length ≤ N ∧
      (∀ e ∈ l, e.1 ≠ e.2.1) ∧
      (A : Matrix (Fin 3) (Fin 3) ℤ) = (l.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod

/- Burger (1991) / Shalom (1999): relative Property (FH) for (SL(2, ℤ) ⋊ ℤ², ℤ²),
every Hilbert 1-cocycle of ℤ² ⋊ SL(2, ℤ) is bounded on the normal subgroup ℤ². -/
def H2 : Prop :=
  ∀ (a₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* MulAut (Multiplicative (Fin 2 → ℤ))),
    (∀ g x, Multiplicative.toAdd (a₂ g x) = (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd x)) →
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (ρ : (Multiplicative (Fin 2 → ℤ) ⋊[a₂] Matrix.SpecialLinearGroup (Fin 2) ℤ) →* E ≃ₗᵢ[ℂ] E)
      (c : (Multiplicative (Fin 2 → ℤ) ⋊[a₂] Matrix.SpecialLinearGroup (Fin 2) ℤ) → E),
      (∀ g h, c (g * h) = c g + ρ g (c h)) →
      ∃ M : ℝ, ∀ x : Multiplicative (Fin 2 → ℤ), ‖c (SemidirectProduct.inl x)‖ ≤ M

/- Bruhat-Tits / Chebyshev center lemma: every bounded 1-cocycle into a Hilbert space is a coboundary. -/
lemma chebyshev_center_of_bdd_cocycle {B E : Type} [Group B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : B →* E ≃ₗᵢ[ℂ] E) (c : B → E) (hc : ∀ g h, c (g * h) = c g + ρ g (c h))
    (R : ℝ) (hR : ∀ g : B, ‖c g‖ ≤ R) :
    ∃ v : E, ∀ g : B, c g = ρ g v - v := by
  let rad : E → ℝ := fun x => ⨆ g : B, ‖c g - x‖ ^ 2
  have hbdd : ∀ x : E, BddAbove (Set.range fun g : B => ‖c g - x‖ ^ 2) := by
    intro x
    refine ⟨(R + ‖x‖) ^ 2, ?_⟩
    rintro _ ⟨g, rfl⟩
    have hle : ‖c g - x‖ ≤ R + ‖x‖ := (norm_sub_le (c g) x).trans (add_le_add (hR g) le_rfl)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hrad_ge : ∀ (x : E) (g : B), ‖c g - x‖ ^ 2 ≤ rad x := fun x g => le_ciSup (hbdd x) g
  have hrad_nonneg : ∀ x : E, 0 ≤ rad x := fun x => (sq_nonneg _).trans (hrad_ge x 1)
  have hbdd_inf : BddBelow (Set.range rad) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hrad_nonneg x⟩
  let r : ℝ := ⨅ x : E, rad x
  have hr_le : ∀ x : E, r ≤ rad x := fun x => ciInf_le hbdd_inf x
  have hpara : ∀ x y : E, ‖x - y‖ ^ 2 ≤ 2 * (rad x - r) + 2 * (rad y - r) := by
    intro x y
    let m : E := (2 : ℂ)⁻¹ • (x + y)
    have hrad_m : rad m ≤ (rad x + rad y) / 2 - ‖x - y‖ ^ 2 / 4 := by
      refine ciSup_le fun g => ?_
      have hpl := parallelogram_law_with_norm ℂ (c g - x) (c g - y)
      have hadd : (c g - x) + (c g - y) = (2 : ℂ) • (c g - m) := by
        simp only [m, smul_sub, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul,
          two_smul]
        abel
      have hsub : (c g - x) - (c g - y) = -(x - y) := by abel
      rw [hadd, hsub, norm_smul, norm_neg] at hpl
      have h2n : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
      rw [h2n, mul_pow] at hpl
      have hx := hrad_ge x g
      have hy := hrad_ge y g
      linarith
    have hrm := hr_le m
    linarith
  have hex_seq : ∀ k : ℕ, ∃ x : E, rad x < r + ((k : ℝ) + 1)⁻¹ := by
    intro k
    by_contra hno
    push Not at hno
    have hle : r + ((k : ℝ) + 1)⁻¹ ≤ r := le_ciInf hno
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    linarith
  choose seq hseq using hex_seq
  have hCauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
    refine ⟨N, fun k hk j hj => ?_⟩
    rw [dist_eq_norm]
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ hN_pos (by exact_mod_cast Nat.add_le_add_right hk 1)
    have h2 : ((j : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ hN_pos (by exact_mod_cast Nat.add_le_add_right hj 1)
    have hsq : ‖seq k - seq j‖ ^ 2 < 4 * ((N : ℝ) + 1)⁻¹ := by
      have hp := hpara (seq k) (seq j)
      have hsk := hseq k
      have hsj := hseq j
      linarith
    have hlt_eps : 4 * ((N : ℝ) + 1)⁻¹ < ε ^ 2 := by
      have hN1 : 4 / ε ^ 2 < (N : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hN1
      rw [mul_inv_lt_iff₀ hN_pos]
      linarith
    have hsq2 : ‖seq k - seq j‖ ^ 2 < ε ^ 2 := hsq.trans hlt_eps
    nlinarith [norm_nonneg (seq k - seq j)]
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hrad_x₀ : rad x₀ ≤ r := by
    refine ciSup_le fun g => ?_
    have ht_lhs : Tendsto (fun k => ‖c g - seq k‖ ^ 2) atTop (𝓝 (‖c g - x₀‖ ^ 2)) :=
      (((continuous_const.sub continuous_id).norm.pow 2).continuousAt.tendsto).comp hx₀
    have ht_rhs : Tendsto (fun k : ℕ => r + ((k : ℝ) + 1)⁻¹) atTop (𝓝 r) := by
      have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k => one_div ((k : ℝ) + 1)
      simpa using tendsto_const_nhds.add h0
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall fun k => ?_)
    exact (hrad_ge (seq k) g).trans (hseq k).le
  refine ⟨-x₀, fun g => ?_⟩
  let y : E := ρ g x₀ + c g
  have hrad_y : rad y ≤ r := by
    refine ciSup_le fun h => ?_
    have hcg : c h = c g + ρ g (c (g⁻¹ * h)) := by
      have h1 := hc g (g⁻¹ * h)
      rwa [mul_inv_cancel_left] at h1
    have hdiff : c h - y = ρ g (c (g⁻¹ * h) - x₀) := by
      rw [hcg, map_sub]
      simp only [y]
      abel
    rw [hdiff, (ρ g).norm_map]
    exact (hrad_ge x₀ (g⁻¹ * h)).trans hrad_x₀
  have hxy0 : ‖x₀ - y‖ ^ 2 ≤ 0 := by
    have hp := hpara x₀ y
    linarith
  have hxy : x₀ = y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hxy0 (sq_nonneg _))))
  rw [map_neg]
  have hy_eq : ρ g x₀ + c g = x₀ := hxy.symm
  calc c g = x₀ - ρ g x₀ := eq_sub_of_add_eq' hy_eq
    _ = -ρ g x₀ - -x₀ := by abel

/- Natural action of SL(d, ℤ) on Multiplicative (Fin d → ℤ) by matrix-vector multiplication. -/
lemma exists_sl_action (d : ℕ) :
    ∃ a : Matrix.SpecialLinearGroup (Fin d) ℤ →* MulAut (Multiplicative (Fin d → ℤ)),
      ∀ g x, Multiplicative.toAdd (a g x) =
        (g : Matrix (Fin d) (Fin d) ℤ).mulVec (Multiplicative.toAdd x) := by
  have hmul : ∀ (g h : Matrix.SpecialLinearGroup (Fin d) ℤ) (v : Fin d → ℤ),
      ((g * h : Matrix.SpecialLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).mulVec v =
        (g : Matrix (Fin d) (Fin d) ℤ).mulVec ((h : Matrix (Fin d) (Fin d) ℤ).mulVec v) := by
    intro g h v
    exact (Matrix.mulVec_mulVec v (g : Matrix (Fin d) (Fin d) ℤ) (h : Matrix (Fin d) (Fin d) ℤ)).symm
  have hone : ∀ v : Fin d → ℤ,
      ((1 : Matrix.SpecialLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).mulVec v = v :=
    fun v => Matrix.one_mulVec v
  refine ⟨{
    toFun := fun g =>
      { toFun := fun x => Multiplicative.ofAdd ((g : Matrix (Fin d) (Fin d) ℤ).mulVec (Multiplicative.toAdd x))
        invFun := fun x => Multiplicative.ofAdd (((g⁻¹ : Matrix.SpecialLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).mulVec (Multiplicative.toAdd x))
        left_inv := fun x => by
          change Multiplicative.ofAdd (((g⁻¹ : Matrix.SpecialLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).mulVec
            ((g : Matrix (Fin d) (Fin d) ℤ).mulVec (Multiplicative.toAdd x))) = x
          rw [← hmul g⁻¹ g, inv_mul_cancel, hone]
          rfl
        right_inv := fun x => by
          change Multiplicative.ofAdd ((g : Matrix (Fin d) (Fin d) ℤ).mulVec
            (((g⁻¹ : Matrix.SpecialLinearGroup (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).mulVec (Multiplicative.toAdd x))) = x
          rw [← hmul g g⁻¹, mul_inv_cancel, hone]
          rfl
        map_mul' := fun x y => by
          change Multiplicative.ofAdd ((g : Matrix (Fin d) (Fin d) ℤ).mulVec
            (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
          rw [Matrix.mulVec_add, ofAdd_add] }
    map_one' := by
      ext x i
      exact congrFun (hone (Multiplicative.toAdd x)) i
    map_mul' := fun g h => by
      ext x i
      exact congrFun (hmul g h (Multiplicative.toAdd x)) i }, fun _ _ => rfl⟩

/- Transvection powers in SL(3, ℤ). -/
lemma transvection_zpow_eq {i j : Fin 3} (hij : i ≠ j) (k : ℤ)
    (E Ek : Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (hE : (E : Matrix (Fin 3) (Fin 3) ℤ) = Matrix.transvection i j 1)
    (hEk : (Ek : Matrix (Fin 3) (Fin 3) ℤ) = Matrix.transvection i j k) :
    E ^ k = Ek := by
  have hinv_mat : ((E⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.transvection i j (-1) := by
    let Eneg : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
      ⟨Matrix.transvection i j (-1), Matrix.det_transvection_of_ne i j hij (-1)⟩
    have hEq : E⁻¹ = Eneg := by
      apply inv_eq_of_mul_eq_one_right
      ext a b
      change ((E : Matrix (Fin 3) (Fin 3) ℤ) * (Eneg : Matrix (Fin 3) (Fin 3) ℤ)) a b =
        (1 : Matrix (Fin 3) (Fin 3) ℤ) a b
      rw [hE]
      change (Matrix.transvection i j (1 : ℤ) * Matrix.transvection i j (-1 : ℤ)) a b = _
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    rw [hEq]
  have hpow : ∀ m : ℤ,
      ((E ^ m : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
        Matrix.transvection i j m := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      rw [zpow_zero, Matrix.transvection_zero]
      rfl
    | succ n ih =>
      rw [zpow_add_one]
      change ((E ^ (n : ℤ) : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
          (E : Matrix (Fin 3) (Fin 3) ℤ) = _
      rw [ih, hE, Matrix.transvection_mul_transvection_same i j hij]
    | pred n ih =>
      rw [zpow_sub_one]
      change ((E ^ (-(n : ℤ)) : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
          ((E⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = _
      rw [ih, hinv_mat, Matrix.transvection_mul_transvection_same i j hij, sub_eq_add_neg]
  ext a b
  exact congrFun (congrFun ((hpow k).trans hEk.symm) a) b

/- Finite generation of ℤ³ ⋊ SL(3, ℤ) from elementary generation of SL(3, ℤ). -/
lemma fg_of_elem_gen
    (a₃ : Matrix.SpecialLinearGroup (Fin 3) ℤ →* MulAut (Multiplicative (Fin 3 → ℤ)))
    (hH1 : H1) :
    Group.FG (Multiplicative (Fin 3 → ℤ) ⋊[a₃] Matrix.SpecialLinearGroup (Fin 3) ℤ) := by
  classical
  let B := Multiplicative (Fin 3 → ℤ) ⋊[a₃] Matrix.SpecialLinearGroup (Fin 3) ℤ
  let mkSL3 (A : Matrix (Fin 3) (Fin 3) ℤ) (h : A.det = 1) : Matrix.SpecialLinearGroup (Fin 3) ℤ := ⟨A, h⟩
  let S₁ : Finset B := Finset.univ.image fun i : Fin 3 =>
    SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
  let pairs : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p => p.1 ≠ p.2
  let S₂ : Finset B := pairs.attach.image fun p =>
    SemidirectProduct.inr (mkSL3 (Matrix.transvection p.1.1 p.1.2 1)
      (Matrix.det_transvection_of_ne p.1.1 p.1.2
        ((Finset.mem_filter.mp (show p.1 ∈ Finset.univ.filter (fun q : Fin 3 × Fin 3 => q.1 ≠ q.2) from p.2)).2) 1))
  refine ⟨⟨S₁ ∪ S₂, ?_⟩⟩
  rw [eq_top_iff]
  intro g _
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  have hleft : SemidirectProduct.inl g.left ∈ Subgroup.closure (↑(S₁ ∪ S₂) : Set B) := by
    let v : Fin 3 → ℤ := Multiplicative.toAdd g.left
    have hv_eq : g.left = Multiplicative.ofAdd (Pi.single (0 : Fin 3) (v 0)) *
        Multiplicative.ofAdd (Pi.single (1 : Fin 3) (v 1)) *
        Multiplicative.ofAdd (Pi.single (2 : Fin 3) (v 2)) := by
      apply Multiplicative.toAdd.injective
      change v = Pi.single (0 : Fin 3) (v 0) + Pi.single (1 : Fin 3) (v 1) + Pi.single (2 : Fin 3) (v 2)
      ext i
      fin_cases i <;> simp
    have hsingle : ∀ (i : Fin 3) (k : ℤ),
        SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i k)) ∈
          Subgroup.closure (↑(S₁ ∪ S₂) : Set B) := by
      intro i k
      have hpow : (SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) : B) ^ k =
          SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i k)) := by
        rw [← map_zpow]
        congr 1
        apply Multiplicative.toAdd.injective
        change k • (Pi.single i (1 : ℤ) : Fin 3 → ℤ) = (Pi.single i k : Fin 3 → ℤ)
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      rw [← hpow]
      refine Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) k
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hv_eq, map_mul, map_mul]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hsingle 0 (v 0)) (hsingle 1 (v 1))) (hsingle 2 (v 2))
  have hright : SemidirectProduct.inr g.right ∈ Subgroup.closure (↑(S₁ ∪ S₂) : Set B) := by
    obtain ⟨_, hgen⟩ := hH1
    obtain ⟨l, _, hne, hprod⟩ := hgen g.right
    have hl_mem : ∀ (l' : List (Fin 3 × Fin 3 × ℤ)), (∀ e ∈ l', e.1 ≠ e.2.1) →
        ∀ (M : Matrix.SpecialLinearGroup (Fin 3) ℤ),
          (M : Matrix (Fin 3) (Fin 3) ℤ) =
            (l'.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod →
          SemidirectProduct.inr M ∈ Subgroup.closure (↑(S₁ ∪ S₂) : Set B) := by
      intro l'
      induction l' with
      | nil =>
        intro _ M hM
        have hM1 : M = 1 := by
          ext a b
          simpa using congrFun (congrFun hM a) b
        rw [hM1, map_one]
        exact Subgroup.one_mem _
      | cons e t ih =>
        intro hne' M hM
        have he_ne : e.1 ≠ e.2.1 := hne' e (by simp)
        have ht_ne : ∀ x ∈ t, x.1 ≠ x.2.1 := fun x hx => hne' x (by simp [hx])
        let E : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
          mkSL3 (Matrix.transvection e.1 e.2.1 e.2.2) (Matrix.det_transvection_of_ne e.1 e.2.1 he_ne e.2.2)
        let E1 : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
          mkSL3 (Matrix.transvection e.1 e.2.1 1) (Matrix.det_transvection_of_ne e.1 e.2.1 he_ne 1)
        let T : Matrix.SpecialLinearGroup (Fin 3) ℤ := E⁻¹ * M
        have hT_eq : (T : Matrix (Fin 3) (Fin 3) ℤ) =
            (t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod := by
          have hEinv : ((E⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
              (E : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
            change ((E⁻¹ * E : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = 1
            rw [inv_mul_cancel]; rfl
          calc (T : Matrix (Fin 3) (Fin 3) ℤ)
              = ((E⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
                  (M : Matrix (Fin 3) (Fin 3) ℤ) := rfl
            _ = ((E⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
                  ((E : Matrix (Fin 3) (Fin 3) ℤ) *
                    (t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod) := by
                rw [hM, List.map_cons, List.prod_cons]
            _ = (t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod := by
                rw [← Matrix.mul_assoc, hEinv, Matrix.one_mul]
        have hM_eq : M = E * T := by simp [T]
        rw [hM_eq, map_mul]
        have hE_mem : SemidirectProduct.inr E ∈ Subgroup.closure (↑(S₁ ∪ S₂) : Set B) := by
          have hEz : E = E1 ^ e.2.2 := (transvection_zpow_eq he_ne e.2.2 E1 E rfl rfl).symm
          rw [hEz, map_zpow]
          refine Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) e.2.2
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
          right
          refine Finset.mem_image.mpr ⟨⟨(e.1, e.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_ne⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        exact Subgroup.mul_mem _ hE_mem (ih ht_ne T hT_eq)
    exact hl_mem l hne g.right hprod
  exact Subgroup.mul_mem _ hleft hright

/- Lattice block embeddings of ℤ² ⋊ SL(2, ℤ) into ℤ³ ⋊ SL(3, ℤ) on coordinates {0,1} and {1,2}. -/
lemma exists_lattice_embeddings
    (a₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* MulAut (Multiplicative (Fin 2 → ℤ)))
    (ha₂ : ∀ g x, Multiplicative.toAdd (a₂ g x) =
      (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd x))
    (a₃ : Matrix.SpecialLinearGroup (Fin 3) ℤ →* MulAut (Multiplicative (Fin 3 → ℤ)))
    (ha₃ : ∀ g x, Multiplicative.toAdd (a₃ g x) =
      (g : Matrix (Fin 3) (Fin 3) ℤ).mulVec (Multiplicative.toAdd x)) :
    (∃ f₁ : (Multiplicative (Fin 2 → ℤ) ⋊[a₂] Matrix.SpecialLinearGroup (Fin 2) ℤ) →*
        (Multiplicative (Fin 3 → ℤ) ⋊[a₃] Matrix.SpecialLinearGroup (Fin 3) ℤ),
      ∀ x : Fin 2 → ℤ,
        f₁ (SemidirectProduct.inl (Multiplicative.ofAdd x)) =
          SemidirectProduct.inl (Multiplicative.ofAdd ![x 0, x 1, 0])) ∧
    (∃ f₂ : (Multiplicative (Fin 2 → ℤ) ⋊[a₂] Matrix.SpecialLinearGroup (Fin 2) ℤ) →*
        (Multiplicative (Fin 3 → ℤ) ⋊[a₃] Matrix.SpecialLinearGroup (Fin 3) ℤ),
      ∀ x : Fin 2 → ℤ,
        f₂ (SemidirectProduct.inl (Multiplicative.ofAdd x)) =
          SemidirectProduct.inl (Multiplicative.ofAdd ![0, x 0, x 1])) := by
  have hdet1 : ∀ a b c d : ℤ, a * d - b * c = 1 →
      Matrix.det (![![a, b, 0], ![c, d, 0], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
    intro a b c d h
    have hM := Matrix.det_fin_three (Matrix.of ![![a, b, 0], ![c, d, 0], ![0, 0, 1]])
    simp at hM
    exact hM.trans h
  have hdet2 : ∀ a b c d : ℤ, a * d - b * c = 1 →
      Matrix.det (![![1, 0, 0], ![0, a, b], ![0, c, d]] : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
    intro a b c d h
    have hM := Matrix.det_fin_three (Matrix.of ![![1, 0, 0], ![0, a, b], ![0, c, d]])
    simp at hM
    exact hM.trans h
  have hmv1 : ∀ (a b c d u v : ℤ) (i : Fin 3),
      Matrix.mulVec (![![a, b, 0], ![c, d, 0], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℤ) ![u, v, 0] i =
        ![a * u + b * v, c * u + d * v, 0] i := by
    intro a b c d u v i
    unfold Matrix.mulVec dotProduct
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp
  have hmv2 : ∀ (a b c d u v : ℤ) (i : Fin 3),
      Matrix.mulVec (![![1, 0, 0], ![0, a, b], ![0, c, d]] : Matrix (Fin 3) (Fin 3) ℤ) ![0, u, v] i =
        ![0, a * u + b * v, c * u + d * v] i := by
    intro a b c d u v i
    unfold Matrix.mulVec dotProduct
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp
  constructor
  · let embM₁ : Matrix.SpecialLinearGroup (Fin 2) ℤ → Matrix.SpecialLinearGroup (Fin 3) ℤ :=
      fun A =>
        let f : Fin 2 → Fin 2 → ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ)
        ⟨![![f 0 0, f 0 1, 0], ![f 1 0, f 1 1, 0], ![0, 0, 1]],
          hdet1 (f 0 0) (f 0 1) (f 1 0) (f 1 1) (by
            have hA := Matrix.SpecialLinearGroup.det_coe A
            rw [Matrix.det_fin_two] at hA
            exact hA)⟩
    refine ⟨{
      toFun := fun p =>
        ⟨Multiplicative.ofAdd ![Multiplicative.toAdd p.left 0, Multiplicative.toAdd p.left 1, 0],
         embM₁ p.right⟩
      map_one' := by
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          ext i; fin_cases i <;> rfl
        · ext a b; fin_cases a <;> fin_cases b <;> rfl
      map_mul' := fun p q => by
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          change ![Multiplicative.toAdd (p * q).left 0, Multiplicative.toAdd (p * q).left 1, 0] =
            ![Multiplicative.toAdd p.left 0, Multiplicative.toAdd p.left 1, 0] +
            Multiplicative.toAdd (a₃ (embM₁ p.right)
              (Multiplicative.ofAdd ![Multiplicative.toAdd q.left 0, Multiplicative.toAdd q.left 1, 0]))
          rw [SemidirectProduct.mul_left, toAdd_mul, ha₂, ha₃]
          let fp : Fin 2 → Fin 2 → ℤ := (p.right : Matrix (Fin 2) (Fin 2) ℤ)
          have hv : ∀ j : Fin 2, ((p.right : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd q.left)) j =
              fp j 0 * Multiplicative.toAdd q.left 0 +
              fp j 1 * Multiplicative.toAdd q.left 1 :=
            fun j => by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ext i
          change ![Multiplicative.toAdd p.left 0 + ((p.right : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd q.left)) 0,
                   Multiplicative.toAdd p.left 1 + ((p.right : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd q.left)) 1, 0] i =
            ![Multiplicative.toAdd p.left 0, Multiplicative.toAdd p.left 1, 0] i +
            Matrix.mulVec (![![fp 0 0, fp 0 1, 0], ![fp 1 0, fp 1 1, 0], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℤ)
              ![Multiplicative.toAdd q.left 0, Multiplicative.toAdd q.left 1, 0] i
          rw [hmv1]
          fin_cases i
          · change Multiplicative.toAdd p.left 0 + _ = _; rw [hv 0]; simp
          · change Multiplicative.toAdd p.left 1 + _ = _; rw [hv 1]; simp
          · simp
        · ext a b
          change (embM₁ (p.right * q.right) : Matrix (Fin 3) (Fin 3) ℤ) a b =
            ((embM₁ p.right : Matrix (Fin 3) (Fin 3) ℤ) * (embM₁ q.right : Matrix (Fin 3) (Fin 3) ℤ)) a b
          have hmul2 : ∀ i j : Fin 2,
              ((p.right : Matrix (Fin 2) (Fin 2) ℤ) * (q.right : Matrix (Fin 2) (Fin 2) ℤ)) i j =
                (p.right : Matrix (Fin 2) (Fin 2) ℤ) i 0 * (q.right : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
                (p.right : Matrix (Fin 2) (Fin 2) ℤ) i 1 * (q.right : Matrix (Fin 2) (Fin 2) ℤ) 1 j :=
            fun i j => by rw [Matrix.mul_apply, Fin.sum_univ_two]
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          dsimp only [embM₁]
          fin_cases a <;> fin_cases b <;> simp <;> (try rw [hmul2]) <;> ring }, ?_⟩
    intro x
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      ext i; fin_cases i <;> rfl
    · ext a b; fin_cases a <;> fin_cases b <;> rfl
  · let embM₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ → Matrix.SpecialLinearGroup (Fin 3) ℤ :=
      fun A =>
        let f : Fin 2 → Fin 2 → ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ)
        ⟨![![1, 0, 0], ![0, f 0 0, f 0 1], ![0, f 1 0, f 1 1]],
          hdet2 (f 0 0) (f 0 1) (f 1 0) (f 1 1) (by
            have hA := Matrix.SpecialLinearGroup.det_coe A
            rw [Matrix.det_fin_two] at hA
            exact hA)⟩
    refine ⟨{
      toFun := fun p =>
        ⟨Multiplicative.ofAdd ![0, Multiplicative.toAdd p.left 0, Multiplicative.toAdd p.left 1],
         embM₂ p.right⟩
      map_one' := by
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          ext i; fin_cases i <;> rfl
        · ext a b; fin_cases a <;> fin_cases b <;> rfl
      map_mul' := fun p q => by
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          change ![0, Multiplicative.toAdd (p * q).left 0, Multiplicative.toAdd (p * q).left 1] =
            ![0, Multiplicative.toAdd p.left 0, Multiplicative.toAdd p.left 1] +
            Multiplicative.toAdd (a₃ (embM₂ p.right)
              (Multiplicative.ofAdd ![0, Multiplicative.toAdd q.left 0, Multiplicative.toAdd q.left 1]))
          rw [SemidirectProduct.mul_left, toAdd_mul, ha₂, ha₃]
          let fp : Fin 2 → Fin 2 → ℤ := (p.right : Matrix (Fin 2) (Fin 2) ℤ)
          have hv : ∀ j : Fin 2, ((p.right : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd q.left)) j =
              fp j 0 * Multiplicative.toAdd q.left 0 +
              fp j 1 * Multiplicative.toAdd q.left 1 :=
            fun j => by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ext i
          change ![0, Multiplicative.toAdd p.left 0 + ((p.right : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd q.left)) 0,
                   Multiplicative.toAdd p.left 1 + ((p.right : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd q.left)) 1] i =
            ![0, Multiplicative.toAdd p.left 0, Multiplicative.toAdd p.left 1] i +
            Matrix.mulVec (![![1, 0, 0], ![0, fp 0 0, fp 0 1], ![0, fp 1 0, fp 1 1]] : Matrix (Fin 3) (Fin 3) ℤ)
              ![0, Multiplicative.toAdd q.left 0, Multiplicative.toAdd q.left 1] i
          rw [hmv2]
          fin_cases i
          · simp
          · change Multiplicative.toAdd p.left 0 + _ = _; rw [hv 0]; simp
          · change Multiplicative.toAdd p.left 1 + _ = _; rw [hv 1]; simp
        · ext a b
          change (embM₂ (p.right * q.right) : Matrix (Fin 3) (Fin 3) ℤ) a b =
            ((embM₂ p.right : Matrix (Fin 3) (Fin 3) ℤ) * (embM₂ q.right : Matrix (Fin 3) (Fin 3) ℤ)) a b
          have hmul2 : ∀ i j : Fin 2,
              ((p.right : Matrix (Fin 2) (Fin 2) ℤ) * (q.right : Matrix (Fin 2) (Fin 2) ℤ)) i j =
                (p.right : Matrix (Fin 2) (Fin 2) ℤ) i 0 * (q.right : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
                (p.right : Matrix (Fin 2) (Fin 2) ℤ) i 1 * (q.right : Matrix (Fin 2) (Fin 2) ℤ) 1 j :=
            fun i j => by rw [Matrix.mul_apply, Fin.sum_univ_two]
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          dsimp only [embM₂]
          fin_cases a <;> fin_cases b <;> simp <;> (try rw [hmul2]) <;> ring }, ?_⟩
    intro x
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      ext i; fin_cases i <;> rfl
    · ext a b; fin_cases a <;> fin_cases b <;> rfl

/- Upper-left SL(2, ℤ) + right-column ℤ² embedding into SL(3, ℤ), hitting transvections (0,2) and (1,2). -/
lemma exists_col_embedding
    (a₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* MulAut (Multiplicative (Fin 2 → ℤ)))
    (ha₂ : ∀ g x, Multiplicative.toAdd (a₂ g x) =
      (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd x)) :
    ∃ φ : (Multiplicative (Fin 2 → ℤ) ⋊[a₂] Matrix.SpecialLinearGroup (Fin 2) ℤ) →*
        Matrix.SpecialLinearGroup (Fin 3) ℤ,
      (∀ k : ℤ, (φ (SemidirectProduct.inl (Multiplicative.ofAdd ![k, 0])) : Matrix (Fin 3) (Fin 3) ℤ) =
        Matrix.transvection 0 2 k) ∧
      (∀ k : ℤ, (φ (SemidirectProduct.inl (Multiplicative.ofAdd ![0, k])) : Matrix (Fin 3) (Fin 3) ℤ) =
        Matrix.transvection 1 2 k) := by
  have hdet3 : ∀ a b c d x y : ℤ, a * d - b * c = 1 →
      Matrix.det (![![a, b, x], ![c, d, y], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
    intro a b c d x y h
    have hM := Matrix.det_fin_three (Matrix.of ![![a, b, x], ![c, d, y], ![0, 0, 1]])
    simp at hM
    exact hM.trans h
  let toMat : (Multiplicative (Fin 2 → ℤ) ⋊[a₂] Matrix.SpecialLinearGroup (Fin 2) ℤ) →
      Matrix.SpecialLinearGroup (Fin 3) ℤ := fun p =>
    let f : Fin 2 → Fin 2 → ℤ := (p.right : Matrix (Fin 2) (Fin 2) ℤ)
    ⟨![![f 0 0, f 0 1, Multiplicative.toAdd p.left 0],
       ![f 1 0, f 1 1, Multiplicative.toAdd p.left 1],
       ![0, 0, 1]],
      hdet3 (f 0 0) (f 0 1) (f 1 0) (f 1 1)
        (Multiplicative.toAdd p.left 0) (Multiplicative.toAdd p.left 1) (by
          have hA := Matrix.SpecialLinearGroup.det_coe p.right
          rw [Matrix.det_fin_two] at hA
          exact hA)⟩
  refine ⟨{
    toFun := toMat
    map_one' := by
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    map_mul' := fun p q => by
      ext a b
      change (toMat (p * q) : Matrix (Fin 3) (Fin 3) ℤ) a b =
        ((toMat p : Matrix (Fin 3) (Fin 3) ℤ) * (toMat q : Matrix (Fin 3) (Fin 3) ℤ)) a b
      have hmul2 : ∀ i j : Fin 2,
          ((p.right : Matrix (Fin 2) (Fin 2) ℤ) * (q.right : Matrix (Fin 2) (Fin 2) ℤ)) i j =
            (p.right : Matrix (Fin 2) (Fin 2) ℤ) i 0 * (q.right : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
            (p.right : Matrix (Fin 2) (Fin 2) ℤ) i 1 * (q.right : Matrix (Fin 2) (Fin 2) ℤ) 1 j :=
        fun i j => by rw [Matrix.mul_apply, Fin.sum_univ_two]
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      dsimp only [toMat]
      fin_cases a <;> fin_cases b <;> simp <;>
        (try (rw [ha₂]; simp)) <;> (try rw [hmul2]) <;> ring }, ?_, ?_⟩
  · intro k
    ext a b
    change (toMat (SemidirectProduct.inl (Multiplicative.ofAdd ![k, 0])) : Matrix (Fin 3) (Fin 3) ℤ) a b =
      Matrix.transvection 0 2 k a b
    rw [Matrix.transvection]
    dsimp only [toMat]
    fin_cases a <;> fin_cases b <;> simp
  · intro k
    ext a b
    change (toMat (SemidirectProduct.inl (Multiplicative.ofAdd ![0, k])) : Matrix (Fin 3) (Fin 3) ℤ) a b =
      Matrix.transvection 1 2 k a b
    rw [Matrix.transvection]
    dsimp only [toMat]
    fin_cases a <;> fin_cases b <;> simp

/- Cyclic conjugation of transvections (0,2) and (1,2) hits all six elementary root subgroups. -/
lemma exists_cyclic_shift_sl3 :
    ∃ P : Matrix.SpecialLinearGroup (Fin 3) ℤ,
      (∀ (E : Matrix.SpecialLinearGroup (Fin 3) ℤ) (k : ℤ),
        (E : Matrix (Fin 3) (Fin 3) ℤ) = Matrix.transvection 0 2 k →
        ((P * E * P⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
          Matrix.transvection 1 0 k) ∧
      (∀ (E : Matrix.SpecialLinearGroup (Fin 3) ℤ) (k : ℤ),
        (E : Matrix (Fin 3) (Fin 3) ℤ) = Matrix.transvection 1 2 k →
        ((P * E * P⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
          Matrix.transvection 2 0 k) ∧
      (∀ (E : Matrix.SpecialLinearGroup (Fin 3) ℤ) (k : ℤ),
        (E : Matrix (Fin 3) (Fin 3) ℤ) = Matrix.transvection 0 2 k →
        ((P⁻¹ * E * P : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
          Matrix.transvection 2 1 k) ∧
      (∀ (E : Matrix.SpecialLinearGroup (Fin 3) ℤ) (k : ℤ),
        (E : Matrix (Fin 3) (Fin 3) ℤ) = Matrix.transvection 1 2 k →
        ((P⁻¹ * E * P : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
          Matrix.transvection 0 1 k) := by
  let Pm : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  let Qm : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  have hPdet : Pm.det = 1 := by decide
  have hQdet : Qm.det = 1 := by decide
  have hPQ : Pm * Qm = 1 := by ext a b; fin_cases a <;> fin_cases b <;> decide
  have hQP : Qm * Pm = 1 := by ext a b; fin_cases a <;> fin_cases b <;> decide
  let P : Matrix.SpecialLinearGroup (Fin 3) ℤ := ⟨Pm, hPdet⟩
  let Q : Matrix.SpecialLinearGroup (Fin 3) ℤ := ⟨Qm, hQdet⟩
  have hPinv : P⁻¹ = Q := by
    apply inv_eq_of_mul_eq_one_right
    ext a b
    exact congrFun (congrFun hPQ a) b
  have hsingle_conj : ∀ (A B : Matrix (Fin 3) (Fin 3) ℤ) (i j a b : Fin 3) (k : ℤ),
      (A * Matrix.single i j k * B) a b = A a i * B j b * k := by
    intro A B i j a b k
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · split_ifs with h
        · ring
        · exact absurd ⟨rfl, rfl⟩ h
      · intro y _ hyi
        split_ifs with h
        · rcases h with ⟨rfl, _⟩; exact absurd rfl hyi
        · ring
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro x _ hxj
      rw [Finset.sum_eq_zero]
      · ring
      · intro y _
        split_ifs with h
        · rcases h with ⟨_, rfl⟩; exact absurd rfl hxj
        · ring
    · intro h; exact absurd (Finset.mem_univ j) h
  have hconj : ∀ (A B : Matrix (Fin 3) (Fin 3) ℤ) (i j i' j' : Fin 3) (k : ℤ),
      A * B = 1 →
      (∀ a b : Fin 3, A a i * B j b = if i' = a ∧ j' = b then 1 else 0) →
      A * Matrix.transvection i j k * B = Matrix.transvection i' j' k := by
    intro A B i j i' j' k hAB hentry
    rw [Matrix.transvection, Matrix.transvection, mul_add, mul_one, add_mul, hAB]
    congr 1
    ext a b
    rw [hsingle_conj, hentry a b, Matrix.single_apply]
    split_ifs <;> ring
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro E k hE; rw [hPinv]
    change Pm * (E : Matrix (Fin 3) (Fin 3) ℤ) * Qm = _
    rw [hE]; exact hconj Pm Qm 0 2 1 0 k hPQ (fun a b => by fin_cases a <;> fin_cases b <;> decide)
  · intro E k hE; rw [hPinv]
    change Pm * (E : Matrix (Fin 3) (Fin 3) ℤ) * Qm = _
    rw [hE]; exact hconj Pm Qm 1 2 2 0 k hPQ (fun a b => by fin_cases a <;> fin_cases b <;> decide)
  · intro E k hE; rw [hPinv]
    change Qm * (E : Matrix (Fin 3) (Fin 3) ℤ) * Pm = _
    rw [hE]; exact hconj Qm Pm 0 2 2 1 k hQP (fun a b => by fin_cases a <;> fin_cases b <;> decide)
  · intro E k hE; rw [hPinv]
    change Qm * (E : Matrix (Fin 3) (Fin 3) ℤ) * Pm = _
    rw [hE]; exact hconj Qm Pm 1 2 0 1 k hQP (fun a b => by fin_cases a <;> fin_cases b <;> decide)

theorem main : H1 → H2 → ContractingGroup.H1 := by
  intro hH1 hH2
  obtain ⟨a₂, ha₂⟩ := exists_sl_action 2
  obtain ⟨a₃, ha₃⟩ := exists_sl_action 3
  have hcount : Countable (Matrix.SpecialLinearGroup (Fin 3) ℤ) := by
    have : Countable (Matrix (Fin 3) (Fin 3) ℤ) := by
      change Countable (Fin 3 → Fin 3 → ℤ)
      infer_instance
    change Countable { A : Matrix (Fin 3) (Fin 3) ℤ // A.det = 1 }
    exact Subtype.countable
  refine ⟨Matrix.SpecialLinearGroup (Fin 3) ℤ, inferInstance, hcount, a₃, fg_of_elem_gen a₃ hH1, ?_⟩
  intro E _ _ _ ρ c hc
  obtain ⟨f₁, hf₁⟩ := (exists_lattice_embeddings a₂ ha₂ a₃ ha₃).1
  obtain ⟨f₂, hf₂⟩ := (exists_lattice_embeddings a₂ ha₂ a₃ ha₃).2
  obtain ⟨M₁, hM₁⟩ := hH2 a₂ ha₂ E (ρ.comp f₁) (c ∘ f₁)
    (fun g h => by simp only [Function.comp_apply, map_mul, MonoidHom.comp_apply]; exact hc (f₁ g) (f₁ h))
  obtain ⟨M₂, hM₂⟩ := hH2 a₂ ha₂ E (ρ.comp f₂) (c ∘ f₂)
    (fun g h => by simp only [Function.comp_apply, map_mul, MonoidHom.comp_apply]; exact hc (f₂ g) (f₂ h))
  have hlat_bdd : ∀ x : Multiplicative (Fin 3 → ℤ), ‖c (SemidirectProduct.inl x)‖ ≤ M₁ + M₂ := by
    intro x
    let v : Fin 3 → ℤ := Multiplicative.toAdd x
    have hx_split : x = Multiplicative.ofAdd ![v 0, v 1, 0] * Multiplicative.ofAdd ![0, 0, v 2] := by
      apply Multiplicative.toAdd.injective
      change v = ![v 0, v 1, 0] + ![0, 0, v 2]
      ext i; fin_cases i <;> simp
    rw [hx_split, map_mul, hc]
    have hb1 : ‖c (SemidirectProduct.inl (Multiplicative.ofAdd ![v 0, v 1, 0]))‖ ≤ M₁ := by
      have h := hM₁ (Multiplicative.ofAdd ![v 0, v 1])
      simpa only [Function.comp_apply, hf₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] using h
    have hb2 : ‖c (SemidirectProduct.inl (Multiplicative.ofAdd ![0, 0, v 2]))‖ ≤ M₂ := by
      have h := hM₂ (Multiplicative.ofAdd ![0, v 2])
      simpa only [Function.comp_apply, hf₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] using h
    calc ‖c (SemidirectProduct.inl (Multiplicative.ofAdd ![v 0, v 1, 0])) +
            ρ (SemidirectProduct.inl (Multiplicative.ofAdd ![v 0, v 1, 0]))
              (c (SemidirectProduct.inl (Multiplicative.ofAdd ![0, 0, v 2])))‖
        ≤ ‖c (SemidirectProduct.inl (Multiplicative.ofAdd ![v 0, v 1, 0]))‖ +
            ‖ρ (SemidirectProduct.inl (Multiplicative.ofAdd ![v 0, v 1, 0]))
              (c (SemidirectProduct.inl (Multiplicative.ofAdd ![0, 0, v 2])))‖ := norm_add_le _ _
      _ = ‖c (SemidirectProduct.inl (Multiplicative.ofAdd ![v 0, v 1, 0]))‖ +
            ‖c (SemidirectProduct.inl (Multiplicative.ofAdd ![0, 0, v 2]))‖ := by rw [(ρ _).norm_map]
      _ ≤ M₁ + M₂ := add_le_add hb1 hb2
  obtain ⟨φ, hφ02, hφ12⟩ := exists_col_embedding a₂ ha₂
  obtain ⟨P, hP02, hP12, hPi02, hPi12⟩ := exists_cyclic_shift_sl3
  let ψ₀ := SemidirectProduct.inr (N := Multiplicative (Fin 3 → ℤ)) (φ := a₃) |>.comp φ
  let ψ₁ := SemidirectProduct.inr (N := Multiplicative (Fin 3 → ℤ)) (φ := a₃) |>.comp
    ((MulAut.conj P).toMonoidHom.comp φ)
  let ψ₂ := SemidirectProduct.inr (N := Multiplicative (Fin 3 → ℤ)) (φ := a₃) |>.comp
    ((MulAut.conj P⁻¹).toMonoidHom.comp φ)
  obtain ⟨Ma, hMa⟩ := hH2 a₂ ha₂ E (ρ.comp ψ₀) (c ∘ ψ₀)
    (fun g h => by simp only [Function.comp_apply, map_mul, MonoidHom.comp_apply]; exact hc (ψ₀ g) (ψ₀ h))
  obtain ⟨Mb, hMb⟩ := hH2 a₂ ha₂ E (ρ.comp ψ₁) (c ∘ ψ₁)
    (fun g h => by simp only [Function.comp_apply, map_mul, MonoidHom.comp_apply]; exact hc (ψ₁ g) (ψ₁ h))
  obtain ⟨Mc, hMc⟩ := hH2 a₂ ha₂ E (ρ.comp ψ₂) (c ∘ ψ₂)
    (fun g h => by simp only [Function.comp_apply, map_mul, MonoidHom.comp_apply]; exact hc (ψ₂ g) (ψ₂ h))
  let Me : ℝ := max (max (max Ma Mb) Mc) 0
  have hMe0 : 0 ≤ Me := le_max_right _ _
  have helem_bdd : ∀ (i j : Fin 3) (_ : i ≠ j) (k : ℤ) (T : Matrix.SpecialLinearGroup (Fin 3) ℤ),
      (T : Matrix (Fin 3) (Fin 3) ℤ) = Matrix.transvection i j k →
      ‖c (SemidirectProduct.inr T)‖ ≤ Me := by
    intro i j hij k T hT
    have hMa_le : Ma ≤ Me := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have hMb_le : Mb ≤ Me := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have hMc_le : Mc ≤ Me := le_trans (le_max_right _ _) (le_max_left _ _)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have hEq : ψ₂ (SemidirectProduct.inl (Multiplicative.ofAdd ![0, k])) = SemidirectProduct.inr T := by
        show SemidirectProduct.inr ((MulAut.conj P⁻¹) (φ (SemidirectProduct.inl (Multiplicative.ofAdd ![0, k])))) =
          SemidirectProduct.inr T
        congr 1
        rw [MulAut.conj_apply, inv_inv]
        ext a b
        exact congrFun (congrFun ((hPi12 _ k (hφ12 k)).trans hT.symm) a) b
      rw [← hEq]; exact (hMc (Multiplicative.ofAdd ![0, k])).trans hMc_le
    · have hEq : ψ₀ (SemidirectProduct.inl (Multiplicative.ofAdd ![k, 0])) = SemidirectProduct.inr T := by
        show SemidirectProduct.inr (φ (SemidirectProduct.inl (Multiplicative.ofAdd ![k, 0]))) =
          SemidirectProduct.inr T
        congr 1
        ext a b
        exact congrFun (congrFun ((hφ02 k).trans hT.symm) a) b
      rw [← hEq]; exact (hMa (Multiplicative.ofAdd ![k, 0])).trans hMa_le
    · have hEq : ψ₁ (SemidirectProduct.inl (Multiplicative.ofAdd ![k, 0])) = SemidirectProduct.inr T := by
        show SemidirectProduct.inr ((MulAut.conj P) (φ (SemidirectProduct.inl (Multiplicative.ofAdd ![k, 0])))) =
          SemidirectProduct.inr T
        congr 1
        rw [MulAut.conj_apply]
        ext a b
        exact congrFun (congrFun ((hP02 _ k (hφ02 k)).trans hT.symm) a) b
      rw [← hEq]; exact (hMb (Multiplicative.ofAdd ![k, 0])).trans hMb_le
    · exact absurd rfl hij
    · have hEq : ψ₀ (SemidirectProduct.inl (Multiplicative.ofAdd ![0, k])) = SemidirectProduct.inr T := by
        show SemidirectProduct.inr (φ (SemidirectProduct.inl (Multiplicative.ofAdd ![0, k]))) =
          SemidirectProduct.inr T
        congr 1
        ext a b
        exact congrFun (congrFun ((hφ12 k).trans hT.symm) a) b
      rw [← hEq]; exact (hMa (Multiplicative.ofAdd ![0, k])).trans hMa_le
    · have hEq : ψ₁ (SemidirectProduct.inl (Multiplicative.ofAdd ![0, k])) = SemidirectProduct.inr T := by
        show SemidirectProduct.inr ((MulAut.conj P) (φ (SemidirectProduct.inl (Multiplicative.ofAdd ![0, k])))) =
          SemidirectProduct.inr T
        congr 1
        rw [MulAut.conj_apply]
        ext a b
        exact congrFun (congrFun ((hP12 _ k (hφ12 k)).trans hT.symm) a) b
      rw [← hEq]; exact (hMb (Multiplicative.ofAdd ![0, k])).trans hMb_le
    · have hEq : ψ₂ (SemidirectProduct.inl (Multiplicative.ofAdd ![k, 0])) = SemidirectProduct.inr T := by
        show SemidirectProduct.inr ((MulAut.conj P⁻¹) (φ (SemidirectProduct.inl (Multiplicative.ofAdd ![k, 0])))) =
          SemidirectProduct.inr T
        congr 1
        rw [MulAut.conj_apply, inv_inv]
        ext a b
        exact congrFun (congrFun ((hPi02 _ k (hφ02 k)).trans hT.symm) a) b
      rw [← hEq]; exact (hMc (Multiplicative.ofAdd ![k, 0])).trans hMc_le
    · exact absurd rfl hij
  obtain ⟨N, hN_gen⟩ := hH1
  have hc1 : c 1 = 0 := by
    have h1 := hc 1 1
    rw [mul_one, map_one] at h1
    change c 1 = c 1 + c 1 at h1
    have := sub_eq_zero.mpr h1.symm
    simpa using this
  have hlist_bdd : ∀ (l : List (Fin 3 × Fin 3 × ℤ)), (∀ e ∈ l, e.1 ≠ e.2.1) →
      ∀ (A : Matrix.SpecialLinearGroup (Fin 3) ℤ),
        (A : Matrix (Fin 3) (Fin 3) ℤ) =
          (l.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod →
        ‖c (SemidirectProduct.inr A)‖ ≤ (l.length : ℝ) * Me := by
    intro l
    induction l with
    | nil =>
      intro _ A hA
      have hA1 : A = 1 := by
        ext a b
        simpa using congrFun (congrFun hA a) b
      rw [hA1, map_one, hc1, norm_zero]
      simp
    | cons e t ih =>
      intro hne A hA
      have he_ne : e.1 ≠ e.2.1 := hne e (by simp)
      have ht_ne : ∀ x ∈ t, x.1 ≠ x.2.1 := fun x hx => hne x (by simp [hx])
      let E : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
        ⟨Matrix.transvection e.1 e.2.1 e.2.2, Matrix.det_transvection_of_ne e.1 e.2.1 he_ne e.2.2⟩
      let T : Matrix.SpecialLinearGroup (Fin 3) ℤ := E⁻¹ * A
      have hT_eq : (T : Matrix (Fin 3) (Fin 3) ℤ) =
          (t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod := by
        have hEinv : ((E⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
            (E : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
          change ((E⁻¹ * E : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = 1
          rw [inv_mul_cancel]; rfl
        calc (T : Matrix (Fin 3) (Fin 3) ℤ)
            = ((E⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
                (A : Matrix (Fin 3) (Fin 3) ℤ) := rfl
          _ = ((E⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
                ((E : Matrix (Fin 3) (Fin 3) ℤ) *
                  (t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod) := by
              rw [hA, List.map_cons, List.prod_cons]
          _ = (t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod := by
              rw [← Matrix.mul_assoc, hEinv, Matrix.one_mul]
      have hA_eq : A = E * T := by simp [T]
      rw [hA_eq, map_mul, hc, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hEb : ‖c (SemidirectProduct.inr E)‖ ≤ Me := helem_bdd e.1 e.2.1 he_ne e.2.2 E rfl
      have hTb : ‖c (SemidirectProduct.inr T)‖ ≤ (t.length : ℝ) * Me := ih ht_ne T hT_eq
      calc ‖c (SemidirectProduct.inr E) + ρ (SemidirectProduct.inr E) (c (SemidirectProduct.inr T))‖
          ≤ ‖c (SemidirectProduct.inr E)‖ +
              ‖ρ (SemidirectProduct.inr E) (c (SemidirectProduct.inr T))‖ := norm_add_le _ _
        _ = ‖c (SemidirectProduct.inr E)‖ + ‖c (SemidirectProduct.inr T)‖ := by rw [(ρ _).norm_map]
        _ ≤ Me + (t.length : ℝ) * Me := add_le_add hEb hTb
        _ = ((t.length : ℝ) + 1) * Me := by ring
  have hsl_bdd : ∀ A : Matrix.SpecialLinearGroup (Fin 3) ℤ,
      ‖c (SemidirectProduct.inr A)‖ ≤ (N : ℝ) * Me := by
    intro A
    obtain ⟨l, hlen, hne, hprod⟩ := hN_gen A
    exact (hlist_bdd l hne A hprod).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hMe0)
  have hfull_bdd : ∀ g : Multiplicative (Fin 3 → ℤ) ⋊[a₃] Matrix.SpecialLinearGroup (Fin 3) ℤ,
      ‖c g‖ ≤ (M₁ + M₂) + (N : ℝ) * Me := by
    intro g
    rw [← SemidirectProduct.inl_left_mul_inr_right g, hc]
    calc ‖c (SemidirectProduct.inl g.left) +
            ρ (SemidirectProduct.inl g.left) (c (SemidirectProduct.inr g.right))‖
        ≤ ‖c (SemidirectProduct.inl g.left)‖ +
            ‖ρ (SemidirectProduct.inl g.left) (c (SemidirectProduct.inr g.right))‖ := norm_add_le _ _
      _ = ‖c (SemidirectProduct.inl g.left)‖ + ‖c (SemidirectProduct.inr g.right)‖ := by rw [(ρ _).norm_map]
      _ ≤ (M₁ + M₂) + (N : ℝ) * Me := add_le_add (hlat_bdd g.left) (hsl_bdd g.right)
  exact chebyshev_center_of_bdd_cocycle ρ c hc ((M₁ + M₂) + (N : ℝ) * Me) hfull_bdd

end IntegralAffineFixedPoint

section Child1

/-
Proof of `Green100.green_100.variants.operator_norm.R1.H1.R1.H1.R1.H1` (Carter-Keller 1983):
bounded generation of `SL(3, ℤ)` by elementary transvections.

Following Carter-Keller-Paige and Witte Morris (2007), we pass to the ultrapower ring
`R = Filter.Germ (hyperfilter ℕ : Filter ℕ) ℤ`:
1. Elementary matrix algebra (`E3 S`), Euclidean generation `E3 ℤ = ⊤`, and a 25-element
   gap-sequence reduction showing that a surjection `Fin 8 × Fin 3 → SL(3, R) ⧸ E3 R`
   implies bounded elementary generation of `SL(3, ℤ)`.
2. Stable range `SR2` in `ℤ` lifted to `R`, giving `SL(3, S) = E3 S · ι(SL(2, S)) · E3 S`
   and normality `E3 S ◁ SL(3, S)` via Steinberg commutators.
3. The Mennicke symbol `men a b` in `C = SL(3, R) ⧸ E3 R`: MS1a, MS1b, MS2a (via an
   explicit 4-transvection 3x3 matrix identity), unit rule, symmetry, MS2b, abelianness,
   inverse rule, and the centralizer square lemma.
4. Two-prime Dirichlet arithmetic in `ℤ` combined with nonnegative Cayley-Hamilton powers
   in `SL(2, ℤ)` lifted to `R` to prove `∀ x : C, x ^ 24 = 1`.
5. Dirichlet's theorem on primes in arithmetic progression and cyclicity of `(ZMod h)ˣ`
   for `p ∈ {2, 3}` lifted to `R`, yielding `Fin 8 × Fin 3 ↠ C` and the contradiction.
-/

-- Step Green100.green_100.variants.operator_norm.R1.H1.R1.H1.R1.H1
-- Credit: @nnkostov

namespace CarterKellerSL3

open Filter Matrix

section ElementaryMatrices

variable {S : Type*} [CommRing S]

/- Typed 3x3 transvection matrix so Fin 3 indices never default to ℕ. -/
abbrev tvM (i j : Fin 3) (c : S) : Matrix (Fin 3) (Fin 3) S :=
  Matrix.transvection i j c

/- Elementary transvection as an element of `SL(3, S)`. -/
def tv (i j : Fin 3) (h : i ≠ j) (c : S) : SpecialLinearGroup (Fin 3) S :=
  ⟨tvM i j c, Matrix.det_transvection_of_ne i j h c⟩

@[simp]
lemma tv_coe (i j : Fin 3) (h : i ≠ j) (c : S) :
    ((tv i j h c : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) = tvM i j c := rfl

lemma tv_zero (i j : Fin 3) (h : i ≠ j) : tv i j h (0 : S) = 1 := by
  ext a b
  simp [tv, tvM]

lemma tv_mul (i j : Fin 3) (h : i ≠ j) (a b : S) :
    tv i j h a * tv i j h b = tv i j h (a + b) := by
  apply Subtype.ext
  change tvM i j a * tvM i j b = tvM i j (a + b)
  exact Matrix.transvection_mul_transvection_same i j h a b

lemma tv_inv (i j : Fin 3) (h : i ≠ j) (c : S) :
    (tv i j h c)⁻¹ = tv i j h (-c) := by
  apply inv_eq_of_mul_eq_one_right
  rw [tv_mul, add_neg_cancel, tv_zero]

/- The elementary subgroup `E_3(S) ≤ SL(3, S)` generated by transvections. -/
def E3 (S : Type*) [CommRing S] : Subgroup (SpecialLinearGroup (Fin 3) S) :=
  Subgroup.closure { g | ∃ (i j : Fin 3) (h : i ≠ j) (c : S), g = tv i j h c }

lemma tv_mem_E3 (i j : Fin 3) (h : i ≠ j) (c : S) : tv i j h c ∈ E3 S :=
  Subgroup.subset_closure ⟨i, j, h, c, rfl⟩

lemma list_prod_transvection_mem_E3 (l : List (Fin 3 × Fin 3 × S))
    (hne : ∀ e ∈ l, e.1 ≠ e.2.1) (g : SpecialLinearGroup (Fin 3) S)
    (hg : (g : Matrix (Fin 3) (Fin 3) S) =
      (l.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod) :
    g ∈ E3 S := by
  induction l generalizing g with
  | nil =>
    have hg1 : g = 1 := by
      apply Subtype.ext
      simpa using hg
    rw [hg1]
    exact Subgroup.one_mem _
  | cons e t ih =>
    have he : e.1 ≠ e.2.1 := hne e (by simp)
    have ht : ∀ x ∈ t, x.1 ≠ x.2.1 := fun x hx => hne x (by simp [hx])
    let T : SpecialLinearGroup (Fin 3) S := (tv e.1 e.2.1 he e.2.2)⁻¹ * g
    have hT : (T : Matrix (Fin 3) (Fin 3) S) =
        (t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod := by
      have hinv : ((tv e.1 e.2.1 he e.2.2)⁻¹ : SpecialLinearGroup (Fin 3) S).1 *
          (tv e.1 e.2.1 he e.2.2).1 = 1 := by
        change (((tv e.1 e.2.1 he e.2.2)⁻¹ * tv e.1 e.2.1 he e.2.2 :
          SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) = 1
        rw [inv_mul_cancel]
        rfl
      calc (T : Matrix (Fin 3) (Fin 3) S)
          = ((tv e.1 e.2.1 he e.2.2)⁻¹ : SpecialLinearGroup (Fin 3) S).1 *
              (g : Matrix (Fin 3) (Fin 3) S) := rfl
        _ = ((tv e.1 e.2.1 he e.2.2)⁻¹ : SpecialLinearGroup (Fin 3) S).1 *
              ((tv e.1 e.2.1 he e.2.2).1 *
                (t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod) := by
              rw [hg, List.map_cons, List.prod_cons, tv_coe]
        _ = (t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod := by
              rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
    have hg_eq : g = tv e.1 e.2.1 he e.2.2 * T := by simp [T]
    rw [hg_eq]
    exact Subgroup.mul_mem _ (tv_mem_E3 e.1 e.2.1 he e.2.2) (ih ht T hT)

lemma transvection_list_inv (l : List (Fin 3 × Fin 3 × S)) (hne : ∀ e ∈ l, e.1 ≠ e.2.1) :
    ((l.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod) *
      (((l.reverse.map fun e => (e.1, e.2.1, -e.2.2)).map
        fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod) = 1 := by
  induction l with
  | nil => simp
  | cons e t ih =>
    have he : e.1 ≠ e.2.1 := hne e (by simp)
    have ht : ∀ x ∈ t, x.1 ≠ x.2.1 := fun x hx => hne x (by simp [hx])
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one]
    calc Matrix.transvection e.1 e.2.1 e.2.2 *
          (t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod *
          (((t.reverse.map fun x => (x.1, x.2.1, -x.2.2)).map
            fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod *
            Matrix.transvection e.1 e.2.1 (-e.2.2))
        = Matrix.transvection e.1 e.2.1 e.2.2 *
            ((t.map fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod *
              ((t.reverse.map fun x => (x.1, x.2.1, -x.2.2)).map
                fun x => Matrix.transvection x.1 x.2.1 x.2.2).prod) *
            Matrix.transvection e.1 e.2.1 (-e.2.2) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.transvection e.1 e.2.1 e.2.2 * 1 * Matrix.transvection e.1 e.2.1 (-e.2.2) := by
          rw [ih ht]
      _ = Matrix.transvection e.1 e.2.1 e.2.2 * Matrix.transvection e.1 e.2.1 (-e.2.2) := by
          rw [Matrix.mul_one]
      _ = 1 := by
          rw [Matrix.transvection_mul_transvection_same e.1 e.2.1 he, add_neg_cancel,
            Matrix.transvection_zero]

lemma mem_E3_iff_list (g : SpecialLinearGroup (Fin 3) S) :
    g ∈ E3 S ↔ ∃ l : List (Fin 3 × Fin 3 × S),
      (∀ e ∈ l, e.1 ≠ e.2.1) ∧
      (g : Matrix (Fin 3) (Fin 3) S) =
        (l.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod := by
  constructor
  · intro hg
    refine Subgroup.closure_induction
      (p := fun (x : SpecialLinearGroup (Fin 3) S) _ => ∃ l : List (Fin 3 × Fin 3 × S),
        (∀ e ∈ l, e.1 ≠ e.2.1) ∧
        (x : Matrix (Fin 3) (Fin 3) S) =
          (l.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, j, hij, c, rfl⟩
      exact ⟨[(i, j, c)], by simp [hij], by simp [tv, tvM]⟩
    · exact ⟨[], by simp, by rfl⟩
    · rintro x y _ _ ⟨l₁, h₁, hx⟩ ⟨l₂, h₂, hy⟩
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with h | h
        · exact h₁ e h
        · exact h₂ e h
      · change (x : Matrix (Fin 3) (Fin 3) S) * (y : Matrix (Fin 3) (Fin 3) S) = _
        rw [hx, hy, List.map_append, List.prod_append]
    · rintro x _ ⟨l, hl, hx⟩
      let l' := l.reverse.map fun e => (e.1, e.2.1, -e.2.2)
      refine ⟨l', ?_, ?_⟩
      · intro e he
        rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
        exact hl e₀ (List.mem_reverse.mp he₀)
      · have hprod : (x : Matrix (Fin 3) (Fin 3) S) *
            (l'.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod = 1 := by
          rw [hx]
          exact transvection_list_inv l hl
        have hleft : ((x⁻¹ : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) *
            (x : Matrix (Fin 3) (Fin 3) S) = 1 := by
          change ((x⁻¹ * x : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) = 1
          rw [inv_mul_cancel]
          rfl
        calc ((x⁻¹ : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S)
            = ((x⁻¹ : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) * 1 :=
              (Matrix.mul_one _).symm
          _ = ((x⁻¹ : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) *
                ((x : Matrix (Fin 3) (Fin 3) S) *
                  (l'.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod) := by
              rw [hprod]
          _ = (((x⁻¹ : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) *
                (x : Matrix (Fin 3) (Fin 3) S)) *
                (l'.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod := by
              rw [Matrix.mul_assoc]
          _ = (l'.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod := by
              rw [hleft, Matrix.one_mul]
  · rintro ⟨l, hne, hg⟩
    exact list_prod_transvection_mem_E3 l hne g hg

/- Helper to build an element of `SL(2, S)` from four entries. -/
def mkSL2 (a b c d : S) (h : a * d - b * c = 1) : SpecialLinearGroup (Fin 2) S :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

@[simp] lemma mkSL2_00 (a b c d : S) (h : a * d - b * c = 1) :
    ((mkSL2 a b c d h : SpecialLinearGroup (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) 0 0 = a := rfl
@[simp] lemma mkSL2_01 (a b c d : S) (h : a * d - b * c = 1) :
    ((mkSL2 a b c d h : SpecialLinearGroup (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) 0 1 = b := rfl
@[simp] lemma mkSL2_10 (a b c d : S) (h : a * d - b * c = 1) :
    ((mkSL2 a b c d h : SpecialLinearGroup (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) 1 0 = c := rfl
@[simp] lemma mkSL2_11 (a b c d : S) (h : a * d - b * c = 1) :
    ((mkSL2 a b c d h : SpecialLinearGroup (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) 1 1 = d := rfl

lemma sl2_det_eq (M : SpecialLinearGroup (Fin 2) S) :
    (M : Matrix (Fin 2) (Fin 2) S) 0 0 * (M : Matrix (Fin 2) (Fin 2) S) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) S) 0 1 * (M : Matrix (Fin 2) (Fin 2) S) 1 0 = 1 := by
  have h := M.2
  rwa [Matrix.det_fin_two] at h

/- Upper-left block embedding `ι : SL(2, S) →* SL(3, S)`. -/
def iotaMat (M : Matrix (Fin 2) (Fin 2) S) : Matrix (Fin 3) (Fin 3) S :=
  !![M 0 0, M 0 1, 0;
     M 1 0, M 1 1, 0;
     0,     0,     1]

lemma det_iotaMat (M : Matrix (Fin 2) (Fin 2) S) : (iotaMat M).det = M.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [iotaMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

def iota : SpecialLinearGroup (Fin 2) S →* SpecialLinearGroup (Fin 3) S where
  toFun M := ⟨iotaMat M.1, by rw [det_iotaMat, M.2]⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' A B := by
    ext i j
    change iotaMat (A.1 * B.1) i j = (iotaMat A.1 * iotaMat B.1) i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [iotaMat, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma iota_val (M : SpecialLinearGroup (Fin 2) S) : (iota M).1 = iotaMat M.1 := rfl

lemma iota_tv01 (c : S) :
    iota (mkSL2 1 c 0 1 (by ring)) = tv 0 1 (by decide) c := by
  ext i j
  change iotaMat !![1, c; 0, 1] i j = tvM 0 1 c i j
  rw [tvM, Matrix.transvection]
  fin_cases i <;> fin_cases j <;> simp [iotaMat]

lemma iota_tv10 (c : S) :
    iota (mkSL2 1 0 c 1 (by ring)) = tv 1 0 (by decide) c := by
  ext i j
  change iotaMat !![1, 0; c, 1] i j = tvM 1 0 c i j
  rw [tvM, Matrix.transvection]
  fin_cases i <;> fin_cases j <;> simp [iotaMat]

/- Signed transposition `S01 = !![0, 1, 0; -1, 0, 0; 0, 0, 1] ∈ E3 S`. -/
def S01 : SpecialLinearGroup (Fin 3) S :=
  tv 0 1 (by decide) 1 * tv 1 0 (by decide) (-1) * tv 0 1 (by decide) 1

lemma S01_mem_E3 : (S01 : SpecialLinearGroup (Fin 3) S) ∈ E3 S :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ (tv_mem_E3 _ _ _ _) (tv_mem_E3 _ _ _ _)) (tv_mem_E3 _ _ _ _)

lemma S01_eq_iota :
    (S01 : SpecialLinearGroup (Fin 3) S) = iota (mkSL2 0 1 (-1) 0 (by ring)) := by
  ext i j
  change ((tvM 0 1 (1 : S) * tvM 1 0 (-1 : S)) * tvM 0 1 (1 : S)) i j = iotaMat !![0, 1; -1, 0] i j
  simp only [tvM, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [iotaMat]

/- Signed transposition `S12 = !![1, 0, 0; 0, 0, 1; 0, -1, 0] ∈ E3 S`. -/
def S12 : SpecialLinearGroup (Fin 3) S :=
  tv 1 2 (by decide) 1 * tv 2 1 (by decide) (-1) * tv 1 2 (by decide) 1

lemma S12_mem_E3 : (S12 : SpecialLinearGroup (Fin 3) S) ∈ E3 S :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ (tv_mem_E3 _ _ _ _) (tv_mem_E3 _ _ _ _)) (tv_mem_E3 _ _ _ _)

lemma S12_val :
    ((S12 : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) =
      !![1, 0, 0; 0, 0, 1; 0, -1, 0] := by
  ext i j
  change ((tvM 1 2 (1 : S) * tvM 2 1 (-1 : S)) * tvM 1 2 (1 : S)) i j = _
  simp only [tvM, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

lemma S12_inv_val :
    (((S12 : SpecialLinearGroup (Fin 3) S)⁻¹ : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) =
      !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by
  let Q : SpecialLinearGroup (Fin 3) S := ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], by
    rw [Matrix.det_fin_three]; simp⟩
  have h : (S12 : SpecialLinearGroup (Fin 3) S)⁻¹ = Q := by
    apply inv_eq_of_mul_eq_one_right
    ext i j
    change ((S12 : SpecialLinearGroup (Fin 3) S).1 * Q.1) i j = (1 : Matrix (Fin 3) (Fin 3) S) i j
    rw [S12_val]
    simp only [Q, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  rw [h]

/- Stable range condition `SR2` for a commutative ring `S`. -/
def HasSR2 (S : Type*) [CommRing S] : Prop :=
  ∀ a b c : S, (∃ u v w : S, u * a + v * b + w * c = 1) → b ≠ 0 →
    ∃ t : S, IsCoprime (a + t * c) b

lemma sr2_reduction (hSR2 : HasSR2 S) (A : SpecialLinearGroup (Fin 3) S) :
    ∃ L R : SpecialLinearGroup (Fin 3) S, L ∈ E3 S ∧ R ∈ E3 S ∧
      ∃ M : SpecialLinearGroup (Fin 2) S, A = L * iota M * R := by
  have hunim : ∃ u v w : S, u * A.1 0 2 + v * A.1 1 2 + w * A.1 2 2 = 1 := by
    have hmul : (A⁻¹ : SpecialLinearGroup (Fin 3) S).1 * A.1 = 1 := by
      change ((A⁻¹ * A : SpecialLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) = 1
      rw [inv_mul_cancel]; rfl
    have h22 := congrFun (congrFun hmul 2) 2
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h22
    exact ⟨(A⁻¹ : SpecialLinearGroup (Fin 3) S).1 2 0,
      (A⁻¹ : SpecialLinearGroup (Fin 3) S).1 2 1,
      (A⁻¹ : SpecialLinearGroup (Fin 3) S).1 2 2, by simpa using h22⟩
  have hstep1 : ∃ L₁ : SpecialLinearGroup (Fin 3) S, L₁ ∈ E3 S ∧
      IsCoprime ((L₁ * A : SpecialLinearGroup (Fin 3) S).1 0 2)
        ((L₁ * A : SpecialLinearGroup (Fin 3) S).1 1 2) := by
    by_cases hb : A.1 1 2 = 0
    · rcases hunim with ⟨u, v, w, huvw⟩
      rw [hb, mul_zero, add_zero] at huvw
      refine ⟨tv 1 2 (by decide) 1, tv_mem_E3 _ _ _ _, ⟨u, w, ?_⟩⟩
      have h0 : ((tv 1 2 (by decide) (1 : S) * A : SpecialLinearGroup (Fin 3) S).1) 0 2 = A.1 0 2 := by
        change (tvM 1 2 (1 : S) * A.1) 0 2 = A.1 0 2
        exact Matrix.transvection_mul_apply_of_ne (1 : Fin 3) 2 0 2 (by decide) 1 A.1
      have h1 : ((tv 1 2 (by decide) (1 : S) * A : SpecialLinearGroup (Fin 3) S).1) 1 2 = A.1 2 2 := by
        change (tvM 1 2 (1 : S) * A.1) 1 2 = A.1 2 2
        rw [tvM, Matrix.transvection_mul_apply_same, hb, zero_add, one_mul]
      rw [h0, h1]
      exact huvw
    · obtain ⟨t, ht⟩ := hSR2 (A.1 0 2) (A.1 1 2) (A.1 2 2) hunim hb
      refine ⟨tv 0 2 (by decide) t, tv_mem_E3 _ _ _ _, ?_⟩
      have h0 : ((tv 0 2 (by decide) t * A : SpecialLinearGroup (Fin 3) S).1) 0 2 =
          A.1 0 2 + t * A.1 2 2 := by
        change (tvM 0 2 t * A.1) 0 2 = _
        exact Matrix.transvection_mul_apply_same (0 : Fin 3) 2 2 t A.1
      have h1 : ((tv 0 2 (by decide) t * A : SpecialLinearGroup (Fin 3) S).1) 1 2 = A.1 1 2 := by
        change (tvM 0 2 t * A.1) 1 2 = _
        exact Matrix.transvection_mul_apply_of_ne (0 : Fin 3) 2 1 2 (by decide) t A.1
      rw [h0, h1]
      exact ht
  obtain ⟨L₁, hL₁, hcop⟩ := hstep1
  let A₁ : SpecialLinearGroup (Fin 3) S := L₁ * A
  obtain ⟨x, y, hxy⟩ := hcop
  let a' := A₁.1 0 2
  let b' := A₁.1 1 2
  let c' := A₁.1 2 2
  let L₂ : SpecialLinearGroup (Fin 3) S :=
    tv 2 0 (by decide) ((1 - c') * x) * tv 2 1 (by decide) ((1 - c') * y)
  have hL₂ : L₂ ∈ E3 S := Subgroup.mul_mem _ (tv_mem_E3 _ _ _ _) (tv_mem_E3 _ _ _ _)
  let A₂ : SpecialLinearGroup (Fin 3) S := L₂ * A₁
  have hA₂_val : A₂.1 = tvM 2 0 ((1 - c') * x) * (tvM 2 1 ((1 - c') * y) * A₁.1) := by
    change (tvM 2 0 ((1 - c') * x) * tvM 2 1 ((1 - c') * y)) * A₁.1 = _
    rw [Matrix.mul_assoc]
  have hA₂_02 : A₂.1 0 2 = a' := by
    rw [hA₂_val, tvM, tvM, Matrix.transvection_mul_apply_of_ne (2 : Fin 3) 0 0 2 (by decide),
      Matrix.transvection_mul_apply_of_ne (2 : Fin 3) 1 0 2 (by decide)]
  have hA₂_12 : A₂.1 1 2 = b' := by
    rw [hA₂_val, tvM, tvM, Matrix.transvection_mul_apply_of_ne (2 : Fin 3) 0 1 2 (by decide),
      Matrix.transvection_mul_apply_of_ne (2 : Fin 3) 1 1 2 (by decide)]
  have hA₂_22 : A₂.1 2 2 = 1 := by
    rw [hA₂_val, tvM, tvM, Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_same,
      Matrix.transvection_mul_apply_of_ne (2 : Fin 3) 1 0 2 (by decide)]
    have hxy' : x * a' + y * b' = 1 := hxy
    calc c' + (1 - c') * y * b' + (1 - c') * x * a'
        = c' + (1 - c') * (x * a' + y * b') := by ring
      _ = c' + (1 - c') * 1 := by rw [hxy']
      _ = 1 := by ring
  let L₃ : SpecialLinearGroup (Fin 3) S :=
    tv 0 2 (by decide) (-a') * tv 1 2 (by decide) (-b')
  have hL₃ : L₃ ∈ E3 S := Subgroup.mul_mem _ (tv_mem_E3 _ _ _ _) (tv_mem_E3 _ _ _ _)
  let A₃ : SpecialLinearGroup (Fin 3) S := L₃ * A₂
  have hA₃_val : A₃.1 = tvM 0 2 (-a') * (tvM 1 2 (-b') * A₂.1) := by
    change (tvM 0 2 (-a') * tvM 1 2 (-b')) * A₂.1 = _
    rw [Matrix.mul_assoc]
  have hA₃_02 : A₃.1 0 2 = 0 := by
    rw [hA₃_val, tvM, tvM, Matrix.transvection_mul_apply_same,
      Matrix.transvection_mul_apply_of_ne (1 : Fin 3) 2 0 2 (by decide),
      Matrix.transvection_mul_apply_of_ne (1 : Fin 3) 2 2 2 (by decide), hA₂_02, hA₂_22]
    ring
  have hA₃_12 : A₃.1 1 2 = 0 := by
    rw [hA₃_val, tvM, tvM, Matrix.transvection_mul_apply_of_ne (0 : Fin 3) 2 1 2 (by decide),
      Matrix.transvection_mul_apply_same, hA₂_12, hA₂_22]
    ring
  have hA₃_22 : A₃.1 2 2 = 1 := by
    rw [hA₃_val, tvM, tvM, Matrix.transvection_mul_apply_of_ne (0 : Fin 3) 2 2 2 (by decide),
      Matrix.transvection_mul_apply_of_ne (1 : Fin 3) 2 2 2 (by decide), hA₂_22]
  let r₀ := A₃.1 2 0
  let r₁ := A₃.1 2 1
  let R₄ : SpecialLinearGroup (Fin 3) S :=
    tv 2 0 (by decide) (-r₀) * tv 2 1 (by decide) (-r₁)
  have hR₄ : R₄ ∈ E3 S := Subgroup.mul_mem _ (tv_mem_E3 _ _ _ _) (tv_mem_E3 _ _ _ _)
  let A₄ : SpecialLinearGroup (Fin 3) S := A₃ * R₄
  have hA₄_val : A₄.1 = (A₃.1 * tvM 2 0 (-r₀)) * tvM 2 1 (-r₁) := by
    change A₃.1 * (tvM 2 0 (-r₀) * tvM 2 1 (-r₁)) = _
    rw [Matrix.mul_assoc]
  have hA₄_02 : A₄.1 0 2 = 0 := by
    rw [hA₄_val, tvM, tvM, Matrix.mul_transvection_apply_of_ne (2 : Fin 3) 1 0 2 (by decide),
      Matrix.mul_transvection_apply_of_ne (2 : Fin 3) 0 0 2 (by decide), hA₃_02]
  have hA₄_12 : A₄.1 1 2 = 0 := by
    rw [hA₄_val, tvM, tvM, Matrix.mul_transvection_apply_of_ne (2 : Fin 3) 1 1 2 (by decide),
      Matrix.mul_transvection_apply_of_ne (2 : Fin 3) 0 1 2 (by decide), hA₃_12]
  have hA₄_22 : A₄.1 2 2 = 1 := by
    rw [hA₄_val, tvM, tvM, Matrix.mul_transvection_apply_of_ne (2 : Fin 3) 1 2 2 (by decide),
      Matrix.mul_transvection_apply_of_ne (2 : Fin 3) 0 2 2 (by decide), hA₃_22]
  have hA₄_20 : A₄.1 2 0 = 0 := by
    rw [hA₄_val, tvM, tvM, Matrix.mul_transvection_apply_of_ne (2 : Fin 3) 1 2 0 (by decide),
      Matrix.mul_transvection_apply_same, hA₃_22]
    ring
  have hA₄_21 : A₄.1 2 1 = 0 := by
    rw [hA₄_val, tvM, tvM, Matrix.mul_transvection_apply_same,
      Matrix.mul_transvection_apply_of_ne (2 : Fin 3) 0 2 1 (by decide),
      Matrix.mul_transvection_apply_of_ne (2 : Fin 3) 0 2 2 (by decide), hA₃_22]
    ring
  have hdetM : A₄.1 0 0 * A₄.1 1 1 - A₄.1 0 1 * A₄.1 1 0 = 1 := by
    have hdet := A₄.2
    rw [Matrix.det_fin_three] at hdet
    rw [hA₄_02, hA₄_12, hA₄_22, hA₄_20, hA₄_21] at hdet
    linear_combination hdet
  let M : SpecialLinearGroup (Fin 2) S := mkSL2 (A₄.1 0 0) (A₄.1 0 1) (A₄.1 1 0) (A₄.1 1 1) hdetM
  have hA₄_eq : A₄ = iota M := by
    ext i j
    change A₄.1 i j = iotaMat M.1 i j
    fin_cases i <;> fin_cases j <;>
      simp [M, iotaMat, mkSL2, hA₄_02, hA₄_12, hA₄_22, hA₄_20, hA₄_21]
  refine ⟨(L₃ * L₂ * L₁)⁻¹, R₄⁻¹,
    Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hL₃ hL₂) hL₁),
    Subgroup.inv_mem _ hR₄, M, ?_⟩
  rw [← hA₄_eq]
  simp only [A₄, A₃, A₂, A₁]
  group

/- Steinberg commutator identities and conjugation of transvections by `iota M`. -/
lemma steinberg_01 (t : S) :
    tv 0 1 (by decide) t =
      tv 0 2 (by decide) t * tv 2 1 (by decide) 1 *
      tv 0 2 (by decide) (-t) * tv 2 1 (by decide) (-1) := by
  ext i j
  change tvM 0 1 t i j =
    (((tvM 0 2 t * tvM 2 1 (1 : S)) * tvM 0 2 (-t)) * tvM 2 1 (-1 : S)) i j
  simp only [tvM, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

lemma steinberg_10 (t : S) :
    tv 1 0 (by decide) t =
      tv 1 2 (by decide) t * tv 2 0 (by decide) 1 *
      tv 1 2 (by decide) (-t) * tv 2 0 (by decide) (-1) := by
  ext i j
  change tvM 1 0 t i j =
    (((tvM 1 2 t * tvM 2 0 (1 : S)) * tvM 1 2 (-t)) * tvM 2 0 (-1 : S)) i j
  simp only [tvM, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

lemma iota_inv_val (M : SpecialLinearGroup (Fin 2) S) :
    ((iota M)⁻¹ : SpecialLinearGroup (Fin 3) S).1 =
      !![M.1 1 1, -M.1 0 1, 0;
         -M.1 1 0, M.1 0 0, 0;
         0, 0, 1] := by
  have hdet := sl2_det_eq M
  let N : SpecialLinearGroup (Fin 2) S :=
    mkSL2 (M.1 1 1) (-M.1 0 1) (-M.1 1 0) (M.1 0 0) (by linear_combination hdet)
  have hinv : (iota M)⁻¹ = iota N := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul]
    have hMN : M * N = 1 := by
      ext i j
      change (M.1 * N.1) i j = (1 : Matrix (Fin 2) (Fin 2) S) i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [N, mkSL2]
      · linear_combination hdet
      · ring
      · ring
      · linear_combination hdet
    rw [hMN, map_one]
  rw [hinv]
  rfl

lemma conj_iota_tv_mem_E3 (M : SpecialLinearGroup (Fin 2) S)
    (i j : Fin 3) (hij : i ≠ j) (t : S) :
    iota M * tv i j hij t * (iota M)⁻¹ ∈ E3 S := by
  have h02 : ∀ u : S, iota M * tv 0 2 (by decide) u * (iota M)⁻¹ ∈ E3 S := by
    intro u
    have heq : iota M * tv 0 2 (by decide) u * (iota M)⁻¹ =
        tv 0 2 (by decide) (M.1 0 0 * u) * tv 1 2 (by decide) (M.1 1 0 * u) := by
      have hdet := sl2_det_eq M
      ext a b
      change (((iota M).1 * tvM 0 2 u) * ((iota M)⁻¹ : SpecialLinearGroup (Fin 3) S).1) a b =
        (tvM 0 2 (M.1 0 0 * u) * tvM 1 2 (M.1 1 0 * u)) a b
      rw [iota_val, iota_inv_val]
      simp only [iotaMat, tvM, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp <;> (first | ring1 | linear_combination hdet)
    rw [heq]
    exact Subgroup.mul_mem _ (tv_mem_E3 _ _ _ _) (tv_mem_E3 _ _ _ _)
  have h12 : ∀ u : S, iota M * tv 1 2 (by decide) u * (iota M)⁻¹ ∈ E3 S := by
    intro u
    have heq : iota M * tv 1 2 (by decide) u * (iota M)⁻¹ =
        tv 0 2 (by decide) (M.1 0 1 * u) * tv 1 2 (by decide) (M.1 1 1 * u) := by
      have hdet := sl2_det_eq M
      ext a b
      change (((iota M).1 * tvM 1 2 u) * ((iota M)⁻¹ : SpecialLinearGroup (Fin 3) S).1) a b =
        (tvM 0 2 (M.1 0 1 * u) * tvM 1 2 (M.1 1 1 * u)) a b
      rw [iota_val, iota_inv_val]
      simp only [iotaMat, tvM, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp <;> (first | ring1 | linear_combination hdet)
    rw [heq]
    exact Subgroup.mul_mem _ (tv_mem_E3 _ _ _ _) (tv_mem_E3 _ _ _ _)
  have h20 : ∀ u : S, iota M * tv 2 0 (by decide) u * (iota M)⁻¹ ∈ E3 S := by
    intro u
    have heq : iota M * tv 2 0 (by decide) u * (iota M)⁻¹ =
        tv 2 0 (by decide) (M.1 1 1 * u) * tv 2 1 (by decide) (-M.1 0 1 * u) := by
      have hdet := sl2_det_eq M
      ext a b
      change (((iota M).1 * tvM 2 0 u) * ((iota M)⁻¹ : SpecialLinearGroup (Fin 3) S).1) a b =
        (tvM 2 0 (M.1 1 1 * u) * tvM 2 1 (-M.1 0 1 * u)) a b
      rw [iota_val, iota_inv_val]
      simp only [iotaMat, tvM, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp <;> (first | ring1 | linear_combination hdet)
    rw [heq]
    exact Subgroup.mul_mem _ (tv_mem_E3 _ _ _ _) (tv_mem_E3 _ _ _ _)
  have h21 : ∀ u : S, iota M * tv 2 1 (by decide) u * (iota M)⁻¹ ∈ E3 S := by
    intro u
    have heq : iota M * tv 2 1 (by decide) u * (iota M)⁻¹ =
        tv 2 0 (by decide) (-M.1 1 0 * u) * tv 2 1 (by decide) (M.1 0 0 * u) := by
      have hdet := sl2_det_eq M
      ext a b
      change (((iota M).1 * tvM 2 1 u) * ((iota M)⁻¹ : SpecialLinearGroup (Fin 3) S).1) a b =
        (tvM 2 0 (-M.1 1 0 * u) * tvM 2 1 (M.1 0 0 * u)) a b
      rw [iota_val, iota_inv_val]
      simp only [iotaMat, tvM, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp <;> (first | ring1 | linear_combination hdet)
    rw [heq]
    exact Subgroup.mul_mem _ (tv_mem_E3 _ _ _ _) (tv_mem_E3 _ _ _ _)
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact absurd rfl hij
  · change iota M * tv 0 1 (by decide) t * (iota M)⁻¹ ∈ E3 S
    rw [steinberg_01]
    have hsplit : iota M * (tv 0 2 (by decide) t * tv 2 1 (by decide) 1 *
        tv 0 2 (by decide) (-t) * tv 2 1 (by decide) (-1)) * (iota M)⁻¹ =
        (iota M * tv 0 2 (by decide) t * (iota M)⁻¹) *
        (iota M * tv 2 1 (by decide) 1 * (iota M)⁻¹) *
        (iota M * tv 0 2 (by decide) (-t) * (iota M)⁻¹) *
        (iota M * tv 2 1 (by decide) (-1) * (iota M)⁻¹) := by group
    rw [hsplit]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (h02 t) (h21 1)) (h02 (-t))) (h21 (-1))
  · exact h02 t
  · change iota M * tv 1 0 (by decide) t * (iota M)⁻¹ ∈ E3 S
    rw [steinberg_10]
    have hsplit : iota M * (tv 1 2 (by decide) t * tv 2 0 (by decide) 1 *
        tv 1 2 (by decide) (-t) * tv 2 0 (by decide) (-1)) * (iota M)⁻¹ =
        (iota M * tv 1 2 (by decide) t * (iota M)⁻¹) *
        (iota M * tv 2 0 (by decide) 1 * (iota M)⁻¹) *
        (iota M * tv 1 2 (by decide) (-t) * (iota M)⁻¹) *
        (iota M * tv 2 0 (by decide) (-1) * (iota M)⁻¹) := by group
    rw [hsplit]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (h12 t) (h20 1)) (h12 (-t))) (h20 (-1))
  · exact absurd rfl hij
  · exact h12 t
  · exact h20 t
  · exact h21 t
  · exact absurd rfl hij

lemma E3_normal_of_SR2 (hSR2 : HasSR2 S) : (E3 S).Normal := by
  constructor
  intro e he g
  obtain ⟨L, R, hL, hR, M, rfl⟩ := sr2_reduction hSR2 g
  have hconj : (L * iota M * R) * e * (L * iota M * R)⁻¹ =
      L * (iota M * (R * e * R⁻¹) * (iota M)⁻¹) * L⁻¹ := by group
  rw [hconj]
  have hRe : R * e * R⁻¹ ∈ E3 S :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hR he) (Subgroup.inv_mem _ hR)
  have hM : iota M * (R * e * R⁻¹) * (iota M)⁻¹ ∈ E3 S := by
    refine Subgroup.closure_induction
      (p := fun x _ => iota M * x * (iota M)⁻¹ ∈ E3 S) ?_ ?_ ?_ ?_ hRe
    · rintro _ ⟨i, j, hij, c, rfl⟩
      exact conj_iota_tv_mem_E3 M i j hij c
    · simp only [mul_one, mul_inv_cancel]
      exact Subgroup.one_mem _
    · intro x y _ _ hx hy
      have hxy : iota M * (x * y) * (iota M)⁻¹ =
          (iota M * x * (iota M)⁻¹) * (iota M * y * (iota M)⁻¹) := by group
      rw [hxy]
      exact Subgroup.mul_mem _ hx hy
    · intro x _ hx
      have hxi : iota M * x⁻¹ * (iota M)⁻¹ = (iota M * x * (iota M)⁻¹)⁻¹ := by group
      rw [hxi]
      exact Subgroup.inv_mem _ hx
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hL hM) (Subgroup.inv_mem _ hL)

end ElementaryMatrices

section IntegerSR2AndGen

/- Stable range `SR2` in `ℤ` via the prime-factor trick. -/
lemma sr2_int : HasSR2 ℤ := by
  intro a b c ⟨u, v, w, huvw⟩ hb
  let S : Finset ℕ := b.natAbs.primeFactors.filter fun p => ¬ ((p : ℤ) ∣ a)
  let t : ℤ := ∏ p ∈ S, (p : ℤ)
  refine ⟨t, ?_⟩
  rw [Int.isCoprime_iff_nat_coprime]
  refine Nat.coprime_of_dvd' fun p hp hpa hpb => ?_
  exfalso
  have hpbZ : (p : ℤ) ∣ b := Int.natCast_dvd.mpr hpb
  have hpaZ : (p : ℤ) ∣ a + t * c := Int.natCast_dvd.mpr hpa
  have hp_mem_pf : p ∈ b.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpb, Int.natAbs_ne_zero.mpr hb⟩
  by_cases ha : (p : ℤ) ∣ a
  · have hp_not_dvd_t : ¬ ((p : ℤ) ∣ t) := by
      intro hdvd
      have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      obtain ⟨q, hqS, hpq⟩ := (hprimeZ.dvd_finsetProd_iff (fun r : ℕ => (r : ℤ))).mp hdvd
      have hq_mem : q ∈ b.natAbs.primeFactors := (Finset.mem_filter.mp hqS).1
      have hq_not_a : ¬ ((q : ℤ) ∣ a) := (Finset.mem_filter.mp hqS).2
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hpqN : p ∣ q := Int.natCast_dvd_natCast.mp hpq
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpqN
      exact hq_not_a (hpeq ▸ ha)
    have hptc : (p : ℤ) ∣ t * c := by
      have := dvd_sub hpaZ ha
      simpa using this
    have hpc : (p : ℤ) ∣ c := by
      have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hprimeZ.dvd_or_dvd hptc).resolve_left hp_not_dvd_t
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [← huvw]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hpbZ v))
        (dvd_mul_of_dvd_right hpc w)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
  · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem_pf, ha⟩
    have hpt : (p : ℤ) ∣ t := Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ)) hpS
    have hpa' : (p : ℤ) ∣ a := by
      have := dvd_sub hpaZ (dvd_mul_of_dvd_left hpt c)
      simpa using this
    exact ha hpa'

/- Every `SL(2, ℤ)` matrix embeds into `E3 ℤ` via Euclidean division. -/
lemma iota_sl2_int_mem_E3 (M : SpecialLinearGroup (Fin 2) ℤ) : iota M ∈ E3 ℤ := by
  suffices h : ∀ n : ℕ, ∀ A : SpecialLinearGroup (Fin 2) ℤ, (A.1 0 1).natAbs = n → iota A ∈ E3 ℤ by
    exact h (M.1 0 1).natAbs M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hA
    by_cases h01 : A.1 0 1 = 0
    · have hdet := sl2_det_eq A
      rw [h01, zero_mul, sub_zero] at hdet
      have h00_cases : A.1 0 0 = 1 ∨ A.1 0 0 = -1 := by
        have h1 : A.1 0 0 ∣ 1 := ⟨A.1 1 1, hdet.symm⟩
        exact Int.isUnit_iff.mp (isUnit_of_dvd_one h1)
      rcases h00_cases with h1 | hm1
      · have h11 : A.1 1 1 = 1 := by rw [h1, one_mul] at hdet; exact hdet
        have hAeq : A = mkSL2 1 0 (A.1 1 0) 1 (by ring) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [mkSL2, h1, h01, h11]
        rw [hAeq, iota_tv10]
        exact tv_mem_E3 _ _ _ _
      · have h11 : A.1 1 1 = -1 := by
          have : -(A.1 1 1) = 1 := by simpa [hm1] using hdet
          omega
        let negI : SpecialLinearGroup (Fin 2) ℤ := mkSL2 (-1) 0 0 (-1) (by ring)
        let J : SpecialLinearGroup (Fin 2) ℤ := mkSL2 (0 : ℤ) 1 (-1) 0 (by ring)
        have hnegI_mem : iota negI ∈ E3 ℤ := by
          have hsq : iota negI = S01 * S01 := by
            rw [S01_eq_iota, ← map_mul]
            congr 1
            ext i j
            change negI.1 i j = (J.1 * J.1) i j
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            fin_cases i <;> fin_cases j <;> simp [negI, J, mkSL2]
          rw [hsq]
          exact Subgroup.mul_mem _ S01_mem_E3 S01_mem_E3
        have hAeq : A = negI * mkSL2 1 0 (-A.1 1 0) 1 (by ring) := by
          ext i j
          change A.1 i j = (negI.1 * (mkSL2 (1 : ℤ) 0 (-A.1 1 0) 1 (by ring)).1) i j
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [negI, mkSL2, hm1, h01, h11]
        rw [hAeq, map_mul, iota_tv10]
        exact Subgroup.mul_mem _ hnegI_mem (tv_mem_E3 _ _ _ _)
    · let q : ℤ := A.1 0 0 / A.1 0 1
      let E₁ : SpecialLinearGroup (Fin 2) ℤ := mkSL2 (1 : ℤ) 0 (-q) 1 (by ring)
      let E₂ : SpecialLinearGroup (Fin 2) ℤ := mkSL2 (0 : ℤ) 1 (-1) 0 (by ring)
      let E : SpecialLinearGroup (Fin 2) ℤ := E₁ * E₂
      have hE_mem : iota E ∈ E3 ℤ := by
        rw [map_mul, iota_tv10, ← S01_eq_iota]
        exact Subgroup.mul_mem _ (tv_mem_E3 _ _ _ _) S01_mem_E3
      let A' : SpecialLinearGroup (Fin 2) ℤ := A * E
      have hA'_01 : A'.1 0 1 = A.1 0 0 % A.1 0 1 := by
        have hmul : A'.1 0 1 = A.1 0 0 - q * A.1 0 1 := by
          change (A.1 * (E₁.1 * E₂.1)) 0 1 = _
          simp [Matrix.mul_apply, Fin.sum_univ_two, E₁, E₂, mkSL2]
          ring
        rw [hmul]
        have hdiv := Int.mul_ediv_add_emod (A.1 0 0) (A.1 0 1)
        have hq : A.1 0 1 * q + A.1 0 0 % A.1 0 1 = A.1 0 0 := hdiv
        linarith
      have hlt : (A'.1 0 1).natAbs < n := by
        rw [hA'_01, ← hA]
        have hmod_nonneg : 0 ≤ A.1 0 0 % A.1 0 1 := Int.emod_nonneg (A.1 0 0) h01
        have hmod_lt : A.1 0 0 % A.1 0 1 < ((A.1 0 1).natAbs : ℤ) := Int.emod_lt (A.1 0 0) h01
        omega
      have hA'_mem : iota A' ∈ E3 ℤ := ih (A'.1 0 1).natAbs hlt A' rfl
      have hA_eq : iota A = iota A' * (iota E)⁻¹ := by
        simp [A', map_mul]
      rw [hA_eq]
      exact Subgroup.mul_mem _ hA'_mem (Subgroup.inv_mem _ hE_mem)

lemma E3_int_eq_top (A : SpecialLinearGroup (Fin 3) ℤ) : A ∈ E3 ℤ := by
  obtain ⟨L, R, hL, hR, M, rfl⟩ := sr2_reduction sr2_int A
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hL (iota_sl2_int_mem_E3 M)) hR

end IntegerSR2AndGen

noncomputable section UltrapowerRing

abbrev U : Ultrafilter ℕ := hyperfilter ℕ
abbrev R : Type := Filter.Germ (U : Filter ℕ) ℤ

lemma eventually_ge_U (N : ℕ) : ∀ᶠ n in (U : Filter ℕ), N ≤ n := by
  have hcof : {n : ℕ | N ≤ n} ∈ (cofinite : Filter ℕ) := by
    rw [mem_cofinite]
    have hsub : {n : ℕ | N ≤ n}ᶜ ⊆ {n : ℕ | n < N} := fun n hn => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn
      exact hn
    exact (Set.finite_lt_nat N).subset hsub
  exact Filter.hyperfilter_le_cofinite hcof

lemma germ_coe_eq {f g : ℕ → ℤ} : ((f : R) = (g : R)) ↔ ∀ᶠ n in (U : Filter ℕ), f n = g n :=
  Filter.Germ.coe_eq

lemma germ_zero : ((fun _ : ℕ => (0 : ℤ)) : R) = 0 := rfl
lemma germ_one : ((fun _ : ℕ => (1 : ℤ)) : R) = 1 := rfl
lemma germ_add (f g : ℕ → ℤ) : (f : R) + (g : R) = ((fun n => f n + g n) : R) := rfl
lemma germ_sub (f g : ℕ → ℤ) : (f : R) - (g : R) = ((fun n => f n - g n) : R) := rfl
lemma germ_mul (f g : ℕ → ℤ) : (f : R) * (g : R) = ((fun n => f n * g n) : R) := rfl
lemma germ_neg (f : ℕ → ℤ) : -(f : R) = ((fun n => -(f n)) : R) := rfl

lemma germ_pow (f : ℕ → ℤ) (k : ℕ) : (f : R) ^ k = ((fun n => (f n) ^ k) : R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih, germ_mul]
    congr 1
    funext n
    exact (pow_succ (f n) k).symm

lemma germ_ne_zero_iff {f : ℕ → ℤ} : ((f : R) ≠ 0) ↔ ∀ᶠ n in (U : Filter ℕ), f n ≠ 0 := by
  rw [ne_eq, ← germ_zero, germ_coe_eq, ← U.eventually_not]

lemma germ_isCoprime_iff {f g : ℕ → ℤ} :
    IsCoprime (f : R) (g : R) ↔ ∀ᶠ n in (U : Filter ℕ), IsCoprime (f n) (g n) := by
  constructor
  · rintro ⟨x, y, hxy⟩
    induction x using Filter.Germ.inductionOn with
    | h fx =>
      induction y using Filter.Germ.inductionOn with
      | h fy =>
        rw [germ_mul, germ_mul, germ_add, ← germ_one, germ_coe_eq] at hxy
        exact hxy.mono fun n hn => ⟨fx n, fy n, hn⟩
  · intro hev
    classical
    let fx : ℕ → ℤ := fun n => if h : IsCoprime (f n) (g n) then h.choose else 0
    let fy : ℕ → ℤ := fun n => if h : IsCoprime (f n) (g n) then h.choose_spec.choose else 0
    refine ⟨(fx : R), (fy : R), ?_⟩
    rw [germ_mul, germ_mul, germ_add, ← germ_one, germ_coe_eq]
    exact hev.mono fun n hn => by
      simp only [fx, fy, dif_pos hn]
      exact hn.choose_spec.choose_spec

lemma germ_dvd_iff {f g : ℕ → ℤ} :
    ((f : R) ∣ (g : R)) ↔ ∀ᶠ n in (U : Filter ℕ), f n ∣ g n := by
  constructor
  · rintro ⟨k, hk⟩
    induction k using Filter.Germ.inductionOn with
    | h fk =>
      rw [germ_mul, germ_coe_eq] at hk
      exact hk.mono fun n hn => ⟨fk n, hn⟩
  · intro hev
    classical
    let fk : ℕ → ℤ := fun n => if h : f n ∣ g n then h.choose else 0
    refine ⟨(fk : R), ?_⟩
    rw [germ_mul, germ_coe_eq]
    exact hev.mono fun n hn => by
      simp only [fk, dif_pos hn]
      exact hn.choose_spec

/- Lift `SR2` from `ℤ` to the ultrapower `R`. -/
lemma sr2_R : HasSR2 R := by
  intro a b c huvw hb
  induction a using Filter.Germ.inductionOn with
  | h fa =>
    induction b using Filter.Germ.inductionOn with
    | h fb =>
      induction c using Filter.Germ.inductionOn with
      | h fc =>
        rcases huvw with ⟨u, v, w, heq⟩
        induction u using Filter.Germ.inductionOn with
        | h fu =>
          induction v using Filter.Germ.inductionOn with
          | h fv =>
            induction w using Filter.Germ.inductionOn with
            | h fw =>
              have h1 : ∀ᶠ n in (U : Filter ℕ),
                  fu n * fa n + fv n * fb n + fw n * fc n = 1 := by
                simpa only [germ_mul, germ_add, ← germ_one, germ_coe_eq] using heq
              have h2 : ∀ᶠ n in (U : Filter ℕ), fb n ≠ 0 := germ_ne_zero_iff.mp hb
              classical
              let ft : ℕ → ℤ := fun n =>
                if h : (∃ u' v' w' : ℤ, u' * fa n + v' * fb n + w' * fc n = 1) ∧ fb n ≠ 0 then
                  (sr2_int (fa n) (fb n) (fc n) h.1 h.2).choose
                else 0
              refine ⟨(ft : R), ?_⟩
              rw [germ_mul, germ_add, germ_isCoprime_iff]
              exact (h1.and h2).mono fun n ⟨hn1, hn2⟩ => by
                have hcond : (∃ u' v' w' : ℤ, u' * fa n + v' * fb n + w' * fc n = 1) ∧ fb n ≠ 0 :=
                  ⟨⟨fu n, fv n, fw n, hn1⟩, hn2⟩
                simp only [ft, dif_pos hcond]
                exact (sr2_int (fa n) (fb n) (fc n) hcond.1 hcond.2).choose_spec

lemma sr1_R (a c b : R) (hac : IsCoprime a c) (hb : b ≠ 0) :
    ∃ t : R, IsCoprime (a + t * c) b := by
  rcases hac with ⟨u, w, huw⟩
  exact sr2_R a b c ⟨u, 0, w, by simpa using huw⟩ hb

instance E3_R_normal : (E3 R).Normal := E3_normal_of_SR2 sr2_R

/- Gap-sequence reduction from bounded elementary generation of `SL(3, ℤ)` to a surjection onto `C`. -/
def IsTransvProd (k : ℕ) (A : SpecialLinearGroup (Fin 3) ℤ) : Prop :=
  ∃ l : List (Fin 3 × Fin 3 × ℤ),
    l.length ≤ k ∧
    (∀ e ∈ l, e.1 ≠ e.2.1) ∧
    (A : Matrix (Fin 3) (Fin 3) ℤ) =
      (l.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod

lemma isTransvProd_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {A : SpecialLinearGroup (Fin 3) ℤ}
    (hA : IsTransvProd k₁ A) : IsTransvProd k₂ A := by
  rcases hA with ⟨l, hlen, hne, hprod⟩
  exact ⟨l, hlen.trans h, hne, hprod⟩

lemma isTransvProd_mul {k₁ k₂ : ℕ} {A B : SpecialLinearGroup (Fin 3) ℤ}
    (hA : IsTransvProd k₁ A) (hB : IsTransvProd k₂ B) :
    IsTransvProd (k₁ + k₂) (A * B) := by
  rcases hA with ⟨l₁, hlen₁, hne₁, hprod₁⟩
  rcases hB with ⟨l₂, hlen₂, hne₂, hprod₂⟩
  refine ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · rw [List.length_append]; omega
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact hne₁ e h
    · exact hne₂ e h
  · change (A : Matrix (Fin 3) (Fin 3) ℤ) * (B : Matrix (Fin 3) (Fin 3) ℤ) = _
    rw [hprod₁, hprod₂, List.map_append, List.prod_append]

lemma exists_gap_tuple (hunb : ∀ N : ℕ, ∃ A : SpecialLinearGroup (Fin 3) ℤ, ¬ IsTransvProd N A)
    (n : ℕ) : ∀ m : ℕ,
    ∃ (f : Fin m → SpecialLinearGroup (Fin 3) ℤ) (K : ℕ),
      (∀ i, IsTransvProd K (f i)) ∧
      (∀ i j : Fin m, i < j → ¬ IsTransvProd n ((f i)⁻¹ * f j)) := by
  intro m
  induction m with
  | zero =>
    exact ⟨Fin.elim0, 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨f, K, hK, hgap⟩ := ih
    obtain ⟨A, hA_not⟩ := hunb (K + n)
    obtain ⟨lA, hneA, hprodA⟩ := (mem_E3_iff_list A).mp (E3_int_eq_top A)
    have hA_tp : IsTransvProd lA.length A := ⟨lA, le_rfl, hneA, hprodA⟩
    refine ⟨Fin.snoc f A, max K lA.length, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]
        exact isTransvProd_mono (le_max_right K lA.length) hA_tp
      · intro j
        rw [Fin.snoc_castSucc]
        exact isTransvProd_mono (le_max_left K lA.length) (hK j)
    · intro i j hij
      refine Fin.lastCases ?_ ?_ j hij
      · intro hij_last
        have hi_lt : i.val < m := hij_last
        let i₀ : Fin m := ⟨i.val, hi_lt⟩
        have hi_eq : i = i₀.castSucc := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_last]
        intro hbad
        have hmul := isTransvProd_mul (hK i₀) hbad
        rw [mul_inv_cancel_left] at hmul
        exact hA_not hmul
      · intro j₀ hij'
        have hi_lt : i.val < m := lt_trans hij' j₀.isLt
        let i₀ : Fin m := ⟨i.val, hi_lt⟩
        have hi_eq : i = i₀.castSucc := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hgap i₀ j₀ hij'

/- Lift a sequence of `SL(3, ℤ)` matrices to `SL(3, R)`. -/
def sl3Lift (seq : ℕ → SpecialLinearGroup (Fin 3) ℤ) : SpecialLinearGroup (Fin 3) R :=
  ⟨Matrix.of fun i j => ((fun n => (seq n).1 i j) : R), by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, germ_mul, germ_add, germ_sub, ← germ_one, germ_coe_eq]
    exact Eventually.of_forall fun n => by
      have h := (seq n).2
      rw [Matrix.det_fin_three] at h
      exact h⟩

lemma sl3Lift_mul_inv (seq₁ seq₂ : ℕ → SpecialLinearGroup (Fin 3) ℤ) :
    (sl3Lift seq₁)⁻¹ * sl3Lift seq₂ = sl3Lift (fun n => (seq₁ n)⁻¹ * seq₂ n) := by
  have hmul : sl3Lift seq₁ * sl3Lift (fun n => (seq₁ n)⁻¹ * seq₂ n) = sl3Lift seq₂ := by
    ext i j
    change ((sl3Lift seq₁).1 * (sl3Lift (fun n => (seq₁ n)⁻¹ * seq₂ n)).1) i j = (sl3Lift seq₂).1 i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [sl3Lift, Matrix.of_apply, germ_mul, germ_add, germ_coe_eq]
    exact Eventually.of_forall fun n => by
      have h := congrFun (congrFun (show ((seq₁ n * ((seq₁ n)⁻¹ * seq₂ n) :
          SpecialLinearGroup (Fin 3) ℤ).1) = (seq₂ n).1 by rw [mul_inv_cancel_left]) i) j
      change ((seq₁ n).1 * ((seq₁ n)⁻¹ * seq₂ n).1) i j = (seq₂ n).1 i j at h
      rw [Matrix.mul_apply, Fin.sum_univ_three] at h
      exact h
  exact (eq_inv_mul_of_mul_eq hmul).symm

lemma transvection_list_lift (l : List (Fin 3 × Fin 3 × R)) :
    ∃ lseq : ℕ → List (Fin 3 × Fin 3 × ℤ),
      (∀ n, (lseq n).length = l.length) ∧
      ((∀ e ∈ l, e.1 ≠ e.2.1) → ∀ n, ∀ e ∈ lseq n, e.1 ≠ e.2.1) ∧
      ∀ a b : Fin 3,
        (l.map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod a b =
          ((fun n => ((lseq n).map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod a b) : R) := by
  induction l with
  | nil =>
    refine ⟨fun _ => [], fun _ => rfl, fun _ _ e h => by simp at h, fun a b => ?_⟩
    simp only [List.map_nil, List.prod_nil]
    fin_cases a <;> fin_cases b <;> rfl
  | cons e t ih =>
    obtain ⟨tseq, htlen, htne, htprod⟩ := ih
    rcases e with ⟨i, j, c⟩
    induction c using Filter.Germ.inductionOn with
    | h fc =>
      refine ⟨fun n => (i, j, fc n) :: tseq n, fun n => by simp [htlen n], ?_, ?_⟩
      · intro hne n e' he'
        rcases List.mem_cons.mp he' with rfl | hmem
        · exact hne (i, j, (fc : R)) (by simp)
        · exact htne (fun x hx => hne x (by simp [hx])) n e' hmem
      · intro a b
        simp only [List.map_cons, List.prod_cons]
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        have htv : ∀ k : Fin 3, Matrix.transvection i j (fc : R) a k =
            ((fun n => Matrix.transvection i j (fc n) a k) : R) := by
          intro k
          simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
          split_ifs <;> rfl
        rw [htv 0, htv 1, htv 2, htprod 0 b, htprod 1 b, htprod 2 b]
        simp only [germ_mul, germ_add, germ_coe_eq]
        exact Eventually.of_forall fun n => by
          rw [Matrix.mul_apply, Fin.sum_univ_three]

lemma bounded_gen_of_surj_fin24
    (hsurj : ∃ φ : Fin 8 × Fin 3 → SpecialLinearGroup (Fin 3) R ⧸ E3 R, Function.Surjective φ) :
    IntegralAffineFixedPoint.H1 := by
  by_contra hnot
  have hunb : ∀ N : ℕ, ∃ A : SpecialLinearGroup (Fin 3) ℤ, ¬ IsTransvProd N A := by
    intro N
    by_contra hall
    push Not at hall
    exact hnot ⟨N, hall⟩
  have hex : ∀ n : ℕ, ∃ f : Fin 25 → SpecialLinearGroup (Fin 3) ℤ,
      ∀ i j : Fin 25, i < j → ¬ IsTransvProd n ((f i)⁻¹ * f j) := fun n => by
    obtain ⟨f, _, _, hgap⟩ := exists_gap_tuple hunb n 25
    exact ⟨f, hgap⟩
  choose B hB using hex
  let g : Fin 25 → SpecialLinearGroup (Fin 3) R := fun j => sl3Lift (fun n => B n j)
  let qmap : Fin 25 → SpecialLinearGroup (Fin 3) R ⧸ E3 R :=
    fun j => QuotientGroup.mk (g j)
  have hlt_ne : ∀ i j : Fin 25, i < j → qmap i ≠ qmap j := by
    intro i j hlt hij
    have hmem : (g i)⁻¹ * g j ∈ E3 R := QuotientGroup.eq.mp hij
    obtain ⟨l, hl_ne, hl_prod⟩ := (mem_E3_iff_list _).mp hmem
    obtain ⟨lseq, hlseq_len, hlseq_ne, hlseq_prod⟩ := transvection_list_lift l
    have hlift : ((g i)⁻¹ * g j : SpecialLinearGroup (Fin 3) R) =
        sl3Lift (fun n => (B n i)⁻¹ * B n j) := sl3Lift_mul_inv _ _
    have hentry : ∀ a b : Fin 3, ∀ᶠ n in (U : Filter ℕ),
        (((B n i)⁻¹ * B n j : SpecialLinearGroup (Fin 3) ℤ).1) a b =
          ((lseq n).map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod a b := by
      intro a b
      have h1 : (((g i)⁻¹ * g j : SpecialLinearGroup (Fin 3) R).1) a b =
          ((fun n => (((B n i)⁻¹ * B n j : SpecialLinearGroup (Fin 3) ℤ).1) a b) : R) := by
        rw [hlift]; rfl
      have h2 : (((g i)⁻¹ * g j : SpecialLinearGroup (Fin 3) R).1) a b =
          ((fun n => ((lseq n).map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod a b) : R) := by
        rw [hl_prod, hlseq_prod]
      exact germ_coe_eq.mp (h1.symm.trans h2)
    have hall_entries : ∀ᶠ n in (U : Filter ℕ), ∀ a b : Fin 3,
        (((B n i)⁻¹ * B n j : SpecialLinearGroup (Fin 3) ℤ).1) a b =
          ((lseq n).map fun e => Matrix.transvection e.1 e.2.1 e.2.2).prod a b := by
      rw [Filter.eventually_all]
      intro a
      rw [Filter.eventually_all]
      exact fun b => hentry a b
    have hcomb := hall_entries.and (eventually_ge_U l.length)
    obtain ⟨n, hmat, hn_ge⟩ := hcomb.exists
    have htp : IsTransvProd n ((B n i)⁻¹ * B n j) :=
      ⟨lseq n, by rw [hlseq_len n]; exact hn_ge, hlseq_ne hl_ne n, Matrix.ext hmat⟩
    exact hB n i j hlt htp
  have hinj : Function.Injective qmap := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hlt_ne i j hlt)
    · rfl
    · exact absurd hij.symm (hlt_ne j i hgt)
  obtain ⟨φ, hφ⟩ := hsurj
  obtain ⟨ψ, hψ⟩ := hφ.hasRightInverse
  have hcomp_inj : Function.Injective (ψ ∘ qmap) := by
    intro i j hij
    apply hinj
    have := congrArg φ hij
    simpa [Function.comp_apply, hψ (qmap i), hψ (qmap j)] using this
  have hcard := Fintype.card_le_of_injective (ψ ∘ qmap) hcomp_inj
  simp at hcard

end UltrapowerRing

noncomputable section MennickeSymbol

abbrev C : Type := SpecialLinearGroup (Fin 3) R ⧸ E3 R

def π : SpecialLinearGroup (Fin 3) R →* C := QuotientGroup.mk' (E3 R)

lemma π_eq_one_of_mem {g : SpecialLinearGroup (Fin 3) R} (hg : g ∈ E3 R) : π g = 1 :=
  (QuotientGroup.eq_one_iff g).mpr hg

lemma π_tv (i j : Fin 3) (h : i ≠ j) (c : R) : π (tv i j h c) = 1 :=
  π_eq_one_of_mem (tv_mem_E3 i j h c)

lemma π_iota_eq_of_first_row (M₁ M₂ : SpecialLinearGroup (Fin 2) R)
    (h00 : M₁.1 0 0 = M₂.1 0 0) (h01 : M₁.1 0 1 = M₂.1 0 1) :
    π (iota M₁) = π (iota M₂) := by
  have hdet₁ := sl2_det_eq M₁
  have hdet₂ := sl2_det_eq M₂
  rw [← h00, ← h01] at hdet₂
  let t : R := M₂.1 1 0 * M₁.1 1 1 - M₂.1 1 1 * M₁.1 1 0
  have hrel : iota M₂ = tv 1 0 (by decide) t * iota M₁ := by
    ext i j
    change iotaMat M₂.1 i j = (tvM 1 0 t * iotaMat M₁.1) i j
    simp only [iotaMat, tvM, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [t]
    · exact h00.symm
    · exact h01.symm
    · linear_combination -M₂.1 1 0 * hdet₁ + M₁.1 1 0 * hdet₂
    · linear_combination -M₂.1 1 1 * hdet₁ + M₁.1 1 1 * hdet₂
  have := congrArg π hrel
  rw [map_mul, π_tv, one_mul] at this
  exact this.symm

/- Mennicke symbol `men a b h ∈ C` for coprime `a, b : R`. -/
def men (a b : R) (h : IsCoprime a b) : C :=
  π (iota (mkSL2 a b (-h.choose_spec.choose) h.choose (by
    have hspec := h.choose_spec.choose_spec
    linear_combination hspec)))

lemma men_eq_of_det {a b c d : R} (hdet : a * d - b * c = 1) (h : IsCoprime a b) :
    men a b h = π (iota (mkSL2 a b c d hdet)) := by
  unfold men
  exact π_iota_eq_of_first_row _ _ rfl rfl

lemma exists_men_eq (x : C) : ∃ (a b : R) (h : IsCoprime a b), x = men a b h := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (E3 R) x
  obtain ⟨L, R', hL, hR', M, rfl⟩ := sr2_reduction sr2_R g
  have hdet := sl2_det_eq M
  have hcop : IsCoprime (M.1 0 0) (M.1 0 1) := ⟨M.1 1 1, -M.1 1 0, by linear_combination hdet⟩
  refine ⟨M.1 0 0, M.1 0 1, hcop, ?_⟩
  rw [men_eq_of_det hdet hcop]
  have hMeq : mkSL2 (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1) hdet = M := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hMeq]
  change π (L * iota M * R') = π (iota M)
  rw [map_mul, map_mul, π_eq_one_of_mem hL, π_eq_one_of_mem hR', one_mul, mul_one]

lemma men_add_right {a b : R} (t : R) (h : IsCoprime a b) (h' : IsCoprime a (b + t * a)) :
    men a (b + t * a) h' = men a b h := by
  obtain ⟨d, y, hdy⟩ := id h
  let c := -y
  have hdet : a * d - b * c = 1 := by linear_combination hdy
  have hdet' : a * (d + t * c) - (b + t * a) * c = 1 := by linear_combination hdet
  rw [men_eq_of_det hdet h, men_eq_of_det hdet' h']
  have hmul : mkSL2 a (b + t * a) c (d + t * c) hdet' =
      mkSL2 a b c d hdet * mkSL2 1 t 0 1 (by ring) := by
    ext i j
    change (mkSL2 a (b + t * a) c (d + t * c) hdet').1 i j =
      ((mkSL2 a b c d hdet).1 * (mkSL2 1 t 0 1 (by ring)).1) i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [mkSL2] <;> ring
  rw [hmul, map_mul, map_mul, iota_tv01, π_tv, mul_one]

lemma men_add_left {a b : R} (t : R) (h : IsCoprime a b) (h' : IsCoprime (a + t * b) b) :
    men (a + t * b) b h' = men a b h := by
  obtain ⟨d, y, hdy⟩ := id h
  let c := -y
  have hdet : a * d - b * c = 1 := by linear_combination hdy
  have hdet' : (a + t * b) * d - b * (c + t * d) = 1 := by linear_combination hdet
  rw [men_eq_of_det hdet h, men_eq_of_det hdet' h']
  have hmul : mkSL2 (a + t * b) b (c + t * d) d hdet' =
      mkSL2 a b c d hdet * mkSL2 1 0 t 1 (by ring) := by
    ext i j
    change (mkSL2 (a + t * b) b (c + t * d) d hdet').1 i j =
      ((mkSL2 a b c d hdet).1 * (mkSL2 1 0 t 1 (by ring)).1) i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [mkSL2] <;> ring
  rw [hmul, map_mul, map_mul, iota_tv10, π_tv, mul_one]

lemma men_eq_of_dvd_right {a b₁ b₂ : R} (hdvd : a ∣ (b₂ - b₁))
    (h₁ : IsCoprime a b₁) (h₂ : IsCoprime a b₂) :
    men a b₂ h₂ = men a b₁ h₁ := by
  rcases hdvd with ⟨t, ht⟩
  have hb₂ : b₂ = b₁ + t * a := by linear_combination ht
  subst hb₂
  exact men_add_right t h₁ h₂

lemma men_eq_of_dvd_left {a₁ a₂ b : R} (hdvd : b ∣ (a₂ - a₁))
    (h₁ : IsCoprime a₁ b) (h₂ : IsCoprime a₂ b) :
    men a₂ b h₂ = men a₁ b h₁ := by
  rcases hdvd with ⟨t, ht⟩
  have ha₂ : a₂ = a₁ + t * b := by linear_combination ht
  subst ha₂
  exact men_add_left t h₁ h₂

/- MS2a: `men a b₁ * men a b₂ = men a (b₁ * b₂)` via the explicit 4-transvection 3x3 identity. -/
lemma men_mul_right {a b₁ b₂ : R} (h₁ : IsCoprime a b₁) (h₂ : IsCoprime a b₂) :
    men a b₁ h₁ * men a b₂ h₂ = men a (b₁ * b₂) (h₁.mul_right h₂) := by
  obtain ⟨d₁, y₁, hdy₁⟩ := id h₁
  obtain ⟨d₂, y₂, hdy₂⟩ := id h₂
  let c₁ := -y₁
  let c₂ := -y₂
  have hdet₁ : a * d₁ - b₁ * c₁ = 1 := by linear_combination hdy₁
  have hdet₂ : a * d₂ - b₂ * c₂ = 1 := by linear_combination hdy₂
  have hdet₃ : a * (d₂ - c₂ * d₁ * b₂) - (b₁ * b₂) * (-c₁ * c₂) = 1 := by
    linear_combination hdet₂ - c₂ * b₂ * hdet₁
  rw [men_eq_of_det hdet₁ h₁, men_eq_of_det hdet₂ h₂, men_eq_of_det hdet₃ (h₁.mul_right h₂)]
  let A₁ : SpecialLinearGroup (Fin 3) R := iota (mkSL2 a b₁ c₁ d₁ hdet₁)
  let A₂ : SpecialLinearGroup (Fin 3) R := iota (mkSL2 a b₂ c₂ d₂ hdet₂)
  let P : SpecialLinearGroup (Fin 3) R := S01 * S12
  have hP_mem : P ∈ E3 R := Subgroup.mul_mem _ S01_mem_E3 S12_mem_E3
  have hP_val : P.1 = !![0, 0, 1; -1, 0, 0; 0, -1, 0] := by
    ext i j
    change ((S01 : SpecialLinearGroup (Fin 3) R).1 * (S12 : SpecialLinearGroup (Fin 3) R).1) i j = _
    rw [S01_eq_iota, iota_val, S12_val]
    simp only [iotaMat, mkSL2, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  have hP_inv_val : (P⁻¹ : SpecialLinearGroup (Fin 3) R).1 = !![0, -1, 0; 0, 0, -1; 1, 0, 0] := by
    let Q : SpecialLinearGroup (Fin 3) R := ⟨!![0, -1, 0; 0, 0, -1; 1, 0, 0], by
      rw [Matrix.det_fin_three]; simp⟩
    have hinv : P⁻¹ = Q := by
      apply inv_eq_of_mul_eq_one_right
      ext i j
      change (P.1 * Q.1) i j = (1 : Matrix (Fin 3) (Fin 3) R) i j
      rw [hP_val]
      simp only [Q, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp
    rw [hinv]
  let A₂' : SpecialLinearGroup (Fin 3) R := P * A₂ * P⁻¹
  have hA₂'_val : A₂'.1 = !![1, 0, 0; 0, a, b₂; 0, c₂, d₂] := by
    ext i j
    change ((P.1 * A₂.1) * (P⁻¹ : SpecialLinearGroup (Fin 3) R).1) i j = _
    rw [hP_val, hP_inv_val]
    have hA₂_val : A₂.1 = iotaMat !![a, b₂; c₂, d₂] := rfl
    rw [hA₂_val]
    simp only [iotaMat, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  let W : SpecialLinearGroup (Fin 3) R := A₁ * A₂'
  let W₄ : SpecialLinearGroup (Fin 3) R :=
    tv 2 1 (by decide) (-c₂) * W *
    tv 0 1 (by decide) (-b₁) * tv 1 0 (by decide) (-c₁) * tv 1 2 (by decide) (-d₁ * b₂)
  have hW_val : W.1 = !![a, b₁ * a, b₁ * b₂; c₁, d₁ * a, d₁ * b₂; 0, c₂, d₂] := by
    ext i j
    change (A₁.1 * A₂'.1) i j = _
    have hA₁_val : A₁.1 = iotaMat !![a, b₁; c₁, d₁] := rfl
    rw [hA₁_val, hA₂'_val]
    simp only [iotaMat, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  have hW₄_val : W₄.1 = !![a, 0, b₁ * b₂; 0, 1, 0; -c₁ * c₂, 0, d₂ - c₂ * d₁ * b₂] := by
    ext i j
    change ((((tvM 2 1 (-c₂) * W.1) * tvM 0 1 (-b₁)) *
      tvM 1 0 (-c₁)) * tvM 1 2 (-d₁ * b₂)) i j = _
    rw [hW_val]
    simp only [tvM, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [-mul_eq_zero] <;>
      (first
        | ring1
        | linear_combination -c₁ * hdet₁
        | linear_combination hdet₁
        | linear_combination -d₁ * b₂ * hdet₁
        | linear_combination c₂ * c₁ * hdet₁
        | linear_combination -c₂ * hdet₁
        | linear_combination c₂ * d₁ * b₂ * hdet₁)
  have hconj : S12 * W₄ * S12⁻¹ = iota (mkSL2 a (b₁ * b₂) (-c₁ * c₂) (d₂ - c₂ * d₁ * b₂) hdet₃) := by
    ext i j
    change (((S12 : SpecialLinearGroup (Fin 3) R).1 * W₄.1) *
      ((S12 : SpecialLinearGroup (Fin 3) R)⁻¹ : SpecialLinearGroup (Fin 3) R).1) i j =
      iotaMat (mkSL2 a (b₁ * b₂) (-c₁ * c₂) (d₂ - c₂ * d₁ * b₂) hdet₃).1 i j
    rw [S12_val, S12_inv_val, hW₄_val]
    simp only [iotaMat, mkSL2, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp
  have hπW₄ : π (S12 * W₄ * S12⁻¹) = π A₁ * π A₂ := by
    simp only [W₄, W, A₂', map_mul, map_inv, π_tv, π_eq_one_of_mem S12_mem_E3,
      π_eq_one_of_mem hP_mem, one_mul, mul_one, inv_one]
  rw [← hconj, hπW₄]

lemma men_one_left (b : R) (h : IsCoprime 1 b) : men 1 b h = 1 := by
  rw [men_eq_of_det (c := 0) (d := 1) (by ring) h, iota_tv01, π_tv]

lemma men_one_right (a : R) (h : IsCoprime a 1) : men a 1 h = 1 := by
  have h1 : men a 1 h = men (a + (1 - a) * 1) 1 (by simpa using isCoprime_one_left) :=
    (men_add_left (1 - a) h (by simpa using isCoprime_one_left)).symm
  rw [h1]
  have ha : a + (1 - a) * 1 = 1 := by ring
  simpa [ha] using men_one_left 1 isCoprime_one_left

lemma men_unit_right (a : R) (u : Rˣ) (h : IsCoprime a (u : R)) : men a (u : R) h = 1 := by
  have hval : a + ((1 - a) * (u⁻¹ : Rˣ)) * (u : R) = 1 := by
    calc a + ((1 - a) * (u⁻¹ : Rˣ)) * (u : R)
        = a + (1 - a) * ((u⁻¹ : Rˣ) * (u : R) : R) := by ring
      _ = a + (1 - a) * 1 := by rw [Units.inv_mul]
      _ = 1 := by ring
  have h1 := (men_add_left ((1 - a) * (u⁻¹ : Rˣ)) h (by rw [hval]; exact isCoprime_one_left)).symm
  rw [h1]
  simpa [hval] using men_one_left (u : R) isCoprime_one_left

lemma men_unit_left (u : Rˣ) (b : R) (h : IsCoprime (u : R) b) : men (u : R) b h = 1 := by
  have hval : b + ((1 - b) * (u⁻¹ : Rˣ)) * (u : R) = 1 := by
    calc b + ((1 - b) * (u⁻¹ : Rˣ)) * (u : R)
        = b + (1 - b) * ((u⁻¹ : Rˣ) * (u : R) : R) := by ring
      _ = b + (1 - b) * 1 := by rw [Units.inv_mul]
      _ = 1 := by ring
  have h1 := (men_add_right ((1 - b) * (u⁻¹ : Rˣ)) h (by rw [hval]; exact isCoprime_one_right)).symm
  rw [h1]
  simpa [hval] using men_one_right (u : R) isCoprime_one_right

lemma men_neg_one_right (a : R) (h : IsCoprime a (-1)) : men a (-1) h = 1 :=
  men_unit_right a (-1 : Rˣ) h

/- Symmetry: `men a b = men b a`. -/
lemma men_symm {a b : R} (h : IsCoprime a b) : men a b h = men b a h.symm := by
  have h1 : IsCoprime a (b + (-1) * a) := by simpa using h.add_mul_right_right (-1)
  have h3 : IsCoprime b (b + (-1) * a) := by
    have htmp : IsCoprime b (-a + 1 * b) := h.symm.neg_right.add_mul_right_right 1
    have heq : -a + 1 * b = b + (-1) * a := by ring
    rwa [heq] at htmp
  have h2 : IsCoprime (a + 1 * (b + (-1) * a)) (b + (-1) * a) := by
    have heq : a + 1 * (b + (-1) * a) = b := by ring
    rwa [heq]
  have h5 : IsCoprime b (-a) := h.symm.neg_right
  have h4 : IsCoprime b ((b + (-1) * a) + (-1) * b) := by
    have heq : (b + (-1) * a) + (-1) * b = -a := by ring
    rwa [heq]
  calc men a b h
      = men a (b + (-1) * a) h1 := (men_add_right (-1) h h1).symm
    _ = men (a + 1 * (b + (-1) * a)) (b + (-1) * a) h2 := (men_add_left 1 h1 h2).symm
    _ = men b (b + (-1) * a) h3 := by
        have : a + 1 * (b + (-1) * a) = b := by ring
        congr 1
    _ = men b ((b + (-1) * a) + (-1) * b) h4 := (men_add_right (-1) h3 h4).symm
    _ = men b (-a) h5 := by
        have : (b + (-1) * a) + (-1) * b = -a := by ring
        congr 1
    _ = men b ((-1) * a) (isCoprime_one_right.neg_right.mul_right h.symm) := by
        congr 1; ring
    _ = men b (-1) isCoprime_one_right.neg_right * men b a h.symm :=
        (men_mul_right isCoprime_one_right.neg_right h.symm).symm
    _ = 1 * men b a h.symm := by rw [men_neg_one_right]
    _ = men b a h.symm := one_mul _

/- MS2b: `men (a₁ * a₂) b = men a₁ b * men a₂ b`. -/
lemma men_mul_left {a₁ a₂ b : R} (h₁ : IsCoprime a₁ b) (h₂ : IsCoprime a₂ b) :
    men a₁ b h₁ * men a₂ b h₂ = men (a₁ * a₂) b (h₁.mul_left h₂) := by
  rw [men_symm h₁, men_symm h₂, men_mul_right h₁.symm h₂.symm, men_symm (h₁.mul_left h₂)]

lemma men_pow_left {a b : R} (h : IsCoprime a b) (k : ℕ) :
    men (a ^ k) b (h.pow_left) = (men a b h) ^ k := by
  induction k with
  | zero =>
    simpa [pow_zero] using men_one_left b isCoprime_one_left
  | succ k ih =>
    have hmul : a ^ (k + 1) = a ^ k * a := pow_succ a k
    calc men (a ^ (k + 1)) b h.pow_left
        = men (a ^ k * a) b (h.pow_left.mul_left h) := by congr 1
      _ = men (a ^ k) b h.pow_left * men a b h := (men_mul_left h.pow_left h).symm
      _ = (men a b h) ^ k * men a b h := by rw [ih]
      _ = (men a b h) ^ (k + 1) := (pow_succ _ k).symm

lemma men_inv_of_det {a b c d : R} (hdet : a * d - b * c = 1)
    (hab : IsCoprime a b) (hac : IsCoprime a c) :
    men a c hac = (men a b hab)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [men_mul_right hab hac]
  have hbc : b * c = (-1) + d * a := by linear_combination -hdet
  have h1 : men a (b * c) (hab.mul_right hac) =
      men a ((-1) + d * a) (by rw [← hbc]; exact hab.mul_right hac) := by
    congr 1
  rw [h1, men_add_right d isCoprime_one_right.neg_right, men_neg_one_right]

/- `C` is abelian, via `sr1_R` and 1-line CRT. -/
lemma C_mul_comm (x y : C) : x * y = y * x := by
  obtain ⟨a₁, b₁, h₁, rfl⟩ := exists_men_eq x
  obtain ⟨a₂, b₂, h₂, rfl⟩ := exists_men_eq y
  by_cases ha₁ : a₁ = 0
  · subst ha₁
    obtain ⟨u, v, huv⟩ := id h₁
    simp only [mul_zero, zero_add] at huv
    have hu : IsUnit b₁ := isUnit_iff_exists_inv.mpr ⟨v, by rw [mul_comm]; exact huv⟩
    have hm : men 0 b₁ h₁ = 1 := by
      have := men_unit_right 0 hu.unit (by simpa [hu.unit_spec] using h₁)
      simpa [hu.unit_spec] using this
    rw [hm, one_mul, mul_one]
  · obtain ⟨t, ht⟩ := sr1_R a₂ b₂ a₁ h₂ ha₁
    let a₂' := a₂ + t * b₂
    have h₂' : IsCoprime a₂' b₂ := by simpa [a₂', add_comm] using h₂.add_mul_left_left t
    have hy : men a₂ b₂ h₂ = men a₂' b₂ h₂' := (men_add_left t h₂ h₂').symm
    obtain ⟨u, v, huv⟩ := ht.symm
    let z : R := b₂ * (u * a₁) + b₁ * (v * a₂')
    have hz1 : a₁ ∣ (z - b₁) := ⟨(b₂ - b₁) * u, by
      have hv : v * a₂' = 1 - u * a₁ := by linear_combination huv
      calc z - b₁ = b₂ * (u * a₁) + b₁ * (v * a₂') - b₁ := rfl
        _ = b₂ * (u * a₁) + b₁ * (1 - u * a₁) - b₁ := by rw [hv]
        _ = a₁ * ((b₂ - b₁) * u) := by ring⟩
    have hz2 : a₂' ∣ (z - b₂) := ⟨(b₁ - b₂) * v, by
      have hu : u * a₁ = 1 - v * a₂' := by linear_combination huv
      calc z - b₂ = b₂ * (u * a₁) + b₁ * (v * a₂') - b₂ := rfl
        _ = b₂ * (1 - v * a₂') + b₁ * (v * a₂') - b₂ := by rw [hu]
        _ = a₂' * ((b₁ - b₂) * v) := by ring⟩
    have hcop1 : IsCoprime a₁ z := by
      rcases hz1 with ⟨k, hk⟩
      have : z = b₁ + k * a₁ := by linear_combination hk
      rw [this]; exact h₁.add_mul_right_right k
    have hcop2 : IsCoprime a₂' z := by
      rcases hz2 with ⟨k, hk⟩
      have : z = b₂ + k * a₂' := by linear_combination hk
      rw [this]; exact h₂'.add_mul_right_right k
    have hx_eq : men a₁ b₁ h₁ = men a₁ z hcop1 := (men_eq_of_dvd_right hz1 h₁ hcop1).symm
    have hy_eq : men a₂ b₂ h₂ = men a₂' z hcop2 := hy.trans (men_eq_of_dvd_right hz2 h₂' hcop2).symm
    rw [hx_eq, hy_eq, men_mul_left hcop1 hcop2, men_mul_left hcop2 hcop1]
    congr 1
    ring

/- Centralizer square lemma: if `f I + g M ∈ SL(2, R)` and `b ∣ (f + g a - 1)`, then `men ((f + g a)^2) c = 1`. -/
lemma men_centralizer_sq {a b c d f g : R}
    (hdetM : a * d - b * c = 1)
    (hdetN : (f + g * a) * (f + g * d) - (g * b) * (g * c) = 1)
    (hb : b ∣ (f + g * a - 1))
    (hxc2 : IsCoprime ((f + g * a) ^ 2) c) :
    men ((f + g * a) ^ 2) c hxc2 = 1 := by
  let x := f + g * a
  have hxgc : IsCoprime x (g * c) := ⟨f + g * d, -(g * b), by linear_combination hdetN⟩
  have hxgb : IsCoprime x (g * b) := ⟨f + g * d, -(g * c), by linear_combination hdetN⟩
  have hxg : IsCoprime x g := hxgc.of_mul_right_left
  have hxc : IsCoprime x c := hxgc.of_mul_right_right
  have hxb : IsCoprime x b := hxgb.of_mul_right_right
  have hg_dvd : g ∣ (x ^ 2 - 1) := by
    refine ⟨f * (a - d) + g * (a ^ 2 - 1), ?_⟩
    simp only [x]
    linear_combination hdetN - g ^ 2 * hdetM
  have hx_g_sq : (men x g hxg) ^ 2 = 1 := by
    rw [← men_pow_left hxg 2]
    have h1 : men (x ^ 2) g hxg.pow_left = men 1 g isCoprime_one_left :=
      men_eq_of_dvd_left (by simpa [sub_eq_add_neg] using hg_dvd) isCoprime_one_left hxg.pow_left
    rw [h1, men_one_left]
  have hx_b : men x b hxb = 1 := by
    have h1 : men x b hxb = men 1 b isCoprime_one_left :=
      men_eq_of_dvd_left hb isCoprime_one_left hxb
    rw [h1, men_one_left]
  have hx_gb_sq : (men x (g * b) hxgb) ^ 2 = 1 := by
    rw [← men_mul_right hxg hxb, hx_b, mul_one, hx_g_sq]
  have hx_gc_inv : men x (g * c) hxgc = (men x (g * b) hxgb)⁻¹ :=
    men_inv_of_det hdetN hxgb hxgc
  have hx_gc_sq : (men x (g * c) hxgc) ^ 2 = 1 := by
    rw [hx_gc_inv, inv_pow, hx_gb_sq, inv_one]
  change men (x ^ 2) c hxc2 = 1
  rw [men_pow_left hxc 2]
  have hsplit : (men x (g * c) hxgc) ^ 2 = (men x g hxg) ^ 2 * (men x c hxc) ^ 2 := by
    rw [← men_mul_right hxg hxc]
    have hcomm := C_mul_comm (men x g hxg) (men x c hxc)
    calc (men x g hxg * men x c hxc) ^ 2
        = (men x g hxg * men x c hxc) * (men x g hxg * men x c hxc) := sq _
      _ = men x g hxg * (men x c hxc * men x g hxg) * men x c hxc := by group
      _ = men x g hxg * (men x g hxg * men x c hxc) * men x c hxc := by rw [← hcomm]
      _ = (men x g hxg) ^ 2 * (men x c hxc) ^ 2 := by rw [sq, sq]; group
  rw [hsplit, hx_g_sq, one_mul] at hx_gc_sq
  exact hx_gc_sq

end MennickeSymbol

section Exponent24

/- Self-contained CRT over a `Finset` in `ℤ`. -/
lemma crt_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ) (a : ι → ℤ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ x : ℤ, ∀ i ∈ s, x ≡ a i [ZMOD (m i : ℤ)] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    have hcop_s : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Nat.Coprime (m j) (m k) := fun j hj k hk hne =>
      hcop j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne
    obtain ⟨x₀, hx₀⟩ := ih hcop_s
    let P : ℕ := ∏ j ∈ s, m j
    have hmiP : Nat.Coprime (m i) P :=
      Nat.Coprime.prod_right fun j hj =>
        hcop i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have hcopZ : IsCoprime (m i : ℤ) (P : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hmiP)
    obtain ⟨u, v, huv⟩ := hcopZ
    refine ⟨x₀ * (u * (m i : ℤ)) + a i * (v * (P : ℤ)), fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with hki | hks
    · rw [hki, Int.modEq_iff_dvd]
      refine ⟨(a i - x₀) * u, ?_⟩
      have hvP : v * (P : ℤ) = 1 - u * (m i : ℤ) := by linear_combination huv
      calc a i - (x₀ * (u * (m i : ℤ)) + a i * (v * (P : ℤ)))
          = a i - (x₀ * (u * (m i : ℤ)) + a i * (1 - u * (m i : ℤ))) := by rw [hvP]
        _ = (m i : ℤ) * ((a i - x₀) * u) := by ring
    · have hmkP : (m k : ℤ) ∣ (P : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem m hks)
      have hcong : x₀ * (u * (m i : ℤ)) + a i * (v * (P : ℤ)) ≡ x₀ [ZMOD (m k : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have huM : u * (m i : ℤ) = 1 - v * (P : ℤ) := by linear_combination huv
        have hdiff : x₀ - (x₀ * (u * (m i : ℤ)) + a i * (v * (P : ℤ))) =
            (P : ℤ) * ((x₀ - a i) * v) := by
          rw [huM]; ring
        rw [hdiff]
        exact dvd_mul_of_dvd_left hmkP _
      exact hcong.trans (hx₀ k hks)

/- Nonnegative powers of `M ∈ SL(2, ℤ)` lie in `ℤ·I + ℤ·M` by Cayley-Hamilton. -/
lemma sl2_pow_linear (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) (k : ℕ) :
    ∃ f g : ℤ, M ^ k = f • (1 : Matrix (Fin 2) (Fin 2) ℤ) + g • M := by
  have hch : M * M = (M 0 0 + M 1 1) • M - (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.det_fin_two] at hdet
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceEq, sub_zero]
    · linear_combination -hdet
    · ring
    · ring
    · linear_combination -hdet
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨f, g, hfg⟩
    refine ⟨-g, f + g * (M 0 0 + M 1 1), ?_⟩
    rw [pow_succ, hfg, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hch]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring

/- Modulo the `(1, 0)` entry `c`, `(M^k) 0 0 ≡ a^k (mod c)`. -/
lemma sl2_pow_mod_c (a b c d : ℤ) (k : ℕ) :
    ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) ^ k) 0 0 ≡ a ^ k [ZMOD c] ∧
    ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) ^ k) 1 0 ≡ 0 [ZMOD c] := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]
  induction k with
  | zero => simp [Int.ModEq.refl]
  | succ k ih =>
    rcases ih with ⟨h00, h10⟩
    rw [pow_succ, pow_succ]
    constructor
    · change (M ^ k * M) 0 0 ≡ a ^ k * a [ZMOD c]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hMc : M 1 0 ≡ 0 [ZMOD c] := by
        change c ≡ 0 [ZMOD c]
        exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
      have hMa : M 0 0 = a := rfl
      rw [hMa]
      simpa using (h00.mul_right a).add (hMc.mul_left ((M ^ k) 0 1))
    · change (M ^ k * M) 1 0 ≡ 0 [ZMOD c]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hMc : M 1 0 ≡ 0 [ZMOD c] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
      have hMa : M 0 0 = a := rfl
      rw [hMa]
      simpa using (h10.mul_right a).add (hMc.mul_left ((M ^ k) 1 1))

/- Modulo the `(0, 1)` entry `b`, `(M^k) 0 0 ≡ a^k (mod b)`. -/
lemma sl2_pow_mod_b (a b c d : ℤ) (k : ℕ) :
    ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) ^ k) 0 0 ≡ a ^ k [ZMOD b] ∧
    ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) ^ k) 0 1 ≡ 0 [ZMOD b] := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]
  induction k with
  | zero => simp [Int.ModEq.refl]
  | succ k ih =>
    rcases ih with ⟨h00, h01⟩
    rw [pow_succ, pow_succ]
    constructor
    · change (M ^ k * M) 0 0 ≡ a ^ k * a [ZMOD b]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hMa : M 0 0 = a := rfl
      rw [hMa]
      simpa using (h00.mul_right a).add (h01.mul_right (M 1 0))
    · change (M ^ k * M) 0 1 ≡ 0 [ZMOD b]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hMb : M 0 1 ≡ 0 [ZMOD b] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
      simpa using (hMb.mul_left ((M ^ k) 0 0)).add (h01.mul_right (M 1 1))

lemma dvd_12_of_no_bad_prime_pow {d : ℕ} (hd : 0 < d)
    (h8 : ¬ (8 ∣ d)) (h9 : ¬ (9 ∣ d)) (hge5 : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p ∣ d)) :
    d ∣ 12 := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have h12 : (12 : ℕ) ≠ 0 := by decide
  rw [← Nat.factorization_le_iff_dvd hd0 h12]
  intro p
  by_cases hp : p.Prime
  · have h235 : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
      have hp2 := hp.two_le
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h3 : p = 3
        · exact Or.inr (Or.inl h3)
        · have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          omega
    rcases h235 with rfl | rfl | h5
    · have hf12 : (12 : ℕ).factorization 2 = 2 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two,
          Nat.Prime.factorization_pow Nat.prime_three]
        simp
      rw [hf12]
      by_contra hgt
      have hge3 : 3 ≤ d.factorization 2 := by omega
      have h23 : 2 ^ 3 ∣ d := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd0).mpr hge3
      exact h8 h23
    · have hf12 : (12 : ℕ).factorization 3 = 1 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two,
          Nat.Prime.factorization_pow Nat.prime_three]
        simp
      rw [hf12]
      by_contra hgt
      have hge2 : 2 ≤ d.factorization 3 := by omega
      have h32 : 3 ^ 2 ∣ d := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hd0).mpr hge2
      exact h9 h32
    · have hf0 : d.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (hge5 p hp h5)
      rw [hf0]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime d hp]
    exact Nat.zero_le _

lemma prime_pow_dvd_lcm_iff {p e u v : ℕ} (hp : p.Prime) (hu : u ≠ 0) (hv : v ≠ 0) :
    p ^ e ∣ Nat.lcm u v ↔ p ^ e ∣ u ∨ p ^ e ∣ v := by
  have hlcm0 : Nat.lcm u v ≠ 0 := Nat.lcm_ne_zero hu hv
  rw [hp.pow_dvd_iff_le_factorization hlcm0, hp.pow_dvd_iff_le_factorization hu,
    hp.pow_dvd_iff_le_factorization hv, Nat.factorization_lcm hu hv, Finsupp.sup_apply]
  exact le_sup_iff

/- Two-prime Dirichlet trick in `ℤ`. -/
lemma two_prime_dirichlet (a b : ℤ) (hab : IsCoprime a b) (ha : a ≠ 0) (N : ℕ) (hN : 0 < N) :
    ∃ (k : ℤ) (α₂ : ℕ), 0 < α₂ ∧ Nat.gcd N α₂ ∣ 12 ∧ (b + k * a) ∣ (a ^ α₂ - 1) := by
  let q : ℕ := a.natAbs
  have hq : 0 < q := Int.natAbs_pos.mpr ha
  have h6N : (6 * N : ℤ) ≠ 0 := by omega
  obtain ⟨t₀, ht₀⟩ := sr2_int b (6 * N : ℤ) a (by
    obtain ⟨u, v, huv⟩ := hab
    exact ⟨v, 0, u, by linear_combination huv⟩) h6N
  let b₀ : ℤ := b + t₀ * a
  have hb₀_q : IsCoprime b₀ (q : ℤ) := by
    have : IsCoprime b₀ a := by simpa [b₀, add_comm] using hab.symm.add_mul_left_left t₀
    exact Int.isCoprime_iff_nat_coprime.mpr (by
      rw [Int.natAbs_natCast]; exact Int.isCoprime_iff_nat_coprime.mp this)
  let P : Finset ℕ := (6 * N).primeFactors
  let ex : ℕ → ℕ := fun r => if r = 2 then 3 else if r = 3 then 2 else 1
  let mp : ℕ → ℕ := fun r => r ^ ex r
  have hchoice : ∀ r ∈ P, ∃ x : ℤ,
      IsCoprime x (mp r : ℤ) ∧ ¬ ((mp r : ℤ) ∣ (x - 1)) ∧ ¬ ((mp r : ℤ) ∣ (x - b₀)) := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    by_cases h2 : r = 2
    · subst h2
      have hmp : (mp 2 : ℤ) = 8 := by decide
      rw [hmp]
      by_cases h3 : (8 : ℤ) ∣ (3 - b₀)
      · refine ⟨5, by decide, by decide, fun h5 => ?_⟩
        have hdiff : (8 : ℤ) ∣ ((5 - b₀) - (3 - b₀)) := dvd_sub h5 h3
        norm_num at hdiff
      · exact ⟨3, by decide, by decide, h3⟩
    · by_cases h3 : r = 3
      · subst h3
        have hmp : (mp 3 : ℤ) = 9 := by decide
        rw [hmp]
        by_cases h2b : (9 : ℤ) ∣ (2 - b₀)
        · refine ⟨4, by decide, by decide, fun h4 => ?_⟩
          have hdiff : (9 : ℤ) ∣ ((4 - b₀) - (2 - b₀)) := dvd_sub h4 h2b
          norm_num at hdiff
        · exact ⟨2, by decide, by decide, h2b⟩
      · have hr5 : 5 ≤ r := by
          have hr2 := hrp.two_le
          have hr4 : r ≠ 4 := fun h => by subst h; exact absurd hrp (by decide)
          omega
        have hmp : (mp r : ℤ) = (r : ℤ) := by
          simp [mp, ex, h2, h3]
        rw [hmp]
        have hcop2 : IsCoprime (2 : ℤ) (r : ℤ) := by
          rw [Int.isCoprime_iff_nat_coprime]
          exact (hrp.coprime_iff_not_dvd.mpr fun hd => by
            have := Nat.le_of_dvd (by decide) hd; omega).symm
        have hcop3 : IsCoprime (3 : ℤ) (r : ℤ) := by
          rw [Int.isCoprime_iff_nat_coprime]
          exact (hrp.coprime_iff_not_dvd.mpr fun hd => by
            have := Nat.le_of_dvd (by decide) hd; omega).symm
        have hnd21 : ¬ ((r : ℤ) ∣ (2 - 1)) := by
          intro h
          have : r ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h)
          exact hrp.not_dvd_one this
        have hnd31 : ¬ ((r : ℤ) ∣ (3 - 1)) := by
          intro h
          have : r ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using h)
          have := Nat.le_of_dvd (by decide) this
          omega
        by_cases h2b : (r : ℤ) ∣ (2 - b₀)
        · refine ⟨3, hcop3, hnd31, fun h3b => ?_⟩
          have hdiff : (r : ℤ) ∣ ((3 - b₀) - (2 - b₀)) := dvd_sub h3b h2b
          have hr1 : r ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdiff)
          exact hrp.not_dvd_one hr1
        · exact ⟨2, hcop2, hnd21, h2b⟩
  classical
  let xr : ℕ → ℤ := fun r => if h : r ∈ P then (hchoice r h).choose else 1
  have hxr_spec : ∀ r ∈ P, IsCoprime (xr r) (mp r : ℤ) ∧
      ¬ ((mp r : ℤ) ∣ (xr r - 1)) ∧ ¬ ((mp r : ℤ) ∣ (xr r - b₀)) := fun r hr => by
    simp only [xr, dif_pos hr]
    exact (hchoice r hr).choose_spec
  have hmp_cop : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Nat.Coprime (mp i) (mp j) := by
    intro i hi j hj hne
    have hip := Nat.prime_of_mem_primeFactors hi
    have hjp := Nat.prime_of_mem_primeFactors hj
    have hcop_ij : Nat.Coprime i j := (Nat.coprime_primes hip hjp).mpr hne
    exact (hcop_ij.pow_left (ex i)).pow_right (ex j)
  obtain ⟨X, hX⟩ := crt_finset P mp xr hmp_cop
  let M : ℕ := ∏ r ∈ P, mp r
  have hM_pos : 0 < M := Finset.prod_pos fun r hr =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors hr).pos
  have hX_cop_M : IsCoprime X (M : ℤ) := by
    have hMcast : (M : ℤ) = ∏ r ∈ P, (mp r : ℤ) := Nat.cast_prod mp P
    rw [hMcast]
    refine IsCoprime.prod_right fun r hr => ?_
    have hcong := hX r hr
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcong.symm
    have hXeq : X = xr r + (mp r : ℤ) * k := by linear_combination hk
    rw [hXeq]
    exact (hxr_spec r hr).1.add_mul_left_left k
  obtain ⟨p₁, hp₁_gt, hp₁_prime, hp₁_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (max M q) (Nat.ne_of_gt hM_pos) hX_cop_M
  have hp₁_gt_q : q < p₁ := lt_of_le_of_lt (le_max_right M q) hp₁_gt
  have hp₁_cop_M : IsCoprime (p₁ : ℤ) (M : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hp₁_mod.symm
    have heq : (p₁ : ℤ) = X + (M : ℤ) * k := by linear_combination hk
    rw [heq]
    exact hX_cop_M.add_mul_left_left k
  have hp₁_cop_q : IsCoprime (p₁ : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact hp₁_prime.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd hq h; omega
  have hp₁_cop_Mq : IsCoprime (p₁ : ℤ) ((M * q : ℕ) : ℤ) := by
    push_cast
    exact hp₁_cop_M.mul_right hp₁_cop_q
  have hb₀_cop_M : IsCoprime b₀ (M : ℤ) := by
    have hMcast : (M : ℤ) = ∏ r ∈ P, (mp r : ℤ) := Nat.cast_prod mp P
    rw [hMcast]
    refine IsCoprime.prod_right fun r hr => ?_
    have hr_dvd : (r : ℤ) ∣ (6 * N : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hr)
    have hcop_r : IsCoprime b₀ (r : ℤ) := by
      rcases hr_dvd with ⟨c, hc⟩
      obtain ⟨u₀, v₀, huv₀⟩ := id ht₀
      exact ⟨u₀, v₀ * c, by linear_combination huv₀ - v₀ * hc⟩
    have hpow_r : IsCoprime b₀ ((r : ℤ) ^ ex r) := hcop_r.pow_right
    simpa [mp] using hpow_r
  have hb₀_cop_Mq : IsCoprime b₀ ((M * q : ℕ) : ℤ) := by
    push_cast
    exact hb₀_cop_M.mul_right hb₀_q
  obtain ⟨u, v, huv⟩ := hp₁_cop_Mq
  let Y : ℤ := u * b₀
  have hu_cop : IsCoprime u ((M * q : ℕ) : ℤ) := ⟨(p₁ : ℤ), v, by linear_combination huv⟩
  have hY_cop : IsCoprime Y ((M * q : ℕ) : ℤ) := hu_cop.mul_left hb₀_cop_Mq
  obtain ⟨p₂, hp₂_gt, hp₂_prime, hp₂_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (max p₁ q) (Nat.ne_of_gt (Nat.mul_pos hM_pos hq)) hY_cop
  have hp₁_lt_p₂ : p₁ < p₂ := lt_of_le_of_lt (le_max_left p₁ q) hp₂_gt
  have hp₂_gt_q : q < p₂ := lt_of_le_of_lt (le_max_right p₁ q) hp₂_gt
  have hp₁p₂_mod_Mq : ((p₁ : ℤ) * (p₂ : ℤ)) ≡ b₀ [ZMOD ((M * q : ℕ) : ℤ)] := by
    have h1 : (p₁ : ℤ) * (p₂ : ℤ) ≡ (p₁ : ℤ) * Y [ZMOD ((M * q : ℕ) : ℤ)] :=
      hp₂_mod.mul_left (p₁ : ℤ)
    have h2 : (p₁ : ℤ) * Y ≡ b₀ [ZMOD ((M * q : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨v * b₀, ?_⟩
      simp only [Y]
      linear_combination -b₀ * huv
    exact h1.trans h2
  have ha_dvd_prod : a ∣ ((p₁ : ℤ) * (p₂ : ℤ) - b) := by
    have hq_dvd_Mq : (q : ℤ) ∣ ((M * q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_mul_left q M)
    have hq_dvd1 : (q : ℤ) ∣ ((p₁ : ℤ) * (p₂ : ℤ) - b₀) :=
      dvd_trans hq_dvd_Mq (Int.modEq_iff_dvd.mp hp₁p₂_mod_Mq.symm)
    have ha_dvd1 : a ∣ ((p₁ : ℤ) * (p₂ : ℤ) - b₀) :=
      dvd_trans (Int.dvd_natAbs_self (a := a)) hq_dvd1
    have ha_dvd2 : a ∣ (b₀ - b) := ⟨t₀, by simp only [b₀]; ring⟩
    simpa using dvd_add ha_dvd1 ha_dvd2
  obtain ⟨k, hk⟩ := ha_dvd_prod
  have hbk : b + k * a = (p₁ : ℤ) * (p₂ : ℤ) := by linear_combination -hk
  let α₂ : ℕ := Nat.lcm (p₁ - 1) (p₂ - 1)
  have hp₁_sub : 0 < p₁ - 1 := Nat.sub_pos_of_lt hp₁_prime.one_lt
  have hp₂_sub : 0 < p₂ - 1 := Nat.sub_pos_of_lt hp₂_prime.one_lt
  have hα₂_pos : 0 < α₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hp₁_sub) (Nat.ne_of_gt hp₂_sub))
  have hno_bad : ∀ r ∈ P, ¬ (mp r ∣ (p₁ - 1)) ∧ ¬ (mp r ∣ (p₂ - 1)) := by
    intro r hr
    have hmp_dvd_M : (mp r : ℤ) ∣ (M : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem mp hr)
    have hp₁_mod_r : (p₁ : ℤ) ≡ xr r [ZMOD (mp r : ℤ)] :=
      (hp₁_mod.of_dvd hmp_dvd_M).trans (hX r hr)
    constructor
    · intro hdiv
      have h1 : (mp r : ℤ) ∣ ((p₁ : ℤ) - 1) := by
        have := Int.natCast_dvd_natCast.mpr hdiv
        rwa [Nat.cast_sub hp₁_prime.one_lt.le, Nat.cast_one] at this
      have h2 : (mp r : ℤ) ∣ (xr r - (p₁ : ℤ)) := Int.modEq_iff_dvd.mp hp₁_mod_r
      have h3 : (mp r : ℤ) ∣ (xr r - 1) := by simpa using dvd_add h2 h1
      exact (hxr_spec r hr).2.1 h3
    · intro hdiv
      have h1 : (mp r : ℤ) ∣ ((p₂ : ℤ) - 1) := by
        have := Int.natCast_dvd_natCast.mpr hdiv
        rwa [Nat.cast_sub hp₂_prime.one_lt.le, Nat.cast_one] at this
      have hmp_dvd_Mq : (mp r : ℤ) ∣ ((M * q : ℕ) : ℤ) :=
        dvd_trans hmp_dvd_M (Int.natCast_dvd_natCast.mpr (dvd_mul_right M q))
      have hprod_r : (p₁ : ℤ) * (p₂ : ℤ) ≡ b₀ [ZMOD (mp r : ℤ)] :=
        hp₁p₂_mod_Mq.of_dvd hmp_dvd_Mq
      have hp₂_1 : (p₂ : ℤ) ≡ 1 [ZMOD (mp r : ℤ)] := (Int.modEq_iff_dvd.mpr h1).symm
      have hxr_b₀ : xr r ≡ b₀ [ZMOD (mp r : ℤ)] :=
        calc xr r ≡ (p₁ : ℤ) [ZMOD (mp r : ℤ)] := hp₁_mod_r.symm
          _ = (p₁ : ℤ) * 1 := (mul_one _).symm
          _ ≡ (p₁ : ℤ) * (p₂ : ℤ) [ZMOD (mp r : ℤ)] := hp₂_1.symm.mul_left (p₁ : ℤ)
          _ ≡ b₀ [ZMOD (mp r : ℤ)] := hprod_r
      exact (hxr_spec r hr).2.2 (Int.modEq_iff_dvd.mp hxr_b₀.symm)
  have hgcd_dvd12 : Nat.gcd N α₂ ∣ 12 := by
    refine dvd_12_of_no_bad_prime_pow (Nat.gcd_pos_of_pos_left α₂ hN) ?_ ?_ ?_
    · intro h8
      have h2P : 2 ∈ P := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        ⟨3 * N, by ring⟩, by omega⟩
      have h8l : 2 ^ 3 ∣ α₂ := dvd_trans h8 (Nat.gcd_dvd_right N α₂)
      rcases (prime_pow_dvd_lcm_iff Nat.prime_two (Nat.ne_of_gt hp₁_sub) (Nat.ne_of_gt hp₂_sub)).mp h8l with h | h
      · exact (hno_bad 2 h2P).1 h
      · exact (hno_bad 2 h2P).2 h
    · intro h9
      have h3P : 3 ∈ P := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
        ⟨2 * N, by ring⟩, by omega⟩
      have h9l : 3 ^ 2 ∣ α₂ := dvd_trans h9 (Nat.gcd_dvd_right N α₂)
      rcases (prime_pow_dvd_lcm_iff Nat.prime_three (Nat.ne_of_gt hp₁_sub) (Nat.ne_of_gt hp₂_sub)).mp h9l with h | h
      · exact (hno_bad 3 h3P).1 h
      · exact (hno_bad 3 h3P).2 h
    · intro r hrp hr5 hrd
      have hrN : r ∣ N := dvd_trans hrd (Nat.gcd_dvd_left N α₂)
      have hrP : r ∈ P := Nat.mem_primeFactors.mpr ⟨hrp, dvd_mul_of_dvd_right hrN 6, by omega⟩
      have hrl : r ^ 1 ∣ α₂ := by simpa using dvd_trans hrd (Nat.gcd_dvd_right N α₂)
      have hmp_r : mp r = r ^ 1 := by
        have h2 : r ≠ 2 := by omega
        have h3 : r ≠ 3 := by omega
        simp [mp, ex, h2, h3]
      rcases (prime_pow_dvd_lcm_iff hrp (Nat.ne_of_gt hp₁_sub) (Nat.ne_of_gt hp₂_sub)).mp hrl with h | h
      · exact (hno_bad r hrP).1 (hmp_r ▸ h)
      · exact (hno_bad r hrP).2 (hmp_r ▸ h)
  have hfermat : (b + k * a) ∣ (a ^ α₂ - 1) := by
    rw [hbk]
    have ha_cop_p1 : IsCoprime a (p₁ : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact (hp₁_prime.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd hq h; omega).symm
    have ha_cop_p2 : IsCoprime a (p₂ : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact (hp₂_prime.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd hq h; omega).symm
    have hd1 : (p₁ : ℤ) ∣ (a ^ α₂ - 1) := by
      obtain ⟨m₁, hm₁⟩ := Nat.dvd_lcm_left (p₁ - 1) (p₂ - 1)
      have hf := Int.ModEq.pow_card_sub_one_eq_one hp₁_prime ha_cop_p1
      have hpow : a ^ α₂ ≡ 1 [ZMOD (p₁ : ℤ)] := by
        rw [show α₂ = (p₁ - 1) * m₁ from hm₁, pow_mul]
        simpa [one_pow] using hf.pow m₁
      exact Int.modEq_iff_dvd.mp hpow.symm
    have hd2 : (p₂ : ℤ) ∣ (a ^ α₂ - 1) := by
      obtain ⟨m₂, hm₂⟩ := Nat.dvd_lcm_right (p₁ - 1) (p₂ - 1)
      have hf := Int.ModEq.pow_card_sub_one_eq_one hp₂_prime ha_cop_p2
      have hpow : a ^ α₂ ≡ 1 [ZMOD (p₂ : ℤ)] := by
        rw [show α₂ = (p₂ - 1) * m₂ from hm₂, pow_mul]
        simpa [one_pow] using hf.pow m₂
      exact Int.modEq_iff_dvd.mp hpow.symm
    have hcop_p12 : IsCoprime (p₁ : ℤ) (p₂ : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by
        simpa using (Nat.coprime_primes hp₁_prime hp₂_prime).mpr (Nat.ne_of_lt hp₁_lt_p₂))
    exact hcop_p12.mul_dvd hd1 hd2
  exact ⟨k, α₂, hα₂_pos, hgcd_dvd12, hfermat⟩

/- Integer witness for `x ^ 24 = 1`. -/
lemma exp24_witness_int (a b : ℤ) (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c d b' d₂ f₁ g₁ f₂ g₂ : ℤ,
      a * d - b * c = 1 ∧
      a * d₂ - b' * c = 1 ∧
      (f₁ + g₁ * a) * (f₁ + g₁ * d) - (g₁ * b) * (g₁ * c) = 1 ∧
      (f₂ + g₂ * a) * (f₂ + g₂ * d₂) - (g₂ * b') * (g₂ * c) = 1 ∧
      b ∣ (f₁ + g₁ * a - 1) ∧
      b' ∣ (f₂ + g₂ * a - 1) ∧
      c ∣ ((f₁ + g₁ * a) ^ 2 - a ^ 24 * (f₂ + g₂ * a) ^ 2) := by
  obtain ⟨d, y, hdy⟩ := id hab
  let c : ℤ := -y
  have hdet₁ : a * d - b * c = 1 := by linear_combination hdy
  let α₁ : ℕ := Nat.totient b.natAbs
  have hα₁_pos : 0 < α₁ := Nat.totient_pos.mpr (Int.natAbs_pos.mpr hb)
  obtain ⟨k, α₂, hα₂_pos, hgcd12, hb'_dvd⟩ := two_prime_dirichlet a b hab ha α₁ hα₁_pos
  let b' : ℤ := b + k * a
  let d₂ : ℤ := d + k * c
  have hdet₂ : a * d₂ - b' * c = 1 := by simp only [b', d₂]; linear_combination hdet₁
  obtain ⟨m, hm⟩ := hgcd12
  have hbez := Nat.gcd_eq_gcd_ab α₁ α₂
  let u : ℤ := (m : ℤ) * Nat.gcdA α₁ α₂
  let v : ℤ := (m : ℤ) * Nat.gcdB α₁ α₂
  have h12 : (12 : ℤ) = (α₁ : ℤ) * u + (α₂ : ℤ) * v := by
    have hmZ : (12 : ℤ) = (Nat.gcd α₁ α₂ : ℤ) * (m : ℤ) := by exact_mod_cast hm
    rw [hmZ, hbez]
    simp only [u, v]
    ring
  let K : ℤ := ((u.natAbs + v.natAbs + 1 : ℕ) : ℤ)
  let s₁Z : ℤ := u + K * (α₂ : ℤ)
  let s₂Z : ℤ := -v + K * (α₁ : ℤ)
  have hs₁_nonneg : 0 ≤ s₁Z := by
    have hK : (u.natAbs : ℤ) ≤ K := by omega
    have hu_ge : -(u.natAbs : ℤ) ≤ u := by
      rw [Int.natCast_natAbs]; exact neg_abs_le u
    have hKα : (u.natAbs : ℤ) ≤ K * (α₂ : ℤ) := by nlinarith
    linarith
  have hs₂_nonneg : 0 ≤ s₂Z := by
    have hK : (v.natAbs : ℤ) ≤ K := by omega
    have hv_le : v ≤ (v.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact le_abs_self v
    have hKα : (v.natAbs : ℤ) ≤ K * (α₁ : ℤ) := by nlinarith
    linarith
  let s₁ : ℕ := s₁Z.toNat
  let s₂ : ℕ := s₂Z.toNat
  have hlin : α₁ * s₁ = 12 + α₂ * s₂ := by
    zify
    rw [Int.toNat_of_nonneg hs₁_nonneg, Int.toNat_of_nonneg hs₂_nonneg]
    simp only [s₁Z, s₂Z]
    linear_combination -h12
  let M₁ : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]
  let M₂ : Matrix (Fin 2) (Fin 2) ℤ := !![a, b'; c, d₂]
  have hM₁_det : M₁.det = 1 := by rw [Matrix.det_fin_two]; exact hdet₁
  have hM₂_det : M₂.det = 1 := by rw [Matrix.det_fin_two]; exact hdet₂
  obtain ⟨f₁, g₁, hpow₁⟩ := sl2_pow_linear M₁ hM₁_det (α₁ * s₁)
  obtain ⟨f₂, g₂, hpow₂⟩ := sl2_pow_linear M₂ hM₂_det (α₂ * s₂)
  have hdetN₁ : (f₁ + g₁ * a) * (f₁ + g₁ * d) - (g₁ * b) * (g₁ * c) = 1 := by
    have h := congrArg Matrix.det hpow₁
    rw [Matrix.det_pow, hM₁_det, one_pow, Matrix.det_fin_two] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add, M₁,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    exact h.symm
  have hdetN₂ : (f₂ + g₂ * a) * (f₂ + g₂ * d₂) - (g₂ * b') * (g₂ * c) = 1 := by
    have h := congrArg Matrix.det hpow₂
    rw [Matrix.det_pow, hM₂_det, one_pow, Matrix.det_fin_two] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add, M₂,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    exact h.symm
  have h00_1 : (M₁ ^ (α₁ * s₁)) 0 0 = f₁ + g₁ * a := by
    rw [hpow₁]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, mul_one, M₁, Matrix.of_apply, Matrix.cons_val_zero]
  have h00_2 : (M₂ ^ (α₂ * s₂)) 0 0 = f₂ + g₂ * a := by
    rw [hpow₂]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, mul_one, M₂, Matrix.of_apply, Matrix.cons_val_zero]
  have hb_dvd1 : b ∣ (f₁ + g₁ * a - 1) := by
    have hmod_b := (sl2_pow_mod_b a b c d (α₁ * s₁)).1
    rw [h00_1] at hmod_b
    have ha_cop_b : IsCoprime a (b.natAbs : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by
        rw [Int.natAbs_natCast]; exact Int.isCoprime_iff_nat_coprime.mp hab)
    have heuler : a ^ α₁ ≡ 1 [ZMOD (b.natAbs : ℤ)] := by
      have : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb⟩
      have hu : IsUnit (a : ZMod b.natAbs) := by
        rwa [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm]
      have hpowu := ZMod.pow_totient hu.unit
      have hcast : ((a ^ α₁ : ℤ) : ZMod b.natAbs) = ((1 : ℤ) : ZMod b.natAbs) := by
        push_cast
        rw [← hu.unit_spec, ← Units.val_pow_eq_pow_val, hpowu, Units.val_one]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast
    have heuler_b : a ^ (α₁ * s₁) ≡ 1 [ZMOD b] := by
      have h1 : a ^ (α₁ * s₁) ≡ 1 [ZMOD (b.natAbs : ℤ)] := by
        rw [pow_mul]
        simpa [one_pow] using heuler.pow s₁
      exact h1.of_dvd (Int.dvd_natAbs_self (a := b))
    exact Int.modEq_iff_dvd.mp (hmod_b.trans heuler_b).symm
  have hb'_dvd2 : b' ∣ (f₂ + g₂ * a - 1) := by
    have hmod_b' := (sl2_pow_mod_b a b' c d₂ (α₂ * s₂)).1
    rw [h00_2] at hmod_b'
    have hpow_b' : a ^ (α₂ * s₂) ≡ 1 [ZMOD b'] := by
      have h1 : a ^ α₂ ≡ 1 [ZMOD b'] := (Int.modEq_iff_dvd.mpr hb'_dvd).symm
      rw [pow_mul]
      simpa [one_pow] using h1.pow s₂
    exact Int.modEq_iff_dvd.mp (hmod_b'.trans hpow_b').symm
  have hc_dvd : c ∣ ((f₁ + g₁ * a) ^ 2 - a ^ 24 * (f₂ + g₂ * a) ^ 2) := by
    have hmc1 := (sl2_pow_mod_c a b c d (α₁ * s₁)).1
    have hmc2 := (sl2_pow_mod_c a b' c d₂ (α₂ * s₂)).1
    rw [h00_1] at hmc1
    rw [h00_2] at hmc2
    have h12_mod : f₁ + g₁ * a ≡ a ^ 12 * (f₂ + g₂ * a) [ZMOD c] := by
      calc f₁ + g₁ * a ≡ a ^ (α₁ * s₁) [ZMOD c] := hmc1
        _ = a ^ 12 * a ^ (α₂ * s₂) := by rw [hlin, pow_add]
        _ ≡ a ^ 12 * (f₂ + g₂ * a) [ZMOD c] := hmc2.symm.mul_left (a ^ 12)
    have hsq : (f₁ + g₁ * a) ^ 2 ≡ (a ^ 12 * (f₂ + g₂ * a)) ^ 2 [ZMOD c] := h12_mod.pow 2
    have hrhs : (a ^ 12 * (f₂ + g₂ * a)) ^ 2 = a ^ 24 * (f₂ + g₂ * a) ^ 2 := by ring
    rw [hrhs] at hsq
    exact Int.modEq_iff_dvd.mp hsq.symm
  exact ⟨c, d, b', d₂, f₁, g₁, f₂, g₂, hdet₁, hdet₂, hdetN₁, hdetN₂, hb_dvd1, hb'_dvd2, hc_dvd⟩

/- Every element of `C` satisfies `x ^ 24 = 1`. -/
lemma C_pow_24 (x : C) : x ^ 24 = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := exists_men_eq x
  by_cases ha : a = 0
  · subst ha
    obtain ⟨u, v, huv⟩ := id hab
    simp only [mul_zero, zero_add] at huv
    have hu : IsUnit b := isUnit_iff_exists_inv.mpr ⟨v, by rw [mul_comm]; exact huv⟩
    have hm : men 0 b hab = 1 := by
      have := men_unit_right 0 hu.unit (by simpa [hu.unit_spec] using hab)
      simpa [hu.unit_spec] using this
    rw [hm, one_pow]
  · by_cases hb : b = 0
    · subst hb
      obtain ⟨u, v, huv⟩ := id hab
      simp only [mul_zero, add_zero] at huv
      have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨u, by rw [mul_comm]; exact huv⟩
      have hm : men a 0 hab = 1 := by
        have := men_unit_left hu.unit 0 (by simpa [hu.unit_spec] using hab)
        simpa [hu.unit_spec] using this
      rw [hm, one_pow]
    · induction a using Filter.Germ.inductionOn with
      | h fa =>
        induction b using Filter.Germ.inductionOn with
        | h fb =>
          have hcop : ∀ᶠ n in (U : Filter ℕ), IsCoprime (fa n) (fb n) := germ_isCoprime_iff.mp hab
          have ha' : ∀ᶠ n in (U : Filter ℕ), fa n ≠ 0 := germ_ne_zero_iff.mp ha
          have hb' : ∀ᶠ n in (U : Filter ℕ), fb n ≠ 0 := germ_ne_zero_iff.mp hb
          have hev := (hcop.and ha').and hb'
          classical
          let P := fun n => IsCoprime (fa n) (fb n) ∧ fa n ≠ 0 ∧ fb n ≠ 0
          let wit : ∀ n, P n → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := fun n hn =>
            let h1 := exp24_witness_int (fa n) (fb n) hn.1 hn.2.1 hn.2.2
            (h1.choose,
             h1.choose_spec.choose,
             h1.choose_spec.choose_spec.choose,
             h1.choose_spec.choose_spec.choose_spec.choose,
             h1.choose_spec.choose_spec.choose_spec.choose_spec.choose,
             h1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
             h1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
             h1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose)
          let get : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := fun n =>
            if h : P n then wit n h else (0, 0, 0, 0, 0, 0, 0, 0)
          let c : R := ((fun n => (get n).1) : R)
          let d : R := ((fun n => (get n).2.1) : R)
          let b' : R := ((fun n => (get n).2.2.1) : R)
          let d₂ : R := ((fun n => (get n).2.2.2.1) : R)
          let f₁ : R := ((fun n => (get n).2.2.2.2.1) : R)
          let g₁ : R := ((fun n => (get n).2.2.2.2.2.1) : R)
          let f₂ : R := ((fun n => (get n).2.2.2.2.2.2.1) : R)
          let g₂ : R := ((fun n => (get n).2.2.2.2.2.2.2) : R)
          have hP : ∀ᶠ n in (U : Filter ℕ), P n := hev.mono fun n ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
          have hspec : ∀ᶠ n in (U : Filter ℕ),
              let w := get n
              fa n * w.2.1 - fb n * w.1 = 1 ∧
              fa n * w.2.2.2.1 - w.2.2.1 * w.1 = 1 ∧
              (w.2.2.2.2.1 + w.2.2.2.2.2.1 * fa n) * (w.2.2.2.2.1 + w.2.2.2.2.2.1 * w.2.1) -
                (w.2.2.2.2.2.1 * fb n) * (w.2.2.2.2.2.1 * w.1) = 1 ∧
              (w.2.2.2.2.2.2.1 + w.2.2.2.2.2.2.2 * fa n) * (w.2.2.2.2.2.2.1 + w.2.2.2.2.2.2.2 * w.2.2.2.1) -
                (w.2.2.2.2.2.2.2 * w.2.2.1) * (w.2.2.2.2.2.2.2 * w.1) = 1 ∧
              fb n ∣ (w.2.2.2.2.1 + w.2.2.2.2.2.1 * fa n - 1) ∧
              w.2.2.1 ∣ (w.2.2.2.2.2.2.1 + w.2.2.2.2.2.2.2 * fa n - 1) ∧
              w.1 ∣ ((w.2.2.2.2.1 + w.2.2.2.2.2.1 * fa n) ^ 2 -
                (fa n) ^ 24 * (w.2.2.2.2.2.2.1 + w.2.2.2.2.2.2.2 * fa n) ^ 2) :=
            hP.mono fun n hn => by
              simp only [get, dif_pos hn, wit]
              exact (exp24_witness_int (fa n) (fb n) hn.1 hn.2.1 hn.2.2).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
          have hdet1 : (fa : R) * d - (fb : R) * c = 1 := by
            simp only [c, d, germ_mul, germ_sub, ← germ_one, germ_coe_eq]
            exact hspec.mono fun n h => h.1
          have hdet2 : (fa : R) * d₂ - b' * c = 1 := by
            simp only [c, b', d₂, germ_mul, germ_sub, ← germ_one, germ_coe_eq]
            exact hspec.mono fun n h => h.2.1
          have hdetN1 : (f₁ + g₁ * (fa : R)) * (f₁ + g₁ * d) - (g₁ * (fb : R)) * (g₁ * c) = 1 := by
            simp only [c, d, f₁, g₁, germ_mul, germ_add, germ_sub, ← germ_one, germ_coe_eq]
            exact hspec.mono fun n h => h.2.2.1
          have hdetN2 : (f₂ + g₂ * (fa : R)) * (f₂ + g₂ * d₂) - (g₂ * b') * (g₂ * c) = 1 := by
            simp only [c, b', d₂, f₂, g₂, germ_mul, germ_add, germ_sub, ← germ_one, germ_coe_eq]
            exact hspec.mono fun n h => h.2.2.2.1
          have hbdvd1 : (fb : R) ∣ (f₁ + g₁ * (fa : R) - 1) := by
            simp only [f₁, g₁, germ_mul, germ_add, ← germ_one, germ_sub, germ_dvd_iff]
            exact hspec.mono fun n h => h.2.2.2.2.1
          have hbdvd2 : b' ∣ (f₂ + g₂ * (fa : R) - 1) := by
            simp only [b', f₂, g₂, germ_mul, germ_add, ← germ_one, germ_sub, germ_dvd_iff]
            exact hspec.mono fun n h => h.2.2.2.2.2.1
          have hcdvd : c ∣ ((f₁ + g₁ * (fa : R)) ^ 2 - (fa : R) ^ 24 * (f₂ + g₂ * (fa : R)) ^ 2) := by
            simp only [c, f₁, g₁, f₂, g₂, germ_mul, germ_add, germ_pow, germ_sub, germ_dvd_iff]
            exact hspec.mono fun n h => h.2.2.2.2.2.2
          have hac : IsCoprime (fa : R) c := ⟨d, -(fb : R), by linear_combination hdet1⟩
          have hcop_y2' : IsCoprime (f₂ + g₂ * (fa : R)) c :=
            ⟨f₂ + g₂ * d₂, -(g₂ * b' * g₂), by linear_combination hdetN2⟩
          have hcop_y2 : IsCoprime ((f₂ + g₂ * (fa : R)) ^ 2) c := hcop_y2'.pow_left
          have hcop_y1' : IsCoprime (f₁ + g₁ * (fa : R)) c :=
            ⟨f₁ + g₁ * d, -(g₁ * (fb : R) * g₁), by linear_combination hdetN1⟩
          have hcop_y1 : IsCoprime ((f₁ + g₁ * (fa : R)) ^ 2) c := hcop_y1'.pow_left
          have hsq1 := men_centralizer_sq hdet1 hdetN1 hbdvd1 hcop_y1
          have hsq2 := men_centralizer_sq hdet2 hdetN2 hbdvd2 hcop_y2
          have hpow24 : (men (fa : R) c hac) ^ 24 = 1 := by
            calc (men (fa : R) c hac) ^ 24
                = men ((fa : R) ^ 24) c hac.pow_left := (men_pow_left hac 24).symm
              _ = men ((fa : R) ^ 24) c hac.pow_left *
                    men ((f₂ + g₂ * (fa : R)) ^ 2) c hcop_y2 := by rw [hsq2, mul_one]
              _ = men ((fa : R) ^ 24 * (f₂ + g₂ * (fa : R)) ^ 2) c
                    (hac.pow_left.mul_left hcop_y2) := men_mul_left hac.pow_left hcop_y2
              _ = men ((f₁ + g₁ * (fa : R)) ^ 2) c hcop_y1 :=
                    (men_eq_of_dvd_left hcdvd (hac.pow_left.mul_left hcop_y2) hcop_y1).symm
              _ = 1 := hsq1
          have hinv : men (fa : R) c hac = (men (fa : R) (fb : R) hab)⁻¹ :=
            men_inv_of_det hdet1 hab hac
          rw [hinv, inv_pow, inv_eq_one] at hpow24
          exact hpow24

end Exponent24

section QuotientBound

/- Dirichlet + cyclic `(ZMod h)ˣ` lemma in `ℤ` for `p = 2`. -/
lemma dirichlet_cyclic_2 (a₁ a₂ y : ℤ) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hy : IsCoprime y (a₁ * a₂)) :
    ∃ h α : ℤ, (a₁ * a₂) ∣ (h - y) ∧ IsCoprime α h ∧ IsCoprime a₁ h ∧ IsCoprime a₂ h ∧
      (h ∣ (a₁ - α ^ 2) ∨ h ∣ (a₂ - α ^ 2) ∨ h ∣ (a₁ * a₂ - α ^ 2)) := by
  let q : ℕ := (a₁ * a₂).natAbs
  have hq : 0 < q := Int.natAbs_pos.mpr (mul_ne_zero ha₁ ha₂)
  have hyq : IsCoprime y (q : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by
      rw [Int.natAbs_natCast]; exact Int.isCoprime_iff_nat_coprime.mp hy)
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq q (Nat.ne_of_gt hq) hyq
  have : Fact p.Prime := ⟨hp_prime⟩
  have ha₁_lt : a₁.natAbs < p := lt_of_le_of_lt
    (by simpa [q, Int.natAbs_mul] using Nat.le_mul_of_pos_right a₁.natAbs (Int.natAbs_pos.mpr ha₂)) hp_gt
  have ha₂_lt : a₂.natAbs < p := lt_of_le_of_lt
    (by simpa [q, Int.natAbs_mul] using Nat.le_mul_of_pos_left a₂.natAbs (Int.natAbs_pos.mpr ha₁)) hp_gt
  have ha₁_cop : IsCoprime a₁ (p : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact (hp_prime.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha₁) h; omega).symm
  have ha₂_cop : IsCoprime a₂ (p : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact (hp_prime.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha₂) h; omega).symm
  have hu₁ : IsUnit (a₁ : ZMod p) := (ZMod.coe_int_isUnit_iff_isCoprime a₁ p).mpr ha₁_cop.symm
  have hu₂ : IsUnit (a₂ : ZMod p) := (ZMod.coe_int_isUnit_iff_isCoprime a₂ p).mpr ha₂_cop.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨k₁, hk₁⟩ := hg hu₁.unit
  obtain ⟨k₂, hk₂⟩ := hg hu₂.unit
  have hdiv_hy : (a₁ * a₂) ∣ ((p : ℤ) - y) :=
    dvd_trans (Int.dvd_natAbs_self (a := a₁ * a₂)) (Int.modEq_iff_dvd.mp hp_mod.symm)
  have hlift_unit : ∀ u : (ZMod p)ˣ, ∃ α : ℤ, IsCoprime α (p : ℤ) ∧ (α : ZMod p) = (u : ZMod p) := by
    intro u
    refine ⟨((u : ZMod p).val : ℤ), ?_, by simp⟩
    have hu_nz : (u : ZMod p) ≠ 0 := Units.ne_zero u
    have hval_pos : 0 < (u : ZMod p).val := Nat.pos_of_ne_zero fun h => hu_nz ((ZMod.val_eq_zero _).mp h)
    have hval_lt : (u : ZMod p).val < p := ZMod.val_lt (u : ZMod p)
    rw [Int.isCoprime_iff_nat_coprime]
    exact (hp_prime.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd hval_pos h; omega).symm
  by_cases h1 : k₁ % 2 = 0
  · obtain ⟨α, hα_cop, hα_eq⟩ := hlift_unit (g ^ (k₁ / 2))
    refine ⟨(p : ℤ), α, hdiv_hy, hα_cop, ha₁_cop, ha₂_cop, Or.inl ?_⟩
    have hu : hu₁.unit = (g ^ (k₁ / 2)) ^ 2 := by
      rw [← hk₁, ← zpow_natCast, ← _root_.zpow_mul]
      congr 1; omega
    have hmod : (a₁ : ZMod p) = ((α ^ 2 : ℤ) : ZMod p) := by
      push_cast
      rw [hα_eq, ← Units.val_pow_eq_pow_val, ← hu, IsUnit.unit_spec]
    exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod).symm
  · by_cases h2 : k₂ % 2 = 0
    · obtain ⟨α, hα_cop, hα_eq⟩ := hlift_unit (g ^ (k₂ / 2))
      refine ⟨(p : ℤ), α, hdiv_hy, hα_cop, ha₁_cop, ha₂_cop, Or.inr (Or.inl ?_)⟩
      have hu : hu₂.unit = (g ^ (k₂ / 2)) ^ 2 := by
        rw [← hk₂, ← zpow_natCast, ← _root_.zpow_mul]
        congr 1; omega
      have hmod : (a₂ : ZMod p) = ((α ^ 2 : ℤ) : ZMod p) := by
        push_cast
        rw [hα_eq, ← Units.val_pow_eq_pow_val, ← hu, IsUnit.unit_spec]
      exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod).symm
    · obtain ⟨α, hα_cop, hα_eq⟩ := hlift_unit (g ^ ((k₁ + k₂) / 2))
      refine ⟨(p : ℤ), α, hdiv_hy, hα_cop, ha₁_cop, ha₂_cop, Or.inr (Or.inr ?_)⟩
      have hu : hu₁.unit * hu₂.unit = (g ^ ((k₁ + k₂) / 2)) ^ 2 := by
        rw [← hk₁, ← hk₂, ← _root_.zpow_add, ← zpow_natCast, ← _root_.zpow_mul]
        congr 1; omega
      have hmod : ((a₁ * a₂ : ℤ) : ZMod p) = ((α ^ 2 : ℤ) : ZMod p) := by
        push_cast
        rw [hα_eq, ← Units.val_pow_eq_pow_val, ← hu, Units.val_mul,
          IsUnit.unit_spec, IsUnit.unit_spec]
      exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod).symm

/- Dirichlet + cyclic `(ZMod h)ˣ` lemma in `ℤ` for `p = 3`. -/
lemma dirichlet_cyclic_3 (a₁ a₂ y : ℤ) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hy : IsCoprime y (a₁ * a₂)) :
    ∃ h α : ℤ, (a₁ * a₂) ∣ (h - y) ∧ IsCoprime α h ∧ IsCoprime a₁ h ∧ IsCoprime a₂ h ∧
      (h ∣ (a₁ - α ^ 3) ∨ h ∣ (a₂ - α ^ 3) ∨ h ∣ (a₁ * a₂ - α ^ 3) ∨ h ∣ (a₁ * a₂ ^ 2 - α ^ 3)) := by
  let q : ℕ := (a₁ * a₂).natAbs
  have hq : 0 < q := Int.natAbs_pos.mpr (mul_ne_zero ha₁ ha₂)
  have hyq : IsCoprime y (q : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by
      rw [Int.natAbs_natCast]; exact Int.isCoprime_iff_nat_coprime.mp hy)
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq q (Nat.ne_of_gt hq) hyq
  have : Fact p.Prime := ⟨hp_prime⟩
  have ha₁_lt : a₁.natAbs < p := lt_of_le_of_lt
    (by simpa [q, Int.natAbs_mul] using Nat.le_mul_of_pos_right a₁.natAbs (Int.natAbs_pos.mpr ha₂)) hp_gt
  have ha₂_lt : a₂.natAbs < p := lt_of_le_of_lt
    (by simpa [q, Int.natAbs_mul] using Nat.le_mul_of_pos_left a₂.natAbs (Int.natAbs_pos.mpr ha₁)) hp_gt
  have ha₁_cop : IsCoprime a₁ (p : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact (hp_prime.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha₁) h; omega).symm
  have ha₂_cop : IsCoprime a₂ (p : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact (hp_prime.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha₂) h; omega).symm
  have hu₁ : IsUnit (a₁ : ZMod p) := (ZMod.coe_int_isUnit_iff_isCoprime a₁ p).mpr ha₁_cop.symm
  have hu₂ : IsUnit (a₂ : ZMod p) := (ZMod.coe_int_isUnit_iff_isCoprime a₂ p).mpr ha₂_cop.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨k₁, hk₁⟩ := hg hu₁.unit
  obtain ⟨k₂, hk₂⟩ := hg hu₂.unit
  have hdiv_hy : (a₁ * a₂) ∣ ((p : ℤ) - y) :=
    dvd_trans (Int.dvd_natAbs_self (a := a₁ * a₂)) (Int.modEq_iff_dvd.mp hp_mod.symm)
  have hlift_unit : ∀ u : (ZMod p)ˣ, ∃ α : ℤ, IsCoprime α (p : ℤ) ∧ (α : ZMod p) = (u : ZMod p) := by
    intro u
    refine ⟨((u : ZMod p).val : ℤ), ?_, by simp⟩
    have hu_nz : (u : ZMod p) ≠ 0 := Units.ne_zero u
    have hval_pos : 0 < (u : ZMod p).val := Nat.pos_of_ne_zero fun h => hu_nz ((ZMod.val_eq_zero _).mp h)
    have hval_lt : (u : ZMod p).val < p := ZMod.val_lt (u : ZMod p)
    rw [Int.isCoprime_iff_nat_coprime]
    exact (hp_prime.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd hval_pos h; omega).symm
  by_cases h1 : k₁ % 3 = 0
  · obtain ⟨α, hα_cop, hα_eq⟩ := hlift_unit (g ^ (k₁ / 3))
    refine ⟨(p : ℤ), α, hdiv_hy, hα_cop, ha₁_cop, ha₂_cop, Or.inl ?_⟩
    have hu : hu₁.unit = (g ^ (k₁ / 3)) ^ 3 := by
      rw [← hk₁, ← zpow_natCast, ← _root_.zpow_mul]
      congr 1; omega
    have hmod : (a₁ : ZMod p) = ((α ^ 3 : ℤ) : ZMod p) := by
      push_cast
      rw [hα_eq, ← Units.val_pow_eq_pow_val, ← hu, IsUnit.unit_spec]
    exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod).symm
  · by_cases h2 : k₂ % 3 = 0
    · obtain ⟨α, hα_cop, hα_eq⟩ := hlift_unit (g ^ (k₂ / 3))
      refine ⟨(p : ℤ), α, hdiv_hy, hα_cop, ha₁_cop, ha₂_cop, Or.inr (Or.inl ?_)⟩
      have hu : hu₂.unit = (g ^ (k₂ / 3)) ^ 3 := by
        rw [← hk₂, ← zpow_natCast, ← _root_.zpow_mul]
        congr 1; omega
      have hmod : (a₂ : ZMod p) = ((α ^ 3 : ℤ) : ZMod p) := by
        push_cast
        rw [hα_eq, ← Units.val_pow_eq_pow_val, ← hu, IsUnit.unit_spec]
      exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod).symm
    · by_cases h3 : (k₁ + k₂) % 3 = 0
      · obtain ⟨α, hα_cop, hα_eq⟩ := hlift_unit (g ^ ((k₁ + k₂) / 3))
        refine ⟨(p : ℤ), α, hdiv_hy, hα_cop, ha₁_cop, ha₂_cop, Or.inr (Or.inr (Or.inl ?_))⟩
        have hu : hu₁.unit * hu₂.unit = (g ^ ((k₁ + k₂) / 3)) ^ 3 := by
          rw [← hk₁, ← hk₂, ← _root_.zpow_add, ← zpow_natCast, ← _root_.zpow_mul]
          congr 1; omega
        have hmod : ((a₁ * a₂ : ℤ) : ZMod p) = ((α ^ 3 : ℤ) : ZMod p) := by
          push_cast
          rw [hα_eq, ← Units.val_pow_eq_pow_val, ← hu, Units.val_mul,
            IsUnit.unit_spec, IsUnit.unit_spec]
        exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod).symm
      · obtain ⟨α, hα_cop, hα_eq⟩ := hlift_unit (g ^ ((k₁ + 2 * k₂) / 3))
        refine ⟨(p : ℤ), α, hdiv_hy, hα_cop, ha₁_cop, ha₂_cop, Or.inr (Or.inr (Or.inr ?_))⟩
        have hu : hu₁.unit * hu₂.unit ^ 2 = (g ^ ((k₁ + 2 * k₂) / 3)) ^ 3 := by
          rw [← hk₁, ← hk₂, ← zpow_natCast (g ^ k₂) 2, ← _root_.zpow_mul, ← _root_.zpow_add,
            ← zpow_natCast, ← _root_.zpow_mul]
          congr 1
          have hr1 : k₁ % 3 = 1 ∨ k₁ % 3 = 2 := by omega
          have hr2 : k₂ % 3 = 1 ∨ k₂ % 3 = 2 := by omega
          rcases hr1 with h1' | h1' <;> rcases hr2 with h2' | h2' <;> omega
        have hmod : ((a₁ * a₂ ^ 2 : ℤ) : ZMod p) = ((α ^ 3 : ℤ) : ZMod p) := by
          push_cast
          rw [hα_eq, ← Units.val_pow_eq_pow_val, ← hu, Units.val_mul,
            Units.val_pow_eq_pow_val, IsUnit.unit_spec, IsUnit.unit_spec]
        exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod).symm

/- Common-numerator Mennicke representation of any two non-trivial elements of `C`. -/
lemma pair_common_num (x₁ x₂ : C) (hx₁ : x₁ ≠ 1) (hx₂ : x₂ ≠ 1) :
    ∃ (a₁ a₂ y : R) (h₁ : IsCoprime a₁ y) (h₂ : IsCoprime a₂ y),
      a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ x₁ = men a₁ y h₁ ∧ x₂ = men a₂ y h₂ := by
  obtain ⟨a₁, b₁, h₁, rfl⟩ := exists_men_eq x₁
  obtain ⟨a₂, b₂, h₂, rfl⟩ := exists_men_eq x₂
  have ha₁ : a₁ ≠ 0 := by
    intro h0; subst h0
    obtain ⟨u, v, huv⟩ := id h₁
    simp only [mul_zero, zero_add] at huv
    exact hx₁ (men_unit_right 0 (isUnit_iff_exists_inv.mpr ⟨v, by rw [mul_comm]; exact huv⟩).unit h₁)
  obtain ⟨t, ht⟩ := sr1_R a₂ b₂ a₁ h₂ ha₁
  let a₂' := a₂ + t * b₂
  have h₂' : IsCoprime a₂' b₂ := by simpa [a₂', add_comm] using h₂.add_mul_left_left t
  have hx₂_eq : men a₂ b₂ h₂ = men a₂' b₂ h₂' := (men_add_left t h₂ h₂').symm
  have ha₂' : a₂' ≠ 0 := by
    intro h0
    rw [hx₂_eq] at hx₂
    have h₂'' : IsCoprime (0 : R) b₂ := by rwa [h0] at h₂'
    obtain ⟨u, v, huv⟩ := id h₂''
    simp only [mul_zero, zero_add] at huv
    have h1 := men_unit_right 0 (isUnit_iff_exists_inv.mpr ⟨v, by rw [mul_comm]; exact huv⟩).unit h₂''
    exact hx₂ (by simpa [h0] using h1)
  obtain ⟨u, v, huv⟩ := ht.symm
  let y : R := b₂ * (u * a₁) + b₁ * (v * a₂')
  have hy1 : a₁ ∣ (y - b₁) := ⟨(b₂ - b₁) * u, by
    have hv : v * a₂' = 1 - u * a₁ := by linear_combination huv
    calc y - b₁ = b₂ * (u * a₁) + b₁ * (v * a₂') - b₁ := rfl
      _ = b₂ * (u * a₁) + b₁ * (1 - u * a₁) - b₁ := by rw [hv]
      _ = a₁ * ((b₂ - b₁) * u) := by ring⟩
  have hy2 : a₂' ∣ (y - b₂) := ⟨(b₁ - b₂) * v, by
    have hu : u * a₁ = 1 - v * a₂' := by linear_combination huv
    calc y - b₂ = b₂ * (u * a₁) + b₁ * (v * a₂') - b₂ := rfl
      _ = b₂ * (1 - v * a₂') + b₁ * (v * a₂') - b₂ := by rw [hu]
      _ = a₂' * ((b₁ - b₂) * v) := by ring⟩
  have hcop1 : IsCoprime a₁ y := by
    rcases hy1 with ⟨k, hk⟩
    have : y = b₁ + k * a₁ := by linear_combination hk
    rw [this]; exact h₁.add_mul_right_right k
  have hcop2 : IsCoprime a₂' y := by
    rcases hy2 with ⟨k, hk⟩
    have : y = b₂ + k * a₂' := by linear_combination hk
    rw [this]; exact h₂'.add_mul_right_right k
  exact ⟨a₁, a₂', y, hcop1, hcop2, ha₁, ha₂',
    (men_eq_of_dvd_right hy1 h₁ hcop1).symm,
    hx₂_eq.trans (men_eq_of_dvd_right hy2 h₂' hcop2).symm⟩

/- For any two `x₁, x₂ : C`, one of `x₁, x₂, x₁ * x₂` is a square. -/
lemma C_mod_sq (x₁ x₂ : C) :
    (∃ w : C, x₁ = w ^ 2) ∨ (∃ w : C, x₂ = w ^ 2) ∨ (∃ w : C, x₁ * x₂ = w ^ 2) := by
  by_cases hx₁ : x₁ = 1
  · exact Or.inl ⟨1, by simp [hx₁]⟩
  by_cases hx₂ : x₂ = 1
  · exact Or.inr (Or.inl ⟨1, by simp [hx₂]⟩)
  obtain ⟨a₁, a₂, y, h₁, h₂, ha₁, ha₂, rfl, rfl⟩ := pair_common_num x₁ x₂ hx₁ hx₂
  have hy_prod : IsCoprime y (a₁ * a₂) := h₁.symm.mul_right h₂.symm
  induction a₁ using Filter.Germ.inductionOn with
  | h f₁ =>
    induction a₂ using Filter.Germ.inductionOn with
    | h f₂ =>
      induction y using Filter.Germ.inductionOn with
      | h fy =>
        have hev1 : ∀ᶠ n in (U : Filter ℕ), f₁ n ≠ 0 := germ_ne_zero_iff.mp ha₁
        have hev2 : ∀ᶠ n in (U : Filter ℕ), f₂ n ≠ 0 := germ_ne_zero_iff.mp ha₂
        have hev3 : ∀ᶠ n in (U : Filter ℕ), IsCoprime (fy n) (f₁ n * f₂ n) := by
          rw [germ_mul, germ_isCoprime_iff] at hy_prod
          exact hy_prod
        classical
        let P := fun n => f₁ n ≠ 0 ∧ f₂ n ≠ 0 ∧ IsCoprime (fy n) (f₁ n * f₂ n)
        have hP : ∀ᶠ n in (U : Filter ℕ), P n :=
          ((hev1.and hev2).and hev3).mono fun n ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
        let fh : ℕ → ℤ := fun n =>
          if h : P n then (dirichlet_cyclic_2 (f₁ n) (f₂ n) (fy n) h.1 h.2.1 h.2.2).choose else 1
        let fα : ℕ → ℤ := fun n =>
          if h : P n then (dirichlet_cyclic_2 (f₁ n) (f₂ n) (fy n) h.1 h.2.1 h.2.2).choose_spec.choose else 1
        let h : R := (fh : R)
        let α : R := (fα : R)
        have hspec : ∀ᶠ n in (U : Filter ℕ),
            (f₁ n * f₂ n) ∣ (fh n - fy n) ∧
            IsCoprime (fα n) (fh n) ∧ IsCoprime (f₁ n) (fh n) ∧ IsCoprime (f₂ n) (fh n) ∧
            (fh n ∣ (f₁ n - (fα n) ^ 2) ∨ fh n ∣ (f₂ n - (fα n) ^ 2) ∨
              fh n ∣ (f₁ n * f₂ n - (fα n) ^ 2)) :=
          hP.mono fun n hn => by
            simp only [fh, fα, dif_pos hn]
            exact (dirichlet_cyclic_2 (f₁ n) (f₂ n) (fy n) hn.1 hn.2.1 hn.2.2).choose_spec.choose_spec
        have hdiv_prod : ((f₁ : R) * (f₂ : R)) ∣ (h - (fy : R)) := by
          simp only [h, germ_mul, germ_sub, germ_dvd_iff]
          exact hspec.mono fun n hn => hn.1
        have hcop_α : IsCoprime α h := germ_isCoprime_iff.mpr (hspec.mono fun n hn => hn.2.1)
        have hcop_1 : IsCoprime (f₁ : R) h := germ_isCoprime_iff.mpr (hspec.mono fun n hn => hn.2.2.1)
        have hcop_2 : IsCoprime (f₂ : R) h := germ_isCoprime_iff.mpr (hspec.mono fun n hn => hn.2.2.2.1)
        have hm1 : men (f₁ : R) (fy : R) h₁ = men (f₁ : R) h hcop_1 :=
          (men_eq_of_dvd_right (dvd_trans (dvd_mul_right _ _) hdiv_prod) h₁ hcop_1).symm
        have hm2 : men (f₂ : R) (fy : R) h₂ = men (f₂ : R) h hcop_2 :=
          (men_eq_of_dvd_right (dvd_trans (dvd_mul_left _ _) hdiv_prod) h₂ hcop_2).symm
        have hdisj : ∀ᶠ n in (U : Filter ℕ),
            fh n ∣ (f₁ n - (fα n) ^ 2) ∨ fh n ∣ (f₂ n - (fα n) ^ 2) ∨
              fh n ∣ (f₁ n * f₂ n - (fα n) ^ 2) :=
          hspec.mono fun n hn => hn.2.2.2.2
        rw [U.eventually_or, U.eventually_or] at hdisj
        rcases hdisj with hd1 | hd2 | hd3
        · left
          refine ⟨men α h hcop_α, ?_⟩
          rw [hm1, ← men_pow_left hcop_α 2]
          have hd1' : h ∣ ((f₁ : R) - α ^ 2) := by
            simp only [h, α, germ_pow, germ_sub, germ_dvd_iff]; exact hd1
          exact men_eq_of_dvd_left hd1' hcop_α.pow_left hcop_1
        · right; left
          refine ⟨men α h hcop_α, ?_⟩
          rw [hm2, ← men_pow_left hcop_α 2]
          have hd2' : h ∣ ((f₂ : R) - α ^ 2) := by
            simp only [h, α, germ_pow, germ_sub, germ_dvd_iff]; exact hd2
          exact men_eq_of_dvd_left hd2' hcop_α.pow_left hcop_2
        · right; right
          refine ⟨men α h hcop_α, ?_⟩
          rw [hm1, hm2, men_mul_left hcop_1 hcop_2, ← men_pow_left hcop_α 2]
          have hd3' : h ∣ ((f₁ : R) * (f₂ : R) - α ^ 2) := by
            simp only [h, α, germ_mul, germ_pow, germ_sub, germ_dvd_iff]; exact hd3
          exact men_eq_of_dvd_left hd3' hcop_α.pow_left (hcop_1.mul_left hcop_2)

/- For any two `x₁, x₂ : C`, one of `x₁, x₂, x₁ * x₂, x₁ * x₂ ^ 2` is a cube. -/
lemma C_mod_cube (x₁ x₂ : C) :
    (∃ w : C, x₁ = w ^ 3) ∨ (∃ w : C, x₂ = w ^ 3) ∨
      (∃ w : C, x₁ * x₂ = w ^ 3) ∨ (∃ w : C, x₁ * x₂ ^ 2 = w ^ 3) := by
  by_cases hx₁ : x₁ = 1
  · exact Or.inl ⟨1, by simp [hx₁]⟩
  by_cases hx₂ : x₂ = 1
  · exact Or.inr (Or.inl ⟨1, by simp [hx₂]⟩)
  obtain ⟨a₁, a₂, y, h₁, h₂, ha₁, ha₂, rfl, rfl⟩ := pair_common_num x₁ x₂ hx₁ hx₂
  have hy_prod : IsCoprime y (a₁ * a₂) := h₁.symm.mul_right h₂.symm
  induction a₁ using Filter.Germ.inductionOn with
  | h f₁ =>
    induction a₂ using Filter.Germ.inductionOn with
    | h f₂ =>
      induction y using Filter.Germ.inductionOn with
      | h fy =>
        have hev1 : ∀ᶠ n in (U : Filter ℕ), f₁ n ≠ 0 := germ_ne_zero_iff.mp ha₁
        have hev2 : ∀ᶠ n in (U : Filter ℕ), f₂ n ≠ 0 := germ_ne_zero_iff.mp ha₂
        have hev3 : ∀ᶠ n in (U : Filter ℕ), IsCoprime (fy n) (f₁ n * f₂ n) := by
          rw [germ_mul, germ_isCoprime_iff] at hy_prod
          exact hy_prod
        classical
        let P := fun n => f₁ n ≠ 0 ∧ f₂ n ≠ 0 ∧ IsCoprime (fy n) (f₁ n * f₂ n)
        have hP : ∀ᶠ n in (U : Filter ℕ), P n :=
          ((hev1.and hev2).and hev3).mono fun n ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
        let fh : ℕ → ℤ := fun n =>
          if h : P n then (dirichlet_cyclic_3 (f₁ n) (f₂ n) (fy n) h.1 h.2.1 h.2.2).choose else 1
        let fα : ℕ → ℤ := fun n =>
          if h : P n then (dirichlet_cyclic_3 (f₁ n) (f₂ n) (fy n) h.1 h.2.1 h.2.2).choose_spec.choose else 1
        let h : R := (fh : R)
        let α : R := (fα : R)
        have hspec : ∀ᶠ n in (U : Filter ℕ),
            (f₁ n * f₂ n) ∣ (fh n - fy n) ∧
            IsCoprime (fα n) (fh n) ∧ IsCoprime (f₁ n) (fh n) ∧ IsCoprime (f₂ n) (fh n) ∧
            (fh n ∣ (f₁ n - (fα n) ^ 3) ∨ fh n ∣ (f₂ n - (fα n) ^ 3) ∨
              fh n ∣ (f₁ n * f₂ n - (fα n) ^ 3) ∨ fh n ∣ (f₁ n * (f₂ n) ^ 2 - (fα n) ^ 3)) :=
          hP.mono fun n hn => by
            simp only [fh, fα, dif_pos hn]
            exact (dirichlet_cyclic_3 (f₁ n) (f₂ n) (fy n) hn.1 hn.2.1 hn.2.2).choose_spec.choose_spec
        have hdiv_prod : ((f₁ : R) * (f₂ : R)) ∣ (h - (fy : R)) := by
          simp only [h, germ_mul, germ_sub, germ_dvd_iff]
          exact hspec.mono fun n hn => hn.1
        have hcop_α : IsCoprime α h := germ_isCoprime_iff.mpr (hspec.mono fun n hn => hn.2.1)
        have hcop_1 : IsCoprime (f₁ : R) h := germ_isCoprime_iff.mpr (hspec.mono fun n hn => hn.2.2.1)
        have hcop_2 : IsCoprime (f₂ : R) h := germ_isCoprime_iff.mpr (hspec.mono fun n hn => hn.2.2.2.1)
        have hm1 : men (f₁ : R) (fy : R) h₁ = men (f₁ : R) h hcop_1 :=
          (men_eq_of_dvd_right (dvd_trans (dvd_mul_right _ _) hdiv_prod) h₁ hcop_1).symm
        have hm2 : men (f₂ : R) (fy : R) h₂ = men (f₂ : R) h hcop_2 :=
          (men_eq_of_dvd_right (dvd_trans (dvd_mul_left _ _) hdiv_prod) h₂ hcop_2).symm
        have hdisj : ∀ᶠ n in (U : Filter ℕ),
            fh n ∣ (f₁ n - (fα n) ^ 3) ∨ fh n ∣ (f₂ n - (fα n) ^ 3) ∨
              fh n ∣ (f₁ n * f₂ n - (fα n) ^ 3) ∨ fh n ∣ (f₁ n * (f₂ n) ^ 2 - (fα n) ^ 3) :=
          hspec.mono fun n hn => hn.2.2.2.2
        rw [U.eventually_or, U.eventually_or, U.eventually_or] at hdisj
        rcases hdisj with hd1 | hd2 | hd3 | hd4
        · left
          refine ⟨men α h hcop_α, ?_⟩
          rw [hm1, ← men_pow_left hcop_α 3]
          have hd1' : h ∣ ((f₁ : R) - α ^ 3) := by
            simp only [h, α, germ_pow, germ_sub, germ_dvd_iff]; exact hd1
          exact men_eq_of_dvd_left hd1' hcop_α.pow_left hcop_1
        · right; left
          refine ⟨men α h hcop_α, ?_⟩
          rw [hm2, ← men_pow_left hcop_α 3]
          have hd2' : h ∣ ((f₂ : R) - α ^ 3) := by
            simp only [h, α, germ_pow, germ_sub, germ_dvd_iff]; exact hd2
          exact men_eq_of_dvd_left hd2' hcop_α.pow_left hcop_2
        · right; right; left
          refine ⟨men α h hcop_α, ?_⟩
          rw [hm1, hm2, men_mul_left hcop_1 hcop_2, ← men_pow_left hcop_α 3]
          have hd3' : h ∣ ((f₁ : R) * (f₂ : R) - α ^ 3) := by
            simp only [h, α, germ_mul, germ_pow, germ_sub, germ_dvd_iff]; exact hd3
          exact men_eq_of_dvd_left hd3' hcop_α.pow_left (hcop_1.mul_left hcop_2)
        · right; right; right
          refine ⟨men α h hcop_α, ?_⟩
          rw [hm1, hm2, ← men_pow_left hcop_2 2, men_mul_left hcop_1 hcop_2.pow_left,
            ← men_pow_left hcop_α 3]
          have hd4' : h ∣ ((f₁ : R) * (f₂ : R) ^ 2 - α ^ 3) := by
            simp only [h, α, germ_mul, germ_pow, germ_sub, germ_dvd_iff]; exact hd4
          exact men_eq_of_dvd_left hd4' hcop_α.pow_left
            (hcop_1.mul_left hcop_2.pow_left)

/- Abstract finite-quotient surjection for any abelian group of exponent dividing 24. -/
lemma surj_fin24_of_commGroup {G : Type*} [CommGroup G]
    (h24 : ∀ x : G, x ^ 24 = 1)
    (hsq : ∀ x₁ x₂ : G, (∃ w : G, x₁ = w ^ 2) ∨ (∃ w : G, x₂ = w ^ 2) ∨ (∃ w : G, x₁ * x₂ = w ^ 2))
    (hcb : ∀ x₁ x₂ : G, (∃ w : G, x₁ = w ^ 3) ∨ (∃ w : G, x₂ = w ^ 3) ∨
      (∃ w : G, x₁ * x₂ = w ^ 3) ∨ (∃ w : G, x₁ * x₂ ^ 2 = w ^ 3)) :
    ∃ φ : Fin 8 × Fin 3 → G, Function.Surjective φ := by
  have h2 : ∃ u₂ : G, ∀ x : G, ∃ (r : Fin 2) (w : G), x = u₂ ^ (r : ℕ) * w ^ 2 := by
    by_cases hall : ∀ x : G, ∃ w : G, x = w ^ 2
    · refine ⟨1, fun x => ?_⟩
      obtain ⟨w, hw⟩ := hall x
      exact ⟨0, w, by simpa using hw⟩
    · push Not at hall
      obtain ⟨u₂, hu₂⟩ := hall
      refine ⟨u₂, fun x => ?_⟩
      rcases hsq u₂ x with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩
      · exact absurd hw (hu₂ w)
      · exact ⟨0, w, by simpa using hw⟩
      · refine ⟨1, u₂⁻¹ * w, ?_⟩
        rw [show ((1 : Fin 2) : ℕ) = 1 from rfl, pow_one, mul_pow, inv_pow, ← hw]
        group
  have h8 : ∃ u₂ : G, ∀ x : G, ∃ (r : Fin 8) (w : G), x = u₂ ^ (r : ℕ) * w ^ 8 := by
    obtain ⟨u₂, hu₂⟩ := h2
    refine ⟨u₂, fun x => ?_⟩
    obtain ⟨r₀, w₁, hw₁⟩ := hu₂ x
    obtain ⟨r₁, w₂, hw₂⟩ := hu₂ w₁
    obtain ⟨r₂, w₃, hw₃⟩ := hu₂ w₂
    refine ⟨⟨r₀.1 + 2 * r₁.1 + 4 * r₂.1, by omega⟩, w₃, ?_⟩
    rw [hw₁, hw₂, hw₃, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_mul]
    have h1 : u₂ ^ r₀.1 * (u₂ ^ (r₁.1 * 2) * (u₂ ^ (r₂.1 * (2 * 2)) * w₃ ^ (2 * (2 * 2)))) =
        (u₂ ^ r₀.1 * u₂ ^ (r₁.1 * 2) * u₂ ^ (r₂.1 * (2 * 2))) * w₃ ^ 8 := by
      simp only [mul_assoc]
    rw [h1, ← pow_add, ← pow_add]
    congr 2; dsimp only; omega
  have h3 : ∃ u₃ : G, ∀ x : G, ∃ (d : Fin 3) (v : G), x = u₃ ^ (d : ℕ) * v ^ 3 := by
    by_cases hall : ∀ x : G, ∃ w : G, x = w ^ 3
    · refine ⟨1, fun x => ?_⟩
      obtain ⟨w, hw⟩ := hall x
      exact ⟨0, w, by simpa using hw⟩
    · push Not at hall
      obtain ⟨u₃, hu₃⟩ := hall
      refine ⟨u₃, fun x => ?_⟩
      rcases hcb u₃ x with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩
      · exact absurd hw (hu₃ w)
      · exact ⟨0, w, by simpa using hw⟩
      · refine ⟨2, u₃⁻¹ * w, ?_⟩
        rw [show ((2 : Fin 3) : ℕ) = 2 from rfl, mul_pow, inv_pow, ← hw]
        group
      · refine ⟨1, u₃⁻¹ * x⁻¹ * w ^ 2, ?_⟩
        rw [show ((1 : Fin 3) : ℕ) = 1 from rfl, pow_one, mul_pow, mul_pow, inv_pow, inv_pow,
          ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, ← hw, mul_pow, ← pow_mul]
        calc x = (u₃ * (u₃ ^ 3)⁻¹ * u₃ ^ 2) * ((x ^ 3)⁻¹ * x ^ (2 * 2)) := by group
          _ = u₃ * ((u₃ ^ 3)⁻¹ * (x ^ 3)⁻¹ * (u₃ ^ 2 * x ^ (2 * 2))) := by ac_rfl
  obtain ⟨u₂, hu₂⟩ := h8
  obtain ⟨u₃, hu₃⟩ := h3
  refine ⟨fun p => u₂ ^ (p.1 : ℕ) * u₃ ^ (8 * (p.2 : ℕ)), fun x => ?_⟩
  obtain ⟨r, w, hw⟩ := hu₂ x
  obtain ⟨d, v, hv⟩ := hu₃ w
  refine ⟨(r, d), ?_⟩
  rw [hw, hv, mul_pow, ← pow_mul, ← pow_mul, show 3 * 8 = 24 by rfl, h24, mul_one,
    mul_comm (d : ℕ) 8]

lemma C_exists_surj_fin24 : ∃ φ : Fin 8 × Fin 3 → C, Function.Surjective φ := by
  let _ : CommGroup C := { (inferInstance : Group C) with mul_comm := C_mul_comm }
  exact surj_fin24_of_commGroup C_pow_24 C_mod_sq C_mod_cube

end QuotientBound

end CarterKellerSL3

lemma step_H1 : IntegralAffineFixedPoint.H1 :=
  CarterKellerSL3.bounded_gen_of_surj_fin24 CarterKellerSL3.C_exists_surj_fin24
end Child1

section Child2

/-
Relative Property (FH) for the pair consisting of the integral two-dimensional
affine group and its translation lattice. Credit: @AlfredMelson.

The relative spectral-gap argument below is from the merged Green100 part ii
proof by @zzzfu411 (commit 31c74f617). We apply it to the two standard integral
shears. For a Hilbert cocycle c, its orbit defines the positive semidefinite
kernel exp(-t ||c(g)-c(h)||²). Its cyclic representation turns the spectral
gap into an inequality for Gaussian displacements. Taking the right derivative
at zero bounds the original cocycle uniformly on all translations.
-/

/- Relative spectral gap, excerpted from the proof of Green100.green_100.parts.ii.R1.H2.R1.H2.R1.H2.R1.H2 by @zzzfu411 (commit 31c74f617). -/
namespace Green100H2

open Filter Matrix Finset
open scoped Topology ComplexOrder BigOperators Matrix InnerProductSpace commutatorElement

noncomputable section

/- 1. Unitary representations, invariant subspaces, and spectral gap -/

section AbstractGap

lemma hasOrthProj_of_isClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {K : Submodule ℂ V} (hK : IsClosed (K : Set V)) :
    K.HasOrthogonalProjection := by
  have : CompleteSpace K := hK.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace K

lemma rep_mul {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (g h : Γ) (v : V) : π (g * h) v = π g (π h v) := by
  rw [map_mul]; rfl

lemma rep_one {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (v : V) : π 1 v = v := by
  rw [map_one]; rfl

lemma rep_inv_mul {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (g : Γ) (v : V) : π g⁻¹ (π g v) = v := by
  rw [← rep_mul, inv_mul_cancel, rep_one]

lemma rep_mul_inv {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (g : Γ) (v : V) : π g (π g⁻¹ v) = v := by
  rw [← rep_mul, mul_inv_cancel, rep_one]

lemma rep_inner_inv {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (g : Γ) (u v : V) : ⟪u, π g v⟫_ℂ = ⟪π g⁻¹ u, v⟫_ℂ := by
  have := (π g⁻¹).inner_map_map u (π g v)
  rw [rep_inv_mul] at this
  exact this.symm

/-- The closed subspace of vectors fixed by a subgroup `H` under a unitary representation `π`. -/
def invSubspace {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (H : Subgroup Γ) : Submodule ℂ V where
  carrier := {v : V | ∀ g ∈ H, π g v = v}
  add_mem' {u v} hu hv g hg := by rw [map_add, hu g hg, hv g hg]
  zero_mem' g _ := map_zero _
  smul_mem' c {v} hv g hg := by rw [map_smul, hv g hg]

lemma mem_invSubspace {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : Γ →* V ≃ₗᵢ[ℂ] V} {H : Subgroup Γ} {v : V} :
    v ∈ invSubspace π H ↔ ∀ g ∈ H, π g v = v := Iff.rfl

lemma isClosed_invSubspace {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (H : Subgroup Γ) : IsClosed (invSubspace π H : Set V) := by
  have h : (invSubspace π H : Set V) = ⋂ g ∈ H, {v : V | π g v = v} := by
    ext v; simp [invSubspace]
  rw [h]
  exact isClosed_biInter fun g _ => isClosed_eq (π g).continuous continuous_id

instance instHasOrthogonalProjection_invSubspace {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (H : Subgroup Γ) :
    (invSubspace π H).HasOrthogonalProjection :=
  hasOrthProj_of_isClosed (isClosed_invSubspace π H)

lemma invSubspace_anti {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {H K : Subgroup Γ} (hHK : H ≤ K) :
    invSubspace π K ≤ invSubspace π H :=
  fun _ hv g hg => hv g (hHK hg)

lemma invSubspace_closure {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (S : Set Γ) {v : V} :
    v ∈ invSubspace π (Subgroup.closure S) ↔ ∀ s ∈ S, π s v = v := by
  refine ⟨fun h s hs => h s (Subgroup.subset_closure hs), fun h g hg => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul]; exact (congrArg (π x) hy).trans hx
  | inv x _ hx =>
    have := congrArg (π x⁻¹) hx
    rw [← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.mul_def, ← map_mul,
      inv_mul_cancel, map_one] at this
    exact this.symm

lemma invSubspace_sup {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (H K : Subgroup Γ) :
    invSubspace π (H ⊔ K) = invSubspace π H ⊓ invSubspace π K := by
  ext v
  rw [Subgroup.sup_eq_closure, invSubspace_closure]
  simp only [Set.mem_union, SetLike.mem_coe, Submodule.mem_inf, mem_invSubspace]
  exact ⟨fun h => ⟨fun g hg => h g (Or.inl hg), fun g hg => h g (Or.inr hg)⟩,
    fun ⟨hH, hK⟩ g hg => hg.elim (hH g) (hK g)⟩

lemma invSubspace_mem_of_norm {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {H : Subgroup Γ} {g : Γ} (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H)
    {v : V} (hv : v ∈ invSubspace π H) : π g v ∈ invSubspace π H := by
  intro h hh
  have h1 : h * g = g * (g⁻¹ * h * g) := by group
  calc π h (π g v) = π (h * g) v := by rw [map_mul]; rfl
    _ = π (g * (g⁻¹ * h * g)) v := by rw [h1]
    _ = π g (π (g⁻¹ * h * g) v) := by rw [map_mul]; rfl
    _ = π g v := by rw [hv _ (hg h hh)]

lemma invSubspace_orth_mem_of_norm {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : Γ →* V ≃ₗᵢ[ℂ] V) {H : Subgroup Γ} {g : Γ}
    (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) {v : V} (hv : v ∈ (invSubspace π H)ᗮ) :
    π g v ∈ (invSubspace π H)ᗮ := by
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  have hu' : π g⁻¹ u ∈ invSubspace π H :=
    invSubspace_mem_of_norm π (fun h hh => by simpa using hg h hh) hu
  have h1 : ⟪u, π g v⟫_ℂ = ⟪π g⁻¹ u, v⟫_ℂ := rep_inner_inv π g u v
  rw [h1, hv _ hu']

lemma starProjection_invSubspace_comm {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (π : Γ →* V ≃ₗᵢ[ℂ] V) {H : Subgroup Γ} {g : Γ}
    (hg1 : ∀ h ∈ H, g⁻¹ * h * g ∈ H) (hg2 : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (v : V) :
    (invSubspace π H).starProjection (π g v) = π g ((invSubspace π H).starProjection v) := by
  set K := invSubspace π H
  refine K.eq_starProjection_of_mem_orthogonal
    (invSubspace_mem_of_norm π hg1 (Submodule.coe_mem _)) ?_
  rw [← map_sub]
  exact invSubspace_orth_mem_of_norm π hg2 (K.sub_starProjection_mem_orthogonal v)

/-- If a closed subspace `K` is invariant under a unitary `U` and its inverse `U.symm`,
then its orthogonal projection commutes with `U`. -/
lemma starProjection_comm_of_invariant {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (U : V ≃ₗᵢ[ℂ] V) (K : Submodule ℂ V) [K.HasOrthogonalProjection]
    (hK : ∀ v ∈ K, U v ∈ K) (hKinv : ∀ v ∈ K, U.symm v ∈ K) (v : V) :
    K.starProjection (U v) = U (K.starProjection v) := by
  refine K.eq_starProjection_of_mem_orthogonal (hK _ (Submodule.coe_mem _)) ?_
  rw [← map_sub, Submodule.mem_orthogonal]
  intro u hu
  have h1 := U.symm.inner_map_map u (U (v - K.starProjection v))
  rw [U.symm_apply_apply] at h1
  rw [← h1]
  exact (Submodule.mem_orthogonal K _).mp (K.sub_starProjection_mem_orthogonal v) (U.symm u) (hKinv u hu)

/-- Fixed subspace of a single unitary operator `U : V ≃ₗᵢ[ℂ] V`. -/
def fixedSubspace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V ≃ₗᵢ[ℂ] V) : Submodule ℂ V where
  carrier := {v : V | U v = v}
  add_mem' {u v} hu hv := by change U (u + v) = u + v; rw [map_add, hu, hv]
  zero_mem' := map_zero U
  smul_mem' c {v} hv := by change U (c • v) = c • v; rw [map_smul, hv]

lemma isClosed_fixedSubspace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V ≃ₗᵢ[ℂ] V) : IsClosed (fixedSubspace U : Set V) :=
  isClosed_eq U.continuous continuous_id

instance instHasOrthogonalProjection_fixedSubspace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (U : V ≃ₗᵢ[ℂ] V) :
    (fixedSubspace U).HasOrthogonalProjection :=
  hasOrthProj_of_isClosed (isClosed_fixedSubspace U)

/-- Von Neumann Mean Ergodic Theorem for a single unitary operator `U : V ≃ₗᵢ[ℂ] V`. -/
lemma mean_ergodic_theorem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (U : V ≃ₗᵢ[ℂ] V) (v : V) :
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, (U ^ k) v)
      atTop (𝓝 ((fixedSubspace U).starProjection v)) := by
  let A : ℕ → V → V := fun N w => ((N : ℂ)⁻¹) • ∑ k ∈ Finset.range N, (U ^ k) w
  have hA_norm : ∀ (N : ℕ) (w : V), ‖A N w‖ ≤ ‖w‖ := by
    intro N w
    dsimp only [A]
    by_cases hN : N = 0
    · subst hN; simp
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ k ∈ Finset.range N, (U ^ k) w‖ ≤ (N : ℝ) * ‖w‖ := by
        calc ‖∑ k ∈ Finset.range N, (U ^ k) w‖
            ≤ ∑ k ∈ Finset.range N, ‖(U ^ k) w‖ := norm_sum_le _ _
          _ = ∑ _k ∈ Finset.range N, ‖w‖ := Finset.sum_congr rfl fun k _ => (U ^ k).norm_map w
          _ = (N : ℝ) * ‖w‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (U ^ k) w‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖w‖) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ‖w‖ := by field_simp [ne_of_gt hNpos]
  have hA_add : ∀ (N : ℕ) (w₁ w₂ : V), A N (w₁ + w₂) = A N w₁ + A N w₂ := fun N w₁ w₂ => by
    dsimp only [A]
    simp_rw [map_add, Finset.sum_add_distrib, smul_add]
  have hA_fix : ∀ (N : ℕ), 1 ≤ N → ∀ w ∈ fixedSubspace U, A N w = w := by
    intro N hN w hw
    have hpow : ∀ k : ℕ, (U ^ k) w = w := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ']
        change U ((U ^ k) w) = w
        rw [ih]; exact hw
    dsimp only [A]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [hpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hN0, one_smul]
  have hA_cob : ∀ (N : ℕ) (u : V), 1 ≤ N → ‖A N (U u - u)‖ ≤ 2 * ‖u‖ / (N : ℝ) := by
    intro N u hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have htele : ∑ k ∈ Finset.range N, (U ^ k) (U u - u) = (U ^ N) u - u := by
      have hterm : ∀ k : ℕ, (U ^ k) (U u - u) = (U ^ (k + 1)) u - (U ^ k) u := fun k => by
        rw [map_sub, pow_succ]; rfl
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun k => (U ^ k) u) N]
      rfl
    dsimp only [A]
    rw [htele, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hNpos)
    calc ‖(U ^ N) u - u‖ ≤ ‖(U ^ N) u‖ + ‖u‖ := norm_sub_le _ _
      _ = 2 * ‖u‖ := by rw [(U ^ N).norm_map]; ring
  let R : Submodule ℂ V := LinearMap.range (U.toLinearMap - LinearMap.id)
  have hR_orth : Rᗮ = fixedSubspace U := by
    ext w
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hw
      have h0 : ⟪U w - w, w⟫_ℂ = 0 := hw (U w - w) ⟨w, rfl⟩
      have hsq : ‖U w - w‖ ^ 2 = 0 := by
        have h1 : ‖U w - w‖ ^ 2 = ‖U w‖ ^ 2 - 2 * RCLike.re ⟪U w, w⟫_ℂ + ‖w‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) _ _
        have h2 : RCLike.re ⟪U w, w⟫_ℂ = ‖w‖ ^ 2 := by
          have : ⟪U w, w⟫_ℂ - ⟪w, w⟫_ℂ = 0 := by rwa [← inner_sub_left]
          have heq : ⟪U w, w⟫_ℂ = ⟪w, w⟫_ℂ := sub_eq_zero.mp this
          rw [heq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
        rw [h1, U.norm_map, h2]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · intro hw z hz
      obtain ⟨u, rfl⟩ := hz
      change ⟪U u - u, w⟫_ℂ = 0
      rw [inner_sub_left]
      have h1 : ⟪U u, w⟫_ℂ = ⟪u, w⟫_ℂ := by
        conv_lhs => rw [← (hw : U w = w)]
        exact U.inner_map_map u w
      rw [h1, sub_self]
  have hK_orth_eq : (fixedSubspace U)ᗮ = R.topologicalClosure := by
    have : R.topologicalClosure.HasOrthogonalProjection :=
      hasOrthProj_of_isClosed R.isClosed_topologicalClosure
    have h1 : R.topologicalClosureᗮ = fixedSubspace U := by
      rw [← hR_orth]
      apply le_antisymm
      · exact Submodule.orthogonal_le (Submodule.le_topologicalClosure R)
      · intro w hw
        rw [Submodule.mem_orthogonal] at hw ⊢
        intro z hz
        have hcl : IsClosed {t : V | ⟪t, w⟫_ℂ = 0} :=
          isClosed_eq (continuous_id.inner continuous_const) continuous_const
        exact (hcl.closure_subset_iff.mpr fun t ht => hw t ht) hz
    rw [← h1, Submodule.orthogonal_orthogonal]
  set p := (fixedSubspace U).starProjection v
  set v₂ := v - p
  have hv_split : v = p + v₂ := by dsimp only [v₂]; abel
  have hv₂_cl : v₂ ∈ R.topologicalClosure := by
    rw [← hK_orth_eq]; exact (fixedSubspace U).sub_starProjection_mem_orthogonal v
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hzR, hz_ball⟩ := Metric.mem_closure_iff.mp hv₂_cl (ε / 2) (half_pos hε)
  obtain ⟨u, rfl⟩ := hzR
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * ‖u‖ / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist : dist (A N v) p = ‖A N v₂‖ := by
    rw [dist_eq_norm, hv_split, hA_add, hA_fix N hN1 p (Submodule.coe_mem _), add_sub_cancel_left]
  rw [hdist]
  have hsplit2 : v₂ = (v₂ - (U u - u)) + (U u - u) := by abel
  have hle1 : ‖A N (v₂ - (U u - u))‖ < ε / 2 := by
    calc ‖A N (v₂ - (U u - u))‖ ≤ ‖v₂ - (U u - u)‖ := hA_norm N _
      _ = dist v₂ (U u - u) := (dist_eq_norm _ _).symm
      _ < ε / 2 := hz_ball
  have hle2 : ‖A N (U u - u)‖ < ε / 2 := by
    have h1 := hA_cob N u hN1
    have h2 : 4 * ‖u‖ / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hNN₀)
    have h3 : 2 * ‖u‖ / (N : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hNpos]
      have h4 : 4 * ‖u‖ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h2
      linarith
    exact lt_of_le_of_lt h1 h3
  calc ‖A N v₂‖ = ‖A N (v₂ - (U u - u)) + A N (U u - u)‖ := by rw [← hA_add, ← hsplit2]
    _ ≤ ‖A N (v₂ - (U u - u))‖ + ‖A N (U u - u)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hle1 hle2
    _ = ε := add_halves ε


end AbstractGap
/- 5. Relative Property (T) for `(F₂ ⋉ ℤ², ℤ²)` and spectral gaps for `C`, `H`, and `Q` -/

section RelPropTF2Z2

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev T2 : Type := UnitAddTorus (Fin 2)

/-- Clamp a real number to `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _

lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma clamp01_eq_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  dsimp only [clamp01]; rw [min_eq_right (by linarith), max_eq_left ht]

lemma clamp01_eq_one {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  dsimp only [clamp01]; rw [min_eq_left ht, max_eq_right zero_le_one]

/-- Distance to `0` on `ℝ / ℤ`, lifted continuously from `|·|` on `[-1/2, 1/2)`. -/
def torusAbs : UnitAddCircle → ℝ := AddCircle.liftIco (1 : ℝ) (-1 / 2) abs

lemma continuous_torusAbs : Continuous torusAbs :=
  AddCircle.liftIco_continuous (by norm_num) continuous_abs.continuousOn

lemma torusAbs_coe {x : ℝ} (hx : x ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)) :
    torusAbs (x : UnitAddCircle) = |x| := by
  have hx' : x ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    rcases hx with ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  exact AddCircle.liftIco_coe_apply hx'

lemma exists_rep_Ico (t : UnitAddCircle) :
    ∃ x : ℝ, x ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ (x : UnitAddCircle) = t ∧ torusAbs t = |x| := by
  let y := AddCircle.equivIco (1 : ℝ) (-1 / 2) t
  have hy : y.1 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
    have h := y.2; exact ⟨h.1, by linarith [h.2]⟩
  have hcoe : (y.1 : UnitAddCircle) = t := AddCircle.coe_equivIco (p := (1 : ℝ)) (a := -1 / 2)
  refine ⟨y.1, hy, hcoe, ?_⟩
  rw [← hcoe, torusAbs_coe hy]

lemma torusAbs_nonneg (t : UnitAddCircle) : 0 ≤ torusAbs t := by
  obtain ⟨x, _, _, h⟩ := exists_rep_Ico t; rw [h]; exact abs_nonneg x

def torusN (p : T2) : ℝ := max (torusAbs (p 0)) (torusAbs (p 1))

lemma continuous_torusN : Continuous torusN :=
  (continuous_torusAbs.comp (continuous_apply 0)).max (continuous_torusAbs.comp (continuous_apply 1))

def coneH (u : ℝ) : ℝ := clamp01 (3 * u - 1)

lemma continuous_coneH : Continuous coneH :=
  continuous_clamp01.comp ((continuous_const.mul continuous_id).sub continuous_const)

lemma coneH_add_symm {u : ℝ} (_h0 : 0 ≤ u) (_h1 : u ≤ 1) : coneH u + coneH (1 - u) = 1 := by
  dsimp only [coneH, clamp01]
  by_cases ha : u ≤ 1 / 3
  · rw [min_eq_right (by linarith), max_eq_left (by linarith),
      min_eq_left (by linarith), max_eq_right (by norm_num)]; ring
  · by_cases hb : u ≤ 2 / 3
    · rw [min_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num),
        min_eq_right (by linarith), max_eq_left (by linarith)]; ring

def bumpInner (r : ℝ) (p : T2) : ℝ := clamp01 (torusN p / r - 1)
def bumpOuter (p : T2) : ℝ := clamp01 (2 - 50 * torusN p)
def bumpSmall (r : ℝ) (p : T2) : ℝ := clamp01 (2 - torusN p / (10 * r))

def psiX (r : ℝ) (p : T2) : ℝ :=
  bumpInner r p * bumpOuter p *
    coneH (torusAbs (p 0) / max (torusAbs (p 0) + torusAbs (p 1)) r)

def psiY (r : ℝ) (p : T2) : ℝ :=
  bumpInner r p * bumpOuter p *
    coneH (torusAbs (p 1) / max (torusAbs (p 0) + torusAbs (p 1)) r)

def torusE (p : T2) : ℝ :=
  ‖UnitAddTorus.mFourier (d := Fin 2) (Pi.single 0 1) p - 1‖ ^ 2 +
  ‖UnitAddTorus.mFourier (d := Fin 2) (Pi.single 1 1) p - 1‖ ^ 2

def fejer2D (M : ℕ) (p : T2) : ℝ :=
  ‖((M : ℂ)⁻¹) * ∑ m ∈ Finset.range M, fourier (T := (1 : ℝ)) (m : ℤ) (p 0)‖ ^ 2 *
  ‖((M : ℂ)⁻¹) * ∑ n ∈ Finset.range M, fourier (T := (1 : ℝ)) (n : ℤ) (p 1)‖ ^ 2

def phiA (k : ℤ) : C(T2, T2) where
  toFun p i := if i = 0 then p 0 else p 1 - k • p 0
  continuous_toFun := continuous_pi fun i => by
    fin_cases i
    · exact continuous_apply 0
    · exact (continuous_apply 1).sub ((continuous_zsmul k).comp (continuous_apply 0))

def phiB (k : ℤ) : C(T2, T2) where
  toFun p i := if i = 0 then p 0 - k • p 1 else p 1
  continuous_toFun := continuous_pi fun i => by
    fin_cases i
    · exact (continuous_apply 0).sub ((continuous_zsmul k).comp (continuous_apply 1))
    · exact continuous_apply 1

lemma continuous_bumpSmall (r : ℝ) : Continuous (bumpSmall r) :=
  continuous_clamp01.comp (continuous_const.sub (continuous_torusN.div_const _))

lemma continuous_psiX {r : ℝ} (hr : 0 < r) : Continuous (psiX r) := by
  have h1 : Continuous (bumpInner r) :=
    continuous_clamp01.comp ((continuous_torusN.div_const r).sub continuous_const)
  have h2 : Continuous bumpOuter :=
    continuous_clamp01.comp (continuous_const.sub (continuous_const.mul continuous_torusN))
  have ha0 : Continuous (fun p : T2 => torusAbs (p 0)) := continuous_torusAbs.comp (continuous_apply (0 : Fin 2))
  have ha1 : Continuous (fun p : T2 => torusAbs (p 1)) := continuous_torusAbs.comp (continuous_apply (1 : Fin 2))
  have hden : Continuous (fun p : T2 => max (torusAbs (p 0) + torusAbs (p 1)) r) :=
    (ha0.add ha1).max continuous_const
  have hne : ∀ p : T2, max (torusAbs (p 0) + torusAbs (p 1)) r ≠ 0 :=
    fun _ => ne_of_gt (lt_of_lt_of_le hr (le_max_right _ _))
  exact (h1.mul h2).mul (continuous_coneH.comp (ha0.div hden hne))

lemma continuous_psiY {r : ℝ} (hr : 0 < r) : Continuous (psiY r) := by
  have h1 : Continuous (bumpInner r) :=
    continuous_clamp01.comp ((continuous_torusN.div_const r).sub continuous_const)
  have h2 : Continuous bumpOuter :=
    continuous_clamp01.comp (continuous_const.sub (continuous_const.mul continuous_torusN))
  have ha0 : Continuous (fun p : T2 => torusAbs (p 0)) := continuous_torusAbs.comp (continuous_apply (0 : Fin 2))
  have ha1 : Continuous (fun p : T2 => torusAbs (p 1)) := continuous_torusAbs.comp (continuous_apply (1 : Fin 2))
  have hden : Continuous (fun p : T2 => max (torusAbs (p 0) + torusAbs (p 1)) r) :=
    (ha0.add ha1).max continuous_const
  have hne : ∀ p : T2, max (torusAbs (p 0) + torusAbs (p 1)) r ≠ 0 :=
    fun _ => ne_of_gt (lt_of_lt_of_le hr (le_max_right _ _))
  exact (h1.mul h2).mul (continuous_coneH.comp (ha1.div hden hne))

lemma continuous_torusE : Continuous torusE := by
  have h0 : Continuous (fun p : T2 => ‖UnitAddTorus.mFourier (d := Fin 2) (Pi.single 0 1) p - 1‖ ^ 2) :=
    (((UnitAddTorus.mFourier (d := Fin 2) (Pi.single 0 1)).continuous.sub continuous_const).norm).pow 2
  have h1 : Continuous (fun p : T2 => ‖UnitAddTorus.mFourier (d := Fin 2) (Pi.single 1 1) p - 1‖ ^ 2) :=
    (((UnitAddTorus.mFourier (d := Fin 2) (Pi.single 1 1)).continuous.sub continuous_const).norm).pow 2
  exact h0.add h1

lemma continuous_fejer2D (M : ℕ) : Continuous (fejer2D M) := by
  have hm0 : ∀ m : ℕ, Continuous (fun p : T2 => fourier (T := (1 : ℝ)) (m : ℤ) (p 0)) := fun m =>
    (fourier (T := (1 : ℝ)) (m : ℤ)).continuous.comp (continuous_apply (0 : Fin 2))
  have hm1 : ∀ n : ℕ, Continuous (fun p : T2 => fourier (T := (1 : ℝ)) (n : ℤ) (p 1)) := fun n =>
    (fourier (T := (1 : ℝ)) (n : ℤ)).continuous.comp (continuous_apply (1 : Fin 2))
  have hs0 : Continuous (fun p : T2 => ∑ m ∈ Finset.range M, fourier (T := (1 : ℝ)) (m : ℤ) (p 0)) :=
    continuous_finsetSum (Finset.range M) fun m _ => hm0 m
  have hs1 : Continuous (fun p : T2 => ∑ n ∈ Finset.range M, fourier (T := (1 : ℝ)) (n : ℤ) (p 1)) :=
    continuous_finsetSum (Finset.range M) fun n _ => hm1 n
  exact (((continuous_const.mul hs0).norm).pow 2).mul (((continuous_const.mul hs1).norm).pow 2)

lemma psiX_nonneg (r : ℝ) (p : T2) : 0 ≤ psiX r p :=
  mul_nonneg (mul_nonneg (clamp01_nonneg _) (clamp01_nonneg _)) (clamp01_nonneg _)

lemma psiX_le_one (r : ℝ) (p : T2) : psiX r p ≤ 1 := by
  have h1 := clamp01_le_one (torusN p / r - 1)
  have h2 := clamp01_le_one (2 - 50 * torusN p)
  have h3 := clamp01_le_one (3 * (torusAbs (p 0) / max (torusAbs (p 0) + torusAbs (p 1)) r) - 1)
  have n2 := clamp01_nonneg (2 - 50 * torusN p)
  have n3 := clamp01_nonneg (3 * (torusAbs (p 0) / max (torusAbs (p 0) + torusAbs (p 1)) r) - 1)
  dsimp only [psiX, bumpInner, bumpOuter, coneH]
  calc _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul h1 h2 n2 zero_le_one) h3 n3 (by norm_num)
    _ = 1 := by norm_num

lemma psiY_nonneg (r : ℝ) (p : T2) : 0 ≤ psiY r p :=
  mul_nonneg (mul_nonneg (clamp01_nonneg _) (clamp01_nonneg _)) (clamp01_nonneg _)

lemma psiY_le_one (r : ℝ) (p : T2) : psiY r p ≤ 1 := by
  have h1 := clamp01_le_one (torusN p / r - 1)
  have h2 := clamp01_le_one (2 - 50 * torusN p)
  have h3 := clamp01_le_one (3 * (torusAbs (p 1) / max (torusAbs (p 0) + torusAbs (p 1)) r) - 1)
  have n2 := clamp01_nonneg (2 - 50 * torusN p)
  have n3 := clamp01_nonneg (3 * (torusAbs (p 1) / max (torusAbs (p 0) + torusAbs (p 1)) r) - 1)
  dsimp only [psiY, bumpInner, bumpOuter, coneH]
  calc _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul h1 h2 n2 zero_le_one) h3 n3 (by norm_num)
    _ = 1 := by norm_num

lemma fourier_one_sub_one_sq_ge (t : UnitAddCircle) :
    16 * torusAbs t ^ 2 ≤ ‖fourier (T := (1 : ℝ)) 1 t - 1‖ ^ 2 := by
  obtain ⟨x, hx, rfl, habs⟩ := exists_rep_Ico t
  rw [habs, fourier_coe_apply]
  have harg : (2 * Real.pi * Complex.I * (1 : ℤ) * (x : ℂ) / (1 : ℝ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hre : (Complex.cos ((2 * Real.pi * x : ℝ) : ℂ) + Complex.sin ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I - 1).re =
      Real.cos (2 * Real.pi * x) - 1 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
  have him : (Complex.cos ((2 * Real.pi * x : ℝ) : ℂ) + Complex.sin ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I - 1).im =
      Real.sin (2 * Real.pi * x) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero, sub_zero]
  have hnorm_sq : ‖Complex.cos ((2 * Real.pi * x : ℝ) : ℂ) + Complex.sin ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I - 1‖ ^ 2 =
      4 * Real.sin (Real.pi * |x|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * x)
      have hs := Real.sin_sq_add_cos_sq (Real.pi * x)
      rw [show 2 * (Real.pi * x) = 2 * Real.pi * x by ring] at h; linarith
    have hsin2 : Real.sin (2 * Real.pi * x) ^ 2 + Real.cos (2 * Real.pi * x) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    have hsin_abs : Real.sin (Real.pi * |x|) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.sin_neg, neg_sq]
    rw [hsin_abs]; nlinarith
  rw [hnorm_sq]
  have hx_le : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], le_of_lt hx.2⟩
  have hsin_ge := Real.mul_le_sin (mul_nonneg (le_of_lt Real.pi_pos) (abs_nonneg x))
    (by nlinarith [Real.pi_pos])
  have h2x : 2 * |x| ≤ Real.sin (Real.pi * |x|) := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have heq : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp [hpi]
    rwa [heq] at hsin_ge
  nlinarith [abs_nonneg x]

lemma torusE_ge_of_torusN_ge {p : T2} (hp : 1 / 100 ≤ torusN p) :
    (1 / 625 : ℝ) ≤ torusE p := by
  dsimp only [torusE]
  rw [UnitAddTorus.mFourier_single, UnitAddTorus.mFourier_single]
  have h0 := fourier_one_sub_one_sq_ge (p 0)
  have h1 := fourier_one_sub_one_sq_ge (p 1)
  have hmax : (1 / 100 : ℝ) ≤ torusAbs (p 0) ∨ (1 / 100 : ℝ) ≤ torusAbs (p 1) := le_max_iff.mp hp
  rcases hmax with h | h
  · nlinarith [torusAbs_nonneg (p 0), sq_nonneg ‖fourier (T := (1 : ℝ)) 1 (p 1) - 1‖]
  · nlinarith [torusAbs_nonneg (p 1), sq_nonneg ‖fourier (T := (1 : ℝ)) 1 (p 0) - 1‖]

lemma bumpSmall_le_fejer2D {M : ℕ} (hM : 1 ≤ M) (p : T2) :
    bumpSmall (1 / (200 * (M : ℝ))) p ≤ 16 * fejer2D M p := by
  set r : ℝ := 1 / (200 * (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : 0 < r := by positivity
  by_cases hbig : 20 * r ≤ torusN p
  · have h0 : bumpSmall r p = 0 := by
      dsimp only [bumpSmall]; apply clamp01_eq_zero
      have : 2 ≤ torusN p / (10 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    rw [h0]
    have : 0 ≤ fejer2D M p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  · push Not at hbig
    have h1D : ∀ t : UnitAddCircle, torusAbs t < 1 / (10 * (M : ℝ)) →
        (1 / 4 : ℝ) ≤ ‖((M : ℂ)⁻¹) * ∑ m ∈ Finset.range M, fourier (T := (1 : ℝ)) (m : ℤ) t‖ ^ 2 := by
      intro t ht
      obtain ⟨x, _, rfl, habs⟩ := exists_rep_Ico t
      rw [habs] at ht
      have hre : (1 / 2 : ℝ) ≤ (((M : ℂ)⁻¹) * ∑ m ∈ Finset.range M, fourier (T := (1 : ℝ)) (m : ℤ) (x : UnitAddCircle)).re := by
        have hinv : ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, Complex.ofReal_natCast]
        rw [hinv, Complex.re_ofReal_mul, Complex.re_sum]
        have hterm : ∀ m ∈ Finset.range M, (1 / 2 : ℝ) ≤ (fourier (T := (1 : ℝ)) (m : ℤ) (x : UnitAddCircle)).re := by
          intro m hm
          rw [Finset.mem_range] at hm
          rw [fourier_coe_apply]
          have harg : (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ)) =
              ((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          have hcos_abs : Real.cos (2 * Real.pi * (m : ℝ) * x) = Real.cos (2 * Real.pi * (m : ℝ) * |x|) := by
            rcases le_or_gt 0 x with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_neg h, mul_neg, Real.cos_neg]
          rw [hcos_abs, ← Real.cos_pi_div_three]
          refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
          have hmle : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hm
          have hprod : (m : ℝ) * |x| ≤ 1 / 10 := by
            calc (m : ℝ) * |x| ≤ (M : ℝ) * (1 / (10 * (M : ℝ))) :=
                  mul_le_mul hmle (le_of_lt ht) (abs_nonneg x) (le_of_lt hMpos)
              _ = 1 / 10 := by field_simp [ne_of_gt hMpos]
          nlinarith [Real.pi_pos]
        have hsum : (M : ℝ) * (1 / 2) ≤ ∑ m ∈ Finset.range M, (fourier (T := (1 : ℝ)) (m : ℤ) (x : UnitAddCircle)).re := by
          calc (M : ℝ) * (1 / 2) = ∑ _m ∈ Finset.range M, (1 / 2 : ℝ) := by simp
            _ ≤ _ := Finset.sum_le_sum hterm
        calc (1 / 2 : ℝ) = (M : ℝ)⁻¹ * ((M : ℝ) * (1 / 2)) := by field_simp [ne_of_gt hMpos]
          _ ≤ (M : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_left hsum (by positivity)
      have hnorm : (1 / 2 : ℝ) ≤ ‖((M : ℂ)⁻¹) * ∑ m ∈ Finset.range M, fourier (T := (1 : ℝ)) (m : ℤ) (x : UnitAddCircle)‖ :=
        hre.trans (Complex.re_le_norm _)
      nlinarith
    have hr20 : 20 * r = 1 / (10 * (M : ℝ)) := by dsimp only [r]; field_simp [ne_of_gt hMpos]; ring
    rw [hr20] at hbig
    have h0 := h1D (p 0) (lt_of_le_of_lt (le_max_left _ _) hbig)
    have h1 := h1D (p 1) (lt_of_le_of_lt (le_max_right _ _) hbig)
    have hfejer : (1 / 16 : ℝ) ≤ fejer2D M p := by dsimp only [fejer2D]; nlinarith
    have hb1 : bumpSmall r p ≤ 1 := clamp01_le_one _
    linarith

lemma pingpong_A {r : ℝ} (hr : 0 < r) (hr_hi : r ≤ 1 / 1000) (p : T2) :
    psiX r (phiA 4 p) + psiX r (phiA (-4) p) ≤
      psiY r p + 2 * bumpSmall r p + 1300 * torusE p := by
  have hE_nn : 0 ≤ torusE p := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb_nn : 0 ≤ bumpSmall r p := clamp01_nonneg _
  have hy_nn : 0 ≤ psiY r p := psiY_nonneg r p
  by_cases hsmall : torusN p ≤ 10 * r
  · have hb1 : bumpSmall r p = 1 := by
      dsimp only [bumpSmall]; apply clamp01_eq_one
      have : torusN p / (10 * r) ≤ 1 := (div_le_one (by positivity)).mpr hsmall
      linarith
    rw [hb1]; linarith [psiX_le_one r (phiA 4 p), psiX_le_one r (phiA (-4) p)]
  · push Not at hsmall
    by_cases hbig : 1 / 100 ≤ torusN p
    · have hE := torusE_ge_of_torusN_ge hbig
      linarith [psiX_le_one r (phiA 4 p), psiX_le_one r (phiA (-4) p)]
    · push Not at hbig
      obtain ⟨x, hx, hpx, hax⟩ := exists_rep_Ico (p 0)
      obtain ⟨y, hy, hpy, hay⟩ := exists_rep_Ico (p 1)
      have hx_lt : |x| < 1 / 100 := by
        rw [← hax]; exact lt_of_le_of_lt (le_max_left _ _) hbig
      have hy_lt : |y| < 1 / 100 := by
        rw [← hay]; exact lt_of_le_of_lt (le_max_right _ _) hbig
      have hbi : bumpInner r p = 1 := by
        dsimp only [bumpInner]; apply clamp01_eq_one
        have : 2 ≤ torusN p / r := by rw [le_div_iff₀ hr]; linarith
        linarith
      have hbo : bumpOuter p = 1 := by
        dsimp only [bumpOuter]; apply clamp01_eq_one; linarith
      have hsum_ge : r ≤ |x| + |y| := by
        have : torusN p ≤ |x| + |y| := by
          dsimp only [torusN]; rw [hax, hay]; exact max_le (by linarith [abs_nonneg y]) (by linarith [abs_nonneg x])
        linarith
      have hpsiY_eq : psiY r p = coneH (|y| / (|x| + |y|)) := by
        dsimp only [psiY]; rw [hbi, hbo, one_mul, one_mul, hax, hay, max_eq_left hsum_ge]
      have hphi_abs : ∀ k : ℤ, |k| ≤ 4 →
          torusAbs (phiA k p 0) = |x| ∧ torusAbs (phiA k p 1) = |y - (k : ℝ) * x| := by
        intro k hk
        refine ⟨by change torusAbs (p 0) = |x|; exact hax, ?_⟩
        change torusAbs (p 1 - k • p 0) = |y - (k : ℝ) * x|
        have hcoe : ((y - (k : ℝ) * x : ℝ) : UnitAddCircle) = p 1 - k • p 0 := by
          rw [← hpx, ← hpy]; simp
        rw [← hcoe]; apply torusAbs_coe
        have hkR : |(k : ℝ)| ≤ 4 := by exact_mod_cast hk
        have hbd : |y - (k : ℝ) * x| < 1 / 2 := by
          calc |y - (k : ℝ) * x| ≤ |y| + |(k : ℝ) * x| := abs_sub _ _
            _ = |y| + |(k : ℝ)| * |x| := by rw [abs_mul]
            _ ≤ |y| + 4 * |x| := by nlinarith [abs_nonneg x]
            _ < 1 / 2 := by linarith
        exact ⟨by linarith [(abs_lt.mp hbd).1], (abs_lt.mp hbd).2⟩
      have hpos_imp : ∀ k : ℤ, |k| ≤ 4 → 0 < psiX r (phiA k p) → |y - (k : ℝ) * x| < 2 * |x| := by
        intro k hk hpos
        have ha := hphi_abs k hk
        have hbi_pos : 0 < bumpInner r (phiA k p) := by
          by_contra hle; push Not at hle
          have h0 : bumpInner r (phiA k p) = 0 := le_antisymm hle (clamp01_nonneg _)
          dsimp only [psiX] at hpos; rw [h0, zero_mul, zero_mul] at hpos; linarith
        have hN_gt : r < torusN (phiA k p) := by
          by_contra hle; push Not at hle
          have h0 : bumpInner r (phiA k p) = 0 := by
            dsimp only [bumpInner]; apply clamp01_eq_zero
            have : torusN (phiA k p) / r ≤ 1 := (div_le_one hr).mpr hle; linarith
          linarith
        have hsum_k : r ≤ |x| + |y - (k : ℝ) * x| := by
          have : torusN (phiA k p) ≤ |x| + |y - (k : ℝ) * x| := by
            dsimp only [torusN]; rw [ha.1, ha.2]
            exact max_le (by linarith [abs_nonneg (y - (k : ℝ) * x)]) (by linarith [abs_nonneg x])
          linarith
        have hcone_pos : 0 < coneH (|x| / (|x| + |y - (k : ℝ) * x|)) := by
          by_contra hle; push Not at hle
          have h0 : coneH (|x| / (|x| + |y - (k : ℝ) * x|)) = 0 := le_antisymm hle (clamp01_nonneg _)
          dsimp only [psiX] at hpos; rw [ha.1, ha.2, max_eq_left hsum_k, h0, mul_zero] at hpos; linarith
        have h3u : 1 < 3 * (|x| / (|x| + |y - (k : ℝ) * x|)) := by
          by_contra hle; push Not at hle
          have h0 : coneH (|x| / (|x| + |y - (k : ℝ) * x|)) = 0 :=
            clamp01_eq_zero (by linarith)
          linarith
        have hden_pos : 0 < |x| + |y - (k : ℝ) * x| := by linarith
        rw [mul_div_assoc', one_lt_div hden_pos] at h3u; linarith
      have hcore : psiX r (phiA 4 p) + psiX r (phiA (-4) p) ≤ psiY r p := by
        by_cases h1 : 0 < psiX r (phiA 4 p)
        · have hlt := hpos_imp 4 (by norm_num) h1
          have hxpos : 0 < |x| := by linarith [abs_nonneg (y - ((4 : ℤ) : ℝ) * x)]
          have hy_gt : 2 * |x| < |y| := by
            have htri : |4 * x| - |y| ≤ |4 * x - y| := abs_sub_abs_le_abs_sub (4 * x) y
            rw [abs_sub_comm, abs_mul, show |(4 : ℝ)| = 4 by norm_num] at htri
            norm_cast at hlt; linarith
          have h2_zero : psiX r (phiA (-4) p) = 0 := by
            by_contra hne
            have h2pos : 0 < psiX r (phiA (-4) p) := lt_of_le_of_ne (psiX_nonneg _ _) (Ne.symm hne)
            have hlt2 := hpos_imp (-4) (by norm_num) h2pos
            have h8 : |8 * x| ≤ |y - (4 : ℝ) * x| + |y - ((-4 : ℤ) : ℝ) * x| := by
              have hs : 8 * x = (y - ((-4 : ℤ) : ℝ) * x) - (y - (4 : ℝ) * x) := by push_cast; ring
              rw [hs]; linarith [abs_sub (y - ((-4 : ℤ) : ℝ) * x) (y - (4 : ℝ) * x)]
            rw [abs_mul, show |(8 : ℝ)| = 8 by norm_num] at h8
            norm_cast at hlt; linarith
          have hpsiY1 : psiY r p = 1 := by
            rw [hpsiY_eq]; dsimp only [coneH]; apply clamp01_eq_one
            have hden : 0 < |x| + |y| := by linarith
            have : 2 / 3 ≤ |y| / (|x| + |y|) := by rw [div_le_div_iff₀ (by norm_num) hden]; linarith
            linarith
          rw [h2_zero, add_zero, hpsiY1]; exact psiX_le_one _ _
        · have h1_zero : psiX r (phiA 4 p) = 0 := le_antisymm (not_lt.mp h1) (psiX_nonneg _ _)
          rw [h1_zero, zero_add]
          by_cases h2 : 0 < psiX r (phiA (-4) p)
          · have hlt2 := hpos_imp (-4) (by norm_num) h2
            have hy_gt : 2 * |x| < |y| := by
              have htri : |4 * x| - |y| ≤ |4 * x + y| := by
                have h := abs_sub_abs_le_abs_sub (4 * x) (-y)
                rwa [abs_neg, sub_neg_eq_add] at h
              rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num] at htri
              have heq : y - ((-4 : ℤ) : ℝ) * x = 4 * x + y := by push_cast; ring
              rw [heq] at hlt2; linarith
            have hpsiY1 : psiY r p = 1 := by
              rw [hpsiY_eq]; dsimp only [coneH]; apply clamp01_eq_one
              have hden : 0 < |x| + |y| := by linarith
              have : 2 / 3 ≤ |y| / (|x| + |y|) := by rw [div_le_div_iff₀ (by norm_num) hden]; linarith
              linarith
            rw [hpsiY1]; exact psiX_le_one _ _
          · have h2_zero : psiX r (phiA (-4) p) = 0 := le_antisymm (not_lt.mp h2) (psiX_nonneg _ _)
            rw [h2_zero]; exact hy_nn
      linarith

lemma pingpong_B {r : ℝ} (hr : 0 < r) (hr_hi : r ≤ 1 / 1000) (p : T2) :
    psiY r (phiB 4 p) + psiY r (phiB (-4) p) ≤
      psiX r p + 2 * bumpSmall r p + 1300 * torusE p := by
  let sw : T2 := fun i => p (1 - i)
  have h0 := pingpong_A hr hr_hi sw
  have hN : torusN sw = torusN p := by dsimp only [torusN, sw]; rw [max_comm]; rfl
  have hb : bumpSmall r sw = bumpSmall r p := by dsimp only [bumpSmall]; rw [hN]
  have hE : torusE sw = torusE p := by
    dsimp only [torusE]
    rw [UnitAddTorus.mFourier_single, UnitAddTorus.mFourier_single,
      UnitAddTorus.mFourier_single, UnitAddTorus.mFourier_single]
    change ‖fourier 1 (p 1) - 1‖ ^ 2 + ‖fourier 1 (p 0) - 1‖ ^ 2 =
      ‖fourier 1 (p 0) - 1‖ ^ 2 + ‖fourier 1 (p 1) - 1‖ ^ 2
    ring
  have hX : psiY r sw = psiX r p := by
    dsimp only [psiY, psiX, bumpInner, bumpOuter]; rw [hN]
    change _ * _ * coneH (torusAbs (p 0) / max (torusAbs (p 1) + torusAbs (p 0)) r) = _
    rw [add_comm (torusAbs (p 1))]
  have hphi : ∀ k : ℤ, psiX r (phiA k sw) = psiY r (phiB k p) := fun k => by
    have hNk : torusN (phiA k sw) = torusN (phiB k p) := by
      dsimp only [torusN, phiA, phiB, sw]; rw [max_comm]; rfl
    dsimp only [psiX, psiY, bumpInner, bumpOuter]; rw [hNk]
    change _ * _ * coneH (torusAbs (p 1) / max (torusAbs (p 1) + torusAbs (p 0 - k • p 1)) r) =
      _ * _ * coneH (torusAbs (p 1) / max (torusAbs (p 0 - k • p 1) + torusAbs (p 1)) r)
    rw [add_comm (torusAbs (p 1))]
  rwa [hphi 4, hphi (-4), hX, hb, hE] at h0

lemma torus_cover {r : ℝ} (hr : 0 < r) (hr_hi : r ≤ 1 / 1000) (p : T2) :
    1 ≤ psiX r p + psiY r p + bumpSmall r p + 650 * torusE p := by
  have hE_nn : 0 ≤ torusE p := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb_nn : 0 ≤ bumpSmall r p := clamp01_nonneg _
  have hx_nn : 0 ≤ psiX r p := psiX_nonneg r p
  have hy_nn : 0 ≤ psiY r p := psiY_nonneg r p
  by_cases hsmall : torusN p ≤ 10 * r
  · have hb1 : bumpSmall r p = 1 := by
      dsimp only [bumpSmall]; apply clamp01_eq_one
      have : torusN p / (10 * r) ≤ 1 := (div_le_one (by positivity)).mpr hsmall; linarith
    linarith
  · push Not at hsmall
    by_cases hbig : 1 / 100 ≤ torusN p
    · have hE := torusE_ge_of_torusN_ge hbig; linarith
    · push Not at hbig
      have hbi : bumpInner r p = 1 := by
        dsimp only [bumpInner]; apply clamp01_eq_one
        have : 2 ≤ torusN p / r := by rw [le_div_iff₀ hr]; linarith
        linarith
      have hbo : bumpOuter p = 1 := by
        dsimp only [bumpOuter]; apply clamp01_eq_one; linarith
      have hsum_ge : r ≤ torusAbs (p 0) + torusAbs (p 1) := by
        have : torusN p ≤ torusAbs (p 0) + torusAbs (p 1) :=
          max_le (by linarith [torusAbs_nonneg (p 1)]) (by linarith [torusAbs_nonneg (p 0)])
        linarith
      have hden_pos : 0 < torusAbs (p 0) + torusAbs (p 1) := by linarith
      set u := torusAbs (p 0) / (torusAbs (p 0) + torusAbs (p 1))
      have hu0 : 0 ≤ u := div_nonneg (torusAbs_nonneg _) (le_of_lt hden_pos)
      have hu1 : u ≤ 1 := (div_le_one hden_pos).mpr (by linarith [torusAbs_nonneg (p 1)])
      have h1u : 1 - u = torusAbs (p 1) / (torusAbs (p 0) + torusAbs (p 1)) := by
        dsimp only [u]; field_simp [ne_of_gt hden_pos]; ring
      have hsum1 : psiX r p + psiY r p = 1 := by
        dsimp only [psiX, psiY]
        simp only [hbi, hbo, one_mul, max_eq_left hsum_ge, ← h1u]
        exact coneH_add_symm hu0 hu1
      linarith

/-- Orthogonality of `mFourier n` against `1` on `T2`. -/
lemma integral_mFourier_T2 (n : Fin 2 → ℤ) :
    ∫ θ : T2, UnitAddTorus.mFourier (d := Fin 2) n θ = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 2))) 0 n
  rw [ContinuousMap.inner_toLp] at h
  simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, map_one, mul_one] at h
  by_cases hn : n = 0
  · subst hn; simpa using h
  · have h0n : (0 : Fin 2 → ℤ) ≠ n := Ne.symm hn
    simpa [hn, h0n] using h

lemma mFourier_comp_phiA (k : ℤ) (n : Fin 2 → ℤ) :
    (UnitAddTorus.mFourier (d := Fin 2) n).comp (phiA k) =
      UnitAddTorus.mFourier (d := Fin 2) ![n 0 - k * n 1, n 1] := by
  ext p
  change ∏ i : Fin 2, fourier (T := (1 : ℝ)) (n i) (phiA k p i) =
    ∏ i : Fin 2, fourier (T := (1 : ℝ)) (![n 0 - k * n 1, n 1] i) (p i)
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  change fourier (n 0) (p 0) * fourier (n 1) (p 1 - k • p 0) =
    fourier (n 0 - k * n 1) (p 0) * fourier (n 1) (p 1)
  have hsplit : fourier (T := (1 : ℝ)) (n 1) (p 1 - k • p 0) =
      fourier (T := (1 : ℝ)) (n 1) (p 1) * fourier (T := (1 : ℝ)) (-(k * n 1)) (p 0) := by
    rw [fourier_apply, fourier_apply, fourier_apply, smul_sub, sub_eq_add_neg,
      AddCircle.toCircle_add, Circle.coe_mul]
    congr 1; exact congrArg (fun z : UnitAddCircle => (AddCircle.toCircle z : ℂ))
      (by rw [neg_smul, mul_comm k (n 1), mul_smul])
  rw [hsplit, ← mul_assoc, mul_comm (fourier (n 0) (p 0)) (fourier (n 1) (p 1)),
    mul_assoc, ← fourier_add, mul_comm, sub_eq_add_neg]

lemma mFourier_comp_phiB (k : ℤ) (n : Fin 2 → ℤ) :
    (UnitAddTorus.mFourier (d := Fin 2) n).comp (phiB k) =
      UnitAddTorus.mFourier (d := Fin 2) ![n 0, n 1 - k * n 0] := by
  ext p
  change ∏ i : Fin 2, fourier (T := (1 : ℝ)) (n i) (phiB k p i) =
    ∏ i : Fin 2, fourier (T := (1 : ℝ)) (![n 0, n 1 - k * n 0] i) (p i)
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  change fourier (n 0) (p 0 - k • p 1) * fourier (n 1) (p 1) =
    fourier (n 0) (p 0) * fourier (n 1 - k * n 0) (p 1)
  have hsplit : fourier (T := (1 : ℝ)) (n 0) (p 0 - k • p 1) =
      fourier (T := (1 : ℝ)) (n 0) (p 0) * fourier (T := (1 : ℝ)) (-(k * n 0)) (p 1) := by
    rw [fourier_apply, fourier_apply, fourier_apply, smul_sub, sub_eq_add_neg,
      AddCircle.toCircle_add, Circle.coe_mul]
    congr 1; exact congrArg (fun z : UnitAddCircle => (AddCircle.toCircle z : ℂ))
      (by rw [neg_smul, mul_comm k (n 0), mul_smul])
  rw [hsplit, mul_assoc, ← fourier_add, add_comm (-(k * n 0)), ← sub_eq_add_neg]

/-- Fejér-kernel spectral sum `S_N θ w` on `T2` for commuting unitaries `π e₁, π e₂`. -/
def fejerSum {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (e₁ e₂ : Γ) (N : ℕ) (θ : T2) (w : V) : V :=
  ((N : ℂ)⁻¹) • ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
    UnitAddTorus.mFourier (d := Fin 2) ![-(m : ℤ), -(n : ℤ)] θ • π (e₁ ^ m * e₂ ^ n) w

/-- Approximate positive linear functional `L_N f w = ∫_{T²} f(θ) ‖S_N(θ, w)‖² dθ`. -/
def fejerFunc {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (e₁ e₂ : Γ) (N : ℕ) (f : C(T2, ℂ)) (w : V) : ℂ :=
  ∫ θ : T2, f θ * ((‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ)

lemma continuous_fejerSum {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (e₁ e₂ : Γ) (N : ℕ) (w : V) :
    Continuous (fun θ : T2 => fejerSum π e₁ e₂ N θ w) :=
  continuous_const.smul (continuous_finsetSum _ fun m _ =>
    continuous_finsetSum _ fun n _ =>
      (UnitAddTorus.mFourier (d := Fin 2) ![-(m : ℤ), -(n : ℤ)]).continuous.smul continuous_const)

lemma integrable_fejer_integrand {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) (e₁ e₂ : Γ) (N : ℕ) (f : C(T2, ℂ)) (w : V) :
    Integrable (fun θ : T2 => f θ * ((‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ)) :=
  (f.continuous.mul (Complex.continuous_ofReal.comp
    (((continuous_fejerSum π e₁ e₂ N w).norm).pow 2))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma card_sub_eq_int (N : ℕ) (k : ℤ) (hk : k.natAbs ≤ N) :
    (((Finset.range N ×ˢ Finset.range N).filter fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = k).card : ℕ) =
      N - k.natAbs := by
  by_cases hkn : 0 ≤ k
  · lift k to ℕ using hkn
    simp only [Int.natAbs_natCast] at hk ⊢
    have heq : (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = (k : ℤ)) =
        (Finset.range (N - k)).image (fun m => (m, m + k)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨a, by omega, rfl, by omega⟩
      · rintro ⟨m, hm, rfl, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by push_cast; ring⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
  · push Not at hkn
    set d : ℕ := k.natAbs
    have hkd : k = -(d : ℤ) := by
      have : (d : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_lt hkn)
      omega
    have heq : (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = k) =
        (Finset.range (N - d)).image (fun m => (m + d, m)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨b, by omega, by omega, rfl⟩
      · rintro ⟨m, hm, rfl, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by rw [hkd]; push_cast; ring⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]

lemma fejerFunc_mFourier {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂)
    (k : Fin 2 → ℤ) (N : ℕ) (hN0 : 1 ≤ N) (hN1 : (k 0).natAbs ≤ N) (hN2 : (k 1).natAbs ≤ N) (w : V) :
    fejerFunc π e₁ e₂ N (UnitAddTorus.mFourier (d := Fin 2) k) w =
      (((N - (k 0).natAbs : ℕ) : ℂ) / (N : ℂ)) * (((N - (k 1).natAbs : ℕ) : ℂ) / (N : ℂ)) *
        ⟪w, π (e₁ ^ (k 0) * e₂ ^ (k 1)) w⟫_ℂ := by
  dsimp only [fejerFunc]
  have hexpand : ∀ θ : T2,
      UnitAddTorus.mFourier (d := Fin 2) k θ * ((‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℂ)⁻¹) ^ 2) *
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N) ×ˢ (Finset.range N ×ˢ Finset.range N),
          UnitAddTorus.mFourier (d := Fin 2)
            (k + ![(p.1.1 : ℤ) - (p.2.1 : ℤ), (p.1.2 : ℤ) - (p.2.2 : ℤ)]) θ *
            ⟪w, π (e₁ ^ ((p.2.1 : ℤ) - (p.1.1 : ℤ)) * e₂ ^ ((p.2.2 : ℤ) - (p.1.2 : ℤ))) w⟫_ℂ := by
    intro θ
    rw [show ((‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ) = ⟪fejerSum π e₁ e₂ N θ w, fejerSum π e₁ e₂ N θ w⟫_ℂ by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl]
    dsimp only [fejerSum]
    rw [inner_smul_left, inner_smul_right]
    have hstar : (starRingEnd ℂ) ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by rw [map_inv₀, map_natCast]
    rw [hstar, ← mul_assoc, ← mul_assoc, show UnitAddTorus.mFourier (d := Fin 2) k θ * (N : ℂ)⁻¹ * (N : ℂ)⁻¹ =
      (((N : ℂ)⁻¹) ^ 2) * UnitAddTorus.mFourier (d := Fin 2) k θ by ring, mul_assoc]
    congr 1
    rw [sum_inner, Finset.mul_sum]
    simp_rw [sum_inner, inner_sum, Finset.mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => ((p.1, p.2.1), (p.2.2.1, p.2.2.2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a1, b1, c1, d1⟩; rcases p₂ with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    · intro q hq
      refine ⟨(q.1.1, q.1.2, q.2.1, q.2.2), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range] at hq ⊢
      exact ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩
    · intro p _
      rw [inner_smul_left, inner_smul_right]
      have hmf : UnitAddTorus.mFourier (d := Fin 2) k θ *
          (starRingEnd ℂ) (UnitAddTorus.mFourier (d := Fin 2) ![-(p.1 : ℤ), -(p.2.1 : ℤ)] θ) *
          UnitAddTorus.mFourier (d := Fin 2) ![-(p.2.2.1 : ℤ), -(p.2.2.2 : ℤ)] θ =
          UnitAddTorus.mFourier (d := Fin 2)
            (k + ![(p.1 : ℤ) - (p.2.2.1 : ℤ), (p.2.1 : ℤ) - (p.2.2.2 : ℤ)]) θ := by
        rw [mul_assoc, ← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, ← UnitAddTorus.mFourier_add]
        refine congrArg (fun m => UnitAddTorus.mFourier (d := Fin 2) m θ) ?_
        ext i; fin_cases i <;> simp [sub_eq_add_neg]
      have hgrp : (e₁ ^ p.1 * e₂ ^ p.2.1)⁻¹ * (e₁ ^ p.2.2.1 * e₂ ^ p.2.2.2) =
          e₁ ^ ((p.2.2.1 : ℤ) - (p.1 : ℤ)) * e₂ ^ ((p.2.2.2 : ℤ) - (p.2.1 : ℤ)) := by
        rw [_root_.mul_inv_rev, ← zpow_natCast e₁, ← zpow_natCast e₂, ← zpow_natCast e₁, ← zpow_natCast e₂,
          ← _root_.zpow_neg, ← _root_.zpow_neg]
        have hc1 : Commute (e₂ ^ (-(p.2.1 : ℤ))) (e₁ ^ (-(p.1 : ℤ))) := (he₁₂.symm.zpow_left _).zpow_right _
        have hc2 : Commute (e₂ ^ (-(p.2.1 : ℤ))) (e₁ ^ (p.2.2.1 : ℤ)) := (he₁₂.symm.zpow_left _).zpow_right _
        calc e₂ ^ (-(p.2.1 : ℤ)) * e₁ ^ (-(p.1 : ℤ)) * (e₁ ^ (p.2.2.1 : ℤ) * e₂ ^ (p.2.2.2 : ℤ))
            = (e₁ ^ (-(p.1 : ℤ)) * e₂ ^ (-(p.2.1 : ℤ))) * (e₁ ^ (p.2.2.1 : ℤ) * e₂ ^ (p.2.2.2 : ℤ)) := by rw [hc1.eq]
          _ = e₁ ^ (-(p.1 : ℤ)) * (e₂ ^ (-(p.2.1 : ℤ)) * e₁ ^ (p.2.2.1 : ℤ)) * e₂ ^ (p.2.2.2 : ℤ) := by group
          _ = e₁ ^ (-(p.1 : ℤ)) * (e₁ ^ (p.2.2.1 : ℤ) * e₂ ^ (-(p.2.1 : ℤ))) * e₂ ^ (p.2.2.2 : ℤ) := by rw [hc2.eq]
          _ = (e₁ ^ (-(p.1 : ℤ)) * e₁ ^ (p.2.2.1 : ℤ)) * (e₂ ^ (-(p.2.1 : ℤ)) * e₂ ^ (p.2.2.2 : ℤ)) := by group
          _ = e₁ ^ ((p.2.2.1 : ℤ) - (p.1 : ℤ)) * e₂ ^ ((p.2.2.2 : ℤ) - (p.2.1 : ℤ)) := by
              rw [← _root_.zpow_add, ← _root_.zpow_add]; congr 2 <;> ring
      have hinner : ⟪π (e₁ ^ p.1 * e₂ ^ p.2.1) w, π (e₁ ^ p.2.2.1 * e₂ ^ p.2.2.2) w⟫_ℂ =
          ⟪w, π (e₁ ^ ((p.2.2.1 : ℤ) - (p.1 : ℤ)) * e₂ ^ ((p.2.2.2 : ℤ) - (p.2.1 : ℤ))) w⟫_ℂ := by
        rw [← (π (e₁ ^ p.1 * e₂ ^ p.2.1)⁻¹).inner_map_map, rep_inv_mul, ← rep_mul, hgrp]
      rw [hinner, ← mul_assoc, ← mul_assoc, hmf]
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_mul_const, integral_mFourier_T2]
    have hcond : ∀ p : (ℕ × ℕ) × (ℕ × ℕ),
        (k + ![(p.1.1 : ℤ) - (p.2.1 : ℤ), (p.1.2 : ℤ) - (p.2.2 : ℤ)] = 0) ↔
          ((p.2.1 : ℤ) - (p.1.1 : ℤ) = k 0 ∧ (p.2.2 : ℤ) - (p.1.2 : ℤ) = k 1) := by
      intro p
      rw [funext_iff, Fin.forall_fin_two]
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    have hsum_filt :
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N) ×ˢ (Finset.range N ×ˢ Finset.range N),
          (if k + ![(p.1.1 : ℤ) - (p.2.1 : ℤ), (p.1.2 : ℤ) - (p.2.2 : ℤ)] = 0 then (1 : ℂ) else 0) *
            ⟪w, π (e₁ ^ ((p.2.1 : ℤ) - (p.1.1 : ℤ)) * e₂ ^ ((p.2.2 : ℤ) - (p.1.2 : ℤ))) w⟫_ℂ =
        ∑ p ∈ ((Finset.range N ×ˢ Finset.range N) ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
            (fun p => (p.2.1 : ℤ) - (p.1.1 : ℤ) = k 0 ∧ (p.2.2 : ℤ) - (p.1.2 : ℤ) = k 1),
          ⟪w, π (e₁ ^ (k 0) * e₂ ^ (k 1)) w⟫_ℂ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : (p.2.1 : ℤ) - (p.1.1 : ℤ) = k 0 ∧ (p.2.2 : ℤ) - (p.1.2 : ℤ) = k 1
      · rw [if_pos ((hcond p).mpr hp), if_pos hp, one_mul, hp.1, hp.2]
      · rw [if_neg (fun h => hp ((hcond p).mp h)), if_neg hp, zero_mul]
    rw [hsum_filt, Finset.sum_const, nsmul_eq_mul]
    let eSwap : (ℕ × ℕ) × (ℕ × ℕ) ≃ (ℕ × ℕ) × (ℕ × ℕ) :=
      { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hcard : (((Finset.range N ×ˢ Finset.range N) ×ˢ (Finset.range N ×ˢ Finset.range N)).filter
        (fun p => (p.2.1 : ℤ) - (p.1.1 : ℤ) = k 0 ∧ (p.2.2 : ℤ) - (p.1.2 : ℤ) = k 1)).card =
        (N - (k 0).natAbs) * (N - (k 1).natAbs) := by
      rw [← card_sub_eq_int N (k 0) hN1, ← card_sub_eq_int N (k 1) hN2, ← Finset.card_product]
      refine Finset.card_bij (fun p _ => eSwap p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, eSwap, Equiv.coe_fn_mk] at hp ⊢
        exact ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2.1⟩, ⟨⟨hp.1.1.2, hp.1.2.2⟩, hp.2.2⟩⟩
      · intro _ _ _ _ h; exact eSwap.injective h
      · intro q hq
        refine ⟨eSwap.symm q, ?_, eSwap.apply_symm_apply q⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, eSwap, Equiv.coe_fn_symm_mk] at hq ⊢
        exact ⟨⟨⟨hq.1.1.1, hq.2.1.1⟩, ⟨hq.1.1.2, hq.2.1.2⟩⟩, hq.1.2, hq.2.2⟩
    rw [hcard, Nat.cast_mul]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hNne]
  · intro p _
    exact ((UnitAddTorus.mFourier (d := Fin 2) _).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma integral_fejerSum_norm_sq {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂)
    {N : ℕ} (hN : 1 ≤ N) (w : V) :
    ∫ θ : T2, ‖fejerSum π e₁ e₂ N θ w‖ ^ 2 = ‖w‖ ^ 2 := by
  have h := fejerFunc_mFourier π he₁₂ 0 N hN (by simp) (by simp) w
  simp only [UnitAddTorus.mFourier_zero, Pi.zero_apply, Int.natAbs_zero, Nat.sub_zero,
    zpow_zero, mul_one, rep_one] at h
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_self hNne, one_mul, one_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  have hre := congrArg Complex.re h
  dsimp only [fejerFunc] at hre
  simp only [ContinuousMap.one_apply, one_mul] at hre
  have hof : ∫ θ : T2, ((‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ) =
      ((∫ θ : T2, ‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [hof, Complex.ofReal_re] at hre
  exact hre.trans (Complex.ofReal_re _)

lemma norm_fejerFunc_le {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂)
    {N : ℕ} (hN : 1 ≤ N) (f : C(T2, ℂ)) (w : V) :
    ‖fejerFunc π e₁ e₂ N f w‖ ≤ ‖f‖ * ‖w‖ ^ 2 := by
  dsimp only [fejerFunc]
  have hint_sq : Integrable (fun θ : T2 => ‖fejerSum π e₁ e₂ N θ w‖ ^ 2) :=
    (((continuous_fejerSum π e₁ e₂ N w).norm).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ‖∫ θ : T2, f θ * ((‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ)‖
      ≤ ∫ θ : T2, ‖f θ * ((‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ : T2, ‖f‖ * ‖fejerSum π e₁ e₂ N θ w‖ ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hint_sq.const_mul _) (Filter.Eventually.of_forall fun θ => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm θ) (sq_nonneg _)
    _ = ‖f‖ * ‖w‖ ^ 2 := by rw [integral_const_mul, integral_fejerSum_norm_sq π he₁₂ hN w]

lemma norm_fejerFunc_sub_w_le {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂)
    {N : ℕ} (hN : 1 ≤ N) (f : C(T2, ℂ)) {w₁ w₂ : V} (hnorm : ‖w₁‖ = ‖w₂‖) :
    ‖fejerFunc π e₁ e₂ N f w₁ - fejerFunc π e₁ e₂ N f w₂‖ ≤ 2 * ‖f‖ * ‖w₁‖ * ‖w₁ - w₂‖ := by
  have hsub : fejerFunc π e₁ e₂ N f w₁ - fejerFunc π e₁ e₂ N f w₂ =
      ∫ θ : T2, f θ * (((‖fejerSum π e₁ e₂ N θ w₁‖ ^ 2 - ‖fejerSum π e₁ e₂ N θ w₂‖ ^ 2 : ℝ) : ℂ)) := by
    dsimp only [fejerFunc]
    rw [← integral_sub (integrable_fejer_integrand π e₁ e₂ N f w₁) (integrable_fejer_integrand π e₁ e₂ N f w₂)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only; rw [Complex.ofReal_sub, mul_sub]
  rw [hsub]
  have hS_sub : ∀ θ : T2, fejerSum π e₁ e₂ N θ (w₁ - w₂) = fejerSum π e₁ e₂ N θ w₁ - fejerSum π e₁ e₂ N θ w₂ := fun θ => by
    dsimp only [fejerSum]; simp_rw [map_sub, smul_sub, Finset.sum_sub_distrib, smul_sub]
  by_cases h0 : ‖w₁‖ = 0
  · have hw1 : w₁ = 0 := norm_eq_zero.mp h0
    have hw2 : w₂ = 0 := norm_eq_zero.mp (hnorm ▸ h0)
    subst hw1; subst hw2; simp [fejerSum]
  · by_cases hd0 : ‖w₁ - w₂‖ = 0
    · have heq : w₁ = w₂ := sub_eq_zero.mp (norm_eq_zero.mp hd0)
      subst heq; simp
    · have hw1_pos : 0 < ‖w₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hd_pos : 0 < ‖w₁ - w₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
      set t : ℝ := ‖w₁ - w₂‖ / (2 * ‖w₁‖)
      have ht_pos : 0 < t := by positivity
      have hint1 : Integrable (fun θ : T2 => ‖fejerSum π e₁ e₂ N θ w₁‖ ^ 2) :=
        (((continuous_fejerSum π e₁ e₂ N w₁).norm).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun θ : T2 => ‖fejerSum π e₁ e₂ N θ w₂‖ ^ 2) :=
        (((continuous_fejerSum π e₁ e₂ N w₂).norm).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hintd : Integrable (fun θ : T2 => ‖fejerSum π e₁ e₂ N θ (w₁ - w₂)‖ ^ 2) :=
        (((continuous_fejerSum π e₁ e₂ N (w₁ - w₂)).norm).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint12 : Integrable (fun θ : T2 => t * (‖fejerSum π e₁ e₂ N θ w₁‖ ^ 2 + ‖fejerSum π e₁ e₂ N θ w₂‖ ^ 2)) :=
        (hint1.add hint2).const_mul t
      have hintd' : Integrable (fun θ : T2 => (2 * t)⁻¹ * ‖fejerSum π e₁ e₂ N θ (w₁ - w₂)‖ ^ 2) :=
        hintd.const_mul (2 * t)⁻¹
      have hdom : Integrable (fun θ : T2 =>
          ‖f‖ * (t * (‖fejerSum π e₁ e₂ N θ w₁‖ ^ 2 + ‖fejerSum π e₁ e₂ N θ w₂‖ ^ 2) +
            (2 * t)⁻¹ * ‖fejerSum π e₁ e₂ N θ (w₁ - w₂)‖ ^ 2)) :=
        (hint12.add hintd').const_mul ‖f‖
      calc ‖∫ θ : T2, f θ * (((‖fejerSum π e₁ e₂ N θ w₁‖ ^ 2 - ‖fejerSum π e₁ e₂ N θ w₂‖ ^ 2 : ℝ) : ℂ))‖
          ≤ ∫ θ : T2, ‖f θ * (((‖fejerSum π e₁ e₂ N θ w₁‖ ^ 2 - ‖fejerSum π e₁ e₂ N θ w₂‖ ^ 2 : ℝ) : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ θ : T2, ‖f‖ * (t * (‖fejerSum π e₁ e₂ N θ w₁‖ ^ 2 + ‖fejerSum π e₁ e₂ N θ w₂‖ ^ 2) +
              (2 * t)⁻¹ * ‖fejerSum π e₁ e₂ N θ (w₁ - w₂)‖ ^ 2) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom
              (Filter.Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            set a := ‖fejerSum π e₁ e₂ N θ w₁‖
            set b := ‖fejerSum π e₁ e₂ N θ w₂‖
            set c := ‖fejerSum π e₁ e₂ N θ (w₁ - w₂)‖
            have hcab : |a - b| ≤ c := by
              dsimp only [a, b, c]; rw [hS_sub θ]; exact abs_norm_sub_norm_le _ _
            have hdiff : |a ^ 2 - b ^ 2| ≤ (a + b) * c := by
              rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul,
                abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_left hcab (add_nonneg (norm_nonneg _) (norm_nonneg _))
            have hamgm : (a + b) * c ≤ t * (a ^ 2 + b ^ 2) + (2 * t)⁻¹ * c ^ 2 := by
              have hsq1 : (2 * t) * ((a + b) * c) ≤ (2 * t) * (t * (a ^ 2 + b ^ 2) + (2 * t)⁻¹ * c ^ 2) := by
                have heq : (2 * t) * (t * (a ^ 2 + b ^ 2) + (2 * t)⁻¹ * c ^ 2) =
                    2 * t ^ 2 * (a ^ 2 + b ^ 2) + c ^ 2 := by field_simp [ne_of_gt ht_pos]
                rw [heq]
                have h2ab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
                have hsq2 : 0 ≤ (t * (a + b) - c) ^ 2 := sq_nonneg _
                nlinarith [sq_nonneg t]
              exact le_of_mul_le_mul_left hsq1 (by positivity)
            exact mul_le_mul (f.norm_coe_le_norm θ) (hdiff.trans hamgm) (abs_nonneg _) (norm_nonneg f)
        _ = ‖f‖ * (t * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) + (2 * t)⁻¹ * ‖w₁ - w₂‖ ^ 2) := by
            rw [integral_const_mul, integral_add hint12 hintd', integral_const_mul, integral_add hint1 hint2,
              integral_const_mul, integral_fejerSum_norm_sq π he₁₂ hN w₁,
              integral_fejerSum_norm_sq π he₁₂ hN w₂, integral_fejerSum_norm_sq π he₁₂ hN (w₁ - w₂)]
        _ = 2 * ‖f‖ * ‖w₁‖ * ‖w₁ - w₂‖ := by
            rw [← hnorm]; dsimp only [t]; field_simp [ne_of_gt hw1_pos, ne_of_gt hd_pos]; ring

/-- Existence of the limiting spectral functional `specL` for every `f : C(T2, ℂ)`. -/
lemma fejerFunc_cauchy {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (f : C(T2, ℂ)) (w : V) :
    ∃ L : ℂ, Tendsto (fun N => fejerFunc π e₁ e₂ N f w) atTop (𝓝 L) := by
  have hspan : ∀ p ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))),
      ∃ L : ℂ, Tendsto (fun N => fejerFunc π e₁ e₂ N p w) atTop (𝓝 L) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      refine ⟨⟪w, π (e₁ ^ (k 0) * e₂ ^ (k 1)) w⟫_ℂ, ?_⟩
      have ht : ∀ a : ℕ, Tendsto (fun N : ℕ => (((N - a : ℕ) : ℂ) / (N : ℂ))) atTop (𝓝 (1 : ℂ)) := fun a => by
        have h1 : Tendsto (fun N : ℕ => (1 : ℂ) - ((a : ℂ) / (N : ℂ))) atTop (𝓝 (1 : ℂ)) := by
          have hinv : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
            have := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
            simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast] using
              (Complex.continuous_ofReal.tendsto 0).comp this
          have hmul : Tendsto (fun N : ℕ => (a : ℂ) * (N : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
            simpa using hinv.const_mul (a : ℂ)
          simpa [div_eq_mul_inv] using tendsto_const_nhds.sub hmul
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (max a 1)] with N hN
        have hNa : a ≤ N := le_trans (le_max_left _ _) hN
        have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hNa]; field_simp [hNne]
      have hprod := ((ht (k 0).natAbs).mul (ht (k 1).natAbs)).mul_const ⟪w, π (e₁ ^ (k 0) * e₂ ^ (k 1)) w⟫_ℂ
      simp only [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (max 1 (max (k 0).natAbs (k 1).natAbs))] with N hN
      exact (fejerFunc_mFourier π he₁₂ k N (le_trans (le_max_left _ _) hN)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)) w).symm
    | zero =>
      refine ⟨0, tendsto_const_nhds.congr fun N => by simp [fejerFunc]⟩
    | add x y _ _ hx hy =>
      obtain ⟨Lx, hLx⟩ := hx; obtain ⟨Ly, hLy⟩ := hy
      refine ⟨Lx + Ly, (hLx.add hLy).congr fun N => ?_⟩
      dsimp only [fejerFunc]
      rw [← integral_add (integrable_fejer_integrand π e₁ e₂ N x w) (integrable_fejer_integrand π e₁ e₂ N y w)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_); simp [add_mul]
    | smul c x _ hx =>
      obtain ⟨Lx, hLx⟩ := hx
      refine ⟨c * Lx, (hLx.const_mul c).congr fun N => ?_⟩
      dsimp only [fejerFunc]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_); simp [mul_assoc]
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  by_cases hw0 : ‖w‖ = 0
  · refine ⟨1, fun m hm n hn => ?_⟩
    have hm0 := norm_fejerFunc_le π he₁₂ hm f w
    have hn0 := norm_fejerFunc_le π he₁₂ hn f w
    rw [hw0, zero_pow two_ne_zero, mul_zero, norm_le_zero_iff] at hm0 hn0
    rw [hm0, hn0, dist_self]; exact hε
  · have hwpos : 0 < ‖w‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)) 2
    have hmem : f ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
    obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / (3 * ‖w‖ ^ 2)) (by positivity)
    obtain ⟨Lp, hLp⟩ := hspan p hp
    have hcauchy_p := Metric.cauchySeq_iff.mp hLp.cauchySeq (ε / 3) (by positivity)
    obtain ⟨N0, hN0⟩ := hcauchy_p
    refine ⟨max N0 1, fun m hm n hn => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hsub_eq : ∀ k, fejerFunc π e₁ e₂ k f w - fejerFunc π e₁ e₂ k p w = fejerFunc π e₁ e₂ k (f - p) w := fun k => by
      dsimp only [fejerFunc]
      rw [← integral_sub (integrable_fejer_integrand π e₁ e₂ k f w) (integrable_fejer_integrand π e₁ e₂ k p w)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_); simp [sub_mul]
    have hfp : ‖f - p‖ < ε / (3 * ‖w‖ ^ 2) := by rwa [dist_eq_norm] at hdist
    have hm_err : dist (fejerFunc π e₁ e₂ m f w) (fejerFunc π e₁ e₂ m p w) < ε / 3 := by
      rw [dist_eq_norm, hsub_eq m]
      calc ‖fejerFunc π e₁ e₂ m (f - p) w‖ ≤ ‖f - p‖ * ‖w‖ ^ 2 := norm_fejerFunc_le π he₁₂ hm1 (f - p) w
        _ < (ε / (3 * ‖w‖ ^ 2)) * ‖w‖ ^ 2 := mul_lt_mul_of_pos_right hfp hwpos
        _ = ε / 3 := by field_simp [ne_of_gt hwpos]
    have hn_err : dist (fejerFunc π e₁ e₂ n p w) (fejerFunc π e₁ e₂ n f w) < ε / 3 := by
      rw [dist_comm, dist_eq_norm, hsub_eq n]
      calc ‖fejerFunc π e₁ e₂ n (f - p) w‖ ≤ ‖f - p‖ * ‖w‖ ^ 2 := norm_fejerFunc_le π he₁₂ hn1 (f - p) w
        _ < (ε / (3 * ‖w‖ ^ 2)) * ‖w‖ ^ 2 := mul_lt_mul_of_pos_right hfp hwpos
        _ = ε / 3 := by field_simp [ne_of_gt hwpos]
    have hmn_p := hN0 m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    calc dist (fejerFunc π e₁ e₂ m f w) (fejerFunc π e₁ e₂ n f w)
        ≤ dist (fejerFunc π e₁ e₂ m f w) (fejerFunc π e₁ e₂ m p w) +
          dist (fejerFunc π e₁ e₂ m p w) (fejerFunc π e₁ e₂ n p w) +
          dist (fejerFunc π e₁ e₂ n p w) (fejerFunc π e₁ e₂ n f w) := by
            linarith [dist_triangle (fejerFunc π e₁ e₂ m f w) (fejerFunc π e₁ e₂ m p w) (fejerFunc π e₁ e₂ n f w),
              dist_triangle (fejerFunc π e₁ e₂ m p w) (fejerFunc π e₁ e₂ n p w) (fejerFunc π e₁ e₂ n f w)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

def specL {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (f : C(T2, ℂ)) (w : V) : ℂ :=
  Classical.choose (fejerFunc_cauchy π he₁₂ f w)

lemma specL_tendsto {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (f : C(T2, ℂ)) (w : V) :
    Tendsto (fun N => fejerFunc π e₁ e₂ N f w) atTop (𝓝 (specL π he₁₂ f w)) :=
  Classical.choose_spec (fejerFunc_cauchy π he₁₂ f w)

lemma specL_mFourier {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (k : Fin 2 → ℤ) (w : V) :
    specL π he₁₂ (UnitAddTorus.mFourier (d := Fin 2) k) w = ⟪w, π (e₁ ^ (k 0) * e₂ ^ (k 1)) w⟫_ℂ := by
  have ht : ∀ a : ℕ, Tendsto (fun N : ℕ => (((N - a : ℕ) : ℂ) / (N : ℂ))) atTop (𝓝 (1 : ℂ)) := fun a => by
    have h1 : Tendsto (fun N : ℕ => (1 : ℂ) - ((a : ℂ) / (N : ℂ))) atTop (𝓝 (1 : ℂ)) := by
      have hinv : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
        have := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
        simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast] using
          (Complex.continuous_ofReal.tendsto 0).comp this
      have hmul : Tendsto (fun N : ℕ => (a : ℂ) * (N : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
        simpa using hinv.const_mul (a : ℂ)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub hmul
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max a 1)] with N hN
    have hNa : a ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hNa]; field_simp [hNne]
  have hprod := ((ht (k 0).natAbs).mul (ht (k 1).natAbs)).mul_const ⟪w, π (e₁ ^ (k 0) * e₂ ^ (k 1)) w⟫_ℂ
  simp only [one_mul] at hprod
  have hlim : Tendsto (fun N => fejerFunc π e₁ e₂ N (UnitAddTorus.mFourier (d := Fin 2) k) w)
      atTop (𝓝 ⟪w, π (e₁ ^ (k 0) * e₂ ^ (k 1)) w⟫_ℂ) := by
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 (max (k 0).natAbs (k 1).natAbs))] with N hN
    exact (fejerFunc_mFourier π he₁₂ k N (le_trans (le_max_left _ _) hN)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)) w).symm
  exact tendsto_nhds_unique (specL_tendsto π he₁₂ _ w) hlim

lemma specL_add {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (f g : C(T2, ℂ)) (w : V) :
    specL π he₁₂ (f + g) w = specL π he₁₂ f w + specL π he₁₂ g w := by
  have hsum : Tendsto (fun N => fejerFunc π e₁ e₂ N (f + g) w) atTop
      (𝓝 (specL π he₁₂ f w + specL π he₁₂ g w)) := by
    refine ((specL_tendsto π he₁₂ f w).add (specL_tendsto π he₁₂ g w)).congr fun N => ?_
    dsimp only [fejerFunc]
    rw [← integral_add (integrable_fejer_integrand π e₁ e₂ N f w) (integrable_fejer_integrand π e₁ e₂ N g w)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_); simp [add_mul]
  exact tendsto_nhds_unique (specL_tendsto π he₁₂ (f + g) w) hsum

lemma specL_smul {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (c : ℂ) (f : C(T2, ℂ)) (w : V) :
    specL π he₁₂ (c • f) w = c * specL π he₁₂ f w := by
  have hsm : Tendsto (fun N => fejerFunc π e₁ e₂ N (c • f) w) atTop (𝓝 (c * specL π he₁₂ f w)) := by
    refine ((specL_tendsto π he₁₂ f w).const_mul c).congr fun N => ?_
    dsimp only [fejerFunc]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_); simp [mul_assoc]
  exact tendsto_nhds_unique (specL_tendsto π he₁₂ (c • f) w) hsm

lemma specL_zero {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (w : V) :
    specL π he₁₂ 0 w = 0 := by
  have h := specL_smul π he₁₂ (0 : ℂ) (0 : C(T2, ℂ)) w
  rw [zero_smul ℂ (0 : C(T2, ℂ)), zero_mul] at h; exact h

lemma specL_sub {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (f g : C(T2, ℂ)) (w : V) :
    specL π he₁₂ (f - g) w = specL π he₁₂ f w - specL π he₁₂ g w := by
  rw [sub_eq_add_neg, specL_add, show -g = (-1 : ℂ) • g by ext; simp, specL_smul]; ring

lemma specL_norm_le {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (f : C(T2, ℂ)) (w : V) :
    ‖specL π he₁₂ f w‖ ≤ ‖f‖ * ‖w‖ ^ 2 :=
  le_of_tendsto ((specL_tendsto π he₁₂ f w).norm)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hN => norm_fejerFunc_le π he₁₂ hN f w⟩)

lemma specL_sub_w_le {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (f : C(T2, ℂ))
    {w₁ w₂ : V} (hnorm : ‖w₁‖ = ‖w₂‖) :
    ‖specL π he₁₂ f w₁ - specL π he₁₂ f w₂‖ ≤ 2 * ‖f‖ * ‖w₁‖ * ‖w₁ - w₂‖ :=
  le_of_tendsto (((specL_tendsto π he₁₂ f w₁).sub (specL_tendsto π he₁₂ f w₂)).norm)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hN => norm_fejerFunc_sub_w_le π he₁₂ hN f hnorm⟩)

def ofRealC (f : C(T2, ℝ)) : C(T2, ℂ) :=
  ⟨fun θ => (f θ : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

lemma specL_ofReal_mono {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂)
    {f g : C(T2, ℝ)} (hfg : ∀ θ, f θ ≤ g θ) (w : V) :
    (specL π he₁₂ (ofRealC f) w).re ≤ (specL π he₁₂ (ofRealC g) w).re := by
  refine le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp (specL_tendsto π he₁₂ (ofRealC f) w))
    ((Complex.continuous_re.tendsto _).comp (specL_tendsto π he₁₂ (ofRealC g) w))
    (Filter.Eventually.of_forall fun N => ?_)
  dsimp only [Function.comp_apply, fejerFunc, ofRealC, ContinuousMap.coe_mk]
  have hf_re : (∫ θ : T2, (f θ : ℂ) * ((‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ θ : T2, f θ * ‖fejerSum π e₁ e₂ N θ w‖ ^ 2 := by
    simp_rw [← Complex.ofReal_mul]
    have hof : ∫ θ : T2, ((f θ * ‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ) =
        ((∫ θ : T2, f θ * ‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [hof, Complex.ofReal_re]
  have hg_re : (∫ θ : T2, (g θ : ℂ) * ((‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ θ : T2, g θ * ‖fejerSum π e₁ e₂ N θ w‖ ^ 2 := by
    simp_rw [← Complex.ofReal_mul]
    have hof : ∫ θ : T2, ((g θ * ‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ) =
        ((∫ θ : T2, g θ * ‖fejerSum π e₁ e₂ N θ w‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [hof, Complex.ofReal_re]
  rw [hf_re, hg_re]
  refine integral_mono
    ((f.continuous.mul (((continuous_fejerSum π e₁ e₂ N w).norm).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((g.continuous.mul (((continuous_fejerSum π e₁ e₂ N w).norm).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun θ => mul_le_mul_of_nonneg_right (hfg θ) (sq_nonneg _))

lemma specL_comp_phiA {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ a : Γ} (he₁₂ : Commute e₁ e₂)
    (ha1 : a * e₁ * a⁻¹ = e₁) (ha2 : a * e₂ * a⁻¹ = e₁ * e₂)
    (k : ℤ) (f : C(T2, ℂ)) (w : V) :
    specL π he₁₂ (f.comp (phiA k)) w = specL π he₁₂ f (π (a ^ k) w) := by
  have hconj1 : ∀ m : ℤ, a ^ (-m) * e₁ * a ^ m = e₁ := fun m => by
    have h1 : a⁻¹ * e₁ * a = e₁ := by
      have := congrArg (fun z => a⁻¹ * z * a) ha1; simpa [mul_assoc] using this.symm
    have hnat : ∀ n : ℕ, a⁻¹ ^ n * e₁ * a ^ n = e₁ := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ, show a⁻¹ * a⁻¹ ^ n * e₁ * (a ^ n * a) = a⁻¹ * (a⁻¹ ^ n * e₁ * a ^ n) * a by group,
          ih, h1]
    cases m with
    | ofNat n =>
      rw [_root_.zpow_neg]
      change (a ^ (n : ℤ))⁻¹ * e₁ * a ^ (n : ℤ) = e₁
      rw [zpow_natCast, ← inv_pow]; exact hnat n
    | negSucc n =>
      have hpos : ∀ r : ℕ, a ^ r * e₁ * a⁻¹ ^ r = e₁ := fun r => by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ', pow_succ, show a * a ^ r * e₁ * (a⁻¹ ^ r * a⁻¹) = a * (a ^ r * e₁ * a⁻¹ ^ r) * a⁻¹ by group,
            ih, ha1]
      rw [Int.negSucc_eq, neg_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        _root_.zpow_neg, zpow_natCast, ← inv_pow]
      exact hpos (n + 1)
  have hconj2 : ∀ m : ℤ, a ^ (-m) * e₂ * a ^ m = e₁ ^ (-m) * e₂ := fun m => by
    have h1 : a⁻¹ * e₂ * a = e₁⁻¹ * e₂ := by
      have := congrArg (fun z => a⁻¹ * z * a) ha2
      have h1a : a⁻¹ * (e₁ * e₂) * a = (a⁻¹ * e₁ * a) * (a⁻¹ * e₂ * a) := by group
      have h1b : a⁻¹ * e₁ * a = e₁ := by simpa using hconj1 1
      rw [h1a, h1b] at this
      have h2 := congrArg (e₁⁻¹ * ·) this.symm; simpa [mul_assoc] using h2
    have he1_inv : ∀ r : ℕ, a⁻¹ * e₁⁻¹ ^ r * a = e₁⁻¹ ^ r := fun r => by
      have h1b : a⁻¹ * e₁ * a = e₁ := by simpa using hconj1 1
      have hinv : a⁻¹ * e₁⁻¹ * a = e₁⁻¹ := by
        have := congrArg (·⁻¹) h1b; simpa [mul_assoc] using this
      induction r with
      | zero => simp
      | succ r ih' =>
        rw [pow_succ, show a⁻¹ * (e₁⁻¹ ^ r * e₁⁻¹) * a = (a⁻¹ * e₁⁻¹ ^ r * a) * (a⁻¹ * e₁⁻¹ * a) by group,
          ih', hinv]
    have hnat : ∀ n : ℕ, a⁻¹ ^ n * e₂ * a ^ n = e₁⁻¹ ^ n * e₂ := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ, show a⁻¹ * a⁻¹ ^ n * e₂ * (a ^ n * a) = a⁻¹ * (a⁻¹ ^ n * e₂ * a ^ n) * a by group,
          ih, show a⁻¹ * (e₁⁻¹ ^ n * e₂) * a = (a⁻¹ * e₁⁻¹ ^ n * a) * (a⁻¹ * e₂ * a) by group,
          he1_inv n, h1, ← mul_assoc, ← pow_succ]
    have he1_p : ∀ r : ℕ, a * e₁ ^ r * a⁻¹ = e₁ ^ r := fun r => by
      induction r with
      | zero => simp
      | succ r ih' =>
        rw [pow_succ, show a * (e₁ ^ r * e₁) * a⁻¹ = (a * e₁ ^ r * a⁻¹) * (a * e₁ * a⁻¹) by group,
          ih', ha1]
    have hpos : ∀ r : ℕ, a ^ r * e₂ * a⁻¹ ^ r = e₁ ^ r * e₂ := fun r => by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', pow_succ, show a * a ^ r * e₂ * (a⁻¹ ^ r * a⁻¹) = a * (a ^ r * e₂ * a⁻¹ ^ r) * a⁻¹ by group,
          ih, show a * (e₁ ^ r * e₂) * a⁻¹ = (a * e₁ ^ r * a⁻¹) * (a * e₂ * a⁻¹) by group,
          he1_p r, ha2, ← mul_assoc, ← pow_succ]
    cases m with
    | ofNat n =>
      rw [_root_.zpow_neg, _root_.zpow_neg]
      change (a ^ (n : ℤ))⁻¹ * e₂ * a ^ (n : ℤ) = (e₁ ^ (n : ℤ))⁻¹ * e₂
      rw [zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      exact hnat n
    | negSucc n =>
      rw [Int.negSucc_eq, neg_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        _root_.zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
      exact hpos (n + 1)
  have hconj_pow : ∀ n : Fin 2 → ℤ,
      (a ^ k)⁻¹ * (e₁ ^ (n 0) * e₂ ^ (n 1)) * (a ^ k) = e₁ ^ (n 0 - k * n 1) * e₂ ^ (n 1) := by
    intro n
    let φ : Γ →* Γ := MulAut.conj (a ^ (-k))
    have hφ1 : φ e₁ = e₁ := by change a ^ (-k) * e₁ * (a ^ (-k))⁻¹ = e₁; rw [_root_.zpow_neg, inv_inv, ← _root_.zpow_neg]; exact hconj1 k
    have hφ2 : φ e₂ = e₁ ^ (-k) * e₂ := by change a ^ (-k) * e₂ * (a ^ (-k))⁻¹ = _; rw [_root_.zpow_neg, inv_inv, ← _root_.zpow_neg]; exact hconj2 k
    have hφ_eq : (a ^ k)⁻¹ * (e₁ ^ (n 0) * e₂ ^ (n 1)) * (a ^ k) = φ (e₁ ^ (n 0) * e₂ ^ (n 1)) := by
      change _ = a ^ (-k) * (e₁ ^ (n 0) * e₂ ^ (n 1)) * (a ^ (-k))⁻¹; rw [_root_.zpow_neg, inv_inv]
    rw [hφ_eq, map_mul, map_zpow, map_zpow, hφ1, hφ2,
      (he₁₂.zpow_left (-k)).mul_zpow, ← mul_assoc, ← _root_.zpow_mul, ← _root_.zpow_add]
    congr 2; ring
  have hspan : ∀ p ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))),
      specL π he₁₂ (p.comp (phiA k)) w = specL π he₁₂ p (π (a ^ k) w) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, rfl⟩ := hg
      rw [mFourier_comp_phiA, specL_mFourier, specL_mFourier]
      have hstep : ⟪π (a ^ k) w, π (e₁ ^ (n 0) * e₂ ^ (n 1)) (π (a ^ k) w)⟫_ℂ =
          ⟪w, π ((a ^ k)⁻¹ * (e₁ ^ (n 0) * e₂ ^ (n 1)) * a ^ k) w⟫_ℂ := by
        rw [← (π (a ^ k)⁻¹).inner_map_map, rep_inv_mul, ← rep_mul, ← rep_mul]
      rw [hstep, hconj_pow n]; rfl
    | zero =>
      have h0 : (0 : C(T2, ℂ)).comp (phiA k) = 0 := by ext; rfl
      rw [h0, specL_zero, specL_zero]
    | add x y _ _ hx hy =>
      have hadd : (x + y).comp (phiA k) = x.comp (phiA k) + y.comp (phiA k) := by ext; rfl
      rw [hadd, specL_add, specL_add, hx, hy]
    | smul c x _ hx =>
      have hsm : (c • x).comp (phiA k) = c • (x.comp (phiA k)) := by ext; rfl
      rw [hsm, specL_smul, specL_smul, hx]
  by_contra hne
  have hpos : 0 < ‖specL π he₁₂ (f.comp (phiA k)) w - specL π he₁₂ f (π (a ^ k) w)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  by_cases hw0 : ‖w‖ = 0
  · have h1 := specL_norm_le π he₁₂ (f.comp (phiA k)) w
    have h2 := specL_norm_le π he₁₂ f (π (a ^ k) w)
    rw [(π (a ^ k)).norm_map, hw0, zero_pow two_ne_zero, mul_zero, norm_le_zero_iff] at h2
    rw [hw0, zero_pow two_ne_zero, mul_zero, norm_le_zero_iff] at h1
    exact hne (by rw [h1, h2])
  · have hwpos : 0 < ‖w‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)) 2
    set ε := ‖specL π he₁₂ (f.comp (phiA k)) w - specL π he₁₂ f (π (a ^ k) w)‖
    have hmem : f ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
    obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / (3 * ‖w‖ ^ 2)) (by positivity)
    have hfp : ‖f - p‖ < ε / (3 * ‖w‖ ^ 2) := by rwa [dist_eq_norm] at hdist
    have hcomp_le : ‖(f - p).comp (phiA k)‖ ≤ ‖f - p‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun θ => (f - p).norm_coe_le_norm (phiA k θ)
    have h1 : ‖specL π he₁₂ (f.comp (phiA k)) w - specL π he₁₂ (p.comp (phiA k)) w‖ < ε / 3 := by
      rw [← specL_sub, show f.comp (phiA k) - p.comp (phiA k) = (f - p).comp (phiA k) by ext; rfl]
      calc ‖specL π he₁₂ ((f - p).comp (phiA k)) w‖ ≤ ‖(f - p).comp (phiA k)‖ * ‖w‖ ^ 2 := specL_norm_le π he₁₂ _ w
        _ ≤ ‖f - p‖ * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hcomp_le (le_of_lt hwpos)
        _ < (ε / (3 * ‖w‖ ^ 2)) * ‖w‖ ^ 2 := mul_lt_mul_of_pos_right hfp hwpos
        _ = ε / 3 := by field_simp [ne_of_gt hwpos]
    have h2 : ‖specL π he₁₂ p (π (a ^ k) w) - specL π he₁₂ f (π (a ^ k) w)‖ < ε / 3 := by
      rw [norm_sub_rev, ← specL_sub]
      calc ‖specL π he₁₂ (f - p) (π (a ^ k) w)‖ ≤ ‖f - p‖ * ‖π (a ^ k) w‖ ^ 2 := specL_norm_le π he₁₂ _ _
        _ = ‖f - p‖ * ‖w‖ ^ 2 := by rw [(π (a ^ k)).norm_map]
        _ < (ε / (3 * ‖w‖ ^ 2)) * ‖w‖ ^ 2 := mul_lt_mul_of_pos_right hfp hwpos
        _ = ε / 3 := by field_simp [ne_of_gt hwpos]
    have htri : ε ≤ ‖specL π he₁₂ (f.comp (phiA k)) w - specL π he₁₂ (p.comp (phiA k)) w‖ +
        ‖specL π he₁₂ p (π (a ^ k) w) - specL π he₁₂ f (π (a ^ k) w)‖ := by
      dsimp only [ε]; rw [← hspan p hp]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith

lemma specL_comp_phiB {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ b : Γ} (he₁₂ : Commute e₁ e₂)
    (hb1 : b * e₁ * b⁻¹ = e₁ * e₂) (hb2 : b * e₂ * b⁻¹ = e₂)
    (k : ℤ) (f : C(T2, ℂ)) (w : V) :
    specL π he₁₂ (f.comp (phiB k)) w = specL π he₁₂ f (π (b ^ k) w) := by
  let sw : C(T2, T2) := ⟨fun p i => p (1 - i), continuous_pi fun i => by fin_cases i <;> exact continuous_apply _⟩
  have hsw_inv : ∀ p, sw (sw p) = p := fun p => by ext i; fin_cases i <;> rfl
  have hfejer_sw : ∀ (N : ℕ) (g : C(T2, ℂ)) (u : V),
      fejerFunc π e₁ e₂ N g u = fejerFunc π e₂ e₁ N (g.comp sw) u := fun N g u => by
    dsimp only [fejerFunc]
    have hS : ∀ θ : T2, fejerSum π e₂ e₁ N (sw θ) u = fejerSum π e₁ e₂ N θ u := fun θ => by
      dsimp only [fejerSum]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      have hmf : UnitAddTorus.mFourier (d := Fin 2) ![-(n : ℤ), -(m : ℤ)] (sw θ) =
          UnitAddTorus.mFourier (d := Fin 2) ![-(m : ℤ), -(n : ℤ)] θ := by
        change ∏ i : Fin 2, fourier (T := (1 : ℝ)) _ _ = ∏ i : Fin 2, fourier (T := (1 : ℝ)) _ _
        rw [Fin.prod_univ_two, Fin.prod_univ_two]
        change fourier (T := (1 : ℝ)) (-(n : ℤ)) (θ 1) * fourier (T := (1 : ℝ)) (-(m : ℤ)) (θ 0) =
          fourier (T := (1 : ℝ)) (-(m : ℤ)) (θ 0) * fourier (T := (1 : ℝ)) (-(n : ℤ)) (θ 1)
        ring
      rw [hmf, (he₁₂.pow_left m).pow_right n |>.eq]
    let swE : T2 ≃ᵐ T2 :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => UnitAddCircle) (Equiv.subLeft (1 : Fin 2))
    have hswE : ∀ θ : T2, swE θ = sw θ := fun θ => by
      ext i; fin_cases i <;> rfl
    have hmp : MeasurePreserving swE volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => volume) (Equiv.subLeft (1 : Fin 2))
    rw [← hmp.integral_comp' (g := fun θ => (g.comp sw) θ * ((‖fejerSum π e₂ e₁ N θ u‖ ^ 2 : ℝ) : ℂ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only [Function.comp_apply]
    rw [hswE θ, ContinuousMap.comp_apply, hsw_inv, hS]
  have hspec_sw : ∀ (g : C(T2, ℂ)) (u : V),
      specL π he₁₂ g u = specL π he₁₂.symm (g.comp sw) u := fun g u =>
    tendsto_nhds_unique (specL_tendsto π he₁₂ g u)
      ((specL_tendsto π he₁₂.symm (g.comp sw) u).congr fun N => (hfejer_sw N g u).symm)
  rw [hspec_sw (f.comp (phiB k)) w, hspec_sw f (π (b ^ k) w)]
  have hcomm : (f.comp (phiB k)).comp sw = (f.comp sw).comp (phiA k) := by
    ext p; change f (phiB k (sw p)) = f (sw (phiA k p))
    congr 1; ext i; fin_cases i <;> rfl
  rw [hcomm]
  exact specL_comp_phiA π he₁₂.symm hb2 (by rw [hb1, he₁₂.eq]) k (f.comp sw) w

lemma specL_torusE {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂) (w : V) :
    (specL π he₁₂ (ofRealC ⟨torusE, continuous_torusE⟩) w).re =
      ‖π e₁ w - w‖ ^ 2 + ‖π e₂ w - w‖ ^ 2 := by
  have h1D : ∀ (i : Fin 2) (θ : T2),
      ((‖UnitAddTorus.mFourier (d := Fin 2) (Pi.single i 1) θ - 1‖ ^ 2 : ℝ) : ℂ) =
        (2 : ℂ) * UnitAddTorus.mFourier (d := Fin 2) 0 θ -
        UnitAddTorus.mFourier (d := Fin 2) (Pi.single i 1) θ -
        UnitAddTorus.mFourier (d := Fin 2) (-Pi.single i 1) θ := by
    intro i θ
    set z := UnitAddTorus.mFourier (d := Fin 2) (Pi.single i 1) θ
    have hz1 : ‖z‖ = 1 := by
      dsimp only [z]; rw [UnitAddTorus.mFourier_single, fourier_apply]; exact Circle.norm_coe _
    have hconj : (starRingEnd ℂ) z = UnitAddTorus.mFourier (d := Fin 2) (-Pi.single i 1) θ :=
      (UnitAddTorus.mFourier_neg (n := Pi.single i 1) (x := θ)).symm
    have hmul : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sub, map_one, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one, ← hconj]
    linear_combination hmul
  let m0 := UnitAddTorus.mFourier (d := Fin 2) 0
  let m1 := UnitAddTorus.mFourier (d := Fin 2) (Pi.single 0 1)
  let m1' := UnitAddTorus.mFourier (d := Fin 2) (-Pi.single 0 1)
  let m2 := UnitAddTorus.mFourier (d := Fin 2) (Pi.single 1 1)
  let m2' := UnitAddTorus.mFourier (d := Fin 2) (-Pi.single 1 1)
  have heq : ofRealC ⟨torusE, continuous_torusE⟩ =
      ((2 : ℂ) • m0 - m1 - m1') + ((2 : ℂ) • m0 - m2 - m2') := by
    ext θ; simp only [ofRealC, torusE, ContinuousMap.coe_mk, Complex.ofReal_add,
      ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [h1D 0 θ, h1D 1 θ]
  rw [heq, specL_add, specL_sub, specL_sub, specL_sub, specL_sub, specL_smul]
  simp only [m0, m1, m1', m2, m2', specL_mFourier]
  have hsingle0 : e₁ ^ ((Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) 0) * e₂ ^ ((Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) 1) = e₁ := by simp
  have hsingle0' : e₁ ^ ((-Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) 0) * e₂ ^ ((-Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) 1) = e₁⁻¹ := by simp
  have hsingle1 : e₁ ^ ((Pi.single 1 (1 : ℤ) : Fin 2 → ℤ) 0) * e₂ ^ ((Pi.single 1 (1 : ℤ) : Fin 2 → ℤ) 1) = e₂ := by simp
  have hsingle1' : e₁ ^ ((-Pi.single 1 (1 : ℤ) : Fin 2 → ℤ) 0) * e₂ ^ ((-Pi.single 1 (1 : ℤ) : Fin 2 → ℤ) 1) = e₂⁻¹ := by simp
  simp only [Pi.zero_apply, zpow_zero, mul_one, rep_one, hsingle0, hsingle0', hsingle1, hsingle1']
  have hnorm_g : ∀ g : Γ, ‖π g w - w‖ ^ 2 = (2 * ⟪w, w⟫_ℂ - ⟪w, π g w⟫_ℂ - ⟪w, π g⁻¹ w⟫_ℂ).re := fun g => by
    have h1 := norm_sub_sq (𝕜 := ℂ) (π g w) w
    rw [(π g).norm_map] at h1
    have h2 : ⟪w, π g⁻¹ w⟫_ℂ = ⟪π g w, w⟫_ℂ := by
      rw [← (π g).inner_map_map w (π g⁻¹ w), rep_mul_inv]
    have h3 : (⟪w, π g w⟫_ℂ).re = (⟪π g w, w⟫_ℂ).re := by
      rw [← inner_conj_symm]; exact Complex.conj_re _
    have h4 : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; exact Complex.ofReal_re _
    rw [h2, Complex.sub_re, Complex.sub_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, h4, h3]
    change _ = 2 * ‖w‖ ^ 2 - RCLike.re ⟪π g w, w⟫_ℂ - RCLike.re ⟪π g w, w⟫_ℂ
    linarith
  rw [Complex.add_re, hnorm_g e₁, hnorm_g e₂]

lemma specL_fejer2D {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂)
    {M : ℕ} (_hM : 1 ≤ M) (w : V) :
    (specL π he₁₂ (ofRealC ⟨fejer2D M, continuous_fejer2D M⟩) w).re =
      ‖(((M : ℂ) ^ 2)⁻¹) • ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, π (e₁ ^ m * e₂ ^ n) w‖ ^ 2 := by
  let S4 := (Finset.range M ×ˢ Finset.range M) ×ˢ (Finset.range M ×ˢ Finset.range M)
  have heq : ofRealC ⟨fejer2D M, continuous_fejer2D M⟩ =
      ((((M : ℂ) ^ 2)⁻¹) ^ 2) • ∑ p ∈ S4,
        UnitAddTorus.mFourier (d := Fin 2) ![(p.2.1 : ℤ) - (p.1.1 : ℤ), (p.2.2 : ℤ) - (p.1.2 : ℤ)] := by
    ext θ
    simp only [ofRealC, fejer2D, ContinuousMap.coe_mk, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, ← Complex.mul_conj]
    simp only [map_mul, map_inv₀, map_natCast, map_sum, ← fourier_neg]
    have hcoeff : ((M : ℂ)⁻¹ * ∑ m ∈ Finset.range M, fourier (m : ℤ) (θ 0)) *
        ((M : ℂ)⁻¹ * ∑ m' ∈ Finset.range M, fourier (-(m' : ℤ)) (θ 0)) *
        (((M : ℂ)⁻¹ * ∑ n ∈ Finset.range M, fourier (n : ℤ) (θ 1)) *
        ((M : ℂ)⁻¹ * ∑ n' ∈ Finset.range M, fourier (-(n' : ℤ)) (θ 1))) =
        ((((M : ℂ) ^ 2)⁻¹) ^ 2) *
          ((∑ m' ∈ Finset.range M, fourier (-(m' : ℤ)) (θ 0)) * (∑ m ∈ Finset.range M, fourier (m : ℤ) (θ 0)) *
          ((∑ n' ∈ Finset.range M, fourier (-(n' : ℤ)) (θ 1)) * (∑ n ∈ Finset.range M, fourier (n : ℤ) (θ 1)))) := by
      ring
    rw [hcoeff]; congr 1
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun (p : (ℕ × ℕ) × (ℕ × ℕ)) _ => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S4, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases p₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
      simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    · intro q hq
      refine ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)), ?_, rfl⟩
      simp only [S4, Finset.mem_product, Finset.mem_range] at hq ⊢
      exact ⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2, hq.2.2⟩⟩
    · intro p _
      change (fourier (T := (1 : ℝ)) (-(p.1.1 : ℤ)) (θ 0) * fourier (T := (1 : ℝ)) (p.1.2 : ℤ) (θ 0)) *
          (fourier (T := (1 : ℝ)) (-(p.2.1 : ℤ)) (θ 1) * fourier (T := (1 : ℝ)) (p.2.2 : ℤ) (θ 1)) =
        ∏ i : Fin 2, fourier (T := (1 : ℝ)) (![(p.1.2 : ℤ) - (p.1.1 : ℤ), (p.2.2 : ℤ) - (p.2.1 : ℤ)] i) (θ i)
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg, fourier_add,
        add_comm (p.1.2 : ℤ), add_comm (p.2.2 : ℤ)]
  have hspec_sum : ∀ (s : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (F : ((ℕ × ℕ) × (ℕ × ℕ)) → C(T2, ℂ)),
      specL π he₁₂ (∑ p ∈ s, F p) w = ∑ p ∈ s, specL π he₁₂ (F p) w := by
    intro s F
    classical
    induction s using Finset.induction with
    | empty => simp [specL_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, specL_add, ih]
  rw [heq, specL_smul, hspec_sum]
  simp_rw [specL_mFourier]
  have hrhs : (((‖(((M : ℂ) ^ 2)⁻¹) • ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, π (e₁ ^ m * e₂ ^ n) w‖ ^ 2 : ℝ) : ℂ)) =
      ((((M : ℂ) ^ 2)⁻¹) ^ 2) * ∑ p ∈ S4,
        ⟪w, π (e₁ ^ ((p.2.1 : ℤ) - (p.1.1 : ℤ)) * e₂ ^ ((p.2.2 : ℤ) - (p.1.2 : ℤ))) w⟫_ℂ := by
    rw [show ((‖(((M : ℂ) ^ 2)⁻¹) • ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, π (e₁ ^ m * e₂ ^ n) w‖ ^ 2 : ℝ) : ℂ) =
      ⟪(((M : ℂ) ^ 2)⁻¹) • ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, π (e₁ ^ m * e₂ ^ n) w,
        (((M : ℂ) ^ 2)⁻¹) • ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, π (e₁ ^ m * e₂ ^ n) w⟫_ℂ by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl]
    rw [inner_smul_left, inner_smul_right,
      show (starRingEnd ℂ) (((M : ℂ) ^ 2)⁻¹) = ((M : ℂ) ^ 2)⁻¹ by rw [map_inv₀, map_pow, map_natCast],
      ← mul_assoc, ← sq]
    congr 1
    rw [sum_inner]
    simp_rw [sum_inner, inner_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => ((p.1, p.2.1), (p.2.2.1, p.2.2.2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S4, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a1, b1, c1, d1⟩; rcases p₂ with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    · intro q hq
      refine ⟨(q.1.1, q.1.2, q.2.1, q.2.2), ?_, rfl⟩
      simp only [S4, Finset.mem_product, Finset.mem_range] at hq ⊢
      exact ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩
    · intro p _
      rw [← (π (e₁ ^ p.1 * e₂ ^ p.2.1)⁻¹).inner_map_map, rep_inv_mul, ← rep_mul]
      refine congrArg (fun g => ⟪w, π g w⟫_ℂ) ?_
      rw [_root_.mul_inv_rev, ← zpow_natCast e₁, ← zpow_natCast e₂, ← zpow_natCast e₁, ← zpow_natCast e₂,
        ← _root_.zpow_neg, ← _root_.zpow_neg]
      have hc1 : Commute (e₂ ^ (-(p.2.1 : ℤ))) (e₁ ^ (-(p.1 : ℤ))) := (he₁₂.symm.zpow_left _).zpow_right _
      have hc2 : Commute (e₂ ^ (-(p.2.1 : ℤ))) (e₁ ^ (p.2.2.1 : ℤ)) := (he₁₂.symm.zpow_left _).zpow_right _
      calc e₂ ^ (-(p.2.1 : ℤ)) * e₁ ^ (-(p.1 : ℤ)) * (e₁ ^ (p.2.2.1 : ℤ) * e₂ ^ (p.2.2.2 : ℤ))
          = (e₁ ^ (-(p.1 : ℤ)) * e₂ ^ (-(p.2.1 : ℤ))) * (e₁ ^ (p.2.2.1 : ℤ) * e₂ ^ (p.2.2.2 : ℤ)) := by rw [hc1.eq]
        _ = e₁ ^ (-(p.1 : ℤ)) * (e₂ ^ (-(p.2.1 : ℤ)) * e₁ ^ (p.2.2.1 : ℤ)) * e₂ ^ (p.2.2.2 : ℤ) := by group
        _ = e₁ ^ (-(p.1 : ℤ)) * (e₁ ^ (p.2.2.1 : ℤ) * e₂ ^ (-(p.2.1 : ℤ))) * e₂ ^ (p.2.2.2 : ℤ) := by rw [hc2.eq]
        _ = (e₁ ^ (-(p.1 : ℤ)) * e₁ ^ (p.2.2.1 : ℤ)) * (e₂ ^ (-(p.2.1 : ℤ)) * e₂ ^ (p.2.2.2 : ℤ)) := by group
        _ = e₁ ^ ((p.2.2.1 : ℤ) - (p.1 : ℤ)) * e₂ ^ ((p.2.2.2 : ℤ) - (p.2.1 : ℤ)) := by
            rw [← _root_.zpow_add, ← _root_.zpow_add]; congr 2 <;> ring
  have hcongr : ∑ p ∈ S4, ⟪w, π (e₁ ^ ((![(p.2.1 : ℤ) - (p.1.1 : ℤ), (p.2.2 : ℤ) - (p.1.2 : ℤ)] : Fin 2 → ℤ) 0) *
      e₂ ^ ((![(p.2.1 : ℤ) - (p.1.1 : ℤ), (p.2.2 : ℤ) - (p.1.2 : ℤ)] : Fin 2 → ℤ) 1)) w⟫_ℂ =
      ∑ p ∈ S4, ⟪w, π (e₁ ^ ((p.2.1 : ℤ) - (p.1.1 : ℤ)) * e₂ ^ ((p.2.2 : ℤ) - (p.1.2 : ℤ))) w⟫_ℂ := rfl
  rw [hcongr, ← hrhs, Complex.ofReal_re]

lemma tendsto_double_avg_zero {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (π : Γ →* V ≃ₗᵢ[ℂ] V) {e₁ e₂ : Γ} (he₁₂ : Commute e₁ e₂)
    {w : V} (hw : w ∈ (invSubspace π (Subgroup.closure ({e₁, e₂} : Set Γ)))ᗮ) :
    Tendsto (fun M : ℕ =>
        ‖(((M : ℂ) ^ 2)⁻¹) • ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, π (e₁ ^ m * e₂ ^ n) w‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
  let A₁ : ℕ → V → V := fun M u => ((M : ℂ)⁻¹) • ∑ m ∈ Finset.range M, (π e₁ ^ m) u
  let A₂ : ℕ → V → V := fun M u => ((M : ℂ)⁻¹) • ∑ n ∈ Finset.range M, (π e₂ ^ n) u
  have hcomp : ∀ M : ℕ, (((M : ℂ) ^ 2)⁻¹) • ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, π (e₁ ^ m * e₂ ^ n) w =
      A₁ M (A₂ M w) := fun M => by
    dsimp only [A₁, A₂]
    simp_rw [map_smul, map_sum, ← Finset.smul_sum, smul_smul, ← mul_inv, ← sq]
    congr 1; refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [rep_mul, map_pow, map_pow]
  set p₂ : V := (fixedSubspace (π e₂)).starProjection w
  set p₁ : V := (fixedSubspace (π e₁)).starProjection p₂
  have hp₁_mem : p₁ ∈ invSubspace π (Subgroup.closure ({e₁, e₂} : Set Γ)) := by
    rw [invSubspace_closure]
    intro g hg
    rcases hg with hg | hg
    · rw [hg]; exact Submodule.coe_mem ((fixedSubspace (π e₁)).orthogonalProjectionOnto p₂)
    · rw [hg]
      have hcomm : ∀ u ∈ fixedSubspace (π e₁), π e₂ u ∈ fixedSubspace (π e₁) := by
        intro u hu; change π e₁ (π e₂ u) = π e₂ u
        rw [← rep_mul, he₁₂.eq, rep_mul, hu]
      have hcomm' : ∀ u ∈ fixedSubspace (π e₁), (π e₂).symm u ∈ fixedSubspace (π e₁) := by
        intro u hu
        have hinv : (π e₂).symm u = π e₂⁻¹ u := by apply (π e₂).injective; rw [(π e₂).apply_symm_apply, rep_mul_inv]
        rw [hinv]; change π e₁ (π e₂⁻¹ u) = π e₂⁻¹ u
        rw [← rep_mul, he₁₂.inv_right.eq, rep_mul, hu]
      have hpc := starProjection_comm_of_invariant (π e₂) (fixedSubspace (π e₁)) hcomm hcomm' p₂
      dsimp only [p₁]; rw [← hpc]
      exact congrArg _ (Submodule.coe_mem ((fixedSubspace (π e₂)).orthogonalProjectionOnto w))
  have hp₁_zero : p₁ = 0 := by
    have horth1 : ⟪p₁, p₂ - p₁⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (fixedSubspace (π e₁)) _).mp ((fixedSubspace (π e₁)).sub_starProjection_mem_orthogonal p₂)
        p₁ (Submodule.coe_mem _)
    have horth2 : ⟪p₁, w - p₂⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (fixedSubspace (π e₂)) _).mp ((fixedSubspace (π e₂)).sub_starProjection_mem_orthogonal w)
        p₁ (hp₁_mem e₂ (Subgroup.subset_closure (by simp)))
    have horthw : ⟪p₁, w⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ w).mp hw p₁ hp₁_mem
    have hself : ⟪p₁, p₁⟫_ℂ = 0 := by
      rw [inner_sub_right, sub_eq_zero] at horth1 horth2
      rw [← horth1, ← horth2, horthw]
    exact inner_self_eq_zero.mp hself
  have hA₁_le : ∀ (M : ℕ) (u : V), 1 ≤ M → ‖A₁ M u‖ ≤ ‖u‖ := fun M u hM => by
    dsimp only [A₁]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc (M : ℝ)⁻¹ * ‖∑ m ∈ Finset.range M, (π e₁ ^ m) u‖
        ≤ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, ‖(π e₁ ^ m) u‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (M : ℝ)⁻¹ * ((M : ℝ) * ‖u‖) := by
          congr 1; simp_rw [(π e₁ ^ _).norm_map, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ‖u‖ := by field_simp [show (M : ℝ) ≠ 0 by exact Nat.cast_ne_zero.mpr (by omega)]
  have hnorm_zero : Tendsto (fun M => ‖A₁ M (A₂ M w)‖) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero' (g := fun M => ‖A₂ M w - p₂‖ + ‖A₁ M p₂‖)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hsplit : A₁ M (A₂ M w) = A₁ M (A₂ M w - p₂) + A₁ M p₂ := by
        dsimp only [A₁]; simp_rw [map_sub, Finset.sum_sub_distrib, smul_sub]; abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (hA₁_le M _ hM) le_rfl)
    · have h2 : Tendsto (fun M => ‖A₂ M w - p₂‖) atTop (𝓝 (0 : ℝ)) := by
        simpa [A₂, p₂, sub_self] using
          ((mean_ergodic_theorem (π e₂) w).sub (tendsto_const_nhds (x := p₂))).norm
      have h1 : Tendsto (fun M => ‖A₁ M p₂‖) atTop (𝓝 (0 : ℝ)) := by
        simpa [A₁, p₁, hp₁_zero] using (mean_ergodic_theorem (π e₁) p₂).norm
      simpa using h2.add h1
  simp_rw [hcomp]
  simpa [zero_pow two_ne_zero] using hnorm_zero.pow 2

/-- Relative Property (T) for `(F₂ ⋉ ℤ², ℤ²)` with explicit constant `1/6500`, proved elementarily
via the Fejér-kernel functional `specL` and continuous ping-pong on `T2`. -/
lemma rel_propT_F2_Z2 {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (π : Γ →* V ≃ₗᵢ[ℂ] V) (e₁ e₂ a b : Γ)
    (he₁₂ : Commute e₁ e₂)
    (ha1 : a * e₁ * a⁻¹ = e₁) (ha2 : a * e₂ * a⁻¹ = e₁ * e₂)
    (hb1 : b * e₁ * b⁻¹ = e₁ * e₂) (hb2 : b * e₂ * b⁻¹ = e₂) (v : V) :
    ‖(invSubspace π (Subgroup.closure ({e₁, e₂} : Set Γ)))ᗮ.starProjection v‖ ^ 2 ≤
      6500 * (‖π e₁ v - v‖ ^ 2 + ‖π e₂ v - v‖ ^ 2 + ‖π a v - v‖ ^ 2 + ‖π b v - v‖ ^ 2) := by
  set Z := Subgroup.closure ({e₁, e₂} : Set Γ)
  set w : V := (invSubspace π Z)ᗮ.starProjection v
  have hw_orth : w ∈ (invSubspace π Z)ᗮ := Submodule.coe_mem _
  -- Step 1: Bound `‖w‖^2` in terms of `‖π g w - w‖` via `specL` and ping-pong
  have hmain_w : ‖w‖ ^ 2 ≤
      6500 * (‖π e₁ w - w‖ ^ 2 + ‖π e₂ w - w‖ ^ 2 + ‖π a w - w‖ ^ 2 + ‖π b w - w‖ ^ 2) := by
    set η : ℝ := ‖π e₁ w - w‖ ^ 2 + ‖π e₂ w - w‖ ^ 2
    set δa : ℝ := ‖π a w - w‖
    set δb : ℝ := ‖π b w - w‖
    have hpow4 : ∀ g : Γ, ‖π (g ^ (4 : ℤ)) w - w‖ ≤ 4 * ‖π g w - w‖ ∧
        ‖π (g ^ (-4 : ℤ)) w - w‖ ≤ 4 * ‖π g w - w‖ := fun g => by
      have hpos : ∀ n : ℕ, ‖π (g ^ n) w - w‖ ≤ (n : ℝ) * ‖π g w - w‖ := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          have hs : π (g ^ (n + 1)) w - w = π g (π (g ^ n) w - w) + (π g w - w) := by
            rw [pow_succ', rep_mul, map_sub]; abel
          rw [hs]
          calc ‖π g (π (g ^ n) w - w) + (π g w - w)‖
              ≤ ‖π g (π (g ^ n) w - w)‖ + ‖π g w - w‖ := norm_add_le _ _
            _ = ‖π (g ^ n) w - w‖ + ‖π g w - w‖ := by rw [(π g).norm_map]
            _ ≤ (n : ℝ) * ‖π g w - w‖ + ‖π g w - w‖ := add_le_add ih le_rfl
            _ = ((n + 1 : ℕ) : ℝ) * ‖π g w - w‖ := by push_cast; ring
      have h4 : ‖π (g ^ (4 : ℤ)) w - w‖ ≤ 4 * ‖π g w - w‖ := by simpa using hpos 4
      have hm4 : ‖π (g ^ (-4 : ℤ)) w - w‖ ≤ 4 * ‖π g w - w‖ := by
        have heq : ‖π (g ^ (-4 : ℤ)) w - w‖ = ‖π (g ^ (4 : ℤ)) w - w‖ := by
          rw [← (π (g ^ (4 : ℤ))).norm_map (π (g ^ (-4 : ℤ)) w - w), map_sub, ← rep_mul,
            ← _root_.zpow_add, add_neg_cancel, zpow_zero, rep_one, norm_sub_rev]
        rw [heq]; exact h4
      exact ⟨h4, hm4⟩
    have hstep_M : ∀ M : ℕ, 5 ≤ M →
        ‖w‖ ^ 2 ≤ 16 * ‖w‖ * (δa + δb) +
          80 * ‖(((M : ℂ) ^ 2)⁻¹) • ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, π (e₁ ^ m * e₂ ^ n) w‖ ^ 2 +
          3250 * η := by
      intro M hM
      set r : ℝ := 1 / (200 * (M : ℝ))
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr : 0 < r := by positivity
      have hr_hi : r ≤ 1 / 1000 := by
        dsimp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      let fX : C(T2, ℝ) := ⟨psiX r, continuous_psiX hr⟩
      let fY : C(T2, ℝ) := ⟨psiY r, continuous_psiY hr⟩
      let fB : C(T2, ℝ) := ⟨bumpSmall r, continuous_bumpSmall r⟩
      let fE : C(T2, ℝ) := ⟨torusE, continuous_torusE⟩
      let fF : C(T2, ℝ) := ⟨fejer2D M, continuous_fejer2D M⟩
      set α : ℝ := (specL π he₁₂ (ofRealC fX) w).re
      set β : ℝ := (specL π he₁₂ (ofRealC fY) w).re
      set γ : ℝ := (specL π he₁₂ (ofRealC fB) w).re
      have hE_val : (specL π he₁₂ (ofRealC fE) w).re = η := specL_torusE π he₁₂ w
      have h1_val : (specL π he₁₂ (ofRealC (1 : C(T2, ℝ))) w).re = ‖w‖ ^ 2 := by
        have h1eq : ofRealC (1 : C(T2, ℝ)) = UnitAddTorus.mFourier (d := Fin 2) 0 := by
          ext; simp [ofRealC, UnitAddTorus.mFourier_zero]
        rw [h1eq, specL_mFourier]
        simp only [Pi.zero_apply, zpow_zero, mul_one, rep_one, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
        exact Complex.ofReal_re _
      have hfX_norm : ‖ofRealC fX‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).mpr fun θ => by
          change ‖(psiX r θ : ℂ)‖ ≤ 1; rw [Complex.norm_real, Real.norm_of_nonneg (psiX_nonneg r θ)]; exact psiX_le_one r θ
      have hfY_norm : ‖ofRealC fY‖ ≤ 1 :=
        (ContinuousMap.norm_le _ zero_le_one).mpr fun θ => by
          change ‖(psiY r θ : ℂ)‖ ≤ 1; rw [Complex.norm_real, Real.norm_of_nonneg (psiY_nonneg r θ)]; exact psiY_le_one r θ
      have hdiff_A : ∀ k : ℤ, (k = 4 ∨ k = -4) →
          α - 8 * ‖w‖ * δa ≤ (specL π he₁₂ (ofRealC (fX.comp (phiA k))) w).re := by
        intro k hk
        have hcomp : ofRealC (fX.comp (phiA k)) = (ofRealC fX).comp (phiA k) := rfl
        rw [hcomp, specL_comp_phiA π he₁₂ ha1 ha2 k (ofRealC fX) w]
        have hle := specL_sub_w_le π he₁₂ (ofRealC fX) (w₁ := w) (w₂ := π (a ^ k) w) ((π (a ^ k)).norm_map w).symm
        have hre : α - (specL π he₁₂ (ofRealC fX) (π (a ^ k) w)).re ≤ 2 * ‖ofRealC fX‖ * ‖w‖ * ‖w - π (a ^ k) w‖ :=
          (Complex.re_le_norm _).trans hle
        rw [norm_sub_rev] at hre
        have h4k : ‖π (a ^ k) w - w‖ ≤ 4 * δa := by rcases hk with rfl | rfl; exact (hpow4 a).1; exact (hpow4 a).2
        have h8 : 2 * ‖ofRealC fX‖ * ‖w‖ * ‖π (a ^ k) w - w‖ ≤ 8 * ‖w‖ * δa := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hfX_norm zero_le_two) (mul_le_mul_of_nonneg_left h4k (norm_nonneg w))
            (by positivity) (by norm_num)
          linarith
        linarith
      have hdiff_B : ∀ k : ℤ, (k = 4 ∨ k = -4) →
          β - 8 * ‖w‖ * δb ≤ (specL π he₁₂ (ofRealC (fY.comp (phiB k))) w).re := by
        intro k hk
        have hcomp : ofRealC (fY.comp (phiB k)) = (ofRealC fY).comp (phiB k) := rfl
        rw [hcomp, specL_comp_phiB π he₁₂ hb1 hb2 k (ofRealC fY) w]
        have hle := specL_sub_w_le π he₁₂ (ofRealC fY) (w₁ := w) (w₂ := π (b ^ k) w) ((π (b ^ k)).norm_map w).symm
        have hre : β - (specL π he₁₂ (ofRealC fY) (π (b ^ k) w)).re ≤ 2 * ‖ofRealC fY‖ * ‖w‖ * ‖w - π (b ^ k) w‖ :=
          (Complex.re_le_norm _).trans hle
        rw [norm_sub_rev] at hre
        have h4k : ‖π (b ^ k) w - w‖ ≤ 4 * δb := by rcases hk with rfl | rfl; exact (hpow4 b).1; exact (hpow4 b).2
        have h8 : 2 * ‖ofRealC fY‖ * ‖w‖ * ‖π (b ^ k) w - w‖ ≤ 8 * ‖w‖ * δb := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hfY_norm zero_le_two) (mul_le_mul_of_nonneg_left h4k (norm_nonneg w))
            (by positivity) (by norm_num)
          linarith
        linarith
      have hlin_add : ∀ g₁ g₂ : C(T2, ℝ),
          (specL π he₁₂ (ofRealC (g₁ + g₂)) w).re = (specL π he₁₂ (ofRealC g₁) w).re + (specL π he₁₂ (ofRealC g₂) w).re := fun g₁ g₂ => by
        rw [show ofRealC (g₁ + g₂) = ofRealC g₁ + ofRealC g₂ by ext; simp [ofRealC], specL_add, Complex.add_re]
      have hlin_smul : ∀ (c : ℝ) (g : C(T2, ℝ)),
          (specL π he₁₂ (ofRealC (c • g)) w).re = c * (specL π he₁₂ (ofRealC g) w).re := fun c g => by
        rw [show ofRealC (c • g) = (c : ℂ) • ofRealC g by ext; simp [ofRealC], specL_smul, Complex.re_ofReal_mul]
      have hppA := specL_ofReal_mono π he₁₂ (f := fX.comp (phiA 4) + fX.comp (phiA (-4)))
        (g := fY + (2 : ℝ) • fB + (1300 : ℝ) • fE) (fun p => pingpong_A hr hr_hi p) w
      rw [hlin_add, hlin_add, hlin_add, hlin_smul, hlin_smul, hE_val] at hppA
      have hppB := specL_ofReal_mono π he₁₂ (f := fY.comp (phiB 4) + fY.comp (phiB (-4)))
        (g := fX + (2 : ℝ) • fB + (1300 : ℝ) • fE) (fun p => pingpong_B hr hr_hi p) w
      rw [hlin_add, hlin_add, hlin_add, hlin_smul, hlin_smul, hE_val] at hppB
      have hcov := specL_ofReal_mono π he₁₂ (f := (1 : C(T2, ℝ)))
        (g := fX + fY + fB + (650 : ℝ) • fE) (fun p => torus_cover hr hr_hi p) w
      rw [h1_val, hlin_add, hlin_add, hlin_add, hlin_smul, hE_val] at hcov
      have hB_le := specL_ofReal_mono π he₁₂ (f := fB) (g := (16 : ℝ) • fF)
        (fun p => bumpSmall_le_fejer2D (by omega : 1 ≤ M) p) w
      rw [hlin_smul, specL_fejer2D π he₁₂ (by omega : 1 ≤ M) w] at hB_le
      have hA4 := hdiff_A 4 (Or.inl rfl)
      have hAm4 := hdiff_A (-4) (Or.inr rfl)
      have hB4 := hdiff_B 4 (Or.inl rfl)
      have hBm4 := hdiff_B (-4) (Or.inr rfl)
      linarith
    have hlim : ‖w‖ ^ 2 ≤ 16 * ‖w‖ * (δa + δb) + 3250 * η := by
      have htend : Tendsto (fun M : ℕ =>
          16 * ‖w‖ * (δa + δb) +
            80 * ‖(((M : ℂ) ^ 2)⁻¹) • ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, π (e₁ ^ m * e₂ ^ n) w‖ ^ 2 +
            3250 * η) atTop (𝓝 (16 * ‖w‖ * (δa + δb) + 3250 * η)) := by
        have h0 := (tendsto_double_avg_zero π he₁₂ hw_orth).const_mul 80
        simpa using (tendsto_const_nhds.add h0).add tendsto_const_nhds
      exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨5, hstep_M⟩)
    have hamgm : 16 * ‖w‖ * (δa + δb) ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 + 256 * (δa ^ 2 + δb ^ 2) := by
      nlinarith [sq_nonneg (‖w‖ - 16 * (δa + δb)), sq_nonneg (δa - δb)]
    dsimp only [η, δa, δb] at hlim hamgm
    linarith [sq_nonneg ‖π a w - w‖, sq_nonneg ‖π b w - w‖]
  -- Step 2: `Z` is normalized by `e₁, e₂, a, b`, so `‖π g w - w‖ ≤ ‖π g v - v‖` for `g ∈ {e₁, e₂, a, b}`
  have hnorm_Z : ∀ g : Γ, g = e₁ ∨ g = e₂ ∨ g = a ∨ g = b →
      (∀ h ∈ Z, g⁻¹ * h * g ∈ Z) ∧ (∀ h ∈ Z, g * h * g⁻¹ ∈ Z) := by
    have hZ_conj : ∀ g : Γ, (g * e₁ * g⁻¹ ∈ Z ∧ g * e₂ * g⁻¹ ∈ Z) → ∀ h ∈ Z, g * h * g⁻¹ ∈ Z := by
      intro g ⟨h1, h2⟩ h hh
      induction hh using Subgroup.closure_induction with
      | mem u hu => rcases hu with rfl | rfl; exact h1; exact h2
      | one => simp
      | mul x y _ _ hx hy =>
        rw [show g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) by group]
        exact Subgroup.mul_mem _ hx hy
      | inv x _ hx =>
        rw [show g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ by group]
        exact Subgroup.inv_mem _ hx
    have he1Z : e₁ ∈ Z := Subgroup.subset_closure (by simp)
    have he2Z : e₂ ∈ Z := Subgroup.subset_closure (by simp)
    have ha1_inv : a⁻¹ * e₁ * a = e₁ := by
      have := congrArg (fun z => a⁻¹ * z * a) ha1; simpa [mul_assoc] using this.symm
    have ha2_inv : a⁻¹ * e₂ * a = e₁⁻¹ * e₂ := by
      have := congrArg (fun z => a⁻¹ * z * a) ha2
      have hsplit : a⁻¹ * (e₁ * e₂) * a = (a⁻¹ * e₁ * a) * (a⁻¹ * e₂ * a) := by group
      rw [hsplit, ha1_inv] at this
      have h2 := congrArg (e₁⁻¹ * ·) this.symm; simpa [mul_assoc] using h2
    have hb2_inv : b⁻¹ * e₂ * b = e₂ := by
      have := congrArg (fun z => b⁻¹ * z * b) hb2; simpa [mul_assoc] using this.symm
    have hb1_inv : b⁻¹ * e₁ * b = e₁ * e₂⁻¹ := by
      have := congrArg (fun z => b⁻¹ * z * b) hb1
      have hsplit : b⁻¹ * (e₁ * e₂) * b = (b⁻¹ * e₁ * b) * (b⁻¹ * e₂ * b) := by group
      rw [hsplit, hb2_inv] at this
      have h2 := congrArg (· * e₂⁻¹) this.symm; simpa [mul_assoc] using h2
    intro g hg
    rcases hg with hg | hg | hg | hg
    · rw [hg]
      exact ⟨fun h hh => Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ he1Z) hh) he1Z,
        fun h hh => Subgroup.mul_mem _ (Subgroup.mul_mem _ he1Z hh) (Subgroup.inv_mem _ he1Z)⟩
    · rw [hg]
      exact ⟨fun h hh => Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ he2Z) hh) he2Z,
        fun h hh => Subgroup.mul_mem _ (Subgroup.mul_mem _ he2Z hh) (Subgroup.inv_mem _ he2Z)⟩
    · rw [hg]
      refine ⟨fun h hh => by simpa [inv_inv] using hZ_conj a⁻¹ ⟨by simpa [inv_inv] using ha1_inv.symm ▸ he1Z,
          by simpa [inv_inv] using ha2_inv.symm ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ he1Z) he2Z⟩ h hh,
        hZ_conj a ⟨ha1.symm ▸ he1Z, ha2.symm ▸ Subgroup.mul_mem _ he1Z he2Z⟩⟩
    · rw [hg]
      refine ⟨fun h hh => by simpa [inv_inv] using hZ_conj b⁻¹ ⟨by simpa [inv_inv] using hb1_inv.symm ▸ Subgroup.mul_mem _ he1Z (Subgroup.inv_mem _ he2Z),
          by simpa [inv_inv] using hb2_inv.symm ▸ he2Z⟩ h hh,
        hZ_conj b ⟨hb1.symm ▸ Subgroup.mul_mem _ he1Z he2Z, hb2.symm ▸ he2Z⟩⟩
  have hdisp : ∀ g : Γ, g = e₁ ∨ g = e₂ ∨ g = a ∨ g = b → ‖π g w - w‖ ^ 2 ≤ ‖π g v - v‖ ^ 2 := by
    intro g hg
    have hn := hnorm_Z g hg
    have hcomm : (invSubspace π Z)ᗮ.starProjection (π g v) = π g ((invSubspace π Z)ᗮ.starProjection v) := by
      rw [(invSubspace π Z).starProjection_orthogonal_val, (invSubspace π Z).starProjection_orthogonal_val,
        map_sub, starProjection_invSubspace_comm π hn.1 hn.2 v]
    have hsub : π g w - w = (invSubspace π Z)ᗮ.starProjection (π g v - v) := by
      dsimp only [w]; rw [map_sub, hcomm]
    rw [hsub]
    have hpyth := (invSubspace π Z)ᗮ.norm_sq_eq_add_norm_sq_projection (π g v - v)
    have h1 : ‖(invSubspace π Z)ᗮ.orthogonalProjectionOnto (π g v - v)‖ =
        ‖(invSubspace π Z)ᗮ.starProjection (π g v - v)‖ := rfl
    rw [h1] at hpyth; linarith [sq_nonneg ‖(invSubspace π Z)ᗮᗮ.orthogonalProjectionOnto (π g v - v)‖]
  have hd1 := hdisp e₁ (Or.inl rfl)
  have hd2 := hdisp e₂ (Or.inr (Or.inl rfl))
  have hd3 := hdisp a (Or.inr (Or.inr (Or.inl rfl)))
  have hd4 := hdisp b (Or.inr (Or.inr (Or.inr rfl)))
  linarith

end RelPropTF2Z2

end
end Green100H2

/- Applying @zzzfu411's quantitative shear bound (Green100, part ii) to the
standard integral two-dimensional affine group. -/

open Green100H2

theorem green100_shear_gap
    (α : Matrix.SpecialLinearGroup (Fin 2) ℤ →* MulAut (Multiplicative (Fin 2 → ℤ)))
    (hα : ∀ g x, Multiplicative.toAdd (α g x) =
      (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd x)) :
    ∃ e₁ e₂ a b : Multiplicative (Fin 2 → ℤ) ⋊[α] Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (π : (Multiplicative (Fin 2 → ℤ) ⋊[α] Matrix.SpecialLinearGroup (Fin 2) ℤ) →* V ≃ₗᵢ[ℂ] V)
        (v : V) (x : Multiplicative (Fin 2 → ℤ)),
        ‖π (SemidirectProduct.inl x) v - v‖ ^ 2 ≤ 26000 *
          (‖π e₁ v-v‖^2 + ‖π e₂ v-v‖^2 + ‖π a v-v‖^2 + ‖π b v-v‖^2) := by
  classical
  let G := Multiplicative (Fin 2 → ℤ) ⋊[α] Matrix.SpecialLinearGroup (Fin 2) ℤ
  let U (i : Fin 2) := Multiplicative.ofAdd (Pi.single i (1 : ℤ) : Fin 2 → ℤ)
  let e (i : Fin 2) : G := SemidirectProduct.inl (U i)
  let t (i j : Fin 2) (h : i ≠ j) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    Matrix.SpecialLinearGroup.transvection h (1 : ℤ)
  let s (i j : Fin 2) (h : i ≠ j) : G := SemidirectProduct.inr (t i j h)
  have conj (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (y : Multiplicative (Fin 2 → ℤ)) :
      (SemidirectProduct.inr g * SemidirectProduct.inl y * (SemidirectProduct.inr g)⁻¹ : G)
        = SemidirectProduct.inl (α g y) := by
    rw [← map_inv, ← SemidirectProduct.inl_aut]
  have fst (i j : Fin 2) (h : i ≠ j) : s i j h * e i * (s i j h)⁻¹ = e i := by
    dsimp only [s, e]
    rw [conj]
    apply congrArg SemidirectProduct.inl
    apply Multiplicative.toAdd.injective
    rw [hα]
    exact Matrix.SpecialLinearGroup.transvection_smul_single_fst h (1 : ℤ)
  have snd (i j : Fin 2) (h : i ≠ j) : s i j h * e j * (s i j h)⁻¹ = e j * e i := by
    dsimp only [s, e]
    rw [conj, ← map_mul]
    apply congrArg SemidirectProduct.inl
    apply Multiplicative.toAdd.injective
    rw [hα]
    change (Matrix.SpecialLinearGroup.transvection h (1 : ℤ)) • (Pi.single j 1 : Fin 2 → ℤ) =
      (Pi.single j (1 : ℤ) : Fin 2 → ℤ) + Pi.single i 1
    simpa only [one_smul] using Matrix.SpecialLinearGroup.transvection_smul_single_snd h (1 : ℤ)
  have he : Commute (e 0) (e 1) := (Commute.all (U 0) (U 1)).map SemidirectProduct.inl
  let Z := Subgroup.closure ({e 0, e 1} : Set G)
  have hmem (x : Multiplicative (Fin 2 → ℤ)) : (SemidirectProduct.inl x : G) ∈ Z := by
    have hi (i : Fin 2) : e i ∈ Z := by
      apply Subgroup.subset_closure
      fin_cases i <;> simp
    have hx : x = U 0 ^ x.toAdd 0 * U 1 ^ x.toAdd 1 := by
      apply Multiplicative.toAdd.injective
      change x.toAdd = x.toAdd 0 • Pi.single 0 (1 : ℤ) + x.toAdd 1 • Pi.single 1 (1 : ℤ)
      ext i
      fin_cases i <;> simp
    rw [hx, map_mul, map_zpow, map_zpow]
    exact Z.mul_mem (Z.zpow_mem (hi 0) _) (Z.zpow_mem (hi 1) _)
  refine ⟨e 0, e 1, s 0 1 (by decide), s 1 0 (by decide), ?_⟩
  intro V _ _ _ π v x
  have h := rel_propT_F2_Z2 π (e 0) (e 1) (s 0 1 (by decide)) (s 1 0 (by decide)) he
    (fst 0 1 (by decide)) ((snd 0 1 (by decide)).trans he.eq.symm) (snd 1 0 (by decide))
    (fst 1 0 (by decide)) v
  let K := invSubspace π Z
  let w := K.starProjection v
  have hw : π (SemidirectProduct.inl x) w = w :=
    (show w ∈ K from Submodule.coe_mem _) _ (hmem x)
  have hdisp : ‖π (SemidirectProduct.inl x) v - v‖ ≤ 2 * ‖Kᗮ.starProjection v‖ := by
    rw [K.starProjection_orthogonal_val]
    change _ ≤ 2 * ‖v-w‖
    have heq : π (SemidirectProduct.inl x) v - v = π (SemidirectProduct.inl x) (v-w) - (v-w) := by
      rw [map_sub, hw]
      abel
    rw [heq]
    simpa only [LinearIsometryEquiv.norm_map, two_mul] using
      norm_sub_le (π (SemidirectProduct.inl x) (v-w)) (v-w)
  change ‖Kᗮ.starProjection v‖ ^ 2 ≤ _ at h
  nlinarith [sq_le_sq' (show -(2*‖Kᗮ.starProjection v‖) ≤ ‖π (SemidirectProduct.inl x) v - v‖ by linarith [norm_nonneg (Kᗮ.starProjection v), norm_nonneg (π (SemidirectProduct.inl x) v-v)]) hdisp]

/- Positive semidefiniteness of the Gaussian distance kernel on a complex Hilbert space. -/
open Filter Matrix
open scoped Matrix InnerProductSpace ComplexOrder Topology BigOperators

namespace Green100Gaussian

private theorem finite_kernel {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : I → E) (t : ℝ) (ht : 0 ≤ t) :
    (Matrix.of fun i j => (Real.exp (-t * ‖v i - v j‖^2) : ℂ)).PosSemidef := by
  classical
  let G := Matrix.gram ℂ v
  let A := t • (G + G.transpose)
  have hG := Matrix.posSemidef_gram ℂ v
  have hA : A.PosSemidef := (hG.add hG.transpose).smul ht
  let P (n : ℕ) : Matrix I I ℂ := Matrix.of fun i j => (A i j)^n
  have hP (n : ℕ) : (P n).PosSemidef := by
    induction n with
    | zero =>
      have hp := Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1 : ℂ))
      simpa [P, Matrix.vecMulVec, Pi.star_def] using hp
    | succ n ih =>
      simpa only [P, pow_succ, Matrix.hadamard, Matrix.of_apply] using ih.hadamard hA
  let T (n : ℕ) : Matrix I I ℂ := ∑ m ∈ Finset.range n, (m.factorial : ℝ)⁻¹ • P m
  have hT (n : ℕ) : (T n).PosSemidef :=
    Matrix.posSemidef_sum _ fun m _ => (hP m).smul (by positivity : 0 ≤ (m.factorial : ℝ)⁻¹)
  have hlim (i j : I) : Tendsto (fun n => T n i j) atTop (𝓝 (Complex.exp (A i j))) := by
    simpa [T, Matrix.sum_apply, P, Matrix.smul_apply, Complex.real_smul,
      div_eq_inv_mul, Complex.ofReal_inv, Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp (A i j)).tendsto_sum_nat
  let X : Matrix I I ℂ := Matrix.of fun i j => Complex.exp (A i j)
  have hX : X.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      change star (Complex.exp (A j i)) = Complex.exp (A i j)
      change (starRingEnd ℂ) (Complex.exp (A j i)) = _
      rw [← Complex.exp_conj]
      exact congrArg Complex.exp (hA.isHermitian.apply i j)
    · intro w
      suffices H : Tendsto (fun n : ℕ => star w ⬝ᵥ (T n *ᵥ w)) atTop (𝓝 (star w ⬝ᵥ (X *ᵥ w))) from
        ge_of_tendsto' H (fun n => (hT n).dotProduct_mulVec_nonneg w)
      unfold dotProduct Matrix.mulVec
      exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun j _ => (hlim i j).mul_const _)
  let d : I → ℂ := fun i => Real.exp (-t * ‖v i‖^2)
  have hDX := (Matrix.posSemidef_vecMulVec_self_star d).hadamard hX
  suffices eqn : (Matrix.of fun i j => (Real.exp (-t * ‖v i - v j‖^2) : ℂ)) =
      (Matrix.vecMulVec d (star d)).hadamard X by rwa [eqn]
  apply Matrix.ext
  intro i j
  change (Real.exp (-t * ‖v i-v j‖^2) : ℂ) =
    (d i * star (d j)) * Complex.exp (A i j)
  have entry : A i j = (t * (2 * (inner ℂ (v i) (v j)).re) : ℝ) := by
    simp only [A,G,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,Matrix.gram_apply,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← inner_conj_symm (v j) (v i)]
    rw [Complex.add_conj]
    push_cast
    ring
  rw [entry, ← Complex.ofReal_exp]
  simp only [d, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2
  rw [@norm_sub_sq ℂ _ _ _ _ (v i) (v j)]
  change -t * (‖v i‖ ^ 2 - 2 * (inner ℂ (v i) (v j)).re + ‖v j‖ ^ 2) = _
  ring

/-- Every finite quadratic form associated to this kernel is nonnegative. -/
theorem gaussian_posSemidef {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : I → E) (t : ℝ) (ht : 0 ≤ t) :
    (Matrix.of fun i j => (Real.exp (-t * ‖v i - v j‖^2) : ℂ)).PosSemidef := by
  classical
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    change (starRingEnd ℂ) (↑(Real.exp (-t * ‖v j - v i‖^2)) : ℂ) = ↑(Real.exp (-t * ‖v i - v j‖^2))
    rw [Complex.conj_ofReal, norm_sub_rev (v j) (v i)]
  have hh := finite_kernel (I := x.support) (fun i => v i.val) t ht
  simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
    ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain] using hh.2 (x.subtypeDomain (· ∈ x.support))

end Green100Gaussian

/- The cyclic representation associated to a translation-invariant positive kernel. -/

open scoped ComplexOrder InnerProductSpace
open UniformSpace

private theorem green100_preinner {G : Type} (K : Matrix G G ℂ) (hp : K.PosSemidef) :
    ∃ cd : PreInnerProductSpace.Core ℂ (G →₀ ℂ), ∀ x y,
      cd.inner x y = x.sum fun i a => y.sum fun j b => star a * K i j * b := by
  classical
  refine ⟨{
    inner := fun x y => x.sum fun i a => y.sum fun j b => star a * K i j * b
    conj_inner_symm := ?_
    re_inner_nonneg := fun x => (hp.2 x).1
    add_left := ?_
    smul_left := ?_ }, fun _ _ => rfl⟩
  · intro x y
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum, map_mul, ← Complex.star_def, star_star]
    congr! 6
    rw [hp.isHermitian.apply]
    ring
  · intro x y z
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  · intro x y r
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]

private theorem green100_kernel_representation {G : Type} [Group G]
    (K : Matrix G G ℂ) (hp : K.PosSemidef) (hd : ∀ g, K g g = 1)
    (hinv : ∀ t g h, K (t*g) (t*h) = K g h) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (π : G →* F ≃ₗᵢ[ℂ] F) (ξ : F),
      ‖ξ‖ = 1 ∧ ∀ g, ‖π g ξ - ξ‖^2 = 2 - 2*(K 1 g).re := by
  classical
  obtain ⟨cd, hcd⟩ := green100_preinner K hp
  let : SeminormedAddCommGroup (G →₀ ℂ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (c := cd)
  let : InnerProductSpace ℂ (G →₀ ℂ) := .ofCore cd
  let T (g : G) : (G →₀ ℂ) ≃ₗ[ℂ] (G →₀ ℂ) := Finsupp.domLCongr (Equiv.mulLeft g)
  have hT (g : G) (x : G →₀ ℂ) : ‖T g x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (cd.inner (T g x) (T g x)).re = (cd.inner x x).re
    simp only [hcd, T, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain,
      show ∀ a, Equiv.mulLeft g a = g*a from fun _ => rfl, hinv]
  have hOne (x : G →₀ ℂ) : T 1 x = x := by
    ext i
    change x (1⁻¹ * i) = x i
    simp
  have hMul (g h : G) (x : G →₀ ℂ) : T (g*h) x = T g (T h x) := by
    ext i
    change x ((g*h)⁻¹*i) = x (h⁻¹*(g⁻¹*i))
    simp [mul_assoc]
  let S (g : G) : (G →₀ ℂ) →L[ℂ] (G →₀ ℂ) :=
    (T g).toLinearMap.mkContinuous 1 fun x => by simp [hT]
  let C := Completion (G →₀ ℂ)
  let U (g : G) : C →L[ℂ] C := (S g).completion
  have hU (g : G) (x : G →₀ ℂ) : U g (x : C) = (T g x : C) :=
    ContinuousLinearMap.completion_apply_coe _ _
  have hUid (x : C) : U 1 x = x := by
    refine Completion.induction_on x (isClosed_eq (U 1).continuous continuous_id) ?_
    intro y
    simp only [hU, hOne]
  have hUprod (g h : G) (x : C) : U (g*h) x = U g (U h x) := by
    refine Completion.induction_on x (isClosed_eq (U _).continuous ((U g).continuous.comp (U h).continuous)) ?_
    intro y
    simp only [hU, hMul]
  have hUnorm (g : G) (x : C) : ‖U g x‖ = ‖x‖ := by
    refine Completion.induction_on x (isClosed_eq (U g).continuous.norm continuous_norm) ?_
    intro y
    rw [hU, Completion.norm_coe, Completion.norm_coe, hT]
  let L (g : G) : C ≃ₗᵢ[ℂ] C := {
    toFun := U g
    invFun := U g⁻¹
    left_inv := fun x => by rw [← hUprod, inv_mul_cancel, hUid]
    right_inv := fun x => by rw [← hUprod, mul_inv_cancel, hUid]
    map_add' := (U g).map_add
    map_smul' := (U g).map_smul
    norm_map' := hUnorm g }
  let π : G →* C ≃ₗᵢ[ℂ] C := {
    toFun := L
    map_one' := LinearIsometryEquiv.ext hUid
    map_mul' := fun g h => LinearIsometryEquiv.ext (hUprod g h) }
  let e (i : G) : G →₀ ℂ := Finsupp.single i 1
  have he (i j : G) : inner ℂ (e i : C) (e j : C) = K i j := by
    rw [Completion.inner_coe]
    change cd.inner _ _ = _
    simp [hcd, e]
  have hn (i : G) : ‖(e i : C)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), he, hd]
    norm_num
  refine ⟨C, inferInstance, inferInstance, inferInstance, π, (e 1 : C), hn _, ?_⟩
  intro g
  change ‖U g (e 1 : C) - (e 1 : C)‖^2 = _
  have hact : T g (e 1) = e g := by simp [T, e]
  rw [hU, hact, norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hn, hn, he]
  change 1^2 - 2*(K 1 g).re + 1^2 = _
  ring

open Filter Topology

/-- Compare the right derivatives at zero of the two sides of the Gaussian displacement bound. -/
private lemma green100_gaussian_bound (x a b c d K : ℝ)
    (h : ∀ t : ℝ, 0 < t →
      2 - 2 * Real.exp (-t * x) ≤ K *
        ((2 - 2 * Real.exp (-t * a)) + (2 - 2 * Real.exp (-t * b)) +
         (2 - 2 * Real.exp (-t * c)) + (2 - 2 * Real.exp (-t * d)))) :
    x ≤ K * (a + b + c + d) := by
  let F (u t : ℝ) := 2 - 2 * Real.exp (-t * u)
  have hF (u : ℝ) : Tendsto (fun t : ℝ => t⁻¹ * F u t) (𝓝[>] 0) (𝓝 (2 * u)) := by
    have hd : HasDerivAt (F u) (2 * u) 0 := by
      simpa [F, Pi.sub_def, id_def] using (hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
        ((((hasDerivAt_id (0 : ℝ)).neg.mul_const u).exp).const_mul (2 : ℝ))
    simpa [F, smul_eq_mul] using hd.tendsto_slope_zero_right
  have hright := tendsto_const_nhds (x := K) |>.mul
    ((((hF a).add (hF b)).add (hF c)).add (hF d))
  have hderiv := le_of_tendsto_of_tendsto (hF x) hright (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h₀ : 0 < t := ht
    have h₁ := mul_le_mul_of_nonneg_left (h t h₀) (inv_nonneg.mpr h₀.le)
    dsimp [F]
    linarith only [h₁])
  linarith only [hderiv]

/-- A single bound for all displacements when the four generator norms are fixed. -/
private lemma green100_gaussian_uniform {α E : Type*} [NormedAddCommGroup E]
    (f : α → E) (a b c d K : ℝ)
    (h : ∀ t : ℝ, 0 < t → ∀ z : α,
      2 - 2 * Real.exp (-t * ‖f z‖ ^ 2) ≤ K *
        ((2 - 2 * Real.exp (-t * a)) + (2 - 2 * Real.exp (-t * b)) +
         (2 - 2 * Real.exp (-t * c)) + (2 - 2 * Real.exp (-t * d)))) :
    ∃ M : ℝ, ∀ z, ‖f z‖ ≤ M := by
  refine ⟨Real.sqrt (K * (a + b + c + d)), fun z => ?_⟩
  exact Real.le_sqrt_of_sq_le (green100_gaussian_bound _ _ _ _ _ _ (fun t ht => h t ht z))

/-- Relative boundedness for the translation subgroup, via Gaussian unitary representations. -/
lemma step_H2 : IntegralAffineFixedPoint.H2 := by
  intro α hα E _ _ _ ρ c hc
  let G := Multiplicative (Fin 2 → ℤ) ⋊[α] Matrix.SpecialLinearGroup (Fin 2) ℤ
  obtain ⟨e₁, e₂, a, b, hgap⟩ := green100_shear_gap α hα
  have hc1 : c 1 = 0 := by
    have h := hc 1 1
    rw [mul_one, map_one] at h
    change c 1 = c 1 + c 1 at h
    simpa using sub_eq_zero.mpr h.symm
  apply green100_gaussian_uniform (fun x => c (SemidirectProduct.inl x))
    (‖c e₁‖ ^ 2) (‖c e₂‖ ^ 2) (‖c a‖ ^ 2) (‖c b‖ ^ 2) 26000
  intro t ht
  let K : Matrix G G ℂ := Matrix.of (fun i j => (Real.exp (-t * ‖c i - c j‖^2) : ℂ))
  have hdiag (g : G) : K g g = 1 := by simp [K]
  have hinv (w g h : G) : K (w * g) (w * h) = K g h := by
    simp only [K, Matrix.of_apply, hc, add_sub_add_left_eq_sub, ← map_sub,
      LinearIsometryEquiv.norm_map]
  obtain ⟨V, hV, hI, hC, π, ξ, _, hdist⟩ := green100_kernel_representation K
    (Green100Gaussian.gaussian_posSemidef c t ht.le) hdiag hinv
  have hdist' (g : G) : ‖π g ξ - ξ‖ ^ 2 = 2 - 2 * Real.exp (-t * ‖c g‖ ^ 2) := by
    simpa only [K, Matrix.of_apply, hc1, zero_sub, norm_neg, Complex.ofReal_re] using hdist g
  intro x
  simpa only [hdist'] using hgap V π ξ x
end Child2

theorem integralAffineWitness : ContractingGroup.H1 :=
  IntegralAffineFixedPoint.main step_H1 step_H2
end

section
open HNNExtension
-- Step Green100.green_100.variants.operator_norm.R1.H1.R1.H2: hypothesis H2 of reduction Green100.green_100.variants.operator_norm.R1.H1.R1
-- Credit: @ivillar

/-!
The ascending HNN extension of a proper self-embedding, via Mathlib's `HNNExtension`
(with `A = ⊤`, `B = range φ`) and Britton's lemma.
-/
namespace F2G100

theorem hnn : ∀ (B : Type) [Group B] [Countable B] (φ : B →* B),
    Function.Injective φ → ¬Function.Surjective φ →
    ∃ G : Type, ∃ _ : Group G, ∃ _ : Countable G, ∃ i : B →* G,
    Function.Injective i ∧ ∃ t : G, (∀ x : B, t*i x*t⁻¹ = i (φ x)) ∧
      ∃ x : B, t⁻¹*i x*t ∉ i.range := by
  intro B _ _ φ hinj hns
  let e : (⊤ : Subgroup B) ≃* φ.range := Subgroup.topEquiv.trans (MonoidHom.ofInjective hinj)
  have he : ∀ x : B, ((e ⟨x, Subgroup.mem_top x⟩ : φ.range) : B) = φ x := fun x => rfl
  have hc : Countable (HNNExtension B ⊤ φ.range e) := by
    obtain ⟨d⟩ := NormalWord.TransversalPair.nonempty B ⊤ φ.range
    have hinj' : Function.Injective
        (fun w : NormalWord d => (w.head, w.toList)) := by
      intro w w' h
      simp only [Prod.mk.injEq] at h
      exact NormalWord.ext h.1 h.2
    have : Countable (NormalWord d) := hinj'.countable
    exact (NormalWord.equiv e d).injective.countable
  refine ⟨HNNExtension B ⊤ φ.range e, inferInstance, hc, of,
    of_injective e, t, ?_, ?_⟩
  · intro x
    have h := t_mul_of (φ := e) ⟨x, Subgroup.mem_top x⟩
    rw [he] at h
    rw [h]
    simp
  · obtain ⟨x, hx⟩ := not_forall.mp hns
    have hx' : x ∉ φ.range := fun hm => hx (MonoidHom.mem_range.mp hm)
    refine ⟨x, fun hmem => ?_⟩
    let w : NormalWord.ReducedWord B ⊤ φ.range :=
      { head := 1
        toList := [((-1 : ℤˣ), x), (1, 1)]
        chain := List.isChain_pair.mpr (fun hm => (hx' (by simpa using hm)).elim) }
    have hw : w.prod e = (t)⁻¹ * of x * t := by
      simp [NormalWord.ReducedWord.prod, w, mul_assoc]
    have hnil := ReducedWord.toList_eq_nil_of_mem_of_range e w (by rw [hw]; exact hmem)
    simp [w] at hnil

end F2G100
end

section
-- Step Green100.green_100.variants.operator_norm.R1.H1.R1.H3
-- Credit: @caa1982

theorem doublingWitness : ContractingGroup.H3 := by
  intro L _ a
  let φ : (Multiplicative (Fin 3 → ℤ) ⋊[a] L) →* (Multiplicative (Fin 3 → ℤ) ⋊[a] L) :=
    { toFun := fun x => ⟨x.left * x.left, x.right⟩
      map_one' := by
        apply SemidirectProduct.ext <;> simp
      map_mul' := fun x y => by
        apply SemidirectProduct.ext
        · simp only [SemidirectProduct.mul_left, map_mul]
          ac_rfl
        · simp only [SemidirectProduct.mul_right] }
  refine ⟨φ, ?_, ?_⟩
  · intro x y hxy
    have hL : x.left * x.left = y.left * y.left := congrArg SemidirectProduct.left hxy
    have hR : x.right = y.right := by simpa [φ] using congrArg SemidirectProduct.right hxy
    apply SemidirectProduct.ext _ hR
    apply Multiplicative.toAdd.injective
    ext i
    have hadd : Multiplicative.toAdd (x.left * x.left) i =
        Multiplicative.toAdd (y.left * y.left) i :=
      congrArg (fun (z : Multiplicative (Fin 3 → ℤ)) => Multiplicative.toAdd z i) hL
    simp only [toAdd_mul, Pi.add_apply] at hadd
    omega
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj ⟨Multiplicative.ofAdd (fun _ => (1 : ℤ)), 1⟩
    have hL : x.left * x.left = Multiplicative.ofAdd (fun _ => (1 : ℤ)) :=
      congrArg SemidirectProduct.left hx
    have h0 : Multiplicative.toAdd (x.left * x.left) 0 = (1 : ℤ) := by
      have := congrArg (fun (z : Multiplicative (Fin 3 → ℤ)) => Multiplicative.toAdd z 0) hL
      simpa using this
    simp only [toAdd_mul, Pi.add_apply] at h0
    omega
end

section
/-!
Eckhardt Theorem 3.1: Nested Kazhdan projections coincide under matrix domination.

We prove `WitnessAndTransport.H3`:
if `Γ ≤ G` has Property (FH) (every Hilbert 1-cocycle is a coboundary), `t * Γ * t⁻¹ ≤ Γ`,
and a unitary representation `ρ : G →* E ≃ₗᵢ[ℂ] E` is dominated in operator norm by
asymptotically multiplicative unitary matrix models `U j : G → U(n j)`, then any vector
`v : E` fixed by `t * Γ * t⁻¹` is also fixed by `Γ`.
-/

namespace Green100KazhdanProj

open Filter Finset Matrix
open scoped Topology InnerProductSpace

/- Section 1: Operator norm and spectral projections of Hermitian matrices -/

private noncomputable def opNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖

private lemma toEuclideanCLM_apply_ofLp {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (v : EuclideanSpace ℂ (Fin m)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) M v).ofLp = M.mulVec v.ofLp :=
  congrArg WithLp.ofLp (Matrix.toEuclideanCLM_toLp (𝕜 := ℂ) M v.ofLp)

private lemma toEuclideanCLM_mul_apply {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (v : EuclideanSpace ℂ (Fin m)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) v =
      Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) := by
  rw [map_mul]; rfl

private lemma toEuclideanCLM_sub_apply {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (v : EuclideanSpace ℂ (Fin m)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B) v =
      Matrix.toEuclideanCLM (𝕜 := ℂ) A v - Matrix.toEuclideanCLM (𝕜 := ℂ) B v := by
  rw [map_sub]; rfl

private lemma toEuclideanCLM_one_apply {m : ℕ} (v : EuclideanSpace ℂ (Fin m)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) v = v := by
  rw [map_one]; rfl

private lemma opNorm_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ opNorm M :=
  norm_nonneg _

private lemma opNorm_zero {m : ℕ} : opNorm (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
  simp [opNorm]

private lemma opNorm_neg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : opNorm (-M) = opNorm M := by
  unfold opNorm; rw [map_neg, norm_neg]

private lemma opNorm_add_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [map_add]; exact norm_add_le _ _

private lemma opNorm_sub_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [map_sub]; exact norm_sub_le _ _

private lemma opNorm_sub_comm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A - B) = opNorm (B - A) := by
  rw [← opNorm_neg (B - A), neg_sub]

private lemma opNorm_smul {m : ℕ} (c : ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (c • M) = ‖c‖ * opNorm M := by
  unfold opNorm; rw [map_smul, norm_smul]

private lemma opNorm_mul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm; rw [map_mul]; exact ContinuousLinearMap.opNorm_comp_le _ _

private lemma opNorm_sum_le {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin m) ℂ) :
    opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) := by
  unfold opNorm; rw [map_sum]; exact norm_sum_le s _

private lemma opNorm_sub_eq_opDist {m : ℕ} (U V : Matrix.unitaryGroup (Fin m) ℂ) :
    opNorm ((U : Matrix (Fin m) (Fin m) ℂ) - (V : Matrix (Fin m) (Fin m) ℂ)) = opDist U V := by
  simp only [opNorm, opDist, map_sub]

private lemma toEuclideanCLM_conjTranspose_adjoint {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ = ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) M) := by
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (star M) = ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
  rw [map_star]; rfl

private lemma opNorm_conjTranspose {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    opNorm Mᴴ = opNorm M := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (star M)‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖
  rw [map_star]
  exact ContinuousLinearMap.adjoint.norm_map _

private lemma norm_toEuclideanCLM_unitary {m : ℕ} (u : Matrix.unitaryGroup (Fin m) ℂ)
    (v : EuclideanSpace ℂ (Fin m)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ) v‖ = ‖v‖ := by
  have hu : (u : Matrix (Fin m) (Fin m) ℂ)ᴴ * (u : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp u.2
  have h1 : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ) v,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ) v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← toEuclideanCLM_conjTranspose_adjoint,
      ← toEuclideanCLM_mul_apply, hu, toEuclideanCLM_one_apply]
  have h2 := congrArg (RCLike.re (K := ℂ)) h1
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at h2
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ) v),
    norm_nonneg v]

private lemma opNorm_unitary_le_one {m : ℕ} (u : Matrix.unitaryGroup (Fin m) ℂ) :
    opNorm (u : Matrix (Fin m) (Fin m) ℂ) ≤ 1 := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, norm_toEuclideanCLM_unitary]

private lemma opNorm_one_le_one {m : ℕ} : opNorm (1 : Matrix (Fin m) (Fin m) ℂ) ≤ 1 :=
  opNorm_unitary_le_one 1

private lemma opNorm_mul_unitary_left {m : ℕ} (u : Matrix.unitaryGroup (Fin m) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) :
    opNorm ((u : Matrix (Fin m) (Fin m) ℂ) * M) = opNorm M := by
  have hu : (u : Matrix (Fin m) (Fin m) ℂ)ᴴ * (u : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp u.2
  have h1 : opNorm ((u : Matrix (Fin m) (Fin m) ℂ) * M) ≤ opNorm M := by
    calc opNorm ((u : Matrix (Fin m) (Fin m) ℂ) * M)
        ≤ opNorm (u : Matrix (Fin m) (Fin m) ℂ) * opNorm M := opNorm_mul_le _ _
      _ ≤ 1 * opNorm M := mul_le_mul_of_nonneg_right (opNorm_unitary_le_one u) (opNorm_nonneg M)
      _ = opNorm M := one_mul _
  have h2 : opNorm M ≤ opNorm ((u : Matrix (Fin m) (Fin m) ℂ) * M) := by
    have hEq : M = (u : Matrix (Fin m) (Fin m) ℂ)ᴴ * ((u : Matrix (Fin m) (Fin m) ℂ) * M) := by
      rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
    conv_lhs => rw [hEq]
    calc opNorm ((u : Matrix (Fin m) (Fin m) ℂ)ᴴ * ((u : Matrix (Fin m) (Fin m) ℂ) * M))
        ≤ opNorm (u : Matrix (Fin m) (Fin m) ℂ)ᴴ * opNorm ((u : Matrix (Fin m) (Fin m) ℂ) * M) :=
          opNorm_mul_le _ _
      _ = opNorm (u : Matrix (Fin m) (Fin m) ℂ) * opNorm ((u : Matrix (Fin m) (Fin m) ℂ) * M) := by
          rw [opNorm_conjTranspose]
      _ ≤ 1 * opNorm ((u : Matrix (Fin m) (Fin m) ℂ) * M) :=
          mul_le_mul_of_nonneg_right (opNorm_unitary_le_one u) (opNorm_nonneg _)
      _ = opNorm ((u : Matrix (Fin m) (Fin m) ℂ) * M) := one_mul _
  exact le_antisymm h1 h2

private lemma opNorm_mul_unitary_conjTranspose_left {m : ℕ} (u : Matrix.unitaryGroup (Fin m) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) :
    opNorm ((u : Matrix (Fin m) (Fin m) ℂ)ᴴ * M) = opNorm M :=
  opNorm_mul_unitary_left (star u) M

private lemma opNorm_mul_unitary_right {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (u : Matrix.unitaryGroup (Fin m) ℂ) :
    opNorm (M * (u : Matrix (Fin m) (Fin m) ℂ)) = opNorm M := by
  have hu : (u : Matrix (Fin m) (Fin m) ℂ) * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp u.2
  have h1 : opNorm (M * (u : Matrix (Fin m) (Fin m) ℂ)) ≤ opNorm M := by
    calc opNorm (M * (u : Matrix (Fin m) (Fin m) ℂ))
        ≤ opNorm M * opNorm (u : Matrix (Fin m) (Fin m) ℂ) := opNorm_mul_le _ _
      _ ≤ opNorm M * 1 := mul_le_mul_of_nonneg_left (opNorm_unitary_le_one u) (opNorm_nonneg M)
      _ = opNorm M := mul_one _
  have h2 : opNorm M ≤ opNorm (M * (u : Matrix (Fin m) (Fin m) ℂ)) := by
    have hEq : M = (M * (u : Matrix (Fin m) (Fin m) ℂ)) * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      rw [Matrix.mul_assoc, hu, Matrix.mul_one]
    conv_lhs => rw [hEq]
    calc opNorm ((M * (u : Matrix (Fin m) (Fin m) ℂ)) * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ)
        ≤ opNorm (M * (u : Matrix (Fin m) (Fin m) ℂ)) * opNorm (u : Matrix (Fin m) (Fin m) ℂ)ᴴ :=
          opNorm_mul_le _ _
      _ = opNorm (M * (u : Matrix (Fin m) (Fin m) ℂ)) * opNorm (u : Matrix (Fin m) (Fin m) ℂ) := by
          rw [opNorm_conjTranspose]
      _ ≤ opNorm (M * (u : Matrix (Fin m) (Fin m) ℂ)) * 1 :=
          mul_le_mul_of_nonneg_left (opNorm_unitary_le_one u) (opNorm_nonneg _)
      _ = opNorm (M * (u : Matrix (Fin m) (Fin m) ℂ)) := mul_one _
  exact le_antisymm h1 h2

private lemma opNorm_conj_unitary {m : ℕ} (u : Matrix.unitaryGroup (Fin m) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) :
    opNorm ((u : Matrix (Fin m) (Fin m) ℂ) * M * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ) = opNorm M := by
  have hu' : (u : Matrix (Fin m) (Fin m) ℂ)ᴴ = (star u : Matrix.unitaryGroup (Fin m) ℂ) := rfl
  rw [hu', opNorm_mul_unitary_right, opNorm_mul_unitary_left]

private lemma unitary_conj_pow {m : ℕ} (u : Matrix.unitaryGroup (Fin m) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) :
    ∀ k : ℕ, ((u : Matrix (Fin m) (Fin m) ℂ) * M * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ) ^ k =
      (u : Matrix (Fin m) (Fin m) ℂ) * M ^ k * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ
  | 0 => by
    have hu : (u : Matrix (Fin m) (Fin m) ℂ) * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp u.2
    simp [hu]
  | k + 1 => by
    have hu : (u : Matrix (Fin m) (Fin m) ℂ)ᴴ * (u : Matrix (Fin m) (Fin m) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp u.2
    rw [pow_succ, unitary_conj_pow u M k, pow_succ]
    calc (u : Matrix (Fin m) (Fin m) ℂ) * M ^ k * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ *
          ((u : Matrix (Fin m) (Fin m) ℂ) * M * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ)
        = (u : Matrix (Fin m) (Fin m) ℂ) * M ^ k *
            ((u : Matrix (Fin m) (Fin m) ℂ)ᴴ * (u : Matrix (Fin m) (Fin m) ℂ)) *
            M * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (u : Matrix (Fin m) (Fin m) ℂ) * (M ^ k * M) * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
          rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private noncomputable def hermPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ((2 : ℂ)⁻¹) • (M + Mᴴ)

private lemma hermPart_isHermitian {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    (hermPart M).IsHermitian := by
  unfold hermPart Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm]
  congr 1
  simp

private lemma opNorm_hermPart_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (hermPart M) ≤ opNorm M := by
  unfold hermPart
  rw [opNorm_smul]
  have h2 : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [h2]
  have hle := opNorm_add_le M Mᴴ
  rw [opNorm_conjTranspose] at hle
  linarith

private noncomputable def highProj {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i l =>
    ∑ k : Fin m, if θ ≤ hH.eigenvalues k then
      (hH.eigenvectorBasis k).ofLp i * star ((hH.eigenvectorBasis k).ofLp l)
    else 0

private lemma highProj_isHermitian {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) : (highProj hH θ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i l
  simp only [Matrix.conjTranspose_apply, highProj, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [star_mul, star_star]
  · simp

private lemma highProj_apply_eigenvector {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) (k : Fin m) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (highProj hH θ) (hH.eigenvectorBasis k) =
      (if θ ≤ hH.eigenvalues k then (1 : ℂ) else 0) • hH.eigenvectorBasis k := by
  ext i
  rw [toEuclideanCLM_apply_ofLp]
  simp only [Matrix.mulVec, dotProduct, highProj, Matrix.of_apply]
  trans ∑ r : Fin m, (if θ ≤ hH.eigenvalues r then
      (hH.eigenvectorBasis r).ofLp i * ⟪hH.eigenvectorBasis r, hH.eigenvectorBasis k⟫_ℂ else 0)
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      change (hH.eigenvectorBasis r).ofLp i * star ((hH.eigenvectorBasis r).ofLp l) *
          (hH.eigenvectorBasis k).ofLp l =
        (hH.eigenvectorBasis r).ofLp i *
          ((hH.eigenvectorBasis k).ofLp l * star ((hH.eigenvectorBasis r).ofLp l))
      ring
    · simp
  · have hite : ∀ r : Fin m, ⟪hH.eigenvectorBasis r, hH.eigenvectorBasis k⟫_ℂ = if r = k then 1 else 0 :=
      fun r => orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal r k
    simp_rw [hite]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    · intro r _ hrk
      simp only [hrk, ↓reduceIte, mul_zero, ite_self]
    · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma highProj_mul_self {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) : highProj hH θ * highProj hH θ = highProj hH θ := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective
  apply ContinuousLinearMap.ext
  intro v
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (highProj hH θ * highProj hH θ) v =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (highProj hH θ) v
  set b := hH.eigenvectorBasis
  rw [← b.sum_repr' v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, toEuclideanCLM_mul_apply, highProj_apply_eigenvector hH θ k,
    map_smul, highProj_apply_eigenvector hH θ k, smul_smul]
  by_cases h : θ ≤ hH.eigenvalues k <;> simp [h]

private lemma hermitian_apply_eigenvector {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (k : Fin m) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis k) =
      (hH.eigenvalues k : ℂ) • hH.eigenvectorBasis k := by
  ext i
  rw [toEuclideanCLM_apply_ofLp, hH.mulVec_eigenvectorBasis]
  simp [Complex.real_smul]

private lemma hermitian_pow_apply_eigenvector {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) :
    ∀ (r : ℕ) (k : Fin m),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (H ^ r) (hH.eigenvectorBasis k) =
        ((hH.eigenvalues k : ℂ) ^ r) • hH.eigenvectorBasis k
  | 0, k => by simp
  | r + 1, k => by
    rw [pow_succ, toEuclideanCLM_mul_apply, hermitian_apply_eigenvector hH k, map_smul,
      hermitian_pow_apply_eigenvector hH r k, smul_smul, pow_succ, mul_comm]

private lemma onb_norm_sq_sum {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)))
    (d : Fin m → ℂ) :
    ‖∑ k : Fin m, d k • b k‖ ^ 2 = ∑ k : Fin m, ‖d k‖ ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcoord : (b.repr (∑ j : Fin m, d j • b j)).ofLp k = d k := by
    rw [b.repr_apply_apply, inner_sum]
    rw [Finset.sum_eq_single k]
    · rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k k]
      simp
    · intro j _ hjk
      rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k j]
      simp [Ne.symm hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hcoord]

private lemma opNorm_le_of_eigenvector_mul {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (A : Matrix (Fin m) (Fin m) ℂ) (c : Fin m → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) A (hH.eigenvectorBasis k) = c k • hH.eigenvectorBasis k)
    (hc : ∀ k, ‖c k‖ ≤ C) :
    opNorm A ≤ C := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  set b := hH.eigenvectorBasis
  have hv_exp : v = ∑ k : Fin m, ⟪b k, v⟫_ℂ • b k := (b.sum_repr' v).symm
  have hAv_exp : Matrix.toEuclideanCLM (𝕜 := ℂ) A v =
      ∑ k : Fin m, (⟪b k, v⟫_ℂ * c k) • b k := by
    conv_lhs => rw [hv_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hA k, smul_smul]
  have hnorm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 =
      ∑ k : Fin m, ‖⟪b k, v⟫_ℂ * c k‖ ^ 2 := by
    rw [hAv_exp, onb_norm_sq_sum b]
  have hv_norm_sq : ‖v‖ ^ 2 = ∑ k : Fin m, ‖⟪b k, v⟫_ℂ‖ ^ 2 := by
    conv_lhs => rw [hv_exp]
    exact onb_norm_sq_sum b _
  have hle_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, hv_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, mul_pow, mul_comm (C ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc k) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A v), mul_nonneg hC (norm_nonneg v)]

private lemma opNorm_highProj_le_one {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) : opNorm (highProj hH θ) ≤ 1 := by
  refine opNorm_le_of_eigenvector_mul hH (highProj hH θ)
    (fun k => if θ ≤ hH.eigenvalues k then 1 else 0) zero_le_one
    (highProj_apply_eigenvector hH θ) fun k => ?_
  by_cases h : θ ≤ hH.eigenvalues k <;> simp [h]

private lemma opNorm_one_sub_highProj_le_one {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) : opNorm (1 - highProj hH θ) ≤ 1 := by
  refine opNorm_le_of_eigenvector_mul hH (1 - highProj hH θ)
    (fun k => if θ ≤ hH.eigenvalues k then 0 else 1) zero_le_one (fun k => ?_) fun k => ?_
  · rw [toEuclideanCLM_sub_apply, toEuclideanCLM_one_apply, highProj_apply_eigenvector hH θ k]
    by_cases h : θ ≤ hH.eigenvalues k <;> simp [h]
  · by_cases h : θ ≤ hH.eigenvalues k <;> simp [h]

private lemma opNorm_sub_one_mul_highProj_le {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (θ ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ k, θ ≤ hH.eigenvalues k → |hH.eigenvalues k - 1| ≤ ε) :
    opNorm ((H - 1) * highProj hH θ) ≤ ε := by
  refine opNorm_le_of_eigenvector_mul hH ((H - 1) * highProj hH θ)
    (fun k => if θ ≤ hH.eigenvalues k then ((hH.eigenvalues k - 1 : ℝ) : ℂ) else 0) hε
    (fun k => ?_) fun k => ?_
  · rw [toEuclideanCLM_mul_apply, highProj_apply_eigenvector hH θ k, map_smul,
      toEuclideanCLM_sub_apply, toEuclideanCLM_one_apply, hermitian_apply_eigenvector hH k]
    by_cases h : θ ≤ hH.eigenvalues k
    · simp only [h, ↓reduceIte, one_smul]
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    · simp only [h, ↓reduceIte, zero_smul]
  · by_cases h : θ ≤ hH.eigenvalues k
    · simp only [h, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact hb k h
    · simp only [h, ↓reduceIte, norm_zero]
      exact hε

private lemma opNorm_pow_sub_highProj_le {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) (r : ℕ) (a ε : ℝ) (ha : 0 ≤ a) (hε1 : ε ≤ 1)
    (hb : ∀ k, (0 ≤ hH.eigenvalues k ∧ hH.eigenvalues k ≤ a ∧ hH.eigenvalues k < θ) ∨
      (θ ≤ hH.eigenvalues k ∧ 1 - ε ≤ hH.eigenvalues k ∧ hH.eigenvalues k ≤ 1)) :
    opNorm (H ^ r - highProj hH θ) ≤ max (a ^ r) (1 - (1 - ε) ^ r) := by
  have hC : 0 ≤ max (a ^ r) (1 - (1 - ε) ^ r) :=
    le_trans (pow_nonneg ha r) (le_max_left _ _)
  refine opNorm_le_of_eigenvector_mul hH (H ^ r - highProj hH θ)
    (fun k => ((hH.eigenvalues k : ℂ) ^ r) - (if θ ≤ hH.eigenvalues k then 1 else 0)) hC
    (fun k => ?_) fun k => ?_
  · rw [toEuclideanCLM_sub_apply, hermitian_pow_apply_eigenvector hH r k,
      highProj_apply_eigenvector hH θ k, sub_smul]
  · rcases hb k with ⟨h0, hle_a, hlt_θ⟩ | ⟨hge_θ, hge_e, hle_1⟩
    · have hnot : ¬ (θ ≤ hH.eigenvalues k) := not_le.mpr hlt_θ
      simp only [hnot, ↓reduceIte, sub_zero, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg h0]
      exact (pow_le_pow_left₀ h0 hle_a r).trans (le_max_left _ _)
    · simp only [hge_θ, ↓reduceIte]
      have hcast : ((hH.eigenvalues k : ℂ) ^ r - 1) = (((hH.eigenvalues k ^ r - 1 : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hpow_le : hH.eigenvalues k ^ r ≤ 1 :=
        pow_le_one₀ (by linarith) hle_1
      have hpow_ge : (1 - ε) ^ r ≤ hH.eigenvalues k ^ r :=
        pow_le_pow_left₀ (by linarith) hge_e r
      rw [abs_of_nonpos (by linarith)]
      exact (by linarith : -(hH.eigenvalues k ^ r - 1) ≤ 1 - (1 - ε) ^ r).trans (le_max_right _ _)

private lemma norm_one_sub_highProj_le_norm_one_sub_H {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) (hθ : θ < 1) (v : EuclideanSpace ℂ (Fin m)) :
    (1 - θ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - highProj hH θ) v‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - H) v‖ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  set b := hH.eigenvectorBasis
  have hv_exp : v = ∑ k : Fin m, ⟪b k, v⟫_ℂ • b k := (b.sum_repr' v).symm
  have hP_exp : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - highProj hH θ) v =
      ∑ k : Fin m, (⟪b k, v⟫_ℂ * (if θ ≤ hH.eigenvalues k then (0 : ℂ) else 1)) • b k := by
    conv_lhs => rw [hv_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, toEuclideanCLM_sub_apply, toEuclideanCLM_one_apply,
      highProj_apply_eigenvector hH θ k]
    by_cases h : θ ≤ hH.eigenvalues k <;> simp [b, h]
  have hH_exp : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - H) v =
      ∑ k : Fin m, (⟪b k, v⟫_ℂ * ((1 - hH.eigenvalues k : ℝ) : ℂ)) • b k := by
    conv_lhs => rw [hv_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, toEuclideanCLM_sub_apply, toEuclideanCLM_one_apply,
      hermitian_apply_eigenvector hH k, Complex.ofReal_sub, Complex.ofReal_one,
      mul_sub, mul_one, sub_smul, smul_sub, smul_smul]
  have hnormP : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - highProj hH θ) v‖ ^ 2 =
      ∑ k : Fin m, ‖⟪b k, v⟫_ℂ * (if θ ≤ hH.eigenvalues k then (0 : ℂ) else 1)‖ ^ 2 := by
    rw [hP_exp, onb_norm_sq_sum b]
  have hnormH : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - H) v‖ ^ 2 =
      ∑ k : Fin m, ‖⟪b k, v⟫_ℂ * ((1 - hH.eigenvalues k : ℝ) : ℂ)‖ ^ 2 := by
    rw [hH_exp, onb_norm_sq_sum b]
  have hsq : ((1 - θ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - highProj hH θ) v‖) ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - H) v‖ ^ 2 := by
    rw [mul_pow, hnormP, hnormH, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : θ ≤ hH.eigenvalues k
    · simp only [h, ↓reduceIte, mul_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact sq_nonneg _
    · simp only [h, ↓reduceIte, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hlt : hH.eigenvalues k < θ := not_le.mp h
      have habs : 1 - θ ≤ |1 - hH.eigenvalues k| := by
        rw [abs_of_pos (by linarith)]
        linarith
      rw [mul_comm ((1 - θ) ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1θ.le habs 2) (sq_nonneg _)
  nlinarith [mul_nonneg h1θ.le (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - highProj hH θ) v)),
    norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - H) v)]

private lemma opNorm_one_sub_highProj_mul_le {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) (hθ : θ < 1) (M : Matrix (Fin m) (Fin m) ℂ) :
    opNorm ((1 - highProj hH θ) * M) ≤ (1 - θ)⁻¹ * opNorm ((1 - H) * M) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hbound : 0 ≤ (1 - θ)⁻¹ * opNorm ((1 - H) * M) :=
    mul_nonneg (inv_nonneg.mpr h1θ.le) (opNorm_nonneg _)
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hbound fun u => ?_
  rw [toEuclideanCLM_mul_apply]
  have h1 := norm_one_sub_highProj_le_norm_one_sub_H hH θ hθ (Matrix.toEuclideanCLM (𝕜 := ℂ) M u)
  have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - H) * M) u‖ ≤ opNorm ((1 - H) * M) * ‖u‖ :=
    ContinuousLinearMap.le_opNorm _ u
  rw [toEuclideanCLM_mul_apply] at h2
  have h3 : (1 - θ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - highProj hH θ)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) M u)‖ ≤
      opNorm ((1 - H) * M) * ‖u‖ := h1.trans h2
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr h1θ.le)
  rw [← mul_assoc, inv_mul_cancel₀ h1θ.ne', one_mul, ← mul_assoc] at h4
  exact h4

private lemma eigenvalue_mem_Icc_of_hermPart {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : opNorm A ≤ 1) (k : Fin m) :
    0 ≤ (hermPart_isHermitian ((2 : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) + (2 : ℂ)⁻¹ • A)).eigenvalues k ∧
    (hermPart_isHermitian ((2 : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) + (2 : ℂ)⁻¹ • A)).eigenvalues k ≤ 1 := by
  set H := hermPart ((2 : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) + (2 : ℂ)⁻¹ • A)
  set hH := hermPart_isHermitian ((2 : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) + (2 : ℂ)⁻¹ • A)
  have hH_eq : H = (2 : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) + (2 : ℂ)⁻¹ • hermPart A := by
    simp only [H, hermPart, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    have h2s : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2s]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  set v := hH.eigenvectorBasis k
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv_norm]; simp
  have heig : (hH.eigenvalues k : ℂ) = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) H v⟫_ℂ := by
    rw [hermitian_apply_eigenvector hH k, inner_smul_right, hvv, mul_one]
  have hH_v : Matrix.toEuclideanCLM (𝕜 := ℂ) H v =
      (2 : ℂ)⁻¹ • v + (2 : ℂ)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart A) v := by
    rw [hH_eq, map_add, map_smul, map_smul, map_one]; rfl
  have hre : hH.eigenvalues k = (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ *
      RCLike.re ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart A) v⟫_ℂ := by
    have h1 := congrArg (RCLike.re (K := ℂ)) heig
    rw [hH_v, inner_add_right, inner_smul_right, inner_smul_right, hvv, mul_one,
      RCLike.re_eq_complex_re, Complex.ofReal_re] at h1
    have hre_rhs : RCLike.re ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart A) v⟫_ℂ) =
        (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * RCLike.re ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart A) v⟫_ℂ := by
      rw [RCLike.re_eq_complex_re, Complex.add_re,
        show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
        Complex.ofReal_re, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re]
    rw [← RCLike.re_eq_complex_re, hre_rhs] at h1
    exact h1
  have habs : |RCLike.re ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart A) v⟫_ℂ| ≤ 1 := by
    calc |RCLike.re ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart A) v⟫_ℂ|
        ≤ ‖⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart A) v⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart A) v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (opNorm (hermPart A) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = opNorm (hermPart A) := by rw [hv_norm]; ring
      _ ≤ opNorm A := opNorm_hermPart_le A
      _ ≤ 1 := hA
  have hbounds := abs_le.mp habs
  constructor <;> linarith

private noncomputable def unitaryLinEquiv {m : ℕ} (u : Matrix.unitaryGroup (Fin m) ℂ) :
    EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
  LinearEquiv.ofLinearMap
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ)).toLinearMap
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ)ᴴ).toLinearMap
    (by
      ext v i
      have hu : (u : Matrix (Fin m) (Fin m) ℂ) * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp u.2
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ)ᴴ v)).ofLp i = v.ofLp i
      rw [← toEuclideanCLM_mul_apply, hu, toEuclideanCLM_one_apply])
    (by
      ext v i
      have hu : (u : Matrix (Fin m) (Fin m) ℂ)ᴴ * (u : Matrix (Fin m) (Fin m) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp u.2
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ)ᴴ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ) v)).ofLp i = v.ofLp i
      rw [← toEuclideanCLM_mul_apply, hu, toEuclideanCLM_one_apply])

private lemma range_conj_finrank_eq {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (u : Matrix.unitaryGroup (Fin m) ℂ) :
    Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℂ) P).toLinearMap) =
      Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((u : Matrix (Fin m) (Fin m) ℂ) * P * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ)).toLinearMap) := by
  set Q : Matrix (Fin m) (Fin m) ℂ := (u : Matrix (Fin m) (Fin m) ℂ) * P * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ
  have hVQ_eq : LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℂ) Q).toLinearMap =
      Submodule.map (unitaryLinEquiv u).toLinearMap
        (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℂ) P).toLinearMap) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) P
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ)ᴴ z),
        ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ)ᴴ z, rfl⟩, ?_⟩
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) P
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ)ᴴ z)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) Q z
      rw [← toEuclideanCLM_mul_apply, ← toEuclideanCLM_mul_apply]
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ) z, ?_⟩
      have hu : (u : Matrix (Fin m) (Fin m) ℂ)ᴴ * (u : Matrix (Fin m) (Fin m) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp u.2
      change Matrix.toEuclideanCLM (𝕜 := ℂ) Q (Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ) z) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (u : Matrix (Fin m) (Fin m) ℂ) (Matrix.toEuclideanCLM (𝕜 := ℂ) P z)
      rw [← toEuclideanCLM_mul_apply, ← toEuclideanCLM_mul_apply]
      have hmat : Q * (u : Matrix (Fin m) (Fin m) ℂ) = (u : Matrix (Fin m) (Fin m) ℂ) * P := by
        simp only [Q, Matrix.mul_assoc, hu, Matrix.mul_one]
      rw [hmat]
  rw [hVQ_eq, LinearEquiv.finrank_map_eq]

private lemma opNorm_one_sub_proj_mul_conj_le {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (hPp : P * P = P) (hP1 : opNorm P ≤ 1) (h1P : opNorm (1 - P) ≤ 1)
    (u : Matrix.unitaryGroup (Fin m) ℂ)
    (hlt : opNorm ((1 - (u : Matrix (Fin m) (Fin m) ℂ) * P * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ) * P) < 1) :
    let Q := (u : Matrix (Fin m) (Fin m) ℂ) * P * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ
    opNorm ((1 - P) * Q) ≤ opNorm ((1 - Q) * P) / (1 - opNorm ((1 - Q) * P)) := by
  set Q : Matrix (Fin m) (Fin m) ℂ := (u : Matrix (Fin m) (Fin m) ℂ) * P * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ
  set ε : ℝ := opNorm ((1 - Q) * P)
  have hε0 : 0 ≤ ε := opNorm_nonneg _
  have h1ε : 0 < 1 - ε := sub_pos.mpr hlt
  have hQ1 : opNorm Q ≤ 1 := by
    rw [show opNorm Q = opNorm P from opNorm_conj_unitary u P]
    exact hP1
  set VP : Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
    LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℂ) P).toLinearMap
  set VQ : Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
    LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℂ) Q).toLinearMap
  have hmemP : ∀ x ∈ VP, Matrix.toEuclideanCLM (𝕜 := ℂ) P x = x := by
    rintro x ⟨y, rfl⟩
    change Matrix.toEuclideanCLM (𝕜 := ℂ) P (Matrix.toEuclideanCLM (𝕜 := ℂ) P y) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) P y
    rw [← toEuclideanCLM_mul_apply, hPp]
  have hfinrank : Module.finrank ℂ VP = Module.finrank ℂ VQ := range_conj_finrank_eq P u
  let T : VP →ₗ[ℂ] VQ :=
    { toFun := fun x => ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) Q x.1, ⟨x.1, rfl⟩⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hT_lb : ∀ x : VP, (1 - ε) * ‖x.1‖ ≤ ‖(T x).1‖ := by
    intro x
    have hPx : Matrix.toEuclideanCLM (𝕜 := ℂ) P x.1 = x.1 := hmemP x.1 x.2
    have hdiff : x.1 - Matrix.toEuclideanCLM (𝕜 := ℂ) Q x.1 =
        Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - Q) * P) x.1 := by
      rw [toEuclideanCLM_mul_apply (1 - Q) P, hPx, toEuclideanCLM_sub_apply, toEuclideanCLM_one_apply]
    have hle1 : ‖x.1 - Matrix.toEuclideanCLM (𝕜 := ℂ) Q x.1‖ ≤ ε * ‖x.1‖ := by
      rw [hdiff]
      exact ContinuousLinearMap.le_opNorm _ _
    have hle2 : ‖x.1‖ - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q x.1‖ ≤
        ‖x.1 - Matrix.toEuclideanCLM (𝕜 := ℂ) Q x.1‖ := norm_sub_norm_le _ _
    change (1 - ε) * ‖x.1‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q x.1‖
    linarith
  have hT_inj : Function.Injective T := by
    intro x₁ x₂ hEq
    have hzero : T (x₁ - x₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hlb := hT_lb (x₁ - x₂)
    rw [hzero] at hlb
    have hnorm0 : ‖(x₁ - x₂).1‖ = 0 := by
      have : (1 - ε) * ‖(x₁ - x₂).1‖ ≤ 0 := by simpa using hlb
      nlinarith [norm_nonneg (x₁ - x₂).1]
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
  have hT_surj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hT_inj
  dsimp only
  change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - P) * Q) :
      EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))‖ ≤ ε / (1 - ε)
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hε0 h1ε.le) fun z => ?_
  let y : VQ := ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) Q z, ⟨z, rfl⟩⟩
  obtain ⟨x, hx⟩ := hT_surj y
  have hQx : Matrix.toEuclideanCLM (𝕜 := ℂ) Q x.1 = Matrix.toEuclideanCLM (𝕜 := ℂ) Q z :=
    congrArg Subtype.val hx
  have hx_le : (1 - ε) * ‖x.1‖ ≤ ‖z‖ := by
    calc (1 - ε) * ‖x.1‖ ≤ ‖(T x).1‖ := hT_lb x
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q z‖ := by rw [hx]
      _ ≤ opNorm Q * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hQ1 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hPx : Matrix.toEuclideanCLM (𝕜 := ℂ) P x.1 = x.1 := hmemP x.1 x.2
  have h1Px : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) x.1 = 0 := by
    rw [toEuclideanCLM_sub_apply, toEuclideanCLM_one_apply, hPx, sub_self]
  have hrewrite : Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - P) * Q) z =
      -(Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - Q) * P) x.1)) := by
    rw [toEuclideanCLM_mul_apply (1 - P) Q, ← hQx, toEuclideanCLM_mul_apply (1 - Q) P, hPx,
      toEuclideanCLM_sub_apply 1 Q, toEuclideanCLM_one_apply,
      map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P)), h1Px, zero_sub, neg_neg]
  have hbd : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - P) * Q) z‖ ≤ ε * ‖x.1‖ := by
    rw [hrewrite, norm_neg]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - Q) * P) x.1)‖
        ≤ opNorm (1 - P) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - Q) * P) x.1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (ε * ‖x.1‖) :=
          mul_le_mul h1P (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
      _ = ε * ‖x.1‖ := one_mul _
  have hmul : (1 - ε) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - P) * Q) z‖ ≤ ε * ‖z‖ := by
    calc (1 - ε) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - P) * Q) z‖
        ≤ (1 - ε) * (ε * ‖x.1‖) := mul_le_mul_of_nonneg_left hbd h1ε.le
      _ = ε * ((1 - ε) * ‖x.1‖) := by ring
      _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_left hx_le hε0
  rw [div_mul_eq_mul_div, le_div_iff₀ h1ε, mul_comm]
  exact hmul

private lemma opNorm_proj_sub_conj_le {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (hPh : P.IsHermitian) (hPp : P * P = P) (hP1 : opNorm P ≤ 1) (h1P : opNorm (1 - P) ≤ 1)
    (u : Matrix.unitaryGroup (Fin m) ℂ)
    (hlt : opNorm ((1 - (u : Matrix (Fin m) (Fin m) ℂ) * P * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ) * P) < 1) :
    let Q := (u : Matrix (Fin m) (Fin m) ℂ) * P * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ
    opNorm (P - Q) ≤ opNorm ((1 - Q) * P) + opNorm ((1 - Q) * P) / (1 - opNorm ((1 - Q) * P)) := by
  set Q : Matrix (Fin m) (Fin m) ℂ := (u : Matrix (Fin m) (Fin m) ℂ) * P * (u : Matrix (Fin m) (Fin m) ℂ)ᴴ
  have hQh : Q.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hPh.eq]
  have h1PQ : opNorm ((1 - P) * Q) ≤ opNorm ((1 - Q) * P) / (1 - opNorm ((1 - Q) * P)) :=
    opNorm_one_sub_proj_mul_conj_le P hPp hP1 h1P u hlt
  have hQ1P : opNorm (Q * (1 - P)) ≤ opNorm ((1 - Q) * P) / (1 - opNorm ((1 - Q) * P)) := by
    have hadj : ((1 - P) * Q)ᴴ = Q * (1 - P) := by
      rw [Matrix.conjTranspose_mul, hQh.eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
    rw [← hadj, opNorm_conjTranspose]
    exact h1PQ
  have hsplit : P - Q = (1 - Q) * P - Q * (1 - P) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  dsimp only
  rw [hsplit]
  have htri := opNorm_sub_le ((1 - Q) * P) (Q * (1 - P))
  linarith

/- Section 2: Guichardet theorem (Property (FH) implies Kazhdan pair and spectral gap) -/

private def fixedSubspace {Γ E : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Γ →* E ≃ₗᵢ[ℂ] E) : Submodule ℂ E where
  carrier := {w | ∀ g : Γ, ρ g w = w}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero _
  smul_mem' c x hx g := by rw [map_smul, hx g]

private lemma isClosed_fixedSubspace {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : Γ →* E ≃ₗᵢ[ℂ] E) :
    IsClosed (fixedSubspace ρ : Set E) := by
  have heq : (fixedSubspace ρ : Set E) = ⋂ g : Γ, {w : E | ρ g w = w} := by
    ext w; simp [fixedSubspace]
  rw [heq]
  exact isClosed_iInter fun g => isClosed_eq (ρ g).continuous continuous_id

private lemma completeSpace_fixedSubspace {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (ρ : Γ →* E ≃ₗᵢ[ℂ] E) :
    CompleteSpace ↥(fixedSubspace ρ) :=
  (isClosed_fixedSubspace ρ).completeSpace_coe

private lemma completeSpace_fixedSubspace_orth {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (ρ : Γ →* E ≃ₗᵢ[ℂ] E) :
    CompleteSpace ↥(fixedSubspace ρ)ᗮ :=
  (Submodule.isClosed_orthogonal (fixedSubspace ρ)).completeSpace_coe

private lemma mem_orth_fixedSubspace_map {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : Γ →* E ≃ₗᵢ[ℂ] E) (g : Γ) {w : E}
    (hw : w ∈ (fixedSubspace ρ)ᗮ) : ρ g w ∈ (fixedSubspace ρ)ᗮ := by
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro u hu
  have hgu : ρ g⁻¹ u = u := hu g⁻¹
  have h1 : ρ g (ρ g⁻¹ u) = u := by
    change (ρ g * ρ g⁻¹) u = u
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  calc ⟪u, ρ g w⟫_ℂ = ⟪ρ g (ρ g⁻¹ u), ρ g w⟫_ℂ := by rw [h1]
    _ = ⟪ρ g⁻¹ u, w⟫_ℂ := (ρ g).inner_map_map _ _
    _ = ⟪u, w⟫_ℂ := by rw [hgu]
    _ = 0 := hw u hu

private noncomputable def orthRep {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : Γ →* E ≃ₗᵢ[ℂ] E) :
    Γ →* ↥(fixedSubspace ρ)ᗮ ≃ₗᵢ[ℂ] ↥(fixedSubspace ρ)ᗮ where
  toFun g :=
    { toFun := fun w => ⟨ρ g w.1, mem_orth_fixedSubspace_map ρ g w.2⟩
      invFun := fun w => ⟨ρ g⁻¹ w.1, mem_orth_fixedSubspace_map ρ g⁻¹ w.2⟩
      map_add' := fun x y => by ext; exact map_add (ρ g) x.1 y.1
      map_smul' := fun c x => by ext; exact map_smul (ρ g) c x.1
      left_inv := fun w => by
        ext; change (ρ g⁻¹ * ρ g) w.1 = w.1
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun w => by
        ext; change (ρ g * ρ g⁻¹) w.1 = w.1
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      norm_map' := fun w => (ρ g).norm_map w.1 }
  map_one' := by ext w; change ρ 1 w.1 = w.1; rw [map_one]; rfl
  map_mul' g h := by ext w; change ρ (g * h) w.1 = ρ g (ρ h w.1); rw [map_mul]; rfl

private lemma orthRep_no_fixed {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : Γ →* E ≃ₗᵢ[ℂ] E) (w : ↥(fixedSubspace ρ)ᗮ)
    (hw : ∀ g : Γ, orthRep ρ g w = w) : w = 0 := by
  have hmem : w.1 ∈ fixedSubspace ρ := fun g => congrArg Subtype.val (hw g)
  have h0 : ⟪w.1, w.1⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp w.2 w.1 hmem
  exact Subtype.ext (inner_self_eq_zero.mp h0)

private lemma exists_kazhdan_pair_of_FH {Γ : Type} [Group Γ] [Countable Γ]
    (hFH : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Γ →* H ≃ₗᵢ[ℂ] H) (c : Γ → H), (∀ g h, c (g * h) = c g + σ g (c h)) →
      ∃ w : H, ∀ g, c g = σ g w - w) :
    ∃ (F : Finset Γ) (κ : ℝ), 1 ∈ F ∧ (∀ g ∈ F, g⁻¹ ∈ F) ∧ 0 < κ ∧ κ ≤ 1 ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (σ : Γ →* H ≃ₗᵢ[ℂ] H),
        (∀ w : H, (∀ g : Γ, σ g w = w) → w = 0) →
        ∀ w : H, κ ^ 2 * ‖w‖ ^ 2 ≤ ∑ g ∈ F, ‖σ g w - w‖ ^ 2 := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat Γ
  let F : ℕ → Finset Γ := fun k =>
    insert 1 (((Finset.range k).image e) ∪ ((Finset.range k).image fun i => (e i)⁻¹))
  have hF1 : ∀ k, (1 : Γ) ∈ F k := fun k => Finset.mem_insert_self _ _
  have hFsym : ∀ k, ∀ g ∈ F k, g⁻¹ ∈ F k := by
    intro k g hg
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hg ⊢
    rcases hg with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · left; simp
    · right; right; exact ⟨i, hi, rfl⟩
    · right; left; exact ⟨i, hi, (inv_inv (e i)).symm⟩
  have hFexh : ∀ g : Γ, ∃ k₀ : ℕ, ∀ k ≥ k₀, g ∈ F k := by
    intro g
    obtain ⟨i, rfl⟩ := he g
    refine ⟨i + 1, fun k hk => ?_⟩
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    right; left; exact ⟨i, by omega, rfl⟩
  have hex_k : ∃ k : ℕ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Γ →* H ≃ₗᵢ[ℂ] H),
      (∀ w : H, (∀ g : Γ, σ g w = w) → w = 0) →
      ∀ u : H, ‖u‖ = 1 → ∃ g ∈ F k, (1 / 4 : ℝ) ^ k < ‖σ g u - u‖ := by
    by_contra hno
    push Not at hno
    choose H instN instI instC σ hfix u hu hsmall using hno
    let : ∀ k, NormedAddCommGroup (H k) := instN
    let : ∀ k, InnerProductSpace ℂ (H k) := instI
    let : ∀ k, CompleteSpace (H k) := instC
    let L : Type := lp H 2
    have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h2r : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
    have hmem_act : ∀ (g : Γ) (f : L), Memℓp (fun k => σ k g (f k)) 2 := by
      intro g f
      rw [memℓp_gen_iff hp2]
      have hf := (memℓp_gen_iff hp2).mp f.2
      simpa only [(σ _ g).norm_map] using hf
    let σSum : Γ →* L ≃ₗᵢ[ℂ] L :=
      { toFun := fun g =>
          { toFun := fun f => ⟨fun k => σ k g (f k), hmem_act g f⟩
            invFun := fun f => ⟨fun k => σ k g⁻¹ (f k), hmem_act g⁻¹ f⟩
            map_add' := fun f₁ f₂ => by
              apply lp.ext; funext k
              exact map_add (σ k g) (f₁ k) (f₂ k)
            map_smul' := fun a f => by
              apply lp.ext; funext k
              exact map_smul (σ k g) a (f k)
            left_inv := fun f => by
              apply lp.ext; funext k
              change (σ k g⁻¹ * σ k g) (f k) = f k
              rw [← map_mul, inv_mul_cancel, map_one]; rfl
            right_inv := fun f => by
              apply lp.ext; funext k
              change (σ k g * σ k g⁻¹) (f k) = f k
              rw [← map_mul, mul_inv_cancel, map_one]; rfl
            norm_map' := fun f => by
              rw [lp.norm_eq_tsum_rpow hp2, lp.norm_eq_tsum_rpow hp2]
              congr 1; refine tsum_congr fun k => ?_
              change ‖σ k g (f k)‖ ^ (2 : ENNReal).toReal = ‖f k‖ ^ (2 : ENNReal).toReal
              rw [(σ k g).norm_map] }
        map_one' := by
          ext f k
          change σ k 1 (f k) = f k
          rw [map_one]; rfl
        map_mul' := fun g h => by
          ext f k
          change σ k (g * h) (f k) = σ k g (σ k h (f k))
          rw [map_mul]; rfl }
    have hmem_c : ∀ g : Γ, Memℓp (fun k => ((2 : ℂ) ^ k) • (σ k g (u k) - u k)) 2 := by
      intro g
      rw [memℓp_gen_iff hp2, h2r]
      obtain ⟨k₀, hk₀⟩ := hFexh g
      rw [← summable_nat_add_iff k₀]
      have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + k₀)) :=
        (summable_nat_add_iff k₀).mpr summable_geometric_two
      refine Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (norm_nonneg _) 2) (fun k => ?_) hgeom
      have hgk : g ∈ F (k + k₀) := hk₀ (k + k₀) (Nat.le_add_left k₀ k)
      have hbd1 : ‖((2 : ℂ) ^ (k + k₀)) • (σ (k + k₀) g (u (k + k₀)) - u (k + k₀))‖ ≤
          (1 / 2 : ℝ) ^ (k + k₀) := by
        rw [norm_smul, norm_pow]
        have h2n : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
        rw [h2n]
        calc (2 : ℝ) ^ (k + k₀) * ‖σ (k + k₀) g (u (k + k₀)) - u (k + k₀)‖
            ≤ (2 : ℝ) ^ (k + k₀) * (1 / 4 : ℝ) ^ (k + k₀) :=
              mul_le_mul_of_nonneg_left (hsmall (k + k₀) g hgk) (by positivity)
          _ = (2 * (1 / 4 : ℝ)) ^ (k + k₀) := (mul_pow 2 (1 / 4) (k + k₀)).symm
          _ = (1 / 2 : ℝ) ^ (k + k₀) := by norm_num
      rw [Real.rpow_two]
      have hsq : ‖((2 : ℂ) ^ (k + k₀)) • (σ (k + k₀) g (u (k + k₀)) - u (k + k₀))‖ ^ 2 ≤
          ((1 / 2 : ℝ) ^ (k + k₀)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbd1 2
      have hle_self : ((1 / 2 : ℝ) ^ (k + k₀)) ^ 2 ≤ (1 / 2 : ℝ) ^ (k + k₀) := by
        have h0 : 0 ≤ (1 / 2 : ℝ) ^ (k + k₀) := by positivity
        have h1 : (1 / 2 : ℝ) ^ (k + k₀) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      exact hsq.trans hle_self
    let c : Γ → L := fun g => ⟨fun k => ((2 : ℂ) ^ k) • (σ k g (u k) - u k), hmem_c g⟩
    have hcoc : ∀ g h : Γ, c (g * h) = c g + σSum g (c h) := by
      intro g h
      apply lp.ext; funext k
      change ((2 : ℂ) ^ k) • (σ k (g * h) (u k) - u k) =
        ((2 : ℂ) ^ k) • (σ k g (u k) - u k) +
          σ k g (((2 : ℂ) ^ k) • (σ k h (u k) - u k))
      rw [map_smul, map_sub, map_mul]
      change ((2 : ℂ) ^ k) • (σ k g (σ k h (u k)) - u k) =
        ((2 : ℂ) ^ k) • (σ k g (u k) - u k) +
          ((2 : ℂ) ^ k) • (σ k g (σ k h (u k)) - σ k g (u k))
      rw [← smul_add]
      congr 1
      abel
    obtain ⟨w, hw⟩ := hFH L σSum c hcoc
    have hwk : ∀ k : ℕ, w k = ((2 : ℂ) ^ k) • u k := by
      intro k
      have hinv : ∀ g : Γ, σ k g (((2 : ℂ) ^ k) • u k - w k) = ((2 : ℂ) ^ k) • u k - w k := by
        intro g
        have hwg := congrFun (congrArg (fun f : L => (f : ∀ j, H j)) (hw g)) k
        change ((2 : ℂ) ^ k) • (σ k g (u k) - u k) = σ k g (w k) - w k at hwg
        rw [map_sub, map_smul]
        rw [smul_sub] at hwg
        have hstep : σ k g (((2 : ℂ) ^ k) • u k) - ((2 : ℂ) ^ k) • u k = σ k g (w k) - w k := by
          rw [map_smul]; exact hwg
        exact sub_eq_sub_iff_sub_eq_sub.mp (by rw [← map_smul]; exact hstep)
      have h0 := hfix k (((2 : ℂ) ^ k) • u k - w k) hinv
      exact (sub_eq_zero.mp h0).symm
    obtain ⟨k, hk⟩ := exists_nat_gt ‖w‖
    have hle : (2 : ℝ) ^ k ≤ ‖w‖ := by
      have h1 := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) w k
      rw [hwk k, norm_smul, norm_pow, hu k, mul_one] at h1
      have h2n : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
      rwa [h2n] at h1
    have hlt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    linarith
  obtain ⟨k, hk⟩ := hex_k
  refine ⟨F k, (1 / 4 : ℝ) ^ k, hF1 k, hFsym k, by positivity,
    pow_le_one₀ (by norm_num) (by norm_num), ?_⟩
  intro H _ _ _ σ hfix w
  by_cases hw : w = 0
  · subst hw; simp
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le)]
      exact inv_mul_cancel₀ hwn.ne'
    obtain ⟨g, hgF, hgt⟩ := hk H σ hfix u hu
    have hscale : ‖σ g u - u‖ = ‖w‖⁻¹ * ‖σ g w - w‖ := by
      simp only [u, map_smul, ← smul_sub, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hwn.le)]
    rw [hscale] at hgt
    have hle1 : (1 / 4 : ℝ) ^ k * ‖w‖ ≤ ‖σ g w - w‖ := by
      have hmul := mul_le_mul_of_nonneg_left hgt.le hwn.le
      rw [← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul, mul_comm] at hmul
      exact hmul
    have hsq : ((1 / 4 : ℝ) ^ k) ^ 2 * ‖w‖ ^ 2 ≤ ‖σ g w - w‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hle1 2
    exact hsq.trans (Finset.single_le_sum (fun x _ => sq_nonneg ‖σ x w - w‖) hgF)

private noncomputable def M_op {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (F : Finset Γ) (ρ : Γ →* E ≃ₗᵢ[ℂ] E) : E →L[ℂ] E :=
  (2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ E +
    ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (ρ g).toLinearIsometry.toContinuousLinearMap

private lemma M_op_apply {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (F : Finset Γ) (ρ : Γ →* E ≃ₗᵢ[ℂ] E) (w : E) :
    M_op F ρ w = (2 : ℂ)⁻¹ • w + ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, ρ g w := by
  simp only [M_op, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    _root_.sum_apply]
  rfl

private lemma M_op_sub_inner_re {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (F : Finset Γ) (hFpos : 0 < F.card)
    (ρ : Γ →* E ≃ₗᵢ[ℂ] E) (w : E) :
    RCLike.re ⟪w - M_op F ρ w, w⟫_ℂ = (4 * (F.card : ℝ))⁻¹ * ∑ g ∈ F, ‖ρ g w - w‖ ^ 2 := by
  have hFne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFpos.ne'
  have hsum : ∑ g ∈ F, ‖ρ g w - w‖ ^ 2 =
      2 * (F.card : ℝ) * ‖w‖ ^ 2 - 2 * ∑ g ∈ F, RCLike.re ⟪ρ g w, w⟫_ℂ := by
    have hterm : ∀ g : Γ, ‖ρ g w - w‖ ^ 2 = 2 * ‖w‖ ^ 2 - 2 * RCLike.re ⟪ρ g w, w⟫_ℂ := by
      intro g
      rw [norm_sub_sq (𝕜 := ℂ), (ρ g).norm_map]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hlhs : RCLike.re ⟪w - M_op F ρ w, w⟫_ℂ =
      (2 : ℝ)⁻¹ * ‖w‖ ^ 2 - (2 * (F.card : ℝ))⁻¹ * ∑ g ∈ F, RCLike.re ⟪ρ g w, w⟫_ℂ := by
    rw [M_op_apply, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, sum_inner]
    have hcast1 : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [map_inv₀, map_ofNat]; norm_num
    have hcast2 : (starRingEnd ℂ) (2 * (F.card : ℂ))⁻¹ = (((2 * (F.card : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [map_inv₀, map_mul, map_ofNat, Complex.conj_natCast]; push_cast; rfl
    rw [hcast1, hcast2, map_sub, map_add]
    simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    simp only [← RCLike.re_eq_complex_re, map_sum, inner_self_eq_norm_sq (𝕜 := ℂ)]
    ring
  rw [hlhs, hsum]
  field_simp [hFne]
  ring

private lemma M_op_fixed {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (F : Finset Γ) (hFpos : 0 < F.card)
    (ρ : Γ →* E ≃ₗᵢ[ℂ] E) {w : E} (hw : w ∈ fixedSubspace ρ) :
    M_op F ρ w = w := by
  have hFne : (F.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hFpos.ne'
  rw [M_op_apply]
  have hsum : ∑ g ∈ F, ρ g w = (F.card : ℂ) • w := by
    calc ∑ g ∈ F, ρ g w = ∑ _g ∈ F, w := Finset.sum_congr rfl fun g _ => hw g
      _ = F.card • w := Finset.sum_const _
      _ = (F.card : ℂ) • w := by rw [Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, ← add_smul]
  have hcoeff : (2 : ℂ)⁻¹ + (2 * (F.card : ℂ))⁻¹ * (F.card : ℂ) = 1 := by
    field_simp [hFne]; ring
  rw [hcoeff, one_smul]

private lemma M_op_maps_orth {Γ E : Type} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (F : Finset Γ) (ρ : Γ →* E ≃ₗᵢ[ℂ] E) {w : E}
    (hw : w ∈ (fixedSubspace ρ)ᗮ) :
    M_op F ρ w ∈ (fixedSubspace ρ)ᗮ := by
  rw [M_op_apply]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => mem_orth_fixedSubspace_map ρ g hw))

private lemma M_op_no_eigenvalue_in_gap {Γ H : Type} [Group Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : Finset Γ) (hFpos : 0 < F.card) {κ : ℝ}
    (hKaz : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (σ : Γ →* E ≃ₗᵢ[ℂ] E),
      (∀ w : E, (∀ g : Γ, σ g w = w) → w = 0) →
      ∀ w : E, κ ^ 2 * ‖w‖ ^ 2 ≤ ∑ g ∈ F, ‖σ g w - w‖ ^ 2)
    (σ : Γ →* H ≃ₗᵢ[ℂ] H) {lam : ℝ}
    (hlam1 : 1 - κ ^ 2 / (4 * (F.card : ℝ)) < lam) (hlam2 : lam < 1)
    {w : H} (hw : M_op F σ w = (lam : ℂ) • w) : w = 0 := by
  have : CompleteSpace ↥(fixedSubspace σ) := completeSpace_fixedSubspace σ
  have : (fixedSubspace σ).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have : CompleteSpace ↥(fixedSubspace σ)ᗮ := completeSpace_fixedSubspace_orth σ
  let w₁ : H := (fixedSubspace σ).starProjection w
  let w₂ : H := (fixedSubspace σ)ᗮ.starProjection w
  have hw_eq : w₁ + w₂ = w := Submodule.starProjection_add_starProjection_orthogonal w
  have hw₁_mem : w₁ ∈ fixedSubspace σ := Submodule.coe_mem _
  have hw₂_mem : w₂ ∈ (fixedSubspace σ)ᗮ := Submodule.coe_mem _
  have hM1 : M_op F σ w₁ = w₁ := M_op_fixed F hFpos σ hw₁_mem
  have hM2_mem : M_op F σ w₂ ∈ (fixedSubspace σ)ᗮ := M_op_maps_orth F σ hw₂_mem
  have hcomb : w₁ + M_op F σ w₂ = (lam : ℂ) • w₁ + (lam : ℂ) • w₂ := by
    calc w₁ + M_op F σ w₂ = M_op F σ (w₁ + w₂) := by rw [map_add, hM1]
      _ = M_op F σ w := by rw [hw_eq]
      _ = (lam : ℂ) • w := hw
      _ = (lam : ℂ) • (w₁ + w₂) := by rw [hw_eq]
      _ = (lam : ℂ) • w₁ + (lam : ℂ) • w₂ := smul_add _ _ _
  have hdiff_eq : ((1 - lam : ℝ) : ℂ) • w₁ = (lam : ℂ) • w₂ - M_op F σ w₂ := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hcomb, add_comm ((lam : ℂ) • w₁)])
  have hw₁_zero : w₁ = 0 := by
    have hmem1 : ((1 - lam : ℝ) : ℂ) • w₁ ∈ fixedSubspace σ :=
      Submodule.smul_mem _ _ hw₁_mem
    have hmem2 : ((1 - lam : ℝ) : ℂ) • w₁ ∈ (fixedSubspace σ)ᗮ := by
      rw [hdiff_eq]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hw₂_mem) hM2_mem
    have h0 : ⟪((1 - lam : ℝ) : ℂ) • w₁, ((1 - lam : ℝ) : ℂ) • w₁⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hmem2 _ hmem1
    have hsm0 : ((1 - lam : ℝ) : ℂ) • w₁ = 0 := inner_self_eq_zero.mp h0
    have hne : ((1 - lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    exact (smul_eq_zero.mp hsm0).resolve_left hne
  have hw_orth : w ∈ (fixedSubspace σ)ᗮ := by
    rw [← hw_eq, hw₁_zero, zero_add]; exact hw₂_mem
  have hkaz := hKaz ↥(fixedSubspace σ)ᗮ (orthRep σ) (orthRep_no_fixed σ) ⟨w, hw_orth⟩
  have hkaz' : κ ^ 2 * ‖w‖ ^ 2 ≤ ∑ g ∈ F, ‖σ g w - w‖ ^ 2 := hkaz
  have hre_sub := M_op_sub_inner_re F hFpos σ w
  have hre_lhs : RCLike.re ⟪w - M_op F σ w, w⟫_ℂ = (1 - lam) * ‖w‖ ^ 2 := by
    have hsub : w - M_op F σ w = ((1 - lam : ℝ) : ℂ) • w := by
      rw [hw, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hsub, inner_smul_left, Complex.conj_ofReal, RCLike.re_eq_complex_re,
      Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hFposR : (0 : ℝ) < 4 * (F.card : ℝ) := by positivity
  have hle_gap : κ ^ 2 / (4 * (F.card : ℝ)) * ‖w‖ ^ 2 ≤ (1 - lam) * ‖w‖ ^ 2 := by
    rw [← hre_lhs, hre_sub, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hkaz' (inv_nonneg.mpr hFposR.le)
  have hnorm0 : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

private lemma M_op_fixed_implies_invariant {Γ H : Type} [Group Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : Finset Γ) (hFpos : 0 < F.card) {κ : ℝ} (hκ0 : 0 < κ)
    (hKaz : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (σ : Γ →* E ≃ₗᵢ[ℂ] E),
      (∀ w : E, (∀ g : Γ, σ g w = w) → w = 0) →
      ∀ w : E, κ ^ 2 * ‖w‖ ^ 2 ≤ ∑ g ∈ F, ‖σ g w - w‖ ^ 2)
    (σ : Γ →* H ≃ₗᵢ[ℂ] H) {w : H} (hw : M_op F σ w = w) :
    ∀ g : Γ, σ g w = w := by
  have : CompleteSpace ↥(fixedSubspace σ) := completeSpace_fixedSubspace σ
  have : (fixedSubspace σ).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have : CompleteSpace ↥(fixedSubspace σ)ᗮ := completeSpace_fixedSubspace_orth σ
  let w₁ : H := (fixedSubspace σ).starProjection w
  let w₂ : H := (fixedSubspace σ)ᗮ.starProjection w
  have hw_eq : w₁ + w₂ = w := Submodule.starProjection_add_starProjection_orthogonal w
  have hM1 : M_op F σ w₁ = w₁ := M_op_fixed F hFpos σ (Submodule.coe_mem _)
  have hM2 : M_op F σ w₂ = w₂ := by
    have h1 : w₁ + M_op F σ w₂ = w₁ + w₂ := by
      calc w₁ + M_op F σ w₂ = M_op F σ (w₁ + w₂) := by rw [map_add, hM1]
        _ = M_op F σ w := by rw [hw_eq]
        _ = w := hw
        _ = w₁ + w₂ := hw_eq.symm
    exact add_left_cancel h1
  have hkaz := hKaz ↥(fixedSubspace σ)ᗮ (orthRep σ) (orthRep_no_fixed σ) ⟨w₂, Submodule.coe_mem _⟩
  have hre := M_op_sub_inner_re F hFpos σ w₂
  rw [hM2, sub_self, inner_zero_left, map_zero] at hre
  have hFposR : (0 : ℝ) < 4 * (F.card : ℝ) := by positivity
  have hsum0 : ∑ g ∈ F, ‖σ g w₂ - w₂‖ ^ 2 = 0 := by
    have := mul_eq_zero.mp hre.symm
    exact this.resolve_left (inv_ne_zero hFposR.ne')
  have hkaz' : κ ^ 2 * ‖w₂‖ ^ 2 ≤ 0 := by
    have h1 : κ ^ 2 * ‖w₂‖ ^ 2 ≤ ∑ g ∈ F, ‖σ g w₂ - w₂‖ ^ 2 := hkaz
    linarith
  have hw₂_zero : w₂ = 0 := by
    have h0 : ‖w₂‖ ^ 2 = 0 := by nlinarith [sq_pos_of_pos hκ0, sq_nonneg ‖w₂‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hw_mem : w ∈ fixedSubspace σ := by
    rw [← hw_eq, hw₂_zero, add_zero]; exact Submodule.coe_mem _
  exact hw_mem

/- Section 3: Vector ultraproduct Hilbert space and asymptotic unitary representation -/

private lemma hyperfilter_le_atTop : (Filter.hyperfilter ℕ : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Filter.hyperfilter_le_cofinite

private lemma tendsto_limUnder_of_bdd_complex {f : ℕ → ℂ} (hb : ∃ C : ℝ, ∀ j, ‖f j‖ ≤ C) :
    Tendsto f (Filter.hyperfilter ℕ) (𝓝 (limUnder (Filter.hyperfilter ℕ) f)) := by
  obtain ⟨C, hC⟩ := hb
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) C) := isCompact_closedBall 0 C
  have hmem : ∀ j, f j ∈ Metric.closedBall (0 : ℂ) C := fun j => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC j
  have hle : ((Filter.hyperfilter ℕ).map f : Filter ℂ) ≤ Filter.principal (Metric.closedBall 0 C) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hmem)
  obtain ⟨L, _, hL⟩ := hcomp.ultrafilter_le_nhds ((Filter.hyperfilter ℕ).map f) hle
  exact tendsto_nhds_limUnder ⟨L, hL⟩

private structure BVec (n : ℕ → ℕ) : Type where
  seq : ∀ j : ℕ, EuclideanSpace ℂ (Fin (n j))
  bdd : ∃ C : ℝ, ∀ j : ℕ, ‖seq j‖ ≤ C

namespace BVec

variable {n : ℕ → ℕ}

private lemma ext {f g : BVec n} (h : ∀ j, f.seq j = g.seq j) : f = g := by
  cases f; cases g; simp only [mk.injEq]; funext j; exact h j

private instance : Zero (BVec n) := ⟨⟨fun _ => 0, ⟨0, fun _ => by simp⟩⟩⟩

private instance : Add (BVec n) :=
  ⟨fun f g => ⟨fun j => f.seq j + g.seq j, by
    obtain ⟨C1, h1⟩ := f.bdd
    obtain ⟨C2, h2⟩ := g.bdd
    exact ⟨C1 + C2, fun j => (norm_add_le _ _).trans (add_le_add (h1 j) (h2 j))⟩⟩⟩

private instance : Neg (BVec n) :=
  ⟨fun f => ⟨fun j => -f.seq j, by
    obtain ⟨C, h⟩ := f.bdd
    exact ⟨C, fun j => by rw [norm_neg]; exact h j⟩⟩⟩

private instance : Sub (BVec n) :=
  ⟨fun f g => ⟨fun j => f.seq j - g.seq j, by
    obtain ⟨C1, h1⟩ := f.bdd
    obtain ⟨C2, h2⟩ := g.bdd
    exact ⟨C1 + C2, fun j => (norm_sub_le _ _).trans (add_le_add (h1 j) (h2 j))⟩⟩⟩

private instance : SMul ℂ (BVec n) :=
  ⟨fun c f => ⟨fun j => c • f.seq j, by
    obtain ⟨C, h⟩ := f.bdd
    exact ⟨‖c‖ * max C 0, fun j => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((h j).trans (le_max_left _ _)) (norm_nonneg _)⟩⟩⟩

private instance : AddCommGroup (BVec n) where
  add_assoc a b c := BVec.ext fun j => add_assoc (a.seq j) (b.seq j) (c.seq j)
  zero_add a := BVec.ext fun j => zero_add (a.seq j)
  add_zero a := BVec.ext fun j => add_zero (a.seq j)
  add_comm a b := BVec.ext fun j => add_comm (a.seq j) (b.seq j)
  sub_eq_add_neg a b := BVec.ext fun j => sub_eq_add_neg (a.seq j) (b.seq j)
  neg_add_cancel a := BVec.ext fun j => neg_add_cancel (a.seq j)
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance : Module ℂ (BVec n) where
  one_smul a := BVec.ext fun j => one_smul ℂ (a.seq j)
  mul_smul c1 c2 a := BVec.ext fun j => mul_smul c1 c2 (a.seq j)
  smul_zero c := BVec.ext fun _ => smul_zero c
  smul_add c a b := BVec.ext fun j => smul_add c (a.seq j) (b.seq j)
  add_smul c1 c2 a := BVec.ext fun j => add_smul c1 c2 (a.seq j)
  zero_smul a := BVec.ext fun j => zero_smul ℂ (a.seq j)

private lemma inner_bdd (f g : BVec n) : ∃ C : ℝ, ∀ j, ‖⟪f.seq j, g.seq j⟫_ℂ‖ ≤ C := by
  obtain ⟨C1, h1⟩ := f.bdd
  obtain ⟨C2, h2⟩ := g.bdd
  refine ⟨max C1 0 * max C2 0, fun j => (norm_inner_le_norm _ _).trans ?_⟩
  exact mul_le_mul ((h1 j).trans (le_max_left _ _)) ((h2 j).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

private noncomputable def ultraInner (f g : BVec n) : ℂ :=
  limUnder (Filter.hyperfilter ℕ) (fun j => ⟪f.seq j, g.seq j⟫_ℂ)

private lemma tendsto_ultraInner (f g : BVec n) :
    Tendsto (fun j => ⟪f.seq j, g.seq j⟫_ℂ) (Filter.hyperfilter ℕ) (𝓝 (ultraInner f g)) :=
  tendsto_limUnder_of_bdd_complex (inner_bdd f g)

private noncomputable instance instPreInnerCore : PreInnerProductSpace.Core ℂ (BVec n) where
  inner := ultraInner
  conj_inner_symm f g := by
    have h1 := (continuous_star.continuousAt.tendsto (x := ultraInner g f)).comp (tendsto_ultraInner g f)
    have h2 := tendsto_ultraInner f g
    have heq : (fun j => star ⟪g.seq j, f.seq j⟫_ℂ) = (fun j => ⟪f.seq j, g.seq j⟫_ℂ) := by
      funext j; exact inner_conj_symm _ _
    change star (ultraInner g f) = ultraInner f g
    rw [Function.comp_def, heq] at h1
    exact tendsto_nhds_unique h1 h2
  re_inner_nonneg f := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_ultraInner f f)
    exact ge_of_tendsto' h (fun j => inner_self_nonneg (𝕜 := ℂ) (x := f.seq j))
  add_left f g h := by
    have h1 := (tendsto_ultraInner f h).add (tendsto_ultraInner g h)
    have h2 := tendsto_ultraInner (f + g) h
    have heq : (fun j => ⟪(f + g).seq j, h.seq j⟫_ℂ) =
        (fun j => ⟪f.seq j, h.seq j⟫_ℂ + ⟪g.seq j, h.seq j⟫_ℂ) := by
      funext j; exact inner_add_left _ _ _
    rw [heq] at h2
    exact tendsto_nhds_unique h2 h1
  smul_left f g r := by
    have h1 := (tendsto_ultraInner f g).const_mul ((starRingEnd ℂ) r)
    have h2 := tendsto_ultraInner (r • f) g
    have heq : (fun j => ⟪(r • f).seq j, g.seq j⟫_ℂ) =
        (fun j => (starRingEnd ℂ) r * ⟪f.seq j, g.seq j⟫_ℂ) := by
      funext j; exact inner_smul_left _ _ _
    rw [heq] at h2
    exact tendsto_nhds_unique h2 h1

private noncomputable instance instSeminormedAddCommGroup : SeminormedAddCommGroup (BVec n) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (BVec n) _ _ _ instPreInnerCore

private noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (BVec n) :=
  InnerProductSpace.ofCore instPreInnerCore

private lemma tendsto_norm_sq (f : BVec n) :
    Tendsto (fun j => ‖f.seq j‖ ^ 2) (Filter.hyperfilter ℕ) (𝓝 (‖f‖ ^ 2)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_ultraInner f f)
  have hre : (ultraInner f f).re = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [hre] at h
  have heq : (fun j => (⟪f.seq j, f.seq j⟫_ℂ).re) = (fun j => ‖f.seq j‖ ^ 2) := by
    funext j; exact inner_self_eq_norm_sq (𝕜 := ℂ) (f.seq j)
  rwa [Function.comp_def, heq] at h

private lemma norm_eq_zero_of_tendsto_zero_hyper (f : BVec n)
    (h : Tendsto (fun j => ‖f.seq j‖) (Filter.hyperfilter ℕ) (𝓝 0)) : ‖f‖ = 0 := by
  have hsq : Tendsto (fun j => ‖f.seq j‖ ^ 2) (Filter.hyperfilter ℕ) (𝓝 0) := by
    have h0 := h.pow 2
    rwa [zero_pow two_ne_zero] at h0
  have heq : ‖f‖ ^ 2 = 0 := tendsto_nhds_unique (tendsto_norm_sq f) hsq
  exact sq_eq_zero_iff.mp heq

private lemma norm_eq_zero_of_tendsto_zero (f : BVec n)
    (h : Tendsto (fun j => ‖f.seq j‖) atTop (𝓝 0)) : ‖f‖ = 0 :=
  norm_eq_zero_of_tendsto_zero_hyper f (h.mono_left hyperfilter_le_atTop)

private lemma coe_eq_of_norm_sub_eq_zero {f g : BVec n} (h : ‖f - g‖ = 0) :
    (f : UniformSpace.Completion (BVec n)) = (g : UniformSpace.Completion (BVec n)) := by
  apply sub_eq_zero.mp
  rw [← UniformSpace.Completion.coe_sub]
  apply norm_eq_zero.mp
  rw [UniformSpace.Completion.norm_coe]
  exact h

end BVec

private noncomputable def liftLinearIsometry {E₀ : Type} [SeminormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] (f : E₀ →ₗᵢ[ℂ] E₀) :
    UniformSpace.Completion E₀ →ₗᵢ[ℂ] UniformSpace.Completion E₀ where
  toFun := UniformSpace.Completion.map f
  map_add' x y := by
    refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
    · exact isClosed_eq
        ((UniformSpace.Completion.continuous_map (f := f)).comp continuous_add)
        (((UniformSpace.Completion.continuous_map (f := f)).comp continuous_fst).add
          ((UniformSpace.Completion.continuous_map (f := f)).comp continuous_snd))
    · rw [← UniformSpace.Completion.coe_add,
        UniformSpace.Completion.map_coe f.isometry.uniformContinuous,
        UniformSpace.Completion.map_coe f.isometry.uniformContinuous,
        UniformSpace.Completion.map_coe f.isometry.uniformContinuous,
        map_add, UniformSpace.Completion.coe_add]
  map_smul' c x := by
    refine UniformSpace.Completion.induction_on x ?_ fun a => ?_
    · exact isClosed_eq
        ((UniformSpace.Completion.continuous_map (f := f)).comp (continuous_const_smul c))
        ((continuous_const_smul c).comp (UniformSpace.Completion.continuous_map (f := f)))
    · rw [← UniformSpace.Completion.coe_smul,
        UniformSpace.Completion.map_coe f.isometry.uniformContinuous,
        UniformSpace.Completion.map_coe f.isometry.uniformContinuous,
        map_smul, UniformSpace.Completion.coe_smul]
      rfl
  norm_map' x := by
    change ‖UniformSpace.Completion.map f x‖ = ‖x‖
    refine UniformSpace.Completion.induction_on x ?_ fun a => ?_
    · exact isClosed_eq
        (continuous_norm.comp (UniformSpace.Completion.continuous_map (f := f)))
        continuous_norm
    · rw [UniformSpace.Completion.map_coe f.isometry.uniformContinuous,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, f.norm_map]

private lemma liftLinearIsometry_coe {E₀ : Type} [SeminormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] (f : E₀ →ₗᵢ[ℂ] E₀) (a : E₀) :
    liftLinearIsometry f (a : UniformSpace.Completion E₀) = (f a : UniformSpace.Completion E₀) :=
  UniformSpace.Completion.map_coe f.isometry.uniformContinuous a

private lemma U_one_tendsto {G : Type} [Group G] {n : ℕ → ℕ}
    {U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ}
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0)) :
    Tendsto (fun j => opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1)) atTop (𝓝 0) := by
  have h1 := hUmul 1 1
  simp only [mul_one] at h1
  refine h1.congr fun j => ?_
  rw [← opNorm_sub_eq_opDist]
  have hu : (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ *
      (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (U j 1).2
  have hEq : (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ *
      ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
        (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)) =
      1 - (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  change opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
      (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)) =
    opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1)
  rw [← opNorm_mul_unitary_conjTranspose_left (U j 1), hEq, opNorm_sub_comm]

private lemma U_inv_tendsto {G : Type} [Group G] {n : ℕ → ℕ}
    {U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ}
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0))
    (g : G) :
    Tendsto (fun j => opNorm ((U j g⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
      (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ)) atTop (𝓝 0) := by
  have h1 := hUmul g g⁻¹
  rw [mul_inv_cancel] at h1
  have h2 := U_one_tendsto hUmul
  have hsum : Tendsto (fun j => opDist (U j 1) (U j g * U j g⁻¹) +
      opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1)) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero (fun j => opNorm_nonneg _) (fun j => ?_) hsum
  have hu : (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ *
      (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (U j g).2
  have hEq : (U j g⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) - (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ =
      (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ *
        ((U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_one]
  rw [hEq, opNorm_mul_unitary_conjTranspose_left (U j g)]
  have hsplit : (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1 =
      ((U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
        (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)) +
      ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) := by abel
  rw [hsplit]
  have hle := opNorm_add_le
    ((U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
      (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ))
    ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1)
  have hcomm : opNorm ((U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
      (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)) = opDist (U j 1) (U j g * U j g⁻¹) := by
    rw [opNorm_sub_comm]
    exact opNorm_sub_eq_opDist (U j 1) (U j g * U j g⁻¹)
  linarith

private lemma U_conj_tendsto {G : Type} [Group G] {n : ℕ → ℕ}
    {U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ}
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0))
    (t g : G) :
    Tendsto (fun j => opNorm ((U j (t * g * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
      (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
        (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ)) atTop (𝓝 0) := by
  have h1 := hUmul (t * g) t⁻¹
  have h2 := hUmul t g
  have h3 := U_inv_tendsto hUmul t
  have hsum : Tendsto (fun j => opDist (U j (t * g * t⁻¹)) (U j (t * g) * U j t⁻¹) +
      (opDist (U j (t * g)) (U j t * U j g) +
        opNorm ((U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
          (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ))) atTop (𝓝 0) := by
    simpa using h1.add (h2.add h3)
  refine squeeze_zero (fun j => opNorm_nonneg _) (fun j => ?_) hsum
  have hsplit : (U j (t * g * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
      (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
        (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ =
      ((U j (t * g * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
        (U j (t * g) : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ)) +
      (((U j (t * g) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
          (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)) *
          (U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)) *
          ((U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) - (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hsplit]
  have ha := opNorm_add_le
    ((U j (t * g * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
      (U j (t * g) : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ))
    (((U j (t * g) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
        (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)) *
        (U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
      ((U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)) *
        ((U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) - (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ))
  have hb := opNorm_add_le
    (((U j (t * g) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
        (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)) *
        (U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ))
    (((U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)) *
        ((U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) - (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ))
  have ht1 : opNorm ((U j (t * g * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
      (U j (t * g) : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ)) =
      opDist (U j (t * g * t⁻¹)) (U j (t * g) * U j t⁻¹) :=
    opNorm_sub_eq_opDist (U j (t * g * t⁻¹)) (U j (t * g) * U j t⁻¹)
  have ht2 : opNorm (((U j (t * g) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
      (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)) *
      (U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ)) = opDist (U j (t * g)) (U j t * U j g) := by
    rw [opNorm_mul_unitary_right]
    exact opNorm_sub_eq_opDist (U j (t * g)) (U j t * U j g)
  have ht3 : opNorm (((U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
      (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ)) *
      ((U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) - (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ)) =
      opNorm ((U j t⁻¹ : Matrix (Fin (n j)) (Fin (n j)) ℂ) - (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ) := by
    rw [Matrix.mul_assoc (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)
      (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ),
      opNorm_mul_unitary_left (U j t), opNorm_mul_unitary_left (U j g)]
  linarith

private noncomputable def actBVecFun {G : Type} {n : ℕ → ℕ}
    (U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ) (g : G) (f : BVec n) : BVec n :=
  ⟨fun j => Matrix.toEuclideanCLM (𝕜 := ℂ) (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) (f.seq j), by
    obtain ⟨C, hC⟩ := f.bdd
    exact ⟨C, fun j => by rw [norm_toEuclideanCLM_unitary]; exact hC j⟩⟩

private noncomputable def actBVec {G : Type} {n : ℕ → ℕ}
    (U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ) (g : G) :
    BVec n →ₗᵢ[ℂ] BVec n where
  toFun := actBVecFun U g
  map_add' f₁ f₂ := BVec.ext fun j => map_add _ _ _
  map_smul' c f := BVec.ext fun j => map_smul _ _ _
  norm_map' f := by
    change ‖actBVecFun U g f‖ = ‖f‖
    have h1 := BVec.tendsto_norm_sq f
    have h2 := BVec.tendsto_norm_sq (actBVecFun U g f)
    have heq : (fun j => ‖(actBVecFun U g f).seq j‖ ^ 2) = (fun j => ‖f.seq j‖ ^ 2) := by
      funext j; exact congrArg (· ^ 2) (norm_toEuclideanCLM_unitary (U j g) (f.seq j))
    rw [heq] at h2
    have hsq := tendsto_nhds_unique h2 h1
    nlinarith [norm_nonneg f, norm_nonneg (actBVecFun U g f)]

private noncomputable def ultraRep {G : Type} [Group G] {n : ℕ → ℕ}
    (U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ)
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0)) :
    G →* UniformSpace.Completion (BVec n) ≃ₗᵢ[ℂ] UniformSpace.Completion (BVec n) := by
  let L : G → UniformSpace.Completion (BVec n) →ₗᵢ[ℂ] UniformSpace.Completion (BVec n) :=
    fun g => liftLinearIsometry (actBVec U g)
  have hL1 : ∀ v, L 1 v = v := by
    intro v
    refine UniformSpace.Completion.induction_on v
      (isClosed_eq (L 1).continuous continuous_id) fun f => ?_
    rw [liftLinearIsometry_coe]
    apply BVec.coe_eq_of_norm_sub_eq_zero
    apply BVec.norm_eq_zero_of_tendsto_zero
    obtain ⟨C, hC⟩ := f.bdd
    have h0 : Tendsto (fun j => opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * max C 0)
        atTop (𝓝 0) := by
      simpa using (U_one_tendsto hUmul).mul_const (max C 0)
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h0
    have hdiff : (actBVec U 1 f - f).seq j =
        Matrix.toEuclideanCLM (𝕜 := ℂ) ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) (f.seq j) := by
      rw [toEuclideanCLM_sub_apply, toEuclideanCLM_one_apply]; rfl
    rw [hdiff]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((hC j).trans (le_max_left _ _)) (opNorm_nonneg _))
  have hLmul : ∀ g h v, L (g * h) v = L g (L h v) := by
    intro g h v
    refine UniformSpace.Completion.induction_on v
      (isClosed_eq (L (g * h)).continuous ((L g).continuous.comp (L h).continuous)) fun f => ?_
    rw [liftLinearIsometry_coe, liftLinearIsometry_coe, liftLinearIsometry_coe]
    apply BVec.coe_eq_of_norm_sub_eq_zero
    apply BVec.norm_eq_zero_of_tendsto_zero
    obtain ⟨C, hC⟩ := f.bdd
    have h0 : Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h) * max C 0) atTop (𝓝 0) := by
      simpa using (hUmul g h).mul_const (max C 0)
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h0
    have hdiff : (actBVec U (g * h) f - actBVec U g (actBVec U h f)).seq j =
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((U j (g * h) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
            (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j h : Matrix (Fin (n j)) (Fin (n j)) ℂ))
          (f.seq j) := by
      rw [toEuclideanCLM_sub_apply, toEuclideanCLM_mul_apply]; rfl
    rw [hdiff]
    have hnorm : opNorm ((U j (g * h) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
        (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j h : Matrix (Fin (n j)) (Fin (n j)) ℂ)) =
        opDist (U j (g * h)) (U j g * U j h) :=
      opNorm_sub_eq_opDist (U j (g * h)) (U j g * U j h)
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((U j (g * h) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
            (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j h : Matrix (Fin (n j)) (Fin (n j)) ℂ))
          (f.seq j)‖
        ≤ opDist (U j (g * h)) (U j g * U j h) * ‖f.seq j‖ := by
          rw [← hnorm]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ opDist (U j (g * h)) (U j g * U j h) * max C 0 :=
          mul_le_mul_of_nonneg_left ((hC j).trans (le_max_left _ _)) (norm_nonneg _)
  exact
    { toFun := fun g =>
        { toFun := L g
          invFun := L g⁻¹
          map_add' := (L g).map_add
          map_smul' := (L g).map_smul
          left_inv := fun v => by rw [← hLmul, inv_mul_cancel, hL1]
          right_inv := fun v => by rw [← hLmul, mul_inv_cancel, hL1]
          norm_map' := (L g).norm_map }
      map_one' := by ext v; exact hL1 v
      map_mul' := fun g h => by ext v; exact hLmul g h v }

private lemma ultraRep_coe {G : Type} [Group G] {n : ℕ → ℕ}
    (U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ)
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0))
    (g : G) (f : BVec n) :
    ultraRep U hUmul g (f : UniformSpace.Completion (BVec n)) =
      (actBVec U g f : UniformSpace.Completion (BVec n)) :=
  liftLinearIsometry_coe (actBVec U g) f

/- Section 4: Finite-support group-ring evaluation and asymptotic multiplicativity -/

private noncomputable def gmul {G : Type} [Group G] (a b : G →₀ ℂ) : G →₀ ℂ :=
  a.sum fun g z => b.sum fun h w => Finsupp.single (g * h) (z * w)

private noncomputable def gpow {G : Type} [Group G] (a : G →₀ ℂ) : ℕ → (G →₀ ℂ)
  | 0 => Finsupp.single 1 1
  | k + 1 => gmul (gpow a k) a

private noncomputable def evalU {G : Type} {m : ℕ}
    (U : G → Matrix.unitaryGroup (Fin m) ℂ) (a : G →₀ ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  a.sum fun g z => z • (U g : Matrix (Fin m) (Fin m) ℂ)

private noncomputable def evalρ {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* E ≃ₗᵢ[ℂ] E) (a : G →₀ ℂ) (v : E) : E :=
  a.sum fun g z => z • ρ g v

private lemma evalU_single {G : Type} {m : ℕ} (U : G → Matrix.unitaryGroup (Fin m) ℂ)
    (g : G) (z : ℂ) :
    evalU U (Finsupp.single g z) = z • (U g : Matrix (Fin m) (Fin m) ℂ) := by
  unfold evalU
  exact Finsupp.sum_single_index (zero_smul _ _)

private lemma evalU_add {G : Type} {m : ℕ} (U : G → Matrix.unitaryGroup (Fin m) ℂ)
    (a b : G →₀ ℂ) : evalU U (a + b) = evalU U a + evalU U b := by
  unfold evalU
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private lemma evalU_sub {G : Type} {m : ℕ} (U : G → Matrix.unitaryGroup (Fin m) ℂ)
    (a b : G →₀ ℂ) : evalU U (a - b) = evalU U a - evalU U b := by
  have h := evalU_add U (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma evalU_smul {G : Type} {m : ℕ} (U : G → Matrix.unitaryGroup (Fin m) ℂ)
    (c : ℂ) (a : G →₀ ℂ) : evalU U (c • a) = c • evalU U a := by
  induction a using Finsupp.induction with
  | zero => simp [evalU]
  | single_add g z b _ _ ih =>
    rw [smul_add, evalU_add, evalU_add, smul_add, ih, Finsupp.smul_single,
      evalU_single, evalU_single, smul_smul, smul_eq_mul]

private lemma evalU_finset_sum {G ι : Type} {m : ℕ} (U : G → Matrix.unitaryGroup (Fin m) ℂ)
    (s : Finset ι) (f : ι → G →₀ ℂ) :
    evalU U (∑ i ∈ s, f i) = ∑ i ∈ s, evalU U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalU]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, evalU_add, ih]

private lemma evalU_finsupp_sum {G α : Type} {m : ℕ} (U : G → Matrix.unitaryGroup (Fin m) ℂ)
    (a : α →₀ ℂ) (f : α → ℂ → G →₀ ℂ) :
    evalU U (a.sum f) = a.sum fun x z => evalU U (f x z) :=
  evalU_finset_sum U a.support (fun x => f x (a x))

private lemma opNorm_evalU_le {G : Type} {m : ℕ} (U : G → Matrix.unitaryGroup (Fin m) ℂ)
    (a : G →₀ ℂ) : opNorm (evalU U a) ≤ a.sum fun _ z => ‖z‖ := by
  unfold evalU Finsupp.sum
  refine (opNorm_sum_le a.support _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [opNorm_smul]
  calc ‖a g‖ * opNorm (U g : Matrix (Fin m) (Fin m) ℂ)
      ≤ ‖a g‖ * 1 := mul_le_mul_of_nonneg_left (opNorm_unitary_le_one (U g)) (norm_nonneg _)
    _ = ‖a g‖ := mul_one _

private lemma evalρ_single {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* E ≃ₗᵢ[ℂ] E) (g : G) (z : ℂ) (v : E) :
    evalρ ρ (Finsupp.single g z) v = z • ρ g v := by
  unfold evalρ
  exact Finsupp.sum_single_index (zero_smul _ _)

private lemma evalρ_add {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* E ≃ₗᵢ[ℂ] E) (a b : G →₀ ℂ) (v : E) :
    evalρ ρ (a + b) v = evalρ ρ a v + evalρ ρ b v := by
  unfold evalρ
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private lemma evalρ_sub {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* E ≃ₗᵢ[ℂ] E) (a b : G →₀ ℂ) (v : E) :
    evalρ ρ (a - b) v = evalρ ρ a v - evalρ ρ b v := by
  have h := evalρ_add ρ (a - b) b v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma evalρ_smul {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* E ≃ₗᵢ[ℂ] E) (c : ℂ) (a : G →₀ ℂ) (v : E) :
    evalρ ρ (c • a) v = c • evalρ ρ a v := by
  induction a using Finsupp.induction with
  | zero => simp [evalρ]
  | single_add g z b _ _ ih =>
    rw [smul_add, evalρ_add, evalρ_add, smul_add, ih, Finsupp.smul_single,
      evalρ_single, evalρ_single, smul_smul, smul_eq_mul]

private lemma evalρ_finset_sum {G E ι : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* E ≃ₗᵢ[ℂ] E) (s : Finset ι) (f : ι → G →₀ ℂ) (v : E) :
    evalρ ρ (∑ i ∈ s, f i) v = ∑ i ∈ s, evalρ ρ (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalρ]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, evalρ_add, ih]

private lemma evalρ_finsupp_sum {G E α : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* E ≃ₗᵢ[ℂ] E) (a : α →₀ ℂ) (f : α → ℂ → G →₀ ℂ) (v : E) :
    evalρ ρ (a.sum f) v = a.sum fun x z => evalρ ρ (f x z) v :=
  evalρ_finset_sum ρ a.support (fun x => f x (a x)) v

private lemma evalρ_gmul {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* E ≃ₗᵢ[ℂ] E) (a b : G →₀ ℂ) (v : E) :
    evalρ ρ (gmul a b) v = evalρ ρ a (evalρ ρ b v) := by
  unfold gmul
  rw [evalρ_finsupp_sum]
  conv_rhs => unfold evalρ
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun g _ => ?_
  dsimp only
  rw [evalρ_finset_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [evalρ_single, map_smul, map_mul, smul_smul]
  rfl

private lemma evalρ_gpow {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* E ≃ₗᵢ[ℂ] E) (a : G →₀ ℂ) :
    ∀ (k : ℕ) (v : E), evalρ ρ (gpow a k) v = (evalρ ρ a)^[k] v
  | 0, v => by simp [gpow, evalρ_single]
  | k + 1, v => by
    rw [gpow, evalρ_gmul, evalρ_gpow ρ a k, Function.iterate_succ_apply]

private lemma evalU_gmul_sub_tendsto {G : Type} [Group G] {n : ℕ → ℕ}
    {U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ}
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0))
    (a b : G →₀ ℂ) :
    Tendsto (fun j => opNorm (evalU (U j) (gmul a b) - evalU (U j) a * evalU (U j) b))
      atTop (𝓝 0) := by
  have hsum_zero : Tendsto (fun j =>
      ∑ g ∈ a.support, ∑ h ∈ b.support, ‖a g * b h‖ * opDist (U j (g * h)) (U j g * U j h))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun j =>
        ∑ g ∈ a.support, ∑ h ∈ b.support, ‖a g * b h‖ * opDist (U j (g * h)) (U j g * U j h))
        atTop (𝓝 (∑ _g ∈ a.support, ∑ _h ∈ b.support, (0 : ℝ))) := by
      refine tendsto_finsetSum a.support fun g _ => tendsto_finsetSum b.support fun h _ => ?_
      simpa using (hUmul g h).const_mul ‖a g * b h‖
    simpa using h1
  refine squeeze_zero (fun j => opNorm_nonneg _) (fun j => ?_) hsum_zero
  have hrew : evalU (U j) (gmul a b) - evalU (U j) a * evalU (U j) b =
      ∑ g ∈ a.support, ∑ h ∈ b.support,
        (a g * b h) • ((U j (g * h) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
          (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j h : Matrix (Fin (n j)) (Fin (n j)) ℂ)) := by
    unfold gmul
    rw [evalU_finsupp_sum]
    have hlhs : (a.sum fun g z => evalU (U j) (b.sum fun h w => Finsupp.single (g * h) (z * w))) =
        ∑ g ∈ a.support, ∑ h ∈ b.support,
          (a g * b h) • (U j (g * h) : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only
      rw [evalU_finset_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      exact evalU_single (U j) (g * h) (a g * b h)
    have hrhs : evalU (U j) a * evalU (U j) b =
        ∑ g ∈ a.support, ∑ h ∈ b.support,
          (a g * b h) • ((U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
            (U j h : Matrix (Fin (n j)) (Fin (n j)) ℂ)) := by
      unfold evalU Finsupp.sum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hlhs, hrhs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_sub]
  rw [hrew]
  refine (opNorm_sum_le a.support _).trans (Finset.sum_le_sum fun g _ => ?_)
  refine (opNorm_sum_le b.support _).trans (Finset.sum_le_sum fun h _ => ?_)
  have hd : opNorm ((U j (g * h) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
      (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j h : Matrix (Fin (n j)) (Fin (n j)) ℂ)) =
      opDist (U j (g * h)) (U j g * U j h) :=
    opNorm_sub_eq_opDist (U j (g * h)) (U j g * U j h)
  rw [opNorm_smul, hd]

private lemma evalU_gpow_sub_tendsto {G : Type} [Group G] {n : ℕ → ℕ}
    {U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ}
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0))
    (a : G →₀ ℂ) :
    ∀ k : ℕ, Tendsto (fun j => opNorm (evalU (U j) (gpow a k) - (evalU (U j) a) ^ k)) atTop (𝓝 0)
  | 0 => by
    have h1 := U_one_tendsto hUmul
    refine h1.congr fun j => ?_
    simp [gpow, evalU_single]
  | k + 1 => by
    have ih := evalU_gpow_sub_tendsto hUmul a k
    have hmul := evalU_gmul_sub_tendsto hUmul (gpow a k) a
    set C : ℝ := a.sum fun _ z => ‖z‖
    have hsum : Tendsto (fun j =>
        opNorm (evalU (U j) (gmul (gpow a k) a) - evalU (U j) (gpow a k) * evalU (U j) a) +
        opNorm (evalU (U j) (gpow a k) - (evalU (U j) a) ^ k) * C) atTop (𝓝 0) := by
      simpa using hmul.add (ih.mul_const C)
    refine squeeze_zero (fun j => opNorm_nonneg _) (fun j => ?_) hsum
    have hsplit : evalU (U j) (gpow a (k + 1)) - (evalU (U j) a) ^ (k + 1) =
        (evalU (U j) (gmul (gpow a k) a) - evalU (U j) (gpow a k) * evalU (U j) a) +
        (evalU (U j) (gpow a k) - (evalU (U j) a) ^ k) * evalU (U j) a := by
      rw [gpow, pow_succ, Matrix.sub_mul]
      abel
    rw [hsplit]
    have h1 := opNorm_add_le
      (evalU (U j) (gmul (gpow a k) a) - evalU (U j) (gpow a k) * evalU (U j) a)
      ((evalU (U j) (gpow a k) - (evalU (U j) a) ^ k) * evalU (U j) a)
    have h2 : opNorm ((evalU (U j) (gpow a k) - (evalU (U j) a) ^ k) * evalU (U j) a) ≤
        opNorm (evalU (U j) (gpow a k) - (evalU (U j) a) ^ k) * C :=
      (opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_evalU_le (U j) a) (opNorm_nonneg _))
    linarith

private lemma opNorm_pow_le {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) {C : ℝ}
    (hB : opNorm B ≤ C) : ∀ r : ℕ, opNorm (B ^ r) ≤ max C 1 ^ r
  | 0 => by simpa using opNorm_one_le_one
  | r + 1 => by
    rw [pow_succ, pow_succ]
    exact (opNorm_mul_le _ _).trans
      (mul_le_mul (opNorm_pow_le B hB r) (hB.trans (le_max_left _ _)) (opNorm_nonneg _)
        (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) r))

private lemma opNorm_pow_sub_pow_tendsto {n : ℕ → ℕ}
    {A B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ j, opNorm (A j) ≤ C) (hB : ∀ j, opNorm (B j) ≤ C)
    (hdiff : Tendsto (fun j => opNorm (A j - B j)) atTop (𝓝 0)) :
    ∀ k : ℕ, Tendsto (fun j => opNorm ((A j) ^ k - (B j) ^ k)) atTop (𝓝 0)
  | 0 => by simp [opNorm_zero]
  | k + 1 => by
    have ih := opNorm_pow_sub_pow_tendsto hC hA hB hdiff k
    have hsum : Tendsto (fun j =>
        opNorm ((A j) ^ k - (B j) ^ k) * C + max C 1 ^ k * opNorm (A j - B j)) atTop (𝓝 0) := by
      simpa using (ih.mul_const C).add (hdiff.const_mul (max C 1 ^ k))
    refine squeeze_zero (fun j => opNorm_nonneg _) (fun j => ?_) hsum
    have hsplit : (A j) ^ (k + 1) - (B j) ^ (k + 1) =
        ((A j) ^ k - (B j) ^ k) * A j + (B j) ^ k * (A j - B j) := by
      rw [pow_succ, pow_succ, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hsplit]
    have h1 := opNorm_add_le (((A j) ^ k - (B j) ^ k) * A j) ((B j) ^ k * (A j - B j))
    have h2 : opNorm (((A j) ^ k - (B j) ^ k) * A j) ≤ opNorm ((A j) ^ k - (B j) ^ k) * C :=
      (opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hA j) (opNorm_nonneg _))
    have h3 : opNorm ((B j) ^ k * (A j - B j)) ≤ max C 1 ^ k * opNorm (A j - B j) :=
      (opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_pow_le (B j) (hB j) k) (opNorm_nonneg _))
    linarith

/- Section 5: Spectral gap, projection alignment, and main proof of H3 -/

private lemma avg_hermPart_diff_tendsto {G : Type} [Group G] {Γ : Subgroup G}
    (F : Finset Γ) (hFpos : 0 < F.card) (hFsym : ∀ g ∈ F, g⁻¹ ∈ F)
    {n : ℕ → ℕ} {U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ}
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0)) :
    let mΓ : G →₀ ℂ := (2 : ℂ)⁻¹ • Finsupp.single (1 : G) 1 +
      ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, Finsupp.single (g : G) 1
    let M0 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j =>
      (2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)
    Tendsto (fun j => opNorm (evalU (U j) mΓ - hermPart (M0 j))) atTop (𝓝 0) := by
  intro mΓ M0
  have hFposR : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFpos
  have hinv_sum : Tendsto (fun j =>
      (2 : ℝ)⁻¹ * opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) +
      (4 * (F.card : ℝ))⁻¹ * ∑ g ∈ F,
        opNorm ((U j (g⁻¹ : Γ) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
          (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ)) atTop (𝓝 0) := by
    have h1 := (U_one_tendsto hUmul).const_mul (2 : ℝ)⁻¹
    have h2 : Tendsto (fun j =>
        ∑ g ∈ F, opNorm ((U j (g⁻¹ : Γ) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
          (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ))
        atTop (𝓝 (∑ _g ∈ F, (0 : ℝ))) :=
      tendsto_finsetSum F fun g _ => U_inv_tendsto hUmul (g : G)
    have h2' : Tendsto (fun j => (4 * (F.card : ℝ))⁻¹ *
        ∑ g ∈ F, opNorm ((U j (g⁻¹ : Γ) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
          (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ)) atTop (𝓝 0) := by
      simpa using h2.const_mul (4 * (F.card : ℝ))⁻¹
    simpa using h1.add h2'
  refine squeeze_zero (fun j => opNorm_nonneg _) (fun j => ?_) hinv_sum
  have heval : evalU (U j) mΓ =
      (2 : ℂ)⁻¹ • (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
    simp only [mΓ, evalU_add, evalU_smul, evalU_single, evalU_finset_sum, one_smul]
  have h1 : evalU (U j) mΓ - M0 j =
      (2 : ℂ)⁻¹ • ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) := by
    rw [heval]
    simp only [M0, smul_sub]
    abel
  have hsym_sum : ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) =
      ∑ g ∈ F, (U j (g⁻¹ : Γ) : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
    refine Finset.sum_bij (fun g _ => g⁻¹) (fun g hg => hFsym g hg)
      (fun a _ b _ hab => inv_injective hab)
      (fun g hg => ⟨g⁻¹, hFsym g hg, inv_inv g⟩)
      (fun g _ => by simp)
  have h2 : M0 j - hermPart (M0 j) =
      ((4 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
        ((U j (g⁻¹ : Γ) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
          (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ) := by
    have hMH : (M0 j)ᴴ = (2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ := by
      simp only [M0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.conjTranspose_sum]
      have h2s : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
      have hFs : star ((2 * (F.card : ℂ))⁻¹) = (2 * (F.card : ℂ))⁻¹ := by simp
      rw [h2s, hFs]
    have hdiffM : M0 j - (M0 j)ᴴ = ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
        ((U j (g⁻¹ : Γ) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
          (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ) := by
      rw [hMH]
      have hstep : M0 j - ((2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
          ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ) =
          ((2 * (F.card : ℂ))⁻¹) • (∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
            ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ) := by
        simp only [M0, smul_sub]
        abel
      rw [hstep, hsym_sum, Finset.sum_sub_distrib]
    have hhalf : M0 j - hermPart (M0 j) = (2 : ℂ)⁻¹ • (M0 j - (M0 j)ᴴ) := by
      unfold hermPart
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hhalf, hdiffM, smul_smul]
    congr 1
    ring
  have hsplit : evalU (U j) mΓ - hermPart (M0 j) = (evalU (U j) mΓ - M0 j) + (M0 j - hermPart (M0 j)) := by
    abel
  rw [hsplit]
  refine (opNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [h1, opNorm_smul]
    have h2n : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [h2n]
  · rw [h2, opNorm_smul]
    have h4n : ‖(4 * (F.card : ℂ))⁻¹‖ = (4 * (F.card : ℝ))⁻¹ := by
      have : (4 * (F.card : ℂ))⁻¹ = (((4 * (F.card : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h4n]
    exact mul_le_mul_of_nonneg_left (opNorm_sum_le F _) (by positivity)

private lemma opNorm_M0_le_one {G : Type} [Group G] {Γ : Subgroup G}
    (F : Finset Γ) (hFpos : 0 < F.card) {m : ℕ}
    (U : G → Matrix.unitaryGroup (Fin m) ℂ) :
    opNorm ((2 : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) +
      ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U (g : G) : Matrix (Fin m) (Fin m) ℂ)) ≤ 1 := by
  have hFposR : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFpos
  have h1 := opNorm_add_le
    ((2 : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ))
    (((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U (g : G) : Matrix (Fin m) (Fin m) ℂ))
  have h2 : opNorm ((2 : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ)) ≤ (2 : ℝ)⁻¹ := by
    rw [opNorm_smul]
    have h2n : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [h2n]
    calc (2 : ℝ)⁻¹ * opNorm (1 : Matrix (Fin m) (Fin m) ℂ) ≤ (2 : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left opNorm_one_le_one (by norm_num)
      _ = (2 : ℝ)⁻¹ := mul_one _
  have h3 : opNorm (((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U (g : G) : Matrix (Fin m) (Fin m) ℂ)) ≤
      (2 : ℝ)⁻¹ := by
    rw [opNorm_smul]
    have h2Fn : ‖(2 * (F.card : ℂ))⁻¹‖ = (2 * (F.card : ℝ))⁻¹ := by
      have : (2 * (F.card : ℂ))⁻¹ = (((2 * (F.card : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2Fn]
    have hsum : opNorm (∑ g ∈ F, (U (g : G) : Matrix (Fin m) (Fin m) ℂ)) ≤ (F.card : ℝ) := by
      calc opNorm (∑ g ∈ F, (U (g : G) : Matrix (Fin m) (Fin m) ℂ))
          ≤ ∑ g ∈ F, opNorm (U (g : G) : Matrix (Fin m) (Fin m) ℂ) := opNorm_sum_le F _
        _ ≤ ∑ _g ∈ F, (1 : ℝ) := Finset.sum_le_sum fun g _ => opNorm_unitary_le_one _
        _ = (F.card : ℝ) := by simp
    calc (2 * (F.card : ℝ))⁻¹ * opNorm (∑ g ∈ F, (U (g : G) : Matrix (Fin m) (Fin m) ℂ))
        ≤ (2 * (F.card : ℝ))⁻¹ * (F.card : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 : ℝ)⁻¹ := by field_simp [hFposR.ne']
  linarith

private lemma M_op_ultraRep_coe {G : Type} [Group G] {Γ : Subgroup G}
    (F : Finset Γ) {n : ℕ → ℕ} (U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ)
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0))
    (f : BVec n) :
    let M0 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j =>
      (2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)
    ∃ Mf : BVec n,
      (∀ j, Mf.seq j = Matrix.toEuclideanCLM (𝕜 := ℂ) (M0 j) (f.seq j)) ∧
      M_op F ((ultraRep U hUmul).comp Γ.subtype) (f : UniformSpace.Completion (BVec n)) =
        (Mf : UniformSpace.Completion (BVec n)) := by
  intro M0
  let Mf : BVec n := (2 : ℂ)⁻¹ • f + ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, actBVec U (g : G) f
  have hMf_seq : ∀ j, Mf.seq j = Matrix.toEuclideanCLM (𝕜 := ℂ) (M0 j) (f.seq j) := by
    intro j
    have hsum_seq : ∀ (s : Finset Γ),
        (∑ g ∈ s, actBVec U (g : G) f).seq j =
          ∑ g ∈ s, Matrix.toEuclideanCLM (𝕜 := ℂ) (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) (f.seq j) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (U j (a : G) : Matrix _ _ ℂ) (f.seq j) + ·) ih
    change (2 : ℂ)⁻¹ • f.seq j + ((2 * (F.card : ℂ))⁻¹) • (∑ g ∈ F, actBVec U (g : G) f).seq j = _
    rw [hsum_seq F]
    simp only [M0, map_add, map_smul, map_one, map_sum, _root_.add_apply,
      _root_.smul_apply, one_apply_eq_self, _root_.sum_apply]
  refine ⟨Mf, hMf_seq, ?_⟩
  rw [M_op_apply]
  have hcoe_sum : ∀ (s : Finset Γ),
      ∑ g ∈ s, ((ultraRep U hUmul).comp Γ.subtype) g (f : UniformSpace.Completion (BVec n)) =
        ((∑ g ∈ s, actBVec U (g : G) f : BVec n) : UniformSpace.Completion (BVec n)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, UniformSpace.Completion.coe_add]
      congr 1
      exact ultraRep_coe U hUmul (a : G) f
  rw [hcoe_sum F, ← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_smul,
    ← UniformSpace.Completion.coe_add]

private lemma spec_gap_eventually {G : Type} [Group G] {Γ : Subgroup G}
    (F : Finset Γ) (hFpos : 0 < F.card) {κ : ℝ}
    (hKaz : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (σ : Γ →* E ≃ₗᵢ[ℂ] E),
      (∀ w : E, (∀ g : Γ, σ g w = w) → w = 0) →
      ∀ w : E, κ ^ 2 * ‖w‖ ^ 2 ≤ ∑ g ∈ F, ‖σ g w - w‖ ^ 2)
    {n : ℕ → ℕ} {U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ}
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0))
    (hM0_B_tendsto : Tendsto (fun j =>
      opNorm (((2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)) -
        hermPart ((2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
          ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ))))
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    let δ : ℝ := κ ^ 2 / (4 * (F.card : ℝ))
    let M0 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j =>
      (2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)
    ∀ᶠ j in atTop, ∀ i : Fin (n j),
      (hermPart_isHermitian (M0 j)).eigenvalues i ≤ 1 - 3 * δ / 4 ∨
      1 - ε ≤ (hermPart_isHermitian (M0 j)).eigenvalues i := by
  intro δ M0
  by_contra hnot
  have hfreq : ∃ᶠ j in atTop, ∃ i : Fin (n j),
      1 - 3 * δ / 4 < (hermPart_isHermitian (M0 j)).eigenvalues i ∧
      (hermPart_isHermitian (M0 j)).eigenvalues i < 1 - ε := by
    rw [Filter.not_eventually] at hnot
    refine hnot.mono fun j hj => ?_
    push Not at hj
    exact hj
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose idx hidx_gt hidx_lt using hφ_prop
  have hδ0 : 0 < δ := by
    have hlt : 1 - 3 * δ / 4 < 1 - ε := (hidx_gt 0).trans (hidx_lt 0)
    linarith
  let n' : ℕ → ℕ := fun k => n (φ k)
  let U' : ∀ k, G → Matrix.unitaryGroup (Fin (n' k)) ℂ := fun k g => U (φ k) g
  have hUmul' : ∀ g h, Tendsto (fun k => opDist (U' k (g * h)) (U' k g * U' k h)) atTop (𝓝 0) :=
    fun g h => (hUmul g h).comp hφ_mono.tendsto_atTop
  let wSeq : BVec n' := ⟨fun k => (hermPart_isHermitian (M0 (φ k))).eigenvectorBasis (idx k),
    ⟨1, fun k => by rw [(hermPart_isHermitian (M0 (φ k))).eigenvectorBasis.orthonormal.1 (idx k)]⟩⟩
  let lamSeq : ℕ → ℝ := fun k => (hermPart_isHermitian (M0 (φ k))).eigenvalues (idx k)
  have hlam_mem : ∀ k, lamSeq k ∈ Set.Icc (1 - 3 * δ / 4) (1 - ε) :=
    fun k => ⟨(hidx_gt k).le, (hidx_lt k).le⟩
  have hle_princ : ((Filter.hyperfilter ℕ).map lamSeq : Filter ℝ) ≤
      Filter.principal (Set.Icc (1 - 3 * δ / 4) (1 - ε)) :=
    Filter.tendsto_principal.mpr (Eventually.of_forall hlam_mem)
  obtain ⟨lam, hlam_Icc, hlam_tend⟩ :=
    (isCompact_Icc (a := 1 - 3 * δ / 4) (b := 1 - ε)).ultrafilter_le_nhds
      ((Filter.hyperfilter ℕ).map lamSeq) hle_princ
  have hlam_tend' : Tendsto lamSeq (Filter.hyperfilter ℕ) (𝓝 lam) := hlam_tend
  let H := UniformSpace.Completion (BVec n')
  let σ := (ultraRep U' hUmul').comp Γ.subtype
  let w : H := (wSeq : H)
  have hnorm_w : ‖w‖ = 1 := by
    rw [UniformSpace.Completion.norm_coe]
    have hsq1 := BVec.tendsto_norm_sq wSeq
    have hsq2 : Tendsto (fun k => ‖wSeq.seq k‖ ^ 2) (Filter.hyperfilter ℕ) (𝓝 1) := by
      have heq : (fun k => ‖wSeq.seq k‖ ^ 2) = fun _ => (1 : ℝ) := by
        funext k; simp [wSeq, (hermPart_isHermitian (M0 (φ k))).eigenvectorBasis.orthonormal.1 (idx k)]
      rw [heq]; exact tendsto_const_nhds
    have h1 : ‖wSeq‖ ^ 2 = 1 := tendsto_nhds_unique hsq1 hsq2
    nlinarith [norm_nonneg wSeq]
  obtain ⟨Mf, hMf_seq, hMf_coe⟩ := M_op_ultraRep_coe F U' hUmul' wSeq
  have heig_eq : M_op F σ w = (lam : ℂ) • w := by
    rw [hMf_coe, ← UniformSpace.Completion.coe_smul]
    apply BVec.coe_eq_of_norm_sub_eq_zero
    apply BVec.norm_eq_zero_of_tendsto_zero_hyper
    have ht1 : Tendsto (fun k => opNorm (M0 (φ k) - hermPart (M0 (φ k)))) (Filter.hyperfilter ℕ) (𝓝 0) :=
      (hM0_B_tendsto.comp hφ_mono.tendsto_atTop).mono_left hyperfilter_le_atTop
    have ht2 : Tendsto (fun k => |lamSeq k - lam|) (Filter.hyperfilter ℕ) (𝓝 0) := by
      have hsub : Tendsto (fun k => lamSeq k - lam) (Filter.hyperfilter ℕ) (𝓝 (lam - lam)) :=
        hlam_tend'.sub tendsto_const_nhds
      rw [sub_self] at hsub
      have habs := (continuous_abs.continuousAt (x := 0)).tendsto.comp hsub
      rw [abs_zero] at habs
      exact habs
    have hsum : Tendsto (fun k => opNorm (M0 (φ k) - hermPart (M0 (φ k))) + |lamSeq k - lam|)
        (Filter.hyperfilter ℕ) (𝓝 0) := by
      simpa using ht1.add ht2
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hsum
    have hseq : (Mf - (lam : ℂ) • wSeq).seq k =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (M0 (φ k) - hermPart (M0 (φ k))) (wSeq.seq k) +
          ((lamSeq k - lam : ℝ) : ℂ) • wSeq.seq k := by
      change Mf.seq k - (lam : ℂ) • wSeq.seq k = _
      rw [hMf_seq k, toEuclideanCLM_sub_apply]
      have hBw : Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart (M0 (φ k))) (wSeq.seq k) =
          (lamSeq k : ℂ) • wSeq.seq k :=
        hermitian_apply_eigenvector (hermPart_isHermitian (M0 (φ k))) (idx k)
      rw [hBw, Complex.ofReal_sub, sub_smul]
      abel
    rw [hseq]
    have hw1 : ‖wSeq.seq k‖ = 1 := (hermPart_isHermitian (M0 (φ k))).eigenvectorBasis.orthonormal.1 (idx k)
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M0 (φ k) - hermPart (M0 (φ k))) (wSeq.seq k) +
            ((lamSeq k - lam : ℝ) : ℂ) • wSeq.seq k‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M0 (φ k) - hermPart (M0 (φ k))) (wSeq.seq k)‖ +
            ‖((lamSeq k - lam : ℝ) : ℂ) • wSeq.seq k‖ := norm_add_le _ _
      _ ≤ opNorm (M0 (φ k) - hermPart (M0 (φ k))) * ‖wSeq.seq k‖ +
            ‖((lamSeq k - lam : ℝ) : ℂ)‖ * ‖wSeq.seq k‖ := by
          refine add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_
          rw [norm_smul]
      _ = opNorm (M0 (φ k) - hermPart (M0 (φ k))) + |lamSeq k - lam| := by
          rw [hw1, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hw0 := M_op_no_eigenvalue_in_gap F hFpos hKaz σ
    (by linarith [hlam_Icc.1]) (by linarith [hlam_Icc.2]) heig_eq
  rw [hw0, norm_zero] at hnorm_w
  norm_num at hnorm_w

private lemma opNorm_unitary_sub_one_mul_P_tendsto {G : Type} [Group G] {Γ : Subgroup G}
    (F : Finset Γ) (hFpos : 0 < F.card) {κ : ℝ} (hκ0 : 0 < κ)
    (hKaz : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (σ : Γ →* E ≃ₗᵢ[ℂ] E),
      (∀ w : E, (∀ g : Γ, σ g w = w) → w = 0) →
      ∀ w : E, κ ^ 2 * ‖w‖ ^ 2 ≤ ∑ g ∈ F, ‖σ g w - w‖ ^ 2)
    {n : ℕ → ℕ} {U : ∀ j, G → Matrix.unitaryGroup (Fin (n j)) ℂ}
    (hUmul : ∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0))
    (hM0_B_tendsto : Tendsto (fun j =>
      opNorm (((2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)) -
        hermPart ((2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
          ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ))))
      atTop (𝓝 0))
    (hBP_tendsto : Tendsto (fun j =>
      opNorm ((hermPart ((2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)) - 1) *
        highProj (hermPart_isHermitian ((2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
          ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)))
          (1 - κ ^ 2 / (4 * (F.card : ℝ)) / 2))) atTop (𝓝 0))
    (g : Γ) :
    let M0 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j =>
      (2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)
    let P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j =>
      highProj (hermPart_isHermitian (M0 j)) (1 - κ ^ 2 / (4 * (F.card : ℝ)) / 2)
    Tendsto (fun j => opNorm (((U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * P j))
      atTop (𝓝 0) := by
  intro M0 P
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨η, hη, hfreq_raw⟩ := hnot
  have hfreq : ∃ᶠ j in atTop, η ≤ opNorm (((U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * P j) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j, hj, hge⟩ := hfreq_raw N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (opNorm_nonneg _)] at hge
    exact ⟨j, hj, hge⟩
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hex_u : ∀ k, ∃ u : EuclideanSpace ℂ (Fin (n (φ k))), ‖u‖ ≤ 1 ∧
      η / 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (((U (φ k) (g : G) : Matrix (Fin (n (φ k))) (Fin (n (φ k))) ℂ) - 1) * P (φ k)) u‖ := by
    intro k
    by_contra hno
    push Not at hno
    have hle : opNorm (((U (φ k) (g : G) : Matrix (Fin (n (φ k))) (Fin (n (φ k))) ℂ) - 1) * P (φ k)) ≤ η / 2 := by
      unfold opNorm
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
      by_cases hx : x = 0
      · subst hx; simp
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let x1 := ((‖x‖⁻¹ : ℝ) : ℂ) • x
        have hx1 : ‖x1‖ ≤ 1 := by
          simp only [x1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
            inv_mul_cancel₀ hxn.ne', le_refl]
        have hlt := hno x1 hx1
        rw [map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hxn.le)] at hlt
        have hmul := mul_le_mul_of_nonneg_left hlt.le hxn.le
        rw [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul, mul_comm] at hmul
        exact hmul
    linarith [hφ_prop k]
  choose u hu1 hu_lb using hex_u
  let n' : ℕ → ℕ := fun k => n (φ k)
  let U' : ∀ k, G → Matrix.unitaryGroup (Fin (n' k)) ℂ := fun k h => U (φ k) h
  have hUmul' : ∀ a b, Tendsto (fun k => opDist (U' k (a * b)) (U' k a * U' k b)) atTop (𝓝 0) :=
    fun a b => (hUmul a b).comp hφ_mono.tendsto_atTop
  have hw_bd : ∀ k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P (φ k)) (u k)‖ ≤ 1 := fun k => by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P (φ k)) (u k)‖
        ≤ opNorm (P (φ k)) * ‖u k‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * 1 := mul_le_mul (opNorm_highProj_le_one _ _) (hu1 k) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let wSeq : BVec n' := ⟨fun k => Matrix.toEuclideanCLM (𝕜 := ℂ) (P (φ k)) (u k), ⟨1, hw_bd⟩⟩
  let H := UniformSpace.Completion (BVec n')
  let σ := (ultraRep U' hUmul').comp Γ.subtype
  let w : H := (wSeq : H)
  obtain ⟨Mf, hMf_seq, hMf_coe⟩ := M_op_ultraRep_coe F U' hUmul' wSeq
  have hMw : M_op F σ w = w := by
    rw [hMf_coe]
    apply BVec.coe_eq_of_norm_sub_eq_zero
    apply BVec.norm_eq_zero_of_tendsto_zero
    have hsum : Tendsto (fun k =>
        opNorm (M0 (φ k) - hermPart (M0 (φ k))) + opNorm ((hermPart (M0 (φ k)) - 1) * P (φ k)))
        atTop (𝓝 0) := by
      have h1 := (hM0_B_tendsto.comp hφ_mono.tendsto_atTop).add (hBP_tendsto.comp hφ_mono.tendsto_atTop)
      rw [add_zero] at h1
      exact h1
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hsum
    have hseq : (Mf - wSeq).seq k =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (M0 (φ k) - hermPart (M0 (φ k))) (wSeq.seq k) +
          Matrix.toEuclideanCLM (𝕜 := ℂ) ((hermPart (M0 (φ k)) - 1) * P (φ k)) (u k) := by
      change Mf.seq k - wSeq.seq k = _
      rw [hMf_seq k, toEuclideanCLM_mul_apply (hermPart (M0 (φ k)) - 1) (P (φ k)),
        toEuclideanCLM_sub_apply, toEuclideanCLM_sub_apply, toEuclideanCLM_one_apply]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (M0 (φ k)) (wSeq.seq k) - wSeq.seq k =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M0 (φ k)) (wSeq.seq k) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart (M0 (φ k))) (wSeq.seq k)) +
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (hermPart (M0 (φ k))) (wSeq.seq k) - wSeq.seq k)
      abel
    rw [hseq]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M0 (φ k) - hermPart (M0 (φ k))) (wSeq.seq k) +
            Matrix.toEuclideanCLM (𝕜 := ℂ) ((hermPart (M0 (φ k)) - 1) * P (φ k)) (u k)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M0 (φ k) - hermPart (M0 (φ k))) (wSeq.seq k)‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((hermPart (M0 (φ k)) - 1) * P (φ k)) (u k)‖ := norm_add_le _ _
      _ ≤ opNorm (M0 (φ k) - hermPart (M0 (φ k))) * ‖wSeq.seq k‖ +
            opNorm ((hermPart (M0 (φ k)) - 1) * P (φ k)) * ‖u k‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ opNorm (M0 (φ k) - hermPart (M0 (φ k))) * 1 +
            opNorm ((hermPart (M0 (φ k)) - 1) * P (φ k)) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hw_bd k) (opNorm_nonneg _))
            (mul_le_mul_of_nonneg_left (hu1 k) (opNorm_nonneg _))
      _ = opNorm (M0 (φ k) - hermPart (M0 (φ k))) +
            opNorm ((hermPart (M0 (φ k)) - 1) * P (φ k)) := by ring
  have hgw : σ g w = w := M_op_fixed_implies_invariant F hFpos hκ0 hKaz σ hMw g
  have hnorm0 : ‖actBVec U' (g : G) wSeq - wSeq‖ = 0 := by
    rw [← UniformSpace.Completion.norm_coe, UniformSpace.Completion.coe_sub,
      ← ultraRep_coe U' hUmul' (g : G) wSeq]
    change ‖σ g w - w‖ = 0
    rw [hgw, sub_self, norm_zero]
  have ht0 := BVec.tendsto_norm_sq (actBVec U' (g : G) wSeq - wSeq)
  rw [hnorm0, zero_pow two_ne_zero] at ht0
  have hlb : ∀ k, (η / 2) ^ 2 ≤ ‖(actBVec U' (g : G) wSeq - wSeq).seq k‖ ^ 2 := by
    intro k
    have hseq : (actBVec U' (g : G) wSeq - wSeq).seq k =
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          (((U (φ k) (g : G) : Matrix (Fin (n (φ k))) (Fin (n (φ k))) ℂ) - 1) * P (φ k)) (u k) := by
      rw [toEuclideanCLM_mul_apply ((U (φ k) (g : G) : Matrix (Fin (n (φ k))) (Fin (n (φ k))) ℂ) - 1) (P (φ k)),
        toEuclideanCLM_sub_apply, toEuclideanCLM_one_apply]
      rfl
    rw [hseq]
    exact pow_le_pow_left₀ (by linarith) (hu_lb k) 2
  have hge0 : (η / 2) ^ 2 ≤ 0 := ge_of_tendsto' ht0 hlb
  nlinarith

private lemma opNorm_avg_unitary_le_one {G ι : Type} {m : ℕ} (F : Finset ι) (hFpos : 0 < F.card)
    (U : G → Matrix.unitaryGroup (Fin m) ℂ) (g0 : G) (f : ι → G) :
    opNorm ((2 : ℂ)⁻¹ • (U g0 : Matrix (Fin m) (Fin m) ℂ) +
      ((2 * (F.card : ℂ))⁻¹) • ∑ i ∈ F, (U (f i) : Matrix (Fin m) (Fin m) ℂ)) ≤ 1 := by
  have hFposR : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFpos
  have h1 := opNorm_add_le
    ((2 : ℂ)⁻¹ • (U g0 : Matrix (Fin m) (Fin m) ℂ))
    (((2 * (F.card : ℂ))⁻¹) • ∑ i ∈ F, (U (f i) : Matrix (Fin m) (Fin m) ℂ))
  have h2 : opNorm ((2 : ℂ)⁻¹ • (U g0 : Matrix (Fin m) (Fin m) ℂ)) ≤ (2 : ℝ)⁻¹ := by
    rw [opNorm_smul]
    have h2n : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [h2n]
    calc (2 : ℝ)⁻¹ * opNorm (U g0 : Matrix (Fin m) (Fin m) ℂ) ≤ (2 : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (opNorm_unitary_le_one (U g0)) (by norm_num)
      _ = (2 : ℝ)⁻¹ := mul_one _
  have h3 : opNorm (((2 * (F.card : ℂ))⁻¹) • ∑ i ∈ F, (U (f i) : Matrix (Fin m) (Fin m) ℂ)) ≤
      (2 : ℝ)⁻¹ := by
    rw [opNorm_smul]
    have h2Fn : ‖(2 * (F.card : ℂ))⁻¹‖ = (2 * (F.card : ℝ))⁻¹ := by
      have : (2 * (F.card : ℂ))⁻¹ = (((2 * (F.card : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2Fn]
    have hsum : opNorm (∑ i ∈ F, (U (f i) : Matrix (Fin m) (Fin m) ℂ)) ≤ (F.card : ℝ) := by
      calc opNorm (∑ i ∈ F, (U (f i) : Matrix (Fin m) (Fin m) ℂ))
          ≤ ∑ i ∈ F, opNorm (U (f i) : Matrix (Fin m) (Fin m) ℂ) := opNorm_sum_le F _
        _ ≤ ∑ _i ∈ F, (1 : ℝ) := Finset.sum_le_sum fun i _ => opNorm_unitary_le_one (U (f i))
        _ = (F.card : ℝ) := by simp
    calc (2 * (F.card : ℝ))⁻¹ * opNorm (∑ i ∈ F, (U (f i) : Matrix (Fin m) (Fin m) ℂ))
        ≤ (2 * (F.card : ℝ))⁻¹ * (F.card : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 : ℝ)⁻¹ := by field_simp [hFposR.ne']
  linarith

private theorem kazhdan_proj_proof :
    WitnessAndTransport.H3 := by
  classical
  intro G _ _ Γ hFH t hconj E _ _ _ ρ ⟨n, U, hUmul, hdom⟩ v hv
  obtain ⟨F, κ, hF1, hFsym, hκ0, hκ1, hKaz⟩ := exists_kazhdan_pair_of_FH hFH
  have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨1, hF1⟩
  have hFposR : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFpos
  set δ : ℝ := κ ^ 2 / (4 * (F.card : ℝ))
  have hδ0 : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 4 := by
    have hκsq : κ ^ 2 ≤ 1 := by nlinarith
    have hFge1 : (1 : ℝ) ≤ (F.card : ℝ) := Nat.one_le_cast.mpr hFpos
    rw [show δ = κ ^ 2 / (4 * (F.card : ℝ)) from rfl, div_le_iff₀ (by positivity)]
    nlinarith
  let mΓ : G →₀ ℂ := (2 : ℂ)⁻¹ • Finsupp.single (1 : G) 1 +
    ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, Finsupp.single (g : G) 1
  let mConj : G →₀ ℂ := (2 : ℂ)⁻¹ • Finsupp.single (1 : G) 1 +
    ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, Finsupp.single (t * (g : G) * t⁻¹) 1
  let M0 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j =>
    (2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
      ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)
  let B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j => hermPart (M0 j)
  let hB : ∀ j, (B j).IsHermitian := fun j => hermPart_isHermitian (M0 j)
  let P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j => highProj (hB j) (1 - δ / 2)
  let Cmat : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j =>
    (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * B j * (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ
  let Q : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j =>
    (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * P j * (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ
  have hB_eig_Icc : ∀ j (i : Fin (n j)),
      0 ≤ (hB j).eigenvalues i ∧ (hB j).eigenvalues i ≤ 1 := by
    intro j i
    let A : Matrix (Fin (n j)) (Fin (n j)) ℂ :=
      ((F.card : ℂ)⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)
    have hA1 : opNorm A ≤ 1 := by
      simp only [A, opNorm_smul]
      have hFn : ‖(F.card : ℂ)⁻¹‖ = (F.card : ℝ)⁻¹ := by
        have : (F.card : ℂ)⁻¹ = (((F.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hFn]
      have hsum : opNorm (∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ)) ≤ (F.card : ℝ) := by
        calc opNorm (∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ))
            ≤ ∑ g ∈ F, opNorm (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) := opNorm_sum_le F _
          _ ≤ ∑ _g ∈ F, (1 : ℝ) := Finset.sum_le_sum fun g _ => opNorm_unitary_le_one _
          _ = (F.card : ℝ) := by simp
      calc (F.card : ℝ)⁻¹ * opNorm (∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ))
          ≤ (F.card : ℝ)⁻¹ * (F.card : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := inv_mul_cancel₀ hFposR.ne'
    have hM0_eq : M0 j = (2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) + (2 : ℂ)⁻¹ • A := by
      simp only [M0, A, smul_smul]
      congr 2; ring
    have heig := eigenvalue_mem_Icc_of_hermPart A hA1 i
    simpa only [B, hB, hM0_eq] using heig
  have hMΓ_B_tendsto : Tendsto (fun j => opNorm (evalU (U j) mΓ - B j)) atTop (𝓝 0) :=
    avg_hermPart_diff_tendsto F hFpos hFsym hUmul
  have hM0_B_tendsto : Tendsto (fun j => opNorm (M0 j - B j)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun j => opNorm (evalU (U j) mΓ - B j) +
        (2 : ℝ)⁻¹ * opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1)) atTop (𝓝 0) := by
      simpa using hMΓ_B_tendsto.add ((U_one_tendsto hUmul).const_mul (2 : ℝ)⁻¹)
    refine squeeze_zero (fun j => opNorm_nonneg _) (fun j => ?_) hsum
    have heval : evalU (U j) mΓ - M0 j =
        (2 : ℂ)⁻¹ • ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) := by
      simp only [mΓ, M0, evalU_add, evalU_smul, evalU_single, evalU_finset_sum, one_smul, smul_sub]
      abel
    have hsplit : M0 j - B j = (evalU (U j) mΓ - B j) - (evalU (U j) mΓ - M0 j) := by abel
    rw [hsplit]
    have hle := opNorm_sub_le (evalU (U j) mΓ - B j) (evalU (U j) mΓ - M0 j)
    have hrhs : opNorm (evalU (U j) mΓ - M0 j) =
        (2 : ℝ)⁻¹ * opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) := by
      rw [heval, opNorm_smul]
      have h2n : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
      rw [h2n]
    linarith
  have hspec_gap : ∀ ε > 0, ∀ᶠ j in atTop, ∀ i : Fin (n j),
      (hB j).eigenvalues i ≤ 1 - 3 * δ / 4 ∨ 1 - ε ≤ (hB j).eigenvalues i :=
    fun _ hε => spec_gap_eventually F hFpos hKaz hUmul hM0_B_tendsto hε
  have hBP_tendsto : Tendsto (fun j => opNorm ((B j - 1) * P j)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (δ / 4)
    have hε'0 : 0 < ε' := lt_min (half_pos hε) (by linarith)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hspec_gap ε' hε'0)
    refine ⟨N, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (opNorm_nonneg _)]
    have hle : opNorm ((B j - 1) * P j) ≤ ε' := by
      refine opNorm_sub_one_mul_highProj_le (hB j) (1 - δ / 2) ε' hε'0.le fun i hi => ?_
      have hcase := hN j hj i
      have hge : 1 - ε' ≤ (hB j).eigenvalues i := by
        rcases hcase with hlo | hhi
        · linarith
        · exact hhi
      have hle1 : (hB j).eigenvalues i ≤ 1 := (hB_eig_Icc j i).2
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hε'lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    exact hle.trans_lt hε'lt
  have hUP_tendsto : ∀ g : Γ,
      Tendsto (fun j => opNorm (((U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * P j))
        atTop (𝓝 0) :=
    fun g => opNorm_unitary_sub_one_mul_P_tendsto F hFpos hκ0 hKaz hUmul hM0_B_tendsto hBP_tendsto g
  have hmConj_C_tendsto : Tendsto (fun j => opNorm (evalU (U j) mConj - Cmat j)) atTop (𝓝 0) := by
    have hconj_sum : Tendsto (fun j =>
        (2 : ℝ)⁻¹ * opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) +
        (2 * (F.card : ℝ))⁻¹ * ∑ g ∈ F,
          opNorm ((U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
            (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
              (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ) +
        opNorm (M0 j - B j)) atTop (𝓝 0) := by
      have h1 := (U_one_tendsto hUmul).const_mul (2 : ℝ)⁻¹
      have h2 : Tendsto (fun j =>
          ∑ g ∈ F, opNorm ((U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
            (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
              (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ))
          atTop (𝓝 (∑ _g ∈ F, (0 : ℝ))) :=
        tendsto_finsetSum F fun g _ => U_conj_tendsto hUmul t (g : G)
      have h2' : Tendsto (fun j => (2 * (F.card : ℝ))⁻¹ *
          ∑ g ∈ F, opNorm ((U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
            (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
              (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ)) atTop (𝓝 0) := by
        simpa using h2.const_mul (2 * (F.card : ℝ))⁻¹
      simpa using (h1.add h2').add hM0_B_tendsto
    refine squeeze_zero (fun j => opNorm_nonneg _) (fun j => ?_) hconj_sum
    have hu : (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
        (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (U j t).2
    let C0 : Matrix (Fin (n j)) (Fin (n j)) ℂ :=
      (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * M0 j * (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ
    have hC0_eq : C0 = (2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
          (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
            (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ := by
      simp only [C0, M0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hu, Finset.mul_sum, Finset.sum_mul]
    have heval : evalU (U j) mConj =
        (2 : ℂ)⁻¹ • (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
          ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
            (U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
      simp only [mConj, evalU_add, evalU_smul, evalU_single, evalU_finset_sum, one_smul]
    have hsplit : evalU (U j) mConj - Cmat j = (evalU (U j) mConj - C0) + (C0 - Cmat j) := by abel
    rw [hsplit]
    have h1 : evalU (U j) mConj - C0 =
        (2 : ℂ)⁻¹ • ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) +
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
          ((U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
            (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
              (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ) := by
      rw [heval, hC0_eq, Finset.sum_sub_distrib, smul_sub, smul_sub]
      abel
    have h2 : opNorm (C0 - Cmat j) = opNorm (M0 j - B j) := by
      have heq : C0 - Cmat j = (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (M0 j - B j) *
          (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ := by
        simp only [C0, Cmat, Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]
      exact opNorm_conj_unitary (U j t) (M0 j - B j)
    refine (opNorm_add_le _ _).trans (add_le_add ?_ h2.le)
    rw [h1]
    refine (opNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [opNorm_smul]
      have h2n : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
      rw [h2n]
    · rw [opNorm_smul]
      have h2Fn : ‖(2 * (F.card : ℂ))⁻¹‖ = (2 * (F.card : ℝ))⁻¹ := by
        have : (2 * (F.card : ℂ))⁻¹ = (((2 * (F.card : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h2Fn]
      exact mul_le_mul_of_nonneg_left (opNorm_sum_le F _) (by positivity)
  have h1CP_tendsto : Tendsto (fun j => opNorm ((1 - Cmat j) * P j)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun j =>
        (2 : ℝ)⁻¹ * opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) +
        (2 * (F.card : ℝ))⁻¹ * ∑ g ∈ F,
          opNorm (((U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * P j) +
        opNorm (evalU (U j) mConj - Cmat j)) atTop (𝓝 0) := by
      have h1 := (U_one_tendsto hUmul).const_mul (2 : ℝ)⁻¹
      have h2 : Tendsto (fun j =>
          ∑ g ∈ F, opNorm (((U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * P j))
          atTop (𝓝 (∑ _g ∈ F, (0 : ℝ))) :=
        tendsto_finsetSum F fun g _ => hUP_tendsto ⟨t * (g : G) * t⁻¹, hconj (g : G) g.2⟩
      have h2' : Tendsto (fun j => (2 * (F.card : ℝ))⁻¹ *
          ∑ g ∈ F, opNorm (((U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * P j))
          atTop (𝓝 0) := by
        simpa using h2.const_mul (2 * (F.card : ℝ))⁻¹
      simpa using (h1.add h2').add hmConj_C_tendsto
    refine squeeze_zero (fun j => opNorm_nonneg _) (fun j => ?_) hsum
    have hsplit : (1 - Cmat j) * P j =
        (1 - evalU (U j) mConj) * P j + (evalU (U j) mConj - Cmat j) * P j := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul]
      abel
    have h1mConj : 1 - evalU (U j) mConj =
        -((2 : ℂ)⁻¹ • ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1)) -
        ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
          ((U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) := by
      have heval : evalU (U j) mConj =
          (2 : ℂ)⁻¹ • (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
            ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
              (U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
        simp only [mConj, evalU_add, evalU_smul, evalU_single, evalU_finset_sum, one_smul]
      have hsum1 : ∑ _g ∈ F, (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) =
          (F.card : ℂ) • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
        rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
      have hcomb : (2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
          ((2 * (F.card : ℂ))⁻¹) • ((F.card : ℂ) • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)) =
          (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
        rw [smul_smul, ← add_smul]
        have hFne : (F.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hFpos.ne'
        have hc : (2 : ℂ)⁻¹ + (2 * (F.card : ℂ))⁻¹ * (F.card : ℂ) = 1 := by
          field_simp [hFne]; ring
        rw [hc, one_smul]
      rw [heval, Finset.sum_sub_distrib, hsum1, smul_sub, smul_sub]
      calc (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
            ((2 : ℂ)⁻¹ • (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
              ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
                (U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ))
          = ((2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
              ((2 * (F.card : ℂ))⁻¹) • ((F.card : ℂ) • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ))) -
            ((2 : ℂ)⁻¹ • (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
              ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
                (U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ)) := by rw [hcomb]
        _ = -((2 : ℂ)⁻¹ • (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
              (2 : ℂ)⁻¹ • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)) -
            (((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
                (U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) -
              ((2 * (F.card : ℂ))⁻¹) • ((F.card : ℂ) • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ))) := by abel
    rw [hsplit]
    refine (opNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [h1mConj, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, Finset.sum_mul]
      refine (opNorm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [opNorm_neg, opNorm_smul]
        have h2n : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
        rw [h2n]
        have hmulP : opNorm (((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * P j) ≤
            opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) := by
          calc opNorm (((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * P j)
              ≤ opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * opNorm (P j) :=
                opNorm_mul_le _ _
            _ ≤ opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) * 1 :=
                mul_le_mul_of_nonneg_left (opNorm_highProj_le_one _ _) (opNorm_nonneg _)
            _ = opNorm ((U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) - 1) := mul_one _
        exact mul_le_mul_of_nonneg_left hmulP (by norm_num)
      · rw [opNorm_smul]
        have h2Fn : ‖(2 * (F.card : ℂ))⁻¹‖ = (2 * (F.card : ℝ))⁻¹ := by
          have : (2 * (F.card : ℂ))⁻¹ = (((2 * (F.card : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [h2Fn]
        exact mul_le_mul_of_nonneg_left (opNorm_sum_le F _) (by positivity)
    · calc opNorm ((evalU (U j) mConj - Cmat j) * P j)
          ≤ opNorm (evalU (U j) mConj - Cmat j) * opNorm (P j) := opNorm_mul_le _ _
        _ ≤ opNorm (evalU (U j) mConj - Cmat j) * 1 :=
            mul_le_mul_of_nonneg_left (opNorm_highProj_le_one _ _) (opNorm_nonneg _)
        _ = opNorm (evalU (U j) mConj - Cmat j) := mul_one _
  have h1QP_tendsto : Tendsto (fun j => opNorm ((1 - Q j) * P j)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j => (1 - (1 - δ / 2))⁻¹ * opNorm ((1 - Cmat j) * P j)) atTop (𝓝 0) := by
      simpa using h1CP_tendsto.const_mul (1 - (1 - δ / 2))⁻¹
    refine squeeze_zero (fun j => opNorm_nonneg _) (fun j => ?_) h0
    have hu : (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
        (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (U j t).2
    set Ut : Matrix (Fin (n j)) (Fin (n j)) ℂ := (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)
    have h1Q : (1 - Q j) * P j = Ut * ((1 - P j) * (Utᴴ * P j)) := by
      have h1 : (1 - Q j) * P j = P j - Ut * (P j * (Utᴴ * P j)) := by
        simp only [Q, Ut, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      have h2 : Ut * ((1 - P j) * (Utᴴ * P j)) = P j - Ut * (P j * (Utᴴ * P j)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
        rw [← Matrix.mul_assoc Ut Utᴴ, hu, Matrix.one_mul]
      rw [h1, h2]
    have h1C : (1 - Cmat j) * P j = Ut * ((1 - B j) * (Utᴴ * P j)) := by
      have h1 : (1 - Cmat j) * P j = P j - Ut * (B j * (Utᴴ * P j)) := by
        simp only [Cmat, Ut, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      have h2 : Ut * ((1 - B j) * (Utᴴ * P j)) = P j - Ut * (B j * (Utᴴ * P j)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
        rw [← Matrix.mul_assoc Ut Utᴴ, hu, Matrix.one_mul]
      rw [h1, h2]
    rw [h1Q, opNorm_mul_unitary_left (U j t), h1C, opNorm_mul_unitary_left (U j t)]
    exact opNorm_one_sub_highProj_mul_le (hB j) (1 - δ / 2) (by linarith) _
  have hPQ_tendsto : Tendsto (fun j => opNorm (P j - Q j)) atTop (𝓝 0) := by
    have hlt1 : ∀ᶠ j in atTop, opNorm ((1 - Q j) * P j) < 1 :=
      h1QP_tendsto.eventually (Iio_mem_nhds zero_lt_one)
    have hcont : Tendsto (fun x : ℝ => x + x / (1 - x)) (𝓝 0) (𝓝 0) := by
      have hsub : ContinuousAt (fun x : ℝ => x + x / (1 - x)) 0 := by
        refine continuousAt_id.add (continuousAt_id.div (continuousAt_const.sub continuousAt_id) ?_)
        norm_num
      simpa using hsub.tendsto
    have hrhs : Tendsto (fun j => opNorm ((1 - Q j) * P j) +
        opNorm ((1 - Q j) * P j) / (1 - opNorm ((1 - Q j) * P j))) atTop (𝓝 0) :=
      hcont.comp h1QP_tendsto
    refine squeeze_zero' (Eventually.of_forall fun j => opNorm_nonneg _) ?_ hrhs
    filter_upwards [hlt1] with j hlt
    exact opNorm_proj_sub_conj_le (P j) (highProj_isHermitian _ _) (highProj_mul_self _ _)
      (opNorm_highProj_le_one _ _) (opNorm_one_sub_highProj_le_one _ _) (U j t) hlt
  have hB1 : ∀ j, opNorm (B j) ≤ 1 := fun j =>
    (opNorm_hermPart_le (M0 j)).trans (opNorm_M0_le_one F hFpos (U j))
  have hC1 : ∀ j, opNorm (Cmat j) ≤ 1 := fun j => by
    rw [show opNorm (Cmat j) = opNorm (B j) from opNorm_conj_unitary (U j t) (B j)]
    exact hB1 j
  have hmΓ1 : ∀ j, opNorm (evalU (U j) mΓ) ≤ 1 := fun j => by
    have heval : evalU (U j) mΓ =
        (2 : ℂ)⁻¹ • (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
          ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, (U j (g : G) : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
      simp only [mΓ, evalU_add, evalU_smul, evalU_single, evalU_finset_sum, one_smul]
    rw [heval]
    exact opNorm_avg_unitary_le_one F hFpos (U j) 1 (fun g : Γ => (g : G))
  have hmConj1 : ∀ j, opNorm (evalU (U j) mConj) ≤ 1 := fun j => by
    have heval : evalU (U j) mConj =
        (2 : ℂ)⁻¹ • (U j 1 : Matrix (Fin (n j)) (Fin (n j)) ℂ) +
          ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F,
            (U j (t * (g : G) * t⁻¹) : Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
      simp only [mConj, evalU_add, evalU_smul, evalU_single, evalU_finset_sum, one_smul]
    rw [heval]
    exact opNorm_avg_unitary_le_one F hFpos (U j) 1 (fun g : Γ => t * (g : G) * t⁻¹)
  have heval_mΓ : ∀ w : E, evalρ ρ mΓ w = M_op F (ρ.comp Γ.subtype) w := by
    intro w
    simp only [mΓ, evalρ_add, evalρ_smul, evalρ_single, evalρ_finset_sum, one_smul, map_one,
      M_op_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
    rfl
  have heval_mConj_v : evalρ ρ mConj v = v := by
    simp only [mConj, evalρ_add, evalρ_smul, evalρ_single, evalρ_finset_sum, one_smul, map_one]
    change (2 : ℂ)⁻¹ • v + ((2 * (F.card : ℂ))⁻¹) • ∑ g ∈ F, ρ (t * (g : G) * t⁻¹) v = v
    have hsum : ∑ g ∈ F, ρ (t * (g : G) * t⁻¹) v = (F.card : ℂ) • v := by
      calc ∑ g ∈ F, ρ (t * (g : G) * t⁻¹) v = ∑ _g ∈ F, v := Finset.sum_congr rfl fun g _ => hv (g : G) g.2
        _ = F.card • v := Finset.sum_const _
        _ = (F.card : ℂ) • v := by rw [Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, ← add_smul]
    have hFne : (F.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hFpos.ne'
    have hc : (2 : ℂ)⁻¹ + (2 * (F.card : ℂ))⁻¹ * (F.card : ℂ) = 1 := by field_simp [hFne]; ring
    rw [hc, one_smul]
  have heval_mConj_pow_v : ∀ k : ℕ, evalρ ρ (gpow mConj k) v = v := by
    intro k
    rw [evalρ_gpow]
    induction k with
    | zero => rfl
    | succ r ihr => rw [Function.iterate_succ_apply', ihr, heval_mConj_v]
  have hiter_bd : ∀ k : ℕ, ‖(M_op F (ρ.comp Γ.subtype))^[k] v - v‖ ≤
      2 * (1 - 3 * δ / 4) ^ k * ‖v‖ := by
    intro k
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hpos_r : 0 < (1 - 3 * δ / 4) ^ k := pow_pos (by linarith) k
    have hcont_eps : Tendsto (fun x : ℝ => 1 - (1 - x) ^ k) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => 1 - (1 - x) ^ k) :=
        continuous_const.sub ((continuous_const.sub continuous_id).pow k)
      simpa using hc.continuousAt (x := 0) |>.tendsto
    have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), 1 - (1 - x) ^ k < (1 - 3 * δ / 4) ^ k :=
      hcont_eps.eventually (Iio_mem_nhds hpos_r)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨r₀, hr₀, hr₀_prop⟩ := hnhds
    let ε : ℝ := min (r₀ / 2) (δ / 4)
    have hε0 : 0 < ε := lt_min (half_pos hr₀) (by linarith)
    have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by linarith)
    have hε_lt : 1 - (1 - ε) ^ k < (1 - 3 * δ / 4) ^ k := by
      apply hr₀_prop
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hBP_pow_ev : ∀ᶠ j in atTop, opNorm (B j ^ k - P j) ≤ (1 - 3 * δ / 4) ^ k := by
      filter_upwards [hspec_gap ε hε0] with j hj
      have hle := opNorm_pow_sub_highProj_le (hB j) (1 - δ / 2) k (1 - 3 * δ / 4) ε
        (by linarith) hε1 fun i => by
          rcases hj i with hlo | hhi
          · left; exact ⟨(hB_eig_Icc j i).1, hlo, by linarith⟩
          · right
            have hge_θ : 1 - δ / 2 ≤ (hB j).eigenvalues i := by
              have hε_le : ε ≤ δ / 4 := min_le_right _ _
              linarith
            exact ⟨hge_θ, hhi, (hB_eig_Icc j i).2⟩
      exact hle.trans (max_le le_rfl hε_lt.le)
    have ht1 := evalU_gpow_sub_tendsto hUmul mΓ k
    have ht2 := opNorm_pow_sub_pow_tendsto zero_le_one hmΓ1 hB1 hMΓ_B_tendsto k
    have ht4 := hPQ_tendsto
    have ht6 := opNorm_pow_sub_pow_tendsto zero_le_one hC1 hmConj1
      (hmConj_C_tendsto.congr fun j => opNorm_sub_comm _ _) k
    have ht7 := (evalU_gpow_sub_tendsto hUmul mConj k).congr fun j => opNorm_sub_comm _ _
    have hzero5 : Tendsto (fun j =>
        opNorm (evalU (U j) (gpow mΓ k) - evalU (U j) mΓ ^ k) +
        opNorm (evalU (U j) mΓ ^ k - B j ^ k) +
        opNorm (P j - Q j) +
        opNorm (Cmat j ^ k - evalU (U j) mConj ^ k) +
        opNorm (evalU (U j) mConj ^ k - evalU (U j) (gpow mConj k))) atTop (𝓝 0) := by
      simpa using (((ht1.add ht2).add ht4).add ht6).add ht7
    let η' : ℝ := if ‖v‖ = 0 then 1 else η / ‖v‖
    have hη' : 0 < η' := by
      by_cases hv0 : ‖v‖ = 0
      · simp [η', hv0]
      · simp only [η', hv0, ↓reduceIte]
        exact div_pos hη (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0))
    have hzero5_ev : ∀ᶠ j in atTop,
        opNorm (evalU (U j) (gpow mΓ k) - evalU (U j) mΓ ^ k) +
        opNorm (evalU (U j) mΓ ^ k - B j ^ k) +
        opNorm (P j - Q j) +
        opNorm (Cmat j ^ k - evalU (U j) mConj ^ k) +
        opNorm (evalU (U j) mConj ^ k - evalU (U j) (gpow mConj k)) ≤ η' :=
      (hzero5.eventually (Iio_mem_nhds hη')).mono fun _ h => h.le
    let a : G →₀ ℂ := gpow mΓ k - gpow mConj k
    have ha_ev : ∀ᶠ j in atTop,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (∑ g ∈ a.support, a g • (U j g : Matrix (Fin (n j)) (Fin (n j)) ℂ))‖ ≤
        2 * (1 - 3 * δ / 4) ^ k + η' := by
      filter_upwards [hBP_pow_ev, hzero5_ev] with j hBPj h5j
      change opNorm (evalU (U j) a) ≤ 2 * (1 - 3 * δ / 4) ^ k + η'
      rw [show evalU (U j) a = evalU (U j) (gpow mΓ k) - evalU (U j) (gpow mConj k) from
        evalU_sub (U j) (gpow mΓ k) (gpow mConj k)]
      have hsplit : evalU (U j) (gpow mΓ k) - evalU (U j) (gpow mConj k) =
          (evalU (U j) (gpow mΓ k) - evalU (U j) mΓ ^ k) +
          (evalU (U j) mΓ ^ k - B j ^ k) +
          (B j ^ k - P j) +
          (P j - Q j) +
          (Q j - Cmat j ^ k) +
          (Cmat j ^ k - evalU (U j) mConj ^ k) +
          (evalU (U j) mConj ^ k - evalU (U j) (gpow mConj k)) := by abel
      rw [hsplit]
      have hQC : opNorm (Q j - Cmat j ^ k) = opNorm (B j ^ k - P j) := by
        rw [opNorm_sub_comm]
        have heq : Cmat j ^ k - Q j =
            (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ) * (B j ^ k - P j) *
              (U j t : Matrix (Fin (n j)) (Fin (n j)) ℂ)ᴴ := by
          rw [show Cmat j ^ k = (U j t : Matrix _ _ ℂ) * B j ^ k * (U j t : Matrix _ _ ℂ)ᴴ from
            unitary_conj_pow (U j t) (B j) k]
          simp only [Q, Matrix.mul_sub, Matrix.sub_mul]
        rw [heq]
        exact opNorm_conj_unitary (U j t) (B j ^ k - P j)
      have ha1 := opNorm_add_le
        ((evalU (U j) (gpow mΓ k) - evalU (U j) mΓ ^ k) + (evalU (U j) mΓ ^ k - B j ^ k) +
          (B j ^ k - P j) + (P j - Q j) + (Q j - Cmat j ^ k) +
          (Cmat j ^ k - evalU (U j) mConj ^ k))
        (evalU (U j) mConj ^ k - evalU (U j) (gpow mConj k))
      have ha2 := opNorm_add_le
        ((evalU (U j) (gpow mΓ k) - evalU (U j) mΓ ^ k) + (evalU (U j) mΓ ^ k - B j ^ k) +
          (B j ^ k - P j) + (P j - Q j) + (Q j - Cmat j ^ k))
        (Cmat j ^ k - evalU (U j) mConj ^ k)
      have ha3 := opNorm_add_le
        ((evalU (U j) (gpow mΓ k) - evalU (U j) mΓ ^ k) + (evalU (U j) mΓ ^ k - B j ^ k) +
          (B j ^ k - P j) + (P j - Q j))
        (Q j - Cmat j ^ k)
      have ha4 := opNorm_add_le
        ((evalU (U j) (gpow mΓ k) - evalU (U j) mΓ ^ k) + (evalU (U j) mΓ ^ k - B j ^ k) +
          (B j ^ k - P j))
        (P j - Q j)
      have ha5 := opNorm_add_le
        ((evalU (U j) (gpow mΓ k) - evalU (U j) mΓ ^ k) + (evalU (U j) mΓ ^ k - B j ^ k))
        (B j ^ k - P j)
      have ha6 := opNorm_add_le
        (evalU (U j) (gpow mΓ k) - evalU (U j) mΓ ^ k)
        (evalU (U j) mΓ ^ k - B j ^ k)
      linarith
    have hdom_v := hdom a.support (fun g => a g) (2 * (1 - 3 * δ / 4) ^ k + η') ha_ev v
    have hdom_lhs : ∑ g ∈ a.support, a g • ρ g v = (M_op F (ρ.comp Γ.subtype))^[k] v - v := by
      change evalρ ρ a v = _
      rw [show evalρ ρ a v = evalρ ρ (gpow mΓ k) v - evalρ ρ (gpow mConj k) v from
        evalρ_sub ρ (gpow mΓ k) (gpow mConj k) v]
      rw [heval_mConj_pow_v k, evalρ_gpow]
      have heq_fn : evalρ ρ mΓ = M_op F (ρ.comp Γ.subtype) := funext heval_mΓ
      rw [heq_fn]
    rw [hdom_lhs] at hdom_v
    by_cases hv0 : ‖v‖ = 0
    · have hvz : v = 0 := norm_eq_zero.mp hv0
      subst hvz
      simp only [norm_zero, mul_zero] at hdom_v ⊢
      linarith
    · have hη_mul : η' * ‖v‖ = η := by
        simp only [η', hv0, ↓reduceIte]
        exact div_mul_cancel₀ η hv0
      linarith
  have htend_v : Tendsto (fun k => (M_op F (ρ.comp Γ.subtype))^[k] v) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hgeom : Tendsto (fun k : ℕ => 2 * (1 - 3 * δ / 4) ^ k * ‖v‖) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - 3 * δ / 4)
        (by linarith : 1 - 3 * δ / 4 < 1)
      simpa using (h0.const_mul 2).mul_const ‖v‖
    exact squeeze_zero (fun k => norm_nonneg _) hiter_bd hgeom
  have htend_Mv : Tendsto (fun k => (M_op F (ρ.comp Γ.subtype))^[k + 1] v) atTop
      (𝓝 (M_op F (ρ.comp Γ.subtype) v)) := by
    have hcomp := (M_op F (ρ.comp Γ.subtype)).continuous.continuousAt.tendsto.comp htend_v
    refine hcomp.congr fun k => ?_
    exact (Function.iterate_succ_apply' (M_op F (ρ.comp Γ.subtype)) k v).symm
  have htend_shift : Tendsto (fun k => (M_op F (ρ.comp Γ.subtype))^[k + 1] v) atTop (𝓝 v) :=
    htend_v.comp (tendsto_add_atTop_nat 1)
  have hMv : M_op F (ρ.comp Γ.subtype) v = v := tendsto_nhds_unique htend_Mv htend_shift
  have hinv := M_op_fixed_implies_invariant F hFpos hκ0 hKaz (ρ.comp Γ.subtype) hMv
  intro g hg
  exact hinv ⟨g, hg⟩

end Green100KazhdanProj

theorem matrixTransport : WitnessAndTransport.H3 :=
  Green100KazhdanProj.kazhdan_proj_proof
end

open scoped ComplexOrder in
/-- The quasi-regular representation distinguishes the two fixed spaces. -/
private theorem distinguishingRepresentation (G : Type) [Group G]
    (Γ : Subgroup G) (t γ : G) (hγ : t⁻¹ * γ * t ∉ Γ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (ρ : G →* E ≃ₗᵢ[ℂ] E) (v : E),
      (∀ g ∈ Γ, ρ (t * g * t⁻¹) v = v) ∧ ρ γ v ≠ v := by
  classical
  let X := G ⧸ Γ
  let x : X := QuotientGroup.mk t
  let orbit (g : G) : X := g • x
  let K : Matrix G G ℂ := (1 : Matrix X X ℂ).submatrix orbit orbit
  have K_apply (g h : G) : K g h = if orbit g = orbit h then 1 else 0 := by
    simp [K, Matrix.one_apply]
  have K_pos : K.PosSemidef := Matrix.PosSemidef.one.submatrix orbit
  have K_diag (g : G) : K g g = 1 := by rw [K_apply, if_pos rfl]
  have K_invariant (a g h : G) : K (a * g) (a * h) = K g h := by
    rw [K_apply, K_apply]
    simp only [orbit, mul_smul, smul_left_cancel_iff]
  obtain ⟨E, _, _, _, ρ, v, _, hdist⟩ :=
    green100_kernel_representation K K_pos K_diag K_invariant
  have fixes (g : G) (hg : g ∈ Γ) : orbit (t * g * t⁻¹) = orbit 1 := by
    change (QuotientGroup.mk ((t * g * t⁻¹) * t) : X) = QuotientGroup.mk (1 * t)
    rw [one_mul, mul_assoc (t * g), inv_mul_cancel, mul_one]
    exact QuotientGroup.mk_mul_of_mem _ hg
  have moved : orbit γ ≠ orbit 1 := by
    intro e
    change (QuotientGroup.mk (γ * t) : X) = QuotientGroup.mk (1 * t) at e
    rw [one_mul] at e
    exact hγ (by simpa [mul_assoc] using QuotientGroup.eq.mp e.symm)
  refine ⟨E, inferInstance, inferInstance, inferInstance, ρ, v, ?_, ?_⟩
  · intro g hg
    have h : ‖ρ (t * g * t⁻¹) v - v‖ ^ 2 = 0 := by
      rw [hdist, K_apply, if_pos (fixes g hg).symm]
      norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  · intro h
    have hd := hdist γ
    rw [K_apply, if_neg (Ne.symm moved), h, sub_self, norm_zero] at hd
    norm_num at hd

/-- Norm preservation on the group algebra forces domination of each representation. -/
private theorem fullModelsDominate {G E : Type} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : G →* E ≃ₗᵢ[ℂ] E) (h : IsFullMF G) :
    ∃ d : ℕ → ℕ, ∃ U : ∀ j, G → Matrix.unitaryGroup (Fin (d j)) ℂ,
      (∀ g h, Tendsto (fun j => opDist (U j (g * h)) (U j g * U j h)) atTop (𝓝 0)) ∧
      ∀ (s : Finset G) (a : G → ℂ) (b : ℝ),
        (∀ᶠ j in atTop, ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (∑ g ∈ s, a g • (U j g : Matrix (Fin (d j)) (Fin (d j)) ℂ))‖ ≤ b) →
        ∀ v : E, ‖∑ g ∈ s, a g • ρ g v‖ ≤ b * ‖v‖ := by
  obtain ⟨d, U, _, hmul, hnorm⟩ := h
  refine ⟨d, U, hmul, ?_⟩
  intro s a b hb v
  have hb₀ : 0 ≤ b := let ⟨_, hj⟩ := hb.exists; (norm_nonneg _).trans hj
  have hfull : fullNorm s a ≤ b := by
    rw [← hnorm s a]
    exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ => norm_nonneg _) hb
  have bounded : BddAbove { r : ℝ |
      ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
        (_ : CompleteSpace F) (π : G →* F ≃ₗᵢ[ℂ] F) (w : F),
        ‖w‖ ≤ 1 ∧ r = ‖∑ g ∈ s, a g • π g w‖ } := by
    refine ⟨∑ g ∈ s, ‖a g‖, ?_⟩
    rintro r ⟨F, _, _, _, π, w, hw, rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [norm_smul, (π g).norm_map]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw (norm_nonneg (a g))
  let T : E →L[ℂ] E := ∑ g ∈ s, a g • (ρ g).toLinearIsometry.toContinuousLinearMap
  have eval (w : E) : T w = ∑ g ∈ s, a g • ρ g w := by
    simp [T]
  have hT : ‖T‖ ≤ b := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hb₀
    intro w hw
    rw [eval]
    exact (le_csSup bounded ⟨E, inferInstance, inferInstance, inferInstance, ρ, w,
      hw.le, rfl⟩).trans hfull
  rw [← eval]
  exact T.le_of_opNorm_le hT v

theorem counterexample : type_of% @OMA.S_mo_221703.main := by
  obtain ⟨G, _, _, Γ, _, hfixed, t, hconj, γ, hγ, hmissing⟩ :=
    ContractingGroup.combine integralAffineWitness F2G100.hnn doublingWitness
  refine ⟨G, inferInstance, inferInstance, ?_⟩
  intro hMF
  obtain ⟨E, _, _, _, ρ, v, hv, hne⟩ := distinguishingRepresentation G Γ t γ hmissing
  exact hne (matrixTransport G Γ hfixed t hconj E ρ (fullModelsDominate ρ hMF) v hv γ hγ)

end OMA.P_mo_221703

theorem OMA.solution : type_of% @OMA.S_mo_221703.main :=
  OMA.P_mo_221703.counterexample
