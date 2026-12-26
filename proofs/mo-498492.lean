import OMAStatements.S_mo_498492

namespace OMA.S_mo_498492

private abbrev Torus := ℂˣ × ℂˣ

private noncomputable def paramHom : Torus →* Torus where
  toFun := omegaParams
  map_one' := by simp [omegaParams]
  map_mul' x y := Prod.ext (mul_div_mul_comm x.1 y.1 x.2 y.2)
    (mul_mul_mul_comm x.1 y.1 x.2 y.2)

private lemma minus_one_ne : (-1 : ℂˣ) ≠ 1 := by
  intro h
  have he : (-1 : ℂ) = 1 := congrArg Units.val h
  norm_num at he

-- 给定 (k, λ)，只需解 ε₂² = λ / k，再令 ε₁ = k ε₂。
private lemma onto : Function.Surjective omegaParams := by
  rintro ⟨k, l⟩
  obtain ⟨b, hb⟩ := (Complex.isQuotientCoveringMap_npow 2).surjective (l / k)
  change b ^ 2 = l / k at hb
  refine ⟨(k * b, b), Prod.ext (mul_div_cancel_right k b) ?_⟩
  change k * b * b = l
  rw [mul_assoc, ← pow_two, hb, mul_div_cancel]

private lemma kernel_iff (e : Torus) :
    paramHom e = 1 ↔ e = 1 ∨ e = (-1, -1) := by
  obtain ⟨a, b⟩ := e
  constructor
  · intro h
    have hab : a / b = 1 := congrArg Prod.fst h
    have hmul : a * b = 1 := congrArg Prod.snd h
    have ha := div_eq_one.mp hab
    subst a
    have hsq : b ^ 2 = (1 : ℂˣ) ^ 2 := by rw [pow_two, hmul, one_pow]
    rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h) <;> rw [h]
    · exact map_one paramHom
    · change ((-1 : ℂˣ) / (-1), (-1 : ℂˣ) * (-1)) = (1, 1)
      rw [div_self', neg_mul_neg, one_mul]

private lemma same_fiber (x e : Torus) :
    omegaParams x = omegaParams e ↔ x = e ∨ x = (-e.1, -e.2) := by
  change paramHom x = paramHom e ↔ _
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, kernel_iff, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul]
  have h : ((-1, -1) : Torus) * e = (-e.1, -e.2) := by
    exact Prod.ext (neg_one_mul e.1) (neg_one_mul e.2)
  rw [h]

private lemma covering : IsCoveringMap omegaParams := by
  have : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
  have hc : Continuous paramHom := by
    change Continuous omegaParams
    unfold omegaParams
    fun_prop
  have ho := paramHom.isOpenMap_of_sigmaCompact onto hc
  have hq := ho.isQuotientMap hc onto
  have hk : (paramHom.ker : Set Torus).Finite := by
    refine ((Set.finite_singleton ((-1, -1) : Torus)).insert 1).subset ?_
    intro e he
    exact (kernel_iff e).mp he
  exact (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hk.isDiscrete).isCoveringMap

private lemma swap_params (e : Torus) :
    omegaParams e.swap = ((omegaParams e).1⁻¹, (omegaParams e).2) :=
  Prod.ext (inv_div e.1 e.2).symm (mul_comm e.2 e.1)

-- 覆盖空间连通，因此给定一点的取值就确定了整个连续提升。
private lemma dual_lifts (F : Torus → Torus) (hc : Continuous F) :
    (∀ e, omegaParams (F e) = ((omegaParams e).1⁻¹, (omegaParams e).2)) ↔
      F = Prod.swap ∨ F = fun e => (-e.2, -e.1) := by
  let g : Torus → Torus := fun e => (-e.2, -e.1)
  have hg (e : Torus) : omegaParams (g e) = omegaParams e.swap :=
    (same_fiber _ _).mpr (Or.inr rfl)
  constructor
  · intro h
    have he : omegaParams ∘ F = omegaParams ∘ Prod.swap :=
      funext fun e => (h e).trans (swap_params e).symm
    rcases (same_fiber (F 1) (Prod.swap (1 : Torus))).mp (congrFun he 1) with h₁ | h₁
    · exact Or.inl (covering.eq_of_comp_eq hc continuous_swap he 1 h₁)
    · have hgc : Continuous g := by
        have hgm : g = fun e : Torus => ((-1, -1) : Torus) * e.swap :=
          funext fun e => Prod.ext (neg_one_mul e.2).symm (neg_one_mul e.1).symm
        rw [hgm]
        exact continuous_const.mul continuous_swap
      have he' : omegaParams ∘ F = omegaParams ∘ g :=
        he.trans (funext fun e => (hg e).symm)
      exact Or.inr (covering.eq_of_comp_eq hc hgc he' 1 h₁)
  · rintro (rfl | rfl)
    · exact swap_params
    · exact fun e => (hg e).trans (swap_params e)

private lemma shift (e : Torus) (z : ℂˣ) (r t : ℤ) :
    omegaParams (e.1 * z ^ r, e.2 * z ^ t) =
      ((omegaParams e).1 * z ^ (r - t), (omegaParams e).2 * z ^ (r + t)) := by
  unfold omegaParams
  dsimp only
  rw [mul_div_mul_comm, mul_mul_mul_comm e.1 (z ^ r) e.2 (z ^ t), zpow_sub,
    zpow_add, div_eq_mul_inv (z ^ r)]

private lemma curve_lift (k₀ l₀ : ℂˣ) (m n : ℤ) :
    (∃ s : ℂˣ → Torus, Continuous s ∧
      ∀ z, omegaParams (s z) = (k₀ * z ^ m, l₀ * z ^ n)) ↔ Even (m + n) := by
  constructor
  · rintro ⟨s, hc, hs⟩
    have h₁ : omegaParams (s 1) = (k₀, l₀) := by simpa using hs 1
    -- 将曲线沿 z ↦ z² 拉回。两个提升在 1 处相等，故在 -1 处也相等。
    let f : ℂˣ → Torus := fun z => s (z ^ 2)
    let g : ℂˣ → Torus := fun z => ((s 1).1 * z ^ (m + n), (s 1).2 * z ^ (n - m))
    have hcomp : omegaParams ∘ f = omegaParams ∘ g := by
      funext z
      simp only [Function.comp_apply, f, g, hs (z ^ 2), shift, h₁]
      rw [show m + n - (n - m) = m + m by omega, show m + n + (n - m) = n + n by omega,
        pow_two, mul_zpow, mul_zpow, zpow_add, zpow_add]
    have hfc : Continuous f := hc.comp (continuous_pow 2)
    have hgc : Continuous g := by unfold g; fun_prop
    have he := covering.eq_of_comp_eq hfc hgc hcomp 1 (by simp [f, g])
    have hneg := congrArg Prod.fst (congrFun he (-1))
    change (s ((-1 : ℂˣ) ^ 2)).1 = (s 1).1 * (-1 : ℂˣ) ^ (m + n) at hneg
    rw [pow_two, neg_mul_neg, one_mul, eq_comm, mul_eq_left, neg_one_zpow_eq_ite] at hneg
    by_contra hodd
    exact minus_one_ne ((if_neg hodd).symm.trans hneg)
  · rintro ⟨r, hr⟩
    obtain ⟨e, he⟩ := onto (k₀, l₀)
    refine ⟨fun z => (e.1 * z ^ r, e.2 * z ^ (r - m)), by fun_prop, ?_⟩
    intro z
    rw [shift, he, show r - (r - m) = m by omega, show r + (r - m) = n by omega]

end OMA.S_mo_498492

open OMA.S_mo_498492

theorem OMA.solution : type_of% @OMA.S_mo_498492.main := by
  refine ⟨covering, ?_, dual_lifts, curve_lift⟩
  intro p
  obtain ⟨e, rfl⟩ := onto p
  refine ⟨e, ?_, fun x => same_fiber x e⟩
  intro h
  have he : e.1 = -e.1 := congrArg Prod.fst h
  rw [← neg_one_mul e.1, eq_comm, mul_eq_right] at he
  exact minus_one_ne he
