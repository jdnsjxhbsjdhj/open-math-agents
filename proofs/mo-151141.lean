import OMAStatements.S_mo_151141
import Mathlib

namespace OMA_Helpers
open unitInterval OMA.S_mo_151141

lemma algcomm {C : Type} [CommGroup C] (z0 z1 z2 w0 w1 w2 s2 : C) :
    (w0 * z2⁻¹ * s2 * w2⁻¹)⁻¹ * (z0 * w0 * w1⁻¹ * (z1 * w1 * w2⁻¹) * s2) = z0 * z1 * z2 := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

section
variable {S : Type} [Group S]

lemma alg1 (c1 c2 c3 a b d : S) (h1 : ∀ x, c1 * x = x * c1) (h2 : ∀ x, c2 * x = x * c2) :
    (c1 * a) * (c2 * b) * (c3 * d)⁻¹ = a * b * d⁻¹ * (c1 * c2 * c3⁻¹) := by
  calc _ = c1 * (a * c2) * b * d⁻¹ * c3⁻¹ := by group
    _ = c1 * (c2 * (a * b * d⁻¹)) * c3⁻¹ := by rw [← h2 a]; group
    _ = (c1 * (a * b * d⁻¹)) * c2 * c3⁻¹ := by rw [h2]; group
    _ = _ := by rw [h1]; group

lemma alg2 (a b c d e f : S) (hz : ∀ x, (b * d * e⁻¹) * x = x * (b * d * e⁻¹)) :
    (a * b * c⁻¹) * (c * d * f⁻¹) = (b * d * e⁻¹) * (a * e * f⁻¹) := by
  calc _ = a * (b * d * e⁻¹) * (e * f⁻¹) := by group
    _ = _ := by rw [← hz a]; group

lemma algc (z0 z1 z2 w0 w1 w2 s0 s1 s2 : S)
    (hz0 : z0 ∈ Subgroup.center S) (hz1 : z1 ∈ Subgroup.center S) (hz2 : z2 ∈ Subgroup.center S)
    (hw0 : w0 ∈ Subgroup.center S) (hw1 : w1 ∈ Subgroup.center S) (hw2 : w2 ∈ Subgroup.center S)
    (hs2 : s2 ∈ Subgroup.center S)
    (e0 : s0 = z0 * w0 * w1⁻¹) (e1 : s1 = z1 * w1 * w2⁻¹) :
    (w0 * z2⁻¹ * s2 * w2⁻¹)⁻¹ * (s0 * s1 * s2) = z0 * z1 * z2 := by
  subst e0 e1
  letI : CommGroup (Subgroup.center S) :=
    { (inferInstance : Group (Subgroup.center S)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a) }
  exact congrArg Subtype.val (algcomm (C := Subgroup.center S) ⟨z0, hz0⟩ ⟨z1, hz1⟩ ⟨z2, hz2⟩
    ⟨w0, hw0⟩ ⟨w1, hw1⟩ ⟨w2, hw2⟩ ⟨s2, hs2⟩)

lemma alg3 (z e e' r : S) (h : e * r = z * e') : r = e⁻¹ * z * e' := by
  rw [mul_assoc, ← h]; group

/-- end of one edge versus start of the next one -/
lemma alg4 (z w w' H H' r g g' s a b : S)
    (hs' : s ∈ Subgroup.center S)
    (h1 : H * r = z * H') (ha : a = w * (H * g)) (hb : b = w' * (H' * g'))
    (hs : s = r * g' * g⁻¹) : b = w' * z⁻¹ * s * w⁻¹ * a := by
  have h2 : H' = z⁻¹ * (H * r) := by rw [h1]; group
  have h3 : r * g' = s * g := by rw [hs]; group
  have h4 := Subgroup.mem_center_iff.1 hs' H
  subst ha hb
  calc _ = w' * z⁻¹ * (H * (r * g')) := by rw [h2]; group
    _ = w' * z⁻¹ * ((H * s) * g) := by rw [h3]; group
    _ = _ := by rw [h4]; group
end

section
variable {S G : Type} [TopologicalSpace S] [Group S] [IsTopologicalGroup S] [TopologicalSpace G]
  [Group G] [IsTopologicalGroup G] {p : S →* G}

omit [IsTopologicalGroup G] in
lemma ker_const (cov : IsCoveringMap p) {a b : I → S} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, p (a t) = p (b t)) : ∃ z, p z = 1 ∧ ∀ t, a t = z * b t := by
  have hz : p (a 0 * (b 0)⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  refine ⟨a 0 * (b 0)⁻¹, hz, fun t => ?_⟩
  refine congrFun (cov.eq_of_comp_eq (g₂ := fun t => a 0 * (b 0)⁻¹ * b t) ha
    (continuous_const.mul hb) ?_ 0 ?_) t
  · funext t
    change p (a t) = p (a 0 * (b 0)⁻¹ * b t)
    rw [map_mul, hz, one_mul, h]
  · simp

omit [IsTopologicalGroup S] [IsTopologicalGroup G] in
lemma lift_square (cov : IsCoveringMap p) (surj : Function.Surjective p) (h : C(I × I, G))
    (h0 : ∀ t, h (0, t) = h (0, 0)) :
    ∃ H : C(I × I, S), (∀ x, p (H x) = h x) ∧ ∀ t, H (0, t) = H (0, 0) := by
  obtain ⟨e, he⟩ := surj (h (0, 0))
  have H0 : ∀ a, h (0, a) = p ((ContinuousMap.const I e) a) := fun a => by
    rw [h0, ← he]; rfl
  refine ⟨cov.liftHomotopy h (ContinuousMap.const I e) H0,
    fun x => congrFun (cov.liftHomotopy_lifts h _ H0) x, fun t => ?_⟩
  rw [cov.liftHomotopy_zero, cov.liftHomotopy_zero]; rfl

omit [IsTopologicalGroup G] in
lemma covers (hc : ∀ z, p z = 1 → ∀ a, z * a = a * z)
    (X ι : Type) [TopologicalSpace X] (U : ι → Set X) (g : ι → ι → X → G) (T : Transition U g)
    (l : ι → ι → X → S) (L : Lifts p U g l) :
    (∀ i j k, ContinuousOn (defect l i j k) (U i ∩ U j ∩ U k) ∧
      ∀ x ∈ U i ∩ U j ∩ U k, p (defect l i j k x) = 1) ∧
    (∀ i j k m, ∀ x ∈ U i ∩ U j ∩ U k ∩ U m,
      defect l i j k x * defect l i k m x = defect l j k m x * defect l i j m x) ∧
    (∀ l', Lifts p U g l' → ∃ c, KerCochain p U c ∧ ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k,
      defect l' i j k x = defect l i j k x * (c i j x * c j k x * (c i k x)⁻¹)) ∧
    ((∃ l', Lifts p U g l' ∧ Transition U l') ↔
      ∃ c, KerCochain p U c ∧ ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k,
        defect l i j k x = c i j x * c j k x * (c i k x)⁻¹) := by
  have key : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, p (defect l i j k x) = 1 := by
    rintro i j k x ⟨⟨hi, hj⟩, hk⟩
    simp only [defect, map_mul, map_inv]
    rw [L.lift i j x ⟨hi, hj⟩, L.lift j k x ⟨hj, hk⟩, L.lift i k x ⟨hi, hk⟩,
      T.coc i j k x ⟨⟨hi, hj⟩, hk⟩, mul_inv_cancel]
  have diff : ∀ l₁ l₂, Lifts p U g l₁ → Lifts p U g l₂ →
      KerCochain p U (fun i j x => l₁ i j x * (l₂ i j x)⁻¹) := fun l₁ l₂ h₁ h₂ =>
    ⟨fun i j => (h₁.cont i j).mul (h₂.cont i j).inv, fun i j x hx => by
      rw [map_mul, map_inv, h₁.lift i j x hx, h₂.lift i j x hx, mul_inv_cancel]⟩
  have comp : ∀ l₁ l₂, Lifts p U g l₁ → Lifts p U g l₂ → ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k,
      defect l₁ i j k x = defect l₂ i j k x * ((l₁ i j x * (l₂ i j x)⁻¹) *
        (l₁ j k x * (l₂ j k x)⁻¹) * (l₁ i k x * (l₂ i k x)⁻¹)⁻¹) := by
    rintro l₁ l₂ h₁ h₂ i j k x ⟨⟨hi, hj⟩, hk⟩
    have := alg1 (l₁ i j x * (l₂ i j x)⁻¹) (l₁ j k x * (l₂ j k x)⁻¹) (l₁ i k x * (l₂ i k x)⁻¹)
      (l₂ i j x) (l₂ j k x) (l₂ i k x) (hc _ ((diff l₁ l₂ h₁ h₂).ker i j x ⟨hi, hj⟩))
      (hc _ ((diff l₁ l₂ h₁ h₂).ker j k x ⟨hj, hk⟩))
    simpa only [defect, inv_mul_cancel_right] using this
  refine ⟨fun i j k => ⟨?_, key i j k⟩, ?_, fun l' L' => ⟨_, diff l' l L' L, comp l' l L' L⟩, ?_, ?_⟩
  · exact (((L.cont i j).mono fun x hx => hx.1).mul
      ((L.cont j k).mono fun x hx => ⟨hx.1.2, hx.2⟩)).mul
      ((L.cont i k).mono fun x hx => ⟨hx.1.1, hx.2⟩).inv
  · rintro i j k m x ⟨⟨⟨hi, hj⟩, hk⟩, hm⟩
    exact alg2 _ _ _ _ _ _ (hc _ (key j k m x ⟨⟨hj, hk⟩, hm⟩))
  · rintro ⟨l', L', T'⟩
    refine ⟨_, diff l l' L L', fun i j k x hx => ?_⟩
    rw [comp l l' L L' i j k x hx]
    have : defect l' i j k x = 1 := by
      simp only [defect]; rw [T'.coc i j k x hx, mul_inv_cancel]
    rw [this, one_mul]
  · rintro ⟨c, C, hC⟩
    refine ⟨fun i j x => (c i j x)⁻¹ * l i j x, ⟨fun i j => (C.cont i j).inv.mul (L.cont i j),
      fun i j x hx => ?_⟩, ⟨fun i j => (C.cont i j).inv.mul (L.cont i j), ?_⟩⟩
    · rw [map_mul, map_inv, C.ker i j x hx, L.lift i j x hx, inv_one, one_mul]
    · rintro i j k x ⟨⟨hi, hj⟩, hk⟩
      have h1 := hc _ (C.ker i j x ⟨hi, hj⟩)
      have h2 := hc _ (C.ker j k x ⟨hj, hk⟩)
      have h := hC i j k x ⟨⟨hi, hj⟩, hk⟩
      simp only [defect] at h
      have h' : l i j x * l j k x = c i j x * c j k x * (c i k x)⁻¹ * l i k x := by
        rw [← h]; group
      have h3 : (c j k x)⁻¹ * l i j x = l i j x * (c j k x)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_inv_cancel_right]
      calc _ = (c i j x)⁻¹ * (l i j x * (c j k x)⁻¹) * l j k x := by group
        _ = (c i j x)⁻¹ * (c j k x)⁻¹ * (l i j x * l j k x) := by rw [← h3]; group
        _ = (c j k x * c i j x)⁻¹ * (c i j x * c j k x) * (c i k x)⁻¹ * l i k x := by
          rw [h']; group
        _ = _ := by rw [h1]; group

omit [IsTopologicalGroup G] in
lemma loops (cov : IsCoveringMap p) (surj : Function.Surjective p)
    (hc : ∀ z, p z = 1 → ∀ a, z * a = a * z) (γ : C(I, G)) (hγ : γ 0 = γ 1) :
    ∃ μ : S, p μ = 1 ∧ (∀ γ' : C(I, S), (∀ t, p (γ' t) = γ t) → γ' 1 = μ * γ' 0) ∧
      (∃ γ' : C(I, S), ∀ t, p (γ' t) = γ t) ∧
      (μ = 1 ↔ ∃ γ' : C(I, S), (∀ t, p (γ' t) = γ t) ∧ γ' 0 = γ' 1) := by
  obtain ⟨e, he⟩ := surj (γ 0)
  obtain ⟨δ, hδ, -⟩ := cov.exists_path_lifts γ e he.symm
  have hδ' : ∀ t, p (δ t) = γ t := fun t => congrFun hδ t
  have main : ∀ γ' : C(I, S), (∀ t, p (γ' t) = γ t) → γ' 1 = δ 1 * (δ 0)⁻¹ * γ' 0 := by
    intro γ' h
    obtain ⟨z, pz, hz⟩ := ker_const cov γ'.continuous δ.continuous fun t => by rw [h, hδ']
    rw [hz 1, hz 0, hc z pz, hc z pz]
    group
  refine ⟨δ 1 * (δ 0)⁻¹, by rw [map_mul, map_inv, hδ', hδ', hγ, mul_inv_cancel], main,
    ⟨δ, hδ'⟩, fun h => ⟨δ, hδ', (mul_inv_eq_one.1 h).symm⟩, ?_⟩
  rintro ⟨γ', h, h01⟩
  have := main γ' h
  rw [h01] at this
  simpa using this

omit [IsTopologicalGroup G] in
lemma tetra (cov : IsCoveringMap p) (surj : Function.Surjective p)
    (hc : ∀ z, p z = 1 → ∀ a, z * a = a * z)
    (h : Fin 3 → C(I × I, G)) (r g : Fin 3 → C(I, G))
    (h0 : ∀ i t, h i (0, t) = h i (0, 0)) (hr : ∀ i s, h i (s, 1) * r i s = h (i + 1) (s, 0))
    (hg : ∀ i, r i 1 * g (i + 1) 0 = g i 1) :
    (∀ i, h i (1, 1) * g i 1 = h (i + 1) (1, 0) * g (i + 1) 0) ∧
    ∀ (r' g' γ' : Fin 3 → C(I, S)), (∀ i t, p (r' i t) = r i t) → (∀ i t, p (g' i t) = g i t) →
      (∀ i t, p (γ' i t) = h i (1, t) * g i t) → γ' 0 1 = γ' 1 0 → γ' 1 1 = γ' 2 0 →
      p (r' 0 0 * r' 1 0 * r' 2 0) = 1 ∧ (∀ i, p (r' i 1 * g' (i + 1) 0 * (g' i 1)⁻¹) = 1) ∧
      γ' 2 1 * (γ' 0 0)⁻¹ * ((r' 0 1 * g' 1 0 * (g' 0 1)⁻¹) * (r' 1 1 * g' 2 0 * (g' 1 1)⁻¹) *
        (r' 2 1 * g' 0 0 * (g' 2 1)⁻¹)) = r' 0 0 * r' 1 0 * r' 2 0 := by
  have cen : ∀ z, p z = 1 → z ∈ Subgroup.center S := fun z hz =>
    Subgroup.mem_center_iff.2 fun a => (hc z hz a).symm
  refine ⟨fun i => by rw [← hg, ← hr, mul_assoc], fun r' g' γ' hr' hg' hγ' h01 h12 => ?_⟩
  have hs : ∀ i, p (r' i 1 * g' (i + 1) 0 * (g' i 1)⁻¹) = 1 := fun i => by
    rw [map_mul, map_mul, map_inv, hr', hg', hg', hg, mul_inv_cancel]
  choose H hH H0 using fun i => lift_square cov surj (h i) (h0 i)
  have hz : ∀ i, ∃ z, p z = 1 ∧ ∀ s : I, H i (s, 1) * r' i s = z * H (i + 1) (s, 0) := fun i =>
    ker_const cov (by fun_prop) (by fun_prop) fun s => by rw [map_mul, hH, hH, hr', hr]
  have hw : ∀ i, ∃ w, p w = 1 ∧ ∀ t : I, γ' i t = w * (H i (1, t) * g' i t) := fun i =>
    ker_const cov (by fun_prop) (by fun_prop) fun s => by rw [map_mul, hH, hg', hγ']
  choose z pz ez using hz
  choose w pw ew using hw
  have R : ∀ i, r' i 0 = (H i (0, 0))⁻¹ * z i * H (i + 1) (0, 0) := fun i => by
    refine alg3 _ _ _ _ ?_
    rw [← ez i 0, H0 i 1]
  have E := fun i => alg4 (z i) (w i) (w (i + 1)) _ _ _ _ _ _ (γ' i 1) (γ' (i + 1) 0)
    (cen _ (hs i)) (ez i 1) (ew i 1) (ew (i + 1) 0) rfl
  have prod : r' 0 0 * r' 1 0 * r' 2 0 = z 0 * z 1 * z 2 := by
    rw [R 0, R 1, R 2]
    have hq := hc (z 0 * z 1 * z 2) (by simp [pz]) (H 0 (0, 0))
    change (H 0 (0, 0))⁻¹ * z 0 * H 1 (0, 0) * ((H 1 (0, 0))⁻¹ * z 1 * H 2 (0, 0)) *
      ((H 2 (0, 0))⁻¹ * z 2 * H 0 (0, 0)) = _
    calc _ = (H 0 (0, 0))⁻¹ * (z 0 * z 1 * z 2 * H 0 (0, 0)) := by group
      _ = _ := by rw [hq]; group
  refine ⟨by rw [prod]; simp [pz], hs, ?_⟩
  have solve : ∀ a z w w' s : S, w' ∈ Subgroup.center S →
      a = w' * z⁻¹ * s * w⁻¹ * a → s = z * w * w'⁻¹ := by
    intro a z w w' s hw' h
    have h1 : w' * z⁻¹ * s * w⁻¹ = 1 := by simpa using h.symm
    have h2 : s = z * (w'⁻¹ * w) := by
      calc s = z * w'⁻¹ * (w' * z⁻¹ * s * w⁻¹) * w := by group
        _ = _ := by rw [h1]; group
    rw [h2, ← Subgroup.mem_center_iff.1 (inv_mem hw') w, mul_assoc]
  have S0 := solve _ _ _ _ _ (cen _ (pw 1)) (h01.trans (E 0))
  have S1 := solve _ _ _ _ _ (cen _ (pw 2)) (h12.trans (E 1))
  have E2 := E 2
  change γ' 0 0 = w 0 * (z 2)⁻¹ * (r' 2 1 * g' 0 0 * (g' 2 1)⁻¹) * (w 2)⁻¹ * γ' 2 1 at E2
  rw [prod, ← algc (z 0) (z 1) (z 2) (w 0) (w 1) (w 2) _ _ _ (cen _ (pz 0)) (cen _ (pz 1))
    (cen _ (pz 2)) (cen _ (pw 0)) (cen _ (pw 1)) (cen _ (pw 2)) (cen _ (hs 2)) S0 S1]
  congr 1
  rw [E2]
  change _ = (w 0 * (z 2)⁻¹ * (r' 2 1 * g' 0 0 * (g' 2 1)⁻¹) * (w 2)⁻¹)⁻¹
  group
end

lemma sq_cov : IsCoveringMap (fun z : Circle => z ^ 2) := by
  have := (Circle.isQuotientCoveringMap_zpow 2).isCoveringMap
  exact_mod_cast this

lemma epi : Circle.exp Real.pi = -1 := by
  ext
  simp [Circle.coe_exp]

lemma circ (k : ℤ) (γ' : C(I, Circle))
    (h : ∀ t : I, γ' t ^ 2 = Circle.exp (2 * Real.pi * k * t)) : γ' 1 = (-1) ^ k * γ' 0 := by
  have h2 : ∀ x : ℝ, Circle.exp x ^ 2 = Circle.exp (2 * x) := fun x => by
    rw [two_mul, Circle.exp_add, sq]
  obtain ⟨z, -, hz⟩ := ker_const (p := powMonoidHom 2) (S := Circle) (G := Circle) sq_cov
    (a := γ') (b := fun t : I => Circle.exp (Real.pi * k * t)) (by fun_prop) (by fun_prop)
    (fun t => by
      simp only [powMonoidHom_apply]
      rw [h, h2]; congr 1; ring)
  have e : Circle.exp (Real.pi * k) = (-1) ^ k := by
    rw [mul_comm, ← zsmul_eq_mul, Circle.exp_zsmul, epi]
  rw [hz 1, hz 0]
  simp [e, mul_comm]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_151141.main := by
  refine ⟨?_, OMA_Helpers.sq_cov, OMA_Helpers.circ⟩
  intro S G _ _ _ _ _ _ p cov surj hc
  exact ⟨fun X ι _ U g T l L => OMA_Helpers.covers hc X ι U g T l L,
    fun γ hγ => OMA_Helpers.loops cov surj hc γ hγ,
    fun h r g h0 hr hg => OMA_Helpers.tetra cov surj hc h r g h0 hr hg⟩
