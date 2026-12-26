import OMAStatements.S_mo_281236

open OMA.S_mo_281236

namespace O275G

variable {X : Type} [Fintype X] [DecidableEq X]

lemma lap_sub (c : X → X → ℝ) (f g : X → ℝ) (x : X) :
    laplacian c (fun y => f y - g y) x = laplacian c f x - laplacian c g x := by
  simp only [laplacian, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun y _ => by ring)

lemma lap_add_const (c : X → X → ℝ) (f : X → ℝ) (k : ℝ) (x : X) :
    laplacian c (fun y => f y + k) x = laplacian c f x := by
  simp only [laplacian]
  exact Finset.sum_congr rfl (fun y _ => by ring)

lemma lap_const (c : X → X → ℝ) (k : ℝ) (x : X) : laplacian c (fun _ => k) x = 0 := by
  simp [laplacian]

lemma lap_lin (c : X → X → ℝ) (μ : X → ℝ) (h : X → X → ℝ) (x : X) :
    laplacian c (fun y => ∑ z, μ z * h z y) x = ∑ z, μ z * laplacian c (h z) x := by
  simp only [laplacian]
  have e : ∀ y, c x y * ((∑ z, μ z * h z x) - ∑ z, μ z * h z y) =
      ∑ z, μ z * (c x y * (h z x - h z y)) := by
    intro y
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun z _ => by rw [Finset.mul_sum])

lemma lap_symm (c : X → X → ℝ) (hsym : ∀ x y, c x y = c y x) (u w : X → ℝ) :
    ∑ y, u y * laplacian c w y = ∑ y, w y * laplacian c u y := by
  have e1 : ∀ u w : X → ℝ, ∑ y, u y * laplacian c w y =
      (∑ y, ∑ z, c y z * u y * w y) - ∑ y, ∑ z, c y z * u y * w z := by
    intro u w
    simp only [laplacian, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => by ring))
  rw [e1, e1]
  have e2 : ∑ y, ∑ z, c y z * w y * u z = ∑ y, ∑ z, c y z * u y * w z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => by
      rw [hsym z y]; ring))
  have e3 : ∑ y, ∑ z, c y z * w y * u y = ∑ y, ∑ z, c y z * u y * w y :=
    Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => by ring))
  rw [e2, e3]

lemma sum_lap (c : X → X → ℝ) (hsym : ∀ x y, c x y = c y x) (f : X → ℝ) :
    ∑ x, laplacian c f x = 0 := by
  have h := lap_symm c hsym (fun _ => 1) f
  simp only [one_mul] at h
  rw [h]
  simp [lap_const]

lemma harmonic_const (c : X → X → ℝ) (hc : IsConnectedWeights c) (f : X → ℝ)
    (hf : ∀ x, laplacian c f x = 0) (x y : X) : f x = f y := by
  haveI : Nonempty X := ⟨x⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_max f
  have step : ∀ a b, f a = f x0 → 0 < c a b → f b = f x0 := by
    intro a b ha hab
    have h := hf a
    unfold laplacian at h
    have hnn : ∀ z ∈ Finset.univ, 0 ≤ c a z * (f a - f z) := fun z _ =>
      mul_nonneg (hc.2.1 a z) (by rw [ha]; linarith [hx0 z])
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h b (Finset.mem_univ b)
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  have hall : ∀ y, f y = f x0 := by
    intro y
    have hr := hc.2.2 x0 y
    induction hr with
    | refl => rfl
    | tail _ hbc ih => exact step _ _ ih hbc
  rw [hall x, hall y]

lemma unique (c : X → X → ℝ) (hc : IsConnectedWeights c) (μ : X → ℝ) (hμ : (∑ x, μ x) = 1)
    (g g' : X → X → ℝ) (hg : IsGreen c μ g) (hg' : IsGreen c μ g') : g = g' := by
  funext x y
  have hd : ∀ z, laplacian c (fun y => g x y - g' x y) z = 0 := by
    intro z; rw [lap_sub, hg.1, hg'.1]; ring
  have hn : ∑ z, μ z * (g x z - g' x z) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hg.2 x, hg'.2 x]; ring
  have e : ∑ z, μ z * (g x z - g' x z) = (g x y - g' x y) * ∑ z, μ z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hzy : g x z - g' x z = g x y - g' x y := harmonic_const c hc _ hd z y
    rw [hzy]; ring
  rw [e, hμ, mul_one] at hn
  linarith

lemma solve (c : X → X → ℝ) (hc : IsConnectedWeights c) (b : X → ℝ) (hb : (∑ x, b x) = 0) :
    ∃ f : X → ℝ, ∀ x, laplacian c f x = b x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, fun x => isEmptyElim x⟩
  let L : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f x => laplacian c f x
      map_add' := fun f g => by
        funext x
        simp only [laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun y _ => by ring)
      map_smul' := fun r f => by
        funext x
        simp only [laplacian, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun y _ => by ring) }
  let S : (X → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ x, f x
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.mul_sum] }
  have hle : LinearMap.range L ≤ LinearMap.ker S := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    show ∑ x, laplacian c f x = 0
    exact sum_lap c hc.1 f
  have hker : LinearMap.ker L = Submodule.span ℝ {fun _ => (1 : ℝ)} := by
    apply le_antisymm
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      have hf' : ∀ x, laplacian c f x = 0 := fun x => congrFun hf x
      obtain ⟨x0⟩ := hX
      rw [Submodule.mem_span_singleton]
      refine ⟨f x0, ?_⟩
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact (harmonic_const c hc f hf' x x0).symm
    · rw [Submodule.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext x
      exact lap_const c 1 x
  have hone : (fun _ : X => (1 : ℝ)) ≠ 0 := by
    obtain ⟨x0⟩ := hX
    intro h
    have := congrFun h x0
    simp at this
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  rw [hker, finrank_span_singleton hone] at h1
  have hSsurj : LinearMap.range S = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    obtain ⟨x0⟩ := hX
    refine ⟨Pi.single x0 t, ?_⟩
    show ∑ x, (Pi.single x0 t : X → ℝ) x = t
    simp
  have h2 := LinearMap.finrank_range_add_finrank_ker S
  rw [hSsurj, finrank_top, Module.finrank_self] at h2
  have heq : LinearMap.range L = LinearMap.ker S :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hbmem : b ∈ LinearMap.ker S := by
    rw [LinearMap.mem_ker]
    exact hb
  rw [← heq] at hbmem
  obtain ⟨f, hf⟩ := hbmem
  exact ⟨f, fun x => congrFun hf x⟩

lemma exists_green (c : X → X → ℝ) (hc : IsConnectedWeights c) (μ : X → ℝ)
    (hμ : (∑ x, μ x) = 1) : ∃ g, IsGreen c μ g := by
  have hb : ∀ x, (∑ y, ((if y = x then (1 : ℝ) else 0) - μ y)) = 0 := by
    intro x
    simp [Finset.sum_sub_distrib, hμ]
  choose f hf using fun x => solve c hc _ (hb x)
  refine ⟨fun x y => f x y - ∑ z, μ z * f x z, ?_, ?_⟩
  · intro x y
    have := lap_add_const c (f x) (-(∑ z, μ z * f x z)) y
    simp only [← sub_eq_add_neg] at this
    rw [this, hf x y]
  · intro x
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul, sub_self]

lemma green_symm (c : X → X → ℝ) (hc : IsConnectedWeights c) (μ : X → ℝ) (g : X → X → ℝ)
    (hg : IsGreen c μ g) (x x' : X) : g x x' = g x' x := by
  have h := lap_symm c hc.1 (g x') (g x)
  simp only [hg.1, mul_sub, Finset.sum_sub_distrib] at h
  have n1 : ∑ y, g x' y * μ y = 0 := by
    rw [← hg.2 x']; exact Finset.sum_congr rfl (fun y _ => mul_comm _ _)
  have n2 : ∑ y, g x y * μ y = 0 := by
    rw [← hg.2 x]; exact Finset.sum_congr rfl (fun y _ => mul_comm _ _)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, n1,
    n2] at h
  linarith

lemma neron (c : X → X → ℝ) (hc : IsConnectedWeights c) (μ : X → ℝ) (g : X → X → ℝ)
    (hg : IsGreen c μ g) (f E : X → ℝ) (hE : (∑ y, E y) = 0) :
    pairing g (laplacian c f) E = ∑ y, E y * f y := by
  have inner : ∀ y, ∑ x, laplacian c f x * g x y = f y - ∑ z, μ z * f z := by
    intro y
    have h := lap_symm c hc.1 (g y) f
    simp only [hg.1, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [show ∑ x, laplacian c f x * g x y = ∑ x, g y x * laplacian c f x from
      Finset.sum_congr rfl (fun x _ => by rw [green_symm c hc μ g hg x y]; ring), h]
    congr 1
    exact Finset.sum_congr rfl (fun z _ => mul_comm _ _)
  unfold pairing
  rw [Finset.sum_comm]
  calc ∑ y, ∑ x, laplacian c f x * E y * g x y = ∑ y, E y * (f y - ∑ z, μ z * f z) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← inner y, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = ∑ y, E y * f y := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hE, zero_mul, sub_zero]

/-- H(x) = sum over z of mu(z) h(x, z). -/
def Hf (μ : X → ℝ) (h : X → X → ℝ) (x : X) : ℝ := ∑ z, μ z * h x z

/-- K = sum over z, w of mu(z) mu(w) h(z, w). -/
def Kc (μ : X → ℝ) (h : X → X → ℝ) : ℝ := ∑ z, ∑ w, μ z * μ w * h z w

lemma formula (c : X → X → ℝ) (hc : IsConnectedWeights c) (μ ν : X → ℝ) (g h : X → X → ℝ)
    (hμ : (∑ x, μ x) = 1) (hg : IsGreen c μ g) (hh : IsGreen c ν h) (x y : X) :
    g x y = h x y - Hf μ h x - Hf μ h y + Kc μ h := by
  have hsym := green_symm c hc ν h hh
  let G : X → X → ℝ := fun x y => h x y - Hf μ h x - Hf μ h y + Kc μ h
  have hG : IsGreen c μ G := by
    constructor
    · intro x y
      have e1 : laplacian c (G x) y = laplacian c (h x) y - laplacian c (Hf μ h) y := by
        simp only [laplacian, G, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun z _ => by ring)
      have hHeq : Hf μ h = fun y => ∑ z, μ z * h z y := by
        funext y
        simp only [Hf]
        exact Finset.sum_congr rfl (fun z _ => by rw [hsym y z])
      have e2 : laplacian c (Hf μ h) y = μ y - ν y := by
        rw [hHeq, lap_lin]
        simp only [hh.1, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul, hμ, one_mul]
      rw [e1, e2, hh.1]
      ring
    · intro x
      have hK : ∑ y, μ y * Hf μ h y = Kc μ h := by
        simp only [Hf, Kc, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      have hHx : ∑ y, μ y * h x y = Hf μ h x := rfl
      have s : ∑ y, μ y * G x y = (∑ y, μ y * h x y) - (∑ y, μ y) * Hf μ h x -
          (∑ y, μ y * Hf μ h y) + (∑ y, μ y) * Kc μ h := by
        simp only [G, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_mul]
      rw [s, hK, hHx, hμ]
      ring
  have := unique c hc μ hμ g G hg hG
  rw [this]

lemma indep (c : X → X → ℝ) (hc : IsConnectedWeights c) (μ ν : X → ℝ) (g h : X → X → ℝ)
    (hμ : (∑ x, μ x) = 1) (hg : IsGreen c μ g) (hh : IsGreen c ν h) (D E : X → ℝ)
    (hD : (∑ x, D x) = 0) (hE : (∑ x, E x) = 0) : pairing g D E = pairing h D E := by
  have hx : ∀ x, ∑ y, D x * E y * g x y =
      (∑ y, D x * E y * h x y) - D x * ∑ y, E y * Hf μ h y := by
    intro x
    have hterm : ∀ y, D x * E y * g x y = D x * E y * h x y - D x * Hf μ h x * E y -
        D x * (E y * Hf μ h y) + D x * Kc μ h * E y := by
      intro y
      rw [formula c hc μ ν g h hμ hg hh x y]
      ring
    rw [Finset.sum_congr rfl (fun y _ => hterm y)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hE, mul_zero,
      sub_zero, add_zero]
  unfold pairing
  rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_sub_distrib, ← Finset.sum_mul, hD,
    zero_mul, sub_zero]

end O275G

open O275G in
theorem OMA.solution : type_of% @OMA.S_mo_281236.main := by
  intro X _ _ c hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨g, hg⟩ := exists_green c hc μ hμ
    exact ⟨g, hg, fun g' hg' => unique c hc μ hμ g' g hg' hg⟩
  · intro μ g hg x y
    exact green_symm c hc μ g hg x y
  · intro μ g hg f E hE
    exact neron c hc μ g hg f E hE
  · intro μ ν g h hμ _ hg hh D E hD hE
    exact indep c hc μ ν g h hμ hg hh D E hD hE
  · intro μ ν g h hμ _ hg hh x y
    exact formula c hc μ ν g h hμ hg hh x y
