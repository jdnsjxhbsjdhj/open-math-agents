import OMAStatements.S_mo_244971
import Mathlib

open Filter Topology OMA.S_mo_244971

namespace OMA_Helpers

lemma gen_iff {p : ℝ → Prop} : Gen p ↔ ∀ᶠ x in residual ℝ, p x := by
  unfold Gen IsMeagre
  rw [Filter.Eventually]
  have : {x | ¬ p x}ᶜ = {x | p x} := by ext x; simp
  rw [this]

lemma ex_of_gen {p : ℝ → Prop} (h : ∀ᶠ x in residual ℝ, p x) {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, p x := by
  obtain ⟨x, hx, hp⟩ := (dense_of_mem_residual h).inter_open_nonempty U hU hne
  exact ⟨x, hx, hp⟩

lemma cover (g : Equiv.Perm ℝ) (a : Fin 3 → ℝ × ℝ) (ha : ∀ i, (a i).1 ≠ 0)
    (H : ∀ x, ∃ i, g x = (a i).1 * x + (a i).2) {A : Set ℝ} (hA : IsMeagre A) :
    IsMeagre (g '' A) := by
  have key : ∀ i, IsMeagre ((fun y => (a i).1⁻¹ * (y - (a i).2)) ⁻¹' A) := by
    intro i
    let h : ℝ ≃ₜ ℝ := (Homeomorph.subRight (a i).2).trans
      (Homeomorph.mulLeft₀ (a i).1⁻¹ (inv_ne_zero (ha i)))
    exact hA.preimage_of_isOpenMap h.continuous h.isOpenMap
  refine (isMeagre_iUnion key).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := H x
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  have := ha i
  simp only [Set.mem_preimage, hi]
  convert hx using 1
  field_simp
  ring

lemma isCat_of (g : Equiv.Perm ℝ) (h1 : Measurable g) (h2 : Measurable g.symm)
    (h3 : ∀ A, IsMeagre A → IsMeagre (g '' A)) (h4 : ∀ A, IsMeagre A → IsMeagre (g.symm '' A)) :
    IsCat g := by
  refine ⟨h1, h2, fun A => ⟨fun h => ?_, h3 A⟩⟩
  have := h4 _ h
  rwa [Equiv.symm_image_image] at this

lemma isCat_symm {g : Equiv.Perm ℝ} (h : IsCat g) : IsCat g.symm := by
  refine ⟨h.2.1, by simpa using h.1, fun A => ?_⟩
  rw [← h.2.2 (g.symm '' A), Equiv.image_symm_image]

lemma isCat_mul {g h : Equiv.Perm ℝ} (hg : IsCat g) (hh : IsCat h) : IsCat (g * h) := by
  refine ⟨hg.1.comp hh.1, hh.2.1.comp hg.2.1, fun A => ?_⟩
  have : (⇑(g * h)) '' A = g '' (h '' A) := by
    rw [Set.image_image]; rfl
  rw [this, hg.2.2, hh.2.2]

lemma isCat_one : IsCat 1 := by
  refine ⟨measurable_id, measurable_id, fun A => ?_⟩
  simp

lemma gen_comp {g : Equiv.Perm ℝ} (hg : IsCat g) {p : ℝ → Prop}
    (h : ∀ᶠ x in residual ℝ, p x) : ∀ᶠ x in residual ℝ, p (g x) := by
  rw [← gen_iff] at h ⊢
  unfold Gen at *
  rw [← (isCat_symm hg).2.2] at h
  convert h using 1
  ext x
  simp [Equiv.symm_apply_eq]

def G : Subgroup (Equiv.Perm ℝ) where
  carrier := {g | IsCat g}
  mul_mem' := isCat_mul
  one_mem' := isCat_one
  inv_mem' := isCat_symm

lemma swap_cat (a b : ℝ) : IsCat (Equiv.swap a b) := by
  have m : Measurable (Equiv.swap a b) := by
    have : (⇑(Equiv.swap a b)) = fun x => if x = a then b else if x = b then a else x := by
      ext x; exact Equiv.swap_apply_def a b x
    rw [this]
    exact Measurable.ite (measurableSet_singleton a) measurable_const
      (Measurable.ite (measurableSet_singleton b) measurable_const measurable_id)
  have c : ∀ A, IsMeagre A → IsMeagre (Equiv.swap a b '' A) := by
    intro A hA
    refine cover _ ![(1, 0), (1, b - a), (1, a - b)] (by intro i; fin_cases i <;> simp) ?_ hA
    intro x
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨2, by simp [h2]⟩
    · exact ⟨0, by simp⟩
  exact isCat_of _ m (by simpa using m) c (by simpa using c)

/-- swap two intervals -/
lemma flip_cat (p t d : ℝ) (hd : ∀ x, |x - p| < d → ¬ |x + t - p| < d)  :
    ∃ g : Equiv.Perm ℝ, IsCat g ∧ (∀ x, |x - p| < d → g x = x + t) ∧
      (∀ x, |x - t - p| < d → g x = x - t) ∧
      (∀ x, ¬ |x - p| < d → ¬ |x - t - p| < d → g x = x) := by
  classical
  let f : ℝ → ℝ := fun x => if |x - p| < d then x + t else if |x - t - p| < d then x - t else x
  have f1 : ∀ x, |x - p| < d → f x = x + t := fun x h => if_pos h
  have f2 : ∀ x, |x - t - p| < d → f x = x - t := fun x h => by
    have : ¬ |x - p| < d := by simpa using hd _ h
    simp [f, this, h]
  have f3 : ∀ x, ¬ |x - p| < d → ¬ |x - t - p| < d → f x = x := fun x h h' => by simp [f, h, h']
  have inv : Function.Involutive f := by
    intro x
    by_cases h : |x - p| < d
    · rw [f1 x h, f2 _ (by simpa using h)]; ring
    · by_cases h' : |x - t - p| < d
      · rw [f2 x h', f1 _ h']; ring
      · rw [f3 x h h', f3 x h h']
  have m : Measurable f := by
    refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
      (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))
  have c : ∀ A, IsMeagre A → IsMeagre (inv.toPerm f '' A) := by
    intro A hA
    refine cover _ ![(1, 0), (1, t), (1, -t)] (by intro i; fin_cases i <;> simp) ?_ hA
    intro x
    show ∃ i, f x = _
    by_cases h : |x - p| < d
    · exact ⟨1, by simp [f1 x h]⟩
    · by_cases h' : |x - t - p| < d
      · exact ⟨2, by simp [f2 x h']; ring⟩
      · exact ⟨0, by simp [f3 x h h']⟩
  exact ⟨inv.toPerm f, isCat_of _ m m c c, f1, f2, f3⟩

/-- scale one side of q -/
lemma scale_cat (q u : ℝ) (hu : 0 < u) (s : ℝ) :
    ∃ g : Equiv.Perm ℝ, IsCat g ∧ (∀ x, 0 < s * (x - q) → g x = q + u * (x - q)) ∧
      (∀ x, ¬ 0 < s * (x - q) → g x = x) := by
  classical
  let f : ℝ → ℝ → ℝ := fun u x => if 0 < s * (x - q) then q + u * (x - q) else x
  have f1 : ∀ u x, 0 < s * (x - q) → f u x = q + u * (x - q) := fun u x h => if_pos h
  have f2 : ∀ u x, ¬ 0 < s * (x - q) → f u x = x := fun u x h => if_neg h
  have inv : ∀ u, 0 < u → ∀ x, f u⁻¹ (f u x) = x := by
    intro u hu x
    by_cases h : 0 < s * (x - q)
    · rw [f1 u x h, f1]
      · field_simp; ring
      · have := mul_pos hu h
        nlinarith
    · rw [f2 u x h, f2 _ x h]
  have m : ∀ u, Measurable (f u) := fun u =>
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  have inv' : ∀ x, f u (f u⁻¹ x) = x := by simpa using inv u⁻¹ (inv_pos.2 hu)
  let g : Equiv.Perm ℝ := ⟨f u, f u⁻¹, inv u hu, inv'⟩
  have c : ∀ u, 0 < u → ∀ g : Equiv.Perm ℝ, (∀ x, g x = f u x) →
      ∀ A, IsMeagre A → IsMeagre (g '' A) := by
    intro u hu g hg A hA
    refine cover _ ![(1, 0), (u, q - u * q), (1, 0)]
      (by intro i; fin_cases i <;> simp [hu.ne']) ?_ hA
    intro x
    rw [hg]
    by_cases h : 0 < s * (x - q)
    · exact ⟨1, by simp [f1 u x h]; ring⟩
    · exact ⟨0, by simp [f2 u x h]⟩
  exact ⟨g, isCat_of g (m u) (m u⁻¹) (c u hu g fun _ => rfl)
    (c u⁻¹ (inv_pos.2 hu) g.symm fun _ => rfl), f1 u, f2 u⟩

lemma part1 (C : Subgroup (Equiv.Perm ℝ)) (hC : (C : Set (Equiv.Perm ℝ)).Countable)
    (hn : ∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C) : C = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro c hc
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, c x ≠ x := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  apply Cardinal.not_countable_real
  refine ((hC.image fun c => c x).union (Set.countable_singleton x)).mono ?_
  intro t _
  by_cases ht : t = x
  · exact Or.inr ht
  · refine Or.inl ⟨_, hn _ (swap_cat (c x) t) c hc, ?_⟩
    simp [Equiv.swap_apply_of_ne_of_ne hx.symm (Ne.symm ht)]

lemma part2 (C : Subgroup (Equiv.Perm ℝ))
    (hQ : ∃ Q : Set (Equiv.Perm ℝ), Q.Countable ∧ ∀ c ∈ C, ∃ q ∈ Q, Gen fun x => c x = q x)
    (hn : ∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C) (c : Equiv.Perm ℝ) (hc : c ∈ C) :
    ∀ᶠ x in residual ℝ, c x = x := by
  obtain ⟨Q, hQc, hQ⟩ := hQ
  have key : ∀ (q : ℚ) (s : ℝ), ∀ᶠ x in residual ℝ, ¬ (0 < s * (c x - q) ∧ ¬ 0 < s * (x - q)) := by
    intro q s
    choose g hg g1 g2 using fun t : ℝ => scale_cat q (Real.exp t) (Real.exp_pos t) s
    choose k hk hk' using fun t : ℝ => hQ _ (hn _ (hg t) c hc)
    have : ¬ Function.Injective (fun t => (⟨k t, hk t⟩ : Q)) := by
      intro h
      have := hQc.to_subtype
      exact not_countable (α := ℝ) h.countable
    simp only [Function.Injective, not_forall] at this
    obtain ⟨a, b, hab, hne⟩ := this
    have hab : k a = k b := congrArg Subtype.val hab
    filter_upwards [gen_iff.1 (hk' a), gen_iff.1 (hk' b)] with x ha hb
    rintro ⟨h1, h2⟩
    rw [hab, ← hb] at ha
    have e : ∀ t, (g t)⁻¹ x = x := fun t => by
      rw [Equiv.Perm.inv_eq_iff_eq, g2 t x h2]
    simp only [Equiv.Perm.mul_apply, e, g1 _ _ h1] at ha
    have h3 : c x - q ≠ 0 := by
      intro h; simp [h] at h1
    have := mul_right_cancel₀ h3 (add_left_cancel ha)
    exact hne (Real.exp_injective this)
  have k1 := eventually_countable_forall.2 fun q => key q 1
  have k2 := eventually_countable_forall.2 fun q => key q (-1)
  filter_upwards [k1, k2] with x h1 h2
  rcases lt_trichotomy (c x) x with h | h | h
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    exact absurd ⟨by linarith, by linarith⟩ (h2 q)
  · exact h
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    exact absurd ⟨by linarith, by linarith⟩ (h1 q)

lemma part3 (ι : Type) [Countable ι] (P : ι → Set ℝ) (hP : ∀ i, BaireMeasurableSet (P i))
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hcov : Gen fun x => ∃ i, x ∈ P i)
    (hG : ∀ g ∈ G, ∀ i, ∃ j, Gen fun x => x ∈ g '' P i ↔ x ∈ P j) :
    ∃ i, (Gen fun x => x ∈ P i) ∧ ∀ g ∈ G, Gen fun x => x ∈ g '' P i ↔ x ∈ P i := by
  simp only [gen_iff] at *
  have hU : ∀ i, ∃ U : Set ℝ, IsOpen U ∧ ∀ᶠ x in residual ℝ, x ∈ P i ↔ x ∈ U := by
    intro i
    obtain ⟨U, hU, h⟩ := (hP i).residualEq_isOpen
    exact ⟨U, hU, h.mem_iff⟩
  choose U hUo hU using hU
  obtain ⟨x, -, ⟨i, hi⟩, hx⟩ := ex_of_gen (hcov.and (eventually_countable_forall.2 hU))
    isOpen_univ Set.univ_nonempty
  have hxU := (hx i).1 hi
  have hPi : ∀ᶠ x in residual ℝ, x ∈ P i := by
    by_cases hD : Dense (U i)
    · have : ∀ᶠ x in residual ℝ, x ∈ U i := residual_of_dense_open (hUo i) hD
      filter_upwards [this, hU i] with y h1 h2 using h2.2 h1
    exfalso
    obtain ⟨r, hr⟩ : ∃ r, r ∉ closure (U i) := by
      simpa [Dense] using hD
    obtain ⟨e1, he1, h1⟩ := Metric.isOpen_iff.1 (hUo i) x hxU
    obtain ⟨e2, he2, h2⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl r hr
    obtain ⟨d, hd0, hd1, hd2⟩ : ∃ d : ℝ, 0 < d ∧ 3 * d ≤ e1 ∧ d ≤ e2 :=
      ⟨min (e1 / 3) e2, by positivity, by linarith [min_le_left (e1 / 3) e2], min_le_right _ _⟩
    have b1 : ∀ y, |y - x| < 3 * d → y ∈ U i := fun y hy => h1 (by
      rw [Metric.mem_ball, Real.dist_eq]; linarith)
    have b2 : ∀ y, |y - r| < d → y ∉ U i := fun y hy hy' => h2 (by
      rw [Metric.mem_ball, Real.dist_eq]; linarith) (subset_closure hy')
    obtain ⟨g, hg, g1, g2, g3⟩ := flip_cat x (r - x) d (by
      intro y hy hy'
      refine b2 (y + (r - x)) ?_ (b1 _ (by linarith))
      convert hy using 2
      ring)
    obtain ⟨j, hj⟩ := hG g hg i
    have hinv := gen_comp (isCat_symm hg) (hU i)
    obtain ⟨y, hy, hy1, hy2⟩ := ex_of_gen (hj.and (hU i)) (U := Metric.ball (x + 2 * d) d)
      Metric.isOpen_ball ⟨_, Metric.mem_ball_self hd0⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have yU : y ∈ U i := b1 y (by rw [abs_lt]; constructor <;> linarith)
    have gy : g y = y := g3 y (by rw [abs_lt]; intro h; linarith [h.2]) (by
      intro h
      refine b2 y ?_ yU
      convert h using 2
      ring)
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hd i j hne) (hy2.2 yU) (hy1.1 ⟨y, hy2.2 yU, gy⟩)
    subst hij
    obtain ⟨z, hz, ⟨hz1, hz2⟩, hz3⟩ := ex_of_gen ((hj.and (hU i)).and hinv)
      (U := Metric.ball r d) Metric.isOpen_ball ⟨_, Metric.mem_ball_self hd0⟩
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have e : |z - (r - x) - x| < d := by convert hz using 2; ring
    have gz : g.symm z = z - (r - x) := by
      rw [Equiv.symm_apply_eq, g1 _ e]; ring
    rw [gz] at hz3
    have := hz3.2 (b1 _ (by linarith))
    exact b2 z hz (hz2.1 (hz1.1 ⟨_, this, by rw [g1 _ e]; ring⟩))
  refine ⟨i, hPi, fun g hg => ?_⟩
  filter_upwards [hPi, gen_comp (isCat_symm hg) hPi] with y h1 h2
  exact ⟨fun _ => h1, fun _ => ⟨_, h2, by simp⟩⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_244971.main := by
  refine ⟨G, fun g => Iff.rfl, fun C _ hC hn => part1 C hC hn, ?_, ?_, ?_⟩
  · intro C U _ hUG hC hcomm hprod
    have hb : C = ⊥ := by
      refine part1 C hC ?_
      intro g hg c hc
      obtain ⟨a, ha, u, hu, rfl⟩ := hprod g hg
      have : a * u * c * (a * u)⁻¹ = a * c * a⁻¹ := by
        rw [mul_assoc a u c, ← hcomm c hc u hu]
        group
      rw [this]
      exact C.mul_mem (C.mul_mem ha hc) (C.inv_mem ha)
    refine ⟨hb, le_antisymm hUG ?_⟩
    intro g hg
    obtain ⟨a, ha, u, hu, rfl⟩ := hprod g hg
    rw [hb, Subgroup.mem_bot] at ha
    simpa [ha] using hu
  · intro C _ hQ hn
    refine ⟨fun c hc => gen_iff.2 (part2 C hQ hn c hc), ?_⟩
    intro U hUG hprod g hg
    obtain ⟨c, hc, u, hu, h⟩ := hprod g hg
    refine ⟨u, hu, gen_iff.2 ?_⟩
    filter_upwards [gen_iff.1 h, gen_comp (hUG hu) (part2 C hQ hn c hc)] with x h1 h2
    rw [h1, h2]
  · intro ι _ P hP hd hcov hG
    exact part3 ι P hP hd hcov hG
