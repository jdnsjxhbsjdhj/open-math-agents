import OMAStatements.S_mo_47335

open OMA.S_mo_47335 Topology unitInterval

namespace W47335

/-! ### The seven point space -/

def le : Fin 7 → Fin 7 → Bool := fun x y =>
  x = y ∨ (y = 5 ∧ x ≠ 6) ∨ (y = 6 ∧ x ≠ 5) ∨ (y = 3 ∧ (x = 0 ∨ x = 1)) ∨ (y = 4 ∧ (x = 0 ∨ x = 2))

def X : Type := Fin 7

lemma le_trans' : ∀ x y z, le x y → le y z → le x z := by decide
lemma le_anti : ∀ x y, le x y → le y x → x = y := by decide
lemma le_refl' : ∀ x, le x x := by decide

instance : TopologicalSpace X where
  IsOpen s := ∀ x ∈ s, ∀ y, le y x → y ∈ s
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun s t hs ht x hx y h => ⟨hs x hx.1 y h, ht x hx.2 y h⟩
  isOpen_sUnion := fun S hS x ⟨s, hs, hx⟩ y h => ⟨s, hs, hS s hs x hx y h⟩

instance : Finite X := inferInstanceAs (Finite (Fin 7))

lemma open_iff (s : Set X) : IsOpen s ↔ ∀ x ∈ s, ∀ y, le y x → y ∈ s := Iff.rfl

def Dn (x : X) : Set X := {y | le y x}

lemma open_Dn (x : X) : IsOpen (Dn x) := fun y hy z hz => le_trans' z y x hz hy

lemma mono {f : X → X} (hf : Continuous f) {x y : X} (h : le x y) : le (f x) (f y) :=
  (open_iff _).1 ((open_Dn (f y)).preimage hf) y (le_refl' _) x h

lemma cont_of_mono {f : X → X} (h : ∀ x y, le x y → le (f x) (f y)) : Continuous f :=
  continuous_def.2 fun _ hs x hx y hy => hs (f x) hx (f y) (h y x hy)

instance : T0Space X := by
  refine ⟨fun x y h => ?_⟩
  exact le_anti x y ((h.mem_open_iff (open_Dn y)).2 (le_refl' y))
    ((h.mem_open_iff (open_Dn x)).1 (le_refl' x))

/-- Comparable maps are homotopic. -/
lemma homot (f g : C(X, X)) (h : ∀ x, le (f x) (g x)) : ContinuousMap.Homotopic g f := by
  classical
  refine ⟨⟨⟨fun p => if p.1 = 0 then g p.2 else f p.2, ?_⟩, fun x => by simp, fun x => by simp⟩⟩
  refine continuous_def.2 fun s hs => ?_
  have : (fun p : I × X => if p.1 = 0 then g p.2 else f p.2) ⁻¹' s =
      (Set.univ ×ˢ (g ⁻¹' s)) ∪ ({0}ᶜ ×ˢ (f ⁻¹' s)) := by
    ext ⟨t, x⟩
    by_cases ht : t = 0
    · simp [ht]
    · simp only [Set.mem_preimage, ht, if_false, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_compl_iff, Set.mem_singleton_iff, not_false_eq_true]
      exact ⟨Or.inr, fun h' => h'.elim (fun h' => hs _ h' _ (h x)) id⟩
  rw [this]
  exact (isOpen_univ.prod (hs.preimage g.continuous)).union
    (isOpen_compl_singleton.prod (hs.preimage f.continuous))

def r0 : Fin 7 → Fin 7 := ![0, 3, 4, 3, 4, 5, 6]

lemma r0_mono : ∀ x y, le x y → le (r0 x) (r0 y) := by decide
lemma r0_ge : ∀ x, le x (r0 x) := by decide
lemma r0_ge0 : ∀ x, le 0 (r0 x) := by decide

instance contr : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  let r : C(X, X) := ⟨r0, cont_of_mono r0_mono⟩
  exact ⟨(0 : Fin 7), (homot (ContinuousMap.id X) r r0_ge).symm.trans
    (homot (ContinuousMap.const X (0 : Fin 7)) r r0_ge0)⟩

lemma min_fix : ∀ x v : Fin 7, x = 0 ∨ x = 1 ∨ x = 2 → le v x → v = x := by decide
lemma fix3 : ∀ v : Fin 7, le 0 v → le 1 v → le v 3 → v = 3 := by decide
lemma fix4 : ∀ v : Fin 7, le 0 v → le 2 v → le v 4 → v = 4 := by decide
lemma fix5 : ∀ v : Fin 7, le 3 v → le 4 v → le v 5 → v = 5 := by decide
lemma fix6 : ∀ v : Fin 7, le 3 v → le 4 v → le v 6 → v = 6 := by decide

/-- A continuous map below the identity is the identity. -/
lemma rigid {f : X → X} (hf : Continuous f) (h : ∀ x, le (f x) x) (x : X) : f x = x := by
  have m := fun x y h => mono hf (x := x) (y := y) h
  have h0 : f (0 : Fin 7) = (0 : Fin 7) := min_fix 0 _ (by decide) (h _)
  have h1 : f (1 : Fin 7) = (1 : Fin 7) := min_fix 1 _ (by decide) (h _)
  have h2 : f (2 : Fin 7) = (2 : Fin 7) := min_fix 2 _ (by decide) (h _)
  have h3 : f (3 : Fin 7) = (3 : Fin 7) := fix3 _ (h0 ▸ m (0 : Fin 7) (3 : Fin 7) (by decide))
    (h1 ▸ m (1 : Fin 7) (3 : Fin 7) (by decide)) (h _)
  have h4 : f (4 : Fin 7) = (4 : Fin 7) := fix4 _ (h0 ▸ m (0 : Fin 7) (4 : Fin 7) (by decide))
    (h2 ▸ m (2 : Fin 7) (4 : Fin 7) (by decide)) (h _)
  have h5 : f (5 : Fin 7) = (5 : Fin 7) := fix5 _ (h3 ▸ m (3 : Fin 7) (5 : Fin 7) (by decide))
    (h4 ▸ m (4 : Fin 7) (5 : Fin 7) (by decide)) (h _)
  have h6 : f (6 : Fin 7) = (6 : Fin 7) := fix6 _ (h3 ▸ m (3 : Fin 7) (6 : Fin 7) (by decide))
    (h4 ▸ m (4 : Fin 7) (6 : Fin 7) (by decide)) (h _)
  change Fin 7 at x
  fin_cases x
  exacts [h0, h1, h2, h3, h4, h5, h6]

lemma cases_e : ∀ e : Fin 7, (le e 5 ∧ le e 6) ∨ e = 5 ∨ e = 6 := by decide
lemma no_top : ∀ v : Fin 7, le 6 v → le 5 v → False := by decide

/-- There is no product with a strict unit. -/
lemma no_unital (μ : X → X → X) (h1 : ∀ y, Continuous fun x => μ x y) (h2 : ∀ x, Continuous (μ x))
    (e : X) (he : ∀ x, μ x e = x) (he' : ∀ x, μ e x = x) : False := by
  have top : ∀ t : X, le (3 : Fin 7) t → (3 : Fin 7) ≠ t → e = t → False := by
    intro t h3 hne het
    subst het
    have h4 : ∀ x, μ x (3 : Fin 7) = x := rigid (h1 _) fun x => by
      have := mono (h2 x) h3
      rwa [he] at this
    exact hne ((he' (3 : Fin 7)).symm.trans (h4 e))
  rcases cases_e e with ⟨h5, h6⟩ | h | h
  · refine no_top (μ (6 : Fin 7) (5 : Fin 7)) ?_ ?_
    · have := mono (h2 (6 : Fin 7)) h5
      have e1 := he (6 : Fin 7)
      rwa [e1] at this
    · have := mono (h1 (5 : Fin 7)) h6
      have e1 := he' (5 : Fin 7)
      rwa [e1] at this
  · exact top (5 : Fin 7) (by decide) (by decide) h
  · exact top (6 : Fin 7) (by decide) (by decide) h

/-! ### Consequences of an action -/

section action
variable {n : ℕ} {Z : Type} [TopologicalSpace Z] (θ : CubesAction n Z)

/-- A single cube, homothetic to the unit cube with ratio `l`; the corner is `s (1 - l)`. -/
def hom (n : ℕ) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (l : Set.Ioc (0 : ℝ) 1) : Cubes n Unit :=
  ⟨fun _ => (fun _ => s * (1 - l), fun _ => l), fun _ _ => by
    obtain ⟨l, h1, h2⟩ := l
    refine ⟨mul_nonneg hs.1 (by simpa using h2), h1, ?_⟩
    dsimp only
    nlinarith [hs.1, hs.2], fun j k h => absurd rfl h⟩

lemma hom_cont (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) : Continuous (hom n s hs) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

lemma hom_one (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) : hom n s hs ⟨1, by norm_num, le_rfl⟩ = Cubes.unit n := by
  apply Subtype.ext
  funext u
  simp [hom, Cubes.unit]

def Fixes (c : Cubes n Unit) : Prop := ∀ x, θ.act Unit c (fun _ => x) = x

def mulI (l m : Set.Ioc (0 : ℝ) 1) : Set.Ioc (0 : ℝ) 1 :=
  ⟨l * m, mul_pos l.2.1 m.2.1, mul_le_one₀ l.2.2 m.2.1.le m.2.2⟩

lemma fixes_mul {s : ℝ} {hs : 0 ≤ s ∧ s ≤ 1} {l m : Set.Ioc (0 : ℝ) 1} (hl : Fixes θ (hom n s hs l))
    (hm : Fixes θ (hom n s hs m)) : Fixes θ (hom n s hs (mulI l m)) := by
  intro x
  let ρ : Unit ≃ (Σ _ : Unit, Unit) := ⟨fun _ => ⟨(), ()⟩, fun _ => (), fun _ => rfl, fun _ => rfl⟩
  have e : hom n s hs (mulI l m) = ((hom n s hs l).comp fun _ => hom n s hs m).relabel ρ := by
    apply Subtype.ext
    funext u
    refine Prod.ext ?_ rfl
    funext i
    change s * (1 - (l : ℝ) * m) = s * (1 - l) + l * (s * (1 - m))
    ring
  rw [e, θ.act_relabel Unit _ ρ _ (fun _ => x),
    θ.act_comp Unit (fun _ => Unit) _ _ (fun _ _ => x)]
  simp only [hm x, hl x]

/-- Cubes on at most one index, all equal to the unit cube. -/
def full (n : ℕ) (K : Type) [Subsingleton K] : Cubes n K :=
  ⟨fun _ => (fun _ => 0, fun _ => 1), fun _ _ => by norm_num, fun j k h => absurd (Subsingleton.elim j k) h⟩

/-- The base point. -/
def pt : Z := θ.act Empty (full n Empty) Empty.elim

lemma drop (c : Cubes n Bool) (j₀ : Bool) (x : Z) :
    θ.act Bool c (fun j => if j = j₀ then x else pt θ) =
      θ.act Unit ⟨fun _ => c.1 j₀, fun _ i => c.2.1 j₀ i, fun j k h => absurd rfl h⟩ (fun _ => x) := by
  let K : Bool → Type := fun j => {_u : Unit // j = j₀}
  haveI : ∀ j, Subsingleton (K j) := fun j => ⟨fun a b => Subtype.ext rfl⟩
  haveI : ∀ j, Finite (K j) := fun j => inferInstance
  have hK : ∀ j, θ.act (K j) (full n (K j)) (fun _ => x) = if j = j₀ then x else pt θ := by
    intro j
    split_ifs with h
    · let ρ : K j ≃ Unit := ⟨fun _ => (), fun _ => ⟨(), h⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩
      have := θ.act_relabel (K j) Unit ρ (Cubes.unit n) (fun _ => x)
      rw [θ.act_unit] at this
      exact this
    · let ρ : K j ≃ Empty := ⟨fun u => (h u.2).elim, Empty.elim, fun u => (h u.2).elim, fun u => u.elim⟩
      have := θ.act_relabel (K j) Empty ρ (full n Empty) Empty.elim
      rw [pt, ← this]
      congr 1
      funext u
      exact (h u.2).elim
  have h1 := θ.act_comp Bool K c (fun j => full n (K j)) (fun _ _ => x)
  simp only [hK] at h1
  rw [← h1]
  let ρ : Unit ≃ (Σ j, K j) := ⟨fun _ => ⟨j₀, (), rfl⟩, fun _ => (), fun _ => rfl, by
    rintro ⟨j, u, rfl⟩; rfl⟩
  rw [← θ.act_relabel Unit _ ρ _ (fun _ => x)]
  congr 1
  apply Subtype.ext
  funext u
  refine Prod.ext ?_ ?_ <;> funext i
  · change (c.1 j₀).1 i + (c.1 j₀).2 i * 0 = (c.1 j₀).1 i
    ring
  · change (c.1 j₀).2 i * 1 = (c.1 j₀).2 i
    ring

end action

/-- On the seven point space small homotheties act trivially. -/
lemma small {n : ℕ} (θ : CubesAction n X) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    ∀ᶠ l in 𝓝 (⟨1, by norm_num, le_rfl⟩ : Set.Ioc (0 : ℝ) 1), Fixes θ (hom n s hs l) := by
  have h1 : ∀ x : X, ∀ᶠ l in 𝓝 (⟨1, by norm_num, le_rfl⟩ : Set.Ioc (0 : ℝ) 1),
      θ.act Unit (hom n s hs l) (fun _ => x) ∈ Dn x := by
    intro x
    have hc : Continuous fun l => θ.act Unit (hom n s hs l) (fun _ => x) :=
      (θ.continuous_act Unit).comp ((hom_cont s hs).prodMk continuous_const)
    refine hc.continuousAt.eventually ((open_Dn x).mem_nhds ?_)
    have e : θ.act Unit (hom n s hs ⟨1, by norm_num, le_rfl⟩) (fun _ => x) = x := by
      rw [hom_one, θ.act_unit]
    have e2 : θ.act Unit (hom n s hs ⟨1, by norm_num, le_rfl⟩) (fun _ => x) ∈ Dn x := by
      rw [e]; exact le_refl' x
    exact e2
  filter_upwards [Filter.eventually_all.2 h1] with l hl
  refine rigid (f := fun x => θ.act Unit (hom n s hs l) (fun _ => x)) ?_ hl
  exact (θ.continuous_act Unit).comp (continuous_const.prodMk (continuous_pi fun _ => continuous_id))

theorem no_action {n : ℕ} (hn : 1 ≤ n) (θ : CubesAction n X) : False := by
  have h0 := small θ 0 ⟨le_rfl, zero_le_one⟩
  have h1 := small θ 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ : ∃ l : Set.Ioc (0 : ℝ) 1, (Fixes θ (hom n 0 ⟨le_rfl, zero_le_one⟩ l) ∧
      Fixes θ (hom n 1 ⟨zero_le_one, le_rfl⟩ l)) ∧ (l : ℝ) < 1 := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (h0.and h1)
    have h2 : 0 < 1 - min (ε / 2) (1 / 2) := by
      have := min_le_right (ε / 2) (1 / 2 : ℝ); linarith
    have h3 : 0 < min (ε / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
    refine ⟨⟨1 - min (ε / 2) (1 / 2), h2, by linarith⟩, hb ?_, by simpa using h3⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have : |1 - min (ε / 2) (1 / 2) - 1| = min (ε / 2) (1 / 2 : ℝ) := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [this]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hpow : ∀ k : ℕ, ∃ m : Set.Ioc (0 : ℝ) 1, (m : ℝ) = (l : ℝ) ^ (k + 1) ∧
      Fixes θ (hom n 0 ⟨le_rfl, zero_le_one⟩ m) ∧ Fixes θ (hom n 1 ⟨zero_le_one, le_rfl⟩ m) := by
    intro k
    induction k with
    | zero => exact ⟨l, by simp, hl0, hl1⟩
    | succ k ih =>
      obtain ⟨m, hm, h1, h2⟩ := ih
      exact ⟨mulI m l, by rw [pow_succ, ← hm]; rfl, fixes_mul θ h1 hl0, fixes_mul θ h2 hl1⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hl
  obtain ⟨m, hm, hm0, hm1⟩ := hpow k
  have hm2 : (m : ℝ) ≤ 1 / 2 := by
    rw [hm, pow_succ]
    have := pow_pos l.2.1 k
    nlinarith [l.2.2, l.2.1]
  let a := hom n 0 ⟨le_rfl, zero_le_one⟩ m
  let b := hom n 1 ⟨zero_le_one, le_rfl⟩ m
  let c : Cubes n Bool := ⟨fun j => if j = true then a.1 () else b.1 (), by
      intro j i
      cases j
      · exact b.2.1 () i
      · exact a.2.1 () i, by
      have key : (0 : ℝ) * (1 - m) + m ≤ 1 * (1 - m) := by linarith
      intro j k h
      refine ⟨⟨0, hn⟩, ?_⟩
      cases j <;> cases k
      · exact absurd rfl h
      · exact Or.inr key
      · exact Or.inl key
      · exact absurd rfl h⟩
  let μ : X → X → X := fun x y => θ.act Bool c (fun j => if j = true then x else y)
  have hc : ∀ g : X → Bool → X, (∀ j, Continuous fun x => g x j) →
      Continuous fun x => θ.act Bool c (g x) := fun g hg =>
    (θ.continuous_act Bool).comp (continuous_const.prodMk (continuous_pi hg))
  refine no_unital μ ?_ ?_ (pt θ) ?_ ?_
  · intro y
    refine hc _ fun j => ?_
    cases j <;> simp <;> fun_prop
  · intro x
    refine hc _ fun j => ?_
    cases j <;> simp <;> fun_prop
  · intro x
    exact (drop θ c true x).trans (hm0 x)
  · intro y
    have h2 : (fun j : Bool => if j = true then pt θ else y) = fun j => if j = false then y else pt θ := by
      funext j; cases j <;> rfl
    change θ.act Bool c _ = y
    rw [h2]
    exact (drop θ c false y).trans (hm1 y)

/-! ### Loop spaces -/

section loops
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}

/-- The open box of the cube `j`. -/
def Ob {J : Type} (c : Cubes n J) (j : J) : Set (Fin n → I) :=
  {t | ∀ i, (c.1 j).1 i < t i ∧ (t i : ℝ) < (c.1 j).1 i + (c.1 j).2 i}

/-- The inverse of the cube `j`, extended by projection to the unit cube. -/
noncomputable def back {J : Type} (c : Cubes n J) (j : J) (t : Fin n → I) : Fin n → I :=
  fun i => Set.projIcc 0 1 zero_le_one (((t i : ℝ) - (c.1 j).1 i) / (c.1 j).2 i)

lemma back_out {J : Type} (c : Cubes n J) (j : J) (t : Fin n → I) (h : t ∉ Ob c j)
    (f : GenLoop (Fin n) Y y) : f (back c j t) = y := by
  apply f.2
  simp only [Ob, Set.mem_setOf_eq, not_forall, not_and_or, not_lt] at h
  obtain ⟨i, hi⟩ := h
  have hr := (c.2.1 j i).2.1
  refine ⟨i, hi.imp (fun hi => ?_) (fun hi => ?_)⟩
  · exact Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  · exact Set.projIcc_of_right_le _ ((one_le_div hr).2 (by linarith))

lemma Ob_disj {J : Type} (c : Cubes n J) {j k : J} {t : Fin n → I} (hj : t ∈ Ob c j)
    (hk : ∀ i, (c.1 k).1 i ≤ t i ∧ (t i : ℝ) ≤ (c.1 k).1 i + (c.1 k).2 i) : j = k := by
  by_contra h
  obtain ⟨i, hi⟩ := c.2.2 j k h
  have h1 := hj i
  have h2 := hk i
  rcases hi with hi | hi <;> linarith

open Classical in
/-- The action on loops, pointwise. -/
noncomputable def Φ {J : Type} (c : Cubes n J) (f : J → GenLoop (Fin n) Y y) (t : Fin n → I) : Y :=
  if h : ∃ j, t ∈ Ob c j then f h.choose (back c h.choose t) else y

lemma Φ_in {J : Type} (c : Cubes n J) (f : J → GenLoop (Fin n) Y y) {t : Fin n → I} {j : J}
    (h : t ∈ Ob c j) : Φ c f t = f j (back c j t) := by
  have h' : ∃ j, t ∈ Ob c j := ⟨j, h⟩
  rw [Φ, dif_pos h', Ob_disj c h'.choose_spec fun i => ⟨(h i).1.le, (h i).2.le⟩]

lemma Φ_out {J : Type} (c : Cubes n J) (f : J → GenLoop (Fin n) Y y) {t : Fin n → I}
    (h : ∀ j, t ∉ Ob c j) : Φ c f t = y := by
  rw [Φ, dif_neg (by simpa using h)]

lemma cont_a {J : Type} (j : J) (i : Fin n) : Continuous fun c : Cubes n J => (c.1 j).1 i :=
  (continuous_apply i).comp (continuous_fst.comp ((continuous_apply j).comp continuous_subtype_val))

lemma cont_r {J : Type} (j : J) (i : Fin n) : Continuous fun c : Cubes n J => (c.1 j).2 i :=
  (continuous_apply i).comp (continuous_snd.comp ((continuous_apply j).comp continuous_subtype_val))

lemma Φ_cont (J : Type) [Finite J] : Continuous fun p : (Cubes n J × (J → GenLoop (Fin n) Y y)) ×
    (Fin n → I) => Φ p.1.1 p.1.2 p.2 := by
  let S := (Cubes n J × (J → GenLoop (Fin n) Y y)) × (Fin n → I)
  have ct : ∀ i, Continuous fun p : S => ((p.2 i : I) : ℝ) := fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have ca : ∀ j i, Continuous fun p : S => (p.1.1.1 j).1 i := fun j i =>
    (cont_a j i).comp (continuous_fst.comp continuous_fst)
  have cr : ∀ j i, Continuous fun p : S => (p.1.1.1 j).2 i := fun j i =>
    (cont_r j i).comp (continuous_fst.comp continuous_fst)
  let C : Option J → Set S := fun o => match o with
    | none => {p | ∀ j, p.2 ∉ Ob p.1.1 j}
    | some j => {p | ∀ i, (p.1.1.1 j).1 i ≤ p.2 i ∧ (p.2 i : ℝ) ≤ (p.1.1.1 j).1 i + (p.1.1.1 j).2 i}
  have hC : ∀ o, IsClosed (C o) := by
    intro o
    cases o with
    | none =>
      change IsClosed {p : S | ∀ j, p.2 ∉ Ob p.1.1 j}
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun j => ?_
      rw [← isOpen_compl_iff]
      have : {p : S | p.2 ∉ Ob p.1.1 j}ᶜ = ⋂ i, ({p : S | (p.1.1.1 j).1 i < p.2 i} ∩
          {p : S | (p.2 i : ℝ) < (p.1.1.1 j).1 i + (p.1.1.1 j).2 i}) := by
        ext p; simp [Ob]
      rw [this]
      exact isOpen_iInter_of_finite fun i => (isOpen_lt (ca j i) (ct i)).inter
        (isOpen_lt (ct i) ((ca j i).add (cr j i)))
    | some j =>
      change IsClosed {p : S | ∀ i, _ ∧ _}
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => (isClosed_le (ca j i) (ct i)).inter
        (isClosed_le (ct i) ((ca j i).add (cr j i)))
  refine (locallyFinite_of_finite C).continuous ?_ hC ?_
  · rw [Set.eq_univ_iff_forall]
    intro p
    by_cases h : ∃ j, p.2 ∈ Ob p.1.1 j
    · obtain ⟨j, hj⟩ := h
      exact Set.mem_iUnion.2 ⟨some j, fun i => ⟨(hj i).1.le, (hj i).2.le⟩⟩
    · exact Set.mem_iUnion.2 ⟨none, by simpa [C] using h⟩
  · intro o
    cases o with
    | none => exact continuousOn_const.congr fun p hp => Φ_out _ _ hp
    | some j =>
      have h1 : Continuous fun p : S => (p.1.2 j).1 (back p.1.1 j p.2) := by
        have h2 : Continuous fun p : S => back p.1.1 j p.2 :=
          continuous_pi fun i => continuous_projIcc.comp
            (((ct i).sub (ca j i)).div (cr j i) fun p => (p.1.1.2.1 j i).2.1.ne')
        have h3 : Continuous fun p : S => (p.1.2 j).1 :=
          continuous_subtype_val.comp ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
        exact h3.eval h2
      refine h1.continuousOn.congr fun p hp => ?_
      by_cases h : ∃ k, p.2 ∈ Ob p.1.1 k
      · obtain ⟨k, hk⟩ := h
        obtain rfl := Ob_disj _ hk hp
        exact Φ_in _ _ hk
      · push Not at h
        change Φ _ _ _ = _
        rw [Φ_out _ _ h]
        exact (back_out _ j _ (h j) _).symm

/-- The action on loops. -/
noncomputable def actL (J : Type) [Finite J] (c : Cubes n J) (f : J → GenLoop (Fin n) Y y) :
    GenLoop (Fin n) Y y :=
  ⟨⟨Φ c f, (Φ_cont J).comp (continuous_const.prodMk continuous_id :
      Continuous fun t : Fin n → I => ((c, f), t))⟩, by
    rintro t ⟨i, hi⟩
    refine Φ_out c f fun j hj => ?_
    have h1 := hj i
    have h2 := c.2.1 j i
    rcases hi with hi | hi <;> rw [hi] at h1
    · have : ((0 : I) : ℝ) = 0 := rfl
      linarith
    · have : ((1 : I) : ℝ) = 1 := rfl
      linarith⟩

lemma actL_apply (J : Type) [Finite J] (c : Cubes n J) (f : J → GenLoop (Fin n) Y y) (t) :
    actL J c f t = Φ c f t := rfl

lemma back_val {J : Type} (c : Cubes n J) (j : J) {t : Fin n → I} (h : t ∈ Ob c j) (i : Fin n) :
    ((back c j t i : I) : ℝ) = ((t i : ℝ) - (c.1 j).1 i) / (c.1 j).2 i := by
  have hr := (c.2.1 j i).2.1
  have := h i
  rw [back, Set.projIcc_of_mem zero_le_one (x := ((t i : ℝ) - (c.1 j).1 i) / (c.1 j).2 i)
    ⟨div_nonneg (by linarith) hr.le, (div_le_one hr).2 (by linarith)⟩]

lemma Ob_comp {J : Type} {K : J → Type} (c : Cubes n J) (d : ∀ j, Cubes n (K j)) (j : J) (k : K j)
    (t : Fin n → I) : t ∈ Ob (c.comp d) ⟨j, k⟩ ↔ t ∈ Ob c j ∧ back c j t ∈ Ob (d j) k := by
  have key : ∀ i, ((c.comp d).1 ⟨j, k⟩).1 i = (c.1 j).1 i + (c.1 j).2 i * ((d j).1 k).1 i ∧
    ((c.comp d).1 ⟨j, k⟩).2 i = (c.1 j).2 i * ((d j).1 k).2 i := fun i => ⟨rfl, rfl⟩
  constructor
  · intro h
    have h1 : t ∈ Ob c j := by
      intro i
      have h2 := h i
      rw [(key i).1, (key i).2] at h2
      obtain ⟨-, a2, -⟩ := c.2.1 j i
      obtain ⟨b1, b2, b3⟩ := (d j).2.1 k i
      constructor <;> nlinarith
    refine ⟨h1, fun i => ?_⟩
    have h2 := h i
    rw [(key i).1, (key i).2] at h2
    obtain ⟨-, a2, -⟩ := c.2.1 j i
    rw [back_val c j h1, lt_div_iff₀ a2, div_lt_iff₀ a2]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩ i
    have h3 := h2 i
    obtain ⟨-, a2, -⟩ := c.2.1 j i
    rw [back_val c j h1, lt_div_iff₀ a2, div_lt_iff₀ a2] at h3
    rw [(key i).1, (key i).2]
    constructor <;> nlinarith

noncomputable def loopAction : CubesAction n (GenLoop (Fin n) Y y) where
  act := fun J _ c f => actL J c f
  continuous_act := fun J _ => by
    refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.curry ⟨_, Φ_cont (n := n) (y := y) J⟩).continuous
  act_unit := fun f => by
    apply GenLoop.ext
    intro t
    rw [actL_apply]
    by_cases h : t ∈ Ob (Cubes.unit n) ()
    · rw [Φ_in _ _ h]
      congr 1
      funext i
      apply Subtype.ext
      rw [back_val _ _ h]
      simp [Cubes.unit]
    · rw [Φ_out _ _ fun _ => h]
      refine (Eq.trans ?_ (back_out _ _ t h f)).symm
      congr 1
      funext i
      simp [back, Cubes.unit]
  act_relabel := fun J J' _ _ ρ c f => by
    apply GenLoop.ext
    intro t
    rw [actL_apply, actL_apply]
    by_cases h : ∃ j, t ∈ Ob c j
    · obtain ⟨j, hj⟩ := h
      obtain ⟨k, rfl⟩ := ρ.surjective j
      rw [Φ_in c f hj, Φ_in (c.relabel ρ) _ (j := k) hj]
      rfl
    · push Not at h
      rw [Φ_out c f h, Φ_out (c.relabel ρ) _ fun k => h (ρ k)]
  act_comp := fun J _ K _ c d f => by
    apply GenLoop.ext
    intro t
    rw [actL_apply, actL_apply]
    by_cases h : ∃ j, t ∈ Ob c j
    · obtain ⟨j, hj⟩ := h
      rw [Φ_in c _ hj, actL_apply]
      by_cases h' : ∃ k, back c j t ∈ Ob (d j) k
      · obtain ⟨k, hk⟩ := h'
        have hjk := (Ob_comp c d j k t).2 ⟨hj, hk⟩
        rw [Φ_in _ _ hk, Φ_in _ _ hjk]
        congr 1
        funext i
        apply Subtype.ext
        rw [back_val _ _ hk, back_val _ _ hjk, back_val _ _ hj]
        change ((t i : ℝ) - ((c.1 j).1 i + (c.1 j).2 i * ((d j).1 k).1 i)) /
          ((c.1 j).2 i * ((d j).1 k).2 i) = _
        have a2 := (c.2.1 j i).2.1.ne'
        have b2 := ((d j).2.1 k i).2.1.ne'
        field_simp
        ring
      · push Not at h'
        rw [Φ_out _ _ h', Φ_out]
        rintro ⟨j', k'⟩ hp
        obtain ⟨h1, h2⟩ := (Ob_comp c d j' k' t).1 hp
        obtain rfl := Ob_disj c h1 fun i => ⟨(hj i).1.le, (hj i).2.le⟩
        exact h' k' h2
    · push Not at h
      rw [Φ_out c _ h, Φ_out]
      rintro ⟨j', k'⟩ hp
      exact h j' ((Ob_comp c d j' k' t).1 hp).1

end loops

end W47335

open W47335 in
theorem OMA.solution : type_of% @OMA.S_mo_47335.main := by
  refine ⟨fun n Y _ y => ⟨loopAction⟩, X, inferInstance, ?_, inferInstance, contr, ?_,
    fun n hn => ⟨no_action hn⟩⟩
  · exact (Nat.card_eq_fintype_card (α := Fin 7)).trans (Fintype.card_fin 7)
  · intro n
    haveI : Subsingleton (GenLoop (Fin n) Unit ()) := ⟨fun a b => GenLoop.ext _ _ fun _ => rfl⟩
    haveI : Unique (GenLoop (Fin n) Unit ()) := ⟨⟨GenLoop.const⟩, fun a => Subsingleton.elim _ _⟩
    exact ContractibleSpace.hequiv _ _
