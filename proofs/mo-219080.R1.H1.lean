import OMAReductions.R_mo_219080_R1
import Mathlib

-- Step mo-219080.R1.H1: hypothesis H1 of reduction mo-219080.R1 (Jordan-Brouwer separation)
-- Credit: @TataSatyaPratheek
-- Idea: Jordan-Brouwer separation by top-degree Alexander duality mod 2 for a neighbourhood retract.
-- Own cubical singular homology mod 2 in predicate form (Massey, Singular Homology Theory, Ch. II; Hatcher,
-- Algebraic Topology, 2.1): homotopy invariance, subdivision, excision, Mayer-Vietoris. Local homology of R^N,
-- Hatcher Lemma 3.27 mod 2 (vanishing above the dimension, detection by points, fundamental class of a compact
-- manifold), neighbourhood retraction of a compact manifold in R^N (Dold, Lectures on Algebraic Topology, IV.8),
-- and the linking argument: the class of M in the complement of a point is a locally constant two-valued
-- invariant that is not constant and that separates any two components (Hatcher 2B.1 / 3.44, top degree).
-- Mathlib has no excision, Mayer-Vietoris, degree theory or duality for singular homology; all of it is built here.

/-!
L1_Cube: mod 2 cubical singular chains (own development).
Mathematical source: W. S. Massey, Singular Homology Theory, Ch. II (cubical singular homology).
Cubes are arbitrary maps on the Hilbert cube `Q = ℕ → [0,1]`; a cube of degree `k` is a continuous map that
depends only on the first `k` coordinates. Chains are finitely supported `ZMod 2`-combinations of cubes.
-/

namespace OMA.JB

/-- The parameter cube. -/
abbrev Q : Type := ℕ → unitInterval

/-- Mod 2 chains on arbitrary maps `Q → X`. -/
abbrev Ch (X : Type) : Type := (Q → X) →₀ ZMod 2

/-- The coordinate submodule of chains supported in a set of cubes. -/
abbrev Sup {X : Type} (s : Set (Q → X)) : Submodule (ZMod 2) (Ch X) :=
  Finsupp.supported (ZMod 2) (ZMod 2) s

lemma add_self_ch {X : Type} (c : Ch X) : c + c = 0 := ZModModule.add_self c

/-- The operator on chains induced by a map of cubes. -/
noncomputable def gm {X Y : Type} (F : (Q → X) → (Q → Y)) : Ch X →ₗ[ZMod 2] Ch Y :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) F

lemma gm_single {X Y : Type} (F : (Q → X) → (Q → Y)) (σ : Q → X) (a : ZMod 2) :
    gm F (Finsupp.single σ a) = Finsupp.single (F σ) a :=
  Finsupp.mapDomain_single

lemma gm_gm {X Y Z : Type} (F : (Q → X) → (Q → Y)) (G : (Q → Y) → (Q → Z)) (c : Ch X) :
    gm G (gm F c) = gm (G ∘ F) c :=
  Finsupp.mapDomain_comp.symm

lemma gm_id {X : Type} (c : Ch X) : gm (fun σ : Q → X => σ) c = c :=
  Finsupp.mapDomain_id

lemma gm_congr {X Y : Type} {F G : (Q → X) → (Q → Y)} {s : Set (Q → X)} (h : ∀ σ ∈ s, F σ = G σ)
    {c : Ch X} (hc : c ∈ Sup s) : gm F c = gm G c :=
  Finsupp.mapDomain_congr fun σ hσ => h σ (hc hσ)

/-- A linear operator that sends the generators in `s` into `Sup t` sends `Sup s` into `Sup t`. -/
lemma lin_mem {X Y : Type} (L : Ch X →ₗ[ZMod 2] Ch Y) {s : Set (Q → X)} {t : Set (Q → Y)}
    (h : ∀ σ ∈ s, L (Finsupp.single σ 1) ∈ Sup t) {c : Ch X} (hc : c ∈ Sup s) : L c ∈ Sup t := by
  have h1 : Sup s ≤ (Sup t).comap L := by
    show Finsupp.supported (ZMod 2) (ZMod 2) s ≤ _
    rw [Finsupp.supported_eq_span_single]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact h σ hσ
  exact h1 hc

lemma single_mem {X : Type} {s : Set (Q → X)} {σ : Q → X} (h : σ ∈ s) (a : ZMod 2) :
    Finsupp.single σ a ∈ Sup s :=
  Finsupp.single_mem_supported (ZMod 2) a h

lemma gm_mem {X Y : Type} {F : (Q → X) → (Q → Y)} {s : Set (Q → X)} {t : Set (Q → Y)}
    (h : ∀ σ ∈ s, F σ ∈ t) {c : Ch X} (hc : c ∈ Sup s) : gm F c ∈ Sup t :=
  lin_mem (gm F) (fun σ hσ => by rw [gm_single]; exact single_mem (h σ hσ) 1) hc

lemma sup_mono {X : Type} {s t : Set (Q → X)} (h : s ⊆ t) {c : Ch X} (hc : c ∈ Sup s) : c ∈ Sup t :=
  Finsupp.supported_mono h hc

/-! ### Coordinate insertion and faces -/

/-- Insert the value `a` at position `i`, shifting the later coordinates up. -/
def ins (i : ℕ) (a : unitInterval) (x : Q) : Q :=
  fun m => if m < i then x m else if m = i then a else x (m - 1)

lemma continuous_ins (i : ℕ) (a : unitInterval) : Continuous (ins i a) := by
  refine continuous_pi fun m => ?_
  simp only [ins]
  split_ifs
  · exact continuous_apply m
  · exact continuous_const
  · exact continuous_apply (m - 1)

lemma ins_ins {i j : ℕ} (h : i ≤ j) (a b : unitInterval) (x : Q) :
    ins (j + 1) b (ins i a x) = ins i a (ins j b x) := by
  funext m
  simp only [ins]
  split_ifs <;> first | rfl | omega

lemma update_ins (j : ℕ) (a b : unitInterval) (x : Q) :
    Function.update (ins j a x) j b = ins j b x := by
  funext m
  simp only [ins, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma ins_update_lt {i j : ℕ} (h : i < j) (a b : unitInterval) (x : Q) :
    ins i a (Function.update x (j - 1) b) = Function.update (ins i a x) j b := by
  funext m
  simp only [ins, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma ins_update_gt {i j : ℕ} (h : j < i) (a b : unitInterval) (x : Q) :
    ins i a (Function.update x j b) = Function.update (ins i a x) j b := by
  funext m
  simp only [ins, Function.update_apply]
  split_ifs <;> first | rfl | omega

/-- Precomposition with a self-map of the parameter cube. -/
noncomputable def pre {X : Type} (g : Q → Q) : Ch X →ₗ[ZMod 2] Ch X :=
  gm (fun σ => σ ∘ g)

lemma pre_single {X : Type} (g : Q → Q) (σ : Q → X) (a : ZMod 2) :
    pre g (Finsupp.single σ a) = Finsupp.single (σ ∘ g) a :=
  gm_single _ σ a

lemma pre_pre {X : Type} (g h : Q → Q) (c : Ch X) : pre g (pre h c) = pre (h ∘ g) c :=
  gm_gm _ _ c

lemma pre_gm {X Y : Type} (g : Q → Q) (f : X → Y) (c : Ch X) :
    pre g (gm (fun σ => f ∘ σ) c) = gm (fun σ => f ∘ σ) (pre g c) := by
  unfold pre
  rw [gm_gm, gm_gm]
  rfl

/-- The sum of the two faces in direction `i`. -/
noncomputable def fc {X : Type} (i : ℕ) : Ch X →ₗ[ZMod 2] Ch X :=
  pre (ins i 0) + pre (ins i 1)

/-- The boundary of chains of degree `k`. -/
noncomputable def bd {X : Type} (k : ℕ) : Ch X →ₗ[ZMod 2] Ch X :=
  ∑ i ∈ Finset.range k, fc i

lemma pre_ins_comm {X : Type} {i j : ℕ} (h : i ≤ j) (a b : unitInterval) (c : Ch X) :
    pre (ins i a) (pre (ins (j + 1) b) c) = pre (ins j b) (pre (ins i a) c) := by
  rw [pre_pre, pre_pre]
  have : (ins (j + 1) b ∘ ins i a) = (ins i a ∘ ins j b) := funext fun x => ins_ins h a b x
  rw [this]

lemma fc_fc {X : Type} {i j : ℕ} (h : i ≤ j) (c : Ch X) : fc i (fc (j + 1) c) = fc j (fc i c) := by
  simp only [fc, LinearMap.add_apply, map_add, pre_ins_comm h]
  abel

lemma sum_cancel {G : Type*} [AddCommGroup G] (h2 : ∀ x : G, x + x = 0) (f : ℕ → ℕ → G)
    (hf : ∀ i j, i ≤ j → f i (j + 1) = f j i) (k : ℕ) :
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k + 1), f i j = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : ∀ i ∈ Finset.range k,
        ∑ j ∈ Finset.range (k + 1 + 1), f i j = ∑ j ∈ Finset.range (k + 1), f i j + f k i := by
      intro i hi
      rw [Finset.sum_range_succ, hf i k (Finset.mem_range.mp hi).le]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl e1, Finset.sum_add_distrib, ih, zero_add,
      Finset.sum_range_succ, Finset.sum_range_succ, hf k k le_rfl,
      add_assoc (∑ x ∈ Finset.range k, f k x), h2, add_zero, h2]

theorem bd_bd {X : Type} (k : ℕ) (c : Ch X) : bd k (bd (k + 1) c) = 0 := by
  have h := sum_cancel (G := Ch X) add_self_ch (fun i j => fc i (fc j c)) (fun i j h => fc_fc h c) k
  have e : bd k (bd (k + 1) c) =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k + 1), fc i (fc j c) := by
    unfold bd
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
  rw [e]
  exact h

/-! ### Cubes of degree `k` in a subset, degenerate cubes -/

/-- `σ` depends only on the coordinates `< k`. -/
def Dep {X : Type} (k : ℕ) (σ : Q → X) : Prop :=
  ∀ x y : Q, (∀ m, m < k → x m = y m) → σ x = σ y

/-- `σ` does not depend on coordinate `j`. -/
def Indep {X : Type} (j : ℕ) (σ : Q → X) : Prop :=
  ∀ (x : Q) (a : unitInterval), σ (Function.update x j a) = σ x

variable {X : Type} [TopologicalSpace X]

/-- The singular cubes of degree `k` in `A`. -/
def S (k : ℕ) (A : Set X) : Set (Q → X) :=
  {σ | Continuous σ ∧ Dep k σ ∧ ∀ x, σ x ∈ A}

/-- The degenerate cubes of degree `k`: independent of some coordinate `< k`. -/
def DG (X : Type) (k : ℕ) : Set (Q → X) :=
  {σ | Dep k σ ∧ ∃ j, j < k ∧ Indep j σ}

/-- The generators of the chain group of `A` in degree `k`: cubes of `A`, or degenerate cubes. -/
def T (k : ℕ) (A : Set X) : Set (Q → X) :=
  S k A ∪ DG X k

lemma S_sub_T (k : ℕ) (A : Set X) : S k A ⊆ T k A := Set.subset_union_left

lemma DG_sub_T (k : ℕ) (A : Set X) : DG X k ⊆ T k A := Set.subset_union_right

lemma S_dep (k : ℕ) (A : Set X) : S k A ⊆ {σ | Dep k σ} := fun _ h => h.2.1

lemma T_dep (k : ℕ) (A : Set X) : T k A ⊆ {σ | Dep k σ} := by
  rintro σ (h | h)
  · exact h.2.1
  · exact h.1

lemma S_mono (k : ℕ) {A B : Set X} (h : A ⊆ B) : S k A ⊆ S k B :=
  fun _ hσ => ⟨hσ.1, hσ.2.1, fun x => h (hσ.2.2 x)⟩

lemma T_mono (k : ℕ) {A B : Set X} (h : A ⊆ B) : T k A ⊆ T k B :=
  Set.union_subset_union_left _ (S_mono k h)

lemma S_inter (k : ℕ) (A B : Set X) : S k (A ∩ B) = S k A ∩ S k B := by
  ext σ
  constructor
  · intro h
    exact ⟨⟨h.1, h.2.1, fun x => (h.2.2 x).1⟩, ⟨h.1, h.2.1, fun x => (h.2.2 x).2⟩⟩
  · intro h
    exact ⟨h.1.1, h.1.2.1, fun x => ⟨h.1.2.2 x, h.2.2.2 x⟩⟩

lemma face_dep {k i : ℕ} (hi : i < k) (a : unitInterval) {σ : Q → X} (hσ : Dep k σ) :
    Dep (k - 1) (σ ∘ ins i a) := by
  intro x y hxy
  refine hσ _ _ fun m hm => ?_
  simp only [ins]
  split_ifs with h1 h2
  · exact hxy m (by omega)
  · rfl
  · exact hxy (m - 1) (by omega)

lemma face_mem_S {k i : ℕ} (hi : i < k) (a : unitInterval) {A : Set X} {σ : Q → X}
    (hσ : σ ∈ S k A) : σ ∘ ins i a ∈ S (k - 1) A :=
  ⟨hσ.1.comp (continuous_ins i a), face_dep hi a hσ.2.1, fun x => hσ.2.2 _⟩

lemma face_indep_eq {j : ℕ} {σ : Q → X} (h : Indep j σ) (a b : unitInterval) :
    σ ∘ ins j a = σ ∘ ins j b := by
  funext x
  show σ (ins j a x) = σ (ins j b x)
  rw [← update_ins j a b x, h]

lemma face_indep_lt {i j : ℕ} (hij : i < j) (a : unitInterval) {σ : Q → X} (h : Indep j σ) :
    Indep (j - 1) (σ ∘ ins i a) := by
  intro x b
  show σ (ins i a (Function.update x (j - 1) b)) = σ (ins i a x)
  rw [ins_update_lt hij, h]

lemma face_indep_gt {i j : ℕ} (hij : j < i) (a : unitInterval) {σ : Q → X} (h : Indep j σ) :
    Indep j (σ ∘ ins i a) := by
  intro x b
  show σ (ins i a (Function.update x j b)) = σ (ins i a x)
  rw [ins_update_gt hij, h]

lemma bd_mem_S {k : ℕ} {A : Set X} {c : Ch X} (hc : c ∈ Sup (S k A)) : bd k c ∈ Sup (S (k - 1) A) := by
  simp only [bd, LinearMap.sum_apply, fc, LinearMap.add_apply]
  refine Submodule.sum_mem _ fun i hi => Submodule.add_mem _ ?_ ?_
  · exact gm_mem (fun σ hσ => face_mem_S (Finset.mem_range.mp hi) 0 hσ) hc
  · exact gm_mem (fun σ hσ => face_mem_S (Finset.mem_range.mp hi) 1 hσ) hc

lemma T_inter (k : ℕ) (A B : Set X) : T k (A ∩ B) = T k A ∩ T k B := by
  unfold T
  rw [S_inter, Set.inter_union_distrib_right]

lemma sup_T_inter (k : ℕ) (A B : Set X) {c : Ch X} (h1 : c ∈ Sup (T k A)) (h2 : c ∈ Sup (T k B)) :
    c ∈ Sup (T k (A ∩ B)) := by
  rw [T_inter]
  show c ∈ Finsupp.supported (ZMod 2) (ZMod 2) (T k A ∩ T k B)
  rw [Finsupp.supported_inter]
  exact ⟨h1, h2⟩

lemma sup_union {s t : Set (Q → X)} {c : Ch X} (hc : c ∈ Sup (s ∪ t)) :
    ∃ p q, p ∈ Sup s ∧ q ∈ Sup t ∧ c = p + q := by
  have h : c ∈ Finsupp.supported (ZMod 2) (ZMod 2) (s ∪ t) := hc
  rw [Finsupp.supported_union] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp h
  exact ⟨p, q, hp, hq, rfl⟩

lemma bd_mem_DG {k : ℕ} {c : Ch X} (hc : c ∈ Sup (DG X k)) : bd k c ∈ Sup (DG X (k - 1)) := by
  refine lin_mem (bd k) (fun σ hσ => ?_) hc
  obtain ⟨hdep, j, hj, hind⟩ := hσ
  simp only [bd, LinearMap.sum_apply, fc, LinearMap.add_apply, pre_single]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i < k := Finset.mem_range.mp hi
  rcases lt_trichotomy i j with hij | hij | hij
  · refine Submodule.add_mem _ (single_mem ?_ 1) (single_mem ?_ 1)
    · exact ⟨face_dep hi' 0 hdep, j - 1, by omega, face_indep_lt hij 0 hind⟩
    · exact ⟨face_dep hi' 1 hdep, j - 1, by omega, face_indep_lt hij 1 hind⟩
  · subst hij
    rw [face_indep_eq hind 0 1, add_self_ch]
    exact Submodule.zero_mem _
  · refine Submodule.add_mem _ (single_mem ?_ 1) (single_mem ?_ 1)
    · exact ⟨face_dep hi' 0 hdep, j, by omega, face_indep_gt hij 0 hind⟩
    · exact ⟨face_dep hi' 1 hdep, j, by omega, face_indep_gt hij 1 hind⟩

lemma bd_mem_T {k : ℕ} {A : Set X} {c : Ch X} (hc : c ∈ Sup (T k A)) : bd k c ∈ Sup (T (k - 1) A) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := sup_union hc
  rw [map_add]
  exact Submodule.add_mem _ (sup_mono (S_sub_T _ _) (bd_mem_S hp)) (sup_mono (DG_sub_T _ _) (bd_mem_DG hq))

/-! ### Push-forward -/

/-- Push-forward of chains along a map. -/
noncomputable def push {Y : Type} (f : X → Y) : Ch X →ₗ[ZMod 2] Ch Y :=
  gm (fun σ => f ∘ σ)

lemma push_single {Y : Type} (f : X → Y) (σ : Q → X) (a : ZMod 2) :
    push f (Finsupp.single σ a) = Finsupp.single (f ∘ σ) a :=
  gm_single _ σ a

lemma push_pre {Y : Type} (f : X → Y) (g : Q → Q) (c : Ch X) :
    push f (pre g c) = pre g (push f c) :=
  (pre_gm g f c).symm

lemma push_bd {Y : Type} (f : X → Y) (k : ℕ) (c : Ch X) : push f (bd k c) = bd k (push f c) := by
  simp only [bd, LinearMap.sum_apply, map_sum, fc, LinearMap.add_apply, map_add, push_pre]

lemma push_push {Y Z : Type} (f : X → Y) (g : Y → Z) (c : Ch X) :
    push g (push f c) = push (g ∘ f) c :=
  gm_gm _ _ c

lemma push_id (c : Ch X) : push (fun x : X => x) c = c :=
  gm_id c

lemma push_congr {Y : Type} {f g : X → Y} {k : ℕ} {A : Set X} (h : ∀ x ∈ A, f x = g x) {c : Ch X}
    (hc : c ∈ Sup (S k A)) : push f c = push g c :=
  gm_congr (fun σ hσ => funext fun x => h _ (hσ.2.2 x)) hc

variable {Y : Type} [TopologicalSpace Y]

lemma comp_mem_S {f : X → Y} {A : Set X} {B : Set Y} (hf : ContinuousOn f A) (hAB : Set.MapsTo f A B)
    {k : ℕ} {σ : Q → X} (hσ : σ ∈ S k A) : f ∘ σ ∈ S k B :=
  ⟨hf.comp_continuous hσ.1 hσ.2.2, fun x y hxy => congrArg f (hσ.2.1 x y hxy), fun x => hAB (hσ.2.2 x)⟩

lemma comp_mem_DG (f : X → Y) {k : ℕ} {σ : Q → X} (hσ : σ ∈ DG X k) : f ∘ σ ∈ DG Y k :=
  ⟨fun x y hxy => congrArg f (hσ.1 x y hxy),
    hσ.2.imp fun _ hj => ⟨hj.1, fun x a => congrArg f (hj.2 x a)⟩⟩

lemma push_mem_S {f : X → Y} {A : Set X} {B : Set Y} (hf : ContinuousOn f A) (hAB : Set.MapsTo f A B)
    {k : ℕ} {c : Ch X} (hc : c ∈ Sup (S k A)) : push f c ∈ Sup (S k B) :=
  gm_mem (fun _ hσ => comp_mem_S hf hAB hσ) hc

lemma push_mem_T {f : X → Y} {A : Set X} {B : Set Y} (hf : ContinuousOn f A) (hAB : Set.MapsTo f A B)
    {k : ℕ} {c : Ch X} (hc : c ∈ Sup (T k A)) : push f c ∈ Sup (T k B) := by
  refine gm_mem (fun σ hσ => ?_) hc
  rcases hσ with hσ | hσ
  · exact Or.inl (comp_mem_S hf hAB hσ)
  · exact Or.inr (comp_mem_DG f hσ)

lemma push_mem_DG (f : X → Y) {k : ℕ} {c : Ch X} (hc : c ∈ Sup (DG X k)) : push f c ∈ Sup (DG Y k) :=
  gm_mem (fun _ hσ => comp_mem_DG f hσ) hc

/-- Two maps that agree on `A` have push-forwards that agree up to degenerate chains. -/
lemma push_congr_T {f g : X → Y} {k : ℕ} {A : Set X} (h : ∀ x ∈ A, f x = g x) {c : Ch X}
    (hc : c ∈ Sup (T k A)) : push f c + push g c ∈ Sup (DG Y k) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := sup_union hc
  rw [map_add, map_add, push_congr h hp]
  have e : push g p + push f q + (push g p + push g q) = push f q + push g q := by
    rw [add_add_add_comm, add_self_ch, zero_add]
  rw [e]
  exact Submodule.add_mem _ (push_mem_DG f hq) (push_mem_DG g hq)

lemma sup_empty {Z : Type} {c : Ch Z} (hc : c ∈ Sup (∅ : Set (Q → Z))) : c = 0 := by
  have h : c ∈ Finsupp.supported (ZMod 2) (ZMod 2) (∅ : Set (Q → Z)) := hc
  rw [Finsupp.supported_empty] at h
  exact (Submodule.mem_bot _).mp h

/-- Two linear operators that agree on the generators in `s` agree on `Sup s`. -/
lemma lin_eq {Z : Type} (L L' : Ch X →ₗ[ZMod 2] Ch Z) {s : Set (Q → X)}
    (h : ∀ σ ∈ s, L (Finsupp.single σ 1) = L' (Finsupp.single σ 1)) {c : Ch X} (hc : c ∈ Sup s) :
    L c = L' c := by
  have h1 : (L - L') c ∈ Sup (∅ : Set (Q → Z)) :=
    lin_mem (L - L') (fun σ hσ => by
      rw [LinearMap.sub_apply, h σ hσ, sub_self]
      exact Submodule.zero_mem _) hc
  have h2 := sup_empty h1
  rw [LinearMap.sub_apply] at h2
  exact sub_eq_zero.mp h2

lemma bd_zero (c : Ch X) : bd 0 c = 0 := by
  simp [bd]

lemma bd_bd' (k : ℕ) (c : Ch X) : bd (k - 1) (bd k c) = 0 := by
  cases k with
  | zero => rw [bd_zero]
  | succ k => exact bd_bd k c

end OMA.JB


/-!
L2_Hom: relative cycles and boundaries of a pair of subsets (predicate form), push-forward,
the prism operator and homotopy invariance, formal consequences (long exact sequence pieces,
trivial and one-dimensional homology, correspondences).
Source: Massey, Singular Homology Theory, Ch. II §§2-5 (cubical theory, mod 2 here).
-/

namespace OMA.JB

variable {X : Type} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]

/-- Relative cycles of the pair `(A, B)` in degree `k`. -/
def Cyc (k : ℕ) (A B : Set X) (c : Ch X) : Prop :=
  c ∈ Sup (T k A) ∧ bd k c ∈ Sup (T (k - 1) B)

/-- Relative boundaries of the pair `(A, B)` in degree `k`. -/
def Bdy (k : ℕ) (A B : Set X) (c : Ch X) : Prop :=
  ∃ d, d ∈ Sup (T (k + 1) A) ∧ c + bd (k + 1) d ∈ Sup (T k B)

lemma Cyc.add {k : ℕ} {A B : Set X} {c c' : Ch X} (h : Cyc k A B c) (h' : Cyc k A B c') :
    Cyc k A B (c + c') :=
  ⟨Submodule.add_mem _ h.1 h'.1, by rw [map_add]; exact Submodule.add_mem _ h.2 h'.2⟩

lemma Bdy.add {k : ℕ} {A B : Set X} {c c' : Ch X} (h : Bdy k A B c) (h' : Bdy k A B c') :
    Bdy k A B (c + c') := by
  obtain ⟨d, hd, h1⟩ := h
  obtain ⟨d', hd', h2⟩ := h'
  refine ⟨d + d', Submodule.add_mem _ hd hd', ?_⟩
  rw [map_add, add_add_add_comm]
  exact Submodule.add_mem _ h1 h2

lemma Cyc.mono {k : ℕ} {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') {c : Ch X}
    (h : Cyc k A B c) : Cyc k A' B' c :=
  ⟨sup_mono (T_mono k hA) h.1, sup_mono (T_mono _ hB) h.2⟩

lemma Bdy.mono {k : ℕ} {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') {c : Ch X}
    (h : Bdy k A B c) : Bdy k A' B' c := by
  obtain ⟨d, hd, h1⟩ := h
  exact ⟨d, sup_mono (T_mono _ hA) hd, sup_mono (T_mono k hB) h1⟩

/-- A chain of the smaller set is a relative boundary. -/
lemma bdy_of_mem {k : ℕ} (A : Set X) {B : Set X} {c : Ch X} (h : c ∈ Sup (T k B)) : Bdy k A B c :=
  ⟨0, Submodule.zero_mem _, by rw [map_zero, add_zero]; exact h⟩

lemma bdy_of_DG {k : ℕ} (A B : Set X) {c : Ch X} (h : c ∈ Sup (DG X k)) : Bdy k A B c :=
  bdy_of_mem A (sup_mono (DG_sub_T k B) h)

lemma bdy_zero (k : ℕ) (A B : Set X) : Bdy k A B 0 := bdy_of_mem A (Submodule.zero_mem _)

/-- The boundary of a chain is an (absolute) boundary. -/
lemma bdy_bd {k : ℕ} {A : Set X} (B : Set X) {d : Ch X} (h : d ∈ Sup (T (k + 1) A)) :
    Bdy k A B (bd (k + 1) d) :=
  ⟨d, h, by rw [add_self_ch]; exact Submodule.zero_mem _⟩

/-- A relative boundary which is a chain of `A` is a relative cycle. -/
lemma Bdy.cyc {k : ℕ} {A B : Set X} {c : Ch X} (h : Bdy k A B c) (hc : c ∈ Sup (T k A)) :
    Cyc k A B c := by
  obtain ⟨d, hd, h1⟩ := h
  refine ⟨hc, ?_⟩
  have e : bd k c = bd k (c + bd (k + 1) d) := by rw [map_add, bd_bd, add_zero]
  rw [e]
  exact bd_mem_T h1

/-- If `c + c'` bounds and `c'` bounds then `c` bounds. -/
lemma Bdy.of_add {k : ℕ} {A B : Set X} {c c' : Ch X} (h : Bdy k A B (c + c')) (h' : Bdy k A B c') :
    Bdy k A B c := by
  have e : c = (c + c') + c' := by rw [add_assoc, add_self_ch, add_zero]
  rw [e]
  exact h.add h'

/-- The connecting map: the boundary of a relative cycle is a cycle of the smaller set. -/
lemma Cyc.boundary {k : ℕ} {A B : Set X} {c : Ch X} (h : Cyc k A B c) (C : Set X) :
    Cyc (k - 1) B C (bd k c) :=
  ⟨h.2, by rw [bd_bd']; exact Submodule.zero_mem _⟩

lemma Cyc.map {f : X → Y} {A B : Set X} {A' B' : Set Y} (hf : ContinuousOn f A)
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (hBA : B ⊆ A) {k : ℕ} {c : Ch X}
    (h : Cyc k A B c) : Cyc k A' B' (push f c) :=
  ⟨push_mem_T hf hA h.1, by rw [← push_bd]; exact push_mem_T (hf.mono hBA) hB h.2⟩

lemma Bdy.map {f : X → Y} {A B : Set X} {A' B' : Set Y} (hf : ContinuousOn f A)
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (hBA : B ⊆ A) {k : ℕ} {c : Ch X}
    (h : Bdy k A B c) : Bdy k A' B' (push f c) := by
  obtain ⟨d, hd, h1⟩ := h
  refine ⟨push f d, push_mem_T hf hA hd, ?_⟩
  rw [← push_bd, ← map_add]
  exact push_mem_T (hf.mono hBA) hB h1

/-! ### The prism operator -/

/-- The prism operator of a homotopy `Hm`, on chains of degree `k`. -/
noncomputable def prism (Hm : X → unitInterval → Y) (k : ℕ) : Ch X →ₗ[ZMod 2] Ch Y :=
  gm (fun σ q => Hm (σ q) (q k))

lemma prism_single (Hm : X → unitInterval → Y) (k : ℕ) (σ : Q → X) (a : ZMod 2) :
    prism Hm k (Finsupp.single σ a) = Finsupp.single (fun q => Hm (σ q) (q k)) a :=
  gm_single _ σ a

lemma ins_apply_lt {i m : ℕ} (h : m < i) (a : unitInterval) (q : Q) : ins i a q m = q m := by
  simp only [ins, if_pos h]

lemma ins_apply_self (i : ℕ) (a : unitInterval) (q : Q) : ins i a q i = a := by
  simp only [ins, lt_irrefl, if_false, if_true]

lemma ins_apply_gt {i m : ℕ} (h : i < m) (a : unitInterval) (q : Q) : ins i a q m = q (m - 1) := by
  simp only [ins, not_lt.mpr h.le, if_false, (ne_of_gt h)]

/-- The prism identity `∂P = P∂ + f_# + g_#` on cubes that depend on the first `k` coordinates. -/
lemma prism_bd (Hm : X → unitInterval → Y) (k : ℕ) {c : Ch X} (hc : c ∈ Sup {σ : Q → X | Dep k σ}) :
    bd (k + 1) (prism Hm k c) =
      prism Hm (k - 1) (bd k c) + push (fun x => Hm x 0) c + push (fun x => Hm x 1) c := by
  have key := lin_eq ((bd (k + 1)).comp (prism Hm k))
    ((prism Hm (k - 1)).comp (bd k) + push (fun x => Hm x 0) + push (fun x => Hm x 1))
    (s := {σ : Q → X | Dep k σ}) ?_ hc
  · simpa only [LinearMap.comp_apply, LinearMap.add_apply] using key
  intro σ hσ
  have e1 : ∀ i, i < k → ∀ a : unitInterval,
      (fun q => Hm (σ q) (q k)) ∘ ins i a = fun q => Hm ((σ ∘ ins i a) q) (q (k - 1)) := by
    intro i hi a
    funext q
    show Hm (σ (ins i a q)) (ins i a q k) = Hm (σ (ins i a q)) (q (k - 1))
    rw [ins_apply_gt hi]
  have e2 : ∀ a : unitInterval, (fun q => Hm (σ q) (q k)) ∘ ins k a = (fun x => Hm x a) ∘ σ := by
    intro a
    funext q
    show Hm (σ (ins k a q)) (ins k a q k) = Hm (σ q) a
    rw [ins_apply_self, hσ (ins k a q) q (fun m hm => ins_apply_lt hm a q)]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, prism_single, push_single, bd,
    LinearMap.sum_apply, fc, pre_single, map_sum, map_add, Finset.sum_range_succ, e2]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [e1 i (Finset.mem_range.mp hi) 0, e1 i (Finset.mem_range.mp hi) 1])]
  abel

lemma prism_mem_S {Hm : X → unitInterval → Y} {A : Set X} {B : Set Y}
    (hH : ContinuousOn (fun p : X × unitInterval => Hm p.1 p.2) (A ×ˢ Set.univ))
    (hAB : ∀ x ∈ A, ∀ t, Hm x t ∈ B) {k : ℕ} {σ : Q → X} (hσ : σ ∈ S k A) :
    (fun q => Hm (σ q) (q k)) ∈ S (k + 1) B := by
  refine ⟨?_, ?_, fun q => hAB _ (hσ.2.2 q) _⟩
  · have h1 : Continuous fun q : Q => (σ q, q k) := hσ.1.prodMk (continuous_apply k)
    exact hH.comp_continuous h1 fun q => ⟨hσ.2.2 q, Set.mem_univ _⟩
  · intro x y hxy
    show Hm (σ x) (x k) = Hm (σ y) (y k)
    rw [hσ.2.1 x y (fun m hm => hxy m (Nat.lt_succ_of_lt hm)), hxy k (Nat.lt_succ_self k)]

lemma prism_mem_DG (Hm : X → unitInterval → Y) {k : ℕ} {σ : Q → X} (hσ : σ ∈ DG X k) :
    (fun q => Hm (σ q) (q k)) ∈ DG Y (k + 1) := by
  obtain ⟨hdep, j, hj, hind⟩ := hσ
  refine ⟨?_, j, Nat.lt_succ_of_lt hj, ?_⟩
  · intro x y hxy
    show Hm (σ x) (x k) = Hm (σ y) (y k)
    rw [hdep x y (fun m hm => hxy m (Nat.lt_succ_of_lt hm)), hxy k (Nat.lt_succ_self k)]
  · intro x a
    show Hm (σ (Function.update x j a)) (Function.update x j a k) = Hm (σ x) (x k)
    rw [hind x a, Function.update_of_ne (ne_of_gt hj)]

lemma prism_mem_T {Hm : X → unitInterval → Y} {A : Set X} {B : Set Y}
    (hH : ContinuousOn (fun p : X × unitInterval => Hm p.1 p.2) (A ×ˢ Set.univ))
    (hAB : ∀ x ∈ A, ∀ t, Hm x t ∈ B) {k : ℕ} {c : Ch X} (hc : c ∈ Sup (T k A)) :
    prism Hm k c ∈ Sup (T (k + 1) B) := by
  refine gm_mem (fun σ hσ => ?_) hc
  rcases hσ with hσ | hσ
  · exact Or.inl (prism_mem_S hH hAB hσ)
  · exact Or.inr (prism_mem_DG Hm hσ)

/-- Homotopy invariance for pairs: the two ends of a homotopy of pairs send a relative cycle to
homologous chains. -/
theorem homotopy_bdy {Hm : X → unitInterval → Y} {A B : Set X} {A' B' : Set Y}
    (hH : ContinuousOn (fun p : X × unitInterval => Hm p.1 p.2) (A ×ˢ Set.univ))
    (hA : ∀ x ∈ A, ∀ t, Hm x t ∈ A') (hB : ∀ x ∈ B, ∀ t, Hm x t ∈ B') (hBA : B ⊆ A)
    {k : ℕ} {c : Ch X} (hc : Cyc k A B c) :
    Bdy k A' B' (push (fun x => Hm x 0) c + push (fun x => Hm x 1) c) := by
  refine ⟨prism Hm k c, prism_mem_T hH hA hc.1, ?_⟩
  rw [prism_bd Hm k (sup_mono (T_dep k A) hc.1)]
  have e : push (fun x => Hm x 0) c + push (fun x => Hm x 1) c +
      (prism Hm (k - 1) (bd k c) + push (fun x => Hm x 0) c + push (fun x => Hm x 1) c) =
      prism Hm (k - 1) (bd k c) := by
    have h := add_self_ch (push (fun x => Hm x 0) c + push (fun x => Hm x 1) c)
    rw [add_assoc (prism Hm (k - 1) (bd k c)), add_comm (prism Hm (k - 1) (bd k c)), ← add_assoc, h,
      zero_add]
  rw [e]
  cases k with
  | zero => rw [bd_zero, map_zero]; exact Submodule.zero_mem _
  | succ k =>
    exact prism_mem_T (hH.mono (Set.prod_mono hBA le_rfl)) hB hc.2

/-! ### Formal notions: trivial / one-dimensional homology -/

/-- The homology of the pair `(A, B)` vanishes in degree `k`. -/
def Triv (k : ℕ) (A B : Set X) : Prop :=
  ∀ c, Cyc k A B c → Bdy k A B c

/-- The homology of the pair `(A, B)` in degree `k` has exactly two elements. -/
def OneDim (k : ℕ) (A B : Set X) : Prop :=
  (∃ c, Cyc k A B c ∧ ¬ Bdy k A B c) ∧
    ∀ c c', Cyc k A B c → Cyc k A B c' → ¬ Bdy k A B c → ¬ Bdy k A B c' → Bdy k A B (c + c')

/-- A correspondence between the homology of two pairs (an isomorphism in predicate form). -/
structure Corr (k : ℕ) (A B : Set X) (k' : ℕ) (A' B' : Set Y) (Φ : Ch X → Ch Y → Prop) : Prop where
  left : ∀ c, Cyc k A B c → ∃ c', Cyc k' A' B' c' ∧ Φ c c'
  right : ∀ c', Cyc k' A' B' c' → ∃ c, Cyc k A B c ∧ Φ c c'
  bdy : ∀ c c', Cyc k A B c → Cyc k' A' B' c' → Φ c c' → (Bdy k A B c ↔ Bdy k' A' B' c')
  add : ∀ c c' e e', Φ c c' → Φ e e' → Φ (c + e) (c' + e')

lemma Corr.triv {k : ℕ} {A B : Set X} {k' : ℕ} {A' B' : Set Y} {Φ : Ch X → Ch Y → Prop}
    (h : Corr k A B k' A' B' Φ) : Triv k A B ↔ Triv k' A' B' := by
  constructor
  · intro ht c' hc'
    obtain ⟨c, hc, hΦ⟩ := h.right c' hc'
    exact (h.bdy c c' hc hc' hΦ).mp (ht c hc)
  · intro ht c hc
    obtain ⟨c', hc', hΦ⟩ := h.left c hc
    exact (h.bdy c c' hc hc' hΦ).mpr (ht c' hc')

lemma Corr.oneDim_mp {k : ℕ} {A B : Set X} {k' : ℕ} {A' B' : Set Y} {Φ : Ch X → Ch Y → Prop}
    (h : Corr k A B k' A' B' Φ) (ho : OneDim k A B) : OneDim k' A' B' := by
  obtain ⟨⟨c, hc, hnb⟩, huniq⟩ := ho
  constructor
  · obtain ⟨c', hc', hΦ⟩ := h.left c hc
    exact ⟨c', hc', fun hb => hnb ((h.bdy c c' hc hc' hΦ).mpr hb)⟩
  · intro e' f' he' hf' hne hnf
    obtain ⟨e, he, hΦe⟩ := h.right e' he'
    obtain ⟨f, hf, hΦf⟩ := h.right f' hf'
    have h1 : ¬ Bdy k A B e := fun hb => hne ((h.bdy e e' he he' hΦe).mp hb)
    have h2 : ¬ Bdy k A B f := fun hb => hnf ((h.bdy f f' hf hf' hΦf).mp hb)
    exact (h.bdy (e + f) (e' + f') (he.add hf) (he'.add hf') (h.add _ _ _ _ hΦe hΦf)).mp
      (huniq e f he hf h1 h2)

lemma Corr.oneDim_mpr {k : ℕ} {A B : Set X} {k' : ℕ} {A' B' : Set Y} {Φ : Ch X → Ch Y → Prop}
    (h : Corr k A B k' A' B' Φ) (ho : OneDim k' A' B') : OneDim k A B := by
  obtain ⟨⟨c', hc', hnb⟩, huniq⟩ := ho
  constructor
  · obtain ⟨c, hc, hΦ⟩ := h.right c' hc'
    exact ⟨c, hc, fun hb => hnb ((h.bdy c c' hc hc' hΦ).mp hb)⟩
  · intro e f he hf hne hnf
    obtain ⟨e', he', hΦe⟩ := h.left e he
    obtain ⟨f', hf', hΦf⟩ := h.left f hf
    have h1 : ¬ Bdy k' A' B' e' := fun hb => hne ((h.bdy e e' he he' hΦe).mpr hb)
    have h2 : ¬ Bdy k' A' B' f' := fun hb => hnf ((h.bdy f f' hf hf' hΦf).mpr hb)
    exact (h.bdy (e + f) (e' + f') (he.add hf) (he'.add hf') (h.add _ _ _ _ hΦe hΦf)).mpr
      (huniq e' f' he' hf' h1 h2)

/-- In a one-dimensional homology group, a cycle homologous to a non-bounding one does not bound,
and two non-bounding cycles are homologous. -/
lemma OneDim.bdy_add {k : ℕ} {A B : Set X} (h : OneDim k A B) {c c' : Ch X} (hc : Cyc k A B c)
    (hc' : Cyc k A B c') (hn : ¬ Bdy k A B c) (hn' : ¬ Bdy k A B c') : Bdy k A B (c + c') :=
  h.2 c c' hc hc' hn hn'

/-! ### Deformations -/

/-- If the pair `(A, B)` deforms into `B` (through maps of pairs), its homology vanishes. -/
theorem triv_of_deform {Hm : X → unitInterval → X} {A B : Set X}
    (hH : ContinuousOn (fun p : X × unitInterval => Hm p.1 p.2) (A ×ˢ Set.univ))
    (hA : ∀ x ∈ A, ∀ t, Hm x t ∈ A) (hB : ∀ x ∈ B, ∀ t, Hm x t ∈ B) (hBA : B ⊆ A)
    (h0 : ∀ x ∈ A, Hm x 0 = x) (h1 : ∀ x ∈ A, Hm x 1 ∈ B) (k : ℕ) : Triv k A B := by
  intro c hc
  have hb := homotopy_bdy hH hA hB hBA hc
  have hc1 : ContinuousOn (fun x => Hm x 1) A := by
    have h2 : Continuous fun x : X => (x, (1 : unitInterval)) := continuous_id.prodMk continuous_const
    exact hH.comp h2.continuousOn fun x hx => ⟨hx, Set.mem_univ _⟩
  have hb1 : Bdy k A B (push (fun x => Hm x 1) c) := bdy_of_mem A (push_mem_T hc1 h1 hc.1)
  have hb0 : Bdy k A B (push (fun x => Hm x 0) c) := Bdy.of_add hb hb1
  have hd : c + push (fun x => Hm x 0) c ∈ Sup (DG X k) := by
    have h3 := push_congr_T (f := fun x => x) (g := fun x => Hm x 0) (fun x hx => (h0 x hx).symm) hc.1
    rwa [push_id] at h3
  exact Bdy.of_add (bdy_of_DG A B hd) hb0

/-- Constant maps send chains of positive degree to degenerate chains. -/
lemma push_const_mem_DG (p : Y) {k : ℕ} (hk : 0 < k) (c : Ch X) :
    push (fun _ : X => p) c ∈ Sup (DG Y k) := by
  have h : c ∈ Sup (Set.univ : Set (Q → X)) := fun _ _ => Set.mem_univ _
  have h2 : ∀ σ ∈ (Set.univ : Set (Q → X)), (fun _ : X => p) ∘ σ ∈ DG Y k :=
    fun σ _ => ⟨fun _ _ _ => rfl, 0, hk, fun _ _ => rfl⟩
  exact gm_mem (F := fun σ : Q → X => (fun _ : X => p) ∘ σ) h2 h

/-- A set that contracts to a point inside itself has no homology in positive degrees. -/
theorem triv_of_contract {Hm : X → unitInterval → X} {A : Set X} (p : X)
    (hH : ContinuousOn (fun p : X × unitInterval => Hm p.1 p.2) (A ×ˢ Set.univ))
    (hA : ∀ x ∈ A, ∀ t, Hm x t ∈ A) (h0 : ∀ x ∈ A, Hm x 0 = x) (h1 : ∀ x ∈ A, Hm x 1 = p)
    {k : ℕ} (hk : 0 < k) (B : Set X) (hBA : B ⊆ A) (hB : ∀ x ∈ B, ∀ t, Hm x t ∈ B) :
    ∀ c, Cyc k A B c → Bdy k A B c := by
  intro c hc
  have hb := homotopy_bdy hH hA hB hBA hc
  have hd1 : push (fun x => Hm x 1) c + push (fun _ : X => p) c ∈ Sup (DG X k) :=
    push_congr_T (fun x hx => h1 x hx) hc.1
  have hb1 : Bdy k A B (push (fun x => Hm x 1) c) :=
    Bdy.of_add (bdy_of_DG A B hd1) (bdy_of_DG A B (push_const_mem_DG p hk c))
  have hb0 : Bdy k A B (push (fun x => Hm x 0) c) := Bdy.of_add hb hb1
  have hd : c + push (fun x => Hm x 0) c ∈ Sup (DG X k) := by
    have h3 := push_congr_T (f := fun x => x) (g := fun x => Hm x 0) (fun x hx => (h0 x hx).symm) hc.1
    rwa [push_id] at h3
  exact Bdy.of_add (bdy_of_DG A B hd) hb0

end OMA.JB


/-!
L3a_Subdiv: cubical subdivision `Sd` (halve every coordinate) and the natural chain homotopy `Dk`
between `Sd` and the identity, modulo degenerate cubes.
Source: Massey, Singular Homology Theory, Ch. II §7 (subdivision of singular cubes); the explicit
homotopy used here is the telescoping sum of the one-coordinate homotopies
`(s, t) ↦ s (1 + t) / 2`, whose faces are: `s = 0` degenerate, `s = 1` the right half, `t = 0` the left
half, `t = 1` the identity.
-/

namespace OMA.JB

/-! ### Maps of the unit interval -/

/-- The left half `t ↦ t / 2`. -/
noncomputable def hL (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2, ⟨by have := t.2.1; linarith, by have := t.2.2; linarith⟩⟩

/-- The right half `t ↦ (1 + t) / 2`. -/
noncomputable def hR (t : unitInterval) : unitInterval :=
  ⟨(1 + (t : ℝ)) / 2, ⟨by have := t.2.1; linarith, by have := t.2.2; linarith⟩⟩

/-- The homotopy `(s, t) ↦ s (1 + t) / 2`. -/
noncomputable def tau (s t : unitInterval) : unitInterval :=
  ⟨(s : ℝ) * (1 + (t : ℝ)) / 2, ⟨by
    have h1 := s.2.1
    have h2 := t.2.1
    have h3 := mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 + (t : ℝ))
    linarith, by
    have h1 := s.2.2
    have h2 := t.2.1
    have h4 := t.2.2
    have h3 := mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ 1 + (t : ℝ))
    nlinarith⟩⟩

lemma hL_zero : hL 0 = 0 :=
  Subtype.ext (by
    show ((0 : unitInterval) : ℝ) / 2 = ((0 : unitInterval) : ℝ)
    simp only [Set.Icc.coe_zero]; ring)

lemma hR_one : hR 1 = 1 :=
  Subtype.ext (by
    show (1 + ((1 : unitInterval) : ℝ)) / 2 = ((1 : unitInterval) : ℝ)
    simp only [Set.Icc.coe_one]; ring)

lemma hL_one : hL 1 = hR 0 :=
  Subtype.ext (by
    show ((1 : unitInterval) : ℝ) / 2 = (1 + ((0 : unitInterval) : ℝ)) / 2
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one]; ring)

lemma tau_zero_left (t : unitInterval) : tau 0 t = 0 :=
  Subtype.ext (by
    show ((0 : unitInterval) : ℝ) * (1 + (t : ℝ)) / 2 = ((0 : unitInterval) : ℝ)
    simp only [Set.Icc.coe_zero]; ring)

lemma tau_one_left (t : unitInterval) : tau 1 t = hR t :=
  Subtype.ext (by
    show ((1 : unitInterval) : ℝ) * (1 + (t : ℝ)) / 2 = (1 + (t : ℝ)) / 2
    simp only [Set.Icc.coe_one]; ring)

lemma tau_zero_right (s : unitInterval) : tau s 0 = hL s :=
  Subtype.ext (by
    show (s : ℝ) * (1 + ((0 : unitInterval) : ℝ)) / 2 = (s : ℝ) / 2
    simp only [Set.Icc.coe_zero]; ring)

lemma tau_one_right (s : unitInterval) : tau s 1 = s :=
  Subtype.ext (by
    show (s : ℝ) * (1 + ((1 : unitInterval) : ℝ)) / 2 = (s : ℝ)
    simp only [Set.Icc.coe_one]; ring)

lemma continuous_hL : Continuous hL :=
  (continuous_subtype_val.div_const 2).subtype_mk _

lemma continuous_hR : Continuous hR :=
  ((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _

lemma continuous_tau : Continuous fun p : unitInterval × unitInterval => tau p.1 p.2 :=
  (((continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.add (continuous_subtype_val.comp continuous_snd))).div_const 2).subtype_mk _

/-! ### Coordinate maps of the cube -/

/-- Apply `g` to coordinate `j`. -/
def upd (j : ℕ) (g : unitInterval → unitInterval) (x : Q) : Q :=
  Function.update x j (g (x j))

lemma continuous_upd (j : ℕ) {g : unitInterval → unitInterval} (hg : Continuous g) :
    Continuous (upd j g) :=
  continuous_id.update j (hg.comp (continuous_apply j))

lemma upd_ins_lt {i j : ℕ} (h : j < i) (g : unitInterval → unitInterval) (a : unitInterval) (x : Q) :
    upd j g (ins i a x) = ins i a (upd j g x) := by
  funext m
  simp only [upd, ins, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma upd_ins_gt {i j : ℕ} (h : i ≤ j) (g : unitInterval → unitInterval) (a : unitInterval) (x : Q) :
    upd (j + 1) g (ins i a x) = ins i a (upd j g x) := by
  funext m
  simp only [upd, ins, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma upd_ins_eq (i : ℕ) (g : unitInterval → unitInterval) (a : unitInterval) (x : Q) :
    upd i g (ins i a x) = ins i (g a) x := by
  funext m
  simp only [upd, ins, Function.update_apply]
  split_ifs <;> first | rfl | omega

/-- Replace coordinate `j` by `tau (x j) (x (j+1))` and shift the later coordinates down. -/
noncomputable def theta (j : ℕ) (x : Q) : Q :=
  fun m => if m < j then x m else if m = j then tau (x j) (x (j + 1)) else x (m + 1)

lemma continuous_theta (j : ℕ) : Continuous (theta j) := by
  refine continuous_pi fun m => ?_
  simp only [theta]
  split_ifs
  · exact continuous_apply m
  · have h : Continuous fun x : Q => (x j, x (j + 1)) :=
      (continuous_apply j).prodMk (continuous_apply (j + 1))
    exact continuous_tau.comp h
  · exact continuous_apply (m + 1)

lemma theta_ins_lt {i j : ℕ} (h : i ≤ j) (a : unitInterval) (x : Q) :
    theta (j + 1) (ins i a x) = ins i a (theta j x) := by
  funext m
  simp only [theta, ins]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

lemma theta_ins_eq (j : ℕ) (a : unitInterval) (x : Q) :
    theta j (ins j a x) = Function.update x j (tau a (x j)) := by
  funext m
  simp only [theta, ins, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma theta_ins_succ (j : ℕ) (a : unitInterval) (x : Q) :
    theta j (ins (j + 1) a x) = Function.update x j (tau (x j) a) := by
  funext m
  simp only [theta, ins, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma theta_ins_gt {i j : ℕ} (h : j < i) (a : unitInterval) (x : Q) :
    theta j (ins (i + 1) a x) = ins i a (theta j x) := by
  funext m
  simp only [theta, ins]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-! ### Operators -/

/-- Subdivide coordinate `j`. -/
noncomputable def SL {X : Type} (j : ℕ) : Ch X →ₗ[ZMod 2] Ch X :=
  pre (upd j hL) + pre (upd j hR)

/-- Subdivide the coordinates `< j`. -/
noncomputable def Sd {X : Type} : ℕ → (Ch X →ₗ[ZMod 2] Ch X)
  | 0 => LinearMap.id
  | (j + 1) => (SL j).comp (Sd j)

/-- The one-coordinate homotopy in direction `j`. -/
noncomputable def Tj {X : Type} (j : ℕ) : Ch X →ₗ[ZMod 2] Ch X :=
  pre (theta j)

/-- Collapse coordinate `j` to `0` (produces degenerate cubes). -/
noncomputable def Zj {X : Type} (j : ℕ) : Ch X →ₗ[ZMod 2] Ch X :=
  pre (upd j (fun _ => 0))

/-- The chain homotopy between `Sd k` and the identity in degree `k`. -/
noncomputable def Dk {X : Type} (k : ℕ) : Ch X →ₗ[ZMod 2] Ch X :=
  ∑ j ∈ Finset.range k, (Tj j).comp (Sd j)

lemma Sd_zero {X : Type} (c : Ch X) : Sd 0 c = c := rfl

lemma Sd_succ {X : Type} (j : ℕ) (c : Ch X) : Sd (j + 1) c = SL j (Sd j c) := rfl

lemma SL_apply {X : Type} (j : ℕ) (c : Ch X) : SL j c = pre (upd j hL) c + pre (upd j hR) c := rfl

lemma fc_apply {X : Type} (i : ℕ) (c : Ch X) : fc i c = pre (ins i 0) c + pre (ins i 1) c := rfl

lemma pre_ins_upd_lt {X : Type} {i j : ℕ} (h : j < i) (g : unitInterval → unitInterval)
    (a : unitInterval) (c : Ch X) :
    pre (ins i a) (pre (upd j g) c) = pre (upd j g) (pre (ins i a) c) := by
  rw [pre_pre, pre_pre]
  have e : (upd j g ∘ ins i a) = (ins i a ∘ upd j g) := funext fun x => upd_ins_lt h g a x
  rw [e]

lemma pre_ins_upd_gt {X : Type} {i j : ℕ} (h : i ≤ j) (g : unitInterval → unitInterval)
    (a : unitInterval) (c : Ch X) :
    pre (ins i a) (pre (upd (j + 1) g) c) = pre (upd j g) (pre (ins i a) c) := by
  rw [pre_pre, pre_pre]
  have e : (upd (j + 1) g ∘ ins i a) = (ins i a ∘ upd j g) := funext fun x => upd_ins_gt h g a x
  rw [e]

lemma pre_ins_upd_eq {X : Type} (i : ℕ) (g : unitInterval → unitInterval) (a : unitInterval)
    (c : Ch X) : pre (ins i a) (pre (upd i g) c) = pre (ins i (g a)) c := by
  rw [pre_pre]
  have e : (upd i g ∘ ins i a) = ins i (g a) := funext fun x => upd_ins_eq i g a x
  rw [e]

lemma fc_SL_lt {X : Type} {i j : ℕ} (h : j < i) (c : Ch X) : fc i (SL j c) = SL j (fc i c) := by
  simp only [fc_apply, SL_apply, map_add, pre_ins_upd_lt h]
  abel

lemma fc_SL_gt {X : Type} {i j : ℕ} (h : i ≤ j) (c : Ch X) : fc i (SL (j + 1) c) = SL j (fc i c) := by
  simp only [fc_apply, SL_apply, map_add, pre_ins_upd_gt h]
  abel

lemma fc_SL_eq {X : Type} (i : ℕ) (c : Ch X) : fc i (SL i c) = fc i c := by
  simp only [fc_apply, SL_apply, map_add, pre_ins_upd_eq, hL_zero, hR_one, hL_one]
  have e : pre (ins i 0) c + pre (ins i (hR 0)) c + (pre (ins i (hR 0)) c + pre (ins i 1) c) =
      pre (ins i 0) c + pre (ins i 1) c + (pre (ins i (hR 0)) c + pre (ins i (hR 0)) c) := by abel
  rw [e, add_self_ch, add_zero]

/-- Faces in a direction not yet subdivided commute with `Sd`. -/
lemma fc_Sd_ge {X : Type} {i j : ℕ} (h : j ≤ i) (c : Ch X) : fc i (Sd j c) = Sd j (fc i c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Sd_succ j c, Sd_succ j (fc i c), fc_SL_lt (Nat.lt_of_succ_le h), ih (Nat.le_of_succ_le h)]

/-- The two faces in a subdivided direction: the middle faces cancel. -/
lemma fc_Sd_lt {X : Type} {i j : ℕ} (h : i ≤ j) (c : Ch X) : fc i (Sd (j + 1) c) = Sd j (fc i c) := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    rw [Sd_succ 0 c, fc_SL_eq, Sd_zero, Sd_zero]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | h1
    · rw [Sd_succ (j + 1) c, fc_SL_gt (Nat.le_of_lt_succ h1), ih (Nat.le_of_lt_succ h1)]
      rfl
    · subst h1
      rw [Sd_succ (j + 1) c, fc_SL_eq, fc_Sd_ge le_rfl]

/-- `Sd` is a chain map. -/
theorem bd_Sd {X : Type} (k : ℕ) (c : Ch X) : bd (k + 1) (Sd (k + 1) c) = Sd k (bd (k + 1) c) := by
  unfold bd
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => fc_Sd_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) c

/-! ### Faces of the one-coordinate homotopies -/

lemma pre_ins_Tj_lt {X : Type} {i j : ℕ} (h : i ≤ j) (a : unitInterval) (c : Ch X) :
    pre (ins i a) (Tj (j + 1) c) = Tj j (pre (ins i a) c) := by
  unfold Tj
  rw [pre_pre, pre_pre]
  have e : (theta (j + 1) ∘ ins i a) = (ins i a ∘ theta j) := funext fun x => theta_ins_lt h a x
  rw [e]

lemma pre_ins_Tj_gt {X : Type} {i j : ℕ} (h : j < i) (a : unitInterval) (c : Ch X) :
    pre (ins (i + 1) a) (Tj j c) = Tj j (pre (ins i a) c) := by
  unfold Tj
  rw [pre_pre, pre_pre]
  have e : (theta j ∘ ins (i + 1) a) = (ins i a ∘ theta j) := funext fun x => theta_ins_gt h a x
  rw [e]

lemma fc_Tj_lt {X : Type} {i j : ℕ} (h : i ≤ j) (c : Ch X) : fc i (Tj (j + 1) c) = Tj j (fc i c) := by
  simp only [fc_apply, map_add, pre_ins_Tj_lt h]

lemma fc_Tj_lt' {X : Type} {i j : ℕ} (h : i < j) (c : Ch X) : fc i (Tj j c) = Tj (j - 1) (fc i c) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [fc_Tj_lt (Nat.le_of_lt_succ h), Nat.add_sub_cancel]

lemma fc_Tj_gt {X : Type} {i j : ℕ} (h : j < i) (c : Ch X) : fc (i + 1) (Tj j c) = Tj j (fc i c) := by
  simp only [fc_apply, map_add, pre_ins_Tj_gt h]

lemma fc_Tj_gt' {X : Type} (j i : ℕ) (c : Ch X) :
    fc (j + 1 + 1 + i) (Tj j c) = Tj j (fc (j + 1 + i) c) := by
  have h := fc_Tj_gt (show j < j + 1 + i by omega) c
  rwa [show j + 1 + i + 1 = j + 1 + 1 + i by omega] at h

lemma fc_Tj_eq {X : Type} (j : ℕ) (c : Ch X) : fc j (Tj j c) = Zj j c + pre (upd j hR) c := by
  have e0 : (theta j ∘ ins j 0) = upd j (fun _ => 0) := by
    funext x
    show theta j (ins j 0 x) = Function.update x j 0
    rw [theta_ins_eq, tau_zero_left]
  have e1 : (theta j ∘ ins j 1) = upd j hR := by
    funext x
    show theta j (ins j 1 x) = Function.update x j (hR (x j))
    rw [theta_ins_eq, tau_one_left]
  rw [fc_apply]
  unfold Tj Zj
  rw [pre_pre, pre_pre, e0, e1]

lemma fc_Tj_succ {X : Type} (j : ℕ) (c : Ch X) : fc (j + 1) (Tj j c) = pre (upd j hL) c + c := by
  have e0 : (theta j ∘ ins (j + 1) 0) = upd j hL := by
    funext x
    show theta j (ins (j + 1) 0 x) = Function.update x j (hL (x j))
    rw [theta_ins_succ, tau_zero_right]
  have e1 : (theta j ∘ ins (j + 1) 1) = fun x => x := by
    funext x
    show theta j (ins (j + 1) 1 x) = x
    rw [theta_ins_succ, tau_one_right, Function.update_eq_self]
  rw [fc_apply]
  unfold Tj
  rw [pre_pre, pre_pre, e0, e1]
  have e2 : pre (fun x : Q => x) c = c := gm_id c
  rw [e2]

lemma bd_Tj {X : Type} (j r : ℕ) (x : Ch X) :
    bd (j + 1 + 1 + r) (Tj j x) =
      ∑ i ∈ Finset.range j, fc i (Tj j x) + fc j (Tj j x) + fc (j + 1) (Tj j x) +
        ∑ i ∈ Finset.range r, fc (j + 1 + 1 + i) (Tj j x) := by
  unfold bd
  rw [LinearMap.sum_apply, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]

lemma fc_Sd_lt' {X : Type} {i j : ℕ} (h : i < j) (c : Ch X) : fc i (Sd j c) = Sd (j - 1) (fc i c) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [fc_Sd_lt (Nat.le_of_lt_succ h), Nat.add_sub_cancel]

/-- The boundary of one summand of the homotopy. -/
lemma bd_Tj_Sd {X : Type} {j k : ℕ} (hj : j < k + 1) (c : Ch X) :
    bd (k + 1 + 1) (Tj j (Sd j c)) =
      ∑ i ∈ Finset.range j, Tj (j - 1) (Sd (j - 1) (fc i c)) +
        ∑ i ∈ Finset.range (k - j), Tj j (Sd j (fc (j + 1 + i) c)) +
        (Sd (j + 1) c + Sd j c) + Zj j (Sd j c) := by
  have h0 := bd_Tj j (k - j) (Sd j c)
  rw [show j + 1 + 1 + (k - j) = k + 1 + 1 by omega] at h0
  have s1 : ∑ i ∈ Finset.range j, fc i (Tj j (Sd j c)) =
      ∑ i ∈ Finset.range j, Tj (j - 1) (Sd (j - 1) (fc i c)) :=
    Finset.sum_congr rfl fun i hi => by
      rw [fc_Tj_lt' (Finset.mem_range.mp hi), fc_Sd_lt' (Finset.mem_range.mp hi)]
  have s2 : ∑ i ∈ Finset.range (k - j), fc (j + 1 + 1 + i) (Tj j (Sd j c)) =
      ∑ i ∈ Finset.range (k - j), Tj j (Sd j (fc (j + 1 + i) c)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [fc_Tj_gt', fc_Sd_ge (show j ≤ j + 1 + i by omega)]
  rw [h0, s1, s2, fc_Tj_eq, fc_Tj_succ, Sd_succ j c, SL_apply]
  abel

lemma sum_telescope {X : Type} (c : Ch X) (n : ℕ) :
    ∑ j ∈ Finset.range n, (Sd (j + 1) c + Sd j c) = Sd n c + c := by
  induction n with
  | zero => rw [Finset.sum_range_zero, Sd_zero, add_self_ch]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e : Sd n c + c + (Sd (n + 1) c + Sd n c) = Sd (n + 1) c + c + (Sd n c + Sd n c) := by abel
    rw [e, add_self_ch, add_zero]

lemma Dk_apply {X : Type} (k : ℕ) (c : Ch X) :
    Dk k c = ∑ j ∈ Finset.range k, Tj j (Sd j c) := by
  unfold Dk
  rw [LinearMap.sum_apply]
  rfl

/-- The homotopy identity `∂D + D∂ + Sd + id = (degenerate terms)`, in positive degree. -/
theorem homotopy_succ {X : Type} (k : ℕ) (c : Ch X) :
    bd (k + 1 + 1) (Dk (k + 1) c) + Dk k (bd (k + 1) c) + Sd (k + 1) c + c =
      ∑ j ∈ Finset.range (k + 1), Zj j (Sd j c) := by
  -- the boundary of the homotopy
  have hA : bd (k + 1 + 1) (Dk (k + 1) c) =
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1), Tj j (Sd j (fc i c)) +
        ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (k - j), Tj j (Sd j (fc (j + 1 + i) c)) +
        (Sd (k + 1) c + c) + ∑ j ∈ Finset.range (k + 1), Zj j (Sd j c) := by
    have h1 : ∑ j ∈ Finset.range (k + 1), bd (k + 1 + 1) (Tj j (Sd j c)) =
        ∑ j ∈ Finset.range (k + 1),
          (∑ i ∈ Finset.range j, Tj (j - 1) (Sd (j - 1) (fc i c)) +
            ∑ i ∈ Finset.range (k - j), Tj j (Sd j (fc (j + 1 + i) c)) +
            (Sd (j + 1) c + Sd j c) + Zj j (Sd j c)) :=
      Finset.sum_congr rfl fun j hj => bd_Tj_Sd (Finset.mem_range.mp hj) c
    rw [Dk_apply, map_sum, h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, sum_telescope]
    have p1 : ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range j, Tj (j - 1) (Sd (j - 1) (fc i c)) =
        ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1), Tj j (Sd j (fc i c)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel]
    have p2 : ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - j), Tj j (Sd j (fc (j + 1 + i) c)) =
        ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (k - j), Tj j (Sd j (fc (j + 1 + i) c)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_zero, add_zero]
    rw [p1, p2]
  -- the homotopy of the boundary
  have hB : Dk k (bd (k + 1) c) =
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1), Tj j (Sd j (fc i c)) +
        ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (k - j), Tj j (Sd j (fc (j + 1 + i) c)) := by
    rw [Dk_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    unfold bd
    rw [LinearMap.sum_apply, map_sum, map_sum, show k + 1 = j + 1 + (k - j) by omega,
      Finset.sum_range_add]
  rw [hA, hB]
  have e : ∀ p q u z : Ch X, p + q + (u + c) + z + (p + q) + u + c =
      z + ((p + q) + (p + q)) + ((u + c) + (u + c)) := by
    intro p q u z
    abel
  rw [e, add_self_ch, add_self_ch, add_zero, add_zero]

end OMA.JB


/-!
L3b_Small: the subdivision operators preserve the chain groups `Sup (T k A)`; iterated subdivision
`SdN` with its homotopy `DN`; the small chains theorem for a cover by two sets (Lebesgue number).
Source: Massey, Singular Homology Theory, Ch. II §7; Hatcher, Algebraic Topology, Prop. 2.21 (argument).
-/

namespace OMA.JB

variable {X : Type} [TopologicalSpace X]

/-! ### Membership -/

lemma upd_dep {k : ℕ} (j : ℕ) (g : unitInterval → unitInterval) {σ : Q → X} (h : Dep k σ) :
    Dep k (σ ∘ upd j g) := by
  intro x y hxy
  refine h _ _ fun m hm => ?_
  simp only [upd, Function.update_apply]
  split_ifs with h1
  · rw [hxy j (h1 ▸ hm)]
  · exact hxy m hm

lemma upd_mem_S {k : ℕ} (j : ℕ) {g : unitInterval → unitInterval} (hg : Continuous g) {A : Set X}
    {σ : Q → X} (h : σ ∈ S k A) : σ ∘ upd j g ∈ S k A :=
  ⟨h.1.comp (continuous_upd j hg), upd_dep j g h.2.1, fun x => h.2.2 _⟩

lemma upd_update_ne {j j' : ℕ} (hj : j' ≠ j) (g : unitInterval → unitInterval) (a : unitInterval)
    (x : Q) : upd j g (Function.update x j' a) = Function.update (upd j g x) j' a := by
  funext m
  simp only [upd, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma upd_update_eq (j : ℕ) (g : unitInterval → unitInterval) (a : unitInterval) (x : Q) :
    upd j g (Function.update x j a) = Function.update x j (g a) := by
  funext m
  simp only [upd, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma upd_indep (j : ℕ) {j' : ℕ} (g : unitInterval → unitInterval) {σ : Q → X} (h : Indep j' σ) :
    Indep j' (σ ∘ upd j g) := by
  intro x a
  show σ (upd j g (Function.update x j' a)) = σ (upd j g x)
  by_cases hj : j' = j
  · subst hj
    have e2 : upd j' g x = Function.update x j' (g (x j')) := rfl
    rw [upd_update_eq, e2, h, h]
  · rw [upd_update_ne hj, h]

lemma upd_mem_DG {k : ℕ} (j : ℕ) (g : unitInterval → unitInterval) {σ : Q → X} (h : σ ∈ DG X k) :
    σ ∘ upd j g ∈ DG X k :=
  ⟨upd_dep j g h.1, h.2.imp fun _ hj => ⟨hj.1, upd_indep j g hj.2⟩⟩

lemma pre_upd_mem_T {k : ℕ} (j : ℕ) {g : unitInterval → unitInterval} (hg : Continuous g) {A : Set X}
    {c : Ch X} (hc : c ∈ Sup (T k A)) : pre (upd j g) c ∈ Sup (T k A) := by
  refine gm_mem (fun σ hσ => ?_) hc
  rcases hσ with hσ | hσ
  · exact Or.inl (upd_mem_S j hg hσ)
  · exact Or.inr (upd_mem_DG j g hσ)

lemma SL_mem_T {k : ℕ} (j : ℕ) {A : Set X} {c : Ch X} (hc : c ∈ Sup (T k A)) :
    SL j c ∈ Sup (T k A) :=
  Submodule.add_mem _ (pre_upd_mem_T j continuous_hL hc) (pre_upd_mem_T j continuous_hR hc)

lemma Sd_mem_T {k : ℕ} (j : ℕ) {A : Set X} {c : Ch X} (hc : c ∈ Sup (T k A)) :
    Sd j c ∈ Sup (T k A) := by
  induction j with
  | zero => exact hc
  | succ j ih => exact SL_mem_T j ih

lemma theta_dep {k j : ℕ} (hj : j < k) {σ : Q → X} (h : Dep k σ) : Dep (k + 1) (σ ∘ theta j) := by
  intro x y hxy
  refine h _ _ fun m hm => ?_
  simp only [theta]
  split_ifs with h1 h2
  · exact hxy m (by omega)
  · rw [hxy j (by omega), hxy (j + 1) (by omega)]
  · exact hxy (m + 1) (by omega)

lemma theta_mem_S {k j : ℕ} (hj : j < k) {A : Set X} {σ : Q → X} (h : σ ∈ S k A) :
    σ ∘ theta j ∈ S (k + 1) A :=
  ⟨h.1.comp (continuous_theta j), theta_dep hj h.2.1, fun x => h.2.2 _⟩

lemma theta_update_lt {j j' : ℕ} (h : j' < j) (a : unitInterval) (x : Q) :
    theta j (Function.update x j' a) = Function.update (theta j x) j' a := by
  funext m
  simp only [theta, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma theta_update_eq (j : ℕ) (a : unitInterval) (x : Q) :
    theta j (Function.update x j a) = Function.update (theta j x) j (tau a (x (j + 1))) := by
  funext m
  simp only [theta, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma theta_update_gt {j j' : ℕ} (h : j < j') (a : unitInterval) (x : Q) :
    theta j (Function.update x (j' + 1) a) = Function.update (theta j x) j' a := by
  funext m
  simp only [theta, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma theta_indep (j : ℕ) {j' : ℕ} {σ : Q → X} (h : Indep j' σ) :
    ∃ j'', j'' ≤ j' + 1 ∧ Indep j'' (σ ∘ theta j) := by
  rcases lt_trichotomy j' j with h1 | h1 | h1
  · refine ⟨j', by omega, fun x a => ?_⟩
    show σ (theta j (Function.update x j' a)) = σ (theta j x)
    rw [theta_update_lt h1, h]
  · subst h1
    refine ⟨j', by omega, fun x a => ?_⟩
    show σ (theta j' (Function.update x j' a)) = σ (theta j' x)
    rw [theta_update_eq, h]
  · refine ⟨j' + 1, le_rfl, fun x a => ?_⟩
    show σ (theta j (Function.update x (j' + 1) a)) = σ (theta j x)
    rw [theta_update_gt h1, h]

lemma theta_mem_DG {k j : ℕ} (hj : j < k) {σ : Q → X} (h : σ ∈ DG X k) :
    σ ∘ theta j ∈ DG X (k + 1) := by
  obtain ⟨hdep, j', hj', hind⟩ := h
  obtain ⟨j'', h1, h2⟩ := theta_indep j hind
  exact ⟨theta_dep hj hdep, j'', by omega, h2⟩

lemma Tj_mem_T {k j : ℕ} (hj : j < k) {A : Set X} {c : Ch X} (hc : c ∈ Sup (T k A)) :
    Tj j c ∈ Sup (T (k + 1) A) := by
  refine gm_mem (fun σ hσ => ?_) hc
  rcases hσ with hσ | hσ
  · exact Or.inl (theta_mem_S hj hσ)
  · exact Or.inr (theta_mem_DG hj hσ)

lemma Dk_mem_T {k : ℕ} {A : Set X} {c : Ch X} (hc : c ∈ Sup (T k A)) :
    Dk k c ∈ Sup (T (k + 1) A) := by
  rw [Dk_apply]
  exact Submodule.sum_mem _ fun j hj => Tj_mem_T (Finset.mem_range.mp hj) (Sd_mem_T j hc)

lemma Zj_mem_DG {k j : ℕ} (hj : j < k) {A : Set X} {c : Ch X} (hc : c ∈ Sup (T k A)) :
    Zj j c ∈ Sup (DG X k) := by
  refine gm_mem (fun σ hσ => ?_) hc
  refine ⟨upd_dep j _ (T_dep k A hσ), j, hj, fun x a => ?_⟩
  show σ (upd j (fun _ => 0) (Function.update x j a)) = σ (upd j (fun _ => 0) x)
  have e : upd j (fun _ => (0 : unitInterval)) (Function.update x j a) =
      upd j (fun _ => (0 : unitInterval)) x := by
    rw [upd_update_eq]
    rfl
  rw [e]

/-- `Sd k` is homotopic to the identity in degree `k`, modulo degenerate chains. -/
theorem homotopy_mem {k : ℕ} {A : Set X} {c : Ch X} (hc : c ∈ Sup (T k A)) :
    c + Sd k c + bd (k + 1) (Dk k c) + Dk (k - 1) (bd k c) ∈ Sup (DG X k) := by
  cases k with
  | zero =>
    have h1 : Dk 0 c = 0 := by rw [Dk_apply, Finset.sum_range_zero]
    have h2 : bd 0 c = 0 := bd_zero c
    have e : c + Sd 0 c + bd (0 + 1) (Dk 0 c) + Dk (0 - 1) (bd 0 c) = 0 := by
      rw [Sd_zero, h1, h2, map_zero, map_zero, add_self_ch, add_zero, add_zero]
    rw [e]
    exact Submodule.zero_mem _
  | succ k =>
    have h := homotopy_succ k c
    have e : c + Sd (k + 1) c + bd (k + 1 + 1) (Dk (k + 1) c) + Dk (k + 1 - 1) (bd (k + 1) c) =
        ∑ j ∈ Finset.range (k + 1), Zj j (Sd j c) := by
      rw [← h, Nat.add_sub_cancel]
      abel
    rw [e]
    exact Submodule.sum_mem _ fun j hj => Zj_mem_DG (Finset.mem_range.mp hj) (Sd_mem_T j hc)

/-! ### Iterated subdivision -/

/-- The `m`-fold subdivision in degree `k`. -/
noncomputable def SdN {X : Type} (k : ℕ) : ℕ → (Ch X →ₗ[ZMod 2] Ch X)
  | 0 => LinearMap.id
  | (m + 1) => (Sd k).comp (SdN k m)

/-- The homotopy between the `m`-fold subdivision and the identity. -/
noncomputable def DN {X : Type} (k : ℕ) : ℕ → (Ch X →ₗ[ZMod 2] Ch X)
  | 0 => 0
  | (m + 1) => DN k m + (Dk k).comp (SdN k m)

lemma SdN_zero (k : ℕ) (c : Ch X) : SdN k 0 c = c := rfl

lemma SdN_succ (k m : ℕ) (c : Ch X) : SdN k (m + 1) c = Sd k (SdN k m c) := rfl

lemma DN_zero (k : ℕ) (c : Ch X) : DN k 0 c = 0 := rfl

lemma DN_succ (k m : ℕ) (c : Ch X) : DN k (m + 1) c = DN k m c + Dk k (SdN k m c) := rfl

lemma SdN_mem_T {k : ℕ} (m : ℕ) {A : Set X} {c : Ch X} (hc : c ∈ Sup (T k A)) :
    SdN k m c ∈ Sup (T k A) := by
  induction m with
  | zero => exact hc
  | succ m ih => exact Sd_mem_T k ih

lemma DN_mem_T {k : ℕ} (m : ℕ) {A : Set X} {c : Ch X} (hc : c ∈ Sup (T k A)) :
    DN k m c ∈ Sup (T (k + 1) A) := by
  induction m with
  | zero => exact Submodule.zero_mem _
  | succ m ih => exact Submodule.add_mem _ ih (Dk_mem_T (SdN_mem_T m hc))

lemma bd_Sd' (k : ℕ) (c : Ch X) : bd k (Sd k c) = Sd (k - 1) (bd k c) := by
  cases k with
  | zero => rw [bd_zero, bd_zero, map_zero]
  | succ k => exact bd_Sd k c

lemma bd_SdN (k m : ℕ) (c : Ch X) : bd k (SdN k m c) = SdN (k - 1) m (bd k c) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [SdN_succ, bd_Sd', ih, SdN_succ]

/-- The `m`-fold subdivision is homotopic to the identity modulo degenerate chains. -/
theorem homotopyN {k : ℕ} (m : ℕ) {A : Set X} {c : Ch X} (hc : c ∈ Sup (T k A)) :
    c + SdN k m c + bd (k + 1) (DN k m c) + DN (k - 1) m (bd k c) ∈ Sup (DG X k) := by
  induction m with
  | zero =>
    have e : c + SdN k 0 c + bd (k + 1) (DN k 0 c) + DN (k - 1) 0 (bd k c) = 0 := by
      rw [SdN_zero, DN_zero k c, DN_zero (k - 1) (bd k c), map_zero, add_self_ch, add_zero, add_zero]
    rw [e]
    exact Submodule.zero_mem _
  | succ m ih =>
    have hs : SdN k m c ∈ Sup (T k A) := SdN_mem_T m hc
    have h2 := homotopy_mem hs
    rw [bd_SdN] at h2
    have e2 : ∀ a s b1 n1 t b2 n2 : Ch X,
        a + t + (b1 + b2) + (n1 + n2) = (a + s + b1 + n1) + (s + t + b2 + n2) := by
      intro a s b1 n1 t b2 n2
      have e3 : (a + s + b1 + n1) + (s + t + b2 + n2) = a + t + (b1 + b2) + (n1 + n2) + (s + s) := by
        abel
      rw [e3, add_self_ch, add_zero]
    have e : c + SdN k (m + 1) c + bd (k + 1) (DN k (m + 1) c) + DN (k - 1) (m + 1) (bd k c) =
        (c + SdN k m c + bd (k + 1) (DN k m c) + DN (k - 1) m (bd k c)) +
          (SdN k m c + Sd k (SdN k m c) + bd (k + 1) (Dk k (SdN k m c)) +
            Dk (k - 1) (SdN (k - 1) m (bd k c))) := by
      rw [SdN_succ, DN_succ k m c, DN_succ (k - 1) m (bd k c), map_add]
      exact e2 _ _ _ _ _ _ _
    rw [e]
    exact Submodule.add_mem _ ih h2

/-! ### Small cubes -/

/-- `g` contracts each of the first `k` coordinates by the factor `2^{-m}`. -/
def Con (k m : ℕ) (g : Q → Q) : Prop :=
  ∀ x y : Q, ∀ j, j < k →
    |((g x j : unitInterval) : ℝ) - ((g y j : unitInterval) : ℝ)| ≤
      (1 / 2 : ℝ) ^ m * |((x j : unitInterval) : ℝ) - ((y j : unitInterval) : ℝ)|

/-- `u` halves the coordinates `< j0` and does not expand any coordinate. -/
def Hf (j0 : ℕ) (u : Q → Q) : Prop :=
  ∀ x y : Q, ∀ j,
    (j < j0 → |((u x j : unitInterval) : ℝ) - ((u y j : unitInterval) : ℝ)| ≤
      (1 / 2 : ℝ) * |((x j : unitInterval) : ℝ) - ((y j : unitInterval) : ℝ)|) ∧
    |((u x j : unitInterval) : ℝ) - ((u y j : unitInterval) : ℝ)| ≤
      |((x j : unitInterval) : ℝ) - ((y j : unitInterval) : ℝ)|

lemma hL_dist (s t : unitInterval) :
    |((hL s : unitInterval) : ℝ) - ((hL t : unitInterval) : ℝ)| = (1 / 2 : ℝ) * |(s : ℝ) - (t : ℝ)| := by
  show |(s : ℝ) / 2 - (t : ℝ) / 2| = (1 / 2 : ℝ) * |(s : ℝ) - (t : ℝ)|
  rw [show (s : ℝ) / 2 - (t : ℝ) / 2 = (1 / 2 : ℝ) * ((s : ℝ) - (t : ℝ)) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

lemma hR_dist (s t : unitInterval) :
    |((hR s : unitInterval) : ℝ) - ((hR t : unitInterval) : ℝ)| = (1 / 2 : ℝ) * |(s : ℝ) - (t : ℝ)| := by
  show |(1 + (s : ℝ)) / 2 - (1 + (t : ℝ)) / 2| = (1 / 2 : ℝ) * |(s : ℝ) - (t : ℝ)|
  rw [show (1 + (s : ℝ)) / 2 - (1 + (t : ℝ)) / 2 = (1 / 2 : ℝ) * ((s : ℝ) - (t : ℝ)) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

lemma Hf_step {j0 : ℕ} {u : Q → Q} (hu : Hf j0 u) {g : unitInterval → unitInterval}
    (hg : ∀ s t : unitInterval,
      |((g s : unitInterval) : ℝ) - ((g t : unitInterval) : ℝ)| = (1 / 2 : ℝ) * |(s : ℝ) - (t : ℝ)|) :
    Hf (j0 + 1) (u ∘ upd j0 g) := by
  intro x y j
  have key : |((upd j0 g x j : unitInterval) : ℝ) - ((upd j0 g y j : unitInterval) : ℝ)| ≤
      (if j = j0 then (1 / 2 : ℝ) else 1) * |((x j : unitInterval) : ℝ) - ((y j : unitInterval) : ℝ)| := by
    by_cases hj : j = j0
    · subst hj
      simp only [upd, Function.update_self, if_true]
      exact le_of_eq (hg _ _)
    · simp only [upd, Function.update_of_ne hj, if_neg hj, one_mul]
      exact le_rfl
  have hnn : 0 ≤ |((x j : unitInterval) : ℝ) - ((y j : unitInterval) : ℝ)| := abs_nonneg _
  have h1 := (hu (upd j0 g x) (upd j0 g y) j).1
  have h2 := (hu (upd j0 g x) (upd j0 g y) j).2
  constructor
  · intro hlt
    by_cases hj : j = j0
    · rw [if_pos hj] at key
      exact le_trans h2 key
    · rw [if_neg hj, one_mul] at key
      have h3 := h1 (by omega)
      calc _ ≤ (1 / 2 : ℝ) * |((upd j0 g x j : unitInterval) : ℝ) - ((upd j0 g y j : unitInterval) : ℝ)| := h3
        _ ≤ (1 / 2 : ℝ) * |((x j : unitInterval) : ℝ) - ((y j : unitInterval) : ℝ)| :=
          mul_le_mul_of_nonneg_left key (by norm_num)
  · refine le_trans h2 (le_trans key ?_)
    by_cases hj : j = j0
    · rw [if_pos hj]
      linarith
    · rw [if_neg hj, one_mul]

/-- The cubes of `Sd j0 τ` are of the form `τ ∘ u` with `u` halving the first `j0` coordinates. -/
lemma Sd_support (j0 : ℕ) (τ : Q → X) :
    Sd j0 (Finsupp.single τ 1) ∈ Sup {ρ : Q → X | ∃ u, Hf j0 u ∧ ρ = τ ∘ u} := by
  induction j0 with
  | zero =>
    rw [Sd_zero]
    have h : τ ∈ {ρ : Q → X | ∃ u, Hf 0 u ∧ ρ = τ ∘ u} :=
      ⟨fun x => x, fun x y j => ⟨fun h => absurd h (Nat.not_lt_zero j), le_rfl⟩, rfl⟩
    exact single_mem h 1
  | succ j0 ih =>
    rw [Sd_succ]
    refine lin_mem (SL j0) (fun ρ hρ => ?_) ih
    obtain ⟨u, hu, rfl⟩ := hρ
    rw [SL_apply, pre_single, pre_single]
    have h1 : (τ ∘ u) ∘ upd j0 hL ∈ {ρ : Q → X | ∃ u', Hf (j0 + 1) u' ∧ ρ = τ ∘ u'} :=
      ⟨u ∘ upd j0 hL, Hf_step hu hL_dist, rfl⟩
    have h2 : (τ ∘ u) ∘ upd j0 hR ∈ {ρ : Q → X | ∃ u', Hf (j0 + 1) u' ∧ ρ = τ ∘ u'} :=
      ⟨u ∘ upd j0 hR, Hf_step hu hR_dist, rfl⟩
    exact Submodule.add_mem _ (single_mem h1 1) (single_mem h2 1)

lemma Con_step {k m : ℕ} {g u : Q → Q} (hg : Con k m g) (hu : Hf k u) : Con k (m + 1) (g ∘ u) := by
  intro x y j hj
  have h1 := hg (u x) (u y) j hj
  have h2 := (hu x y j).1 hj
  have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  calc |((g (u x) j : unitInterval) : ℝ) - ((g (u y) j : unitInterval) : ℝ)|
      ≤ (1 / 2 : ℝ) ^ m * |((u x j : unitInterval) : ℝ) - ((u y j : unitInterval) : ℝ)| := h1
    _ ≤ (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) * |((x j : unitInterval) : ℝ) - ((y j : unitInterval) : ℝ)|) :=
        mul_le_mul_of_nonneg_left h2 h3
    _ = (1 / 2 : ℝ) ^ (m + 1) * |((x j : unitInterval) : ℝ) - ((y j : unitInterval) : ℝ)| := by
        rw [pow_succ, mul_assoc]

/-- The cubes of the `m`-fold subdivision of `σ` are of the form `σ ∘ g` with `g` contracting by
`2^{-m}`. -/
lemma SdN_support (k m : ℕ) (σ : Q → X) :
    SdN k m (Finsupp.single σ 1) ∈ Sup {ρ : Q → X | ∃ g, Con k m g ∧ ρ = σ ∘ g} := by
  induction m with
  | zero =>
    rw [SdN_zero]
    have h : σ ∈ {ρ : Q → X | ∃ g, Con k 0 g ∧ ρ = σ ∘ g} :=
      ⟨fun x => x, fun x y j _ => by rw [pow_zero, one_mul], rfl⟩
    exact single_mem h 1
  | succ m ih =>
    rw [SdN_succ]
    refine lin_mem (Sd k) (fun ρ hρ => ?_) ih
    obtain ⟨g, hg, rfl⟩ := hρ
    refine sup_mono ?_ (Sd_support k (σ ∘ g))
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨g ∘ u, Con_step hg hu, rfl⟩

lemma abs_sub_le_one (s t : unitInterval) : |(s : ℝ) - (t : ℝ)| ≤ 1 := by
  have h1 := s.2.1
  have h2 := s.2.2
  have h3 := t.2.1
  have h4 := t.2.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Lebesgue number argument: sufficiently contracted reparametrisations of a cube of `W` land in
one of the two sets whose interiors cover `W`. -/
lemma small_cube {k : ℕ} {W U V : Set X} (hW : W ⊆ interior U ∪ interior V) {σ : Q → X}
    (hσ : σ ∈ S k W) :
    ∃ m, ∀ g, Con k m g → (∀ x, σ (g x) ∈ U) ∨ (∀ x, σ (g x) ∈ V) := by
  classical
  let ext : (Fin k → unitInterval) → Q := fun y m => if h : m < k then y ⟨m, h⟩ else 0
  have hext : Continuous ext := by
    refine continuous_pi fun m => ?_
    by_cases h : m < k
    · have e : (fun y : Fin k → unitInterval => ext y m) = fun y => y ⟨m, h⟩ := by
        funext y
        show (if h : m < k then y ⟨m, h⟩ else 0) = y ⟨m, h⟩
        rw [dif_pos h]
      rw [e]
      exact continuous_apply _
    · have e : (fun y : Fin k → unitInterval => ext y m) = fun _ => 0 := by
        funext y
        show (if h : m < k then y ⟨m, h⟩ else 0) = 0
        rw [dif_neg h]
      rw [e]
      exact continuous_const
  have hres : ∀ x : Q, σ x = σ (ext fun i => x i) := by
    intro x
    refine hσ.2.1 _ _ fun m hm => ?_
    show x m = if h : m < k then x m else 0
    rw [dif_pos hm]
  let c : Bool → Set (Fin k → unitInterval) := fun b =>
    if b then (σ ∘ ext) ⁻¹' interior U else (σ ∘ ext) ⁻¹' interior V
  have hc1 : ∀ b, IsOpen (c b) := by
    intro b
    cases b
    · exact isOpen_interior.preimage (hσ.1.comp hext)
    · exact isOpen_interior.preimage (hσ.1.comp hext)
  have hc2 : (Set.univ : Set (Fin k → unitInterval)) ⊆ ⋃ b, c b := by
    intro y _
    rcases hW (hσ.2.2 (ext y)) with h | h
    · exact Set.mem_iUnion.mpr ⟨true, h⟩
    · exact Set.mem_iUnion.mpr ⟨false, h⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc1 hc2
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, fun g hg => ?_⟩
  let x0 : Q := fun _ => 0
  obtain ⟨b, hb⟩ := hball (fun i => g x0 i) (Set.mem_univ _)
  have hin : ∀ x : Q, (fun i : Fin k => g x i) ∈ Metric.ball (fun i : Fin k => g x0 i) δ := by
    intro x
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    have h1 := hg x x0 i i.2
    have h2 := abs_sub_le_one (x i) (x0 i)
    have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    have h4 : |((g x i : unitInterval) : ℝ) - ((g x0 i : unitInterval) : ℝ)| ≤ (1 / 2 : ℝ) ^ m := by
      calc _ ≤ (1 / 2 : ℝ) ^ m * |((x i : unitInterval) : ℝ) - ((x0 i : unitInterval) : ℝ)| := h1
        _ ≤ (1 / 2 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left h2 h3
        _ = (1 / 2 : ℝ) ^ m := mul_one _
    show dist ((g x i : unitInterval) : ℝ) ((g x0 i : unitInterval) : ℝ) < δ
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h4 hm
  cases b
  · right
    intro x
    rw [hres (g x)]
    exact interior_subset (hb (hin x))
  · left
    intro x
    rw [hres (g x)]
    exact interior_subset (hb (hin x))

/-- A subdivided chain of a small set stays small. -/
lemma Sd_mem_union {k : ℕ} {B1 B2 : Set X} {c : Ch X} (hc : c ∈ Sup (T k B1 ∪ T k B2)) :
    Sd k c ∈ Sup (T k B1 ∪ T k B2) := by
  refine lin_mem (Sd k) (fun ρ hρ => ?_) hc
  rcases hρ with h | h
  · exact sup_mono Set.subset_union_left (Sd_mem_T k (single_mem h 1))
  · exact sup_mono Set.subset_union_right (Sd_mem_T k (single_mem h 1))

lemma SdN_mem_union {k : ℕ} {B1 B2 : Set X} {c : Ch X} {m m' : ℕ} (hmm : m ≤ m')
    (hc : SdN k m c ∈ Sup (T k B1 ∪ T k B2)) : SdN k m' c ∈ Sup (T k B1 ∪ T k B2) := by
  induction m', hmm using Nat.le_induction with
  | base => exact hc
  | succ n _ ih => exact Sd_mem_union ih

/-- For a cube of `W`, some iterated subdivision is small. -/
lemma small_single {k : ℕ} {W U V : Set X} (hW : W ⊆ interior U ∪ interior V) {σ : Q → X}
    (hσ : σ ∈ T k W) :
    ∃ m, SdN k m (Finsupp.single σ 1) ∈ Sup (T k (W ∩ U) ∪ T k (W ∩ V)) := by
  rcases hσ with hσ | hσ
  · obtain ⟨m, hm⟩ := small_cube hW hσ
    refine ⟨m, ?_⟩
    have h1 : SdN k m (Finsupp.single σ 1) ∈ Sup (T k W) :=
      SdN_mem_T m (single_mem (Or.inl hσ) 1)
    have h2 := SdN_support k m σ
    have h3 : SdN k m (Finsupp.single σ 1) ∈
        Sup (T k W ∩ {ρ : Q → X | ∃ g, Con k m g ∧ ρ = σ ∘ g}) := by
      show _ ∈ Finsupp.supported (ZMod 2) (ZMod 2) _
      rw [Finsupp.supported_inter]
      exact ⟨h1, h2⟩
    refine sup_mono ?_ h3
    rintro ρ ⟨hρT, g, hg, rfl⟩
    rcases hρT with hρ | hρ
    · rcases hm g hg with h | h
      · exact Or.inl (Or.inl ⟨hρ.1, hρ.2.1, fun x => ⟨hρ.2.2 x, h x⟩⟩)
      · exact Or.inr (Or.inl ⟨hρ.1, hρ.2.1, fun x => ⟨hρ.2.2 x, h x⟩⟩)
    · exact Or.inl (Or.inr hρ)
  · exact ⟨0, sup_mono Set.subset_union_left (single_mem (Or.inr hσ) 1)⟩

/-- For a chain of `W`, some iterated subdivision is small. -/
lemma small_chain {k : ℕ} {W U V : Set X} (hW : W ⊆ interior U ∪ interior V) {c : Ch X}
    (hc : c ∈ Sup (T k W)) :
    ∃ m, SdN k m c ∈ Sup (T k (W ∩ U) ∪ T k (W ∩ V)) := by
  let N : Submodule (ZMod 2) (Ch X) :=
    { carrier := {c | ∃ m, SdN k m c ∈ Sup (T k (W ∩ U) ∪ T k (W ∩ V))}
      add_mem' := by
        rintro a b ⟨m, hm⟩ ⟨m', hm'⟩
        refine ⟨max m m', ?_⟩
        rw [map_add]
        exact Submodule.add_mem _ (SdN_mem_union (le_max_left m m') hm)
          (SdN_mem_union (le_max_right m m') hm')
      zero_mem' := ⟨0, by rw [map_zero]; exact Submodule.zero_mem _⟩
      smul_mem' := by
        rintro r a ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [map_smul]
        exact Submodule.smul_mem _ r hm }
  have h1 : Sup (T k W) ≤ N := by
    show Finsupp.supported (ZMod 2) (ZMod 2) (T k W) ≤ N
    rw [Finsupp.supported_eq_span_single]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact small_single hW hσ
  exact h1 hc

/-- The small chains theorem for a cover by two sets, with the homotopy to the subdivided chain. -/
theorem small_chains {k : ℕ} {W U V : Set X} (hW : W ⊆ interior U ∪ interior V) {w : Ch X}
    (hw : w ∈ Sup (T k W)) :
    ∃ (D' : Ch X →ₗ[ZMod 2] Ch X) (p q e : Ch X),
      (∀ (B : Set X) (c : Ch X), c ∈ Sup (T (k - 1) B) → D' c ∈ Sup (T k B)) ∧
      p ∈ Sup (T k (W ∩ U)) ∧ q ∈ Sup (T k (W ∩ V)) ∧ e ∈ Sup (T (k + 1) W) ∧
      w + (p + q) + bd (k + 1) e + D' (bd k w) ∈ Sup (DG X k) := by
  obtain ⟨m, hm⟩ := small_chain hW hw
  obtain ⟨p, q, hp, hq, hpq⟩ := sup_union hm
  have hh := homotopyN m hw
  rw [hpq] at hh
  cases k with
  | zero =>
    refine ⟨0, p, q, DN 0 m w, fun B c _ => ?_, hp, hq, DN_mem_T m hw, ?_⟩
    · rw [LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · rw [bd_zero, map_zero] at hh
      rw [LinearMap.zero_apply]
      exact hh
  | succ k =>
    refine ⟨DN k m, p, q, DN (k + 1) m w, fun B c hc => ?_, hp, hq, DN_mem_T m hw, hh⟩
    exact DN_mem_T m hc

end OMA.JB


/-!
L4_Exact: formal consequences of the small chains theorem, in predicate form:
excision, the relative Mayer-Vietoris sequence (gluing, injectivity, the connecting correspondence),
the exact sequence of a triple, deformation retracts, compact supports, homology of a point.
Source: Hatcher, Algebraic Topology, §2.1 (excision, Mayer-Vietoris), §2.2; Massey, Singular Homology
Theory, Ch. II-III.
-/

namespace OMA.JB

variable {X : Type} [TopologicalSpace X]

lemma add_cancel_left_ch (c d : Ch X) : c + (c + d) = d := by
  rw [← add_assoc, add_self_ch, zero_add]

/-- In characteristic 2 an identity may be checked over the integers after adding doubled terms. -/
lemma eq_of_dbl {x y p n : Ch X} (h : x + (p + p) = y + (n + n)) : x = y := by
  rwa [add_self_ch, add_self_ch, add_zero, add_zero] at h

lemma bd_mem_T' {k : ℕ} {A : Set X} {c : Ch X} (hc : c ∈ Sup (T (k + 1) A)) :
    bd (k + 1) c ∈ Sup (T k A) :=
  bd_mem_T hc

lemma bd_mem_DG' {k : ℕ} {c : Ch X} (hc : c ∈ Sup (DG X (k + 1))) : bd (k + 1) c ∈ Sup (DG X k) :=
  bd_mem_DG hc

lemma cyc_succ {k : ℕ} {A B : Set X} {c : Ch X} (h : c ∈ Sup (T (k + 1) A))
    (h' : bd (k + 1) c ∈ Sup (T k B)) : Cyc (k + 1) A B c :=
  ⟨h, h'⟩

lemma cyc_bd_mem {k : ℕ} {A B : Set X} {c : Ch X} (h : Cyc (k + 1) A B c) :
    bd (k + 1) c ∈ Sup (T k B) :=
  h.2

lemma dg_mem_T {k : ℕ} (A : Set X) {c : Ch X} (h : c ∈ Sup (DG X k)) : c ∈ Sup (T k A) :=
  sup_mono (DG_sub_T k A) h

/-! ### Excisive couples -/

/-- `A`, `B` form an excisive couple: chains of `A ∪ B` are, up to a natural homotopy, sums of chains
of `A` and chains of `B`. -/
def Small (A B : Set X) : Prop :=
  ∀ (k : ℕ) (w : Ch X), w ∈ Sup (T k (A ∪ B)) →
    ∃ (D' : Ch X →ₗ[ZMod 2] Ch X) (p q e : Ch X),
      (∀ (C : Set X) (c : Ch X), c ∈ Sup (T (k - 1) C) → D' c ∈ Sup (T k C)) ∧
      p ∈ Sup (T k A) ∧ q ∈ Sup (T k B) ∧ e ∈ Sup (T (k + 1) (A ∪ B)) ∧
      w + (p + q) + bd (k + 1) e + D' (bd k w) ∈ Sup (DG X k)

lemma small_of_cover {A B U V : Set X} (h : A ∪ B ⊆ interior U ∪ interior V)
    (hA : (A ∪ B) ∩ U ⊆ A) (hB : (A ∪ B) ∩ V ⊆ B) : Small A B := by
  intro k w hw
  obtain ⟨D', p, q, e, hD, hp, hq, he, hh⟩ := small_chains h hw
  exact ⟨D', p, q, e, hD, sup_mono (T_mono k hA) hp, sup_mono (T_mono k hB) hq, he, hh⟩

lemma small_of_open {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) : Small A B :=
  small_of_cover (U := A) (V := B) (by rw [hA.interior_eq, hB.interior_eq])
    Set.inter_subset_right Set.inter_subset_right

/-! ### Excision -/

/-- Excision, surjectivity: a relative cycle of `(P ∪ Q', Q')` is homologous to one of `(P, P ∩ Q')`. -/
theorem exc_surj {P Q' : Set X} (hs : Small P Q') {k : ℕ} {c : Ch X} (hc : Cyc k (P ∪ Q') Q' c) :
    ∃ c', Cyc k P (P ∩ Q') c' ∧ Bdy k (P ∪ Q') Q' (c + c') := by
  obtain ⟨D', p, q, e, hD, hp, hq, he, hg⟩ := hs k c hc.1
  refine ⟨p, ⟨hp, ?_⟩, e, he, ?_⟩
  · refine sup_T_inter _ _ _ (bd_mem_T hp) ?_
    have h1 : bd k p = bd k (c + (p + q) + bd (k + 1) e + D' (bd k c)) +
        (bd k c + bd k q + bd k (D' (bd k c))) := by
      simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
      exact eq_of_dbl (p := bd k (D' (bd k c)) + bd k c + bd k q) (n := 0) (by abel)
    rw [h1]
    exact Submodule.add_mem _ (dg_mem_T _ (bd_mem_DG hg))
      (Submodule.add_mem _ (Submodule.add_mem _ hc.2 (bd_mem_T hq)) (bd_mem_T (hD _ _ hc.2)))
  · have h1 : c + p + bd (k + 1) e =
        (c + (p + q) + bd (k + 1) e + D' (bd k c)) + (q + D' (bd k c)) := by
      exact eq_of_dbl (p := D' (bd k c) + q) (n := 0) (by abel)
    rw [h1]
    exact Submodule.add_mem _ (dg_mem_T _ hg) (Submodule.add_mem _ hq (hD _ _ hc.2))

/-- Excision, injectivity. -/
theorem exc_inj {P Q' : Set X} (hs : Small P Q') {k : ℕ} {c : Ch X} (hc : c ∈ Sup (T k P))
    (hb : Bdy k (P ∪ Q') Q' c) : Bdy k P (P ∩ Q') c := by
  obtain ⟨d, hd, hr⟩ := hb
  obtain ⟨D', p, q, e, hD, hp, hq, he, hg⟩ := hs (k + 1) d hd
  have hD' : ∀ (C : Set X) (c : Ch X), c ∈ Sup (T k C) → D' c ∈ Sup (T (k + 1) C) :=
    fun C c h => hD C c h
  have hpd : p + D' c ∈ Sup (T (k + 1) P) := Submodule.add_mem _ hp (hD' P c hc)
  refine ⟨p + D' c, hpd, sup_T_inter _ _ _ ?_ ?_⟩
  · exact Submodule.add_mem _ hc (bd_mem_T' hpd)
  · have h1 : c + bd (k + 1) (p + D' c) =
        bd (k + 1) (d + (p + q) + bd (k + 1 + 1) e + D' (bd (k + 1) d)) +
          ((c + bd (k + 1) d) + bd (k + 1) q + bd (k + 1) (D' (c + bd (k + 1) d))) := by
      simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
      exact eq_of_dbl (p := bd (k + 1) (D' (bd (k + 1) d)) + bd (k + 1) d + bd (k + 1) q) (n := 0) (by abel)
    rw [h1]
    exact Submodule.add_mem _ (dg_mem_T _ (bd_mem_DG' hg))
      (Submodule.add_mem _ (Submodule.add_mem _ hr (bd_mem_T' hq)) (bd_mem_T' (hD' _ _ hr)))

/-! ### Relative Mayer-Vietoris -/

/-- Gluing: two relative cycles of `(F, U)` and `(F, V)` that agree in `(F, U ∪ V)` come from a relative
cycle of `(F, U ∩ V)`. -/
theorem mv_glue {F U V : Set X} (hs : Small U V) (hU : U ⊆ F) (hV : V ⊆ F) {k : ℕ} {z1 z2 : Ch X}
    (h1 : Cyc k F U z1) (h2 : Cyc k F V z2) (hb : Bdy k F (U ∪ V) (z1 + z2)) :
    ∃ z, Cyc k F (U ∩ V) z ∧ Bdy k F U (z + z1) ∧ Bdy k F V (z + z2) := by
  obtain ⟨d, hd, hsm⟩ := hb
  obtain ⟨D', p, q, e, hD, hp, hq, he, hg⟩ := hs k _ hsm
  have hUV : U ∪ V ⊆ F := Set.union_subset hU hV
  have hzU : (z1 + p + D' (bd k z1)) + z1 ∈ Sup (T k U) := by
    have e1 : (z1 + p + D' (bd k z1)) + z1 = p + D' (bd k z1) := by
      exact eq_of_dbl (p := 0) (n := z1) (by abel)
    rw [e1]
    exact Submodule.add_mem _ hp (hD U _ h1.2)
  have hzV : (z1 + p + D' (bd k z1)) + z2 + bd (k + 1) (d + e) ∈ Sup (T k V) := by
    have e1 : (z1 + p + D' (bd k z1)) + z2 + bd (k + 1) (d + e) =
        (z1 + z2 + bd (k + 1) d + (p + q) + bd (k + 1) e + D' (bd k (z1 + z2 + bd (k + 1) d))) +
          (q + D' (bd k z2)) := by
      simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
      exact eq_of_dbl (p := D' (bd k z2) + q) (n := 0) (by abel)
    rw [e1]
    exact Submodule.add_mem _ (dg_mem_T _ hg) (Submodule.add_mem _ hq (hD V _ h2.2))
  have hzF : z1 + p + D' (bd k z1) ∈ Sup (T k F) :=
    Submodule.add_mem _ (Submodule.add_mem _ h1.1 (sup_mono (T_mono k hU) hp))
      (sup_mono (T_mono k hU) (hD U _ h1.2))
  refine ⟨z1 + p + D' (bd k z1), ⟨hzF, sup_T_inter _ _ _ ?_ ?_⟩, bdy_of_mem F hzU,
    d + e, Submodule.add_mem _ hd (sup_mono (T_mono _ hUV) he), hzV⟩
  · have e1 : bd k (z1 + p + D' (bd k z1)) = bd k ((z1 + p + D' (bd k z1)) + z1) + bd k z1 := by
      simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
      exact eq_of_dbl (p := bd k z1) (n := 0) (by abel)
    rw [e1]
    exact Submodule.add_mem _ (bd_mem_T hzU) h1.2
  · have e1 : bd k (z1 + p + D' (bd k z1)) =
        bd k ((z1 + p + D' (bd k z1)) + z2 + bd (k + 1) (d + e)) + bd k z2 := by
      simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
      exact eq_of_dbl (p := bd k z2) (n := 0) (by abel)
    rw [e1]
    exact Submodule.add_mem _ (bd_mem_T hzV) h2.2

/-- Injectivity: a chain that bounds in `(F, U)` and in `(F, V)` bounds in `(F, U ∩ V)`, provided
`H_{k+1}(F, U ∪ V) = 0`. -/
theorem mv_inj {F U V : Set X} (hs : Small U V) (hU : U ⊆ F) (hV : V ⊆ F) {k : ℕ} {z : Ch X}
    (ht : Triv (k + 1) F (U ∪ V)) (hbU : Bdy k F U z) (hbV : Bdy k F V z) :
    Bdy k F (U ∩ V) z := by
  obtain ⟨a, ha, hau⟩ := hbU
  obtain ⟨b, hb, hbv⟩ := hbV
  have hcyc : Cyc (k + 1) F (U ∪ V) (a + b) := by
    refine cyc_succ (Submodule.add_mem _ ha hb) ?_
    have e1 : bd (k + 1) (a + b) = (z + bd (k + 1) a) + (z + bd (k + 1) b) := by
      simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
      exact eq_of_dbl (p := z) (n := 0) (by abel)
    rw [e1]
    exact Submodule.add_mem _ (sup_mono (T_mono k Set.subset_union_left) hau)
      (sup_mono (T_mono k Set.subset_union_right) hbv)
  obtain ⟨d, hd, hsm⟩ := ht _ hcyc
  obtain ⟨D', p, q, e, hD, hp, hq, he, hg⟩ := hs (k + 1) _ hsm
  have hD' : ∀ (C : Set X) (c : Ch X), c ∈ Sup (T k C) → D' c ∈ Sup (T (k + 1) C) :=
    fun C c h => hD C c h
  have hw : a + p + D' (z + bd (k + 1) a) ∈ Sup (T (k + 1) F) :=
    Submodule.add_mem _ (Submodule.add_mem _ ha (sup_mono (T_mono _ hU) hp))
      (sup_mono (T_mono _ hU) (hD' U _ hau))
  refine ⟨a + p + D' (z + bd (k + 1) a), hw, sup_T_inter _ _ _ ?_ ?_⟩
  · have e1 : z + bd (k + 1) (a + p + D' (z + bd (k + 1) a)) =
        (z + bd (k + 1) a) + bd (k + 1) p + bd (k + 1) (D' (z + bd (k + 1) a)) := by
      simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
      abel
    rw [e1]
    exact Submodule.add_mem _ (Submodule.add_mem _ hau (bd_mem_T' hp)) (bd_mem_T' (hD' U _ hau))
  · have e1 : z + bd (k + 1) (a + p + D' (z + bd (k + 1) a)) =
        bd (k + 1) (a + b + bd (k + 1 + 1) d + (p + q) + bd (k + 1 + 1) e +
          D' (bd (k + 1) (a + b + bd (k + 1 + 1) d))) +
        ((z + bd (k + 1) b) + bd (k + 1) q + bd (k + 1) (D' (z + bd (k + 1) b))) := by
      simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
      exact eq_of_dbl (p := bd (k + 1) (D' (bd (k + 1) b)) + bd (k + 1) b + bd (k + 1) q) (n := 0) (by abel)
    rw [e1]
    exact Submodule.add_mem _ (dg_mem_T _ (bd_mem_DG' hg))
      (Submodule.add_mem _ (Submodule.add_mem _ hbv (bd_mem_T' hq)) (bd_mem_T' (hD' V _ hbv)))

/-- The Mayer-Vietoris connecting relation between `H_{k+1}(F, A ∪ B)` and `H_k(F, A ∩ B)`. -/
def MVrel (k : ℕ) (F A B : Set X) (y z : Ch X) : Prop :=
  ∃ e u v, e ∈ Sup (T (k + 1) (A ∪ B)) ∧ u ∈ Sup (T k A) ∧ v ∈ Sup (T k B) ∧
    bd (k + 1) (y + e) + (u + v) ∈ Sup (DG X k) ∧ Bdy k F (A ∩ B) (z + v)

/-- If `H_j(F, A) = H_j(F, B) = 0` for `j = k, k + 1`, the connecting relation is an isomorphism
`H_{k+1}(F, A ∪ B) ≅ H_k(F, A ∩ B)`. -/
theorem mv_shift {F A B : Set X} (hs : Small A B) (hA : A ⊆ F) (hB : B ⊆ F) {k : ℕ}
    (hA0 : Triv k F A) (hB0 : Triv k F B) (hA1 : Triv (k + 1) F A) (hB1 : Triv (k + 1) F B) :
    Corr (k + 1) F (A ∪ B) k F (A ∩ B) (MVrel k F A B) := by
  have hAB : A ∪ B ⊆ F := Set.union_subset hA hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- left
    intro y hy
    obtain ⟨D', p, q, e, hD, hp, hq, he, hg⟩ := hs k _ (cyc_bd_mem hy)
    have hg' : bd (k + 1) (y + e) + (p + q) ∈ Sup (DG X k) := by
      have e1 : bd (k + 1) (y + e) + (p + q) =
          bd (k + 1) y + (p + q) + bd (k + 1) e + D' (bd k (bd (k + 1) y)) := by
        simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
        abel
      rw [e1]
      exact hg
    refine ⟨q, ⟨sup_mono (T_mono k hB) hq, sup_T_inter _ _ _ ?_ (bd_mem_T hq)⟩,
      e, p, q, he, hp, hq, hg', ?_⟩
    · have e1 : bd k q = bd k (bd (k + 1) (y + e) + (p + q)) + bd k p := by
        simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
        exact eq_of_dbl (p := bd k p) (n := 0) (by abel)
      rw [e1]
      exact Submodule.add_mem _ (dg_mem_T _ (bd_mem_DG hg')) (bd_mem_T hp)
    · rw [add_self_ch]
      exact bdy_zero _ _ _
  · -- right
    intro z hz
    obtain ⟨a, ha, hau⟩ := hA0 z (hz.mono subset_rfl Set.inter_subset_left)
    obtain ⟨b, hb, hbv⟩ := hB0 z (hz.mono subset_rfl Set.inter_subset_right)
    have e1 : bd (k + 1) (a + b) = (z + bd (k + 1) a) + (z + bd (k + 1) b) := by
      simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
      exact eq_of_dbl (p := z) (n := 0) (by abel)
    refine ⟨a + b, cyc_succ (Submodule.add_mem _ ha hb) ?_, 0, z + bd (k + 1) a, z + bd (k + 1) b,
      Submodule.zero_mem _, hau, hbv, ?_, ?_⟩
    · rw [e1]
      exact Submodule.add_mem _ (sup_mono (T_mono k Set.subset_union_left) hau)
        (sup_mono (T_mono k Set.subset_union_right) hbv)
    · rw [add_zero, e1, add_self_ch]
      exact Submodule.zero_mem _
    · rw [add_cancel_left_ch]
      exact bdy_bd _ hb
  · -- bdy
    rintro y z hy hz ⟨e, u, v, he, hu, hv, hg, hzv⟩
    constructor
    · rintro ⟨d, hd, hsm⟩
      obtain ⟨D', p, q, e', hD, hp, hq, he', hg2⟩ := hs (k + 1) _ (Submodule.add_mem _ hsm he)
      have hD' : ∀ (C : Set X) (c : Ch X), c ∈ Sup (T k C) → D' c ∈ Sup (T (k + 1) C) :=
        fun C c h => hD C c h
      have hqv : q + D' v ∈ Sup (T (k + 1) B) := Submodule.add_mem _ hq (hD' B v hv)
      have hv' : Bdy k F (A ∩ B) v := by
        refine ⟨q + D' v, sup_mono (T_mono _ hB) hqv, sup_T_inter _ _ _ ?_ ?_⟩
        · have e1 : v + bd (k + 1) (q + D' v) =
              u + bd (k + 1) p + bd (k + 1) (D' u) + (bd (k + 1) (y + e) + (u + v)) +
                bd (k + 1) (D' (bd (k + 1) (y + e) + (u + v))) +
                bd (k + 1) (y + bd (k + 1 + 1) d + e + (p + q) + bd (k + 1 + 1) e' +
                  D' (bd (k + 1) (y + bd (k + 1 + 1) d + e))) := by
            simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
            exact eq_of_dbl (p := bd (k + 1) (D' (bd (k + 1) e)) + bd (k + 1) (D' (bd (k + 1) y)) + bd (k + 1) (D' u) + bd (k + 1) e + bd (k + 1) p + bd (k + 1) y + u) (n := 0) (by abel)
          rw [e1]
          exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.add_mem _ hu (bd_mem_T' hp)) (bd_mem_T' (hD' A u hu)))
            (dg_mem_T _ hg)) (bd_mem_T' (hD' A _ (dg_mem_T A hg)))) (dg_mem_T _ (bd_mem_DG' hg2))
        · exact Submodule.add_mem _ hv (bd_mem_T' hqv)
      exact Bdy.of_add hzv hv'
    · intro hb
      have hv' : Bdy k F (A ∩ B) v := by
        refine Bdy.of_add (c' := z) ?_ hb
        rw [add_comm]
        exact hzv
      obtain ⟨d, hd, hdt⟩ := hv'
      have hc1 : Cyc (k + 1) F A (y + e + d) := by
        refine cyc_succ (Submodule.add_mem _ (Submodule.add_mem _ hy.1 (sup_mono (T_mono _ hAB) he)) hd)
          ?_
        have e1 : bd (k + 1) (y + e + d) =
            (bd (k + 1) (y + e) + (u + v)) + u + (v + bd (k + 1) d) := by
          simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
          exact eq_of_dbl (p := u + v) (n := 0) (by abel)
        rw [e1]
        exact Submodule.add_mem _ (Submodule.add_mem _ (dg_mem_T _ hg) hu)
          (sup_mono (T_mono k Set.inter_subset_left) hdt)
      obtain ⟨d2, hd2, h2⟩ := hA1 _ hc1
      have hc2 : Cyc (k + 1) F B d := by
        refine cyc_succ hd ?_
        have e1 : bd (k + 1) d = v + (v + bd (k + 1) d) := by rw [add_cancel_left_ch]
        rw [e1]
        exact Submodule.add_mem _ hv (sup_mono (T_mono k Set.inter_subset_right) hdt)
      obtain ⟨d3, hd3, h3⟩ := hB1 _ hc2
      refine ⟨d2 + d3, Submodule.add_mem _ hd2 hd3, ?_⟩
      have e1 : y + bd (k + 1 + 1) (d2 + d3) =
          (y + e + d + bd (k + 1 + 1) d2) + e + (d + bd (k + 1 + 1) d3) := by
        simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
        exact eq_of_dbl (p := d + e) (n := 0) (by abel)
      rw [e1]
      exact Submodule.add_mem _ (Submodule.add_mem _ (sup_mono (T_mono _ Set.subset_union_left) h2) he)
        (sup_mono (T_mono _ Set.subset_union_right) h3)
  · -- add
    rintro y z y' z' ⟨e, u, v, he, hu, hv, hg, hzv⟩ ⟨e', u', v', he', hu', hv', hg', hzv'⟩
    refine ⟨e + e', u + u', v + v', Submodule.add_mem _ he he', Submodule.add_mem _ hu hu',
      Submodule.add_mem _ hv hv', ?_, ?_⟩
    · have e1 : bd (k + 1) (y + y' + (e + e')) + (u + u' + (v + v')) =
          (bd (k + 1) (y + e) + (u + v)) + (bd (k + 1) (y' + e') + (u' + v')) := by
        simp only [map_add, bd_bd, map_zero, add_zero, zero_add]
        abel
      rw [e1]
      exact Submodule.add_mem _ hg hg'
    · rw [add_add_add_comm]
      exact hzv.add hzv'

/-! ### The exact sequence of a triple `B' ⊆ B ⊆ V` -/

/-- If `H_k(B, B') = 0` then `H_{k+1}(V, B') → H_{k+1}(V, B)` is onto. -/
theorem triple_surj {V B B' : Set X} (hBV : B ⊆ V) {k : ℕ} (ht : Triv k B B') {c : Ch X}
    (hc : Cyc (k + 1) V B c) : ∃ c', Cyc (k + 1) V B' c' ∧ Bdy (k + 1) V B (c + c') := by
  have h1 : Cyc k B B' (bd (k + 1) c) :=
    ⟨cyc_bd_mem hc, by rw [bd_bd]; exact Submodule.zero_mem _⟩
  obtain ⟨P, hP, hPb⟩ := ht _ h1
  refine ⟨c + P, cyc_succ (Submodule.add_mem _ hc.1 (sup_mono (T_mono _ hBV) hP)) ?_, ?_⟩
  · rw [map_add]
    exact hPb
  · rw [add_cancel_left_ch]
    exact bdy_of_mem V hP

/-- If `H_k(B, B') = 0` then `H_k(V, B') → H_k(V, B)` is injective. -/
theorem triple_inj {V B B' : Set X} (hBV : B ⊆ V) {k : ℕ} (ht : Triv k B B') {c : Ch X}
    (hc : Cyc k V B' c) (hb : Bdy k V B c) : Bdy k V B' c := by
  obtain ⟨d, hd, hs⟩ := hb
  have h1 : Cyc k B B' (c + bd (k + 1) d) := by
    refine ⟨hs, ?_⟩
    rw [map_add, bd_bd, add_zero]
    exact hc.2
  obtain ⟨d', hd', hs'⟩ := ht _ h1
  refine ⟨d + d', Submodule.add_mem _ hd (sup_mono (T_mono _ hBV) hd'), ?_⟩
  rw [map_add, ← add_assoc]
  exact hs'

/-! ### Deformation retracts of pairs -/

/-- A deformation of `(A, B)` into `(A', B')` shows that every class of `(A, B)` comes from `(A', B')`. -/
theorem retract_surj {Hm : X → unitInterval → X} {A B A' B' : Set X}
    (hH : ContinuousOn (fun p : X × unitInterval => Hm p.1 p.2) (A ×ˢ Set.univ))
    (hA : ∀ x ∈ A, ∀ t, Hm x t ∈ A) (hB : ∀ x ∈ B, ∀ t, Hm x t ∈ B) (hBA : B ⊆ A)
    (h0 : ∀ x ∈ A, Hm x 0 = x) (h1A : ∀ x ∈ A, Hm x 1 ∈ A') (h1B : ∀ x ∈ B, Hm x 1 ∈ B')
    {k : ℕ} {c : Ch X} (hc : Cyc k A B c) : ∃ c', Cyc k A' B' c' ∧ Bdy k A B (c + c') := by
  have hc1 : ContinuousOn (fun x => Hm x 1) A := by
    have h2 : Continuous fun x : X => (x, (1 : unitInterval)) := continuous_id.prodMk continuous_const
    exact hH.comp h2.continuousOn fun x hx => ⟨hx, Set.mem_univ _⟩
  refine ⟨push (fun x => Hm x 1) c, Cyc.map hc1 h1A h1B hBA hc, ?_⟩
  have hb := homotopy_bdy hH hA hB hBA hc
  have hd : c + push (fun x => Hm x 0) c ∈ Sup (DG X k) := by
    have h3 := push_congr_T (f := fun x => x) (g := fun x => Hm x 0) (fun x hx => (h0 x hx).symm) hc.1
    rwa [push_id] at h3
  have e1 : c + push (fun x => Hm x 1) c =
      (c + push (fun x => Hm x 0) c) + (push (fun x => Hm x 0) c + push (fun x => Hm x 1) c) := by
    rw [add_assoc, add_cancel_left_ch]
  rw [e1]
  exact (bdy_of_DG A B hd).add hb

/-- A retraction of pairs `(A, B) → (A', B')` shows that `H(A', B') → H(A, B)` is injective. -/
theorem retract_inj {r : X → X} {A B A' B' : Set X} (hr : ContinuousOn r A)
    (hrA : Set.MapsTo r A A') (hrB : Set.MapsTo r B B') (hBA : B ⊆ A) (hfix : ∀ x ∈ A', r x = x)
    {k : ℕ} {c : Ch X} (hc : c ∈ Sup (T k A')) (hb : Bdy k A B c) : Bdy k A' B' c := by
  have h1 : Bdy k A' B' (push r c) := Bdy.map hr hrA hrB hBA hb
  have h2 : push r c + push (fun x : X => x) c ∈ Sup (DG X k) := push_congr_T hfix hc
  rw [push_id, add_comm] at h2
  exact Bdy.of_add (bdy_of_DG A' B' h2) h1

/-! ### Compact supports -/

/-- A chain of `B` is a chain of a compact subset of `B`. -/
lemma compact_support {k : ℕ} {B : Set X} {c : Ch X} (hc : c ∈ Sup (T k B)) :
    ∃ C, IsCompact C ∧ C ⊆ B ∧ c ∈ Sup (T k C) := by
  let N : Submodule (ZMod 2) (Ch X) :=
    { carrier := {c | ∃ C, IsCompact C ∧ C ⊆ B ∧ c ∈ Sup (T k C)}
      add_mem' := by
        rintro a b ⟨C, hC, hCB, ha⟩ ⟨C', hC', hCB', hb⟩
        exact ⟨C ∪ C', hC.union hC', Set.union_subset hCB hCB',
          Submodule.add_mem _ (sup_mono (T_mono k Set.subset_union_left) ha)
            (sup_mono (T_mono k Set.subset_union_right) hb)⟩
      zero_mem' := ⟨∅, isCompact_empty, Set.empty_subset _, Submodule.zero_mem _⟩
      smul_mem' := by
        rintro r a ⟨C, hC, hCB, ha⟩
        exact ⟨C, hC, hCB, Submodule.smul_mem _ r ha⟩ }
  have h1 : Sup (T k B) ≤ N := by
    show Finsupp.supported (ZMod 2) (ZMod 2) (T k B) ≤ N
    rw [Finsupp.supported_eq_span_single]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, hσ, rfl⟩
    rcases hσ with hσ | hσ
    · exact ⟨Set.range σ, isCompact_range hσ.1, Set.range_subset_iff.mpr hσ.2.2,
        single_mem (Or.inl ⟨hσ.1, hσ.2.1, fun x => Set.mem_range_self x⟩) 1⟩
    · exact ⟨∅, isCompact_empty, Set.empty_subset _, single_mem (Or.inr hσ) 1⟩
  exact h1 hc

/-! ### The empty set and a point -/

lemma S_empty (k : ℕ) : S k (∅ : Set X) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => Set.notMem_empty _ (h.2.2 fun _ => 0)

lemma T_empty (k : ℕ) : T k (∅ : Set X) = DG X k := by
  unfold T
  rw [S_empty, Set.empty_union]

lemma DG_zero : DG X 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
    obtain ⟨_, j, hj, _⟩ := h
    exact Nat.not_lt_zero j hj

lemma S_point {k : ℕ} {x : X} {σ : Q → X} (h : σ ∈ S k ({x} : Set X)) : σ = fun _ => x :=
  funext fun q => Set.mem_singleton_iff.mp (h.2.2 q)

lemma indep_const (x : X) (j : ℕ) : Indep j (fun _ : Q => x) := fun _ _ => rfl

/-- Positive-degree chains of a point are degenerate. -/
lemma T_point_sub {k : ℕ} (hk : 0 < k) (x : X) : T k ({x} : Set X) ⊆ DG X k := by
  rintro σ (h | h)
  · rw [S_point h]
    exact ⟨fun _ _ _ => rfl, 0, hk, indep_const x 0⟩
  · exact h

/-- A point has no homology in positive degrees. -/
theorem triv_point (x : X) {k : ℕ} (hk : 0 < k) (B : Set X) : Triv k ({x} : Set X) B :=
  fun _ hc => bdy_of_DG _ _ (sup_mono (T_point_sub hk x) hc.1)

lemma bd_one_indep {σ : Q → X} (h : Indep 0 σ) : bd 1 (Finsupp.single σ (1 : ZMod 2)) = 0 := by
  have e : bd 1 (Finsupp.single σ (1 : ZMod 2)) =
      Finsupp.single (σ ∘ ins 0 0) 1 + Finsupp.single (σ ∘ ins 0 1) 1 := by
    unfold bd
    rw [Finset.sum_range_one]
    show pre (ins 0 0) (Finsupp.single σ 1) + pre (ins 0 1) (Finsupp.single σ 1) = _
    rw [pre_single, pre_single]
  rw [e, face_indep_eq h 0 1, add_self_ch]

/-- The zeroth homology of a point is one-dimensional. -/
theorem oneDim_point (x : X) : OneDim 0 ({x} : Set X) ∅ := by
  have hσ0 : (fun _ : Q => x) ∈ S 0 ({x} : Set X) :=
    ⟨continuous_const, fun _ _ _ => rfl, fun _ => Set.mem_singleton x⟩
  have hbd : ∀ d : Ch X, d ∈ Sup (T 1 ({x} : Set X)) → bd 1 d = 0 := by
    intro d hd
    have h1 := lin_eq (bd 1) (0 : Ch X →ₗ[ZMod 2] Ch X) (s := T 1 ({x} : Set X)) (fun σ hσ => by
      obtain ⟨_, j, hj, hind⟩ := T_point_sub Nat.one_pos x hσ
      have hj0 : j = 0 := by omega
      subst hj0
      rw [bd_one_indep hind, LinearMap.zero_apply]) hd
    rw [h1, LinearMap.zero_apply]
  have hT0 : T 0 (∅ : Set X) = ∅ := by rw [T_empty, DG_zero]
  have hnb : ¬ Bdy 0 ({x} : Set X) ∅ (Finsupp.single (fun _ : Q => x) 1) := by
    rintro ⟨d, hd, h⟩
    rw [hbd d hd, add_zero, hT0] at h
    exact one_ne_zero (Finsupp.single_eq_zero.mp (sup_empty h))
  have hform : ∀ c : Ch X, c ∈ Sup (T 0 ({x} : Set X)) →
      c = 0 ∨ c = Finsupp.single (fun _ : Q => x) 1 := by
    intro c hc
    have h1 : c.support ⊆ {fun _ : Q => x} := by
      intro σ hσ
      have h2 : σ ∈ T 0 ({x} : Set X) := (Finsupp.mem_supported _ _).mp hc hσ
      rcases h2 with h2 | h2
      · exact Finset.mem_singleton.mpr (S_point h2)
      · rw [DG_zero] at h2
        exact absurd h2 (Set.notMem_empty _)
    obtain ⟨b, hb⟩ := Finsupp.support_subset_singleton'.mp h1
    have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases h01 b with h | h
    · left
      rw [hb, h, Finsupp.single_zero]
    · right
      rw [hb, h]
  refine ⟨⟨_, ⟨single_mem (Or.inl hσ0) 1, by rw [bd_zero]; exact Submodule.zero_mem _⟩, hnb⟩, ?_⟩
  intro c c' hc hc' hn hn'
  rcases hform c hc.1 with h | h
  · exact absurd (h ▸ bdy_zero 0 _ _) hn
  · rcases hform c' hc'.1 with h' | h'
    · exact absurd (h' ▸ bdy_zero 0 _ _) hn'
    · rw [h, h', add_self_ch]
      exact bdy_zero 0 _ _

end OMA.JB


/-!
L5_Local: local homology of Euclidean space.
* `corr_of_incl`: an inclusion of pairs that is onto and injective on homology, as a correspondence.
* `susp`: the suspension step `H_k(F', F' - x) ≅ H_{k+1}(F, F - x)` for a flat `F` and a hyperplane `F'`
  of it through `x` (Mayer-Vietoris for the complements of the two closed rays of the normal line).
* `local_euclid`: `H_N(ℝ^N, ℝ^N - x)` is one-dimensional and `H_k(ℝ^N, ℝ^N - x) = 0` for `k > N`.
* `triv_convex_compl`: for a bounded convex set `A ∋ x`, `H_*(E - x, E - A) = 0` (radial push).
Source: Hatcher, Algebraic Topology, §2.1 (local homology), Prop. 2B.1 (induction on the dimension).
-/

namespace OMA.JB

section Incl

variable {X : Type} [TopologicalSpace X]

/-- An inclusion of pairs `(A', B') ⊆ (A, B)` that is onto and injective on homology. -/
theorem corr_of_incl {k : ℕ} {A B A' B' : Set X} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hsurj : ∀ c, Cyc k A B c → ∃ c', Cyc k A' B' c' ∧ Bdy k A B (c + c'))
    (hinj : ∀ c, Cyc k A' B' c → Bdy k A B c → Bdy k A' B' c) :
    Corr k A' B' k A B (fun c' c => Bdy k A B (c' + c)) := by
  refine ⟨fun c' hc' => ⟨c', hc'.mono hA hB, ?_⟩, ?_, ?_, ?_⟩
  · show Bdy k A B (c' + c')
    rw [add_self_ch]
    exact bdy_zero _ _ _
  · intro c hc
    obtain ⟨c', hc', h⟩ := hsurj c hc
    refine ⟨c', hc', ?_⟩
    show Bdy k A B (c' + c)
    rw [add_comm]
    exact h
  · intro c' c hc' _ h
    have h' : Bdy k A B (c' + c) := h
    constructor
    · intro hb
      refine Bdy.of_add (c' := c') ?_ (hb.mono hA hB)
      rw [add_comm]
      exact h'
    · intro hb
      exact hinj c' hc' (Bdy.of_add h' hb)
  · intro c' c e' e h h'
    show Bdy k A B (c' + e' + (c + e))
    have h1 : Bdy k A B (c' + c) := h
    have h2 : Bdy k A B (e' + e) := h'
    rw [add_add_add_comm]
    exact h1.add h2

end Incl

section Susp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed ray `{x + t v | t ≤ 0}`, written with a functional `g` such that `g v = 1`. -/
def Ray (g : E →L[ℝ] ℝ) (x v : E) : Set E :=
  {y | y - x = g (y - x) • v ∧ g (y - x) ≤ 0}

/-- The line `{x + t v}`. -/
def Lin (g : E →L[ℝ] ℝ) (x v : E) : Set E :=
  {y | y - x = g (y - x) • v}

/-- The hyperplane `{g (y - x) = 0}` of a flat `XF`. -/
def Hyp (g : E →L[ℝ] ℝ) (x : E) (XF : Set E) : Set E :=
  {y | y ∈ XF ∧ g (y - x) = 0}

lemma isClosed_Ray (g : E →L[ℝ] ℝ) (x v : E) : IsClosed (Ray g x v) := by
  have h1 : Continuous fun y : E => y - x := continuous_id.sub continuous_const
  have h2 : Continuous fun y : E => g (y - x) := g.continuous.comp h1
  exact (isClosed_eq h1 (h2.smul continuous_const)).and (isClosed_le h2 continuous_const)

lemma mem_Ray_self (g : E →L[ℝ] ℝ) (x v : E) : x ∈ Ray g x v := by
  show x - x = g (x - x) • v ∧ g (x - x) ≤ 0
  rw [sub_self, map_zero, zero_smul]
  exact ⟨rfl, le_rfl⟩

lemma neg_Ray_iff (g : E →L[ℝ] ℝ) (x v y : E) :
    y ∈ Ray (-g) x (-v) ↔ y - x = g (y - x) • v ∧ 0 ≤ g (y - x) := by
  show (y - x = (-g) (y - x) • -v ∧ (-g) (y - x) ≤ 0) ↔ _
  rw [ContinuousLinearMap.neg_apply, neg_smul_neg, neg_nonpos]

lemma ray_union (g : E →L[ℝ] ℝ) (x v : E) (XF : Set E) :
    XF \ Ray g x v ∪ XF \ Ray (-g) x (-v) = XF \ {x} := by
  ext y
  constructor
  · rintro (⟨hy, hr⟩ | ⟨hy, hr⟩)
    · refine ⟨hy, fun h => hr ?_⟩
      rw [Set.mem_singleton_iff.mp h]
      exact mem_Ray_self g x v
    · refine ⟨hy, fun h => hr ?_⟩
      rw [Set.mem_singleton_iff.mp h]
      exact mem_Ray_self (-g) x (-v)
  · rintro ⟨hy, hne⟩
    by_cases hr : y ∈ Ray g x v
    · right
      refine ⟨hy, fun hr' => hne ?_⟩
      have h1 := (neg_Ray_iff g x v y).mp hr'
      have h0 : g (y - x) = 0 := le_antisymm hr.2 h1.2
      have h2 : y - x = 0 := by
        have h3 := hr.1
        rw [h0, zero_smul] at h3
        exact h3
      exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp h2)
    · exact Or.inl ⟨hy, hr⟩

lemma ray_inter (g : E →L[ℝ] ℝ) (x v : E) (XF : Set E) :
    (XF \ Ray g x v) ∩ (XF \ Ray (-g) x (-v)) = XF \ Lin g x v := by
  ext y
  constructor
  · rintro ⟨⟨hy, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hy, fun hl => ?_⟩
    have hl' : y - x = g (y - x) • v := hl
    rcases le_total (g (y - x)) 0 with h | h
    · exact h1 ⟨hl', h⟩
    · exact h2 ((neg_Ray_iff g x v y).mpr ⟨hl', h⟩)
  · rintro ⟨hy, hl⟩
    exact ⟨⟨hy, fun h => hl h.1⟩, ⟨hy, fun h => hl ((neg_Ray_iff g x v y).mp h).1⟩⟩

/-- The complement of the ray in a flat is star-shaped around `x + v`. -/
theorem triv_ray {g : E →L[ℝ] ℝ} {x v : E} (hg : g v = 1) {XF : Set E}
    (hstar : ∀ y ∈ XF, ∀ t : ℝ, y + t • (x + v - y) ∈ XF) (hx : x ∈ XF) (k : ℕ) :
    Triv k XF (XF \ Ray g x v) := by
  refine triv_of_deform (Hm := fun y t => y + (t : ℝ) • (x + v - y)) ?_ ?_ ?_ Set.diff_subset ?_ ?_ k
  · exact (continuous_fst.add ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_const.sub continuous_fst))).continuousOn
  · intro y hy t
    exact hstar y hy t
  · rintro y ⟨hy, hyr⟩ t
    refine ⟨hstar y hy t, fun hr => hyr ?_⟩
    have e1 : y + (t : ℝ) • (x + v - y) - x = (1 - (t : ℝ)) • (y - x) + (t : ℝ) • v := by
      module
    have e2 : g (y + (t : ℝ) • (x + v - y) - x) = (1 - (t : ℝ)) * g (y - x) + (t : ℝ) := by
      rw [e1, map_add, map_smul, map_smul, hg, smul_eq_mul, smul_eq_mul, mul_one]
    have h1 : (1 - (t : ℝ)) • (y - x) + (t : ℝ) • v =
        ((1 - (t : ℝ)) * g (y - x) + (t : ℝ)) • v := by
      have h := hr.1
      rw [e2, e1] at h
      exact h
    have h2 : (1 - (t : ℝ)) * g (y - x) + (t : ℝ) ≤ 0 := by
      have h := hr.2
      rw [e2] at h
      exact h
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hs : 0 < 1 - (t : ℝ) := by
      by_contra hc
      have h3 : (t : ℝ) = 1 := le_antisymm ht1 (by linarith)
      rw [h3, sub_self, zero_mul, zero_add] at h2
      exact absurd h2 (by norm_num)
    have h4 : (1 - (t : ℝ)) • (y - x) = (1 - (t : ℝ)) • (g (y - x) • v) := by
      rw [add_smul, mul_smul] at h1
      exact add_right_cancel h1
    have h5 : y - x = g (y - x) • v := by
      calc y - x = (1 - (t : ℝ))⁻¹ • ((1 - (t : ℝ)) • (y - x)) := by
            rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
        _ = (1 - (t : ℝ))⁻¹ • ((1 - (t : ℝ)) • (g (y - x) • v)) := by rw [h4]
        _ = g (y - x) • v := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have h6 : g (y - x) ≤ 0 := by
      by_contra hc
      have h7 : 0 < (1 - (t : ℝ)) * g (y - x) := mul_pos hs (not_le.mp hc)
      linarith
    exact ⟨h5, h6⟩
  · intro y _
    show y + ((0 : unitInterval) : ℝ) • (x + v - y) = y
    rw [Set.Icc.coe_zero, zero_smul, add_zero]
  · intro y _
    show y + ((1 : unitInterval) : ℝ) • (x + v - y) ∈ XF \ Ray g x v
    rw [Set.Icc.coe_one, one_smul, add_sub_cancel]
    refine ⟨?_, fun hr => ?_⟩
    · have h := hstar x hx 1
      rwa [one_smul, add_sub_cancel] at h
    · have h2 := hr.2
      rw [add_sub_cancel_left, hg] at h2
      exact absurd h2 (by norm_num)

lemma g_shift {g : E →L[ℝ] ℝ} {v : E} (hg : g v = 1) (x y : E) (c : ℝ) :
    g (y - c • v - x) = g (y - x) - c := by
  rw [sub_right_comm, map_sub, map_smul, hg, smul_eq_mul, mul_one]

lemma lin_shift {g : E →L[ℝ] ℝ} {v : E} (hg : g v = 1) (x y : E) (c : ℝ) :
    y - c • v ∈ Lin g x v ↔ y ∈ Lin g x v := by
  show (y - c • v - x = g (y - c • v - x) • v) ↔ (y - x = g (y - x) • v)
  rw [g_shift hg, sub_smul, sub_right_comm]
  exact sub_left_inj

/-- A flat deformation retracts onto its hyperplane, compatibly with the complement of the normal
line. -/
theorem corr_hyp {g : E →L[ℝ] ℝ} {x v : E} (hg : g v = 1) {XF : Set E}
    (hl : ∀ y ∈ XF, ∀ t : ℝ, y + t • v ∈ XF) (k : ℕ) :
    Corr k (Hyp g x XF) (Hyp g x XF \ {x}) k XF (XF \ Lin g x v)
      (fun c' c => Bdy k XF (XF \ Lin g x v) (c' + c)) := by
  have hsub : ∀ y ∈ XF, ∀ c : ℝ, y - c • v ∈ XF := by
    intro y hy c
    have h := hl y hy (-c)
    rwa [neg_smul, ← sub_eq_add_neg] at h
  have hA1 : ∀ y ∈ XF, y - g (y - x) • v ∈ Hyp g x XF := fun y hy =>
    ⟨hsub y hy _, by rw [g_shift hg, sub_self]⟩
  have hB1 : ∀ y ∈ XF \ Lin g x v, y - g (y - x) • v ∈ Hyp g x XF \ {x} := by
    rintro y ⟨hy, hyl⟩
    refine ⟨hA1 y hy, fun h => hyl ?_⟩
    have h' : y - g (y - x) • v = x := h
    show y - x = g (y - x) • v
    calc y - x = y - (y - g (y - x) • v) := by rw [h']
      _ = g (y - x) • v := sub_sub_cancel _ _
  have hcont : Continuous fun y : E => y - g (y - x) • v :=
    continuous_id.sub ((g.continuous.comp (continuous_id.sub continuous_const)).smul continuous_const)
  refine corr_of_incl (fun y hy => hy.1) ?_ ?_ ?_
  · rintro y ⟨hy, hne⟩
    refine ⟨hy.1, fun hl' => hne ?_⟩
    have h1 : y - x = g (y - x) • v := hl'
    rw [hy.2, zero_smul] at h1
    exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp h1)
  · intro c hc
    refine retract_surj (Hm := fun y t => y - ((t : ℝ) * g (y - x)) • v) ?_ ?_ ?_ Set.diff_subset
      ?_ ?_ ?_ hc
    · exact (continuous_fst.sub (((continuous_subtype_val.comp continuous_snd).mul
        (g.continuous.comp (continuous_fst.sub continuous_const))).smul continuous_const)).continuousOn
    · intro y hy t
      exact hsub y hy _
    · rintro y ⟨hy, hyl⟩ t
      exact ⟨hsub y hy _, fun h => hyl ((lin_shift hg x y _).mp h)⟩
    · intro y _
      show y - (((0 : unitInterval) : ℝ) * g (y - x)) • v = y
      rw [Set.Icc.coe_zero, zero_mul, zero_smul, sub_zero]
    · intro y hy
      show y - (((1 : unitInterval) : ℝ) * g (y - x)) • v ∈ Hyp g x XF
      rw [Set.Icc.coe_one, one_mul]
      exact hA1 y hy
    · intro y hy
      show y - (((1 : unitInterval) : ℝ) * g (y - x)) • v ∈ Hyp g x XF \ {x}
      rw [Set.Icc.coe_one, one_mul]
      exact hB1 y hy
  · intro c hc hb
    refine retract_inj (r := fun y => y - g (y - x) • v) hcont.continuousOn (fun y hy => hA1 y hy)
      (fun y hy => hB1 y hy) Set.diff_subset ?_ hc.1 hb
    intro y hy
    show y - g (y - x) • v = y
    rw [hy.2, zero_smul, sub_zero]

/-- The suspension step. -/
theorem susp {g : E →L[ℝ] ℝ} {x v : E} (hg : g v = 1) {XF : Set E} (hx : x ∈ XF)
    (hl : ∀ y ∈ XF, ∀ t : ℝ, y + t • v ∈ XF) (hc : ∀ y ∈ XF, ∀ t : ℝ, y + t • (x - y) ∈ XF)
    (k : ℕ) :
    (Triv k (Hyp g x XF) (Hyp g x XF \ {x}) → Triv (k + 1) XF (XF \ {x})) ∧
      (OneDim k (Hyp g x XF) (Hyp g x XF \ {x}) → OneDim (k + 1) XF (XF \ {x})) := by
  have hstar : ∀ y ∈ XF, ∀ t : ℝ, y + t • (x + v - y) ∈ XF := by
    intro y hy t
    have h1 := hl _ (hc y hy t) t
    have e : y + t • (x + v - y) = y + t • (x - y) + t • v := by
      module
    rw [e]
    exact h1
  have hstar' : ∀ y ∈ XF, ∀ t : ℝ, y + t • (x + -v - y) ∈ XF := by
    intro y hy t
    have h1 := hl _ (hc y hy t) (-t)
    have e : y + t • (x + -v - y) = y + t • (x - y) + (-t) • v := by
      module
    rw [e]
    exact h1
  have hg' : (-g) (-v) = 1 := by
    rw [ContinuousLinearMap.neg_apply, map_neg, neg_neg, hg]
  have hsm : Small (XF \ Ray g x v) (XF \ Ray (-g) x (-v)) := by
    refine small_of_cover (U := (Ray g x v)ᶜ) (V := (Ray (-g) x (-v))ᶜ) ?_ ?_ ?_
    · rw [(isClosed_Ray g x v).isOpen_compl.interior_eq,
        (isClosed_Ray (-g) x (-v)).isOpen_compl.interior_eq]
      rintro y (hy | hy)
      · exact Or.inl hy.2
      · exact Or.inr hy.2
    · rintro y ⟨hy, hr⟩
      rcases hy with hy | hy
      · exact hy
      · exact ⟨hy.1, hr⟩
    · rintro y ⟨hy, hr⟩
      rcases hy with hy | hy
      · exact ⟨hy.1, hr⟩
      · exact hy
  have hsh := mv_shift (k := k) hsm Set.diff_subset Set.diff_subset (triv_ray hg hstar hx k)
    (triv_ray hg' hstar' hx k) (triv_ray hg hstar hx (k + 1)) (triv_ray hg' hstar' hx (k + 1))
  rw [ray_union, ray_inter] at hsh
  have hin := corr_hyp (x := x) hg hl k
  exact ⟨fun h => hsh.triv.mpr (hin.triv.mp h), fun h => hsh.oneDim_mpr (hin.oneDim_mp h)⟩

/-- Radial push: for a bounded convex set `A ∋ x`, the pair `(E - x, E - A)` has no homology. -/
theorem triv_convex_compl {A : Set E} (hA : Convex ℝ A) {x : E} (hx : x ∈ A) {R : ℝ}
    (hR : A ⊆ Metric.ball x R) (k : ℕ) : Triv k ({x}ᶜ : Set E) Aᶜ := by
  have hR0 : 0 < R := Metric.pos_of_mem_ball (hR hx)
  have hm1 : ∀ y : E, 1 ≤ max 1 (R / ‖y - x‖) := fun y => le_max_left _ _
  have hs1 : ∀ (y : E) (t : unitInterval), 1 ≤ 1 + (t : ℝ) * (max 1 (R / ‖y - x‖) - 1) := by
    intro y t
    have h1 : 0 ≤ (t : ℝ) * (max 1 (R / ‖y - x‖) - 1) :=
      mul_nonneg t.2.1 (sub_nonneg.mpr (hm1 y))
    linarith
  refine triv_of_deform
    (Hm := fun y t => x + (1 + (t : ℝ) * (max 1 (R / ‖y - x‖) - 1)) • (y - x)) ?_ ?_ ?_ ?_ ?_ ?_ k
  · have hn : ContinuousOn (fun p : E × unitInterval => R / ‖p.1 - x‖) (({x}ᶜ : Set E) ×ˢ Set.univ) :=
      continuousOn_const.div (continuous_fst.sub continuous_const).norm.continuousOn
        (fun p hp => norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.1))
    have hmax : ContinuousOn (fun p : E × unitInterval => max 1 (R / ‖p.1 - x‖))
        (({x}ᶜ : Set E) ×ˢ Set.univ) :=
      (show Continuous fun r : ℝ => max 1 r from continuous_const.max continuous_id).comp_continuousOn hn
    have ht : ContinuousOn (fun p : E × unitInterval => (p.2 : ℝ)) (({x}ᶜ : Set E) ×ˢ Set.univ) :=
      (continuous_subtype_val.comp continuous_snd).continuousOn
    exact continuousOn_const.add ((continuousOn_const.add (ht.mul (hmax.sub continuousOn_const))).smul
      (continuous_fst.sub continuous_const).continuousOn)
  · intro y hy t h
    have h1 : x + (1 + (t : ℝ) * (max 1 (R / ‖y - x‖) - 1)) • (y - x) = x := h
    have h2 : (1 + (t : ℝ) * (max 1 (R / ‖y - x‖) - 1)) • (y - x) = 0 := by
      have h3 : x + (1 + (t : ℝ) * (max 1 (R / ‖y - x‖) - 1)) • (y - x) = x + 0 := by
        rw [add_zero]
        exact h1
      exact add_left_cancel h3
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have := hs1 y t
      linarith
    · exact hy (sub_eq_zero.mp h3)
  · intro y hy t h
    refine hy ?_
    have hs := hs1 y t
    have hpos : 0 < 1 + (t : ℝ) * (max 1 (R / ‖y - x‖) - 1) := by linarith
    have h1 := hA.add_smul_sub_mem hx h
      (t := (1 + (t : ℝ) * (max 1 (R / ‖y - x‖) - 1))⁻¹)
      ⟨inv_nonneg.mpr hpos.le, inv_le_one_of_one_le₀ hs⟩
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, add_sub_cancel] at h1
    exact h1
  · exact Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)
  · intro y _
    show x + (1 + ((0 : unitInterval) : ℝ) * (max 1 (R / ‖y - x‖) - 1)) • (y - x) = y
    rw [Set.Icc.coe_zero, zero_mul, add_zero, one_smul, add_sub_cancel]
  · intro y hy h
    have hy' : y ≠ x := hy
    have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy')
    have h1 : x + (1 + ((1 : unitInterval) : ℝ) * (max 1 (R / ‖y - x‖) - 1)) • (y - x) ∈ A := h
    rw [Set.Icc.coe_one, one_mul, add_sub_cancel] at h1
    have h2 := hR h1
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le one_pos (hm1 y))] at h2
    have h3 : R / ‖y - x‖ * ‖y - x‖ ≤ max 1 (R / ‖y - x‖) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hn.le
    have h4 : R / ‖y - x‖ * ‖y - x‖ = R := by
      field_simp
    linarith

end Susp

section Flag

variable {N : ℕ}

/-- The affine flat through `x` spanned by the first `j` coordinate directions. -/
def Flag (j : ℕ) (x : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | ∀ i : Fin N, j ≤ i.val → y i = x i}

lemma flag_zero (x : EuclideanSpace ℝ (Fin N)) : Flag 0 x = {x} := by
  ext y
  constructor
  · intro h
    exact Set.mem_singleton_iff.mpr (PiLp.ext fun i => h i (Nat.zero_le _))
  · intro h i _
    rw [Set.mem_singleton_iff.mp h]

lemma flag_top (x : EuclideanSpace ℝ (Fin N)) : Flag N x = Set.univ := by
  ext y
  constructor
  · intro _
    exact Set.mem_univ y
  · intro _ i hi
    exact absurd i.2 (not_lt.mpr hi)

lemma flag_hyp {j : ℕ} (hj : j < N) (x : EuclideanSpace ℝ (Fin N)) :
    Hyp (EuclideanSpace.proj (⟨j, hj⟩ : Fin N)) x (Flag (j + 1) x) = Flag j x := by
  ext y
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_ge j i.val with h | h
    · exact h1 i h
    · have hij : i = ⟨j, hj⟩ := Fin.ext (le_antisymm h hi)
      have h3 : (y - x) (⟨j, hj⟩ : Fin N) = 0 := h2
      rw [PiLp.sub_apply] at h3
      rw [hij]
      exact sub_eq_zero.mp h3
  · intro h
    refine ⟨fun i hi => h i (Nat.le_of_succ_le hi), ?_⟩
    show (y - x) (⟨j, hj⟩ : Fin N) = 0
    rw [PiLp.sub_apply, h ⟨j, hj⟩ le_rfl, sub_self]

/-- Local homology of `ℝ^N` along the coordinate flag. -/
theorem local_flag (x : EuclideanSpace ℝ (Fin N)) (j : ℕ) (hj : j ≤ N) :
    OneDim j (Flag j x) (Flag j x \ {x}) ∧ ∀ k, j < k → Triv k (Flag j x) (Flag j x \ {x}) := by
  induction j with
  | zero =>
    rw [flag_zero, Set.diff_self]
    exact ⟨oneDim_point x, fun k hk => triv_point x hk ∅⟩
  | succ j ih =>
    have hjN : j < N := hj
    obtain ⟨ih1, ih2⟩ := ih hjN.le
    have hgv : (EuclideanSpace.proj (⟨j, hjN⟩ : Fin N))
        (EuclideanSpace.single (⟨j, hjN⟩ : Fin N) (1 : ℝ)) = 1 := by
      show (EuclideanSpace.single (⟨j, hjN⟩ : Fin N) (1 : ℝ)) (⟨j, hjN⟩ : Fin N) = 1
      first | (rw [PiLp.single_apply, if_pos rfl]) | simp
    have hx : x ∈ Flag (j + 1) x := fun _ _ => rfl
    have hl : ∀ y ∈ Flag (j + 1) x, ∀ t : ℝ,
        y + t • EuclideanSpace.single (⟨j, hjN⟩ : Fin N) (1 : ℝ) ∈ Flag (j + 1) x := by
      intro y hy t i hi
      have hne : i ≠ (⟨j, hjN⟩ : Fin N) := by
        intro h
        rw [h] at hi
        exact absurd hi (Nat.not_succ_le_self j)
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_neg hne, smul_zero, add_zero]
      exact hy i hi
    have hc : ∀ y ∈ Flag (j + 1) x, ∀ t : ℝ, y + t • (x - y) ∈ Flag (j + 1) x := by
      intro y hy t i hi
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hy i hi, sub_self, smul_zero, add_zero]
    have hs := fun k => susp (x := x) hgv hx hl hc k
    refine ⟨?_, fun k hk => ?_⟩
    · have h1 := (hs j).2
      rw [flag_hyp hjN x] at h1
      exact h1 ih1
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h1 := (hs k').1
      rw [flag_hyp hjN x] at h1
      exact h1 (ih2 k' (by omega))

/-- `H_N(ℝ^N, ℝ^N - x)` is one-dimensional, and `H_k(ℝ^N, ℝ^N - x) = 0` for `k > N`. -/
theorem local_euclid (x : EuclideanSpace ℝ (Fin N)) :
    OneDim N (Set.univ : Set (EuclideanSpace ℝ (Fin N))) {x}ᶜ ∧
      ∀ k, N < k → Triv k (Set.univ : Set (EuclideanSpace ℝ (Fin N))) {x}ᶜ := by
  have h := local_flag x N le_rfl
  rw [flag_top, ← Set.compl_eq_univ_diff] at h
  exact h

end Flag

end OMA.JB


/-!
L6_Good: Hatcher, Algebraic Topology, Lemma 3.27 (mod 2) for compact subsets of `ℝ^N`:
`H_k(ℝ^N | A) = 0` for `k > N`, and a class of `H_N(ℝ^N | A)` that vanishes at every point of `A` is zero.
Steps: bounded convex sets (radial push), finite unions of compact convex sets (Mayer-Vietoris induction),
arbitrary compact sets (compact supports and a finite cover by small closed balls).
Also: the generator of `H_N(ℝ^N | A)` for a bounded convex `A`.
-/

namespace OMA.JB

section Generic

variable {X : Type} [TopologicalSpace X]

/-- `A` is good in dimension `n`: `H_k(X | A) = 0` for `k > n`, and a class of `H_n(X | A)` that
vanishes at every point of `A` vanishes. -/
def Good (n : ℕ) (A : Set X) : Prop :=
  (∀ k, n < k → Triv k (Set.univ : Set X) Aᶜ) ∧
    ∀ d, Cyc n (Set.univ : Set X) Aᶜ d → (∀ x ∈ A, Bdy n (Set.univ : Set X) {x}ᶜ d) →
      Bdy n (Set.univ : Set X) Aᶜ d

lemma good_empty (n : ℕ) : Good n (∅ : Set X) := by
  have h : (∅ : Set X)ᶜ = Set.univ := Set.compl_empty
  unfold Good
  rw [h]
  exact ⟨fun k _ c hc => bdy_of_mem _ hc.1, fun d hd _ => bdy_of_mem _ hd.1⟩

/-- Mayer-Vietoris step: if `A`, `B` and `A ∩ B` are good, so is `A ∪ B`. -/
theorem good_union {n : ℕ} {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (gA : Good n A)
    (gB : Good n B) (gAB : Good n (A ∩ B)) : Good n (A ∪ B) := by
  have hs : Small Aᶜ Bᶜ := small_of_open hA.isOpen_compl hB.isOpen_compl
  have e1 : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := Set.compl_union A B
  have e2 : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
  have gAB1 : ∀ k, n < k → Triv k (Set.univ : Set X) (Aᶜ ∪ Bᶜ) := by
    rw [← e2]
    exact gAB.1
  unfold Good
  rw [e1]
  constructor
  · intro k hk z hz
    exact mv_inj hs (Set.subset_univ _) (Set.subset_univ _) (gAB1 (k + 1) (by omega))
      (gA.1 k hk z (hz.mono subset_rfl Set.inter_subset_left))
      (gB.1 k hk z (hz.mono subset_rfl Set.inter_subset_right))
  · intro d hd hpt
    exact mv_inj hs (Set.subset_univ _) (Set.subset_univ _) (gAB1 (n + 1) (Nat.lt_succ_self n))
      (gA.2 d (hd.mono subset_rfl Set.inter_subset_left) fun x hx => hpt x (Or.inl hx))
      (gB.2 d (hd.mono subset_rfl Set.inter_subset_right) fun x hx => hpt x (Or.inr hx))

/-- Finite unions of sets from a class of good closed sets that is stable under intersection are good. -/
theorem good_biUnion {n : ℕ} {ι : Type} (P : Set X → Prop) (hP : ∀ A B, P A → P B → P (A ∩ B))
    (hcl : ∀ A, P A → IsClosed A) (hg : ∀ A, P A → Good n A) (s : Finset ι) :
    ∀ A : ι → Set X, (∀ i ∈ s, P (A i)) → Good n (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro A _
    have h : (⋃ i ∈ (∅ : Finset ι), A i) = ∅ := by simp
    rw [h]
    exact good_empty n
  | insert a s ha ih =>
    intro A hA
    rw [Finset.set_biUnion_insert]
    have h1 : ∀ i ∈ s, P (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hPa : P (A a) := hA a (Finset.mem_insert_self a s)
    refine good_union (hcl _ hPa) (isClosed_biUnion_finset fun i hi => hcl _ (h1 i hi)) (hg _ hPa)
      (ih A h1) ?_
    rw [Set.inter_iUnion₂]
    exact ih (fun i => A a ∩ A i) fun i hi => hP _ _ hPa (h1 i hi)

end Generic

section Convex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a bounded convex set `A ∋ x`, `H_k(E | A) → H_k(E | x)` is injective. -/
theorem convex_inj {A : Set E} (hc : Convex ℝ A) (hb : Bornology.IsBounded A) {x : E} (hx : x ∈ A)
    {k : ℕ} {c : Ch E} (hcy : Cyc k (Set.univ : Set E) Aᶜ c)
    (h : Bdy k (Set.univ : Set E) {x}ᶜ c) : Bdy k (Set.univ : Set E) Aᶜ c := by
  obtain ⟨R, hR⟩ := hb.subset_ball x
  exact triple_inj (Set.subset_univ _) (triv_convex_compl hc hx hR k) hcy h

/-- For a bounded convex set `A ∋ x`, `H_{k+1}(E | A) → H_{k+1}(E | x)` is onto. -/
theorem convex_surj {A : Set E} (hc : Convex ℝ A) (hb : Bornology.IsBounded A) {x : E} (hx : x ∈ A)
    {k : ℕ} {c : Ch E} (hcy : Cyc (k + 1) (Set.univ : Set E) {x}ᶜ c) :
    ∃ c', Cyc (k + 1) (Set.univ : Set E) Aᶜ c' ∧ Bdy (k + 1) (Set.univ : Set E) {x}ᶜ (c + c') := by
  obtain ⟨R, hR⟩ := hb.subset_ball x
  exact triple_surj (Set.subset_univ _) (triv_convex_compl hc hx hR k) hcy

end Convex

section Euclid

variable {N : ℕ}

/-- Compact convex sets of `ℝ^N` are good. -/
theorem good_convex {A : Set (EuclideanSpace ℝ (Fin N))} (hc : Convex ℝ A) (hk : IsCompact A) :
    Good N A := by
  rcases A.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h]
    exact good_empty N
  · have hloc := local_euclid x0
    have hsub : Aᶜ ⊆ ({x0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
      Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx0)
    refine ⟨fun k hkN z hz => ?_, fun d hd hpt => ?_⟩
    · exact convex_inj hc hk.isBounded hx0 hz (hloc.2 k hkN z (hz.mono subset_rfl hsub))
    · exact convex_inj hc hk.isBounded hx0 hd (hpt x0 hx0)

/-- Finite unions of closed balls of `ℝ^N` are good. -/
theorem good_balls (s : Finset (EuclideanSpace ℝ (Fin N))) (δ : ℝ) :
    Good N (⋃ a ∈ s, Metric.closedBall a δ) :=
  good_biUnion (fun B : Set (EuclideanSpace ℝ (Fin N)) => Convex ℝ B ∧ IsCompact B)
    (fun _ _ h h' => ⟨h.1.inter h'.1, h.2.inter_right h'.2.isClosed⟩) (fun _ h => h.2.isClosed)
    (fun _ h => good_convex h.1 h.2) s (fun a => Metric.closedBall a δ)
    (fun a _ => ⟨convex_closedBall a δ, isCompact_closedBall a δ⟩)

/-- A compact set disjoint from a compact set `A` misses a finite union of small closed balls
centred on `A` that covers `A`. -/
lemma ball_cover {A C : Set (EuclideanSpace ℝ (Fin N))} (hA : IsCompact A) (hC : IsCompact C)
    (hCA : C ⊆ Aᶜ) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin N))) (δ : ℝ), 0 < δ ∧ (∀ a ∈ s, a ∈ A) ∧
      A ⊆ ⋃ a ∈ s, Metric.closedBall a δ ∧ C ⊆ (⋃ a ∈ s, Metric.closedBall a δ)ᶜ := by
  have hAC : A ⊆ Cᶜ := Set.subset_compl_comm.mp hCA
  obtain ⟨δ, hδ, hth⟩ := hA.exists_cthickening_subset_open hC.isClosed.isOpen_compl hAC
  obtain ⟨t, htA, htf, hcov⟩ := finite_cover_balls_of_compact hA hδ
  refine ⟨htf.toFinset, δ, hδ, fun a ha => htA (htf.mem_toFinset.mp ha), ?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.mp (hcov hy)
    exact Set.mem_iUnion₂.mpr ⟨a, htf.mem_toFinset.mpr ha, Metric.ball_subset_closedBall hya⟩
  · intro y hy hyK
    obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.mp hyK
    exact hth (Metric.closedBall_subset_cthickening (htA (htf.mem_toFinset.mp ha)) δ hya) hy

/-- Compact subsets of `ℝ^N` are good (Hatcher, Lemma 3.27 for `ℝ^N`, mod 2). -/
theorem good_compact {A : Set (EuclideanSpace ℝ (Fin N))} (hA : IsCompact A) : Good N A := by
  refine ⟨fun k hkN z hz => ?_, fun d hd hpt => ?_⟩
  · obtain ⟨C, hC, hCA, hbC⟩ := compact_support hz.2
    obtain ⟨s, δ, hδ, hsA, hcov, hCK⟩ := ball_cover hA hC hCA
    have hz' : Cyc k (Set.univ : Set (EuclideanSpace ℝ (Fin N)))
        (⋃ a ∈ s, Metric.closedBall a δ)ᶜ z := ⟨hz.1, sup_mono (T_mono _ hCK) hbC⟩
    exact ((good_balls s δ).1 k hkN z hz').mono subset_rfl (Set.compl_subset_compl.mpr hcov)
  · obtain ⟨C, hC, hCA, hbC⟩ := compact_support hd.2
    obtain ⟨s, δ, hδ, hsA, hcov, hCK⟩ := ball_cover hA hC hCA
    have hd' : Cyc N (Set.univ : Set (EuclideanSpace ℝ (Fin N)))
        (⋃ a ∈ s, Metric.closedBall a δ)ᶜ d := ⟨hd.1, sup_mono (T_mono _ hCK) hbC⟩
    refine ((good_balls s δ).2 d hd' ?_).mono subset_rfl (Set.compl_subset_compl.mpr hcov)
    intro y hy
    obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.mp hy
    have hsub : Metric.closedBall a δ ⊆ ⋃ a ∈ s, Metric.closedBall a δ :=
      fun w hw => Set.mem_iUnion₂.mpr ⟨a, ha, hw⟩
    have h1 : Cyc N (Set.univ : Set (EuclideanSpace ℝ (Fin N))) (Metric.closedBall a δ)ᶜ d :=
      hd'.mono subset_rfl (Set.compl_subset_compl.mpr hsub)
    have h2 : Bdy N (Set.univ : Set (EuclideanSpace ℝ (Fin N))) (Metric.closedBall a δ)ᶜ d :=
      convex_inj (convex_closedBall a δ) Metric.isBounded_closedBall
        (Metric.mem_closedBall_self hδ.le) h1 (hpt a (hsA a ha))
    exact h2.mono subset_rfl (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hya))

/-- The generator of `H_N(ℝ^N | A)` for a bounded convex set `A`, `N ≥ 1`: a relative cycle that
does not bound at any point of `A`. -/
theorem exists_local_class {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hc : Convex ℝ A)
    (hb : Bornology.IsBounded A) (hne : A.Nonempty) :
    ∃ m, Cyc (n + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) Aᶜ m ∧
      ∀ x ∈ A, ¬ Bdy (n + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) {x}ᶜ m := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨⟨c, hcy, hnb⟩, _⟩ := (local_euclid x0).1
  obtain ⟨m, hm, hcm⟩ := convex_surj hc hb hx0 hcy
  have hsub : Aᶜ ⊆ ({x0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx0)
  refine ⟨m, hm, fun x hx hbx => hnb ?_⟩
  have h1 : Bdy (n + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) Aᶜ m :=
    convex_inj hc hb hx hm hbx
  exact Bdy.of_add hcm (h1.mono subset_rfl hsub)

/-- Two classes of `H_N(ℝ^N | x)` that do not vanish are equal. -/
theorem local_uniq (x : EuclideanSpace ℝ (Fin N)) {c c' : Ch (EuclideanSpace ℝ (Fin N))}
    (hc : Cyc N (Set.univ : Set (EuclideanSpace ℝ (Fin N))) {x}ᶜ c)
    (hc' : Cyc N (Set.univ : Set (EuclideanSpace ℝ (Fin N))) {x}ᶜ c')
    (hn : ¬ Bdy N (Set.univ : Set (EuclideanSpace ℝ (Fin N))) {x}ᶜ c)
    (hn' : ¬ Bdy N (Set.univ : Set (EuclideanSpace ℝ (Fin N))) {x}ᶜ c') :
    Bdy N (Set.univ : Set (EuclideanSpace ℝ (Fin N))) {x}ᶜ (c + c') :=
  (local_euclid x).1.bdy_add hc hc' hn hn'

end Euclid

end OMA.JB


/-!
L7_Manifold: Hatcher, Algebraic Topology, Lemma 3.27 (mod 2) for a topological manifold `M` modelled on
`ℝ^n`, and the top homology of a compact connected `M`:
* `good_of_compact`: every compact `A ⊆ M` is good (vanishing above `n`, detection by points);
* `top_class_uniq`: two `n`-cycles of `M` that do not bound are homologous (`dim H_n(M) ≤ 1`);
* `top_class_exists`: an `n`-cycle of `M` that does not bound (`H_n(M) ≠ 0`), for `n ≥ 1`.
Method: excision into a chart, transport along the chart, the results of L6 in `ℝ^n`, Mayer-Vietoris.
-/

namespace OMA.JB

section Exc

variable {X : Type} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]

lemma union_compl_eq_univ {P A : Set X} (hAP : A ⊆ P) : P ∪ Aᶜ = Set.univ :=
  Set.eq_univ_of_forall fun x => by
    by_cases h : x ∈ A
    · exact Or.inl (hAP h)
    · exact Or.inr h

/-- Excision into an open set `P ⊇ A`: every class of `H_k(X | A)` comes from `(P, P - A)`. -/
theorem exc_surj_univ {P A : Set X} (hP : IsOpen P) (hA : IsClosed A) (hAP : A ⊆ P) {k : ℕ}
    {c : Ch X} (hc : Cyc k (Set.univ : Set X) Aᶜ c) :
    ∃ c', Cyc k P (P ∩ Aᶜ) c' ∧ Bdy k (Set.univ : Set X) Aᶜ (c + c') := by
  have hu := union_compl_eq_univ hAP
  rw [← hu] at hc
  obtain ⟨c', h1, h2⟩ := exc_surj (small_of_open hP hA.isOpen_compl) hc
  rw [hu] at h2
  exact ⟨c', h1, h2⟩

/-- Excision into an open set `P ⊇ A`, injectivity. -/
theorem exc_inj_univ {P A : Set X} (hP : IsOpen P) (hA : IsClosed A) (hAP : A ⊆ P) {k : ℕ}
    {c : Ch X} (hc : c ∈ Sup (T k P)) (hb : Bdy k (Set.univ : Set X) Aᶜ c) :
    Bdy k P (P ∩ Aᶜ) c := by
  have hu := union_compl_eq_univ hAP
  rw [← hu] at hb
  exact exc_inj (small_of_open hP hA.isOpen_compl) hc hb

/-- A homeomorphism of pairs preserves boundaries, in both directions. -/
theorem homeo_bdy {f : X → Y} {g : Y → X} {P B : Set X} {P' B' : Set Y} (hf : ContinuousOn f P)
    (hg : ContinuousOn g P') (hfP : Set.MapsTo f P P') (hfB : Set.MapsTo f B B')
    (hgP : Set.MapsTo g P' P) (hgB : Set.MapsTo g B' B) (hBP : B ⊆ P) (hBP' : B' ⊆ P')
    (hgf : ∀ x ∈ P, g (f x) = x) {k : ℕ} {c : Ch X} (hc : c ∈ Sup (T k P)) :
    Bdy k P B c ↔ Bdy k P' B' (push f c) := by
  constructor
  · intro h
    exact Bdy.map hf hfP hfB hBP h
  · intro h
    have h1 : Bdy k P B (push g (push f c)) := Bdy.map hg hgP hgB hBP' h
    rw [push_push] at h1
    have h2 : push (g ∘ f) c + push (fun x : X => x) c ∈ Sup (DG X k) := push_congr_T hgf hc
    rw [push_id, add_comm] at h2
    exact Bdy.of_add (bdy_of_DG P B h2) h1

end Exc

section Chart

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]

/-- Transport along a chart: for a compact `K` in the chart domain and a chain of the chart domain,
bounding in `(M, M - K)` is the same as bounding in `(ℝ^n, ℝ^n - φ K)`. -/
theorem chart_bdy_iff (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {K : Set M}
    (hK : IsCompact K) (hKφ : K ⊆ φ.source) {k : ℕ} {c : Ch M} (hc : c ∈ Sup (T k φ.source)) :
    Bdy k (Set.univ : Set M) Kᶜ c ↔
      Bdy k (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (φ '' K)ᶜ (push φ c) := by
  have hK' : IsCompact (φ '' K) := hK.image_of_continuousOn (φ.continuousOn.mono hKφ)
  have hK'φ : φ '' K ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hKφ hx)
  have hfB : Set.MapsTo φ (φ.source ∩ Kᶜ) (φ.target ∩ (φ '' K)ᶜ) := by
    rintro x ⟨hx, hxK⟩
    refine ⟨φ.map_source hx, ?_⟩
    rintro ⟨a, ha, hax⟩
    have hax' : a = x := φ.injOn (hKφ ha) hx hax
    exact hxK (hax' ▸ ha)
  have hgB : Set.MapsTo φ.symm (φ.target ∩ (φ '' K)ᶜ) (φ.source ∩ Kᶜ) := by
    rintro y ⟨hy, hyK⟩
    exact ⟨φ.map_target hy, fun h => hyK ⟨φ.symm y, h, φ.right_inv hy⟩⟩
  have hmid : Bdy k φ.source (φ.source ∩ Kᶜ) c ↔
      Bdy k φ.target (φ.target ∩ (φ '' K)ᶜ) (push φ c) :=
    homeo_bdy φ.continuousOn φ.continuousOn_symm (fun x hx => φ.map_source hx) hfB
      (fun y hy => φ.map_target hy) hgB Set.inter_subset_left Set.inter_subset_left
      (fun x hx => φ.left_inv hx) hc
  have hc' : push φ c ∈ Sup (T k φ.target) :=
    push_mem_T φ.continuousOn (fun x hx => φ.map_source hx) hc
  constructor
  · intro h
    exact (hmid.mp (exc_inj_univ φ.open_source hK.isClosed hKφ hc h)).mono (Set.subset_univ _)
      Set.inter_subset_right
  · intro h
    exact (hmid.mpr (exc_inj_univ φ.open_target hK'.isClosed hK'φ hc' h)).mono (Set.subset_univ _)
      Set.inter_subset_right

/-- A relative cycle of the chart domain is sent to a relative cycle of `ℝ^n`. -/
theorem chart_cyc (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {K : Set M}
    (hKφ : K ⊆ φ.source) {k : ℕ} {c : Ch M} (hc : Cyc k φ.source (φ.source ∩ Kᶜ) c) :
    Cyc k (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (φ '' K)ᶜ (push φ c) := by
  have hB : Set.MapsTo φ (φ.source ∩ Kᶜ) (φ '' K)ᶜ := by
    rintro x ⟨hx, hxK⟩ ⟨a, ha, hax⟩
    have hax' : a = x := φ.injOn (hKφ ha) hx hax
    exact hxK (hax' ▸ ha)
  exact Cyc.map φ.continuousOn (Set.mapsTo_univ _ _) hB Set.inter_subset_left hc

/-- Compact subsets of a chart domain are good. -/
theorem good_chart (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {A : Set M}
    (hA : IsCompact A) (hAφ : A ⊆ φ.source) : Good n A := by
  have hA' : IsCompact (φ '' A) := hA.image_of_continuousOn (φ.continuousOn.mono hAφ)
  have gA' := good_compact hA'
  refine ⟨fun k hk z hz => ?_, fun d hd hpt => ?_⟩
  · obtain ⟨z1, hz1, hzz1⟩ := exc_surj_univ φ.open_source hA.isClosed hAφ hz
    have h1 := gA'.1 k hk _ (chart_cyc φ hAφ hz1)
    exact Bdy.of_add hzz1 ((chart_bdy_iff φ hA hAφ hz1.1).mpr h1)
  · obtain ⟨d1, hd1, hdd1⟩ := exc_surj_univ φ.open_source hA.isClosed hAφ hd
    have h1 : Bdy n (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (φ '' A)ᶜ (push φ d1) := by
      refine gA'.2 _ (chart_cyc φ hAφ hd1) ?_
      rintro _ ⟨a, ha, rfl⟩
      have hsub : Aᶜ ⊆ ({a}ᶜ : Set M) :=
        Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr ha)
      have h2 : Bdy n (Set.univ : Set M) {a}ᶜ d1 := by
        refine Bdy.of_add (c' := d) ?_ (hpt a ha)
        rw [add_comm]
        exact hdd1.mono subset_rfl hsub
      have h3 := (chart_bdy_iff φ (isCompact_singleton (x := a))
        (Set.singleton_subset_iff.mpr (hAφ ha)) hd1.1).mp h2
      rwa [Set.image_singleton] at h3
    exact Bdy.of_add hdd1 ((chart_bdy_iff φ hA hAφ hd1.1).mpr h1)

/-- For a compact `B` in a chart domain with convex image, `H_n(M | B) → H_n(M | w)` is injective. -/
theorem chart_ball_inj (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {B : Set M}
    (hB : IsCompact B) (hBφ : B ⊆ φ.source) (hcv : Convex ℝ (φ '' B)) {c : Ch M}
    (hcy : Cyc n (Set.univ : Set M) Bᶜ c) {w : M} (hw : w ∈ B)
    (h : Bdy n (Set.univ : Set M) {w}ᶜ c) : Bdy n (Set.univ : Set M) Bᶜ c := by
  obtain ⟨c1, hc1, hcc1⟩ := exc_surj_univ φ.open_source hB.isClosed hBφ hcy
  have hsub : Bᶜ ⊆ ({w}ᶜ : Set M) := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hw)
  have h1 : Bdy n (Set.univ : Set M) {w}ᶜ c1 := by
    refine Bdy.of_add (c' := c) ?_ h
    rw [add_comm]
    exact hcc1.mono subset_rfl hsub
  have h2 := (chart_bdy_iff φ (isCompact_singleton (x := w))
    (Set.singleton_subset_iff.mpr (hBφ hw)) hc1.1).mp h1
  rw [Set.image_singleton] at h2
  have hB' : IsCompact (φ '' B) := hB.image_of_continuousOn (φ.continuousOn.mono hBφ)
  have h3 := convex_inj hcv hB'.isBounded (Set.mem_image_of_mem φ hw) (chart_cyc φ hBφ hc1) h2
  exact Bdy.of_add hcc1 ((chart_bdy_iff φ hB hBφ hc1.1).mpr h3)

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Hatcher, Lemma 3.27 (mod 2): compact subsets of a manifold are good. -/
theorem good_of_compact {A : Set M} (hA : IsCompact A) : Good n A := by
  have hlc : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (H := EuclideanSpace ℝ (Fin n)) (M := M)
  choose K hK hxK hKs using fun x : M =>
    exists_compact_subset (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source
      (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun x => interior (K x)) (fun x => isOpen_interior)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxK x⟩)
  have hAeq : A = ⋃ i ∈ t, A ∩ K i := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (ht hy)
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hy, interior_subset hyi⟩
    · intro y hy
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
      exact hyi.1
  rw [hAeq]
  exact good_biUnion
    (fun B : Set M => IsCompact B ∧ ∃ x : M, B ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun B B' h h' => ⟨h.1.inter_right h'.1.isClosed,
      h.2.imp fun x hx => Set.inter_subset_left.trans hx⟩)
    (fun B h => h.1.isClosed)
    (fun B h => by
      obtain ⟨x, hx⟩ := h.2
      exact good_chart _ h.1 hx)
    t (fun i => A ∩ K i)
    (fun i _ => ⟨hA.inter_right (hK i).isClosed, i, Set.inter_subset_right.trans (hKs i)⟩)

/-- A chart ball around `x`: a compact neighbourhood `B` of `x` in a chart domain whose image is a
closed ball. -/
theorem chart_ball (x : M) :
    ∃ (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (B' : Set (EuclideanSpace ℝ (Fin n))) (B W : Set M),
      IsOpen W ∧ x ∈ W ∧ W ⊆ B ∧ IsCompact B ∧ B ⊆ φ.source ∧ Convex ℝ B' ∧
        Bornology.IsBounded B' ∧ B'.Nonempty ∧ B' ⊆ φ.target ∧ IsClosed B' ∧ φ '' B = B' ∧
        B = φ.symm '' B' := by
  obtain ⟨φ, hxφ⟩ : ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ φ.source :=
    ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source (EuclideanSpace ℝ (Fin n)) x⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (φ.open_target.mem_nhds (φ.map_source hxφ))
  have hcomp : IsCompact (Metric.closedBall (φ x) ε) := isCompact_closedBall _ _
  refine ⟨φ, Metric.closedBall (φ x) ε, φ.symm '' Metric.closedBall (φ x) ε,
    φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε, φ.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hxφ, Metric.mem_ball_self hε⟩, ?_, hcomp.image_of_continuousOn (φ.continuousOn_symm.mono hεs),
    ?_, convex_closedBall _ _, Metric.isBounded_closedBall,
    ⟨φ x, Metric.mem_closedBall_self hε.le⟩, hεs, hcomp.isClosed, ?_, rfl⟩
  · rintro w ⟨hw, hwb⟩
    exact ⟨φ w, Metric.ball_subset_closedBall hwb, φ.left_inv hw⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact φ.map_target (hεs hy)
  · ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [φ.right_inv (hεs hz)]
      exact hz
    · intro hy
      exact ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.right_inv (hεs hy)⟩

/-- Two classes of `H_n(M | x)` that do not vanish are equal. -/
theorem local_uniq_M (x : M) {c c' : Ch M} (hc : Cyc n (Set.univ : Set M) {x}ᶜ c)
    (hc' : Cyc n (Set.univ : Set M) {x}ᶜ c') (hn : ¬ Bdy n (Set.univ : Set M) {x}ᶜ c)
    (hn' : ¬ Bdy n (Set.univ : Set M) {x}ᶜ c') : Bdy n (Set.univ : Set M) {x}ᶜ (c + c') := by
  obtain ⟨φ, hxφ⟩ : ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ φ.source :=
    ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source (EuclideanSpace ℝ (Fin n)) x⟩
  have hK : IsCompact ({x} : Set M) := isCompact_singleton
  have hKφ : ({x} : Set M) ⊆ φ.source := Set.singleton_subset_iff.mpr hxφ
  obtain ⟨c1, hc1, hcc1⟩ := exc_surj_univ φ.open_source hK.isClosed hKφ hc
  obtain ⟨c1', hc1', hcc1'⟩ := exc_surj_univ φ.open_source hK.isClosed hKφ hc'
  have hn1 : ¬ Bdy n (Set.univ : Set M) {x}ᶜ c1 := fun hb => hn (Bdy.of_add hcc1 hb)
  have hn1' : ¬ Bdy n (Set.univ : Set M) {x}ᶜ c1' := fun hb => hn' (Bdy.of_add hcc1' hb)
  have e : ∀ z : Ch M, z ∈ Sup (T n φ.source) → (Bdy n (Set.univ : Set M) {x}ᶜ z ↔
      Bdy n (Set.univ : Set (EuclideanSpace ℝ (Fin n))) {φ x}ᶜ (push φ z)) := by
    intro z hz
    have h := chart_bdy_iff φ hK hKφ hz
    rwa [Set.image_singleton] at h
  have h1 := chart_cyc φ hKφ hc1
  have h1' := chart_cyc φ hKφ hc1'
  rw [Set.image_singleton] at h1 h1'
  have hb := local_uniq (φ x) h1 h1' (fun hb => hn1 ((e c1 hc1.1).mpr hb))
    (fun hb => hn1' ((e c1' hc1'.1).mpr hb))
  have hb2 : Bdy n (Set.univ : Set M) {x}ᶜ (c1 + c1') := by
    refine (e (c1 + c1') (Submodule.add_mem _ hc1.1 hc1'.1)).mpr ?_
    rw [map_add]
    exact hb
  have e3 : c + c' = (c + c1) + (c' + c1') + (c1 + c1') :=
    eq_of_dbl (p := c1 + c1') (n := 0) (by abel)
  rw [e3]
  exact (hcc1.add hcc1').add hb2

/-- `dim H_n(M) ≤ 1` for a compact connected manifold: two `n`-cycles that do not bound are
homologous. -/
theorem top_class_uniq [CompactSpace M] [PreconnectedSpace M] {c c' : Ch M}
    (hc : Cyc n (Set.univ : Set M) ∅ c) (hc' : Cyc n (Set.univ : Set M) ∅ c')
    (hn : ¬ Bdy n (Set.univ : Set M) ∅ c) (hn' : ¬ Bdy n (Set.univ : Set M) ∅ c') :
    Bdy n (Set.univ : Set M) ∅ (c + c') := by
  have gU : Good n (Set.univ : Set M) := good_of_compact isCompact_univ
  have hcu : (Set.univ : Set M)ᶜ = ∅ := Set.compl_univ
  have key : ∀ z : Ch M, Cyc n (Set.univ : Set M) ∅ z → ¬ Bdy n (Set.univ : Set M) ∅ z →
      ∀ x : M, ¬ Bdy n (Set.univ : Set M) {x}ᶜ z := by
    intro z hz hnz
    have hopen : ∀ x : M, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
        ∀ w ∈ W, (Bdy n (Set.univ : Set M) {w}ᶜ z ↔ Bdy n (Set.univ : Set M) {x}ᶜ z) := by
      intro x
      obtain ⟨φ, B', B, W, hWo, hxW, hWB, hBc, hBφ, hcv, _, _, _, _, himg, _⟩ := chart_ball (n := n) x
      have hzB : Cyc n (Set.univ : Set M) Bᶜ z := hz.mono subset_rfl (Set.empty_subset _)
      have hcv' : Convex ℝ (φ '' B) := by
        rw [himg]
        exact hcv
      have hiff : ∀ w ∈ B, (Bdy n (Set.univ : Set M) {w}ᶜ z ↔ Bdy n (Set.univ : Set M) Bᶜ z) :=
        fun w hw => ⟨fun h => chart_ball_inj φ hBc hBφ hcv' hzB hw h, fun h => h.mono subset_rfl
          (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hw))⟩
      exact ⟨W, hWo, hxW, fun w hw => (hiff w (hWB hw)).trans (hiff x (hWB hxW)).symm⟩
    have hclopen : IsClopen {x : M | Bdy n (Set.univ : Set M) {x}ᶜ z} := by
      refine ⟨⟨isOpen_iff_forall_mem_open.mpr fun x hx => ?_⟩,
        isOpen_iff_forall_mem_open.mpr fun x hx => ?_⟩
      · obtain ⟨W, hWo, hxW, hW⟩ := hopen x
        exact ⟨W, fun w hw hwz => hx ((hW w hw).mp hwz), hWo, hxW⟩
      · obtain ⟨W, hWo, hxW, hW⟩ := hopen x
        exact ⟨W, fun w hw => (hW w hw).mpr hx, hWo, hxW⟩
    rcases isClopen_iff.mp hclopen with h | h
    · intro x hx
      have hx' : x ∈ {x : M | Bdy n (Set.univ : Set M) {x}ᶜ z} := hx
      rw [h] at hx'
      exact Set.notMem_empty x hx'
    · exfalso
      apply hnz
      have h2 := gU.2 z (by rw [hcu]; exact hz) (fun x _ => by
        have hx' : x ∈ {x : M | Bdy n (Set.univ : Set M) {x}ᶜ z} := by
          rw [h]
          exact Set.mem_univ x
        exact hx')
      rw [hcu] at h2
      exact h2
  have h1 := key c hc hn
  have h2 := key c' hc' hn'
  have h3 := gU.2 (c + c') (by rw [hcu]; exact hc.add hc') (fun x _ =>
    local_uniq_M x (hc.mono subset_rfl (Set.empty_subset _))
      (hc'.mono subset_rfl (Set.empty_subset _)) (h1 x) (h2 x))
  rw [hcu] at h3
  exact h3

/-- A class of `H_n(M | A)` that vanishes at no point of `A`. -/
def NonVan (n : ℕ) (A : Set M) : Prop :=
  ∃ o, Cyc n (Set.univ : Set M) Aᶜ o ∧ ∀ w ∈ A, ¬ Bdy n (Set.univ : Set M) {w}ᶜ o

/-- Mayer-Vietoris gluing of non-vanishing classes. -/
theorem nonVan_union {A B : Set M} (hA : IsCompact A) (hB : IsCompact B) (eA : NonVan n A)
    (eB : NonVan n B) : NonVan n (A ∪ B) := by
  obtain ⟨oA, hoA, hnA⟩ := eA
  obtain ⟨oB, hoB, hnB⟩ := eB
  have e1 : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := Set.compl_union A B
  have e2 : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
  have gAB : Good n (A ∩ B) := good_of_compact (hA.inter_right hB.isClosed)
  have hsum : Bdy n (Set.univ : Set M) (Aᶜ ∪ Bᶜ) (oA + oB) := by
    rw [← e2]
    refine gAB.2 _ ?_ ?_
    · rw [e2]
      exact (hoA.mono subset_rfl Set.subset_union_left).add
        (hoB.mono subset_rfl Set.subset_union_right)
    · intro x hx
      have hsA : Aᶜ ⊆ ({x}ᶜ : Set M) :=
        Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx.1)
      have hsB : Bᶜ ⊆ ({x}ᶜ : Set M) :=
        Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx.2)
      exact local_uniq_M x (hoA.mono subset_rfl hsA) (hoB.mono subset_rfl hsB) (hnA x hx.1)
        (hnB x hx.2)
  obtain ⟨z, hz, hzA, hzB⟩ := mv_glue
    (small_of_open hA.isClosed.isOpen_compl hB.isClosed.isOpen_compl) (Set.subset_univ _)
    (Set.subset_univ _) hoA hoB hsum
  refine ⟨z, by rw [e1]; exact hz, ?_⟩
  rintro w (hw | hw) hbw
  · have hs : Aᶜ ⊆ ({w}ᶜ : Set M) := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hw)
    refine hnA w hw (Bdy.of_add (c' := z) ?_ hbw)
    rw [add_comm]
    exact hzA.mono subset_rfl hs
  · have hs : Bᶜ ⊆ ({w}ᶜ : Set M) := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hw)
    refine hnB w hw (Bdy.of_add (c' := z) ?_ hbw)
    rw [add_comm]
    exact hzB.mono subset_rfl hs

end Chart

section Top

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]

/-- Around every point there is a chart ball carrying a non-vanishing class. -/
theorem nonVan_chart_ball (x : M) :
    ∃ (B W : Set M), IsOpen W ∧ x ∈ W ∧ W ⊆ B ∧ IsCompact B ∧ NonVan (m + 1) B := by
  obtain ⟨φ, B', B, W, hWo, hxW, hWB, hBc, hBφ, hcv, hbd, hne, hB't, hB'cl, himg, hBdef⟩ :=
    chart_ball (n := m + 1) x
  obtain ⟨mm, hmm, hmn⟩ := exists_local_class hcv hbd hne
  obtain ⟨m1, hm1, hmm1⟩ := exc_surj_univ φ.open_target hB'cl hB't hmm
  have hmaps : Set.MapsTo φ.symm (φ.target ∩ B'ᶜ) Bᶜ := by
    rintro y ⟨hy, hyB'⟩ hyB
    rw [hBdef] at hyB
    obtain ⟨b, hb, hbe⟩ := hyB
    have hby : b = y := by
      rw [← φ.right_inv (hB't hb), hbe, φ.right_inv hy]
    exact hyB' (hby ▸ hb)
  have ho : Cyc (m + 1) (Set.univ : Set M) Bᶜ (push φ.symm m1) :=
    Cyc.map φ.continuousOn_symm (Set.mapsTo_univ _ _) hmaps Set.inter_subset_left hm1
  have ho1 : push φ.symm m1 ∈ Sup (T (m + 1) φ.source) :=
    push_mem_T φ.continuousOn_symm (fun y hy => φ.map_target hy) hm1.1
  refine ⟨B, W, hWo, hxW, hWB, hBc, push φ.symm m1, ho, ?_⟩
  intro w hw hbw
  have hφw : φ w ∈ B' := by
    rw [← himg]
    exact Set.mem_image_of_mem φ hw
  have h1 := (chart_bdy_iff φ (isCompact_singleton (x := w))
    (Set.singleton_subset_iff.mpr (hBφ hw)) ho1).mp hbw
  rw [Set.image_singleton, push_push] at h1
  have hdg : push (φ ∘ φ.symm) m1 + push (fun y : EuclideanSpace ℝ (Fin (m + 1)) => y) m1 ∈
      Sup (DG (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :=
    push_congr_T (fun y hy => φ.right_inv hy) hm1.1
  rw [push_id, add_comm (push (φ ∘ φ.symm) m1)] at hdg
  have h2 : Bdy (m + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) {φ w}ᶜ m1 :=
    Bdy.of_add (bdy_of_DG _ _ hdg) h1
  have hsub : B'ᶜ ⊆ ({φ w}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
    Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hφw)
  exact hmn (φ w) hφw (Bdy.of_add (hmm1.mono subset_rfl hsub) h2)

/-- `H_n(M) ≠ 0` for a compact manifold of dimension `n ≥ 1` (mod 2 fundamental class). -/
theorem top_class_exists [CompactSpace M] [Nonempty M] :
    ∃ o, Cyc (m + 1) (Set.univ : Set M) ∅ o ∧ ¬ Bdy (m + 1) (Set.univ : Set M) ∅ o := by
  choose B W hWo hxW hWB hBc hnv using fun x : M => nonVan_chart_ball (m := m) x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  have hall : ∀ s : Finset M, NonVan (m + 1) (⋃ i ∈ s, B i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : (⋃ i ∈ (∅ : Finset M), B i) = ∅ := by simp
      rw [h]
      exact ⟨0, ⟨Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _⟩,
        fun w hw => absurd hw (Set.notMem_empty w)⟩
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact nonVan_union (hBc a) (s.isCompact_biUnion fun i _ => hBc i) (hnv a) ih
  obtain ⟨o, ho, hno⟩ := hall t
  have hU : (⋃ i ∈ t, B i) = Set.univ := Set.eq_univ_of_forall fun y => by
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hWB i hyi⟩
  rw [hU] at ho hno
  rw [Set.compl_univ] at ho
  obtain ⟨w⟩ := ‹Nonempty M›
  exact ⟨o, ho, fun hb => hno w (Set.mem_univ w) (hb.mono subset_rfl (Set.empty_subset _))⟩

end Top

end OMA.JB


/-!
L8_ENR: a compact topological manifold embedded in a metric space `E` is a neighbourhood retract:
there are an open `W ⊇ e(M)` and `ρ : W → M` continuous with `ρ ∘ e = id`.
(Dold, Lectures on Algebraic Topology, IV.8: finite unions of open ENRs are ENRs; Hatcher, Algebraic
Topology, Cor. A.9.) Proof: induction over a finite cover by chart neighbourhoods; the local
retraction `φ⁻¹ ∘ g` (with `g` a Tietze extension of `φ ∘ e⁻¹`) is glued to the retraction already
built by a convex combination in the chart, with an Urysohn function as the coefficient.
-/

namespace OMA.JB

section ENR

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {E : Type} [MetricSpace E]

/-- A retraction onto `M` defined on a neighbourhood of `e(A)`. -/
def Retr (e : M → E) (A : Set M) : Prop :=
  ∃ (W : Set E) (ρ : E → M), IsOpen W ∧ e '' A ⊆ W ∧ ContinuousOn ρ W ∧ ∀ p, e p ∈ W → ρ (e p) = p

lemma contAt_of_eqOn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f f' : X → Y}
    {U : Set X} (hU : IsOpen U) (hf : ContinuousOn f' U) (heq : ∀ w ∈ U, f w = f' w) {y : X}
    (hy : y ∈ U) : ContinuousAt f y :=
  (hf.continuousAt (hU.mem_nhds hy)).congr
    (Filter.eventually_of_mem (hU.mem_nhds hy) fun w hw => (heq w hw).symm)

/-- The local retraction in a chart. -/
theorem retr_local [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {e : M → E} (he : Continuous e)
    (hinj : Function.Injective e) (x : M) :
    ∃ (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (B : Set (EuclideanSpace ℝ (Fin n))) (W : Set E) (g : E → EuclideanSpace ℝ (Fin n))
      (A : Set M), Convex ℝ B ∧ IsOpen B ∧ B ⊆ φ.target ∧ IsOpen W ∧ ContinuousOn g W ∧
        Set.MapsTo g W B ∧ (∀ p, e p ∈ W → p ∈ φ.source ∧ g (e p) = φ p) ∧ IsCompact A ∧
        x ∈ interior A ∧ e '' A ⊆ W := by
  obtain ⟨φ, hxφ⟩ : ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ φ.source :=
    ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source (EuclideanSpace ℝ (Fin n)) x⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (φ.open_target.mem_nhds (φ.map_source hxφ))
  have hQc : IsCompact (φ.symm '' Metric.closedBall (φ x) ε) :=
    (isCompact_closedBall (φ x) ε).image_of_continuousOn (φ.continuousOn_symm.mono hεs)
  have hQφ : φ.symm '' Metric.closedBall (φ x) ε ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.map_target (hεs hy)
  have hUo : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε) :=
    φ.isOpen_inter_preimage Metric.isOpen_ball
  have hxU : x ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε := ⟨hxφ, Metric.mem_ball_self hε⟩
  have hUQ : φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε ⊆ φ.symm '' Metric.closedBall (φ x) ε := by
    rintro w ⟨hw, hwb⟩
    exact ⟨φ w, Metric.ball_subset_closedBall hwb, φ.left_inv hw⟩
  haveI : CompactSpace ↥(φ.symm '' Metric.closedBall (φ x) ε) := isCompact_iff_compactSpace.mp hQc
  have hcl : Topology.IsClosedEmbedding
      (fun q : ↥(φ.symm '' Metric.closedBall (φ x) ε) => e q.1) :=
    (he.comp continuous_subtype_val).isClosedEmbedding (hinj.comp Subtype.val_injective)
  have hfc : Continuous (fun q : ↥(φ.symm '' Metric.closedBall (φ x) ε) => φ q.1) :=
    continuousOn_iff_continuous_restrict.mp (φ.continuousOn.mono hQφ)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' hcl ⟨_, hfc⟩
  have hgQ : ∀ q ∈ φ.symm '' Metric.closedBall (φ x) ε, g (e q) = φ q := fun q hq =>
    congrFun hg ⟨q, hq⟩
  have hUc : IsCompact (e '' (φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε)ᶜ) :=
    hUo.isClosed_compl.isCompact.image he
  have hpU : ∀ p : M, e p ∉ e '' (φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε)ᶜ →
      p ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε := by
    intro p hp
    by_contra hpU
    exact hp ⟨p, hpU, rfl⟩
  haveI : LocallyCompactSpace M := inferInstance
  obtain ⟨A, hA, hxA, hAU⟩ := exists_compact_subset hUo hxU
  refine ⟨φ, Metric.ball (φ x) ε,
    g ⁻¹' Metric.ball (φ x) ε ∩ (e '' (φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε)ᶜ)ᶜ, g, A,
    convex_ball _ _, Metric.isOpen_ball, Metric.ball_subset_closedBall.trans hεs,
    (g.continuous.isOpen_preimage _ Metric.isOpen_ball).inter hUc.isClosed.isOpen_compl,
    g.continuous.continuousOn, fun y hy => hy.1, ?_, hA, hxA, ?_⟩
  · intro p hp
    have hpU' := hpU p hp.2
    exact ⟨hpU'.1, hgQ p (hUQ hpU')⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hpU' := hAU hp
    refine ⟨?_, ?_⟩
    · show g (e p) ∈ Metric.ball (φ x) ε
      rw [hgQ p (hUQ hpU')]
      exact hpU'.2
    · rintro ⟨q, hq, hqp⟩
      exact hq (hinj hqp ▸ hpU')

/-- Gluing a retraction near `e(A₁)` with a local retraction in a chart near `e(A₂)`. -/
theorem retr_glue {e : M → E} (he : Continuous e) (hinj : Function.Injective e) {A1 A2 : Set M}
    (hA1 : IsCompact A1) (hA2 : IsCompact A2) (h1 : Retr e A1)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {B : Set (EuclideanSpace ℝ (Fin n))} {W2 : Set E} {g : E → EuclideanSpace ℝ (Fin n)}
    (hB : Convex ℝ B) (hBo : IsOpen B) (hBt : B ⊆ φ.target) (hW2 : IsOpen W2)
    (hg : ContinuousOn g W2) (hgB : Set.MapsTo g W2 B)
    (hgφ : ∀ p, e p ∈ W2 → p ∈ φ.source ∧ g (e p) = φ p) (hA2W : e '' A2 ⊆ W2) :
    Retr e (A1 ∪ A2) := by
  classical
  obtain ⟨W1, ρ1, hW1, hA1W, hρ1, hρ1e⟩ := h1
  have hG1 : IsOpen (W1 ∩ ρ1 ⁻¹' (φ.source ∩ φ ⁻¹' B)) :=
    hρ1.isOpen_inter_preimage hW1 (φ.isOpen_inter_preimage hBo)
  obtain ⟨G, hGo, hGdef⟩ : ∃ G : Set E, IsOpen G ∧
      ∀ y, y ∈ G ↔ (y ∈ W1 ∧ ρ1 y ∈ φ.source ∧ φ (ρ1 y) ∈ B ∧ y ∈ W2) :=
    ⟨_, hG1.inter hW2, fun y => ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩,
      fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩⟩
  have hC1 : IsClosed (e '' A1 ∩ Gᶜ) := ((hA1.image he).isClosed).inter hGo.isClosed_compl
  have hC2 : IsClosed (e '' A2 ∩ Gᶜ) := ((hA2.image he).isClosed).inter hGo.isClosed_compl
  have hC12 : e '' A1 ∩ Gᶜ ⊆ (e '' A2 ∩ Gᶜ)ᶜ := by
    rintro y ⟨⟨p, hp, rfl⟩, hyG⟩ ⟨⟨q, hq, hqp⟩, _⟩
    have hpq : q = p := hinj hqp
    have hw1 : e p ∈ W1 := hA1W ⟨p, hp, rfl⟩
    have hw2 : e p ∈ W2 := hA2W ⟨p, hpq ▸ hq, rfl⟩
    have hρp := hρ1e p hw1
    have hφp := hgφ p hw2
    refine hyG ((hGdef (e p)).mpr ⟨hw1, ?_, ?_, hw2⟩)
    · rw [hρp]
      exact hφp.1
    · rw [hρp, ← hφp.2]
      exact hgB hw2
  obtain ⟨V1, hV1o, hC1V1, hV1cl⟩ := normal_exists_closure_subset hC1 hC2.isOpen_compl hC12
  have hC21 : e '' A2 ∩ Gᶜ ⊆ (closure V1)ᶜ := fun y hy hy1 => hV1cl hy1 hy
  obtain ⟨V2, hV2o, hC2V2, hV2cl⟩ := normal_exists_closure_subset hC2
    isClosed_closure.isOpen_compl hC21
  have hV12 : ∀ y, y ∈ V1 → y ∉ V2 := fun y hy1 hy2 =>
    hV2cl (subset_closure hy2) (subset_closure hy1)
  obtain ⟨u, hu0, hu1, hu01⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure (s := V1)) (isClosed_closure (s := V2))
    (Set.disjoint_left.mpr fun y hy1 hy2 => hV2cl hy2 hy1)
  have hu0' : ∀ y ∈ V1, u y = 0 := fun y hy => hu0 (subset_closure hy)
  have hu1' : ∀ y ∈ V2, u y = 1 := fun y hy => hu1 (subset_closure hy)
  -- the glued map
  have hFc : ContinuousOn (fun y => φ.symm ((1 - u y) • φ (ρ1 y) + u y • g y)) G := by
    have hc1 : ContinuousOn (fun y => φ (ρ1 y)) G :=
      φ.continuousOn.comp (hρ1.mono fun y hy => ((hGdef y).mp hy).1)
        fun y hy => ((hGdef y).mp hy).2.1
    have hc2 : ContinuousOn g G := hg.mono fun y hy => ((hGdef y).mp hy).2.2.2
    have hc3 : ContinuousOn (fun y => (1 - u y) • φ (ρ1 y) + u y • g y) G :=
      ((continuousOn_const.sub u.continuous.continuousOn).smul hc1).add
        (u.continuous.continuousOn.smul hc2)
    refine φ.continuousOn_symm.comp hc3 fun y hy => hBt ?_
    have hy' := (hGdef y).mp hy
    exact hB hy'.2.2.1 (hgB hy'.2.2.2) (sub_nonneg.mpr (hu01 y).2) (hu01 y).1 (sub_add_cancel _ _)
  have hF1 : ∀ y ∈ G, y ∈ V1 → φ.symm ((1 - u y) • φ (ρ1 y) + u y • g y) = ρ1 y := by
    intro y hy hyV
    rw [hu0' y hyV, sub_zero, one_smul, zero_smul, add_zero]
    exact φ.left_inv ((hGdef y).mp hy).2.1
  have hF2 : ∀ y ∈ G, y ∈ V2 → φ.symm ((1 - u y) • φ (ρ1 y) + u y • g y) = φ.symm (g y) := by
    intro y _ hyV
    rw [hu1' y hyV, sub_self, zero_smul, one_smul, zero_add]
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : E → M, ∀ y, ρ y =
      if y ∈ G then φ.symm ((1 - u y) • φ (ρ1 y) + u y • g y)
        else if y ∈ V1 then ρ1 y else φ.symm (g y) := ⟨_, fun _ => rfl⟩
  refine ⟨G ∪ (W1 ∩ V1) ∪ (W2 ∩ V2), ρ,
    (hGo.union (hW1.inter hV1o)).union (hW2.inter hV2o), ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp | hp, rfl⟩
    · by_cases hG : e p ∈ G
      · exact Or.inl (Or.inl hG)
      · exact Or.inl (Or.inr ⟨hA1W ⟨p, hp, rfl⟩, hC1V1 ⟨⟨p, hp, rfl⟩, hG⟩⟩)
    · by_cases hG : e p ∈ G
      · exact Or.inl (Or.inl hG)
      · exact Or.inr ⟨hA2W ⟨p, hp, rfl⟩, hC2V2 ⟨⟨p, hp, rfl⟩, hG⟩⟩
  · refine (((hGo.union (hW1.inter hV1o)).union (hW2.inter hV2o)).continuousOn_iff).mpr ?_
    rintro y ((hy | hy) | hy)
    · refine contAt_of_eqOn hGo hFc (fun w hw => ?_) hy
      rw [hρdef, if_pos hw]
    · refine contAt_of_eqOn (hW1.inter hV1o) (hρ1.mono Set.inter_subset_left) (fun w hw => ?_) hy
      rw [hρdef]
      by_cases hG : w ∈ G
      · rw [if_pos hG]
        exact hF1 w hG hw.2
      · rw [if_neg hG, if_pos hw.2]
    · have hc : ContinuousOn (fun y => φ.symm (g y)) (W2 ∩ V2) :=
        φ.continuousOn_symm.comp (hg.mono Set.inter_subset_left) fun w hw => hBt (hgB hw.1)
      refine contAt_of_eqOn (hW2.inter hV2o) hc (fun w hw => ?_) hy
      rw [hρdef]
      by_cases hG : w ∈ G
      · rw [if_pos hG]
        exact hF2 w hG hw.2
      · rw [if_neg hG, if_neg fun hw1 => hV12 w hw1 hw.2]
  · intro p hpW
    rw [hρdef]
    by_cases hG : e p ∈ G
    · rw [if_pos hG]
      have hG' := (hGdef (e p)).mp hG
      have hφp := hgφ p hG'.2.2.2
      rw [hρ1e p hG'.1, hφp.2, ← add_smul, sub_add_cancel, one_smul]
      exact φ.left_inv hφp.1
    · rw [if_neg hG]
      rcases hpW with (hG' | hw) | hw
      · exact absurd hG' hG
      · rw [if_pos hw.2]
        exact hρ1e p hw.1
      · rw [if_neg fun hw1 => hV12 _ hw1 hw.2]
        have hφp := hgφ p hw.1
        rw [hφp.2]
        exact φ.left_inv hφp.1

/-- A compact manifold embedded in a metric space is a neighbourhood retract. -/
theorem exists_retraction [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [Nonempty M] {e : M → E}
    (he : Continuous e) (hinj : Function.Injective e) :
    ∃ (W : Set E) (ρ : E → M), IsOpen W ∧ Set.range e ⊆ W ∧ ContinuousOn ρ W ∧
      ∀ p, ρ (e p) = p := by
  classical
  choose φ B W2 g A hB hBo hBt hW2 hg hgB hgφ hA hxA hAW using
    fun x : M => retr_local (n := n) he hinj x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (A x))
    (fun x => isOpen_interior) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxA x⟩)
  have hall : ∀ s : Finset M, Retr e (⋃ i ∈ s, A i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨p0⟩ := ‹Nonempty M›
      refine ⟨∅, fun _ => p0, isOpen_empty, ?_, continuousOn_empty _, fun p hp =>
        absurd hp (Set.notMem_empty _)⟩
      rintro _ ⟨p, hp, rfl⟩
      simp at hp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Set.union_comm]
      exact retr_glue he hinj (s.isCompact_biUnion fun i _ => hA i) (hA a) ih (hB a) (hBo a)
        (hBt a) (hW2 a) (hg a) (hgB a) (hgφ a) (hAW a)
  obtain ⟨W, ρ, hW, hAW', hρ, hρe⟩ := hall t
  have hrange : Set.range e ⊆ W := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
    exact hAW' ⟨p, Set.mem_iUnion₂.mpr ⟨i, hi, interior_subset hpi⟩, rfl⟩
  exact ⟨W, ρ, hW, hrange, hρ, fun p => hρe p (hrange (Set.mem_range_self p))⟩

end ENR

end OMA.JB


/-!
L9_Link: top-degree Alexander duality mod 2 for a compact manifold `M^n ⊂ ℝ^{n+1}` that is a
neighbourhood retract, in linking form. For the fundamental cycle `o` of `M` and `x ∉ e(M)` put
`lk(x) := [e_* o] ∈ H_n(ℝ^{n+1} - x)`. Then
* `link_loc`: `lk` is locally constant on the complement;
* `link_far`: `lk = 0` far away;
* `link_all`: `lk` is not identically zero (otherwise `o` bounds in `M`);
* `link_sep`: two points separated by a decomposition of the complement into two open sets have
  different `lk` (so the complement has at most two components).
Sources: Hatcher, Algebraic Topology, Prop. 2B.1 and Thm. 3.44 (the top-degree part of the proof);
Dold, Lectures on Algebraic Topology, VIII.7 (duality for neighbourhood retracts).
-/

namespace OMA.JB

section Conn

variable {X : Type} [TopologicalSpace X]

/-- Exactness of `H_{k+1}(A, B) → H_k(B) → H_k(A)`. -/
theorem sub_inj {A B : Set X} {k : ℕ} (ht : Triv (k + 1) A B) {z : Ch X} (hz : z ∈ Sup (T k B))
    (hb : Bdy k A ∅ z) : Bdy k B ∅ z := by
  obtain ⟨d, hd, hzd⟩ := hb
  rw [T_empty] at hzd
  have hcy : Cyc (k + 1) A B d := by
    refine cyc_succ hd ?_
    have e1 : bd (k + 1) d = z + (z + bd (k + 1) d) := (add_cancel_left_ch z _).symm
    rw [e1]
    exact Submodule.add_mem _ hz (dg_mem_T B hzd)
  obtain ⟨f, hf, hdf⟩ := ht d hcy
  refine ⟨d + bd (k + 1 + 1) f, hdf, ?_⟩
  rw [T_empty, map_add, bd_bd, add_zero]
  exact hzd

/-- The connecting map `H_{k+1}(V, B) → H_k(B)` is well defined. -/
theorem conn_mp {V B : Set X} {k : ℕ} {c : Ch X} (hb : Bdy (k + 1) V B c) :
    Bdy k B ∅ (bd (k + 1) c) := by
  obtain ⟨d, hd, hcd⟩ := hb
  refine ⟨c + bd (k + 1 + 1) d, hcd, ?_⟩
  rw [map_add, bd_bd, add_zero, add_self_ch]
  exact Submodule.zero_mem _

/-- The connecting map `H_{k+1}(V, B) → H_k(B)` is injective when `H_{k+1}(V) = 0`. -/
theorem conn_mpr {V B : Set X} (hBV : B ⊆ V) {k : ℕ} (ht : Triv (k + 1) V ∅) {c : Ch X}
    (hc : Cyc (k + 1) V B c) (hb : Bdy k B ∅ (bd (k + 1) c)) : Bdy (k + 1) V B c := by
  obtain ⟨t, ht1, ht2⟩ := hb
  have hcy : Cyc (k + 1) V ∅ (c + t) := by
    refine cyc_succ (Submodule.add_mem _ hc.1 (sup_mono (T_mono _ hBV) ht1)) ?_
    rw [map_add]
    exact ht2
  obtain ⟨f, hf, hcf⟩ := ht _ hcy
  refine ⟨f, hf, ?_⟩
  have e1 : c + bd (k + 1 + 1) f = t + (c + t + bd (k + 1 + 1) f) :=
    eq_of_dbl (p := t) (n := 0) (by abel)
  rw [e1]
  exact Submodule.add_mem _ ht1 (sup_mono (T_mono _ (Set.empty_subset B)) hcf)

end Conn

section Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex sets have no homology in positive degrees. -/
theorem triv_convex {A : Set E} (hA : Convex ℝ A) {p : E} (hp : p ∈ A) {k : ℕ} (hk : 0 < k) :
    Triv k A ∅ :=
  triv_of_contract (Hm := fun y t => y + (t : ℝ) • (p - y)) p
    (continuous_fst.add ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_const.sub continuous_fst))).continuousOn
    (fun y hy t => hA.add_smul_sub_mem hy hp t.2)
    (fun y _ => by
      show y + ((0 : unitInterval) : ℝ) • (p - y) = y
      rw [Set.Icc.coe_zero, zero_smul, add_zero])
    (fun y _ => by
      show y + ((1 : unitInterval) : ℝ) • (p - y) = p
      rw [Set.Icc.coe_one, one_smul, add_sub_cancel])
    hk ∅ (Set.empty_subset _) (fun x hx => absurd hx (Set.notMem_empty x))

/-- Whether a cycle of `K` bounds in the complement of a point is locally constant off `K`. -/
theorem link_loc {K : Set E} (hK : IsClosed K) {k : ℕ} {z : Ch E} (hz : z ∈ Sup (T k K)) {x : E}
    (hx : x ∉ K) :
    ∃ ε, 0 < ε ∧ Metric.ball x ε ⊆ Kᶜ ∧
      ∀ x' ∈ Metric.ball x ε, (Bdy k ({x'}ᶜ : Set E) ∅ z ↔ Bdy k ({x}ᶜ : Set E) ∅ z) := by
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hK.isOpen_compl.mem_nhds hx)
  have hzB : z ∈ Sup (T k (Metric.closedBall x ε)ᶜ) :=
    sup_mono (T_mono _ (Set.subset_compl_comm.mp hεs)) hz
  have hiff : ∀ x' ∈ Metric.closedBall x ε,
      (Bdy k ({x'}ᶜ : Set E) ∅ z ↔ Bdy k (Metric.closedBall x ε)ᶜ ∅ z) := by
    intro x' hx'
    obtain ⟨R, hR⟩ := (Metric.isBounded_closedBall (x := x) (r := ε)).subset_ball x'
    exact ⟨fun h => sub_inj (triv_convex_compl (convex_closedBall x ε) hx' hR (k + 1)) hzB h,
      fun h => h.mono (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx')) subset_rfl⟩
  exact ⟨ε, hε, fun y hy => hεs (Metric.ball_subset_closedBall hy), fun x' hx' =>
    (hiff x' (Metric.ball_subset_closedBall hx')).trans
      (hiff x (Metric.mem_closedBall_self hε.le)).symm⟩

/-- A cycle of a bounded set bounds in the complement of every far point. -/
theorem link_far {K : Set E} {R : ℝ} (hKR : K ⊆ Metric.closedBall 0 R) (hne : K.Nonempty) {k : ℕ}
    (hk : 0 < k) {z : Ch E} (hz : Cyc k K ∅ z) {x : E} (hx : R < ‖x‖) :
    Bdy k ({x}ᶜ : Set E) ∅ z := by
  obtain ⟨p, hp⟩ := hne
  refine (triv_convex (convex_closedBall 0 R) (hKR hp) hk z (hz.mono hKR subset_rfl)).mono ?_
    subset_rfl
  intro y hy hyx
  rw [Set.mem_singleton_iff.mp hyx, Metric.mem_closedBall, dist_zero_right] at hy
  linarith

/-- The complement of a closed ball is connected in dimension at least two. -/
theorem far_preconnected (h : 1 < Module.rank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected (Metric.closedBall (0 : E) R)ᶜ := by
  have hs : IsPreconnected (Metric.sphere (0 : E) 1 ×ˢ Set.Ioi R) :=
    (isPreconnected_sphere h 0 1).prod isPreconnected_Ioi
  have himg : (fun p : E × ℝ => p.2 • p.1) '' (Metric.sphere (0 : E) 1 ×ˢ Set.Ioi R) =
      (Metric.closedBall (0 : E) R)ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs1, ht⟩, rfl⟩
      have hs' : ‖s‖ = 1 := mem_sphere_zero_iff_norm.mp hs1
      have ht' : R < t := ht
      show t • s ∉ Metric.closedBall (0 : E) R
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hs', mul_one, Real.norm_eq_abs,
        abs_of_pos (lt_of_le_of_lt hR ht')]
      exact not_le.mpr ht'
    · intro hy
      have hy' : R < ‖y‖ := by
        have h1 : ¬ dist y 0 ≤ R := hy
        rw [dist_zero_right, not_le] at h1
        exact h1
      have hn : 0 < ‖y‖ := lt_of_le_of_lt hR hy'
      refine ⟨(‖y‖⁻¹ • y, ‖y‖), ⟨?_, hy'⟩, ?_⟩
      · show ‖y‖⁻¹ • y ∈ Metric.sphere (0 : E) 1
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      · show ‖y‖ • ‖y‖⁻¹ • y = y
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [← himg]
  exact hs.image _ (continuous_snd.smul continuous_fst).continuousOn

end Normed

section Tube

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type} [TopologicalSpace M]

/-- A neighbourhood of `e(M)` on which the retraction moves points by less than their distance to
`x₁` and `x₂`. -/
theorem tube {e : M → E} (he : Continuous e) {W : Set E} (hW : IsOpen W) {ρ : E → M}
    (hρ : ContinuousOn ρ W) (hKW : Set.range e ⊆ W) (hρe : ∀ p, ρ (e p) = p) {x1 x2 : E}
    (h1 : x1 ∉ Set.range e) (h2 : x2 ∉ Set.range e) :
    ∃ Wp : Set E, IsOpen Wp ∧ Set.range e ⊆ Wp ∧ Wp ⊆ W ∧ x1 ∉ Wp ∧ x2 ∉ Wp ∧
      ∀ y ∈ Wp, ∀ t : unitInterval,
        y + (t : ℝ) • (e (ρ y) - y) ≠ x1 ∧ y + (t : ℝ) • (e (ρ y) - y) ≠ x2 := by
  have hcont : ContinuousOn (fun y => ‖e (ρ y) - y‖) W :=
    ((he.comp_continuousOn hρ).sub continuousOn_id).norm
  have hg : ∀ x0 : E, ContinuousOn (fun y => dist y x0 - ‖e (ρ y) - y‖) W := fun x0 =>
    (continuous_id.dist continuous_const).continuousOn.sub hcont
  have hopen : ∀ x0 : E, IsOpen (W ∩ (fun y => dist y x0 - ‖e (ρ y) - y‖) ⁻¹' Set.Ioi 0) :=
    fun x0 => (hg x0).isOpen_inter_preimage hW isOpen_Ioi
  have hmem : ∀ (x0 y : E), y ∈ W ∩ (fun y => dist y x0 - ‖e (ρ y) - y‖) ⁻¹' Set.Ioi 0 ↔
      (y ∈ W ∧ ‖e (ρ y) - y‖ < dist y x0) := by
    intro x0 y
    constructor
    · rintro ⟨hy, hy1⟩
      have hy2 : 0 < dist y x0 - ‖e (ρ y) - y‖ := hy1
      exact ⟨hy, sub_pos.mp hy2⟩
    · rintro ⟨hy, hy1⟩
      have hy2 : 0 < dist y x0 - ‖e (ρ y) - y‖ := sub_pos.mpr hy1
      exact ⟨hy, hy2⟩
  have hstay : ∀ (x0 y : E), ‖e (ρ y) - y‖ < dist y x0 → ∀ t : unitInterval,
      y + (t : ℝ) • (e (ρ y) - y) ≠ x0 := by
    intro x0 y hy t h
    have h3 : dist y x0 ≤ ‖e (ρ y) - y‖ := by
      rw [← h, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    linarith
  have hin : ∀ x0 : E, x0 ∉ Set.range e → ∀ p : M,
      e p ∈ W ∩ (fun y => dist y x0 - ‖e (ρ y) - y‖) ⁻¹' Set.Ioi 0 := by
    intro x0 hx0 p
    refine (hmem x0 (e p)).mpr ⟨hKW (Set.mem_range_self p), ?_⟩
    rw [hρe, sub_self, norm_zero]
    exact dist_pos.mpr fun hp => hx0 ⟨p, hp⟩
  have hout : ∀ x0 : E, x0 ∉ W ∩ (fun y => dist y x0 - ‖e (ρ y) - y‖) ⁻¹' Set.Ioi 0 := by
    intro x0 hx
    have h3 := ((hmem x0 x0).mp hx).2
    rw [dist_self] at h3
    exact absurd h3 (not_lt.mpr (norm_nonneg _))
  refine ⟨(W ∩ (fun y => dist y x1 - ‖e (ρ y) - y‖) ⁻¹' Set.Ioi 0) ∩
    (W ∩ (fun y => dist y x2 - ‖e (ρ y) - y‖) ⁻¹' Set.Ioi 0), (hopen x1).inter (hopen x2), ?_,
    fun y hy => hy.1.1, fun hx => hout x1 hx.1, fun hx => hout x2 hx.2, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨hin x1 h1 p, hin x2 h2 p⟩
  · intro y hy t
    exact ⟨hstay x1 y ((hmem x1 y).mp hy.1).2 t, hstay x2 y ((hmem x2 y).mp hy.2).2 t⟩

end Tube

section Link

variable {m : ℕ} {M : Type} [TopologicalSpace M]

/-- If the image of `o` bounds in the complement of every point off `e(M)`, then `o` bounds in `M`
(Hatcher, Lemma 3.27 (b) for the compact set `B̄_R - W` of `ℝ^{n+1}`, and the retraction). -/
theorem link_all {e : M → EuclideanSpace ℝ (Fin (m + 1 + 1))} (he : Continuous e)
    (hK : IsCompact (Set.range e)) {W : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))} (hW : IsOpen W)
    (hKW : Set.range e ⊆ W) {ρ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → M} (hρ : ContinuousOn ρ W)
    (hρe : ∀ p, ρ (e p) = p) [Nonempty M] {o : Ch M} (ho : Cyc (m + 1) (Set.univ : Set M) ∅ o)
    (hall : ∀ x, x ∉ Set.range e →
      Bdy (m + 1) ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o)) :
    Bdy (m + 1) (Set.univ : Set M) ∅ o := by
  classical
  obtain ⟨p0⟩ := ‹Nonempty M›
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1)))
  have hW0 : IsOpen (W ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R) :=
    hW.inter Metric.isOpen_ball
  have hKW0 : Set.range e ⊆ W ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R :=
    fun y hy => ⟨hKW hy, hR hy⟩
  obtain ⟨Kc, hKc, hKcdef⟩ : ∃ Kc : Set (EuclideanSpace ℝ (Fin (m + 1 + 1))), IsCompact Kc ∧
      ∀ y, y ∈ Kc ↔ (y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R ∧
        y ∉ W ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R) :=
    ⟨_, (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R).diff hW0, fun y => Iff.rfl⟩
  have hKK : Set.range e ⊆ Kcᶜ := fun y hy hyK => ((hKcdef y).mp hyK).2 (hKW0 hy)
  have hz0 : Cyc (m + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o) :=
    Cyc.map he.continuousOn (Set.mapsTo_univ _ _) (fun _ hx => absurd hx (Set.notMem_empty _))
      (Set.empty_subset _) ho
  have hzK : push e o ∈ Sup (T (m + 1) (Set.range e)) :=
    push_mem_T he.continuousOn (fun x _ => Set.mem_range_self x) ho.1
  have hT1 : Triv (m + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ :=
    triv_convex convex_univ (Set.mem_univ 0) (Nat.succ_pos m)
  have hT2 : Triv (m + 1 + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ :=
    triv_convex convex_univ (Set.mem_univ 0) (Nat.succ_pos (m + 1))
  obtain ⟨ν, hν, hzν⟩ := hT1 _ hz0
  rw [T_empty] at hzν
  have e1 : bd (m + 1 + 1) ν = push e o + (push e o + bd (m + 1 + 1) ν) :=
    (add_cancel_left_ch _ _).symm
  have e2 : push e o = bd (m + 1 + 1) ν + (push e o + bd (m + 1 + 1) ν) := by
    rw [add_comm (push e o), add_cancel_left_ch]
  have hbν : ∀ B : Set (EuclideanSpace ℝ (Fin (m + 1 + 1))), Set.range e ⊆ B →
      bd (m + 1 + 1) ν ∈ Sup (T (m + 1) B) := by
    intro B hB
    rw [e1]
    exact Submodule.add_mem _ (sup_mono (T_mono _ hB) hzK) (dg_mem_T B hzν)
  have hcν : Cyc (m + 1 + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) Kcᶜ ν :=
    cyc_succ hν (hbν _ hKK)
  have hpt : ∀ x ∈ Kc, Bdy (m + 1 + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) {x}ᶜ ν := by
    intro x hx
    have hxK : x ∉ Set.range e := fun h => hKK h hx
    have hsub : Set.range e ⊆ ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) :=
      Set.subset_compl_singleton_iff.mpr hxK
    refine conn_mpr (Set.subset_univ _) hT2 (cyc_succ hν (hbν _ hsub)) ?_
    rw [e1]
    exact (hall x hxK).add (bdy_of_DG _ _ hzν)
  have hgood := (good_compact hKc).2 ν hcν hpt
  have hb0 : Bdy (m + 1) Kcᶜ ∅ (push e o) := by
    rw [e2]
    exact (conn_mp hgood).add (bdy_of_DG _ _ hzν)
  have hρ' : ContinuousOn
      (fun y => if y ∈ W ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R then ρ y else p0)
      Kcᶜ := by
    refine (hKc.isClosed.isOpen_compl.continuousOn_iff).mpr fun y hy => ?_
    by_cases hyW : y ∈ W ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R
    · refine (hρ.continuousAt (hW.mem_nhds hyW.1)).congr ?_
      exact Filter.eventually_of_mem (hW0.mem_nhds hyW) fun w hw => (if_pos hw).symm
    · have hyB : y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R)ᶜ :=
        fun hyB => hy ((hKcdef y).mpr ⟨hyB, hyW⟩)
      refine (continuousAt_const (y := p0)).congr ?_
      exact Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hyB)
        fun w hw => (if_neg fun hwW => hw (Metric.ball_subset_closedBall hwW.2)).symm
  have hb1 := Bdy.map (A' := (Set.univ : Set M)) (B' := (∅ : Set M)) hρ' (Set.mapsTo_univ _ _)
    (fun _ hx => absurd hx (Set.notMem_empty _)) (Set.empty_subset _) hb0
  rw [push_push] at hb1
  have hdg := push_congr_T (f := (fun y =>
      if y ∈ W ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R then ρ y else p0) ∘ e)
    (g := fun x : M => x) (fun p _ => by
      show (if e p ∈ W ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R then ρ (e p)
        else p0) = p
      rw [if_pos (hKW0 (Set.mem_range_self p)), hρe]) ho.1
  rw [push_id, add_comm (push _ o)] at hdg
  exact Bdy.of_add (bdy_of_DG _ _ hdg) hb1

set_option maxHeartbeats 800000 in
/-- Separation: if the complement of `e(M)` is the union of disjoint open sets `O` (bounded) and
`O'`, then `e_* o` does not bound in the complement of a point of `O` and bounds in the complement
of a point of `O'`. -/
theorem link_sep {e : M → EuclideanSpace ℝ (Fin (m + 1 + 1))} (he : Continuous e)
    {W : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))} (hW : IsOpen W) (hKW : Set.range e ⊆ W)
    {ρ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → M} (hρ : ContinuousOn ρ W) (hρe : ∀ p, ρ (e p) = p)
    {o : Ch M}
    (huniq : ∀ c, Cyc (m + 1) (Set.univ : Set M) ∅ c → ¬ Bdy (m + 1) (Set.univ : Set M) ∅ c →
      Bdy (m + 1) (Set.univ : Set M) ∅ (c + o))
    {O O' : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))} (hO : IsOpen O) (hO' : IsOpen O')
    (hdisj : Disjoint O O') (hOO : O ∪ O' = (Set.range e)ᶜ) {R : ℝ}
    (hOR : O ⊆ Metric.closedBall 0 R) {x1 x2 : EuclideanSpace ℝ (Fin (m + 1 + 1))} (h1 : x1 ∈ O)
    (h2 : x2 ∈ O') :
    ¬ Bdy (m + 1) ({x1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o) ∧
      Bdy (m + 1) ({x2}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o) := by
  have hx1K : x1 ∉ Set.range e := fun h => by
    have h3 : x1 ∈ (Set.range e)ᶜ := by
      rw [← hOO]
      exact Or.inl h1
    exact h3 h
  have hx2K : x2 ∉ Set.range e := fun h => by
    have h3 : x2 ∈ (Set.range e)ᶜ := by
      rw [← hOO]
      exact Or.inr h2
    exact h3 h
  obtain ⟨Wp, hWpo, hKWp, hWpW, hx1W, hx2W, hstay⟩ := tube he hW hρ hKW hρe hx1K hx2K
  -- the compact set `P = O - Wp`
  have hPcl : IsClosed (O'ᶜ ∩ Wpᶜ) := hO'.isClosed_compl.inter hWpo.isClosed_compl
  have hPO : O'ᶜ ∩ Wpᶜ ⊆ O := by
    rintro y ⟨hyO', hyW⟩
    have h3 : y ∈ O ∪ O' := by
      rw [hOO]
      exact fun hyK => hyW (hKWp hyK)
    exact h3.resolve_right hyO'
  have hx1P : x1 ∈ O'ᶜ ∩ Wpᶜ := ⟨Set.disjoint_left.mp hdisj h1, hx1W⟩
  have hx2O : x2 ∉ O := Set.disjoint_right.mp hdisj h2
  obtain ⟨mm, hmm, hmn⟩ := exists_local_class (n := m + 1) (convex_closedBall
    (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) R) Metric.isBounded_closedBall ⟨x1, hOR h1⟩
  have hmmP : Cyc (m + 1 + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1))))
      (O'ᶜ ∩ Wpᶜ)ᶜ mm := hmm.mono subset_rfl (Set.compl_subset_compl.mpr (hPO.trans hOR))
  obtain ⟨c', hc', hmc⟩ := exc_surj_univ (hO.union hWpo) hPcl
    (hPO.trans Set.subset_union_left) hmmP
  have hsub : (O ∪ Wp) ∩ (O'ᶜ ∩ Wpᶜ)ᶜ ⊆ Wp := by
    rintro y ⟨hy, hyP⟩
    by_contra hyW
    rcases hy with hyO | hyW'
    · exact hyP ⟨Set.disjoint_left.mp hdisj hyO, hyW⟩
    · exact hyW hyW'
  have hc'W : Cyc (m + 1 + 1) (O ∪ Wp) Wp c' := hc'.mono subset_rfl hsub
  have hβ : Cyc (m + 1) Wp ∅ (bd (m + 1 + 1) c') := hc'W.boundary ∅
  have hT2 : Triv (m + 1 + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ :=
    triv_convex convex_univ (Set.mem_univ 0) (Nat.succ_pos (m + 1))
  -- the boundary class links `x1`
  have hnb1 : ¬ Bdy (m + 1) ({x1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅
      (bd (m + 1 + 1) c') := by
    intro hb
    have hcx : Cyc (m + 1 + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) {x1}ᶜ c' :=
      hc'W.mono (Set.subset_univ _) (Set.subset_compl_singleton_iff.mpr hx1W)
    have h3 := conn_mpr (Set.subset_univ _) hT2 hcx hb
    have h4 : Bdy (m + 1 + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) {x1}ᶜ
        (mm + c') :=
      hmc.mono subset_rfl (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx1P))
    exact hmn x1 (hOR h1) (Bdy.of_add h4 h3)
  -- and does not link `x2`
  have hb2 : Bdy (m + 1) ({x2}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅
      (bd (m + 1 + 1) c') := by
    exact bdy_bd ∅ (sup_mono (T_mono _ (Set.subset_compl_singleton_iff.mpr
      fun h => h.elim hx2O hx2W)) hc'W.1)
  -- the straight-line homotopy from the inclusion of `Wp` to `e ∘ ρ`
  have hcomp : ContinuousOn (fun y => e (ρ y)) Wp := he.comp_continuousOn (hρ.mono hWpW)
  have hH : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (m + 1 + 1)) × unitInterval =>
      p.1 + (p.2 : ℝ) • (e (ρ p.1) - p.1)) (Wp ×ˢ Set.univ) := by
    have hc1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (m + 1 + 1)) × unitInterval =>
        e (ρ p.1)) (Wp ×ˢ Set.univ) :=
      hcomp.comp continuous_fst.continuousOn fun p hp => hp.1
    exact continuous_fst.continuousOn.add
      ((continuous_subtype_val.comp continuous_snd).continuousOn.smul
        (hc1.sub continuous_fst.continuousOn))
  have hhom : Bdy (m + 1) (({x1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∩ {x2}ᶜ) ∅
      (push (fun y => y + ((0 : unitInterval) : ℝ) • (e (ρ y) - y)) (bd (m + 1 + 1) c') +
        push (fun y => y + ((1 : unitInterval) : ℝ) • (e (ρ y) - y)) (bd (m + 1 + 1) c')) :=
    homotopy_bdy (Hm := fun y t => y + (t : ℝ) • (e (ρ y) - y)) (A := Wp) (B := ∅)
      (A' := ({x1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∩ {x2}ᶜ) (B' := ∅) hH
      (fun y hy t => And.intro (hstay y hy t).1 (hstay y hy t).2)
      (fun _ hx => absurd hx (Set.notMem_empty _)) (Set.empty_subset _) hβ
  have h0 : (fun y : EuclideanSpace ℝ (Fin (m + 1 + 1)) =>
      y + ((0 : unitInterval) : ℝ) • (e (ρ y) - y)) = fun y => y := by
    funext y
    rw [Set.Icc.coe_zero, zero_smul, add_zero]
  have h1' : (fun y : EuclideanSpace ℝ (Fin (m + 1 + 1)) =>
      y + ((1 : unitInterval) : ℝ) • (e (ρ y) - y)) = e ∘ ρ := by
    funext y
    rw [Set.Icc.coe_one, one_smul, add_sub_cancel]
    rfl
  rw [h0, h1', push_id, ← push_push] at hhom
  have hγ : Cyc (m + 1) (Set.univ : Set M) ∅ (push ρ (bd (m + 1 + 1) c')) :=
    Cyc.map (hρ.mono hWpW) (Set.mapsTo_univ _ _) (fun _ hx => absurd hx (Set.notMem_empty _))
      (Set.empty_subset _) hβ
  have hmaps : Set.MapsTo e (Set.univ : Set M)
      (({x1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∩ {x2}ᶜ) := fun p _ =>
    ⟨fun hp => hx1K ⟨p, Set.mem_singleton_iff.mp hp⟩,
      fun hp => hx2K ⟨p, Set.mem_singleton_iff.mp hp⟩⟩
  by_cases hγb : Bdy (m + 1) (Set.univ : Set M) ∅ (push ρ (bd (m + 1 + 1) c'))
  · exfalso
    have h5 := Bdy.map (B' := (∅ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1))))) he.continuousOn hmaps
      (fun _ hx => absurd hx (Set.notMem_empty _))
      (Set.empty_subset _) hγb
    exact hnb1 ((Bdy.of_add hhom h5).mono Set.inter_subset_left subset_rfl)
  · have h5 := Bdy.map (B' := (∅ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1))))) he.continuousOn hmaps
      (fun _ hx => absurd hx (Set.notMem_empty _))
      (Set.empty_subset _) (huniq _ hγ hγb)
    rw [map_add] at h5
    have e3 : bd (m + 1 + 1) c' + push e o =
        (bd (m + 1 + 1) c' + push e (push ρ (bd (m + 1 + 1) c'))) +
          (push e (push ρ (bd (m + 1 + 1) c')) + push e o) :=
      eq_of_dbl (p := push e (push ρ (bd (m + 1 + 1) c'))) (n := 0) (by abel)
    have h7 : Bdy (m + 1) (({x1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∩ {x2}ᶜ) ∅
        (bd (m + 1 + 1) c' + push e o) := by
      rw [e3]
      exact hhom.add h5
    constructor
    · intro hb
      exact hnb1 (Bdy.of_add (h7.mono Set.inter_subset_left subset_rfl) hb)
    · have h8 := h7.mono Set.inter_subset_right subset_rfl
      rw [add_comm (bd (m + 1 + 1) c')] at h8
      exact Bdy.of_add h8 hb2

/-- Separation without the boundedness assumption: uses that the far region is connected. -/
theorem link_sep' {e : M → EuclideanSpace ℝ (Fin (m + 1 + 1))} (he : Continuous e)
    (hK : IsCompact (Set.range e)) {W : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))} (hW : IsOpen W)
    (hKW : Set.range e ⊆ W) {ρ : EuclideanSpace ℝ (Fin (m + 1 + 1)) → M} (hρ : ContinuousOn ρ W)
    (hρe : ∀ p, ρ (e p) = p) {o : Ch M}
    (huniq : ∀ c, Cyc (m + 1) (Set.univ : Set M) ∅ c → ¬ Bdy (m + 1) (Set.univ : Set M) ∅ c →
      Bdy (m + 1) (Set.univ : Set M) ∅ (c + o))
    {O O' : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))} (hO : IsOpen O) (hO' : IsOpen O')
    (hdisj : Disjoint O O') (hOO : O ∪ O' = (Set.range e)ᶜ)
    {x1 x2 : EuclideanSpace ℝ (Fin (m + 1 + 1))} (h1 : x1 ∈ O) (h2 : x2 ∈ O') :
    ¬ (Bdy (m + 1) ({x1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o) ↔
      Bdy (m + 1) ({x2}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o)) := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1 + 1)))
  have hKR : Set.range e ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) (max R0 0) :=
    fun y hy => Metric.closedBall_subset_closedBall (le_max_left R0 0)
      (Metric.ball_subset_closedBall (hR0 hy))
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    omega
  have hfar := far_preconnected hrank (le_max_right R0 0)
  have hfarsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) (max R0 0))ᶜ ⊆
      O ∪ O' := by
    rw [hOO]
    exact Set.compl_subset_compl.mpr hKR
  rcases hfar.subset_or_subset hO hO' hdisj hfarsub with hf | hf
  · have hOR : O' ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) (max R0 0) := by
      intro y hy
      by_contra hyB
      exact Set.disjoint_right.mp hdisj hy (hf hyB)
    have h3 := link_sep he hW hKW hρ hρe huniq hO' hO hdisj.symm
      (by rw [Set.union_comm]; exact hOO) hOR h2 h1
    exact fun hiff => h3.1 (hiff.mp h3.2)
  · have hOR : O ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) (max R0 0) := by
      intro y hy
      by_contra hyB
      exact Set.disjoint_left.mp hdisj hy (hf hyB)
    have h3 := link_sep he hW hKW hρ hρe huniq hO hO' hdisj hOO hOR h1 h2
    exact fun hiff => h3.1 (hiff.mpr h3.2)

end Link

end OMA.JB


/-!
L10_Main: the Jordan-Brouwer separation theorem for a compact connected topological `n`-manifold
embedded in `ℝ^{n+1}`: the complement has exactly two connected components.
* counting components with a locally constant two-valued invariant;
* `n = 0`: a point in the line;
* `n ≥ 1`: the invariant is the linking predicate of L9, with the fundamental class of L7 and the
  neighbourhood retraction of L8.
-/

namespace OMA.JB

section Count

variable {X : Type} [TopologicalSpace X]

/-- A locally constant predicate is constant on connected components. -/
lemma const_on_component (lam : X → Prop)
    (hloc : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ w ∈ U, (lam w ↔ lam x)) {x y : X}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) : (lam x ↔ lam y) := by
  have hclopen : IsClopen {w : X | lam w ↔ lam y} := by
    refine ⟨⟨isOpen_iff_forall_mem_open.mpr fun w hw => ?_⟩,
      isOpen_iff_forall_mem_open.mpr fun w hw => ?_⟩
    · obtain ⟨U, hUo, hwU, hU⟩ := hloc w
      exact ⟨U, fun v hv hvy => hw ((hU v hv).symm.trans hvy), hUo, hwU⟩
    · obtain ⟨U, hUo, hwU, hU⟩ := hloc w
      exact ⟨U, fun v hv => (hU v hv).trans hw, hUo, hwU⟩
  have hx : x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.mp h
  have hy : y ∈ {w : X | lam w ↔ lam y} := Iff.rfl
  exact hclopen.connectedComponent_subset hy hx

/-- If a predicate separates connected components, there are at most two of them. -/
lemma card_components_le (lam : X → Prop)
    (h1 : ∀ x y, (lam x ↔ lam y) → ConnectedComponents.mk x = ConnectedComponents.mk y) :
    Finite (ConnectedComponents X) ∧ Nat.card (ConnectedComponents X) ≤ 2 := by
  have hs := ConnectedComponents.surjective_coe (α := X)
  have hinj : Function.Injective
      (fun c : ConnectedComponents X => lam (Function.surjInv hs c)) := by
    intro c c' hcc
    have hcc' : lam (Function.surjInv hs c) = lam (Function.surjInv hs c') := hcc
    have h2 := h1 _ _ (Eq.to_iff hcc')
    rw [Function.surjInv_eq hs, Function.surjInv_eq hs] at h2
    exact h2
  have hfin : Finite (ConnectedComponents X) := Finite.of_injective _ hinj
  refine ⟨hfin, ?_⟩
  have h3 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card (α := Prop), Fintype.card_prop] at h3
  exact h3

/-- At most two components and two points in different components: exactly two components. -/
lemma card_components_two
    (hle : Finite (ConnectedComponents X) ∧ Nat.card (ConnectedComponents X) ≤ 2)
    (hne : ∃ x y : X, ConnectedComponents.mk x ≠ ConnectedComponents.mk y) :
    Nat.card (ConnectedComponents X) = 2 := by
  obtain ⟨hfin, hle'⟩ := hle
  obtain ⟨x, y, hxy⟩ := hne
  have hnt : Nontrivial (ConnectedComponents X) := ⟨⟨_, _, hxy⟩⟩
  have hgt : 1 < Nat.card (ConnectedComponents X) := Finite.one_lt_card_iff_nontrivial.mpr hnt
  omega

/-- Two points of an open subset of a locally connected space in different components of the
subset are separated by a decomposition of the subset into two disjoint open sets. -/
lemma sep_of_ne {E : Type} [TopologicalSpace E] [LocallyConnectedSpace E] {S : Set E}
    (hS : IsOpen S) {x y : ↥S} (h : ConnectedComponents.mk x ≠ ConnectedComponents.mk y) :
    ∃ O O' : Set E, IsOpen O ∧ IsOpen O' ∧ Disjoint O O' ∧ O ∪ O' = S ∧ x.1 ∈ O ∧ y.1 ∈ O' := by
  have hlc : LocallyConnectedSpace ↥S := hS.locallyConnectedSpace
  refine ⟨Subtype.val '' connectedComponent x, Subtype.val '' (connectedComponent x)ᶜ,
    hS.isOpenMap_subtype_val _ isOpen_connectedComponent,
    hS.isOpenMap_subtype_val _ isClosed_connectedComponent.isOpen_compl, ?_, ?_,
    ⟨x, mem_connectedComponent, rfl⟩, ⟨y, ?_, rfl⟩⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have hba' : b = a := Subtype.val_injective hba
    exact hb (hba' ▸ ha)
  · ext w
    constructor
    · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩)
      · exact a.2
      · exact a.2
    · intro hw
      by_cases hc : (⟨w, hw⟩ : ↥S) ∈ connectedComponent x
      · exact Or.inl ⟨⟨w, hw⟩, hc, rfl⟩
      · exact Or.inr ⟨⟨w, hw⟩, hc, rfl⟩
  · intro hy
    exact h (ConnectedComponents.coe_eq_coe'.mpr hy).symm

end Count

section Zero

/-- The line minus a point has exactly two components. -/
theorem line_minus_point (a : EuclideanSpace ℝ (Fin (0 + 1))) :
    (Finite (ConnectedComponents ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1)))))) ∧
      Nat.card (ConnectedComponents ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1))))))
        ≤ 2) ∧
    ∃ x y : ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1))))),
      ConnectedComponents.mk x ≠ ConnectedComponents.mk y := by
  have hi : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.ext (by
    have h := i.2
    rw [Fin.val_zero]
    omega)
  have hne : ∀ w : EuclideanSpace ℝ (Fin (0 + 1)), w ≠ a → w 0 ≠ a 0 := by
    intro w hw h
    exact hw (PiLp.ext fun i => by rw [hi i]; exact h)
  have hne' : ∀ w : ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1))))), w.1 0 ≠ a 0 :=
    fun w => hne w.1 fun hw => w.2.2 (Set.mem_singleton_iff.mpr hw)
  have hlin : IsLinearMap ℝ (fun w : EuclideanSpace ℝ (Fin (0 + 1)) => w 0) :=
    ⟨fun x y => by
      show (x + y) 0 = x 0 + y 0
      rw [PiLp.add_apply], fun c x => by
      show (c • x) 0 = c • x 0
      rw [PiLp.smul_apply]⟩
  have hcont : Continuous
      (fun w : ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1))))) => w.1 0) :=
    (EuclideanSpace.proj (0 : Fin (0 + 1))).continuous.comp continuous_subtype_val
  have hsame : ∀ P : Set (EuclideanSpace ℝ (Fin (0 + 1))), Convex ℝ P → a ∉ P →
      ∀ x y : ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1))))), x.1 ∈ P → y.1 ∈ P →
        ConnectedComponents.mk x = ConnectedComponents.mk y := by
    intro P hP haP x y hx hy
    have himg : Subtype.val '' (Subtype.val ⁻¹' P :
        Set ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1)))))) = P := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv
      · intro hw
        have hwa : w ∉ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := fun hwa => haP (by
          rw [← Set.mem_singleton_iff.mp hwa]
          exact hw)
        exact ⟨⟨w, Set.mem_univ w, hwa⟩, hw, rfl⟩
    have hpre : IsPreconnected (Subtype.val ⁻¹' P :
        Set ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1)))))) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
      rw [himg]
      exact hP.isPreconnected
    exact ConnectedComponents.coe_eq_coe'.mpr (hpre.subset_connectedComponent hy hx)
  have h1 : ∀ x y : ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1))))),
      (x.1 0 < a 0 ↔ y.1 0 < a 0) → ConnectedComponents.mk x = ConnectedComponents.mk y := by
    intro x y hxy
    by_cases hx : x.1 0 < a 0
    · exact hsame {w | w 0 < a 0} (convex_halfSpace_lt hlin (a 0)) (fun h : a 0 < a 0 => lt_irrefl _ h) x y hx
        (hxy.mp hx)
    · have hy : ¬ y.1 0 < a 0 := fun h => hx (hxy.mpr h)
      exact hsame {w | a 0 < w 0} (convex_halfSpace_gt hlin (a 0)) (fun h : a 0 < a 0 => lt_irrefl _ h) x y
        (lt_of_le_of_ne (not_lt.mp hx) (hne' x).symm) (lt_of_le_of_ne (not_lt.mp hy) (hne' y).symm)
  have hloc : ∀ x : ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1))))),
      ∃ U : Set ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1))))), IsOpen U ∧ x ∈ U ∧
        ∀ w ∈ U, (w.1 0 < a 0 ↔ x.1 0 < a 0) := by
    intro x
    by_cases hx : x.1 0 < a 0
    · exact ⟨{w | w.1 0 < a 0}, isOpen_lt hcont continuous_const, hx,
        fun w hw => ⟨fun _ => hx, fun _ => hw⟩⟩
    · have hx' : a 0 < x.1 0 := lt_of_le_of_ne (not_lt.mp hx) (hne' x).symm
      exact ⟨{w | a 0 < w.1 0}, isOpen_lt continuous_const hcont, hx',
        fun w hw => ⟨fun h => absurd h (not_lt.mpr (le_of_lt hw)), fun h => absurd h hx⟩⟩
  have hs : (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) 0 = 1 := by
    first | (rw [PiLp.single_apply, if_pos rfl]) | simp
  have hx0 : (a - EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) 0 = a 0 - 1 := by
    rw [PiLp.sub_apply, hs]
  have hy0 : (a + EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) 0 = a 0 + 1 := by
    rw [PiLp.add_apply, hs]
  have hxa : a - EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ) ∈
      Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    refine ⟨Set.mem_univ _, fun h => ?_⟩
    have h3 := hx0
    rw [Set.mem_singleton_iff.mp h] at h3
    linarith
  have hya : a + EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ) ∈
      Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    refine ⟨Set.mem_univ _, fun h => ?_⟩
    have h3 := hy0
    rw [Set.mem_singleton_iff.mp h] at h3
    linarith
  refine ⟨card_components_le
    (fun x : ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1))))) => x.1 0 < a 0) h1,
    ⟨_, hxa⟩, ⟨_, hya⟩, fun hmk => ?_⟩
  have h4 := (const_on_component
    (fun x : ↥(Set.univ \ ({a} : Set (EuclideanSpace ℝ (Fin (0 + 1))))) => x.1 0 < a 0) hloc
    hmk).mp (by
      show (a - EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) 0 < a 0
      rw [hx0]
      linarith)
  have h5 : (a + EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) 0 < a 0 := h4
  rw [hy0] at h5
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]

/-- A connected Hausdorff `0`-manifold is a point. -/
lemma eq_of_dim_zero [T2Space M] [ConnectedSpace M] (x y : M) : y = x := by
  have h1 : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
    ext w
    constructor
    · intro hw
      exact Set.mem_singleton_iff.mpr ((chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hw
        (mem_chart_source (EuclideanSpace ℝ (Fin 0)) x) (PiLp.ext fun i => i.elim0))
    · intro hw
      rw [Set.mem_singleton_iff.mp hw]
      exact mem_chart_source (EuclideanSpace ℝ (Fin 0)) x
  have hopen : IsOpen ({x} : Set M) := by
    rw [← h1]
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source
  have hcl : IsClopen ({x} : Set M) := ⟨isClosed_singleton, hopen⟩
  have h2 := hcl.eq_univ (Set.singleton_nonempty x)
  have h3 : y ∈ ({x} : Set M) := by
    rw [h2]
    exact Set.mem_univ y
  exact Set.mem_singleton_iff.mp h3

/-- Jordan-Brouwer in dimension `0`. -/
theorem jb_zero [ConnectedSpace M] {e : M → EuclideanSpace ℝ (Fin (0 + 1))}
    (he : Topology.IsEmbedding e) :
    (Finite (ConnectedComponents ↥(Set.univ \ Set.range e)) ∧
      Nat.card (ConnectedComponents ↥(Set.univ \ Set.range e)) ≤ 2) ∧
    ∃ x y : ↥(Set.univ \ Set.range e),
      ConnectedComponents.mk x ≠ ConnectedComponents.mk y := by
  have ht2 : T2Space M := he.t2Space
  obtain ⟨p0⟩ := (inferInstance : Nonempty M)
  have hrange : Set.range e = {e p0} := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      rw [eq_of_dim_zero p0 p]
      exact Set.mem_singleton _
    · intro h
      exact ⟨p0, (Set.mem_singleton_iff.mp h).symm⟩
  rw [hrange]
  exact line_minus_point (e p0)

end Zero

section Pos

variable {m : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]

/-- Jordan-Brouwer in dimension `n = m + 1 ≥ 1`. -/
theorem jb_pos [CompactSpace M] [ConnectedSpace M] {e : M → EuclideanSpace ℝ (Fin (m + 1 + 1))}
    (he : Topology.IsEmbedding e) :
    (Finite (ConnectedComponents ↥(Set.univ \ Set.range e)) ∧
      Nat.card (ConnectedComponents ↥(Set.univ \ Set.range e)) ≤ 2) ∧
    ∃ x y : ↥(Set.univ \ Set.range e),
      ConnectedComponents.mk x ≠ ConnectedComponents.mk y := by
  have ht2 : T2Space M := he.t2Space
  have hcont : Continuous e := he.continuous
  have hK : IsCompact (Set.range e) := isCompact_range hcont
  have hS : IsOpen (Set.univ \ Set.range e) := isOpen_univ.sdiff hK.isClosed
  have hSeq : Set.univ \ Set.range e = (Set.range e)ᶜ := (Set.compl_eq_univ_diff _).symm
  obtain ⟨p0⟩ := (inferInstance : Nonempty M)
  obtain ⟨o, ho, hno⟩ := top_class_exists (m := m) (M := M)
  have huniq : ∀ c, Cyc (m + 1) (Set.univ : Set M) ∅ c → ¬ Bdy (m + 1) (Set.univ : Set M) ∅ c →
      Bdy (m + 1) (Set.univ : Set M) ∅ (c + o) := fun c hc hnc => top_class_uniq hc ho hnc hno
  obtain ⟨W, ρ, hW, hKW, hρ, hρe⟩ := exists_retraction (n := m + 1) hcont he.injective
  have hzK : push e o ∈ Sup (T (m + 1) (Set.range e)) :=
    push_mem_T hcont.continuousOn (fun x _ => Set.mem_range_self x) ho.1
  have hz0 : Cyc (m + 1) (Set.range e) ∅ (push e o) :=
    Cyc.map hcont.continuousOn (fun x _ => Set.mem_range_self x)
      (fun _ hx => absurd hx (Set.notMem_empty _)) (Set.empty_subset _) ho
  have hloc : ∀ x : ↥(Set.univ \ Set.range e), ∃ U : Set ↥(Set.univ \ Set.range e),
      IsOpen U ∧ x ∈ U ∧ ∀ w ∈ U,
        (Bdy (m + 1) ({w.1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o) ↔
          Bdy (m + 1) ({x.1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o)) := by
    intro x
    obtain ⟨ε, hε, _, hiff⟩ := link_loc hK.isClosed hzK (x := x.1) x.2.2
    exact ⟨Subtype.val ⁻¹' Metric.ball x.1 ε, Metric.isOpen_ball.preimage continuous_subtype_val,
      Metric.mem_ball_self hε, fun w hw => hiff w.1 hw⟩
  have h1 : ∀ x y : ↥(Set.univ \ Set.range e),
      (Bdy (m + 1) ({x.1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o) ↔
        Bdy (m + 1) ({y.1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o)) →
      ConnectedComponents.mk x = ConnectedComponents.mk y := by
    intro x y hxy
    by_contra hne
    obtain ⟨O, O', hO, hO', hdisj, hOO, hxO, hyO'⟩ := sep_of_ne hS hne
    exact link_sep' hcont hK hW hKW hρ hρe huniq hO hO' hdisj (hOO.trans hSeq) hxO hyO' hxy
  -- a far point, where the class bounds
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1)))
  have hx1n : R < ‖EuclideanSpace.single (0 : Fin (m + 1 + 1)) (|R| + 1 : ℝ)‖ := by
    rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self R]
  have hx1K : EuclideanSpace.single (0 : Fin (m + 1 + 1)) (|R| + 1 : ℝ) ∉ Set.range e := by
    intro h
    have h3 := hR h
    rw [Metric.mem_closedBall, dist_zero_right] at h3
    linarith
  have hb1 := link_far hR ⟨e p0, Set.mem_range_self p0⟩ (Nat.succ_pos m) hz0 hx1n
  -- a point where it does not bound
  obtain ⟨x2, hx2K, hx2⟩ : ∃ x2, x2 ∉ Set.range e ∧
      ¬ Bdy (m + 1) ({x2}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o) := by
    by_contra hcon
    refine hno (link_all hcont hK hW hKW hρ hρe ho fun x hx => ?_)
    by_contra hx'
    exact hcon ⟨x, hx, hx'⟩
  refine ⟨card_components_le (fun x : ↥(Set.univ \ Set.range e) =>
    Bdy (m + 1) ({x.1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o)) h1,
    ⟨_, Set.mem_univ _, hx1K⟩, ⟨x2, Set.mem_univ _, hx2K⟩, fun hmk => ?_⟩
  exact hx2 ((const_on_component (fun x : ↥(Set.univ \ Set.range e) =>
    Bdy (m + 1) ({x.1}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1 + 1)))) ∅ (push e o)) hloc hmk).mp hb1)

end Pos

/-- Jordan-Brouwer separation, both halves, in every dimension. -/
theorem jb_all : ∀ (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] [ConnectedSpace M]
    {e : M → EuclideanSpace ℝ (Fin (n + 1))}, Topology.IsEmbedding e →
    (Finite (ConnectedComponents ↥(Set.univ \ Set.range e)) ∧
      Nat.card (ConnectedComponents ↥(Set.univ \ Set.range e)) ≤ 2) ∧
    ∃ x y : ↥(Set.univ \ Set.range e),
      ConnectedComponents.mk x ≠ ConnectedComponents.mk y := by
  intro n
  cases n with
  | zero =>
    intro M _ _ _ _ e he
    exact jb_zero he
  | succ m =>
    intro M _ _ _ _ e he
    exact jb_pos he

/-- Jordan-Brouwer separation: exactly two components. -/
theorem jb_card (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] [ConnectedSpace M]
    {e : M → EuclideanSpace ℝ (Fin (n + 1))} (he : Topology.IsEmbedding e) :
    Nat.card (ConnectedComponents ↥(Set.univ \ Set.range e)) = 2 :=
  card_components_two (jb_all n he).1 (jb_all n he).2

end OMA.JB


theorem OMA.solution : OMA.R_mo_219080_R1.H1 := by
  intro n M _ _ _ _ _ D
  exact (OMA.JB.jb_all n D.isEmbeddingE).1
