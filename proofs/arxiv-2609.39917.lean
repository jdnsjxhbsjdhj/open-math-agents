import OMAStatements.S_arxiv_2609_39917

-- Problem: Log-concavity and Approximate Counting for Totally Unimodular Polytopes
-- Source: Leake and Mohammadi Yekta, arXiv:2609.39917, Question 1.6.
-- Credit: @ywb10150011
/-
The common variables z₀,z₁,z₂ have sum one. In each of 28 blocks the
three coordinates wⱼ have prescribed sum h, with wⱼ+tⱼ+zⱼ=Cⱼ.
The central right hand side h=1,C=(1,1,1) has 3 * 2^28 solutions.
The average of (0,100), (2,121), (1,112) is the centre (triples abbreviated).
Fixing the common choice respectively at 0,1,2 gives at least 1,3^28,3^28
solutions. The strict inequality comes from 27 * 8^28 < 9^28.
-/

noncomputable section
namespace ThreeChoices
open Matrix Finset Function
open scoped Classical ENNReal

section Criterion

variable {I J K : Type} [Fintype J] [Fintype K] [DecidableEq K]

def rational (A : Matrix I J ℤ) : Matrix I J ℚ := A.map fun x => (x : ℚ)

def Lift (A : Matrix I J ℤ) : Prop :=
  ∀ (x : J → ℚ) (b : I → ℤ), rational A *ᵥ x = (fun i => (b i : ℚ)) →
    ∃ y : J → ℤ, A *ᵥ y = b ∧ ∀ j, x j = 0 → y j = 0

omit [DecidableEq K] in
theorem restrict_mul {R : Type} [CommRing R] (A : Matrix I J R)
    (r : K → I) (c : K ↪ J) (x : J → R) (hx : ∀ j ∉ Set.range c, x j = 0) (i : K) :
    (A.submatrix r c *ᵥ (x ∘ c)) i = (A *ᵥ x) (r i) := by
  apply Fintype.sum_of_injective c c.injective
  · intro j hj
    simp [hx j hj]
  · intro j
    rfl

theorem maximal_minor {A : Matrix I J ℤ} (hA : Lift A) (r : K ≃ I) (c : K ↪ J) :
    (A.submatrix r c).det ∈ ({-1, 0, 1} : Set ℤ) := by
  let S := A.submatrix r c
  by_cases h : S.det = 0
  · change S.det ∈ _
    simp [h]
  have hr : IsUnit (rational S) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change ((Int.castRingHom ℚ).mapMatrix S).det ≠ 0
    rw [← RingHom.map_det]
    simpa using h
  have hs : Surjective S.mulVec := by
    intro b
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hr (fun i => (b i : ℚ))
    let z := extend c x (0 : J → ℚ)
    have hz (j) (hj : j ∉ Set.range c) : z j = 0 := extend_apply' x _ _ hj
    have hz' : z ∘ c = x := funext fun i => c.injective.extend_apply x _ i
    have he : rational A *ᵥ z = (fun i => (b (r.symm i) : ℚ)) := by
      ext i
      obtain ⟨k,rfl⟩ := r.surjective i
      rw [← restrict_mul _ r c z hz k,hz',r.symm_apply_apply]
      exact congrFun hx k
    obtain ⟨y,hy,hz0⟩ := hA z (b ∘ r.symm) he
    refine ⟨y ∘ c,funext fun i => ?_⟩
    rw [restrict_mul A r c y (fun j hj => hz0 j (hz j hj)),hy]
    simp
  have hu := (S.isUnit_iff_isUnit_det.mp (mulVec_surjective_iff_isUnit.mp hs))
  change S.det ∈ _
  rcases Int.isUnit_iff.mp hu with he|he <;> simp [he]

theorem rows [Fintype I] {A : Matrix I J ℤ}
    (h : Surjective (rational A).mulVec) : (rational A).rank = Fintype.card I := by
  change Module.finrank ℚ (LinearMap.range (rational A).mulVecLin) = _
  rw [LinearMap.range_eq_top.mpr h, finrank_top]
  simp

end Criterion

abbrev D := Fin 3

section Rounding

theorem round_sum (z : D → ℚ) (h : ℤ) (hz : ∑ i, z i = (h : ℚ)) :
    ∃ Z : D → ℤ, ∑ i, Z i = h ∧ ∀ i k, z i = (k : ℤ) → Z i = k := by
  have init (i : D) : ∃ m : ℤ, ∀ k : ℤ, z i = k → m = k := by
    by_cases hi : ∃ k : ℤ, z i = k
    · obtain ⟨k,hk⟩ := hi
      exact ⟨k,fun l hl => by exact_mod_cast hk.symm.trans hl⟩
    exact ⟨0, fun l hl => (hi ⟨l,hl⟩).elim⟩
  choose W hW using init
  by_cases hp : ∀ i, ∃ k : ℤ, z i = k
  · refine ⟨W, ?_, hW⟩
    have he (i) : (W i : ℚ) = z i := by
      obtain ⟨k,hk⟩ := hp i
      rw [hW i k hk,hk]
    have hu : (∑ i, (W i : ℚ)) = h := by simp only [he,hz]
    exact_mod_cast hu
  push Not at hp
  obtain ⟨i,hi⟩ := hp
  refine ⟨fun j => W j + if j = i then h-∑ k, W k else 0, ?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    simp
  · intro j k hk
    have he : j ≠ i := by intro h';subst j;exact hi k hk
    simp [he,hW j k hk]

def Preserves (z : D → ℚ) (Z : D → ℤ) : Prop :=
  ∀ (s : Finset D) (k : ℤ), ∑ i ∈ s, z i = k → ∑ i ∈ s, Z i = k

-- Every proper nonempty subset of a three-element set is a singleton
-- or the complement of a singleton.
theorem round_shared (z : D → ℚ) (h : ℤ) (hz : ∑ i, z i = (h : ℚ)) :
    ∃ Z : D → ℤ, ∑ i, Z i = h ∧ Preserves z Z := by
  obtain ⟨Z,hZ,hi⟩ := round_sum z h hz
  have small (s : Finset D) (hs : #s ≤ 1) (k : ℤ) (he : ∑ i ∈ s, z i = k) :
      ∑ i ∈ s, Z i = k := by
    rcases lt_or_eq_of_le hs with ha|ha
    · have : s = ∅ := card_eq_zero.mp (by omega)
      subst s
      simp only [sum_empty] at he ⊢
      exact_mod_cast he
    obtain ⟨j,rfl⟩ := card_eq_one.mp ha
    simp only [sum_singleton] at he ⊢
    exact hi _ _ he
  refine ⟨Z,hZ,?_⟩
  intro s k he
  by_cases hs : #s ≤ 1
  · exact small s hs k he
  have hc : #sᶜ ≤ 1 := by
    rw [card_compl]
    have : Fintype.card D = 3 := Fintype.card_fin _
    omega
  have ea := sum_add_sum_compl s z
  have eb := sum_add_sum_compl s Z
  rw [hz,he] at ea
  have hm := small _ hc (h-k) (by push_cast;linarith)
  rw [hm,hZ] at eb
  omega

theorem round_block {z : D → ℚ} {Z : D → ℤ} (hZ : Preserves z Z)
    (w t : D → ℚ) (h : ℤ) (C : D → ℤ)
    (hw : ∑ j, w j = (h : ℚ)) (hc : ∀ j, w j + t j + z j = C j) :
    ∃ W : D → ℤ, ∑ j, W j = h ∧ (∀ j, w j = 0 → W j = 0) ∧
        ∀ j, t j = 0 → W j + Z j = C j := by
  let s := univ.filter fun j => t j = 0
  let V := fun j => if t j = 0 then C j - Z j else 0
  have hv (j) (hj : w j = 0) : V j = 0 := by
    by_cases ht : t j = 0
    · have he := hc j
      simp only [hj,ht,zero_add] at he
      have he' := hZ {j} (C j) (by simpa using he)
      simp only [sum_singleton] at he'
      simp [V,ht,he']
    simp [V,ht]
  have hv' (j) (hj : t j = 0) : V j + Z j = C j := by simp [V,hj]
  by_cases hb : ∃ j, w j ≠ 0 ∧ t j ≠ 0
  · obtain ⟨i,hi,hi'⟩ := hb
    refine ⟨fun j => V j + if j = i then h-∑ k, V k else 0,?_,?_,?_⟩
    · rw [Finset.sum_add_distrib]
      simp
    · intro j hj
      have he : j ≠ i := by intro he;subst j;exact hi hj
      simp [he,hv j hj]
    · intro j hj
      have he : j ≠ i := by intro he;subst j;exact hi' hj
      simp [he,hv' j hj]
  refine ⟨V,?_,hv,hv'⟩
  have hw' : ∑ j ∈ s, w j = h := by
    rw [← hw]
    apply sum_subset (filter_subset _ _)
    intro j hj hn
    by_contra he
    exact hb ⟨j,he,fun h' => hn (mem_filter.mpr ⟨hj,h'⟩)⟩
  have hz : ∑ j ∈ s, z j = ↑((∑ j ∈ s, C j)-h) := by
    have H : ∑ j ∈ s, (w j+z j) = ∑ j ∈ s, (C j : ℚ) := by
      apply sum_congr rfl
      intro j hj
      simpa only [(mem_filter.mp hj).2,add_zero] using hc j
    rw [sum_add_distrib,hw'] at H
    push_cast
    linarith
  have he := hZ _ _ hz
  have ht : ∑ j, V j = ∑ j ∈ s, (C j-Z j) := by
    unfold s V
    rw [sum_filter]
  rw [ht, sum_sub_distrib, he]
  omega

end Rounding

abbrev Rows (B : Type) := Unit ⊕ B ⊕ B × D
abbrev Cols (B : Type) := D ⊕ (B × D) ⊕ (B × D)

variable {B : Type}

def total : Rows B := .inl ()
def level (i : B) : Rows B := .inr (.inl i)
def bound (i : B) (j : D) : Rows B := .inr (.inr (i,j))
def shared (j : D) : Cols B := .inl j
def coord (i : B) (j : D) : Cols B := .inr (.inl (i,j))
def slack (i : B) (j : D) : Cols B := .inr (.inr (i,j))

def pack {R : Type} (z : D → R) (w t : B → D → R) : Cols B → R
  | .inl j => z j
  | .inr (.inl (i,j)) => w i j
  | .inr (.inr (i,j)) => t i j

variable (B) [DecidableEq B]

def mat (R : Type) [CommRing R] : Matrix (Rows B) (Cols B) R :=
  Matrix.of fun r => match r with
    | .inl _ => ∑ j, Pi.single (shared j) 1
    | .inr (.inl i) => ∑ j, Pi.single (coord i j) 1
    | .inr (.inr (i,j)) =>
      Pi.single (coord i j) 1 + Pi.single (slack i j) 1 + Pi.single (shared j) 1

theorem rat_mat : rational (mat B ℤ) = mat B ℚ := by
  have he (i j : Cols B) : (((Pi.single i 1 : Cols B → ℤ) j) : ℚ) = (Pi.single i 1 : Cols B → ℚ) j := by
    by_cases h : j = i <;> simp [h]
  ext (u|i|⟨i,j⟩) k <;> simp [rational,mat,Finset.sum_apply,he]

variable {B} [Fintype B]

theorem equations {R : Type} [CommRing R] {x : Cols B → R} {b : Rows B → R} :
    mat B R *ᵥ x = b ↔
      (∑ j, x (shared j)) = b total ∧ (∀ i, (∑ j, x (coord i j)) = b (level i)) ∧
      ∀ i j, x (coord i j) + x (slack i j) + x (shared j) = b (bound i j) := by
  have ht : (mat B R *ᵥ x) total = ∑ j, x (shared j) := by
    change (∑ j, Pi.single (shared j) 1 : Cols B → R) ⬝ᵥ x = _
    simp [sum_dotProduct]
  have hl (i : B) : (mat B R *ᵥ x) (level i) = ∑ j, x (coord i j) := by
    change (∑ j, Pi.single (coord i j) 1 : Cols B → R) ⬝ᵥ x = _
    simp [sum_dotProduct]
  have hb (i : B) (j : D) : (mat B R *ᵥ x) (bound i j) =
      x (coord i j) + x (slack i j) + x (shared j) := by
    change (Pi.single (coord i j) 1 + Pi.single (slack i j) 1 +
      Pi.single (shared j) 1 : Cols B → R) ⬝ᵥ x = _
    simp [add_dotProduct]
  constructor
  · intro h
    rw [h] at ht hl hb
    exact ⟨ht.symm,fun i => (hl i).symm, fun i j => (hb i j).symm⟩
  · rintro ⟨h,h',h''⟩
    ext (u|i|⟨i,j⟩)
    · cases u
      exact ht.trans h
    · exact (hl i).trans (h' i)
    · exact (hb i j).trans (h'' i j)

theorem full (B : Type) [DecidableEq B] [Fintype B] :
    Surjective (rational (mat B ℤ)).mulVec := by
  rw [rat_mat]
  intro b
  let z : D → ℚ := Pi.single 0 (b total)
  let w (i : B) : D → ℚ := Pi.single 0 (b (level i))
  let t (i : B) (j : D) := b (bound i j) - w i j - z j
  refine ⟨pack z w t, equations.mpr ⟨?_,?_,?_⟩⟩
  · change ∑ j, z j = _
    simp [z]
  · intro i
    change ∑ j, w i j = _
    simp [w]
  · intro i j
    change w i j + t i j + z j = _
    unfold t
    abel

theorem lifting (B : Type) [DecidableEq B] [Fintype B] : Lift (mat B ℤ) := by
  intro x b hx
  rw [rat_mat,equations] at hx
  obtain ⟨h,h',h''⟩ := hx
  obtain ⟨Z,hZ,hp⟩ := round_shared (fun j => x (shared j)) (b total) h
  choose W hw hw0 ht0 using fun i =>
    round_block hp (fun j => x (coord i j)) (fun j => x (slack i j))
      (b (level i)) (fun j => b (bound i j)) (h' i) (h'' i)
  let T := fun i j => b (bound i j) - (W i j + Z j)
  refine ⟨pack Z W T,equations.mpr ⟨hZ,hw,?_⟩,?_⟩
  · intro i j
    change W i j + T i j + Z j = _
    unfold T
    abel
  · rintro (j|⟨i,j⟩|⟨i,j⟩) hj
    · change Z j = 0
      have he := hp {j} 0 (by simpa [shared] using hj)
      simpa using he
    · exact hw0 i j hj
    · change T i j = 0
      simp [T, ht0 i j hj]

theorem unimodular {K : Type} [Fintype K] [DecidableEq K]
    (hk : Fintype.card K = (rational (mat B ℤ)).rank)
    (r : K ↪ Rows B) (c : K ↪ Cols B) :
    ((mat B ℤ).submatrix r c).det ∈ ({-1, 0, 1} : Set ℤ) := by
  have hr := (Fintype.bijective_iff_injective_and_card r).mpr
    ⟨r.injective,hk.trans (rows (full B))⟩
  exact maximal_minor (lifting B) (Equiv.ofBijective r hr) c

section Counts

def fiber {I J : Type} [Fintype J] (A : Matrix I J ℤ) (b : I → ℤ) :=
  {x : J → ℕ | A *ᵥ (fun j => (x j : ℤ)) = b}

def num {I J : Type} [Fintype J] (A : Matrix I J ℤ) (b : I → ℤ) : ℝ≥0∞ :=
  (fiber A b).encard.toENNReal

theorem upper {I J K : Type} [Fintype J] [Fintype K] {A : Matrix I J ℤ} {b : I → ℤ}
    (f : K → J → ℕ) (h : ∀ x ∈ fiber A b, ∃ k, f k = x) :
    num A b ≤ Fintype.card K := by
  have hs : fiber A b ⊆ f '' Set.univ := by
    intro x hx
    obtain ⟨k,hk⟩ := h x hx
    exact ⟨k,Set.mem_univ _,hk⟩
  have hm := (Set.encard_le_encard hs).trans (Set.encard_image_le _ _)
  rw [Set.encard_univ,ENat.card_eq_coe_fintype_card] at hm
  simpa only [num,ENat.toENNReal_coe] using ENat.toENNReal_mono hm

theorem lower {I J K : Type} [Fintype J] [Fintype K] {A : Matrix I J ℤ} {b : I → ℤ}
    (f : K → J → ℕ) (hi : Injective f) (h : ∀ k, f k ∈ fiber A b) :
    (Fintype.card K : ℝ≥0∞) ≤ num A b := by
  have hs : f '' Set.univ ⊆ fiber A b := by
    rintro _ ⟨k,_,rfl⟩
    exact h k
  have hm := Set.encard_le_encard hs
  rw [hi.injOn.encard_image,Set.encard_univ,ENat.card_eq_coe_fintype_card] at hm
  simpa only [num,ENat.toENNReal_coe] using ENat.toENNReal_mono hm

def rhs (h : ℕ) (C : D → ℕ) : Rows B → ℤ
  | .inl _ => 1
  | .inr (.inl _) => h
  | .inr (.inr (_,j)) => C j

theorem mem_fiber {h : ℕ} {C : D → ℕ} {x : Cols B → ℕ} :
    x ∈ fiber (mat B ℤ) (rhs h C) ↔
      (∑ j, x (shared j)) = 1 ∧ (∀ i, (∑ j, x (coord i j)) = h) ∧
      ∀ i j, x (coord i j) + x (slack i j) + x (shared j) = C j := by
  rw [fiber, Set.mem_ofPred_eq, equations]
  simp only [total,level,bound,rhs]
  norm_cast

def bit (s j : D) : ℕ := if j = s then 1 else 0

theorem bit_sum (s : D) : ∑ j, bit s j = 1 := by simp [bit]

theorem bit_inj : Injective bit := by
  intro s t h
  have he := congrFun h s
  by_contra hn
  simp [bit,hn] at he

theorem one_hot (z : D → ℕ) (h : ∑ j, z j = 1) : ∃ s, z = bit s := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < z i := by
    by_contra! hn
    have he : ∀ i, z i = 0 := fun i => Nat.eq_zero_of_le_zero (hn i)
    simp [he] at h
  have hs := add_sum_erase univ z (mem_univ i)
  rw [h] at hs
  refine ⟨i,funext fun j => ?_⟩
  by_cases hj : j = i
  · simp [bit,hj]
    omega
  have hb : z j ≤ ∑ k ∈ univ.erase i, z k :=
    single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hj,mem_univ _⟩)
  simp [bit,hj]
  omega

end Counts

def fill (C : D → ℕ) (s : D) (w : B → D → ℕ) : Cols B → ℕ :=
  pack (bit s) w (fun i j => C j - (w i j + bit s j))

theorem filled {h : ℕ} {C : D → ℕ} {s : D} {w : B → D → ℕ}
    (hh : ∀ i, ∑ j, w i j = h) (hc : ∀ i j, w i j + bit s j ≤ C j) :
    fill C s w ∈ fiber (mat B ℤ) (rhs h C) := by
  refine mem_fiber.mpr ⟨bit_sum _,hh,?_⟩
  intro i j
  change w i j + (C j - (w i j + bit s j)) + bit s j = C j
  have h1 := hc i j
  omega

omit [DecidableEq B] [Fintype B] in
theorem fill_inj (C : D → ℕ) (s : D) {W : D → D → ℕ} (hw : Injective W) :
    Injective (fun a : B → D => fill C s (fun i => W (a i))) := by
  intro a b he
  exact funext fun i => hw (funext fun j => congrFun he (coord i j))

def other (s : D) : { j : D // j ≠ s } ≃ Fin 2 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl (fun j => j = s)]
    simp [D])

def central (p : D × (B → Fin 2)) : Cols B → ℕ :=
  fill (fun _ => 1) p.1 (fun i => bit ((other p.1).symm (p.2 i)).val)

theorem center_bound (B : Type) [Fintype B] [DecidableEq B] :
    num (mat B ℤ) (rhs 1 (fun _ => 1)) ≤ 3 * 2 ^ Fintype.card B := by
  suffices num (mat B ℤ) (rhs 1 (fun _ => 1)) ≤ Fintype.card (D × (B → Fin 2)) by
    simpa [Fintype.card_fun,D] using this
  apply upper central
  intro x hx
  obtain ⟨hs,hb,hc⟩ := mem_fiber.mp hx
  obtain ⟨s,he⟩ := one_hot (fun j => x (shared j)) hs
  choose r hr using fun i => one_hot (fun j => x (coord i j)) (hb i)
  have hz (j) : x (shared j) = bit s j := congrFun he j
  have hw (i j) : x (coord i j) = bit (r i) j := congrFun (hr i) j
  have hn (i) : r i ≠ s := by
    intro htt
    have ha := hc i s
    rw [hw,hz,htt] at ha
    simp [bit] at ha
  refine ⟨(s,fun i => other s ⟨r i,hn i⟩),?_⟩
  have hr' (i) : ((other s).symm (other s ⟨r i,hn i⟩)).val = r i := by simp
  funext j
  rcases j with j|⟨i,j⟩|⟨i,j⟩
  · exact (hz _).symm
  · change bit ((other s).symm (other s ⟨r i,hn i⟩)).val j = x (coord i j)
    rw [hr',hw]
  · change 1 - (bit ((other s).symm (other s ⟨r i,hn i⟩)).val j + bit s j) = x (slack i j)
    have hh := hc i j
    rw [hw,hz] at hh
    rw [hr']
    omega

def a₀ : Rows B → ℤ := rhs 0 (bit 0)
def a₁ : Rows B → ℤ := rhs 2 (fun j => 1 + bit 1 j)
def a₂ : Rows B → ℤ := rhs 1 (fun j => 1 + bit 2 j)
def mid : Rows B → ℤ := rhs 1 (fun _ => 1)

def double (s j : D) := 1 - bit s j

theorem double_sum (s : D) : ∑ j, double s j = 2 := by
  fin_cases s <;> decide

theorem double_inj : Injective double := by
  intro s t h
  have he := congrFun h s
  by_contra hn
  simp [double,bit,hn] at he

theorem count₀ (B : Type) [Fintype B] [DecidableEq B] :
    1 ≤ num (mat B ℤ) a₀ := by
  let f : Unit → Cols B → ℕ := fun _ => fill (bit 0) 0 (fun _ _ => 0)
  have hf (k) : f k ∈ fiber (mat B ℤ) a₀ :=
    filled (by simp) (by simp)
  simpa using lower f (injective_of_subsingleton _) hf

theorem count₁ (B : Type) [Fintype B] [DecidableEq B] :
    3 ^ Fintype.card B ≤ num (mat B ℤ) a₁ := by
  let f := fun a : B → D => fill (fun j => 1 + bit 1 j) 1 (fun i => double (a i))
  have hf (a) : f a ∈ fiber (mat B ℤ) a₁ := by
    apply filled (fun i => double_sum _)
    intro i j
    exact Nat.add_le_add_right (Nat.sub_le _ _) _
  simpa [D,Fintype.card_fun] using lower f (fill_inj _ _ double_inj) hf

theorem count₂ (B : Type) [Fintype B] [DecidableEq B] :
    3 ^ Fintype.card B ≤ num (mat B ℤ) a₂ := by
  let f := fun a : B → D => fill (fun j => 1 + bit 2 j) 2 (fun i => bit (a i))
  have hf (a) : f a ∈ fiber (mat B ℤ) a₂ := by
    apply filled (fun i => bit_sum _)
    intro i j
    exact Nat.add_le_add_right (by simp [bit];split <;> omega) _
  simpa [D,Fintype.card_fun] using lower f (fill_inj _ _ bit_inj) hf

omit [DecidableEq B] [Fintype B] in
theorem average (r : Rows B) : a₀ r + a₁ r + a₂ r = 3 * mid r := by
  rcases r with u|i|⟨i,j⟩
  · rfl
  · rfl
  · change (bit 0 j : ℤ) + ↑(1 + bit 1 j) + ↑(1 + bit 2 j) = 3 * (1 : ℤ)
    fin_cases j <;> decide

section ThreeAtoms
variable {I : Type}

def atoms (a c d x : I) : ℝ :=
  (if x = a then 1/3 else 0) + (if x = c then 1/3 else 0) + (if x = d then 1/3 else 0)

theorem atoms_nonneg (a c d x : I) : 0 ≤ atoms a c d x := by
  unfold atoms
  split_ifs <;> norm_num

theorem atoms_sum (a c d : I) : HasSum (atoms a c d) 1 := by
  have h := ((hasSum_ite_eq a (1/3 : ℝ)).add (hasSum_ite_eq c (1/3 : ℝ))).add
    (hasSum_ite_eq d (1/3 : ℝ))
  rw [show (1/3 : ℝ) + 1/3 + 1/3 = 1 by norm_num] at h
  exact h

theorem atoms_mean (a c d : I) (f : I → ℤ) (b : ℤ) (he : f a + f c + f d = 3*b) :
    HasSum (fun x => atoms a c d x * (f x : ℝ)) (b : ℝ) := by
  have h (y : I) : HasSum (fun x => (if x = y then (1/3 : ℝ) else 0) * (f x : ℝ))
      (1/3 * (f y : ℝ)) := by
    convert hasSum_single (f := fun x => (if x = y then (1/3 : ℝ) else 0) * (f x : ℝ))
      y (fun x hx => by simp [hx]) using 1
    simp
  have H := ((h a).add (h c)).add (h d)
  have hreal : (f a : ℝ) + f c + f d = 3 * b := by exact_mod_cast he
  rw [show (1/3 : ℝ)*f a + 1/3*f c + 1/3*f d = b by linarith] at H
  simpa only [atoms,add_mul] using H

def geom (F : I → ℝ≥0∞) (p : I → ℝ) :=
  if ∃ x, 0 < p x ∧ F x = 0 then (0 : ℝ≥0∞)
  else ⨆ s : Finset I, ∏ x ∈ s, ENNReal.rpow (F x) (p x)

theorem cube_third (r : ℝ≥0∞) : (r ^ (1/3 : ℝ)) ^ (3 : ℕ) = r := by
  rw [← ENNReal.rpow_mul_natCast]
  norm_num

theorem three_bound {a c d : I} {F : I → ℝ≥0∞} {t : ℝ≥0∞}
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (ha : 0 < F a) (hc : 0 < F c) (hd : 0 < F d) (h : geom F (atoms a c d) ≤ t) :
    F a * F c * F d ≤ t ^ (3 : ℕ) := by
  have ok : ¬∃ x, 0 < atoms a c d x ∧ F x = 0 := by
    rintro ⟨x,hp,hf⟩
    have xa : x ≠ a := fun e => ha.ne' (e ▸ hf)
    have xc : x ≠ c := fun e => hc.ne' (e ▸ hf)
    have xd : x ≠ d := fun e => hd.ne' (e ▸ hf)
    simp [atoms,xa,xc,xd] at hp
  rw [geom,if_neg ok] at h
  have hh := (iSup_le_iff.mp h) ({a,c,d} : Finset I)
  have h1 : F a ^ (1/3 : ℝ) * (F c ^ (1/3 : ℝ) * F d ^ (1/3 : ℝ)) ≤ t := by
    simpa [atoms,hac,had,hcd,hac.symm,had.symm,hcd.symm] using hh
  have h2 := ENNReal.pow_le_pow_left (n:=3) h1
  rw [mul_pow,mul_pow,cube_third,cube_third,cube_third,← mul_assoc] at h2
  exact h2

end ThreeAtoms

section Reindex

variable {I J K L : Type} [Fintype J] [Fintype L]

theorem num_relabel (A : Matrix I J ℤ) (e : K ≃ I) (f : L ≃ J) (b : I → ℤ) :
    num (A.submatrix e f) (b ∘ e) = num A b := by
  let g := f.arrowCongr (Equiv.refl ℕ)
  have h (x : L → ℕ) : x ∈ fiber (A.submatrix e f) (b ∘ e) ↔ g x ∈ fiber A b := by
    rw [fiber, fiber, Set.mem_ofPred_eq, Set.mem_ofPred_eq, submatrix_mulVec_equiv]
    constructor
    · intro hx
      funext i
      obtain ⟨k,rfl⟩ := e.surjective i
      exact congrFun hx k
    · intro hx
      exact funext fun i => congrFun hx (e i)
  have he : (fiber (A.submatrix e f) (b ∘ e)).encard = (fiber A b).encard :=
    Set.encard_congr (g.subtypeEquiv h)
  rw [num,num,he]

theorem relabel_uni (e : K ≃ Rows B) (f : L ≃ Cols B) :
    let M := (mat B ℤ).submatrix e f
    let r := (rational M).rank
    ∀ (u : Fin r ↪ K) (v : Fin r ↪ L), (M.submatrix u v).det ∈ ({-1, 0, 1} : Set ℤ) := by
  intro M r u v
  have hr : r = (rational (mat B ℤ)).rank :=
    rank_reindex e.symm f.symm (rational (mat B ℤ))
  exact unimodular ((Fintype.card_fin r).trans hr)
    (u.trans e.toEmbedding) (v.trans f.toEmbedding)

end Reindex

theorem strict_numerical :
    (3 * 2 ^ 28 : ℝ≥0∞) ^ (3 : ℕ) < 1 * 3 ^ 28 * 3 ^ 28 := by
  have hh : (3 * 2 ^ 28 : ℕ) ^ 3 < 1 * 3 ^ 28 * 3 ^ 28 := by decide
  exact_mod_cast hh

theorem contradiction_at_28 {K L : Type} [Fintype L]
    (e : K ≃ Rows B) (f : L ≃ Cols B) (i : B) (hB : Fintype.card B = 28) :
    ¬ geom (num ((mat B ℤ).submatrix e f)) (atoms (a₀ ∘ e) (a₁ ∘ e) (a₂ ∘ e)) ≤
        num ((mat B ℤ).submatrix e f) (mid ∘ e) := by
  have d01 : a₀ ∘ e ≠ a₁ ∘ e := by
    intro he
    have hh := congrFun he (e.symm (level i))
    simp [a₀,a₁,level,rhs] at hh
  have d02 : a₀ ∘ e ≠ a₂ ∘ e := by
    intro he
    have hh := congrFun he (e.symm (level i))
    simp [a₀,a₂,level,rhs] at hh
  have d12 : a₁ ∘ e ≠ a₂ ∘ e := by
    intro he
    have hh := congrFun he (e.symm (level i))
    simp [a₁,a₂,level,rhs] at hh
  have h0 := count₀ B
  have h1 := count₁ B
  have h2 := count₂ B
  have hm : num (mat B ℤ) mid ≤ 3 * 2 ^ Fintype.card B := center_bound B
  rw [hB] at h1 h2 hm
  intro hf
  have ht := three_bound d01 d02 d12
    (by rw [num_relabel]; exact lt_of_lt_of_le zero_lt_one h0)
    (by rw [num_relabel]; exact lt_of_lt_of_le (by positivity) h1)
    (by rw [num_relabel]; exact lt_of_lt_of_le (by positivity) h2) hf
  rw [num_relabel,num_relabel,num_relabel,num_relabel] at ht
  exact strict_numerical.not_ge
    (((mul_le_mul' (mul_le_mul' h0 h1) h2).trans ht).trans (ENNReal.pow_le_pow_left hm))

end ThreeChoices

open ThreeChoices in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_39917.main) := by
  intro H
  let B := Fin 28
  let e := (Fintype.equivFin (Rows B)).symm
  let f := (Fintype.equivFin (Cols B)).symm
  let M := (mat B ℤ).submatrix e f
  let p := atoms (a₀ ∘ e) (a₁ ∘ e) (a₂ ∘ e)
  apply contradiction_at_28 e f (0 : Fin 28) (Fintype.card_fin 28)
  exact H _ _ M (relabel_uni e f) p (mid ∘ e)
    (atoms_nonneg _ _ _) (atoms_sum _ _ _)
    (fun j => atoms_mean (a₀ ∘ e) (a₁ ∘ e) (a₂ ∘ e) (fun x => x j) (mid (e j)) (average (e j)))


end
