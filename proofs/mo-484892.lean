import OMAStatements.S_mo_484892
import Mathlib

open OMA.S_mo_484892

namespace OMA484892

lemma qi_refl (X : Type u) [PseudoMetricSpace X] : QuasiIso X X :=
  ⟨id, 1, 0, le_rfl, le_rfl, fun x₁ x₂ => by simp, fun y => ⟨y, by simp⟩⟩

lemma qi_symm (X : Type u) (Y : Type v) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (h : QuasiIso X Y) : QuasiIso Y X := by
  obtain ⟨f, L, C, hL, hC, hbd, hsurj⟩ := h
  have hLpos : 0 < L := by linarith
  let g : Y → X := fun y => (hsurj y).choose
  have hg : ∀ y : Y, dist y (f (g y)) ≤ C := fun y => (hsurj y).choose_spec
  refine ⟨g, L, 3 * L * C, hL, by positivity, ?_, ?_⟩
  · intro y₁ y₂
    obtain ⟨hlo, hhi⟩ := hbd (g y₁) (g y₂)
    have htri1 : dist y₁ y₂ ≤ dist y₁ (f (g y₁)) + dist (f (g y₁)) (f (g y₂)) + dist (f (g y₂)) y₂ :=
      (dist_triangle y₁ (f (g y₁)) y₂).trans (by
        have := dist_triangle (f (g y₁)) (f (g y₂)) y₂; linarith)
    have htri2 : dist (f (g y₁)) (f (g y₂)) ≤
        dist (f (g y₁)) y₁ + dist y₁ y₂ + dist y₂ (f (g y₂)) :=
      (dist_triangle (f (g y₁)) y₁ (f (g y₂))).trans (by
        have := dist_triangle y₁ y₂ (f (g y₂)); linarith)
    have d1 : dist (f (g y₁)) y₁ ≤ C := by rw [dist_comm]; exact hg y₁
    have d2 : dist (f (g y₂)) y₂ ≤ C := by rw [dist_comm]; exact hg y₂
    have d1' := hg y₁
    have d2' := hg y₂
    constructor
    · have h1 : dist y₁ y₂ - 2 * C ≤ L * dist (g y₁) (g y₂) + C := by linarith
      have h2 : dist y₁ y₂ - 3 * C ≤ L * dist (g y₁) (g y₂) := by linarith
      have h3 : (dist y₁ y₂ - 3 * C) / L ≤ dist (g y₁) (g y₂) :=
        (div_le_iff₀ hLpos).mpr (by linarith)
      have h4 : dist y₁ y₂ / L - 3 * L * C ≤ (dist y₁ y₂ - 3 * C) / L := by
        rw [sub_div]
        have : 3 * C / L ≤ 3 * L * C := by
          rw [div_le_iff₀ hLpos]
          nlinarith [mul_nonneg hC (show 0 ≤ L * L - 1 by nlinarith)]
        linarith
      linarith
    · have h1 : dist (g y₁) (g y₂) / L - C ≤ dist y₁ y₂ + 2 * C := by linarith
      have h2 : dist (g y₁) (g y₂) / L ≤ dist y₁ y₂ + 3 * C := by linarith
      have h3 : dist (g y₁) (g y₂) ≤ L * (dist y₁ y₂ + 3 * C) := by
        have := (div_le_iff₀ hLpos).mp h2; linarith
      linarith
  · intro x
    have hspec := hg (f x)
    have hlo := (hbd x (g (f x))).1
    have h1 : dist x (g (f x)) / L ≤ 2 * C := by
      have : dist (f x) (f (g (f x))) ≤ C := hspec
      linarith
    have h2 : dist x (g (f x)) ≤ 2 * L * C := by
      have := (div_le_iff₀ hLpos).mp h1; linarith
    exact ⟨f x, by nlinarith⟩

lemma qi_trans (X : Type u) (Y : Type v) (Z : Type w)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (h1 : QuasiIso X Y) (h2 : QuasiIso Y Z) : QuasiIso X Z := by
  obtain ⟨f, L₁, C₁, hL₁, hC₁, hbf, hsf⟩ := h1
  obtain ⟨g, L₂, C₂, hL₂, hC₂, hbg, hsg⟩ := h2
  have hL₁p : 0 < L₁ := by linarith
  have hL₂p : 0 < L₂ := by linarith
  refine ⟨g ∘ f, L₁ * L₂, L₂ * C₁ + 2 * C₂, by nlinarith, by positivity, ?_, ?_⟩
  · intro x₁ x₂
    obtain ⟨hf_lo, hf_hi⟩ := hbf x₁ x₂
    obtain ⟨hg_lo, hg_hi⟩ := hbg (f x₁) (f x₂)
    change dist x₁ x₂ / (L₁ * L₂) - (L₂ * C₁ + 2 * C₂) ≤ dist (g (f x₁)) (g (f x₂)) ∧
      dist (g (f x₁)) (g (f x₂)) ≤ L₁ * L₂ * dist x₁ x₂ + (L₂ * C₁ + 2 * C₂)
    constructor
    · have hdiv : (dist x₁ x₂ / L₁ - C₁) / L₂ ≤ dist (f x₁) (f x₂) / L₂ :=
        div_le_div_of_nonneg_right hf_lo hL₂p.le
      rw [sub_div, div_div] at hdiv
      have hC1 : C₁ / L₂ ≤ L₂ * C₁ := by
        rw [div_le_iff₀ hL₂p]; nlinarith [mul_nonneg hC₁ (show 0 ≤ L₂ * L₂ - 1 by nlinarith)]
      linarith
    · nlinarith
  · intro z
    obtain ⟨y, hy⟩ := hsg z
    obtain ⟨x, hx⟩ := hsf y
    refine ⟨x, ?_⟩
    change dist z (g (f x)) ≤ L₂ * C₁ + 2 * C₂
    have htri := dist_triangle z (g y) (g (f x))
    have hxy := (hbg y (f x)).2
    nlinarith

lemma qi_finite_punit (X : Type u) [PseudoMetricSpace X] [Fintype X] [Nonempty X] :
    QuasiIso X PUnit.{v + 1} := by
  let S : Finset ℝ := (Finset.univ.product Finset.univ).image fun p : X × X => dist p.1 p.2
  have hSne : S.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨dist x x, Finset.mem_image.mpr ⟨(x, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩⟩
  let D := max 0 (S.max' hSne)
  refine ⟨fun _ => PUnit.unit, 1, D, le_rfl, le_max_left _ _, ?_, fun _ => ⟨Classical.arbitrary X, by simp [D]⟩⟩
  intro x₁ x₂
  have hd : dist x₁ x₂ ≤ D :=
    (Finset.le_max' S _ (Finset.mem_image.mpr ⟨(x₁, x₂),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)).trans (le_max_right _ _)
  simp only [div_one, one_mul, dist_self]
  exact ⟨by linarith [le_max_left 0 (S.max' hSne)], by linarith [dist_nonneg (x := x₁) (y := x₂), le_max_left 0 (S.max' hSne)]⟩

lemma qi_int_real : QuasiIso ℤ ℝ := by
  refine ⟨Int.cast, 1, 1, le_rfl, by norm_num, ?_, ?_⟩
  · intro m n
    have hdist : dist (m : ℝ) (n : ℝ) = dist m n := by
      simp [Int.dist_eq, Real.dist_eq]
    rw [hdist, div_one, one_mul]
    exact ⟨by linarith, by linarith⟩
  · intro y
    refine ⟨⌊y⌋, ?_⟩
    rw [Real.dist_eq, abs_le]
    have h1 := Int.floor_le y
    have h2 := Int.lt_floor_add_one y
    constructor <;> linarith

lemma qi_int_evenZ : QuasiIso ℤ EvenZ := by
  refine ⟨fun n => ⟨2 * n, dvd_mul_right 2 n⟩, 2, 1, by norm_num, by norm_num, ?_, ?_⟩
  · intro m n
    have hdist : dist (⟨2 * m, dvd_mul_right 2 m⟩ : EvenZ) ⟨2 * n, dvd_mul_right 2 n⟩ = 2 * dist m n := by
      change dist (2 * m : ℤ) (2 * n : ℤ) = 2 * dist m n
      simp only [Int.dist_eq]
      rw [show ((2 * m : ℤ) : ℝ) - ((2 * n : ℤ) : ℝ) = 2 * ((m : ℝ) - n) from by push_cast; ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hdist]
    have hd : 0 ≤ dist m n := dist_nonneg
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨z, k, rfl⟩
    exact ⟨k, by simp⟩

lemma not_qi_int_punit : ¬ QuasiIso ℤ PUnit.{1} := by
  rintro ⟨f, L, C, hL, hC, hbd, _⟩
  let n : ℤ := ⌈L * C⌉ + 1
  have hlo := (hbd 0 n).1
  simp only [dist_self] at hlo
  have hdist : dist (0 : ℤ) n = (n : ℝ) := by
    simp only [Int.dist_eq, Int.cast_zero, zero_sub, abs_neg]
    have hn : (0 : ℝ) ≤ n := by
      have : (0 : ℝ) ≤ ⌈L * C⌉ := by
        exact_mod_cast Int.ceil_nonneg (mul_nonneg (by linarith) hC)
      dsimp only [n]; push_cast; linarith
    exact abs_of_nonneg hn
  rw [hdist] at hlo
  have hLpos : 0 < L := by linarith
  have hmul : (n : ℝ) ≤ L * C := by
    have := (div_le_iff₀ hLpos).mp (show (n : ℝ) / L ≤ C by linarith)
    linarith
  have hceil : L * C ≤ (⌈L * C⌉ : ℝ) := Int.le_ceil (L * C)
  have : (n : ℝ) = (⌈L * C⌉ : ℝ) + 1 := by dsimp only [n]; push_cast; rfl
  linarith

lemma wordLen_nonempty {G : Type u} [Group G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    { n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g ∧ l.length = n }.Nonempty := by
  have hmem : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; trivial
  induction hmem using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, [x], by simpa using hx, by simp, rfl⟩
  | one => exact ⟨0, [], by simp, by simp, rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨nx, lx, hlx, hpx, hlenx⟩ := ihx
    obtain ⟨ny, ly, hly, hpy, hleny⟩ := ihy
    exact ⟨nx + ny, lx ++ ly, fun s hs => (List.mem_append.mp hs).elim (hlx s) (hly s),
      by rw [List.prod_append, hpx, hpy], by rw [List.length_append, hlenx, hleny]⟩
  | inv x _ ihx =>
    obtain ⟨nx, lx, hlx, hpx, hlenx⟩ := ihx
    refine ⟨nx, (lx.map (·⁻¹)).reverse, ?_, ?_, by simp [hlenx]⟩
    · intro s hs
      rw [List.mem_reverse, List.mem_map] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      exact hsym t (hlx t ht)
    · rw [← hpx]
      clear hlx hpx hlenx nx
      induction lx with
      | nil => simp
      | cons a tl ih => simp [List.map_cons, List.reverse_cons, List.prod_append, ih, mul_inv_rev]

lemma wordLen_le_mul {G : Type u} [Group G] (S₁ S₂ : Finset G)
    (hsym₂ : ∀ s ∈ S₂, s⁻¹ ∈ S₂) (hgen₂ : Subgroup.closure (S₂ : Set G) = ⊤) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ g : G,
      { n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S₁) ∧ l.prod = g ∧ l.length = n }.Nonempty →
      wordLen S₂ g ≤ K * wordLen S₁ g := by
  let K : ℕ := max 1 (S₁.sup fun s => wordLen S₂ s)
  refine ⟨K, le_max_left _ _, fun g hgne => ?_⟩
  have hmem1 : wordLen S₁ g ∈ { n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S₁) ∧ l.prod = g ∧ l.length = n } :=
    Nat.sInf_mem hgne
  obtain ⟨l, hl, hprod, hlen⟩ := hmem1
  rw [← hlen, ← hprod]
  clear hlen hprod hgne g
  induction l with
  | nil =>
    apply Nat.sInf_le
    exact ⟨[], by simp, by simp, rfl⟩
  | cons a tl ih =>
    have ha_mem : a ∈ S₁ := hl a (List.mem_cons_self ..)
    have htl : ∀ s ∈ tl, s ∈ S₁ := fun s hs => hl s (List.mem_cons_of_mem _ hs)
    have ha_ne := wordLen_nonempty hsym₂ hgen₂ a
    obtain ⟨la, hla, hpa, hlena⟩ := Nat.sInf_mem ha_ne
    have htl_ne : { n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S₂) ∧ l.prod = tl.prod ∧ l.length = n }.Nonempty :=
      wordLen_nonempty hsym₂ hgen₂ tl.prod
    obtain ⟨lt, hlt, hpt, hlent⟩ := Nat.sInf_mem htl_ne
    have hcomb : wordLen S₂ (a * tl.prod) ≤ wordLen S₂ a + wordLen S₂ tl.prod := by
      unfold wordLen
      rw [← hlena, ← hlent, ← List.length_append]
      exact Nat.sInf_le ⟨la ++ lt, fun s hs => (List.mem_append.mp hs).elim (hla s) (hlt s),
        by rw [List.prod_append, hpa, hpt], rfl⟩
    have ha_le : wordLen S₂ a ≤ K :=
      (Finset.le_sup (f := fun s => wordLen S₂ s) ha_mem).trans (le_max_right _ _)
    have ih' := ih htl
    simp only [List.prod_cons, List.length_cons, Nat.mul_succ]
    omega

lemma wordDist_bilip (G : Type u) [Group G] (S₁ S₂ : Finset G)
    (hsym₁ : ∀ s ∈ S₁, s⁻¹ ∈ S₁) (hsym₂ : ∀ s ∈ S₂, s⁻¹ ∈ S₂)
    (hgen₁ : Subgroup.closure (S₁ : Set G) = ⊤) (hgen₂ : Subgroup.closure (S₂ : Set G) = ⊤) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ g h : G, wordDist S₁ g h / L ≤ wordDist S₂ g h ∧ wordDist S₂ g h ≤ L * wordDist S₁ g h := by
  obtain ⟨K₁, hK₁, hle₁⟩ := wordLen_le_mul S₁ S₂ hsym₂ hgen₂
  obtain ⟨K₂, hK₂, hle₂⟩ := wordLen_le_mul S₂ S₁ hsym₁ hgen₁
  let K := max K₁ K₂
  refine ⟨(K : ℝ), by exact_mod_cast (show 1 ≤ K by omega), fun g h => ?_⟩
  have h1 : wordLen S₂ (g⁻¹ * h) ≤ K * wordLen S₁ (g⁻¹ * h) :=
    (hle₁ _ (wordLen_nonempty hsym₁ hgen₁ _)).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have h2 : wordLen S₁ (g⁻¹ * h) ≤ K * wordLen S₂ (g⁻¹ * h) :=
    (hle₂ _ (wordLen_nonempty hsym₂ hgen₂ _)).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  unfold wordDist
  constructor
  · rw [div_le_iff₀ hKpos]
    have : (wordLen S₁ (g⁻¹ * h) : ℝ) ≤ (K : ℝ) * (wordLen S₂ (g⁻¹ * h) : ℝ) := by exact_mod_cast h2
    linarith
  · exact_mod_cast h1

end OMA484892

theorem OMA.solution : type_of% @OMA.S_mo_484892.main :=
  ⟨OMA484892.qi_refl, OMA484892.qi_symm, OMA484892.qi_trans, OMA484892.qi_finite_punit,
   OMA484892.qi_int_real, OMA484892.qi_int_evenZ, OMA484892.not_qi_int_punit,
   OMA484892.wordDist_bilip⟩
