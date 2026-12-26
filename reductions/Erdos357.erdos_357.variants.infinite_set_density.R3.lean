import FormalConjectures.ErdosProblems.«357»

/-!
A square-rectangle criterion for the infinite density variant of Erdős 357.

If the terms have positive upper density, two widely separated runs of
prefix marks X and Y have an injective sum grid inside an interval of
length O(n²). Removing all starting points of square differences of
bounded size must cost a positive proportion of the grid, by H1.

The two indices in X already determine an entire translated pair, using
uniqueness of the nonzero differences of Y. Thus we can throw away all
pairs close in the X indices. The slope separation forces the corresponding
Y index distance to be shorter by a positive fraction of n.

Apply H1 twice more, in the two coordinates of the projected set of
imbalanced matches. H2 only asks about the bases of rectangles of four
such matches. The value offset and the two side lengths are all fixed
nonzero squares, independent of n.

H1 is a bounded-step form of the Furstenberg–Sárközy theorem, obtained
on paper by a partition into sufficiently long fixed intervals. H2 is
open. This file proves the implication conditional on both inputs.
-/
-- Credit: @Ethant35

open Finset Filter
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos357.erdos_357.variants.infinite_set_density.R1.H1.lean#L9-L17 (via LTS Wiki)
open scoped Classical in
theorem OMA.pd (B : Set ℕ) (N : ℕ) :
    B.partialDensity Set.univ N = (((Finset.range N).filter (fun n => n ∈ B)).card : ℝ) / N := by
  have h1 : (B ∩ Set.univ) ∩ Set.Iio N = (((Finset.range N).filter (fun n => n ∈ B) : Finset ℕ) : Set ℕ) := by
    ext x; simp [and_comm]
  have h2 : ((Set.univ : Set ℕ) ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  show (((B ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) / (((Set.univ : Set ℕ) ∩ Set.Iio N).ncard : ℝ) = _
  rw [h2, h1, Set.ncard_coe_finset]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos357.erdos_357.variants.infinite_set_density.R1.H1.lean#L19-L56 (via LTS Wiki)
open scoped Classical in
theorem OMA.key (B : Set ℕ) :
    B.HasDensity 0 ↔ ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        m * ((Finset.range N).filter (fun n => n ∈ B)).card ≤ N := by
  constructor
  · intro h m hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have h' : Tendsto (fun b : ℕ => B.partialDensity Set.univ b) atTop (nhds 0) := h
    have hev := h'.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / m by positivity))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    have hle := hN₀ N (by omega)
    rw [OMA.pd] at hle
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_div_iff₀ hNR hmR] at hle
    have : ((m * ((Finset.range N).filter (fun n => n ∈ B)).card : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · intro h
    show Tendsto (fun b : ℕ => B.partialDensity Set.univ b) atTop (nhds 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hmR : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by exact_mod_cast hmR
    obtain ⟨N₀, hN₀⟩ := h m hm1
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    have hle := hN₀ N (by omega)
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [OMA.pd, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hle' : (m : ℝ) * ((Finset.range N).filter (fun n => n ∈ B)).card ≤ N := by exact_mod_cast hle
    have h1m : 1 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hmR]
      rw [div_lt_iff₀ hε] at hm
      linarith
    calc (((Finset.range N).filter (fun n => n ∈ B)).card : ℝ) / N ≤ 1 / m := by
          rw [div_le_div_iff₀ hNR hmR]; linarith
      _ < ε := h1m

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos357.erdos_357.variants.infinite_set_density.R1.H1.lean#L69-L81 (via LTS Wiki)
theorem OMA.blocks (A : ℕ → ℕ) (hD : Erdos357.HasDistinctSums A) :
    ∀ u₁ v₁ u₂ v₂ : ℕ, u₁ < v₁ → u₂ < v₂ →
      (∑ i ∈ Finset.Ico u₁ v₁, A i) = (∑ i ∈ Finset.Ico u₂ v₂, A i) →
      u₁ = u₂ ∧ v₁ = v₂ := by
  intro u₁ v₁ u₂ v₂ h1 _ hs
  have m1 : Finset.Ico u₁ v₁ ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
    simp only [Set.mem_ofPred_eq, Finset.coe_Ico]; exact Set.ordConnected_Ico
  have m2 : Finset.Ico u₂ v₂ ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
    simp only [Set.mem_ofPred_eq, Finset.coe_Ico]; exact Set.ordConnected_Ico
  have he : Finset.Ico u₁ v₁ = Finset.Ico u₂ v₂ := hD m1 m2 hs
  have he' : Set.Ico u₁ v₁ = Set.Ico u₂ v₂ := by
    rw [← Finset.coe_Ico, ← Finset.coe_Ico, he]
  exact (Set.Ico_eq_Ico_iff (Or.inl h1)).mp he'

namespace OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R3

/-- Finite square recurrence with the allowed steps fixed independently
of the ambient interval. -/
def H1 : Prop := ∀ D : ℕ, 1 ≤ D → ∃ L : ℕ, 1 ≤ L ∧
  ∀ N ≥ L, ∀ S : Finset ℕ, S ⊆ range N → N ≤ D * S.card →
    ∃ x ∈ S, ∃ h ∈ Icc 1 L, x + h^2 ∈ S

/-- S consists of imbalanced matches. A base z is counted only when all
four vertices z, z+(a²,0), z+(0,b²), z+(a²,b²) lie in S. -/
def H2 : Prop := ∀ C h R D a b : ℕ, 1 ≤ h → 1 ≤ a → 1 ≤ b → ∀ᶠ n : ℕ in atTop,
  ∀ X Y : ℕ → ℕ, StrictMono X → StrictMono Y →
  StrictMono (fun i => X (i+1) - X i) → StrictMono (fun i => Y (i+1) - Y i) →
  (∃ M : ℕ, M ≤ C*n ∧ ∀ i < n, n ≤ X (i+1) - X i ∧ X (i+1) - X i ≤ M ∧
    M+n ≤ Y (i+1) - Y i ∧ Y (i+1) - Y i ≤ C*n) →
  (∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
    X i + Y j = X k + Y l → i = k ∧ j = l) →
  (∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
    X j + X k = X l + X i → i = k ∧ j = l) →
  (∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
    Y j + Y k = Y l + Y i → i = k ∧ j = l) →
  let S := ((range n) ×ˢ (range n)).filter fun z =>
    ∃ u ∈ range n, ∃ v ∈ range n, X z.1 + Y u + h^2 = X z.2 + Y v ∧
      n ≤ R * (Nat.dist z.1 z.2 - Nat.dist u v)
  let T := S.filter fun z => (z.1+a^2,z.2) ∈ S
  D * (T.filter fun z => (z.1,z.2+b^2) ∈ T).card ≤ n*n

lemma increments {P : ℕ → ℕ} (hp : StrictMono P) {L U n : ℕ}
    (h : ∀ i < n, L ≤ P (i+1) - P i ∧ P (i+1) - P i ≤ U)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    P a + L * (b-a) ≤ P b ∧ P b ≤ P a + U * (b-a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hstep := h b hb
    have hmono : P b < P (b+1) := hp (Nat.lt_succ_self b)
    have hrec := ih (by omega)
    rw [Nat.succ_sub hab, Nat.mul_succ, Nat.mul_succ]
    change P a + (L * (b-a) + L) ≤ P (b+1) ∧ P (b+1) ≤ P a + (U * (b-a) + U)
    omega

lemma imbalance {n M C h i j u v : ℕ} {X Y : ℕ → ℕ}
    (hx : StrictMono X) (hy : StrictMono Y) (hm : M ≤ C*n)
    (hg : ∀ i < n, n ≤ X (i+1) - X i ∧ X (i+1) - X i ≤ M ∧
      M+n ≤ Y (i+1) - Y i ∧ Y (i+1) - Y i ≤ C*n)
    (hpos : 1 ≤ h) (hsmall : h^2 < n)
    (hi : i < n) (hj : j < n) (hu : u < n) (hv : v < n)
    (he : X i + Y u + h^2 = X j + Y v) :
    u ≠ v ∧ Nat.dist i j ≤ (C+1) * (Nat.dist i j - Nat.dist u v) := by
  have hs : 0 < h^2 := by positivity
  have hx' : ∀ a < n, n ≤ X (a+1) - X a ∧ X (a+1) - X a ≤ M :=
    fun a ha => ⟨(hg a ha).1, (hg a ha).2.1⟩
  have hy' : ∀ a < n, M+n ≤ Y (a+1) - Y a ∧ Y (a+1) - Y a ≤ C*n :=
    fun a ha => (hg a ha).2.2
  have hxn : Nat.dist (X i) (X j) ≤ M * Nat.dist i j := by
    rcases le_total i j with hle | hle
    · have ht := (increments hx hx' hle hj.le).2
      rw [Nat.dist_eq_sub_of_le hle, Nat.dist_eq_sub_of_le (hx.monotone hle)]
      omega
    · have ht := (increments hx hx' hle hi.le).2
      rw [Nat.dist_eq_sub_of_le_right hle, Nat.dist_eq_sub_of_le_right (hx.monotone hle)]
      omega
  have hyn : (M+n) * Nat.dist u v ≤ Nat.dist (Y u) (Y v) := by
    rcases le_total u v with hle | hle
    · have ht := (increments hy hy' hle hv.le).1
      rw [Nat.dist_eq_sub_of_le hle, Nat.dist_eq_sub_of_le (hy.monotone hle)]
      omega
    · have ht := (increments hy hy' hle hu.le).1
      rw [Nat.dist_eq_sub_of_le_right hle, Nat.dist_eq_sub_of_le_right (hy.monotone hle)]
      omega
  have huv : u ≠ v := by
    rintro rfl
    have hij : i < j := hx.lt_iff_lt.mp (by omega)
    have ht := (increments hx hx' hij.le hj.le).1
    have hh := Nat.le_mul_of_pos_right n (show 0 < j-i by omega)
    omega
  have hnear : Nat.dist (Y u) (Y v) ≤ Nat.dist (X i) (X j) + h^2 := by
    unfold Nat.dist
    omega
  have hsum := hyn.trans (hnear.trans (Nat.add_le_add_right hxn _))
  let a := Nat.dist i j
  let b := Nat.dist u v
  have hb : 1 ≤ b := Nat.dist_pos_of_ne huv
  change (M+n)*b ≤ M*a + h^2 at hsum
  have hba : b < a := by
    by_contra! hle
    nlinarith only [hsum, hsmall, Nat.mul_le_mul_left M hle, Nat.mul_le_mul_left n hb]
  have haux : b ≤ C*(a-b) := by
    by_contra! hle
    have hd := Nat.sub_add_cancel hba.le
    nlinarith only [hsum, hsmall, Nat.mul_le_mul_right (a-b) hm,
      Nat.mul_le_mul_left n (show C*(a-b)+1 ≤ b from hle),
      congrArg (fun z => M*z) hd]
  refine ⟨huv, ?_⟩
  change a ≤ (C+1)*(a-b)
  rw [Nat.succ_mul]
  omega

lemma same_endpoints {n u v s t : ℕ} {Y : ℕ → ℕ} (hy : StrictMono Y)
    (huq : ∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
      Y j + Y k = Y l + Y i → i = k ∧ j = l)
    (hu : u < n) (hv : v < n) (hs : s < n) (ht : t < n)
    (hne : u ≠ v) (he : Y u + Y t = Y s + Y v) : u = s ∧ v = t := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : s < t := hy.lt_iff_lt.mp (by have := hy h; omega)
    exact huq u v s t h hv h' ht (by omega)
  · have h' : t < s := hy.lt_iff_lt.mp (by have := hy h; omega)
    exact (huq v u t s h hu h' hs he).symm

lemma short_pairs (n P : ℕ) (hp : P ≤ n) :
    P * (((range n) ×ˢ (range n)).filter fun z =>
      Nat.dist z.1 z.2 ≤ n/P).card ≤ 3*n*n := by
  have hi (i : ℕ) : ((range n).filter fun j => Nat.dist i j ≤ n/P).card ≤ 2*(n/P)+1 := by
    have hs : ((range n).filter fun j => Nat.dist i j ≤ n/P) ⊆ Icc (i-n/P) (i+n/P) := by
      intro j hj
      have := (mem_filter.mp hj).2
      rw [mem_Icc]
      unfold Nat.dist at this
      omega
    exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  rw [card_filter, sum_product]
  have ha := sum_le_sum (s := range n) fun i _ => hi i
  simp only [card_filter, sum_const, card_range, smul_eq_mul] at ha
  refine (Nat.mul_le_mul_left P ha).trans ?_
  have hb : P * (2 * (n/P) + 1) ≤ 3*n := by nlinarith [Nat.mul_div_le n P]
  nlinarith only [Nat.mul_le_mul_right n hb]

lemma pair_bound {n C h P : ℕ} {X Y : ℕ → ℕ}
    (hp : 0 < P) (hpn : P ≤ n) (hh : 1 ≤ h) (hsmall : h^2 < n)
    (hx : StrictMono X) (hy : StrictMono Y)
    (hg : ∃ M : ℕ, M ≤ C*n ∧ ∀ i < n, n ≤ X (i+1) - X i ∧ X (i+1) - X i ≤ M ∧
      M+n ≤ Y (i+1) - Y i ∧ Y (i+1) - Y i ≤ C*n)
    (huq : ∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
      Y j + Y k = Y l + Y i → i = k ∧ j = l)
    (hb : P * (((range n) ×ˢ (range n)).filter fun z =>
      ∃ u ∈ range n, ∃ v ∈ range n, X z.1 + Y u + h^2 = X z.2 + Y v ∧
        n ≤ P*(C+1) * (Nat.dist z.1 z.2 - Nat.dist u v)).card ≤ n*n) :
    let G := (range n) ×ˢ (range n)
    let F := fun z : ℕ × ℕ => X z.1 + Y z.2
    let S := G.image F
    P * (S.filter fun x => x + h^2 ∈ S).card ≤ 4*n*n := by
  intro G F S
  obtain ⟨M, hm, hg⟩ := hg
  let E := (G ×ˢ G).filter fun z => F z.1 + h^2 = F z.2
  let U := G.filter fun z => Nat.dist z.1 z.2 ≤ n/P
  let V := G.filter fun z =>
      ∃ u ∈ range n, ∃ v ∈ range n, X z.1 + Y u + h^2 = X z.2 + Y v ∧
        n ≤ P*(C+1) * (Nat.dist z.1 z.2 - Nat.dist u v)
  let π := fun z : (ℕ × ℕ) × ℕ × ℕ => (z.1.1, z.2.1)
  have he (i u j v : ℕ) : ((i,u),(j,v)) ∈ E ↔
      ((i < n ∧ u < n) ∧ (j < n ∧ v < n)) ∧ X i + Y u + h^2 = X j + Y v := by
    simp only [E, G, F, mem_filter, mem_product, mem_range]
  have hmap : Set.MapsTo π E (U ∪ V : Finset (ℕ × ℕ)) := by
    rintro ⟨⟨i,u⟩,j,v⟩ hz
    obtain ⟨⟨⟨hi,hu⟩,hj,hv⟩, heq⟩ := (he i u j v).mp hz
    have hij : (i,j) ∈ G := mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩
    apply mem_union.mpr
    by_cases hd : Nat.dist i j ≤ n / P
    · exact Or.inl (mem_filter.mpr ⟨hij, hd⟩)
    right
    refine mem_filter.mpr ⟨hij, u, mem_range.mpr hu, v, mem_range.mpr hv, heq, ?_⟩
    have hlt := (Nat.div_lt_iff_lt_mul hp).mp (lt_of_not_ge hd)
    have him := (imbalance hx hy hm hg hh hsmall hi hj hu hv heq).2
    rw [mul_assoc]
    exact hlt.le.trans (by rw [mul_comm _ P]; exact Nat.mul_le_mul_left P him)
  have hinj : Set.InjOn π E := by
    rintro ⟨⟨i,u⟩,j,v⟩ hz ⟨⟨k,s⟩,l,t⟩ hz' hπ
    obtain ⟨rfl, rfl⟩ : i = k ∧ j = l := Prod.mk.inj hπ
    obtain ⟨⟨⟨hi,hu⟩,hj,hv⟩, heq⟩ := (he i u j v).mp hz
    obtain ⟨⟨⟨_,hs⟩,_,ht⟩, heq'⟩ := (he i s j t).mp hz'
    have huv := (imbalance hx hy hm hg hh hsmall hi hj hu hv heq).1
    obtain ⟨rfl,rfl⟩ := same_endpoints hy huq hu hv hs ht huv (by omega)
    rfl
  have hcard : E.card ≤ (U ∪ V).card := card_le_card_of_injOn π hmap hinj
  have hhits : (S.filter fun x => x + h^2 ∈ S) ⊆ E.image (fun z => F z.1) := by
    intro x hmem
    obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hmem
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx₁
    obtain ⟨b,hb',heq⟩ := mem_image.mp hx₂
    exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb'⟩, heq.symm⟩,rfl⟩
  refine (Nat.mul_le_mul_left P ((card_le_card hhits).trans
    (card_image_le.trans (hcard.trans (card_union_le U V))))).trans ?_
  have hU : P * U.card ≤ 3*n*n := short_pairs n P hpn
  have hV : P * V.card ≤ n*n := hb
  rw [mul_add]
  nlinarith only [hU, hV]

/-- A density bound for every one-dimensional section gives a bound
on the whole grid, in either order of the coordinates. -/
lemma sections {n D : ℕ} {A : Finset (ℕ × ℕ)}
    (ha : A ⊆ range n ×ˢ range n) (v : Bool)
    (h : ∀ i ∈ range n, D * ((range n).filter fun j =>
      (if v then (i,j) else (j,i)) ∈ A).card ≤ n) :
    D * A.card ≤ n*n := by
  have he : ((range n ×ˢ range n).filter fun z => z ∈ A) = A := by
    ext z
    exact mem_filter.trans (and_iff_right_of_imp (fun hz => ha hz))
  have hs := sum_le_sum h
  simp only [card_filter, sum_const, card_range, smul_eq_mul, ← mul_sum] at hs
  calc
    D * A.card = D * ((range n ×ˢ range n).filter fun z => z ∈ A).card := by rw [he]
    _ ≤ n*n := by
      rw [card_filter, sum_product]
      cases v
      · rw [sum_comm]
        exact hs
      · exact hs

/-- A large projected set has many square neighbours along any selected axis.
This is used twice. Its second use is on the set of first-axis neighbours. -/
lemma sparse_axis {n D L : ℕ} (hl : 1 ≤ L) (hn : L ≤ n)
    (hsq : ∀ N ≥ L, ∀ S : Finset ℕ, S ⊆ range N → N ≤ 2*D * S.card →
      ∃ x ∈ S, ∃ h ∈ Icc 1 L, x + h^2 ∈ S)
    (A : Finset (ℕ × ℕ)) (ha : A ⊆ range n ×ˢ range n) (v : Bool)
    (hb : ∀ h ∈ Icc 1 L, 2*D*L * (A.filter fun z =>
      (if v then (z.1,z.2+h^2) else (z.1+h^2,z.2)) ∈ A).card ≤ n*n) :
    D * A.card ≤ n*n := by
  let shift := fun (z : ℕ × ℕ) (h : ℕ) =>
    if v then (z.1,z.2+h^2) else (z.1+h^2,z.2)
  let hit := fun h => A.filter fun z => shift z h ∈ A
  let T := (Icc 1 L).biUnion hit
  have ht : 2*D * T.card ≤ n*n := by
    apply Nat.le_of_mul_le_mul_left (c := L) _ hl
    calc
      L * (2*D*T.card) = 2*D*L*T.card := by ring
      _ ≤ 2*D*L * ∑ h ∈ Icc 1 L, (hit h).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _h ∈ Icc 1 L, n*n := by rw [mul_sum]; exact sum_le_sum hb
      _ = L * (n*n) := by rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  have hrest : 2*D * (A \ T).card ≤ n*n := by
    apply sections (sdiff_subset.trans ha) v
    intro i _
    let pt := fun j : ℕ => if v then (i,j) else (j,i)
    let S := (range n).filter fun j => pt j ∈ A \ T
    by_contra! hlarge
    obtain ⟨x,hx,h,hh,hx'⟩ := hsq n hn S (filter_subset _ _) hlarge.le
    obtain ⟨hm, hbad⟩ := mem_sdiff.mp (mem_filter.mp hx).2
    have hm' : pt (x+h^2) ∈ A := (mem_sdiff.mp (mem_filter.mp hx').2).1
    have hstep : shift (pt x) h = pt (x+h^2) := by cases v <;> rfl
    exact hbad (mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨hm, hstep.symm ▸ hm'⟩⟩)
  have hs : A.card ≤ (A \ T).card + T.card := card_le_card_sdiff_add_card
  nlinarith only [Nat.mul_le_mul_left D hs, ht, hrest]

/-- Delete the starting points of the short square differences. -/
lemma square_forcing {n B L : ℕ} (hl : 1 ≤ L) (hn : L ≤ B*n*n)
    (hsq : ∀ N ≥ L, ∀ S : Finset ℕ, S ⊆ range N → N ≤ 2*B * S.card →
      ∃ x ∈ S, ∃ h ∈ Icc 1 L, x + h^2 ∈ S)
    (S : Finset ℕ) (hsub : S ⊆ range (B*n*n)) (hcard : S.card = n*n)
    (hb : ∀ h ∈ Icc 1 L, 8*L * (S.filter fun x => x + h^2 ∈ S).card ≤ 4*n*n) :
    False := by
  let bad := fun h : ℕ => S.filter fun x => x + h^2 ∈ S
  let T := (Icc 1 L).biUnion bad
  have ht : 2 * T.card ≤ n*n := by
    apply Nat.le_of_mul_le_mul_left (c := 4*L) _ (by positivity)
    calc
      4*L * (2*T.card) = 8*L*T.card := by ring
      _ ≤ 8*L * ∑ h ∈ Icc 1 L, (bad h).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _h ∈ Icc 1 L, 4*n*n := by rw [mul_sum]; exact sum_le_sum hb
      _ = 4*L * (n*n) := by rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]; ring
  have hd : B*n*n ≤ 2*B * (S \ T).card := by
    have hx : S.card ≤ (S \ T).card + T.card := card_le_card_sdiff_add_card
    have hle : n*n ≤ 2*(S \ T).card := by omega
    nlinarith only [Nat.mul_le_mul_left B hle]
  obtain ⟨x,hx,h,hh,hx'⟩ := hsq _ hn _ (sdiff_subset.trans hsub) hd
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨h,hh,
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hx').1⟩⟩)

/-- The square-rectangle estimate implies the estimate for single matches. -/
lemma sparse_matches (h1 : H1) (h2 : H2) (C h R D : ℕ) (hh : 1 ≤ h) (hd : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ∀ X Y : ℕ → ℕ, StrictMono X → StrictMono Y →
      StrictMono (fun i => X (i+1) - X i) → StrictMono (fun i => Y (i+1) - Y i) →
      (∃ M : ℕ, M ≤ C*n ∧ ∀ i < n, n ≤ X (i+1) - X i ∧ X (i+1) - X i ≤ M ∧
        M+n ≤ Y (i+1) - Y i ∧ Y (i+1) - Y i ≤ C*n) →
      (∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
        X i + Y j = X k + Y l → i = k ∧ j = l) →
      (∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
        X j + X k = X l + X i → i = k ∧ j = l) →
      (∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
        Y j + Y k = Y l + Y i → i = k ∧ j = l) →
      D * (((range n) ×ˢ (range n)).filter fun z =>
        ∃ u ∈ range n, ∃ v ∈ range n, X z.1 + Y u + h^2 = X z.2 + Y v ∧
          n ≤ R * (Nat.dist z.1 z.2 - Nat.dist u v)).card ≤ n*n := by
  obtain ⟨K,hk,hk'⟩ := h1 (2*D) (by omega)
  obtain ⟨L,hl,hl'⟩ := h1 (2*(2*D*K)) (by change 0 < 2*(2*D*K); positivity)
  let B := Icc 1 K ×ˢ Icc 1 L
  choose N hN using fun p : ℕ × ℕ =>
    eventually_atTop.mp (h2 C h R (2*(2*D*K)*L) (max p.1 1) (max p.2 1)
      hh (by omega) (by omega))
  filter_upwards [eventually_ge_atTop (B.sup N), eventually_ge_atTop K,
    eventually_ge_atTop L] with n hn hkn hln
  intro X Y hx hy hxc hyc hg hi hux huy
  refine sparse_axis hk hkn hk' _ (filter_subset _ _) false ?_
  intro a ha
  refine sparse_axis hl hln hl' _ ((filter_subset _ _).trans (filter_subset _ _)) true ?_
  intro b hb
  have hp : (a,b) ∈ B := mem_product.mpr ⟨ha,hb⟩
  have hv := hN (a,b) n ((Finset.le_sup (f := N) hp).trans hn)
  simp only [max_eq_left (mem_Icc.mp ha).1, max_eq_left (mem_Icc.mp hb).1] at hv
  exact hv X Y hx hy hxc hyc hg hi hux huy

/-- For large n there is no densely packed grid of this kind. -/
lemma sparse_grids (h1 : H1) (h2 : H2) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ X Y : ℕ → ℕ, StrictMono X → StrictMono Y →
      StrictMono (fun i => X (i+1) - X i) → StrictMono (fun i => Y (i+1) - Y i) →
      (∃ M : ℕ, M ≤ C*n ∧ ∀ i < n, n ≤ X (i+1) - X i ∧ X (i+1) - X i ≤ M ∧
        M+n ≤ Y (i+1) - Y i ∧ Y (i+1) - Y i ≤ C*n) →
      (∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
        X i + Y j = X k + Y l → i = k ∧ j = l) →
      (∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
        X j + X k = X l + X i → i = k ∧ j = l) →
      (∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
        Y j + Y k = Y l + Y i → i = k ∧ j = l) →
      (∀ i j : ℕ, i < n → j < n → X i + Y j < (10*C+1)*n*n) → False := by
  obtain ⟨L,hl,hsq⟩ := h1 (2 * (10*C+1)) (by omega)
  choose N hN using fun h : ℕ =>
    eventually_atTop.mp (sparse_matches h1 h2 C (max h 1) (8*L*(C+1)) (8*L)
      (by omega) (by omega))
  filter_upwards [eventually_ge_atTop ((Icc 1 L).sup N), eventually_ge_atTop (8*L),
    eventually_gt_atTop (L^2)] with n hn hp hn'
  intro X Y hx hy hxc hyc hg hinj hxuq huq hbound
  let G := range n ×ˢ range n
  let F := fun z : ℕ × ℕ => X z.1 + Y z.2
  have hf : Set.InjOn F G := by
    rintro ⟨i,u⟩ ha ⟨j,v⟩ hb he
    simp only [G, mem_coe, mem_product, mem_range] at ha hb
    obtain ⟨rfl,rfl⟩ := hinj i u j v ha.1 ha.2 hb.1 hb.2 he
    rfl
  have hsub : G.image F ⊆ range ((10*C+1)*n*n) := by
    intro x hmem
    obtain ⟨⟨i,j⟩,hz,rfl⟩ := mem_image.mp hmem
    simp only [G, mem_product, mem_range] at hz
    exact mem_range.mpr (hbound i j hz.1 hz.2)
  have hc : (G.image F).card = n*n := by rw [card_image_of_injOn hf]; simp [G]
  have hh : L ≤ (10*C+1)*n*n := by
    have ha : n ≤ (10*C+1)*n := Nat.le_mul_of_pos_left n (by positivity)
    exact (show L ≤ n by omega).trans
      (ha.trans (Nat.le_mul_of_pos_right _ (show 0 < n by omega)))
  refine square_forcing hl hh hsq _ hsub hc ?_
  intro h hm
  have hs := mem_Icc.mp hm
  have hb := hN h n ((Finset.le_sup (f := N) hm).trans hn)
  rw [max_eq_left hs.1] at hb
  exact pair_bound (by positivity) hp hs.1 ((Nat.pow_le_pow_left hs.2 2).trans_lt hn')
    hx hy hg huq (hb X Y hx hy hxc hyc hg hinj hxuq huq)

/-- Distinct intervals give uniqueness of positive differences of prefix marks. -/
lemma marks (A : ℕ → ℕ) (hD : Erdos357.HasDistinctSums A) :
    let P := fun i => ∑ t ∈ range i, A t
    ∀ a b c d : ℕ, a < b → c < d → P b + P c = P d + P a → a = c ∧ b = d := by
  intro P a b c d hab hcd he
  apply OMA.blocks A hD a b c d hab hcd
  have h1 : P a + ∑ t ∈ Ico a b, A t = P b := sum_range_add_sum_Ico A hab.le
  have h2 : P c + ∑ t ∈ Ico c d, A t = P d := sum_range_add_sum_Ico A hcd.le
  omega

lemma no_bounded_slope (h1 : H1) (h2 : H2)
    (A : ℕ → ℕ) (hA : StrictMono A) (hD : Erdos357.HasDistinctSums A) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*n < A (5*n) := by
  filter_upwards [sparse_grids h1 h2 C, eventually_gt_atTop 0] with n hgrid hn
  by_contra! hcap
  let P := fun i => ∑ t ∈ range i, A t
  let X := fun i => P (n+i)
  let Y := fun i => P (4*n+i)
  have hstep (b i : ℕ) : P (b+(i+1)) - P (b+i) = A (b+i) := by
    simp only [P, ← add_assoc, sum_range_succ, Nat.add_sub_cancel_left]
  have hmono (b : ℕ) (hb : 0 < b) : StrictMono (fun i => P (b+i)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have ha : b+i ≤ A (b+i) := hA.id_le _
    have he := hstep b i
    omega
  have hconv (b : ℕ) : StrictMono (fun i => P (b+(i+1)) - P (b+i)) := by
    intro i j hij
    simp only [hstep]
    exact hA (by omega)
  apply hgrid X Y (hmono n hn) (hmono (4*n) (by omega)) (hconv n) (hconv (4*n))
  · refine ⟨A (2*n), (hA.monotone (by omega)).trans hcap, ?_⟩
    intro i hi
    simp only [X, Y, hstep]
    have hu : n+i ≤ A (n+i) := hA.id_le _
    have hm := hA.add_le_nat (2*n+i) (2*n)
    rw [show 2*n+i+2*n = 4*n+i by omega] at hm
    exact ⟨by omega, hA.monotone (by omega), by omega, (hA.monotone (by omega)).trans hcap⟩
  · intro i j k l hi hj hk hl he
    have hh := marks A hD (n+k) (4*n+j) (n+i) (4*n+l) (by omega) (by omega)
    change P (n+i) + P (4*n+j) = P (n+k) + P (4*n+l) at he
    have := hh (by change P (4*n+j) + P (n+i) = P (4*n+l) + P (n+k); omega)
    omega
  · intro i j k l hij hj hkl hl he
    have := marks A hD (n+i) (n+j) (n+k) (n+l) (by omega) (by omega) he
    omega
  · intro i j k l hij hj hkl hl he
    have := marks A hD (4*n+i) (4*n+j) (4*n+k) (4*n+l) (by omega) (by omega) he
    omega
  · intro i j hi hj
    have hsum (r : ℕ) (hr : r ≤ 5*n) : P r ≤ 5*n * (C*n) := by
      have hh := sum_le_card_nsmul (range r) A (C*n) fun x hx =>
        (hA.monotone ((mem_range.mp hx).le.trans hr)).trans hcap
      rw [card_range, smul_eq_mul] at hh
      exact hh.trans (Nat.mul_le_mul_right _ hr)
    change P (n+i) + P (4*n+j) < (10*C+1)*n*n
    nlinarith only [hsum (n+i) (by omega), hsum (4*n+j) (by omega),
      Nat.mul_pos hn hn]

lemma growth (h1 : H1) (h2 : H2) (A : ℕ → ℕ)
    (hA : StrictMono A) (hD : Erdos357.HasDistinctSums A) :
    ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M*k ≤ A k := by
  intro M
  obtain ⟨N, hN⟩ := eventually_atTop.mp (no_bounded_slope h1 h2 A hA hD (10*M))
  refine ⟨5*N + 5, fun k hk => ?_⟩
  calc
    M*k ≤ M * (10 * (k/5)) := Nat.mul_le_mul_left M (by omega)
    _ = 10*M * (k/5) := by ring
    _ ≤ A (5*(k/5)) := (hN _ (by omega)).le
    _ ≤ A k := hA.monotone (Nat.mul_div_le k 5)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos357.erdos_357.variants.infinite_set_density.R1.H1.lean#L83-L111 (via LTS Wiki)
theorem main : H1 → H2 → type_of% @Erdos357.erdos_357.variants.infinite_set_density := by
  intro h1 h2 A hA hD
  have hg := growth h1 h2 A hA hD
  rw [OMA.key]
  intro m hm
  obtain ⟨K, hK⟩ := hg (2 * m)
  refine ⟨2 * m * (K + 1), fun N hN => ?_⟩
  have hsub : (Finset.range N).filter (fun n => n ∈ Set.range A) ⊆
      (Finset.range (K + N / (2 * m) + 1)).image A := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxN, k, rfl⟩ := hx
    rw [Finset.mem_image]
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_range]
    by_cases hk : K ≤ k
    · have h1 := hK k hk
      have h2 : k ≤ N / (2 * m) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        rw [mul_comm]; omega
      omega
    · exact lt_of_lt_of_le (Nat.lt_of_not_le hk) (by rw [add_assoc]; exact Nat.le_add_right _ _)
  have hc : ((Finset.range N).filter (fun n => n ∈ Set.range A)).card ≤ K + N / (2 * m) + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hq : 2 * m * (N / (2 * m)) ≤ N := Nat.mul_div_le N (2 * m)
  calc m * ((Finset.range N).filter (fun n => n ∈ Set.range A)).card
      ≤ m * (K + N / (2 * m) + 1) := Nat.mul_le_mul_left m hc
    _ ≤ N := by nlinarith


end OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R3
