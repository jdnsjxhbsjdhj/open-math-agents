import OMAReductions.R_Erdos159_erdos_159_R1

/-!
# A square array of second neighbours

Take a vertex of minimum degree D in the fragment, and put d = D - 1.
Choose d neighbours, then d children of each, omitting the root. Two branches
cannot meet. Each row of children is independent and every vertex of the
array sees at most one point of each row. Thus edges between rows are partial
matchings. Each such edge closes a pentagon through the root.

H1 is greedy deletion with a real cost per selected point, proved below.
H2 asks for a superlinear independent set only in a matching array with at
least half its cells retained and high minimum degree on those cells. If
deletion at cost d^(1-δ) removes half the array then it already selects
at least d^(1+δ)/2 independent points. Otherwise the retained cells meet
the hypotheses of H2. The exponent saving is δ/(1+δ).
-/

namespace OMA.R_Erdos159_erdos_159_R1_H1_R3

open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (S : Finset V) (t : ℝ),
    ∃ I T : Finset V, I ⊆ S ∧ T ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
      (∀ x ∈ T, t < ((T.filter (G.Adj x)).card : ℝ) + 1) ∧
      (S.card : ℝ) ≤ T.card + t * I.card

def H2 : Prop :=
  ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 2 ≤ K ∧
    ∀ (d : ℕ) (G : SimpleGraph (Fin d × Fin d)) (T : Finset (Fin d × Fin d)),
      1 ≤ d → d * d ≤ 2 * T.card →
      (∀ x ∈ T, (d : ℝ) ^ (1 - δ) < ((T.filter (G.Adj x)).card : ℝ) + 1) →
      (∀ x y, G.Adj x y → x.1 ≠ y.1) →
      (∀ x y z, G.Adj x y → G.Adj x z → y.1 = z.1 → y = z) →
      (∀ x y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z) →
      (∀ x y u v, x ≠ y → G.Adj x u → G.Adj x v → G.Adj y u → G.Adj y v → u = v) →
      ∃ I ⊆ T, G.IsIndepSet (I : Set (Fin d × Fin d)) ∧
        (d : ℝ) ^ (1 + δ) ≤ K * I.card

lemma peel (V : Type) (G : SimpleGraph V) (S : Finset V) (t : ℝ) :
    ∃ I T : Finset V, I ⊆ S ∧ T ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
      (∀ x ∈ T, t < ((T.filter (G.Adj x)).card : ℝ) + 1) ∧
      (S.card : ℝ) ≤ T.card + t * I.card := by
  classical
  by_cases h : ∀ x ∈ S, t < ((S.filter (G.Adj x)).card : ℝ) + 1
  · exact ⟨∅, S, by simp, le_rfl, by simp, h, by simp⟩
  push Not at h
  obtain ⟨x, hx, small⟩ := h
  let B := insert x (S.filter (G.Adj x))
  let U := S \ B
  have xb : x ∈ B := Finset.mem_insert_self _ _
  have sub : U ⊆ S := Finset.sdiff_subset
  have xu : x ∉ U := fun h => (Finset.mem_sdiff.mp h).2 xb
  have lt : U.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨sub, fun eq => xu (eq ▸ hx)⟩)
  obtain ⟨I,T,iS,tS,ind,dense,card⟩ := peel V G U t
  refine ⟨insert x I, T, Finset.insert_subset hx (iS.trans sub), tS.trans sub, ?_, dense, ?_⟩
  · rw [Finset.coe_insert, isIndepSet_iff, Set.pairwise_insert_of_notMem
      (show x ∉ (I : Set V) from fun e => xu (iS e))]
    refine ⟨ind, ?_⟩
    intro y hy
    have mem := Finset.mem_sdiff.mp (iS hy)
    have no : ¬ G.Adj x y := fun e =>
      mem.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem.1, e⟩))
    exact ⟨no, fun e => no e.symm⟩
  · have count : S.card ≤ U.card + B.card := Finset.card_le_card_sdiff_add_card
    have cost : B.card ≤ (S.filter (G.Adj x)).card + 1 := Finset.card_insert_le _ _
    rw [Finset.card_insert_of_notMem (fun h => xu (iS h))]
    push_cast
    have a : (S.card : ℝ) ≤ U.card + (B.card : ℝ) := by exact_mod_cast count
    have b : (B.card : ℝ) ≤ ((S.filter (G.Adj x)).card : ℝ) + 1 := by exact_mod_cast cost
    linarith
termination_by S.card

theorem greedy : H1 := peel

variable {V : Type}

private lemma four_cycle (G : SimpleGraph V) {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : (cycleGraph 4).IsContained G := by
  let f : Fin 4 → V := fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  have ne₁ := ab.ne
  have ne₂ := bc.ne
  have ne₃ := cd.ne
  have ne₄ := da.ne
  exact ⟨⟨⟨f,by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | exact ab | exact bc | exact cd | exact da
      | exact ab.symm | exact bc.symm | exact cd.symm | exact da.symm
      | exfalso; revert e; decide⟩,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]⟩⟩

private lemma no_second (G : SimpleGraph V) (free : ¬ (cycleGraph 4).IsContained G)
    {v x y z : V} (vy : G.Adj v y) (vz : G.Adj v z) (xv : x ≠ v)
    (xy : G.Adj x y) (xz : G.Adj x z) : y = z := by
  by_contra ne
  exact free (four_cycle G xy vy.symm vz xz.symm xv ne)

private lemma indep_lt (G : SimpleGraph V) (n : ℕ)
    (free : ¬ (completeGraph (Fin n)).IsContained Gᶜ) (I : Finset V)
    (hi : G.IsIndepSet (I : Set V)) : I.card < n := by
  by_contra! h
  obtain ⟨J,sub,card⟩ := Finset.exists_subset_card_eq h
  apply free
  apply ((Gᶜ).not_cliqueFree_iff_top_isContained n).mp
  intro cf
  rw [← isClique_compl] at hi
  exact cf J ⟨SimpleGraph.IsClique.subset sub hi,card⟩

private lemma select (U : Finset V) (d : ℕ) (enough : d ≤ U.card) :
    ∃ f : Fin d → V, Function.Injective f ∧ ∀ i, f i ∈ U := by
  obtain ⟨B, sub, eq⟩ := Finset.exists_subset_card_eq enough
  let e := (Finset.equivFinOfCardEq eq).symm
  exact ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h),
    fun i => sub (e i).property⟩

private lemma array (G : SimpleGraph V) (S : Finset V) (r : V) (hr : r ∈ S)
    (d : ℕ) (deg : ∀ x ∈ S, d + 1 ≤ (S.filter (G.Adj x)).card)
    (free : ¬ (cycleGraph 4).IsContained G) (tri : ∀ B ⊆ S, ¬ G.IsNClique 3 B) :
    ∃ f : Fin d × Fin d → V, Function.Injective f ∧
      (∀ x y, G.Adj (f x) (f y) → x.1 ≠ y.1) ∧
      (∀ x y z, G.Adj (f x) (f y) → G.Adj (f x) (f z) → y.1 = z.1 → y = z) ∧
      (∀ x y z, G.Adj (f x) (f y) → G.Adj (f x) (f z) → ¬ G.Adj (f y) (f z)) := by
  classical
  have nt (a b c : V) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (ab : G.Adj a b) (ac : G.Adj a c) : ¬ G.Adj b c := by
    intro bc
    exact tri {a,b,c} (Finset.insert_subset ha (Finset.insert_subset hb
      (Finset.singleton_subset_iff.mpr hc))) (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  obtain ⟨p, pinj, hp⟩ := select (S.filter (G.Adj r)) d
    ((Nat.le_succ d).trans (deg r hr))
  have ps (i : Fin d) := (Finset.mem_filter.mp (hp i)).1
  have rp (i : Fin d) := (Finset.mem_filter.mp (hp i)).2
  have children (i : Fin d) : ∃ g : Fin d → V, Function.Injective g ∧
      ∀ j, g j ∈ (S.filter (G.Adj (p i))).erase r := by
    apply select
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hr, (rp i).symm⟩)]
    have := deg _ (ps i)
    omega
  choose g gi hg using children
  let f : Fin d × Fin d → V := fun x => g x.1 x.2
  have nr (x : Fin d × Fin d) : f x ≠ r := (Finset.mem_erase.mp (hg x.1 x.2)).1
  have fs (x : Fin d × Fin d) : f x ∈ S :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp (hg x.1 x.2)).2).1
  have pf (x : Fin d × Fin d) : G.Adj (p x.1) (f x) :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp (hg x.1 x.2)).2).2
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have edge : G.Adj (p k) (f (i,j)) := eq.symm ▸ pf (k,l)
    have same : i = k := pinj (no_second G free (rp i) (rp k) (nr (i,j))
      (pf (i,j)).symm edge.symm)
    subst k
    exact Prod.ext rfl (gi i eq)
  have away (x : Fin d × Fin d) (i : Fin d) : f x ≠ p i := by
    intro e
    apply nt _ _ _ hr (ps x.1) (ps i) (rp x.1) (rp i)
    rw [← e]
    exact pf x
  refine ⟨f, inj, ?_, ?_, fun x y z => nt _ _ _ (fs x) (fs y) (fs z)⟩
  · intro x y edge eq
    have py : G.Adj (p x.1) (f y) := by rw [eq]; exact pf y
    exact nt _ _ _ (ps _) (fs x) (fs y) (pf x) py edge
  · intro x y z xy xz eq
    have pz : G.Adj (p y.1) (f z) := by rw [eq]; exact pf z
    exact inj (no_second G free (pf y) pz (away x _) xy xz)

private lemma degree_gain : H1 → H2 →
    ∃ δ K : ℝ, 0 < δ ∧ 2 ≤ K ∧
      ∀ (n m d : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)),
        1 ≤ d → S.Nonempty → (∀ x ∈ S, d + 1 ≤ (S.filter (G.Adj x)).card) →
        ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
        (∀ B ⊆ S, ¬ G.IsNClique 3 B) → (d : ℝ) ^ (1 + δ) ≤ K * n := by
  rintro remove ⟨δ,K,hδ,_,hK,gain⟩
  refine ⟨δ,K,hδ,hK,?_⟩
  rintro n m d G S hd ⟨r,hr⟩ deg free ind tri
  obtain ⟨f, inj, rows, matching, nt⟩ := array G S r hr d deg free tri
  let L := G.comap f
  have bound (I : Finset (Fin d × Fin d)) (hi : L.IsIndepSet (I : Set (Fin d × Fin d))) :
      (I.card : ℝ) ≤ n := by
    have small : I.card < n := by
      rw [← Finset.card_image_of_injective I inj]
      apply indep_lt G n ind
      intro a ha b hb ne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact hi hx hy (fun eq => ne (congrArg f eq))
    exact_mod_cast small.le
  let t := (d : ℝ) ^ (1 - δ)
  obtain ⟨I,T,_,_,hi,dense,cost⟩ := remove _ L Finset.univ t
  by_cases many : d * d ≤ 2 * T.card
  · have unique (x y u v : Fin d × Fin d) (ne : x ≠ y)
        (xu : L.Adj x u) (xv : L.Adj x v) (yu : L.Adj y u) (yv : L.Adj y v) : u = v :=
      inj (no_second G free yu yv (fun e => ne (inj e)) xu xv)
    obtain ⟨J,_,hj,big⟩ := gain d L T hd many dense rows matching nt unique
    exact big.trans (mul_le_mul_of_nonneg_left (bound J hj) (by linarith))
  · have pos : 0 < (d : ℝ) := by exact_mod_cast hd
    have tp : 0 < t := Real.rpow_pos_of_pos pos _
    have count : 2 * (T.card : ℝ) < (d : ℝ) * d := by exact_mod_cast lt_of_not_ge many
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at cost
    have key : t * (d : ℝ) ^ (1 + δ) = (d : ℝ) * d := by
      dsimp [t]
      rw [← Real.rpow_add pos, show 1 - δ + (1 + δ) = (2 : ℝ) by ring, Real.rpow_two, sq]
    have cheap : (d : ℝ) ^ (1 + δ) ≤ 2 * (I.card : ℝ) := by
      apply le_of_mul_le_mul_left _ tp
      rw [key]
      linarith
    exact cheap.trans (mul_le_mul hK (bound I hi) (Nat.cast_nonneg _) (by linarith))

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1.H1 := by
  intro h1 h2
  obtain ⟨δ,K,hδ,hK,gain⟩ := degree_gain h1 h2
  let q := (1 + δ)⁻¹
  have qp : 0 < q := inv_pos.mpr (by linarith)
  have qu : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have kp : 0 < K := by linarith
  refine ⟨1 - q,16 * (K + 2),by linarith,by linarith,by linarith,?_⟩
  intro n m G S hn free ind window tri
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have np : (0 : ℝ) ≤ n := by linarith
  have nq : 1 ≤ (n : ℝ) ^ q := Real.one_le_rpow n1 qp.le
  rcases S.eq_empty_or_nonempty with empty | nonempty
  · rw [empty, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨r,hr,low⟩ := Finset.exists_min_image S
    (fun x => (S.filter (G.Adj x)).card) nonempty
  let D := (S.filter (G.Adj r)).card
  let d := D - 1
  have cap : (d : ℝ) ≤ K * (n : ℝ) ^ q := by
    by_cases hd : 1 ≤ d
    · have deg (x : Fin m) (hx : x ∈ S) : d + 1 ≤ (S.filter (G.Adj x)).card := by
        have h : D ≤ (S.filter (G.Adj x)).card := low x hx
        omega
      have h := gain n m d G S hd nonempty deg free ind tri
      calc
        (d : ℝ) = ((d : ℝ) ^ (1 + δ)) ^ q :=
          (Real.rpow_rpow_inv (Nat.cast_nonneg _) (show 1 + δ ≠ 0 by linarith)).symm
        _ ≤ (K * (n : ℝ)) ^ q := Real.rpow_le_rpow (by positivity) h qp.le
        _ = K ^ q * (n : ℝ) ^ q := Real.mul_rpow kp.le np
        _ ≤ K * (n : ℝ) ^ q := by
          have kq := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ K by linarith) qu.le
          rw [Real.rpow_one] at kq
          exact mul_le_mul_of_nonneg_right kq (by linarith)
    · rw [show d = 0 by omega, Nat.cast_zero]
      positivity
  have size : (S.card : ℝ) ≤ 16 * (n : ℝ) * ((D : ℝ) + 1) := by
    exact_mod_cast (window r hr).1
  have shift : (D : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (show D ≤ d + 1 by omega)
  calc
    (S.card : ℝ) ≤ 16 * (n : ℝ) * ((K + 2) * (n : ℝ) ^ q) :=
      size.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = 16 * (K + 2) * (n : ℝ) ^ (2 - (1 - q)) := by
      rw [show 2 - (1 - q) = 1 + q by ring, Real.rpow_add (by linarith : (0 : ℝ) < n),
        Real.rpow_one]
      ring

end OMA.R_Erdos159_erdos_159_R1_H1_R3
