import OMAStatements.S_mo_115849

/-! The counterexample to https://mathoverflow.net/questions/115849
uses the four indicators in the earlier formal disproof by @MMexicann. -/

open OMA.S_mo_115849

namespace OMA.Levinson

private theorem vectorFourThree {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private theorem vectorFiveTwo {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 2 = c := rfl

private theorem vectorFiveThree {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl

def A : Finset (Fin 5) := {0, 1}
def B : Finset (Fin 5) := {2, 3}
def C : Finset (Fin 5) := {0, 2}
def D : Finset (Fin 5) := {1, 3}

def S : Finset (Finset (Fin 5)) := {A, B}
def SC : Finset (Finset (Fin 5)) := insert C S
def SD : Finset (Finset (Fin 5)) := insert D S
def SCD : Finset (Finset (Fin 5)) := insert C SD

noncomputable def probe (k : Fin 3) : levinsonSimplex 5 :=
  ⟨![![1 / 100, 1 / 100, 1 / 100, 1 / 100, 71 / 100],
      ![1 / 10, 1 / 100, 1 / 10, 1 / 100, 53 / 100],
      ![1 / 100, 1 / 10, 1 / 100, 1 / 10, 53 / 100]] k,
    by
      constructor
      · intro i
        fin_cases k <;> fin_cases i <;> norm_num [Fin.ext_iff]
      · fin_cases k <;> norm_num [Fin.sum_univ_succ]⟩

noncomputable abbrev small := probe 0
noncomputable abbrev probeC := probe 1
noncomputable abbrev probeD := probe 2

theorem feasible {T : Finset (Finset (Fin 5))} (hT : T ⊆ SCD) :
    levinsonIndicator T ∈ levinsonFeasible 5 := by
  refine ⟨T, ?_, ⟨small, ?_⟩, rfl⟩
  · have hcard : ∀ E ∈ SCD, E.card = 2 := by decide +kernel
    intro E hE F hF hsub
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard E (hT hE), hcard F (hT hF)])
  · have hall : ∀ E ∈ SCD, levinsonFacet E small := by
      norm_num [SCD, SD, S, A, B, C, D, levinsonFacet, small, probe, Fin.sum_univ_succ,
        Finset.forall_mem_insert, Finset.sum_insert, Fin.ext_iff, vectorFiveTwo, vectorFiveThree]
    classical
    have h : ∀ E ∈ T, levinsonFacet E small := fun E hE => hall E (hT hE)
    unfold levinsonIndicator
    rw [if_pos h]

theorem balance_facets {x : levinsonSimplex 5} (hA : levinsonFacet A x)
    (hB : levinsonFacet B x) : levinsonFacet C x ∨ levinsonFacet D x := by
  by_contra! hn
  simp [levinsonFacet, A, B, C, D, Finset.sum_insert, Fin.ext_iff] at hA hB hn
  linarith [hn.1, hn.2]

open Classical in
theorem indicator_insert (E : Finset (Fin 5)) (T : Finset (Finset (Fin 5)))
    (x : levinsonSimplex 5) :
    levinsonIndicator (insert E T) x =
      if levinsonFacet E x then levinsonIndicator T x else 0 := by
  by_cases hE : levinsonFacet E x <;> simp [levinsonIndicator, hE]

/-- Inclusion-exclusion gives a relation because C or D holds wherever S holds. -/
theorem relation (x : levinsonSimplex 5) :
    levinsonIndicator S x - levinsonIndicator SC x - levinsonIndicator SD x +
      levinsonIndicator SCD x = 0 := by
  simp only [SC, SD, SCD, indicator_insert]
  by_cases hC : levinsonFacet C x <;> by_cases hD : levinsonFacet D x <;> simp [hC, hD]
  have hS : ¬ ∀ E ∈ S, levinsonFacet E x := by
    intro hs
    exact (balance_facets (hs A (by simp [S])) (hs B (by simp [S]))).elim hC hD
  simp [levinsonIndicator, hS]

noncomputable def family : Fin 4 → levinsonFeasible 5 :=
  ![⟨levinsonIndicator S, feasible (by decide +kernel)⟩,
    ⟨levinsonIndicator SC, feasible (by decide +kernel)⟩,
    ⟨levinsonIndicator SD, feasible (by decide +kernel)⟩,
    ⟨levinsonIndicator SCD, feasible (by decide +kernel)⟩]

theorem probe_values (i : Fin 4) :
    (family i).val probeC = (![1, 0, 1, 0] : Fin 4 → ℂ) i ∧
    (family i).val probeD = (![1, 1, 0, 0] : Fin 4 → ℂ) i := by
  fin_cases i <;>
    norm_num [family, levinsonIndicator, levinsonFacet, SCD, SC, SD, S, A, B, C, D,
      probeC, probeD, probe, -Matrix.cons_val', Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, vectorFourThree, Fin.sum_univ_succ,
      Finset.forall_mem_insert,
      Finset.sum_insert, Fin.ext_iff, vectorFiveTwo, vectorFiveThree]

theorem family_injective : Function.Injective family := by
  intro i j he
  have hC := congrArg (fun f : levinsonFeasible 5 => f.val probeC) he
  have hD := congrArg (fun f : levinsonFeasible 5 => f.val probeD) he
  change (family i).val probeC = (family j).val probeC at hC
  change (family i).val probeD = (family j).val probeD at hD
  rw [(probe_values i).1, (probe_values j).1] at hC
  rw [(probe_values i).2, (probe_values j).2] at hD
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff] at hC <;>
    norm_num [Fin.ext_iff] at hD <;> norm_num [Fin.ext_iff]

end OMA.Levinson

/- The sharp bound from #183912, extending the counterexample from #40354.
The rescaling argument is shared with #331358. Only the forward direction
for nonempty feasible families is needed to find an unused coordinate. -/
open OMA.S_mo_115849 Finset
namespace OMA.LevinsonSharp
variable {n : ℕ}
theorem point (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (ht : 4 < ∑ i, w i) :
    ∃ x : levinsonSimplex n, ∀ A, levinsonFacet A x ↔ ∑ i ∈ A, w i < 1 := by
  let d := 2 * ((∑ i, w i) - 2)
  have hd : 0 < d := by unfold d; linarith
  refine ⟨⟨fun i => w i / d, fun i => div_pos (hw i) hd, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, div_lt_one hd]
    unfold d
    linarith
  intro A
  change 1 / 2 < (∑ i, w i / d) - 2 * ∑ i ∈ A, w i / d ↔ _
  rw [← sum_div, ← sum_div, ← mul_div_assoc, ← sub_div, lt_div_iff₀ hd]
  unfold d
  constructor <;> intro h <;> linarith

set_option maxHeartbeats 500000

/-- Exact threshold models on up to three used vertices. The eight labelled
edge patterns below are considered after excluding a filled triangle. -/
theorem table (P : Finset (Fin n) → Prop) (U : Finset (Fin n))
    (hc : U.card ≤ 3) (he : P ∅) (hs : ∀ i ∈ U, P {i})
    (hd : ∀ A B, A ⊆ B → P B → P A) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧
      ∀ A ∈ U.powerset, (∑ i ∈ A, w i) < 1 ↔ P A := by
  classical
  have casesU : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 := by omega
  rcases casesU with h | h | h | h
  · have := card_eq_zero.mp h
    subst U
    exact ⟨fun _ => 1, fun _ => zero_lt_one, by simp [he]⟩
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    exact ⟨fun _ => 1/2, fun _ => by norm_num, by
      norm_num [he, hs a (by simp)]⟩
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    by_cases e : P {a,b}
    · refine ⟨fun _ => 1/4, fun _ => by norm_num, ?_⟩
      simp only [powerset_insert, forall_mem_union, forall_mem_image]
      norm_num [he, ha, hb, e, hab]
    · refine ⟨fun _ => 3/5, fun _ => by norm_num, ?_⟩
      simp only [powerset_insert, forall_mem_union, forall_mem_image]
      norm_num [he, ha, hb, e, hab]
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h
  have ha := hs a (by simp)
  have hb := hs b (by simp)
  have hz := hs c (by simp)
  by_cases t : P {a,b,c}
  · refine ⟨fun _ => 1/4, fun _ => by norm_num, ?_⟩
    have e := hd {a,b} _ (by simp) t
    have f := hd {a,c} _ (by simp) t
    have g := hd {b,c} _ (by simp) t
    simp only [powerset_insert, forall_mem_union, forall_mem_image]
    norm_num [he, ha, hb, hz,
      e, f, g, t, hab, hac, hbc]
  by_cases e : P {a,b} <;> by_cases f : P {a,c} <;> by_cases g : P {b,c}
  · refine ⟨fun i => if i = a then 4/10 else if i = b then 4/10 else 4/10,
      fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [powerset_insert, forall_mem_union, forall_mem_image]
    norm_num [he, ha, hb, hz,
      e, f, g, t, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · refine ⟨fun i => if i = a then 2/10 else if i = b then 6/10 else 6/10,
      fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [powerset_insert, forall_mem_union, forall_mem_image]
    norm_num [he, ha, hb, hz,
      e, f, g, t, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · refine ⟨fun i => if i = a then 6/10 else if i = b then 2/10 else 6/10,
      fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [powerset_insert, forall_mem_union, forall_mem_image]
    norm_num [he, ha, hb, hz,
      e, f, g, t, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · refine ⟨fun i => if i = a then 4/10 else if i = b then 4/10 else 7/10,
      fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [powerset_insert, forall_mem_union, forall_mem_image]
    norm_num [he, ha, hb, hz,
      e, f, g, t, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · refine ⟨fun i => if i = a then 6/10 else if i = b then 6/10 else 2/10,
      fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [powerset_insert, forall_mem_union, forall_mem_image]
    norm_num [he, ha, hb, hz,
      e, f, g, t, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · refine ⟨fun i => if i = a then 4/10 else if i = b then 7/10 else 4/10,
      fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [powerset_insert, forall_mem_union, forall_mem_image]
    norm_num [he, ha, hb, hz,
      e, f, g, t, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · refine ⟨fun i => if i = a then 7/10 else if i = b then 4/10 else 4/10,
      fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [powerset_insert, forall_mem_union, forall_mem_image]
    norm_num [he, ha, hb, hz,
      e, f, g, t, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · refine ⟨fun i => if i = a then 6/10 else if i = b then 6/10 else 6/10,
      fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [powerset_insert, forall_mem_union, forall_mem_image]
    norm_num [he, ha, hb, hz,
      e, f, g, t, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

open Classical in
noncomputable def faces (S : Finset (Finset (Fin n))) :=
  univ.filter fun A => ∃ B ∈ S, A ⊆ B

@[simp] theorem mem_faces {S : Finset (Finset (Fin n))} {A} :
    A ∈ faces S ↔ ∃ B ∈ S, A ⊆ B := by simp [faces]

theorem down {S : Finset (Finset (Fin n))} {A B} (h : A ⊆ B)
    (hb : B ∈ faces S) : A ∈ faces S := by
  obtain ⟨C,hc,hbc⟩ := mem_faces.mp hb
  exact mem_faces.mpr ⟨C,hc,h.trans hbc⟩

/-- Realize the entire downward closure, with no accidental extra faces. -/
theorem realize (hn : 0 < n) (hl : n ≤ 4) (S : Finset (Finset (Fin n)))
    (hf : ∃ x, levinsonIndicator S x = 1) :
    ∃ x : levinsonSimplex n, ∀ A, levinsonFacet A x ↔ A ∈ faces S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨B,hB⟩
  · let r : ℝ := 1 / (4 * n)
    have hr : 0 < r := by unfold r; positivity
    have ht : (∑ _ : Fin n, r) = 1/4 := by
      simp [r]
      field_simp
    refine ⟨⟨fun _ => r, fun _ => hr, by linarith⟩, ?_⟩
    intro A
    simp only [levinsonFacet, ht, mem_faces, notMem_empty, false_and, exists_false,
      iff_false]
    linarith [sum_nonneg (s := A) (f := fun _ => r) (fun i _ => hr.le)]
  obtain ⟨x,hx⟩ := hf
  simp [levinsonIndicator] at hx
  have weights : ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ 4 < ∑ i, v i ∧
      ∀ A ∈ S, ∑ i ∈ A, v i < 1 := by
    let t := ∑ i, x.val i
    have ht : t < 1 := x.property.2
    have hp : 0 < t - 1/2 := by
      have h : 1/2 < t - 2 * ∑ i ∈ B, x.val i := hx B hB
      linarith [Finset.sum_nonneg (s := B) (f := x.val) (fun i _ => (x.property.1 i).le)]
    refine ⟨fun i => 2 * x.val i / (t - 1/2),
      fun i => div_pos (mul_pos (by norm_num) (x.property.1 i)) hp, ?_, ?_⟩
    · rw [← Finset.sum_div, ← Finset.mul_sum, lt_div_iff₀ hp]
      change 4 * (t - 1/2) < 2 * t
      linarith
    intro B hb
    rw [← Finset.sum_div, ← Finset.mul_sum, div_lt_one hp]
    have h : 1/2 < t - 2 * ∑ i ∈ B, x.val i := hx B hb
    linarith
  obtain ⟨v,hv,hv4,hvS⟩ := weights
  let U := univ.filter fun i : Fin n => ({i} : Finset (Fin n)) ∈ faces S
  have hu (i : Fin n) : i ∈ U ↔ ({i} : Finset (Fin n)) ∈ faces S := by simp [U]
  have spare : ∃ i, i ∉ U := by
    by_contra! hall
    have hv1 (i : Fin n) : v i ≤ 1 := by
      obtain ⟨C,hc,hi⟩ := mem_faces.mp ((hu i).mp (hall i))
      exact (single_le_sum (f := v) (fun j _ => (hv j).le)
        (singleton_subset_iff.mp hi)).trans (hvS C hc).le
    have h := sum_le_sum (s := univ) (fun i _ => hv1 i)
    simp at h
    have h4 : (n : ℝ) ≤ 4 := by exact_mod_cast hl
    linarith
  obtain ⟨j,hj⟩ := spare
  have hc : U.card ≤ 3 := by
    have hh := card_lt_card (show U ⊂ univ from
      ⟨subset_univ _, fun h => hj (h (mem_univ j))⟩)
    simp at hh
    omega
  obtain ⟨w,hw,hwU⟩ := table (fun A => A ∈ faces S) U hc
    (mem_faces.mpr ⟨B,hB,empty_subset _⟩) (fun i => (hu i).mp) (fun _ _ => down)
  let z := fun i => if i ∈ U then w i else (5 : ℝ)
  have hz (i) : 0 < z i := by unfold z; split <;> first | exact hw i | norm_num
  have big (A : Finset (Fin n)) (i) (hi : i ∈ A) (ho : i ∉ U) :
      5 ≤ ∑ k ∈ A, z k := by
    simpa [z,ho] using (single_le_sum (f := z) (fun k _ => (hz k).le) hi)
  obtain ⟨y,hy⟩ := point z hz (by linarith [big univ j (mem_univ _) hj])
  refine ⟨y, fun A => (hy A).trans ?_⟩
  by_cases ha : A ⊆ U
  · rw [sum_congr rfl (show ∀ i ∈ A, z i = w i from fun i hi => if_pos (ha hi))]
    exact hwU A (mem_powerset.mpr ha)
  obtain ⟨i,hi,ho⟩ := not_subset.mp ha
  exact iff_of_false (by linarith [big A i hi ho])
    (fun h => ho ((hu i).mpr (down (singleton_subset_iff.mpr hi) h)))

/-- Triangular evaluation by inclusion. In a putative dependence, select
a term of minimum face count among the nonzero coefficients. -/
theorem small (hn : 0 < n) (hl : n ≤ 4) : LinearIndepOn ℂ id (levinsonFeasible n) := by
  classical
  have rep (i : levinsonFeasible n) :
      ∃ S, (∃ x, levinsonIndicator S x = 1) ∧ i.val = levinsonIndicator S := by
    obtain ⟨S,_,hf,hi⟩ := i.property
    exact ⟨S,hf,hi⟩
  choose S hf hi using rep
  choose x hx using fun i => realize hn hl (S i) (hf i)
  let K := fun i => faces (S i)
  have test (i : levinsonFeasible n) (y : levinsonSimplex n) :
      i.val y = if ∀ A ∈ K i, levinsonFacet A y then 1 else 0 := by
    rw [hi i]
    unfold levinsonIndicator
    have eq : (∀ A ∈ S i, levinsonFacet A y) ↔ ∀ A ∈ K i, levinsonFacet A y := by
      constructor
      · intro h A ha
        obtain ⟨B,hb,hab⟩ := mem_faces.mp ha
        have hle := sum_le_sum_of_subset_of_nonneg hab
          (fun j _ _ => (y.property.1 j).le)
        unfold levinsonFacet at *
        linarith [h B hb]
      exact fun h A ha => h A (mem_faces.mpr ⟨A,ha,Subset.rfl⟩)
    simp only [eq]
  have ev (i j) : (i : levinsonFeasible n).val (x j) = if K i ⊆ K j then 1 else 0 := by
    rw [test]
    have eq : (∀ A ∈ K i, levinsonFacet A (x j)) ↔ K i ⊆ K j :=
      ⟨fun h A ha => (hx j A).mp (h A ha), fun h A ha => (hx j A).mpr (h ha)⟩
    simp only [eq]
  apply linearIndependent_iff'.2
  intro s c h i hi'
  by_contra hnz
  let t := s.filter fun j => c j ≠ 0
  obtain ⟨j,hj,hmin⟩ := exists_min_image t (fun k => (K k).card)
    ⟨i,mem_filter.mpr ⟨hi',hnz⟩⟩
  obtain ⟨hjs,hjc⟩ := mem_filter.mp hj
  have he := congrFun h (x j)
  change (∑ k ∈ s, c k • (k : levinsonFeasible n).val) (x j) = (0 : ℂ) at he
  rw [sum_apply, sum_eq_single_of_mem j hjs] at he
  · simp [ev] at he
    exact hjc he
  intro k hk hkj
  by_cases hc : c k = 0
  · simp [hc]
  have no : ¬ K k ⊆ K j := by
    intro hsub
    have eq := eq_of_subset_of_card_le hsub (hmin k (mem_filter.mpr ⟨hk,hc⟩))
    apply hkj
    apply Subtype.ext
    funext y
    rw [test k, test j, eq]
  simp [ev,no]

set_option maxHeartbeats 800000
/-- Extend the four-product relation to all larger dimensions by assigning
weight five to each coordinate outside the first four. -/
theorem large (hn : 5 ≤ n) : ¬ LinearIndepOn ℂ id (levinsonFeasible n) := by
  classical
  intro h
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  let e : Fin n := ⟨4,by omega⟩
  let A : Finset (Fin n) := {a,b}
  let B : Finset (Fin n) := {c,d}
  let C : Finset (Fin n) := {a,c}
  let D : Finset (Fin n) := {b,d}
  let S := ({A,B} : Finset _)
  let SC := insert C S
  let SD := insert D S
  let F := insert C SD
  have probe (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hlt : r+s < 1) :
      ∃ x, levinsonFacet A x ∧ levinsonFacet B x ∧
        (levinsonFacet C x ↔ r+r < 1) ∧ (levinsonFacet D x ↔ s+s < 1) := by
    let w := fun i : Fin n => if i = a ∨ i = c then r else if i = b ∨ i = d then s else 5
    have hw (i) : 0 < w i := by unfold w; split_ifs <;> positivity
    have ht := single_le_sum (f := w) (fun i _ => (hw i).le) (mem_univ e)
    have he : w e = 5 := by norm_num [w,a,b,c,d,e,Fin.ext_iff]
    obtain ⟨x,hx⟩ := point w hw (by linarith)
    refine ⟨x, ?_⟩
    simp [hx,A,B,C,D,w,a,b,c,d,Fin.ext_iff,hlt]
  obtain ⟨x,xa,xb,xc,xd⟩ := probe (1/5) (3/5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨y,ya,yb,yc,yd⟩ := probe (3/5) (1/5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z,za,zb,zc,zd⟩ := probe (1/5) (1/5) (by norm_num) (by norm_num) (by norm_num)
  norm_num at xc xd yc yd zc zd
  have feasible (T : Finset (Finset (Fin n))) (ht : T ⊆ F) :
      levinsonIndicator T ∈ levinsonFeasible n := by
    have hc : ∀ E ∈ F, E.card = 2 := by
      simp [F,SD,S,A,B,C,D,a,b,c,d,Fin.ext_iff]
    refine ⟨T,fun E he G hg hs => eq_of_subset_of_card_le hs
      (by rw [hc E (ht he),hc G (ht hg)]),⟨z,?_⟩,rfl⟩
    have hall : ∀ E ∈ F, levinsonFacet E z := by simp [F,SD,S,za,zb,zc,zd]
    exact if_pos (fun E he => hall E (ht he))
  let f : Fin 4 → levinsonFeasible n :=
    ![⟨levinsonIndicator S, feasible S (by unfold F SD; exact Subset.trans (subset_insert D S) (subset_insert C SD))⟩,
      ⟨levinsonIndicator SC, feasible SC (insert_subset_insert C (subset_insert _ _))⟩,
      ⟨levinsonIndicator SD, feasible SD (subset_insert _ _)⟩,
      ⟨levinsonIndicator F, feasible F Subset.rfl⟩]
  have vals (i : Fin 4) :
      (f i).val x = (![1,1,0,0] : Fin 4 → ℂ) i ∧
      (f i).val y = (![1,0,1,0] : Fin 4 → ℂ) i := by
    fin_cases i <;> norm_num [f,levinsonIndicator,F,SD,SC,S,xa,xb,xc,xd,ya,yb,yc,yd,
      forall_mem_insert, -Matrix.cons_val', Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have inj : Function.Injective f := by
    intro i j hij
    have hx := congrArg (fun g : levinsonFeasible n => g.val x) hij
    have hy := congrArg (fun g : levinsonFeasible n => g.val y) hij
    change (f i).val x = (f j).val x at hx
    change (f i).val y = (f j).val y at hy
    rw [(vals i).1,(vals j).1] at hx
    rw [(vals i).2,(vals j).2] at hy
    fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff] at hx <;>
      norm_num [Fin.ext_iff] at hy <;> norm_num [Fin.ext_iff]
  have rel (u : levinsonSimplex n) :
      levinsonIndicator S u - levinsonIndicator SC u - levinsonIndicator SD u +
      levinsonIndicator F u = 0 := by
    have bal (ha : levinsonFacet A u) (hb : levinsonFacet B u) :
        levinsonFacet C u ∨ levinsonFacet D u := by
      by_contra! hh
      simp [levinsonFacet,A,B,C,D,a,b,c,d,Fin.ext_iff] at ha hb hh
      linarith [hh.1,hh.2]
    by_cases ha : levinsonFacet A u <;> by_cases hb : levinsonFacet B u <;>
      simp [levinsonIndicator,F,SD,SC,S,ha,hb]
    rcases bal ha hb with hc | hd
    · by_cases hd : levinsonFacet D u <;> simp [hc,hd]
    · by_cases hc : levinsonFacet C u <;> simp [hc,hd]
  have hi : LinearIndependent ℂ (fun i => (f i).val) := h.comp f inj
  let coeff : Fin 4 → ℂ := ![1,-1,-1,1]
  have hsum : ∑ i, coeff i • (f i).val = 0 := by
    funext u
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    change 1 * levinsonIndicator S u +
      ((-1) * levinsonIndicator SC u +
        ((-1) * levinsonIndicator SD u + 1 * levinsonIndicator F u)) = 0
    linear_combination rel u
  have hc := (linearIndependent_iff'.1 hi) univ coeff hsum 0 (mem_univ 0)
  norm_num [coeff] at hc
end OMA.LevinsonSharp

/-- The sharp dimension cutoff for distinct nonzero indicators. -/
theorem OMA.S_mo_115849.sharp_dimension {n : ℕ} (hn : 0 < n) :
    LinearIndepOn ℂ id (levinsonFeasible n) ↔ n ≤ 4 :=
  ⟨fun h => by by_contra hl; exact OMA.LevinsonSharp.large (by omega : 5 ≤ n) h, OMA.LevinsonSharp.small hn⟩

open OMA.Levinson

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115849.main) := by
  intro h
  have hi : LinearIndependent ℂ (fun i => (family i).val) := (h 5).comp family family_injective
  let c : Fin 4 → ℂ := ![1, -1, -1, 1]
  have hsum : ∑ i, c i • (family i).val = 0 := by
    funext x
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    change 1 * levinsonIndicator S x +
      ((-1) * levinsonIndicator SC x +
        ((-1) * levinsonIndicator SD x + 1 * levinsonIndicator SCD x)) = 0
    linear_combination relation x
  have hc := (linearIndependent_iff'.1 hi) Finset.univ c hsum 0 (Finset.mem_univ 0)
  norm_num [c] at hc
