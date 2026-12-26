import OMAReductions.R_mo_444983_R1
import Mathlib

/-!
# Information in the first two deletion counts
Credit: @qtyan0721
We distinguish the two kinds of exposed cells: a horizontal gap of size at
least two, and a row length occurring at least twice. Each contributes
exactly one extra two-step path beyond ordered pairs of distinct corners.
The argument has no bound on the area or on the number of corners.
-/

namespace OMA.R_mo_444983_R1_H3_R2
open Finset YoungDiagram

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-444983.R1.H3.R1.lean (via LTS Wiki)
-- Adapted from the finite walk argument of @masmt555 and @Deldor14.
lemma walk_data (u : YoungDiagram → Finset YoungDiagram)
    (hu : ∀ D E, E ∈ u D ↔ E ≤ D ∧ D.cells.card = E.cells.card+1)
    (bound : ∀ D, (u D).card ≤ D.cells.card) :
    let g (D : YoungDiagram) (k : ℕ) :=
      {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
        c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
    (∀ D, g D 1 = (u D).card ∧ g D 2 = ∑ E ∈ u D, (u E).card) ∧
    (∀ n D E, D.cells.card=n → E.cells.card=n →
      Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g D)) =
      Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g E)) → ∀ k, g D k=g E k) := by
  classical
  intro g
  let W (x : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram // c 0=x ∧ ∀ i : Fin k, c i.succ ∈ u (c i.castSucc)}
  let split (x : YoungDiagram) (k : ℕ) :
      W x (k+1) ≃ (y : ↥(u x)) × W y.val k :=
    {
      toFun c := ⟨⟨c.val (Fin.succ 0), by
          have h := c.property.2 0
          simpa [c.property.1] using h⟩,
        ⟨Fin.tail c.val, rfl, fun i => c.property.2 i.succ⟩⟩
      invFun z := ⟨Fin.cons x z.2.val, Fin.cons_zero .., by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change z.2.val 0 ∈ u x
          rw [z.2.property.1]; exact z.1.property
        · exact z.2.property.2 j⟩
      left_inv c := by
        apply Subtype.ext; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact c.property.1.symm
        · rfl
      right_inv z := by
        rcases z with ⟨⟨y,hy⟩,⟨c,hyc,hc⟩⟩
        change c 0 = y at hyc
        subst y
        rfl }
  let zero (x : YoungDiagram) : W x 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => x, rfl, Fin.elim0⟩
      left_inv := by
        intro c; apply Subtype.ext; funext i; fin_cases i; exact c.property.1.symm
      right_inv := by intro; rfl }
  have fin (k : ℕ) (x : YoungDiagram) : Finite (W x k) := by
    induction k generalizing x with
    | zero => exact Finite.of_equiv Unit (zero x).symm
    | succ k ih =>
      let _ (y : ↥(u x)) : Finite (W y.val k) := ih _
      exact Finite.of_equiv _ (split x k).symm
  have eq (x : YoungDiagram) (k : ℕ) : g x k = Nat.card (W x k) := by
    unfold g W
    rw [← Nat.card_coe_set_eq]
    simp only [hu]
    rfl
  have base (x : YoungDiagram) : g x 0 = 1 := by
    rw [eq, Nat.card_congr (zero x)]; simp
  have step (x : YoungDiagram) (k : ℕ) : g x (k+1) = ∑ y ∈ u x, g y k := by
    let _ (y : ↥(u x)) : Finite (W y.val k) := fin _ _
    rw [eq, Nat.card_congr (split x k), Nat.card_sigma]
    simp only [eq]; exact Finset.sum_coe_sort (u x) (fun y => Nat.card (W y k))
  have first (x : YoungDiagram) : g x 1 = (u x).card := by
    simpa [base] using step x 0
  refine ⟨fun x => ⟨first x, by simpa only [first] using step x 1⟩, ?_⟩
  have bd (k : ℕ) (x : YoungDiagram) : g x k ≤ x.cells.card.factorial := by
    induction k generalizing x with
    | zero => rw [base]; exact Nat.factorial_pos _
    | succ k ih =>
      rw [step]
      cases sz : x.cells.card with
      | zero =>
        have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((bound x).trans_eq sz))
        simp [empty]
      | succ n =>
        calc
          _ ≤ ∑ _ ∈ u x, n.factorial := by
            apply sum_le_sum; intro y hy
            simpa only [show y.cells.card = n by have := ((hu x y).mp hy).2; omega] using ih y
          _ = (u x).card*n.factorial := by simp
          _ ≤ _ := by rw [Nat.factorial_succ]; exact Nat.mul_le_mul_right _ ((bound x).trans_eq sz)
  have above (k : ℕ) (x : YoungDiagram) (high : x.cells.card < k) : g x k = 0 := by
    induction k generalizing x with
    | zero => omega
    | succ k ih =>
      rw [step]; exact sum_eq_zero fun y hy => ih y (by have := ((hu x y).mp hy).2; omega)
  intro n D E hd he same
  have digit (X : YoungDiagram) (sz : X.cells.card=n) :
      ∀ a ∈ (List.range (n+1)).map (g X), a < n.factorial+2 := by
    intro a ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    have h := bd k X; rw [sz] at h; omega
  have digits := Nat.ofDigits_inj_of_len_eq (by omega : 1<n.factorial+2) (by simp)
    (digit D hd) (digit E he) same
  intro k
  by_cases hk : k ≤ n
  · exact List.map_inj_left.mp digits k (List.mem_range.mpr (by omega))
  · rw [above _ _ (by omega),above _ _ (by omega)]

lemma in_drops (D : YoungDiagram) (i : ℕ) :
    i ∈ (range (D.colLen 0)).filter (fun j => D.rowLen (j+1)<D.rowLen j) ↔
      D.rowLen (i+1)<D.rowLen i := by
  rw [mem_filter, mem_range, ← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  omega

-- Characterize the one-cell predecessors by the row whose last cell disappeared.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-444983.R1.H3.R1.lean (via LTS Wiki)
lemma row_step {D E : YoungDiagram} :
    E ≤ D ∧ D.cells.card = E.cells.card+1 ↔ ∃ i,
      D.rowLen (i+1)<D.rowLen i ∧ E.cells=D.cells.erase (i,D.rowLen i-1) := by
  classical
  constructor
  · intro step
    obtain ⟨le,sz⟩ := step
    have one : (D.cells \ E.cells).card=1 := by rw [card_sdiff_of_subset le,sz];omega
    obtain ⟨⟨i,j⟩,eq⟩ := card_eq_one.mp one
    have h := mem_sdiff.mp (show (i,j) ∈ D.cells \ E.cells by rw [eq];simp)
    have rest {z : ℕ×ℕ} (hz : z∈D) (ne : z≠(i,j)) : z∈E := by
      by_contra absent
      exact ne (mem_singleton.mp (eq ▸ mem_sdiff.mpr ⟨hz,absent⟩))
    have top := mem_iff_lt_rowLen.mp h.1
    have right : ¬ j+1 < D.rowLen i := by
      intro yes;exact h.2 (E.up_left_mem (le_refl i) (Nat.le_succ j)
        (rest (mem_iff_lt_rowLen.mpr yes) (by simp)))
    have below : ¬ j < D.rowLen (i+1) := by
      intro yes;exact h.2 (E.up_left_mem (Nat.le_succ i) (le_refl j)
        (rest (mem_iff_lt_rowLen.mpr yes) (by simp)))
    refine ⟨i,by omega,?_⟩
    rw [show D.rowLen i-1=j by omega]
    ext z;rw [mem_erase]
    exact ⟨fun hz => ⟨fun e => h.2 (e ▸ hz),le hz⟩,fun hz => rest hz.2 hz.1⟩
  · rintro ⟨i,drop,eq⟩
    have hit : (i,D.rowLen i-1) ∈ D := mem_iff_lt_rowLen.mpr (by omega)
    exact ⟨cells_subset_iff.mp (eq ▸ erase_subset ..),by
      rw [eq,card_erase_of_mem hit];have := card_pos.mpr ⟨_,hit⟩;omega⟩

lemma can_erase (D : YoungDiagram) (i : ℕ) (hi : D.rowLen (i+1) < D.rowLen i) :
    ∃ E : YoungDiagram, E.cells=D.cells.erase (i,D.rowLen i-1) := by
  refine ⟨⟨_, ?_⟩,rfl⟩
  intro a b h hab
  obtain ⟨hne,ha⟩ := mem_erase.mp hab
  refine mem_erase.mpr ⟨?_, D.isLowerSet h ha⟩
  intro e
  subst b
  obtain ⟨r,c⟩ := a
  change i ≤ r ∧ D.rowLen i - 1 ≤ c at h
  have m := mem_iff_lt_rowLen.mp ha
  have e : r = i := by
    by_contra no
    have := D.rowLen_anti (i+1) r (by omega)
    omega
  subst r
  exact hne (Prod.ext rfl (by change c = _; omega))

lemma row_change {D E : YoungDiagram} {i : ℕ}
    (hi : D.rowLen (i+1)<D.rowLen i)
    (he : E.cells = D.cells.erase (i,D.rowLen i-1)) (k : ℕ) :
    E.rowLen k = if k=i then D.rowLen k-1 else D.rowLen k := by
  have heq (j : ℕ) : j < E.rowLen k ↔ (k,j) ≠ (i,D.rowLen i-1) ∧ j < D.rowLen k := by
    rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, ← mem_cells, he, mem_erase]; rfl
  have a := heq (E.rowLen k)
  have b := heq (D.rowLen k)
  have c := heq (D.rowLen k-1)
  split <;> rename_i h
  · subst k
    have ge : D.rowLen i-1 ≤ E.rowLen i := by
      by_contra! h
      exact (lt_irrefl _) (a.mpr ⟨by simp [h.ne],by omega⟩)
    have le : E.rowLen i ≤ D.rowLen i-1 := by
      by_contra! h
      exact (c.mp h).1 rfl
    exact le_antisymm le ge
  · simp only [Ne,Prod.mk.injEq] at a b
    omega

lemma corner_delta {D E : YoungDiagram} {i : ℕ}
    (hi : D.rowLen (i+1)<D.rowLen i)
    (he : E.cells = D.cells.erase (i,D.rowLen i-1)) :
    let r (X : YoungDiagram) := (range (X.colLen 0)).filter (fun j => X.rowLen (j+1)<X.rowLen j)
    (r E).card = (r D).card - 1 +
      (if D.rowLen (i+1)+1 < D.rowLen i then 1 else 0) +
      (if 0 < i ∧ D.rowLen (i-1)=D.rowLen i then 1 else 0) := by
  intro r
  let A := (r D).erase i
  let B := if D.rowLen (i+1)+1 < D.rowLen i then insert i A else A
  have hiD : i ∈ r D := (in_drops D i).mpr hi
  have bcard : B.card = (r D).card - 1 + (if D.rowLen (i+1)+1 < D.rowLen i then 1 else 0) := by
    unfold B A
    split <;> simp [card_erase_of_mem hiD]
  have parts : r E = if 0 < i ∧ D.rowLen (i-1)=D.rowLen i then insert (i-1) B else B := by
    ext j
    have h := D.rowLen_anti j (j+1) (by omega)
    have h' := row_change hi he j
    have h'' := row_change hi he (j+1)
    by_cases prev : j+1=i
    · subst i
      simp only [r, B, A, apply_ite (fun S : Finset ℕ => j ∈ S), mem_insert, mem_erase,
        in_drops, Nat.add_sub_cancel, Ne, Nat.succ_pos, true_and]
      rw [h'',h']; split_ifs <;> (try simp only [true_or, iff_true]) <;> omega
    · by_cases self : j=i
      · subst j
        simp only [r, B, A, apply_ite (fun S : Finset ℕ => i ∈ S), mem_insert, mem_erase, in_drops]
        rw [h'',h']; split_ifs <;> (try simp only [true_or, iff_true, or_true]) <;> omega
      · have aux : 0 < i → j ≠ i-1 := by omega
        simp only [r, B, A, apply_ite (fun S : Finset ℕ => j ∈ S), mem_insert, mem_erase, in_drops]
        rw [h'',h']; split_ifs <;> omega
  rw [parts, ← bcard]
  split
  · rename_i hp
    have miss : i-1 ∉ B := by
      have h : i-1 ∉ r D := by rw [show r D = _ from rfl, in_drops];rw [Nat.sub_add_cancel hp.1, hp.2];simp
      unfold B A
      split <;> simp [h,show i-1≠i by omega]
    rw [card_insert_of_notMem miss]
  · simp

set_option maxHeartbeats 800000 in
lemma boundary :
    let g (D : YoungDiagram) (k : ℕ) :=
      {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
        c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
    let r (D : YoungDiagram) := (range (D.colLen 0)).filter (fun i => D.rowLen (i+1)<D.rowLen i)
    (∀ D, g D 1 = (r D).card ∧ g D 2 = g D 1 * (g D 1 - 1) +
      ((r D).filter (fun i => D.rowLen (i+1)+1 < D.rowLen i)).card +
      ((r D).filter (fun i => 0 < i ∧ D.rowLen (i-1)=D.rowLen i)).card) ∧
    (∀ n D E, D.cells.card=n → E.cells.card=n →
      Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g D)) =
      Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g E)) → ∀ k, g D k=g E k) := by
  classical
  intro g r
  have existsCut (D : YoungDiagram) (i : ℕ) :
      ∃ E : YoungDiagram, i ∈ r D → E.cells=D.cells.erase (i,D.rowLen i-1) := by
    by_cases h : i ∈ r D
    · obtain ⟨E,e⟩ := can_erase D i ((in_drops D i).mp h)
      exact ⟨E,fun _ => e⟩
    · exact ⟨D,fun hi => (h hi).elim⟩
  choose cut hc using existsCut
  let u (D : YoungDiagram) := (r D).image (cut D)
  have inj (D : YoungDiagram) : Set.InjOn (cut D) (↑(r D)) := by
    intro i hi j hj eq
    have h := (in_drops D i).mp hi
    have a := congrArg YoungDiagram.cells eq
    rw [hc D i hi,hc D j hj] at a
    by_contra ne
    have hit : (i,D.rowLen i-1) ∈ D.cells.erase (j,D.rowLen j-1) :=
      mem_erase.mpr ⟨by simp [ne],mem_iff_lt_rowLen.mpr (by omega)⟩
    rw [← a] at hit
    exact notMem_erase _ _ hit
  have card (D : YoungDiagram) : (u D).card = (r D).card := card_image_of_injOn (inj D)
  have hu (D E : YoungDiagram) : E ∈ u D ↔ E ≤ D ∧ D.cells.card = E.cells.card+1 := by
    rw [row_step]
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact ⟨i,(in_drops D i).mp hi,hc D i hi⟩
    · rintro ⟨i,h,e⟩
      have hi := (in_drops D i).mpr h
      exact mem_image.mpr ⟨i,hi,YoungDiagram.ext ((hc D i hi).trans e.symm)⟩
  have bound (D : YoungDiagram) : (u D).card ≤ D.cells.card := by
    rw [card]
    apply (card_filter_le ..).trans
    rw [card_range, colLen_eq_card]
    exact card_le_card (filter_subset ..)
  obtain ⟨step,decode⟩ := walk_data u hu bound
  refine ⟨?_,decode⟩
  intro D
  have one : g D 1 = (r D).card := (step D).1.trans (card D)
  refine ⟨one,?_⟩
  have two : g D 2 = ∑ E ∈ u D, (u E).card := (step D).2
  rw [one, two]
  unfold u
  rw [sum_image (inj D)]
  calc
    _ = ∑ i ∈ r D, ((r D).card - 1 +
          (if D.rowLen (i+1)+1 < D.rowLen i then 1 else 0) +
          (if 0 < i ∧ D.rowLen (i-1)=D.rowLen i then 1 else 0)) := by
        apply sum_congr rfl; intro i hi
        exact (card (cut D i)).trans (corner_delta ((in_drops D i).mp hi) (hc D i hi))
    _ = _ := by simp [sum_add_distrib]

lemma rows_pos (D : YoungDiagram) (i : ℕ) : 0 < D.rowLen i ↔ i < D.colLen 0 := by
  rw [← mem_iff_lt_rowLen,mem_iff_lt_colLen]

lemma swap_count (D : YoungDiagram) :
    let g (X : YoungDiagram) (k : ℕ) :=
      {c : Fin (k+1) → YoungDiagram | c 0=X ∧ ∀ i : Fin k,
        c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
    ∀ k, g D k = g D.transpose k := by
  intro g k
  let P (X : YoungDiagram) := {c : Fin (k+1) → YoungDiagram | c 0=X ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}
  let f (c : Fin (k+1) → YoungDiagram) := fun i => (c i).transpose
  have inv (c) : f (f c) = c := by funext i; simp [f]
  have send (X) (c) (h : c ∈ P X) : f c ∈ P X.transpose := by
    refine ⟨congrArg YoungDiagram.transpose h.1, fun i => ⟨YoungDiagram.transpose_mono (h.2 i).1, ?_⟩⟩
    have size (Y : YoungDiagram) : Y.transpose.cells.card = Y.cells.card := by simp [transpose]
    simp only [f,size];exact (h.2 i).2
  change (P D).ncard = (P D.transpose).ncard
  refine Set.ncard_congr (fun c _ => f c) (send D) (fun a b _ _ he => ?_) ?_
  · exact (inv a).symm.trans ((congrArg f he).trans (inv b))
  · intro b hb
    exact ⟨f b,by simpa only [transpose_transpose] using send _ b hb, inv b⟩

lemma strict_side (D : YoungDiagram)
    (low : let r := (range (D.colLen 0)).filter (fun i => D.rowLen (i+1) < D.rowLen i)
           ((r.filter (fun i => D.rowLen (i+1)+1 < D.rowLen i)).card +
            (r.filter (fun i => 0 < i ∧ D.rowLen (i-1)=D.rowLen i)).card ≤ 1)) :
    ∃ X : YoungDiagram, (X = D ∨ X = D.transpose) ∧
      ∀ i < X.colLen 0, X.rowLen (i+1)<X.rowLen i := by
  let r := (range (D.colLen 0)).filter (fun i => D.rowLen (i+1) < D.rowLen i)
  by_cases strict : ∀ i < D.colLen 0, D.rowLen (i+1) < D.rowLen i
  · exact ⟨D,Or.inl rfl,strict⟩
  push Not at strict
  obtain ⟨i,hi,he⟩ := strict
  have pos := (rows_pos D i).mpr hi
  have plate : 0 < (r.filter (fun j => 0 < j ∧ D.rowLen (j-1)=D.rowLen j)).card := by
    let b := D.rowLen i - 1
    let k := D.colLen b - 1
    have high : i+1 < D.colLen b := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by unfold b; omega))
    have ik : i < k := by unfold k; omega
    have a : b < D.rowLen k := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by unfold k; omega))
    have l : ¬ b < D.rowLen (k+1) := by
      rw [← mem_iff_lt_rowLen,mem_iff_lt_colLen];unfold k;omega
    have x := D.rowLen_anti i (k-1) (by omega)
    have y := D.rowLen_anti (k-1) k (by omega)
    refine card_pos.mpr ⟨k,mem_filter.mpr ⟨(in_drops D k).mpr (by omega),by omega,?_⟩⟩
    unfold b at a;omega
  have no : (r.filter (fun j => D.rowLen (j+1)+1 < D.rowLen j)).card = 0 :=
    Nat.eq_zero_of_le_zero (by change _ + _ ≤ 1 at low; unfold r at *; omega)
  refine ⟨D.transpose,Or.inr rfl,?_⟩
  intro j hj
  rw [rowLen_transpose,rowLen_transpose]
  rw [colLen_transpose] at hj
  by_contra! hn
  let k := D.colLen j - 1
  have p : 0 < D.colLen j := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hj)
  have a : j+1 < D.rowLen k := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by unfold k;omega))
  have b : ¬ j < D.rowLen (k+1) := by
    rw [← mem_iff_lt_rowLen,mem_iff_lt_colLen];unfold k;omega
  exact (notMem_empty k) (card_eq_zero.mp no ▸
    (show k ∈ r.filter (fun j => D.rowLen (j+1)+1 < D.rowLen j) from
      mem_filter.mpr ⟨(in_drops D k).mpr (by omega),by omega⟩))

/-- Strict decrease except for one larger jump forces an initial block
of equally extended rows. Width zero also includes an ordinary staircase. -/
lemma straight (D : YoungDiagram) (t : ℕ) (ht : D.colLen 0 = t)
    (strict : ∀ i < t, D.rowLen (i+1) < D.rowLen i)
    (low : ((range t).filter (fun i => D.rowLen (i+1)+1 < D.rowLen i)).card ≤ 1) :
    ∃ x y : ℕ, y ≤ t ∧ (x=0 ↔ y=0) ∧
      ∀ i, D.rowLen i = t-i + if i < y then x else 0 := by
  have select : ∃ x y : ℕ, y ≤ t ∧ (x=0 ↔ y=0) ∧
      ∀ i < t, D.rowLen i = D.rowLen (i+1)+1 + if i+1=y then x else 0 := by
    by_cases big : ∃ j < t, D.rowLen (j+1)+1 < D.rowLen j
    · obtain ⟨j,hj,large⟩ := big
      refine ⟨D.rowLen j - (D.rowLen (j+1)+1), j+1, by omega, by omega, ?_⟩
      intro i hi
      split
      · rename_i e; have : i=j := by omega
        subst i; omega
      · rename_i ne
        have s := strict i hi
        by_contra bad
        have eq := card_le_one.mp low i (mem_filter.mpr ⟨mem_range.mpr hi,by omega⟩)
          j (mem_filter.mpr ⟨mem_range.mpr hj,large⟩)
        omega
    · refine ⟨0,0,by omega,Iff.rfl,?_⟩
      intro i hi
      have s := strict i hi
      have b : ¬ D.rowLen (i+1)+1 < D.rowLen i := fun h => big ⟨i,hi,h⟩
      simp; omega
  obtain ⟨x,y,hy,hz,recStep⟩ := select
  refine ⟨x,y,hy,hz,?_⟩
  have aux (k : ℕ) : ∀ i, t ≤ i+k → D.rowLen i = t-i + if i < y then x else 0 := by
    induction k with
    | zero =>
      intro i h
      have := rows_pos D i
      split <;> omega
    | succ k ih =>
      intro i h
      by_cases hi : i < t
      · rw [recStep i hi,ih (i+1) (by omega)]
        split_ifs <;> omega
      · exact ih i (by omega)
  exact fun i => aux t i (by omega)

lemma stretch (D : YoungDiagram) :
    let g (X : YoungDiagram) (k : ℕ) :=
      {c : Fin (k+1) → YoungDiagram | c 0=X ∧ ∀ i : Fin k,
        c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
    ∀ t, g D 1=t → g D 2 ≤ t*(t-1)+1 →
    ∃ X : YoungDiagram, (X = D ∨ X = D.transpose) ∧ X.cells.card=D.cells.card ∧
      (∀ k, g D k = g X k) ∧ X.colLen 0 = t ∧ ∃ x y : ℕ, y ≤ t ∧ (x=0 ↔ y=0) ∧
      ∀ i, X.rowLen i = t-i + if i < y then x else 0 := by
  intro g t ht low
  let r (X : YoungDiagram) := (range (X.colLen 0)).filter (fun i => X.rowLen (i+1)<X.rowLen i)
  have b : ∀ X, g X 1 = (r X).card ∧ g X 2 = g X 1 * (g X 1 - 1) +
      ((r X).filter (fun i => X.rowLen (i+1)+1 < X.rowLen i)).card +
      ((r X).filter (fun i => 0 < i ∧ X.rowLen (i-1)=X.rowLen i)).card := boundary.1
  have bd := (b D).2
  rw [ht] at bd
  obtain ⟨X,e,strict⟩ := strict_side D (by unfold r at bd; dsimp only; omega)
  have same : ∀ k, g D k = g X k := by
    rcases e with rfl | rfl
    · exact fun _ => rfl
    · exact swap_count D
  refine ⟨X,e,?_,same,?_⟩
  · rcases e with rfl | rfl
    · rfl
    · simp [transpose]
  have drops : r X = range (X.colLen 0) := filter_true_of_mem fun i h => strict i (mem_range.mp h)
  have hx : g X 1 = t := (same 1).symm.trans ht
  have size := (b X).1
  rw [drops, card_range, hx] at size
  have eq := (b X).2
  rw [drops, ← size, hx, ← same 2] at eq
  exact ⟨size.symm,straight X t size.symm (by rwa [size]) (by omega)⟩

lemma mass (D : YoungDiagram) (t x y : ℕ) (ht : D.colLen 0 = t) (hy : y ≤ t)
    (rows : ∀ i, D.rowLen i = t-i + if i < y then x else 0) :
    D.cells.card = (∑ i ∈ range t, (t-i)) + y*x := by
  have m : ∀ p ∈ D.cells, Prod.fst p ∈ range t := by
    rintro ⟨i,j⟩ hp
    have h := mem_iff_lt_rowLen.mp hp
    rw [mem_range, ← ht]
    exact (rows_pos D i).mp (by omega)
  have eq := sum_fiberwise_of_maps_to m (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at eq
  have trunc : (range t).filter (fun i => i < y) = range y := by
    ext i; simp; omega
  calc
    _ = ∑ i ∈ range t, D.rowLen i := by
      rw [← eq]; apply sum_congr rfl; intro i _
      rw [rowLen_eq_card];rfl
    _ = _ := by
      simp only [rows, sum_add_distrib, ← sum_filter, trunc, sum_const, card_range,
        smul_eq_mul]

-- Twice the content sum in zero-based row coordinates.
lemma moment_stretch (D : YoungDiagram) (t x y : ℕ) (ht : D.colLen 0 = t) (hy : y ≤ t)
    (rows : ∀ i, D.rowLen i = t-i + if i < y then x else 0) :
    (∑ i ∈ range (D.colLen 0), (D.rowLen i : ℤ) * (D.rowLen i - 2*(i:ℤ) - 1)) =
      (y:ℤ)*x*(2*(t:ℤ)-2*y+x+1) := by
  let S (i : ℕ) : ℤ := (i:ℤ)*(t-(i:ℤ))*(t-(i:ℤ)+1)
  let T (i : ℕ) : ℤ := (i:ℤ)*x*(2*(t:ℤ)-2*i+x+1)
  have trunc : (range t).filter (fun i => i < y) = range y := by
    ext i; simp; omega
  rw [ht]
  calc
    _ = ∑ i ∈ range t, ((S (i+1) - S i) +
        if i < y then T (i+1) - T i else 0) := by
      apply sum_congr rfl; intro i hi
      have h := (mem_range.mp hi).le
      rw [rows, Nat.cast_add, Nat.cast_sub h]
      unfold S T
      split <;> push_cast <;> ring
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,trunc,sum_range_sub S,sum_range_sub T]
      simp [S,T]

/-- A fixed area and a fixed squared content sum distinguish all oriented
one-jump staircases. Neither the jump size nor its location is given. -/
lemma recover {D E : YoungDiagram} {t x y u v : ℕ}
    (area : D.cells.card = E.cells.card)
    (hom : D.colLen 0=t) (hon : E.colLen 0=t)
    (hy : y ≤ t) (hz : x=0 ↔ y=0) (hv : v ≤ t) (hw : u=0 ↔ v=0)
    (dr : ∀ i, D.rowLen i = t-i + if i < y then x else 0)
    (er : ∀ i, E.rowLen i = t-i + if i < v then u else 0)
    (sq : (∑ i ∈ range (D.colLen 0), (D.rowLen i : ℤ) * (D.rowLen i - 2*(i:ℤ) - 1))^2 =
      (∑ i ∈ range (E.colLen 0), (E.rowLen i : ℤ) * (E.rowLen i - 2*(i:ℤ) - 1))^2) :
    E = D := by
  rw [mass D t x y hom hy dr, mass E t u v hon hv er] at area
  have same := Nat.add_left_cancel area
  rw [moment_stretch D t x y hom hy dr, moment_stretch E t u v hon hv er,
    ← Nat.cast_mul, ← Nat.cast_mul, same] at sq
  have val : x=u ∧ y=v := by
    by_cases z : v*u=0
    · rw [z] at same
      rw [Nat.mul_eq_zero] at z same;omega
    have pos : 0 < (v:ℤ)*u := by rw [← Nat.cast_mul];omega
    rw [← Nat.cast_mul] at pos
    rw [mul_pow,mul_pow] at sq
    have q := mul_left_cancel₀ (pow_ne_zero 2 pos.ne') sq
    have eq : 2*(t:ℤ)-2*y+x+1 = 2*(t:ℤ)-2*v+u+1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with e | e <;> omega
    have yi : y = v := by
      rcases lt_trichotomy y v with l|l|l
      · have m : x < u := by omega
        nlinarith
      · exact l
      · have m : u < x := by omega
        nlinarith
    omega
  rcases val with ⟨rfl,rfl⟩
  apply YoungDiagram.ext
  ext ⟨i,j⟩
  simp only [mem_cells, mem_iff_lt_rowLen, dr, er]

/-- The small-support character step. At a fixed size only three terminal
observations are needed for this invariant. The row statistic is twice
the sum of the contents, so its square is transpose invariant. -/
def H1 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let M (D : YoungDiagram) :=
    ∑ i ∈ range (D.colLen 0), (D.rowLen i : ℤ) * (D.rowLen i - 2*(i:ℤ) - 1)
  ∀ n D E, D.cells.card=n → E.cells.card=n →
    g D n = g E n → g D (n-3) = g E (n-3) → g D (n-4) = g E (n-4) →
    M D ^ 2 = M E ^ 2

/-- Remaining separation is confined to a common moment fiber with at
least two extra second-step choices. The two choices may be at one corner. -/
def H2 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let M (D : YoungDiagram) :=
    ∑ i ∈ range (D.colLen 0), (D.rowLen i : ℤ) * (D.rowLen i - 2*(i:ℤ) - 1)
  ∀ (D E : YoungDiagram) (t : ℕ), D.cells.card=E.cells.card →
    2 ≤ t → g D 1=t → g E 1=t → t*(t-1)+2 ≤ g D 2 →
    M D ^ 2 = M E ^ 2 → (∀ k, g D k=g E k) → E=D ∨ E=D.transpose

theorem main : H1 → H2 → OMA.R_mo_444983_R1.H3 := by
  intro h1 h2
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let M (D : YoungDiagram) :=
    ∑ i ∈ range (D.colLen 0), (D.rowLen i : ℤ) * (D.rowLen i - 2*(i:ℤ) - 1)
  intro n D E hd he many _ code
  have same : ∀ k, g D k=g E k := boundary.2 n D E hd he code
  let t := g D 1
  have het : g E 1=t := (same 1).symm
  by_cases low : g D 2 ≤ t*(t-1)+1
  · have low' : g E 2 ≤ t*(t-1)+1 := by rw [← same 2];exact low
    obtain ⟨X,dx,sx,gx,htx,x,y,hy,hz,dr⟩ := stretch D t rfl low
    obtain ⟨Y,ey,sy,gy,hty,u,v,hv,hw,er⟩ := stretch E t het low'
    have profile (k : ℕ) : g X k = g Y k := (gx k).symm.trans ((same k).trans (gy k))
    have sq : M X ^ 2 = M Y ^ 2 := h1 n X Y (sx.trans hd) (sy.trans he)
      (profile n) (profile (n-3)) (profile (n-4))
    have eq := recover ((sx.trans hd).trans (sy.trans he).symm) htx hty hy hz hv hw dr er sq
    rcases dx with rfl|rfl <;> rcases ey with rfl|rfl
    · exact Or.inl eq
    · exact Or.inr (transpose_eq_iff_eq_transpose.mp eq)
    · exact Or.inr eq
    · exact Or.inl (transpose_eq_iff.mp eq)
  · have high : t*(t-1)+2 ≤ g D 2 := by omega
    exact h2 D E t (hd.trans he.symm) many rfl het high
      (h1 n D E hd he (same n) (same (n-3)) (same (n-4))) same

end OMA.R_mo_444983_R1_H3_R2
