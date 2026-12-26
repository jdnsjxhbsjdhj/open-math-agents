import OMAStatements.S_mo_422255

open OMA.S_mo_422255

namespace Aux422255

/-- The first k bits of the number c, as a bit string. -/
def seg (c k : ℕ) : List Bool := (List.range k).map (fun i => c.testBit i)

/-- Bounded universal quantifier written with the recursor. -/
def allBelow (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => ih && p k) n

lemma allBelow_iff (p : ℕ → Bool) (n : ℕ) : allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    have h : allBelow p (n + 1) = (allBelow p n && p n) := rfl
    rw [h, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h3 | h3
      · exact h1 k h3
      · rw [h3]
        exact h2
    · intro h1
      exact ⟨fun k hk => h1 k (Nat.lt_succ_of_lt hk), h1 n (Nat.lt_succ_self n)⟩

/-- The string coded by c is accepted by T on all its initial segments up to length m. -/
def good (T : List Bool → Bool) (c m : ℕ) : Bool := allBelow (fun k => T (seg c k)) (m + 1)

/-- Every accepted string of length m has bit n equal to b. -/
def dec (T : List Bool → Bool) (n m : ℕ) (b : Bool) : Bool :=
  allBelow (fun c => !good T c m || decide (c.testBit n = b)) (2 ^ m)

/-- The search condition at level n + 1 + j. -/
def found (T : List Bool → Bool) (n j : ℕ) : Bool :=
  dec T n (n + 1 + j) true || dec T n (n + 1 + j) false

lemma primrec_pow2 : Primrec (fun i : ℕ => 2 ^ i) := by
  refine (Primrec.nat_iterate (f := fun i : ℕ => i) (g := fun _ : ℕ => 1)
    (h := fun (_ : ℕ) (x : ℕ) => 2 * x) Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun i => ?_
  show (fun x : ℕ => 2 * x)^[i] 1 = 2 ^ i
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

lemma primrec_testBit : Primrec₂ (fun c i : ℕ => c.testBit i) := by
  have h : Primrec (fun p : ℕ × ℕ => decide (p.1 / 2 ^ p.2 % 2 = 1)) :=
    Primrec.eq.decide.comp
      (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst (primrec_pow2.comp Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1)
  exact h.of_eq fun p => Nat.testBit_eq_decide_div_mod_eq.symm

lemma primrec_seg : Primrec (fun p : ℕ × ℕ => seg p.1 p.2) :=
  Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (primrec_testBit.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

lemma comp_allBelow {α : Type} [Primcodable α] {f : α → ℕ → Bool} {g : α → ℕ}
    (hf : Computable₂ f) (hg : Computable g) : Computable (fun a => allBelow (f a) (g a)) := by
  have hh : Computable₂ (fun (a : α) (p : ℕ × Bool) => p.2 && f a p.1) :=
    (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  exact Computable.nat_rec hg (Computable.const true) hh

lemma comp_good (T : List Bool → Bool) (hT : Computable T) :
    Computable (fun p : ℕ × ℕ => good T p.1 p.2) := by
  have hf : Computable₂ (fun (p : ℕ × ℕ) (k : ℕ) => T (seg p.1 k)) :=
    (hT.comp (primrec_seg.to_comp.comp
      (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))).to₂
  exact comp_allBelow hf (Computable.succ.comp Computable.snd)

lemma comp_decAt (T : List Bool → Bool) (hT : Computable T) (b : Bool) :
    Computable (fun p : ℕ × ℕ => dec T p.1 (p.1 + 1 + p.2) b) := by
  have hm : Computable (fun p : ℕ × ℕ => p.1 + 1 + p.2) :=
    (Primrec.nat_add.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to_comp.of_eq
      fun p => rfl
  have hf : Computable₂ (fun (p : ℕ × ℕ) (c : ℕ) =>
      !good T c (p.1 + 1 + p.2) || decide (c.testBit p.1 = b)) :=
    (Primrec.or.to_comp.comp
      (Primrec.not.to_comp.comp ((comp_good T hT).comp
        (Computable.pair Computable.snd (hm.comp Computable.fst))))
      ((Primrec.eq.decide.comp (primrec_testBit.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
        (Primrec.const b)).to_comp)).to₂
  exact comp_allBelow hf (primrec_pow2.to_comp.comp hm)

lemma comp_found (T : List Bool → Bool) (hT : Computable T) :
    Computable (fun p : ℕ × ℕ => found T p.1 p.2) :=
  Primrec.or.to_comp.comp (comp_decAt T hT true) (comp_decAt T hT false)

lemma code_exists (X : ℕ → Bool) (m : ℕ) : ∃ c, c < 2 ^ m ∧ ∀ i < m, c.testBit i = X i :=
  ⟨Nat.ofBits (fun i : Fin m => X i), Nat.ofBits_lt_two_pow _,
    fun i hi => Nat.testBit_ofBits_lt _ i hi⟩

lemma seg_eq (c k : ℕ) (Y : ℕ → Bool) (h : ∀ i < k, c.testBit i = Y i) :
    seg c k = initSeg Y k := by
  unfold seg initSeg
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

lemma initSeg_congr (Y Z : ℕ → Bool) (k : ℕ) (h : ∀ i < k, Y i = Z i) :
    initSeg Y k = initSeg Z k := by
  unfold initSeg
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

lemma sound (T : List Bool → Bool) (X : ℕ → Bool) (hX : ∀ n, T (initSeg X n) = true)
    (n m : ℕ) (hnm : n < m) (b : Bool) (hd : dec T n m b = true) : X n = b := by
  obtain ⟨c, hc, hbits⟩ := code_exists X m
  have h1 : (!good T c m || decide (c.testBit n = b)) = true := (allBelow_iff _ _).mp hd c hc
  have hg : good T c m = true := by
    unfold good
    rw [allBelow_iff]
    intro k hk
    rw [seg_eq c k X (fun i hi => hbits i (by omega))]
    exact hX k
  rw [hg] at h1
  have h2 : c.testBit n = b := by simpa using h1
  rw [← hbits n hnm]
  exact h2

lemma isOpen_of_det (A : Set (ℕ → Bool)) (N : ℕ)
    (h : ∀ Y Z : ℕ → Bool, (∀ i < N, Y i = Z i) → Y ∈ A → Z ∈ A) : IsOpen A := by
  rw [isOpen_iff_forall_mem_open]
  intro Y hY
  refine ⟨⋂ i ∈ Finset.range N, (fun Z : ℕ → Bool => Z i) ⁻¹' {Y i}, ?_, ?_, ?_⟩
  · intro Z hZ
    apply h Y Z _ hY
    intro i hi
    have h1 := Set.mem_iInter₂.mp hZ i (Finset.mem_range.mpr hi)
    exact (Set.mem_singleton_iff.mp h1).symm
  · exact isOpen_biInter_finset (fun i _ => (isOpen_discrete _).preimage (continuous_apply i))
  · exact Set.mem_iInter₂.mpr (fun i _ => rfl)

lemma isClosed_of_det (A : Set (ℕ → Bool)) (N : ℕ)
    (h : ∀ Y Z : ℕ → Bool, (∀ i < N, Y i = Z i) → Y ∈ A → Z ∈ A) : IsClosed A := by
  rw [← isOpen_compl_iff]
  apply isOpen_of_det Aᶜ N
  intro Y Z hYZ hY hZ
  exact hY (h Z Y (fun i hi => (hYZ i hi).symm) hZ)

/-- The paths accepted up to level n + 1 + j whose bit n differs from that of X. -/
def badSet (T : List Bool → Bool) (X : ℕ → Bool) (n j : ℕ) : Set (ℕ → Bool) :=
  {Y | (∀ k ≤ n + 1 + j, T (initSeg Y k) = true) ∧ Y n ≠ X n}

lemma mem_badSet (T : List Bool → Bool) (X : ℕ → Bool) (n j : ℕ) (Y : ℕ → Bool) :
    Y ∈ badSet T X n j ↔ (∀ k ≤ n + 1 + j, T (initSeg Y k) = true) ∧ Y n ≠ X n := Iff.rfl

lemma complete (T : List Bool → Bool) (X : ℕ → Bool)
    (huniq : ∀ Y : ℕ → Bool, (∀ n, T (initSeg Y n) = true) → Y = X) (n : ℕ) :
    ∃ j, dec T n (n + 1 + j) (X n) = true := by
  by_contra hno
  have hno2 : ∀ j, ∃ c, good T c (n + 1 + j) = true ∧ c.testBit n ≠ X n := by
    intro j
    have h1 : ¬ dec T n (n + 1 + j) (X n) = true := fun h => hno ⟨j, h⟩
    unfold dec at h1
    rw [allBelow_iff] at h1
    obtain ⟨c, hc⟩ : ∃ c, ¬ (!good T c (n + 1 + j) || decide (c.testBit n = X n)) = true := by
      by_contra hcon
      apply h1
      intro k _
      by_contra hk
      exact hcon ⟨k, hk⟩
    refine ⟨c, ?_, ?_⟩
    · by_contra hg
      apply hc
      have hg2 : good T c (n + 1 + j) = false := by simpa using hg
      simp [hg2]
    · intro hb
      apply hc
      simp [hb]
  have hne : ∀ j, (badSet T X n j).Nonempty := by
    intro j
    obtain ⟨c, hg, hb⟩ := hno2 j
    refine ⟨fun i => c.testBit i, ?_⟩
    rw [mem_badSet]
    refine ⟨?_, hb⟩
    intro k hk
    unfold good at hg
    rw [allBelow_iff] at hg
    exact hg k (by omega)
  have hdec : ∀ j, badSet T X n (j + 1) ⊆ badSet T X n j := by
    intro j Y hY
    rw [mem_badSet] at hY ⊢
    exact ⟨fun k hk => hY.1 k (by omega), hY.2⟩
  have hcl : ∀ j, IsClosed (badSet T X n j) := by
    intro j
    apply isClosed_of_det _ (n + 1 + j)
    intro Y Z hYZ hY
    rw [mem_badSet] at hY ⊢
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [← initSeg_congr Y Z k (fun i hi => hYZ i (by omega))]
      exact hY.1 k hk
    · rw [← hYZ n (by omega)]
      exact hY.2
  obtain ⟨Y, hY⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (badSet T X n) hdec hne (hcl 0).isCompact hcl
  have hYall : ∀ j, Y ∈ badSet T X n j := fun j => Set.mem_iInter.mp hY j
  have hpath : ∀ k, T (initSeg Y k) = true :=
    fun k => ((mem_badSet T X n k Y).mp (hYall k)).1 k (by omega)
  have hYX := huniq Y hpath
  exact ((mem_badSet T X n 0 Y).mp (hYall 0)).2 (by rw [hYX])

end Aux422255

open Aux422255 in
theorem OMA.solution : type_of% @OMA.S_mo_422255.main := by
  intro T hT X hX huniq
  have hp : Partrec₂ (fun (n j : ℕ) => (Part.some (found T n j) : Part Bool)) :=
    (comp_found T hT).partrec
  have hg : Computable₂ (fun (n j : ℕ) => dec T n (n + 1 + j) true) := comp_decAt T hT true
  have hpart : Partrec (fun n : ℕ =>
      (Nat.rfind (fun j => (Part.some (found T n j) : Part Bool))).map
        (fun j => dec T n (n + 1 + j) true)) :=
    (Partrec.rfind hp).map hg
  refine Partrec.of_eq_tot hpart fun n => ?_
  obtain ⟨j0, hj0⟩ := complete T X huniq n
  have hf0 : found T n j0 = true := by
    unfold found
    rcases Bool.eq_false_or_eq_true (X n) with hx | hx
    · rw [hx] at hj0
      simp [hj0]
    · rw [hx] at hj0
      simp [hj0]
  obtain ⟨j, hj, _⟩ := Nat.rfind_min' (p := fun j => found T n j) hf0
  rw [Part.mem_map_iff]
  refine ⟨j, hj, ?_⟩
  have hfj : found T n j = true := (Part.mem_some_iff.mp (Nat.rfind_spec hj)).symm
  unfold found at hfj
  rw [Bool.or_eq_true] at hfj
  rcases hfj with h | h
  · rw [h]
    exact (sound T X hX n _ (by omega) true h).symm
  · have hxf : X n = false := sound T X hX n _ (by omega) false h
    rw [hxf]
    by_contra hne
    have ht : dec T n (n + 1 + j) true = true := by simpa using hne
    have h3 := sound T X hX n _ (by omega) true ht
    rw [hxf] at h3
    exact Bool.false_ne_true h3
