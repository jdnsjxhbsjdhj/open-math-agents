import OMAStatements.S_mo_468966

namespace A468966

open OMA.S_mo_468966
open CategoryTheory ModuleCat

abbrev Edge := ℕ × ℕ

def Inside (l r : ℕ) (x : Edge) : Prop :=
  l ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ r

def Cross (x y : Edge) : Prop :=
  x.1 < y.1 ∧ y.1 ≤ x.2 ∧ x.2 < y.2

instance (x y : Edge) : Decidable (Cross x y) := by
  unfold Cross
  infer_instance

def vec (n : ℕ) (x : Edge) : Fin n → ℚ :=
  fun i => if x.1 ≤ i.val ∧ i.val < x.2 then 1 else 0

section Matrices

variable {K : Type} [Field K] {n : ℕ}

-- Below the diagonal the matrix unit is interpreted as zero.
def E (K : Type) [Field K] {n : ℕ} (i j : Fin n) : UT K n :=
  if h : i ≤ j then
    ⟨Matrix.single i j 1, by
      intro p q hpq
      change q < p at hpq
      rw [Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge h) hpq⟩
  else 0

lemma E_val (K : Type) [Field K] {i j : Fin n} (h : i ≤ j) :
    (E K i j).val = Matrix.single i j 1 := by
  unfold E
  rw [dif_pos h]

lemma E_zero (K : Type) [Field K] {i j : Fin n} (h : j < i) :
    E K i j = 0 := by
  unfold E
  rw [dif_neg (not_le.mpr h)]

lemma E_diag (K : Type) [Field K] (i : Fin n) :
    E K i i = OMA.S_mo_468966.unit K n i := Subtype.ext (E_val K le_rfl)

lemma E_mul (K : Type) [Field K] {i j k : Fin n} (h : i ≤ j) (g : j ≤ k) :
    E K i j * E K j k = E K i k := by
  apply Subtype.ext
  change (E K i j).val * (E K j k).val = (E K i k).val
  rw [E_val K h, E_val K g, E_val K (h.trans g), Matrix.single_mul_single_same, one_mul]

lemma E_mul_left (K : Type) [Field K] (i j : Fin n) :
    E K i i * E K i j = E K i j := by
  rcases le_or_gt i j with h | h
  · exact E_mul K le_rfl h
  · rw [E_zero K h, mul_zero]

lemma E_mul_right (K : Type) [Field K] (i j : Fin n) :
    E K i j * E K j j = E K i j := by
  rcases le_or_gt i j with h | h
  · exact E_mul K h le_rfl
  · rw [E_zero K h, zero_mul]

lemma E_sum (K : Type) [Field K] (n : ℕ) :
    (∑ i : Fin n, E K i i) = 1 := by
  apply Subtype.ext
  change (UT K n).val (∑ i : Fin n, E K i i) = (1 : Matrix (Fin n) (Fin n) K)
  rw [map_sum]
  change (∑ i : Fin n, (E K i i).val) = 1
  simp only [E_val K le_rfl, Matrix.sum_single_one]

lemma below (A : UT K n) {i j : Fin n} (h : j < i) : A.val i j = 0 :=
  (show A.val.BlockTriangular id from A.property) (i := i) (j := j) h

lemma sandwich {a i : Fin n} (h : a ≤ i) (A : UT K n) (b : Fin n) :
    E K a i * A * E K b b = A.val i b • E K a b := by
  apply Subtype.ext
  change (E K a i).val * A.val * (E K b b).val = A.val i b • (E K a b).val
  rw [E_val K h, E_val K le_rfl, Matrix.single_mul_mul_single, one_mul, mul_one]
  rcases le_or_gt a b with h' | h'
  · rw [E_val K h', Matrix.smul_single, smul_eq_mul, mul_one]
  · rw [below A (h'.trans_le h), Matrix.single_zero, zero_smul]

lemma column_exists (b : Fin n) (f : Fin n → K) :
    ∃ A : UT K n, ∀ i ≤ b, A.val i b = f i := by
  let A : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => if j = b ∧ i ≤ b then f i else 0
  have hA : A.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    change (if j = b ∧ i ≤ b then f i else 0) = 0
    exact if_neg (by omega)
  exact ⟨⟨A, hA⟩, fun i hi => if_pos ⟨rfl, hi⟩⟩

variable {X Y : ModuleCat.{0} (UT K n)}

lemma probe {a i : Fin n} (hai : a ≤ i) {b : Fin n} {v : X}
    (hv : E K b b • v = v) (A : UT K n) :
    E K a i • (A • v) = A.val i b • (E K a b • v) := by
  calc
    _ = (E K a i * A * E K b b) • v := by rw [mul_smul, hv, mul_smul]
    _ = _ := by rw [sandwich hai, smul_assoc]

lemma by_vertices {v : X} (h : ∀ i : Fin n, E K i i • v = 0) : v = 0 := by
  calc
    v = (∑ i : Fin n, E K i i) • v := by rw [E_sum, one_smul]
    _ = 0 := by rw [Finset.sum_smul]; exact Finset.sum_eq_zero fun i _ => h i

-- The cyclic generator lives at b. Its nonzero translates are exactly a through b.
structure Chain (a : ℕ) (b : Fin n) (v : X) : Prop where
  le : a ≤ b.val
  fixed : E K b b • v = v
  support : ∀ i : Fin n, E K i b • v ≠ 0 ↔ a ≤ i.val ∧ i ≤ b

structure Cyclic (a : ℕ) (b : Fin n) (v : X) : Prop extends Chain a b v where
  gen : ∀ x : X, ∃ A : UT K n, A • v = x

variable {a : ℕ} {b : Fin n} {v : X}

lemma Chain.ne (h : Chain a b v) : v ≠ 0 :=
  by simpa only [h.fixed] using (h.support b).mpr ⟨h.le, le_rfl⟩

lemma Chain.ann (h : Chain a b v) (A : UT K n) :
    A • v = 0 ↔ ∀ i : Fin n, a ≤ i.val → A.val i b = 0 := by
  constructor
  · intro ha i hi
    rcases le_or_gt i b with hib | hib
    · have hz := probe (a := i) (i := i) le_rfl h.fixed A
      rw [ha, smul_zero] at hz
      exact (smul_eq_zero.mp hz.symm).resolve_right ((h.support i).mpr ⟨hi, hib⟩)
    · exact below A hib
  · intro ha
    apply by_vertices
    intro i
    rw [probe le_rfl h.fixed]
    by_cases hi : a ≤ i.val
    · rw [ha i hi, zero_smul]
    · have hz : E K i b • v = 0 := by
        by_contra hn
        exact hi ((h.support i).mp hn).1
      rw [hz, smul_zero]

lemma Cyclic.at_vertex (h : Cyclic a b v) {i : Fin n} {y : X}
    (hy : E K i i • y = y) : ∃ c : K, c • (E K i b • v) = y := by
  obtain ⟨A, rfl⟩ := h.gen y
  exact ⟨A.val i b, (probe le_rfl h.fixed A).symm.trans hy⟩

lemma Cyclic.support_of_ne (h : Cyclic a b v) {i : Fin n} {y : X}
    (hy : E K i i • y = y) (hn : y ≠ 0) : a ≤ i.val ∧ i ≤ b := by
  obtain ⟨c, rfl⟩ := h.at_vertex hy
  apply (h.support i).mp
  intro hz
  exact hn (by rw [hz, smul_zero])

end Matrices

section Splitting

variable {K : Type} [Field K] {n : ℕ} {X : ModuleCat.{0} (UT K n)}

lemma killed_stable (a : Fin n) (f : X →ₗ[K] K) {x : X}
    (hx : ∀ i : Fin n, f (E K a i • x) = 0) (A : UT K n) (i : Fin n) :
    f (E K a i • A • x) = 0 := by
  rcases le_or_gt a i with h | h
  · have hsum : E K a i * A = ∑ j : Fin n, E K a i * A * E K j j := by
      rw [← Finset.mul_sum, E_sum, mul_one]
    rw [← mul_smul, hsum, Finset.sum_smul, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [sandwich h, smul_assoc, map_smul, hx, smul_zero]
  · rw [E_zero K h, zero_smul, map_zero]

set_option maxHeartbeats 800000 in
lemma split_chain {N : Submodule (UT K n) X} (hN : IsIndecomposable N)
    {a b : Fin n} {v : X} (hv : Chain a.val b v) (hvN : v ∈ N)
    (hmax : ∀ i : Fin n, b < i → ∀ x ∈ N, E K a i • x = 0) :
    Submodule.span (UT K n) {v} = N := by
  have hn := (hv.support a).mpr ⟨le_rfl, hv.le⟩
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hn
  let W : Submodule (UT K n) X := {
    carrier := {x | x ∈ N ∧ ∀ i : Fin n, f (E K a i • x) = 0}
    zero_mem' := ⟨N.zero_mem, by intro i; rw [smul_zero, map_zero]⟩
    add_mem' := by
      intro x y hx hy
      exact ⟨N.add_mem hx.1 hy.1, fun i => by
        rw [smul_add, map_add, hx.2, hy.2, zero_add]⟩
    smul_mem' := by
      intro A x hx
      exact ⟨N.smul_mem A hx.1, killed_stable a f hx.2 A⟩ }
  let U := Submodule.span (UT K n) {v}
  have hvU : v ∈ U := Submodule.mem_span_singleton_self v
  have hUN : U ≤ N := (Submodule.span_singleton_le_iff_mem v N).mpr hvN
  have hsup : U ⊔ W = N := by
    refine le_antisymm (sup_le hUN (fun _ hx => hx.1)) ?_
    intro x hx
    obtain ⟨A, hA⟩ := column_exists b (fun i => f (E K a i • x))
    have hy : x - A • v ∈ W := by
      refine ⟨N.sub_mem hx (N.smul_mem A hvN), ?_⟩
      intro i
      rw [smul_sub, map_sub]
      rcases le_or_gt a i with hai | hai
      · rw [probe hai hv.fixed, f.map_smul (A.val i b) (E K a b • v), hf, smul_eq_mul, mul_one]
        rcases le_or_gt i b with hib | hib
        · rw [hA i hib, sub_self]
        · rw [hmax i hib x hx, map_zero, below A hib, sub_self]
      · rw [E_zero K hai, zero_smul, zero_smul, sub_self]
    exact Submodule.mem_sup.mpr
      ⟨A • v, U.smul_mem A hvU, x - A • v, hy, add_sub_cancel _ _⟩
  have hinf : U ⊓ W = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    obtain ⟨A, hA⟩ := Submodule.mem_span_singleton.mp hx.1
    have hw : ∀ i : Fin n, f (E K a i • x) = 0 := hx.2.2
    rw [Submodule.mem_bot, ← hA, hv.ann]
    intro i hi
    have hh := hw i
    rw [← hA, probe (show a ≤ i from hi) hv.fixed, map_smul, hf, smul_eq_mul, mul_one] at hh
    exact hh
  rcases hN.2 U W hsup hinf with hu | hw
  · exact (hv.ne ((Submodule.mem_bot (UT K n)).mp (hu ▸ hvU))).elim
  · rw [hw, sup_bot_eq] at hsup
    exact hsup

set_option maxHeartbeats 800000 in
lemma classify {N : Submodule (UT K n) X} (hN : IsIndecomposable N) :
    ∃ (a : ℕ) (b : Fin n) (v : X), Chain a b v ∧ Submodule.span (UT K n) {v} = N := by
  classical
  let S := Finset.univ.filter fun p : Fin n × Fin n => ∃ x ∈ N, E K p.1 p.2 • x ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN.1
    have hi : ∃ i : Fin n, E K i i • x ≠ 0 := by
      by_contra! h
      exact hn (by_vertices h)
    obtain ⟨i, hi⟩ := hi
    exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hi⟩⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := S.exists_max_image (fun p => p.2.val - p.1.val) hS
  obtain ⟨x, hx, hne⟩ := (Finset.mem_filter.mp hab).2
  change E K a b • x ≠ 0 at hne
  have hle : a ≤ b := by
    by_contra! h
    exact hne (by rw [E_zero K h, zero_smul])
  have hbound (i j : Fin n) (y : X) (hy : y ∈ N) (hne' : E K i j • y ≠ 0) :
      j.val - i.val ≤ b.val - a.val :=
    hmax (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hne'⟩)
  let v := E K b b • x
  have hv : v ∈ N := N.smul_mem _ hx
  have hn : E K a b • v ≠ 0 := by
    unfold v
    rw [← mul_smul, E_mul_right]
    exact hne
  have hc : Chain a.val b v := by
    refine ⟨hle, ?_, ?_⟩
    · unfold v
      rw [← mul_smul, E_mul_right]
    · intro i
      constructor
      · intro hi
        have := hbound i b v hv hi
        have hib : i ≤ b := by
          by_contra! h
          exact hi (by rw [E_zero K h, zero_smul])
        omega
      · rintro ⟨hai, hib⟩ hz
        apply hn
        rw [← E_mul K (show a ≤ i from hai) hib, mul_smul, hz, smul_zero]
  refine ⟨a.val, b, v, hc, split_chain (a := a) (b := b) hN hc hv ?_⟩
  intro i hi y hy
  by_contra hn'
  have := hbound a i y hy hn'
  omega

end Splitting

section Summands

variable {K : Type} [Field K] {n : ℕ} {X Y : ModuleCat.{0} (UT K n)}
  {a : ℕ} {b : Fin n} {v : X} {N : Submodule (UT K n) X}

lemma Chain.indecomp (h : Chain a b v) (hN : Submodule.span (UT K n) {v} = N) :
    IsIndecomposable N := by
  have hv : v ∈ N := hN ▸ Submodule.mem_span_singleton_self v
  refine ⟨N.ne_bot_iff.mpr ⟨v, hv, h.ne⟩, ?_⟩
  intro U W hsup hinf
  have hu : U ≤ N := hsup ▸ (show U ≤ U ⊔ W from le_sup_left)
  have hw : W ≤ N := hsup ▸ (show W ≤ U ⊔ W from le_sup_right)
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hsup.symm ▸ hv : v ∈ U ⊔ W)
  obtain ⟨A, hA⟩ := Submodule.mem_span_singleton.mp (hN.symm ▸ hu hx :
    x ∈ Submodule.span (UT K n) {v})
  have he : E K b b • x = A.val b b • v := by
    rw [← hA, probe le_rfl h.fixed, h.fixed]
  by_cases hc : A.val b b = 0
  · have hvw : v ∈ W := by
      have hz : E K b b • (x + y) = v := by rw [hxy, h.fixed]
      rw [smul_add, he, hc, zero_smul, zero_add] at hz
      exact hz ▸ W.smul_mem _ hy
    have hnw : N ≤ W := hN ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr hvw
    left
    exact eq_bot_iff.mpr (hinf ▸ (show U ≤ U ⊓ W from le_inf le_rfl (hu.trans hnw)))
  · have hvu : v ∈ U := by
      have ht := U.smul_of_tower_mem (A.val b b)⁻¹ (U.smul_mem (E K b b) hx)
      rwa [he, inv_smul_smul₀ hc] at ht
    have hnu : N ≤ U := hN ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr hvu
    right
    exact eq_bot_iff.mpr (hinf ▸ (show W ≤ U ⊓ W from le_inf (hw.trans hnu) le_rfl))

lemma Chain.dim (h : Chain a b v) (hN : Submodule.span (UT K n) {v} = N) :
    dimVec K n X N = vec n (a, b.val + 1) := by
  funext i
  have hs : Submodule.span K ((fun x : X => E K i i • x) '' (N : Set X)) =
      Submodule.span K {E K i b • v} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨A, rfl⟩ := Submodule.mem_span_singleton.mp (hN.symm ▸ hx :
        x ∈ Submodule.span (UT K n) {v})
      exact Submodule.mem_span_singleton.mpr ⟨A.val i b, (probe le_rfl h.fixed A).symm⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      apply Submodule.subset_span
      refine ⟨E K i b • v, N.smul_mem _ (hN ▸ Submodule.mem_span_singleton_self v), ?_⟩
      change E K i i • (E K i b • v) = E K i b • v
      rw [← mul_smul]
      rw [E_mul_left]
  unfold dimVec
  rw [← E_diag, hs]
  change _ = if a ≤ i.val ∧ i.val < b.val + 1 then (1 : ℚ) else 0
  split_ifs with hi
  · have hn := (h.support i).mpr ⟨hi.1, Nat.le_of_lt_succ hi.2⟩
    rw [finrank_span_singleton hn, Nat.cast_one]
  · have hz : E K i b • v = 0 := by
      by_contra hn
      obtain ⟨h₁, h₂⟩ := (h.support i).mp hn
      exact hi ⟨h₁, Nat.lt_succ_of_le h₂⟩
    rw [hz, Submodule.span_zero_singleton, finrank_bot, Nat.cast_zero]

lemma Chain.sub_cyclic (h : Chain a b v) (hN : Submodule.span (UT K n) {v} = N) :
    ∃ u : N, Cyclic (X := of (UT K n) N) a b u ∧ u.val = v := by
  let u : N := ⟨v, hN ▸ Submodule.mem_span_singleton_self v⟩
  refine ⟨u, ⟨⟨h.le, Subtype.ext h.fixed, ?_⟩, ?_⟩, rfl⟩
  · intro i
    rw [← h.support]
    exact not_congr ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
  · rintro ⟨x, hx⟩
    rw [← hN] at hx
    obtain ⟨A, hA⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨A, Subtype.ext hA⟩

lemma Cyclic.pushed (h : Cyclic a b v) (f : X →ₗ[UT K n] Y) (hf : Function.Injective f) :
    Chain (X := Y) a b (f v) ∧ Submodule.span (UT K n) {f v} = LinearMap.range f := by
  constructor
  · refine ⟨h.le, ?_, ?_⟩
    · rw [← map_smul, h.fixed]
    · intro i
      rw [← map_smul, ← h.support]
      exact not_congr ⟨fun he => hf (he.trans (map_zero f).symm),
        fun he => by rw [he, map_zero]⟩
  · refine le_antisymm
      ((Submodule.span_singleton_le_iff_mem (f v) (LinearMap.range f)).mpr ⟨v, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨A, rfl⟩ := h.gen x
    exact Submodule.mem_span_singleton.mpr ⟨A, (map_smul f A v).symm⟩

end Summands

section Generators

variable {K : Type} [Field K] {n : ℕ}

-- Forget all but the part of column b in rows at least a.
set_option maxHeartbeats 700000 in
lemma interval_exists (K : Type) [Field K] (a : ℕ) (b : Fin n) (hab : a ≤ b.val) :
    ∃ (X : ModuleCat.{0} (UT K n)) (v : X), Cyclic a b v := by
  let J : Submodule (UT K n) (UT K n) := {
    carrier := {A | ∀ i : Fin n, a ≤ i.val → A.val i b = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := by
      intro A B hA hB i hi
      change A.val i b + B.val i b = 0
      rw [hA i hi, hB i hi, zero_add]
    smul_mem' := by
      intro A B hB i hi
      change (A.val * B.val) i b = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      rcases le_or_gt i j with hij | hij
      · rw [hB j (hi.trans hij), mul_zero]
      · rw [below A hij, zero_mul] }
  let X : ModuleCat.{0} (UT K n) := of (UT K n) ((UT K n) ⧸ J)
  let v : X := J.mkQ 1
  have hact (A : UT K n) : A • v = J.mkQ A := by
    change A • (J.mkQ 1) = J.mkQ A
    rw [← map_smul, smul_eq_mul, mul_one]
  have hz (A : UT K n) : A • v = 0 ↔ ∀ i : Fin n, a ≤ i.val → A.val i b = 0 := by
    rw [hact]
    exact Submodule.Quotient.mk_eq_zero J (x := A)
  refine ⟨X, v, ⟨⟨hab, ?_, ?_⟩, ?_⟩⟩
  · rw [hact]
    apply (Submodule.Quotient.eq J (x := E K b b) (y := 1)).mpr
    intro i _
    change (E K b b).val i b - (1 : Matrix (Fin n) (Fin n) K) i b = 0
    rw [E_val K le_rfl, Matrix.single_apply, Matrix.one_apply]
    by_cases hi : i = b
    · subst i
      simp
    · simp [hi, Ne.symm hi]
  · intro i
    constructor
    · intro hi
      have hib : i ≤ b := by
        by_contra! h
        exact hi (by rw [E_zero K h, zero_smul])
      refine ⟨?_, hib⟩
      by_contra! hai
      apply hi
      apply (hz _).mpr
      intro j hj
      rw [E_val K hib, Matrix.single_apply, if_neg]
      rintro ⟨rfl, _⟩
      omega
    · rintro ⟨hai, hib⟩ h
      have ht := (hz _).mp h i hai
      rw [E_val K hib, Matrix.single_apply_same] at ht
      exact one_ne_zero ht
  · intro x
    obtain ⟨A, hA⟩ := J.mkQ_surjective x
    exact ⟨A, (hact A).trans hA⟩

variable {X Y : ModuleCat.{0} (UT K n)} {a c : ℕ} {b d : Fin n} {v : X} {w : Y}

lemma Cyclic.finite (h : Cyclic a b v) : Module.Finite (UT K n) X :=
  Module.Finite.of_surjective (LinearMap.toSpanSingleton (UT K n) X v) h.gen

lemma Cyclic.hom_ext (h : Cyclic a b v) {f g : X ⟶ Y} (he : f.hom v = g.hom v) :
    f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨A, rfl⟩ := h.gen x
  rw [map_smul, map_smul, he]

lemma Cyclic.nonzero (h : Cyclic a b v) {f : X ⟶ Y} (hf : f ≠ 0) :
    f.hom v ≠ 0 := fun he => hf (h.hom_ext (f := f) (g := 0) he)

lemma Cyclic.lift (h : Cyclic a b v) (w : Y)
    (hw : ∀ A : UT K n, A • v = 0 → A • w = 0) :
    ∃ f : X ⟶ Y, f.hom v = w := by
  let p := LinearMap.toSpanSingleton (UT K n) X v
  let q := LinearMap.toSpanSingleton (UT K n) Y w
  have hp : Function.Surjective p := h.gen
  have hk : LinearMap.ker p ≤ LinearMap.ker q := fun A hA => hw A hA
  let f := ((LinearMap.ker p).liftQ q hk).comp (p.quotKerEquivOfSurjective hp).symm.toLinearMap
  have hf (A : UT K n) : f (p A) = q A := by
    change (LinearMap.ker p).liftQ q hk ((p.quotKerEquivOfSurjective hp).symm (p A)) = q A
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  refine ⟨ofHom f, ?_⟩
  have hh : f ((1 : UT K n) • v) = (1 : UT K n) • w := hf 1
  rw [one_smul, one_smul] at hh
  exact hh

lemma Cyclic.iso (h : Cyclic a b v) (g : Cyclic a b w) : Nonempty (X ≅ Y) := by
  obtain ⟨f, hf⟩ := h.lift w (fun A hA => (g.toChain.ann A).mpr ((h.toChain.ann A).mp hA))
  obtain ⟨p, hp⟩ := g.lift v (fun A hA => (h.toChain.ann A).mpr ((g.toChain.ann A).mp hA))
  refine ⟨⟨f, p, h.hom_ext ?_, g.hom_ext ?_⟩⟩
  · change p.hom (f.hom v) = v
    rw [hf, hp]
  · change f.hom (p.hom w) = w
    rw [hp, hf]

lemma Cyclic.hom_order (h : Cyclic a b v) (g : Cyclic c d w) {f : X ⟶ Y}
    (hf : f ≠ 0) : a ≤ c ∧ b ≤ d := by
  have hn := h.nonzero hf
  have he : E K b b • f.hom v = f.hom v := by rw [← map_smul, h.fixed]
  obtain ⟨hcb, hbd⟩ := g.support_of_ne he hn
  obtain ⟨s, hs⟩ := g.at_vertex he
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hs
    exact hn hs.symm
  let i : Fin n := ⟨c, lt_of_le_of_lt g.le d.isLt⟩
  have hi : E K i b • v ≠ 0 := by
    intro hz
    have hy : E K i b • f.hom v = 0 := by rw [← map_smul, hz, map_zero]
    rw [← hs, smul_comm (E K i b) s, ← mul_smul, E_mul K (show i ≤ b from hcb) hbd] at hy
    exact (smul_ne_zero hs0 ((g.support i).mpr ⟨le_rfl, g.le⟩)) hy
  exact ⟨((h.support i).mp hi).1, hbd⟩

lemma Cyclic.lift_fixed (h : Cyclic 0 b v) {y : Y} (hy : E K b b • y = y) :
    ∃ f : X ⟶ Y, f.hom v = y := by
  apply h.lift y
  intro A hA
  apply by_vertices
  intro i
  rw [probe le_rfl hy, (h.toChain.ann A).mp hA i (Nat.zero_le _), zero_smul]

lemma Cyclic.projective (h : Cyclic 0 b v) : Projective X := by
  constructor
  intro Z T f e he
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective e).mp he (f.hom v)
  change e.hom z = f.hom v at hz
  obtain ⟨p, hp⟩ := h.lift_fixed (Y := Z) (y := E K b b • z)
    (by rw [← mul_smul, E_mul_left])
  refine ⟨p, h.hom_ext ?_⟩
  change e.hom (p.hom v) = f.hom v
  rw [hp, map_smul, hz, ← map_smul, h.fixed]

end Generators

section Extensions

open CategoryTheory.Abelian

variable {K : Type} [Field K] {n : ℕ}
  {X Y L P : ModuleCat.{0} (UT K n)}

def Boundary (i : L ⟶ P) (X Y : ModuleCat.{0} (UT K n)) : Prop :=
  ∃ δ : (L ⟶ Y) →ₗ[K] Ext.{0} X Y 1, Function.Surjective δ ∧
    ∀ f, δ f = 0 ↔ ∃ g : P ⟶ Y, i ≫ g = f

set_option maxHeartbeats 800000 in
lemma connecting {S : ShortComplex (ModuleCat.{0} (UT K n))} (hs : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{0} (UT K n)) : Boundary S.f S.X₃ Y := by
  let δ : (S.X₁ ⟶ Y) →ₗ[K] Ext.{0} S.X₃ Y 1 :=
    (hs.extClass.precompOfLinear K Y (show 1 + 0 = 1 from rfl)).comp
      (Ext.linearEquiv₀ (R := K) (X := S.X₁) (Y := Y)).symm.toLinearMap
  have hd (f : S.X₁ ⟶ Y) : δ f = hs.extClass.comp (Ext.mk₀ f) (add_zero 1) := rfl
  refine ⟨δ, ?_, ?_⟩
  · intro e
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ hs Y e
      (Ext.eq_zero_of_projective (n := 0) _) (add_zero 1)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective S.X₁ Y).surjective x
    exact ⟨f, (hd f).trans hx⟩
  · intro f
    rw [hd]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hs Y (Ext.mk₀ f) (add_zero 1) h
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective S.X₂ Y).surjective x
      rw [Ext.mk₀_comp_mk₀] at hx
      exact ⟨g, (Ext.mk₀_bijective S.X₁ Y).injective hx⟩
    · rintro ⟨g, rfl⟩
      rw [← Ext.mk₀_comp_mk₀]
      exact hs.extClass_comp_assoc (Ext.mk₀ g)

variable {a c : ℕ} {b d j : Fin n} {v : X} {w : Y} {u : P} {t : L}

set_option maxHeartbeats 800000 in
lemma kernel_interval (hp : Cyclic 0 b u) (hx : Cyclic (j.val + 1) b v)
    (g : P ⟶ X) (hg : g.hom u = v) :
    Chain 0 j (E K j b • u) ∧
      Submodule.span (UT K n) {E K j b • u} = LinearMap.ker g.hom := by
  have hjb : j ≤ b := Nat.le_of_succ_le hx.le
  constructor
  · refine ⟨Nat.zero_le _, ?_, ?_⟩
    · rw [← mul_smul, E_mul_left]
    · intro i
      rcases le_or_gt i j with hij | hij
      · rw [← mul_smul, E_mul K hij hjb, hp.support]
        exact iff_of_true ⟨Nat.zero_le _, hij.trans hjb⟩ ⟨Nat.zero_le _, hij⟩
      · rw [E_zero K hij, zero_smul]
        simp [not_le.mpr hij]
  · apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, map_smul, hg]
      by_contra hn
      have := ((hx.support j).mp hn).1
      omega
    · intro x h
      obtain ⟨A, rfl⟩ := hp.gen x
      rw [LinearMap.mem_ker, map_smul, hg, hx.toChain.ann] at h
      obtain ⟨B, hB⟩ := column_exists j (fun i => A.val i b)
      apply Submodule.mem_span_singleton.mpr
      refine ⟨B, ?_⟩
      rw [← mul_smul, ← sub_eq_zero, ← sub_smul, hp.toChain.ann]
      intro i _
      change (B.val * (E K j b).val) i b - A.val i b = 0
      rw [E_val K hjb, Matrix.mul_single_apply_same, mul_one]
      rcases le_or_gt i j with hij | hij
      · rw [hB i hij, sub_self]
      · rw [below B hij, h i hij, sub_self]

set_option maxHeartbeats 900000 in
lemma resolution (hx : Cyclic (j.val + 1) b v) (Y : ModuleCat.{0} (UT K n)) :
    ∃ (L P : ModuleCat.{0} (UT K n)) (t : L) (u : P) (i : L ⟶ P),
      Cyclic 0 j t ∧ Cyclic 0 b u ∧ i.hom t = E K j b • u ∧ Boundary i X Y := by
  obtain ⟨P, u, hp⟩ := interval_exists K 0 b (Nat.zero_le _)
  obtain ⟨g, hg⟩ := hp.lift_fixed (Y := X) (y := v) hx.fixed
  have hsur : Function.Surjective g.hom := by
    intro x
    obtain ⟨A, rfl⟩ := hx.gen x
    exact ⟨A • u, by rw [map_smul, hg]⟩
  obtain ⟨hk, he⟩ := kernel_interval hp hx g hg
  obtain ⟨t, ht, hval⟩ := hk.sub_cyclic he
  refine ⟨of (UT K n) (LinearMap.ker g.hom), P, t, u,
    ofHom (LinearMap.ker g.hom).subtype, ht, hp, hval, ?_⟩
  letI : Projective (LinearMap.shortComplexKer g.hom).X₂ := hp.projective
  exact connecting (LinearMap.shortExact_shortComplexKer hsur) Y

lemma one_generator {V : Type} [AddCommGroup V] [Module K V] (z : V)
    (h : ∀ x : V, ∃ s : K, s • z = x) (Q : Prop) [Decidable Q] (hq : z ≠ 0 ↔ Q) :
    Module.Finite K V ∧ Module.finrank K V = if Q then 1 else 0 := by
  refine ⟨Module.Finite.of_surjective (LinearMap.toSpanSingleton K V z) h, ?_⟩
  split_ifs with hs
  · exact (finrank_eq_one_iff_of_nonzero' (K := K) z (hq.mpr hs)).mpr h
  · have hz : z = 0 := by
      by_contra hn
      exact hs (hq.mp hn)
    have ht : ∀ x : V, x = 0 := by
      intro x
      obtain ⟨s, rfl⟩ := h x
      rw [hz, smul_zero]
    letI : Subsingleton V := ⟨fun x y => (ht x).trans (ht y).symm⟩
    exact Module.finrank_zero_of_subsingleton

lemma Cyclic.hom_gen (hl : Cyclic 0 j t) (hy : Cyclic c d w) :
    ∃ f : L ⟶ Y, f.hom t = E K j d • w ∧ ∀ g : L ⟶ Y, ∃ s : K, s • f = g := by
  obtain ⟨f, hf⟩ := hl.lift_fixed (Y := Y) (y := E K j d • w)
    (by rw [← mul_smul, E_mul_left])
  refine ⟨f, hf, ?_⟩
  intro g
  have he : E K j j • g.hom t = g.hom t := by rw [← map_smul, hl.fixed]
  obtain ⟨s, hs⟩ := hy.at_vertex he
  refine ⟨s, hl.hom_ext ?_⟩
  change s • f.hom t = g.hom t
  rw [hf, hs]

lemma restriction (hl : Cyclic 0 j t) (hp : Cyclic 0 b u) (hy : Cyclic c d w)
    (hjb : j ≤ b) (i : L ⟶ P) (hi : i.hom t = E K j b • u)
    (f : L ⟶ Y) (hf : f.hom t = E K j d • w) :
    (¬ ∃ g : P ⟶ Y, i ≫ g = f) ↔ c ≤ j.val ∧ j ≤ d ∧ d < b := by
  constructor
  · intro h
    have hn : E K j d • w ≠ 0 := by
      intro hz
      apply h
      refine ⟨0, hl.hom_ext ?_⟩
      rw [hf, hz, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply]
    obtain ⟨hc, hd⟩ := (hy.support j).mp hn
    refine ⟨hc, hd, ?_⟩
    by_contra! hbd
    obtain ⟨g, hg⟩ := hp.lift_fixed (Y := Y) (y := E K b d • w)
      (by rw [← mul_smul, E_mul_left])
    apply h
    refine ⟨g, hl.hom_ext ?_⟩
    change g.hom (i.hom t) = f.hom t
    rw [hi, map_smul, hg, ← mul_smul, E_mul K hjb hbd, hf]
  · rintro ⟨hc, hd, hdb⟩ ⟨g, rfl⟩
    have hg : g = 0 := by
      by_contra hn
      exact (not_le.mpr hdb) (hp.hom_order hy hn).2
    have hn := (hy.support j).mpr ⟨hc, hd⟩
    apply hn
    rw [← hf, hg, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
      LinearMap.zero_apply]

set_option maxHeartbeats 900000 in
lemma ext_succ (hx : Cyclic (j.val + 1) b v) (hy : Cyclic c d w) :
    Module.Finite K (Ext.{0} X Y 1) ∧ Module.finrank K (Ext.{0} X Y 1) =
      if Cross (c, d.val + 1) (j.val + 1, b.val + 1) then 1 else 0 := by
  obtain ⟨L, P, t, u, i, hl, hp, hi, δ, hsur, hker⟩ := resolution hx Y
  obtain ⟨f, hf, hgen⟩ := hl.hom_gen hy
  refine one_generator (δ f) ?_ (Cross (c, d.val + 1) (j.val + 1, b.val + 1)) ?_
  · intro x
    obtain ⟨g, rfl⟩ := hsur x
    obtain ⟨s, rfl⟩ := hgen g
    exact ⟨s, (map_smul δ s f).symm⟩
  · rw [ne_eq, hker, restriction hl hp hy (Nat.le_of_succ_le hx.le) i hi f hf]
    simp only [Cross]
    omega

lemma ext_interval (hx : Cyclic a b v) (hy : Cyclic c d w) :
    Module.Finite K (Ext.{0} X Y 1) ∧ Module.finrank K (Ext.{0} X Y 1) =
      if Cross (c, d.val + 1) (a, b.val + 1) then 1 else 0 := by
  cases a with
  | zero =>
    letI : Projective X := hx.projective
    have hn : ¬ Cross (c, d.val + 1) (0, b.val + 1) := fun h => Nat.not_lt_zero _ h.1
    refine one_generator (0 : Ext.{0} X Y 1) ?_ (Cross (c, d.val + 1) (0, b.val + 1)) ?_
    · intro e
      exact ⟨0, by rw [zero_smul, Ext.eq_zero_of_projective e]⟩
    · exact iff_of_false (not_not.mpr rfl) hn
  | succ a =>
    let j : Fin n := ⟨a, lt_trans (show a < b.val from hx.le) b.isLt⟩
    exact ext_succ (j := j) hx hy

end Extensions

section Products

open CategoryTheory.Abelian CategoryTheory.Limits

variable {K : Type} [Field K] {n : ℕ}
  {X : Fin n → ModuleCat.{0} (UT K n)} {M : ModuleCat.{0} (UT K n)}

lemma internal_equiv (N : Fin n → Submodule (UT K n) M) (h : DirectSum.IsInternal N) :
    Nonempty (M ≃ₗ[UT K n] (∀ i, N i)) := by
  have hb : Function.Bijective (DirectSum.coeLinearMap N) := h
  exact ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hb).symm.trans
    (DirectSum.linearEquivFunOnFintype (UT K n) (Fin n) (fun i => ↥(N i)))⟩

lemma internal_pi (X : Fin n → ModuleCat.{0} (UT K n)) :
    DirectSum.IsInternal
      (fun i => LinearMap.range (LinearMap.single (UT K n) (fun j => ↥(X j)) i)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, LinearMap.iSup_range_single (UT K n) (fun j => ↥(X j))⟩
  intro i
  have hd : Disjoint ({i} : Set (Fin n)) {j | j ≠ i} := by
    exact Set.disjoint_left.mpr (fun j hj h => h (Set.mem_singleton_iff.mp hj))
  simpa using LinearMap.disjoint_single_single (UT K n) (fun j => ↥(X j)) _ _ hd

-- In both variables the additive equivalence respects the scalar action.
set_option maxHeartbeats 1000000 in
lemma ext_bicone {B : Bicone X} (hB : B.IsBilimit)
    (h : ∀ i j, Module.Finite K (Ext.{0} (X i) (X j) 1)) :
    Module.finrank K (Ext.{0} B.pt B.pt 1) =
      ∑ i, ∑ j, Module.finrank K (Ext.{0} (X i) (X j) 1) := by
  let e : Ext.{0} B.pt B.pt 1 ≃ₗ[K] (∀ i, Ext.{0} (X i) B.pt 1) := {
    toAddEquiv := Ext.biproductAddEquiv hB B.pt 1
    map_smul' := by
      intro r x
      funext i
      exact Ext.comp_smul (Ext.mk₀ (B.ι i)) x (zero_add 1) r }
  let f (i : Fin n) : Ext.{0} (X i) B.pt 1 ≃ₗ[K] (∀ j, Ext.{0} (X i) (X j) 1) := {
    toAddEquiv := Ext.addEquivBiproduct (X i) hB 1
    map_smul' := by
      intro r x
      funext j
      exact Ext.smul_comp x (Ext.mk₀ (B.π j)) (add_zero 1) r }
  letI : ∀ i j, Module.Finite K (Ext.{0} (X i) (X j) 1) := h
  rw [(e.trans (LinearEquiv.piCongrRight f)).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => Module.finrank_pi_fintype K

set_option maxHeartbeats 900000 in
lemma ext_product (e : M ≃ₗ[UT K n] (∀ i, X i))
    (h : ∀ i j, Module.Finite K (Ext.{0} (X i) (X j) 1)) :
    Module.finrank K (Ext.{0} M M 1) =
      ∑ i, ∑ j, Module.finrank K (Ext.{0} (X i) (X j) 1) := by
  let B := biproduct.bicone X
  let p : M ≅ B.pt := e.toModuleIso ≪≫ (ModuleCat.biproductIsoPi X).symm
  let D : Bicone X := {
    pt := M
    π := fun i => p.hom ≫ B.π i
    ι := fun i => B.ι i ≫ p.inv
    ι_π := by
      intro i j
      rw [Category.assoc, Iso.inv_hom_id_assoc, B.ι_π] }
  have ht : ∑ i, D.π i ≫ D.ι i = 𝟙 D.pt := by
    change ∑ i, (p.hom ≫ B.π i) ≫ (B.ι i ≫ p.inv) = 𝟙 M
    have he : ∑ i, B.π i ≫ B.ι i = 𝟙 B.pt := IsBilimit.total (biproduct.isBilimit X)
    calc
      _ = p.hom ≫ (∑ i, B.π i ≫ B.ι i) ≫ p.inv := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = _ := by rw [he, Category.id_comp, Iso.hom_inv_id]
  exact ext_bicone (isBilimitOfTotal D ht) h

end Products

def InBox (l r : ℕ) (s : Finset Edge) : Prop := ∀ x ∈ s, Inside l r x

def conflicts (s : Finset Edge) : Finset (Edge × Edge) :=
  (s ×ˢ s).filter fun p => Cross p.1 p.2

structure Good (n : ℕ) (s : Finset Edge) : Prop where
  box : InBox 0 n s
  card : s.card = n
  indep : LinearIndepOn ℚ (vec n) (s : Set Edge)
  one : (conflicts s).card = 1

section Models

variable {K : Type} [Field K] {n : ℕ} {x y : Edge} {s t : Finset Edge}
  {M N : ModuleCat.{0} (UT K n)}

def Interval (X : ModuleCat.{0} (UT K n)) (x : Edge) : Prop :=
  ∃ (a : ℕ) (b : Fin n) (v : X), Cyclic a b v ∧ x = (a, b.val + 1)

def Model (M : ModuleCat.{0} (UT K n)) (s : Finset Edge) : Prop :=
  ∃ (e : Fin n ≃ ↥s) (X : Fin n → ModuleCat.{0} (UT K n)),
    (∀ i, Interval (X i) (e i).val) ∧ Nonempty (M ≃ₗ[UT K n] (∀ i, X i))

lemma exists_interval (K : Type) [Field K] (hx : Inside 0 n x) :
    ∃ X : ModuleCat.{0} (UT K n), Interval X x := by
  unfold Inside at hx
  let b : Fin n := ⟨x.2 - 1, by omega⟩
  obtain ⟨X, v, hv⟩ := interval_exists K x.1 b (by dsimp [b]; omega)
  exact ⟨X, x.1, b, v, hv, Prod.ext rfl (by dsimp [b]; omega)⟩

lemma Interval.ext_rank (h : Interval M x) (g : Interval N y) :
    Module.Finite K (Abelian.Ext.{0} M N 1) ∧
      Module.finrank K (Abelian.Ext.{0} M N 1) = if Cross y x then 1 else 0 := by
  obtain ⟨a, b, v, hv, rfl⟩ := h
  obtain ⟨c, d, w, hw, rfl⟩ := g
  exact ext_interval hv hw

lemma sum_enum {s : Finset Edge} (e : Fin n ≃ ↥s) (f : Edge → ℕ) :
    (∑ i, f (e i).val) = ∑ x ∈ s, f x :=
  (e.sum_comp (fun x : ↥s => f x.val)).trans (Finset.sum_coe_sort s f)

lemma Model.ext_rank (h : Model M s) :
    Module.finrank K (Abelian.Ext.{0} M M 1) = (conflicts s).card := by
  obtain ⟨e, X, hx, ⟨p⟩⟩ := h
  rw [ext_product (X := X) p (fun i j => ((hx i).ext_rank (hx j)).1)]
  calc
    _ = ∑ y ∈ s, ∑ x ∈ s, if Cross x y then 1 else 0 := by
      rw [← sum_enum e (fun y => ∑ x ∈ s, if Cross x y then 1 else 0)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← sum_enum e (fun x => if Cross x (e i).val then 1 else 0)]
      exact Finset.sum_congr rfl fun j _ => ((hx i).ext_rank (hx j)).2
    _ = ∑ p ∈ s ×ˢ s, if Cross p.1 p.2 then 1 else 0 :=
      (Finset.sum_product_right s s (fun p => if Cross p.1 p.2 then (1 : ℕ) else 0)).symm
    _ = _ := by simp only [Finset.sum_boole, Nat.cast_id, conflicts]

lemma enum_indep (e : Fin n ≃ ↥s) :
    LinearIndependent ℚ (fun i => vec n (e i).val) ↔
      LinearIndepOn ℚ (vec n) (s : Set Edge) :=
  linearIndependent_equiv (R := ℚ) (f := fun x : ↥s => vec n x.val) e

lemma enumerate (g : Fin n → Edge) (hg : Function.Injective g) :
    ∃ (s : Finset Edge) (e : Fin n ≃ ↥s), ∀ i, (e i).val = g i := by
  let s := Finset.univ.image g
  let f : Fin n → ↥s := fun i => ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact hg (congrArg Subtype.val hij)
    · intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩
  exact ⟨s, Equiv.ofBijective f hf, fun _ => rfl⟩

set_option maxHeartbeats 1000000 in
lemma module_model (A : K0BasisModule K n) :
    ∃ s : Finset Edge, Good n s ∧ Model A.val s := by
  classical
  obtain ⟨N, hN, hind, hli⟩ := A.property.2.1
  choose a b v hc hs using fun i => classify (X := A.val) (hind i)
  let g : Fin n → Edge := fun i => (a i, (b i).val + 1)
  have hd : (fun i => dimVec K n A.val (N i)) = fun i => vec n (g i) :=
    funext fun i => (hc i).dim (hs i)
  rw [hd] at hli
  have hg : Function.Injective g := fun _ _ h => hli.injective (congrArg (vec n) h)
  obtain ⟨s, e, he⟩ := enumerate g hg
  let X : Fin n → ModuleCat.{0} (UT K n) := fun i => of (UT K n) (N i)
  have hx : ∀ i, Interval (X i) (e i).val := by
    intro i
    obtain ⟨u, hu, _⟩ := (hc i).sub_cyclic (hs i)
    exact ⟨a i, b i, u, hu, he i⟩
  have hm : Model A.val s := ⟨e, X, hx, internal_equiv N hN⟩
  refine ⟨s, ⟨?_, ?_, (enum_indep e).mp ?_, hm.ext_rank.symm.trans A.property.2.2⟩, hm⟩
  · intro x h
    obtain ⟨i, hi⟩ := e.surjective ⟨x, h⟩
    have heq : x = g i := (congrArg Subtype.val hi).symm.trans (he i)
    rw [heq]
    exact ⟨Nat.zero_le _, Nat.lt_succ_of_le (hc i).le, (b i).isLt⟩
  · simpa using Fintype.card_congr e.symm
  · simpa only [he] using hli

lemma Interval.finite (h : Interval M x) : Module.Finite (UT K n) M := by
  obtain ⟨_, _, _, hc, _⟩ := h
  exact hc.finite

lemma Interval.image (h : Interval M x) (f : M →ₗ[UT K n] N) (hf : Function.Injective f) :
    IsIndecomposable (LinearMap.range f) ∧ dimVec K n N (LinearMap.range f) = vec n x := by
  obtain ⟨_, _, _, hc, rfl⟩ := h
  obtain ⟨hg, hs⟩ := hc.pushed f hf
  exact ⟨hg.indecomp hs, hg.dim hs⟩

set_option maxHeartbeats 900000 in
lemma good_module (K : Type) [Field K] (h : Good n s) :
    ∃ A : K0BasisModule K n, Model A.val s := by
  classical
  let e := (Finset.equivFinOfCardEq h.card).symm
  choose X hx using fun i : Fin n => exists_interval K (h.box _ (e i).property)
  let M : ModuleCat.{0} (UT K n) := of (UT K n) (∀ i, X i)
  have hm : Model M s := ⟨e, X, hx, ⟨LinearEquiv.refl _ _⟩⟩
  letI : ∀ i, Module.Finite (UT K n) (X i) := fun i => (hx i).finite
  have hfin : Module.Finite (UT K n) M :=
    Module.Finite.pi (R := UT K n) (M := fun i => ↥(X i))
  refine ⟨⟨M, hfin, ?_, hm.ext_rank.trans h.one⟩, hm⟩
  let f (i : Fin n) : X i →ₗ[UT K n] M := LinearMap.single (UT K n) (fun j => ↥(X j)) i
  have hi (i : Fin n) := (hx i).image (N := M) (f i)
    (Pi.single_injective (M := fun j => ↥(X j)) i)
  refine ⟨fun i => LinearMap.range (f i), internal_pi X, fun i => (hi i).1, ?_⟩
  rw [show (fun i => dimVec K n M (LinearMap.range (f i))) = fun i => vec n (e i).val
    from funext fun i => (hi i).2]
  exact (enum_indep e).mpr h.indep

lemma Interval.iso (h : Interval M x) (g : Interval N x) : Nonempty (M ≅ N) := by
  obtain ⟨a, b, v, hv, rfl⟩ := h
  obtain ⟨c, d, w, hw, he⟩ := g
  have ha : a = c := congrArg Prod.fst he
  have hb : b = d := Fin.ext (Nat.succ.inj (congrArg Prod.snd he))
  subst c
  subst d
  exact hv.iso hw

lemma Interval.eq_of_homs (h : Interval M x) (g : Interval N y)
    {f : M ⟶ N} {q : N ⟶ M} (hf : f ≠ 0) (hq : q ≠ 0) : x = y := by
  obtain ⟨a, b, v, hv, rfl⟩ := h
  obtain ⟨c, d, w, hw, rfl⟩ := g
  obtain ⟨h₁, h₂⟩ := hv.hom_order hw hf
  obtain ⟨h₃, h₄⟩ := hw.hom_order hv hq
  rw [le_antisymm h₁ h₃, le_antisymm h₂ h₄]

lemma Model.iso (h : Model M s) (g : Model N s) : Nonempty (M ≅ N) := by
  classical
  obtain ⟨e, X, hx, ⟨p⟩⟩ := h
  obtain ⟨d, Y, hy, ⟨q⟩⟩ := g
  let u := e.trans d.symm
  have hxy (i : Fin n) : Nonempty (X i ≅ Y (u i)) := by
    apply (hx i).iso
    simpa only [u, Equiv.trans_apply, Equiv.apply_symm_apply] using hy (u i)
  let f (i : Fin n) : X i ≃ₗ[UT K n] Y (u i) := (Classical.choice (hxy i)).toLinearEquiv
  let r := LinearEquiv.piCongrLeft (UT K n) (fun i => ↥(Y i)) u
  exact ⟨(((p.trans (LinearEquiv.piCongrRight f)).trans r).trans q.symm).toModuleIso⟩

-- A retract of the product has a nonzero composite through at least one factor.
set_option maxHeartbeats 800000 in
lemma retract_factor (h : Interval M x) (Y : Fin n → ModuleCat.{0} (UT K n))
    (f : M →ₗ[UT K n] (∀ i, Y i)) (g : (∀ i, Y i) →ₗ[UT K n] M)
    (hgf : ∀ z, g (f z) = z) :
    ∃ (j : Fin n) (p : M ⟶ Y j) (q : Y j ⟶ M), p ≠ 0 ∧ q ≠ 0 := by
  obtain ⟨a, b, v, hv, _⟩ := h
  have hn : ∃ j, g (Pi.single j (f v j)) ≠ 0 := by
    by_contra! hz
    apply hv.toChain.ne
    calc
      v = g (f v) := (hgf v).symm
      _ = g (∑ j, Pi.single j (f v j)) := congrArg g (Finset.univ_sum_single (f v)).symm
      _ = 0 := by rw [map_sum]; exact Finset.sum_eq_zero fun j _ => hz j
  obtain ⟨j, hj⟩ := hn
  let p : M ⟶ Y j := ofHom ((LinearMap.proj j).comp f)
  let q : Y j ⟶ M := ofHom (g.comp (LinearMap.single (UT K n) (fun i => ↥(Y i)) j))
  change q.hom (p.hom v) ≠ 0 at hj
  refine ⟨j, p, q, ?_, ?_⟩
  · intro he
    apply hj
    rw [he, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  · intro he
    apply hj
    rw [he, ModuleCat.hom_zero, LinearMap.zero_apply]

lemma Model.subset (h : Model M s) (g : Model N t) (z : M ≅ N) : s ⊆ t := by
  obtain ⟨e, X, hx, ⟨p⟩⟩ := h
  obtain ⟨d, Y, hy, ⟨q⟩⟩ := g
  let u := (p.symm.trans z.toLinearEquiv).trans q
  intro x hxs
  obtain ⟨i, hi⟩ := e.surjective ⟨x, hxs⟩
  have hxi : Interval (X i) x := by simpa only [hi] using hx i
  let f := u.toLinearMap.comp (LinearMap.single (UT K n) (fun i => ↥(X i)) i)
  let r : (∀ i, Y i) →ₗ[UT K n] X i := (LinearMap.proj i).comp u.symm.toLinearMap
  have hrf : ∀ v, r (f v) = v := by
    intro v
    change u.symm (u (Pi.single i v)) i = v
    rw [u.symm_apply_apply, Pi.single_eq_same]
  obtain ⟨j, _, _, hf, hr⟩ := retract_factor hxi Y f r hrf
  rw [hxi.eq_of_homs (hy j) hf hr]
  exact (d j).property

lemma classes (K : Type) [Field K] (n : ℕ) :
    Nonempty ({s : Finset Edge // Good n s} ≃ K0BasisClass K n) := by
  classical
  choose A hA using fun s : {s : Finset Edge // Good n s} => good_module K s.property
  let f : {s : Finset Edge // Good n s} → K0BasisClass K n :=
    fun s => Quotient.mk (isoSetoid K n) (A s)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro s t he
    change Quotient.mk (isoSetoid K n) (A s) = Quotient.mk (isoSetoid K n) (A t) at he
    have hi : Nonempty ((A s).val ≅ (A t).val) :=
      Quotient.exact (s := isoSetoid K n) he
    obtain ⟨z⟩ := hi
    exact Subtype.ext (Finset.Subset.antisymm ((hA s).subset (hA t) z)
      ((hA t).subset (hA s) z.symm))
  · intro q
    change Quotient (isoSetoid K n) at q
    obtain ⟨B, rfl⟩ := Quotient.exists_rep q
    obtain ⟨s, hs, hm⟩ := module_model B
    refine ⟨⟨s, hs⟩, ?_⟩
    change Quotient.mk (isoSetoid K n) (A ⟨s, hs⟩) = Quotient.mk (isoSetoid K n) B
    exact Quotient.sound ((hA ⟨s, hs⟩).iso hm)

end Models

section Rigidity

variable {l r k n : ℕ} {s t : Finset Edge} {x y : Edge}

def Rigid (s : Finset Edge) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ Cross x y

def Compatible (x y : Edge) : Prop := ¬ Cross x y ∧ ¬ Cross y x


lemma Rigid.compat (h : Rigid s) (hx : x ∈ s) (hy : y ∈ s) : Compatible x y :=
  ⟨h x hx y hy, h y hy x hx⟩

lemma Rigid.mono (h : Rigid s) (ht : t ⊆ s) : Rigid t :=
  fun x hx y hy => h x (ht hx) y (ht hy)

lemma Rigid.insert (h : Rigid s) (hx : ∀ y ∈ s, Compatible x y) : Rigid (insert x s) := by
  intro u hu v hv
  rw [Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;>
    rcases hv with rfl | hv
  · exact fun h => (lt_irrefl _) h.1
  · exact (hx v hv).1
  · exact (hx u hu).2
  · exact h u hu v hv

def Gap (s : Finset Edge) (x : Edge) (k : ℕ) : Prop :=
  x.1 ≤ k ∧ k < x.2 ∧ ∀ y ∈ s, y.1 ≤ k → k < y.2 →
    y = x ∨ x.2 - x.1 < y.2 - y.1

-- Take the largest right endpoint of a shorter interval starting at the same vertex.
lemma Rigid.gap (h : Rigid s) (hx : x ∈ s) (hx' : x.1 < x.2) :
    ∃ k, Gap s x k := by
  let t := Insert.insert x.1 ((s.filter fun y => y.1 = x.1 ∧ y.2 < x.2).image Prod.snd)
  obtain ⟨k, hk, hm⟩ := t.exists_max_image id ⟨x.1, Finset.mem_insert_self _ _⟩
  have hk₁ : x.1 ≤ k := hm x.1 (Finset.mem_insert_self _ _)
  have hk₂ : k < x.2 := by
    rcases Finset.mem_insert.mp hk with rfl | hh
    · exact hx'
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hh
      exact (Finset.mem_filter.mp hy).2.2
  refine ⟨k, hk₁, hk₂, ?_⟩
  intro y hy hy₁ hy₂
  have hyx := h y hy x hx
  unfold Cross at hyx
  have hleft : y.1 ≤ x.1 := by
    by_contra! hl
    rcases Finset.mem_insert.mp hk with he | he
    · omega
    · obtain ⟨z, hz, hez⟩ := Finset.mem_image.mp he
      obtain ⟨hzs, hzx, _⟩ := Finset.mem_filter.mp hz
      have hzy := h z hzs y hy
      unfold Cross at hzy
      change z.2 = k at hez
      omega
  have hr : x.2 ≤ y.2 := by
    by_contra! hh
    have he : y.1 = x.1 := by omega
    have hle : y.2 ≤ k := hm y.2 (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, he, hh⟩, rfl⟩)))
    omega
  rw [Prod.ext_iff]
  omega

lemma Rigid.bound (h : Rigid s) (hb : InBox l r s) : s.card ≤ r - l := by
  classical
  choose! p hp using fun x hx => h.gap hx (hb x hx).2.1
  rw [← Nat.card_Ico]
  apply Finset.card_le_card_of_injOn p
  · intro x hx
    have ha := hb x hx
    have hg := hp x hx
    exact Finset.mem_Ico.mpr ⟨ha.1.trans hg.1, hg.2.1.trans_le ha.2.2⟩
  · intro x hx y hy he
    obtain ⟨hx₁, hx₂, hx₃⟩ := hp x hx
    obtain ⟨hy₁, hy₂, hy₃⟩ := hp y hy
    rw [he] at hx₁ hx₂ hx₃
    rcases hx₃ y hy hy₁ hy₂ with hxy | hxy
    · exact hxy.symm
    rcases hy₃ x hx hx₁ hx₂ with hyx | hyx
    · exact hyx
    exact (lt_asymm hxy hyx).elim

lemma Rigid.indep (h : Rigid s) (hb : InBox 0 n s) :
    LinearIndepOn ℚ (vec n) (s : Set Edge) := by
  classical
  by_contra hi
  obtain ⟨f, hf, x, hx, hn⟩ := not_linearIndepOn_finset_iff.mp hi
  let t := s.filter fun y => f y ≠ 0
  obtain ⟨y, hy, hm⟩ := t.exists_max_image (fun y => y.2 - y.1)
    ⟨x, Finset.mem_filter.mpr ⟨hx, hn⟩⟩
  obtain ⟨hys, hny⟩ := Finset.mem_filter.mp hy
  obtain ⟨k, hk₁, hk₂, hk₃⟩ := h.gap hys (hb y hys).2.1
  let i : Fin n := ⟨k, hk₂.trans_le (hb y hys).2.2⟩
  have he := congrFun hf i
  rw [Finset.sum_apply, Finset.sum_eq_single y] at he
  · change f y * (if y.1 ≤ k ∧ k < y.2 then (1 : ℚ) else 0) = 0 at he
    rw [if_pos ⟨hk₁, hk₂⟩, mul_one] at he
    exact hny he
  · intro z hz hzy
    change f z * (if z.1 ≤ k ∧ k < z.2 then (1 : ℚ) else 0) = 0
    split_ifs with hh
    · have hlt := (hk₃ z hz hh.1 hh.2).resolve_left hzy
      have hz0 : f z = 0 := by
        by_contra hne
        exact (not_le.mpr hlt) (hm z (Finset.mem_filter.mpr ⟨hz, hne⟩))
      rw [hz0, zero_mul]
    · rw [mul_zero]
  · exact fun hy' => (hy' hys).elim

structure Tree (l r : ℕ) (s : Finset Edge) : Prop where
  le : l ≤ r
  box : InBox l r s
  rigid : Rigid s
  card : s.card = r - l

lemma Tree.maximal (h : Tree l r s) (hx : Inside l r x) (hc : ∀ y ∈ s, Compatible x y) :
    x ∈ s := by
  by_contra hn
  have hb : InBox l r (insert x s) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact h.box y hy
  have ht := (h.rigid.insert hc).bound hb
  rw [Finset.card_insert_of_notMem hn, h.card] at ht
  omega

lemma Tree.root (h : Tree l r s) (hl : l < r) : (l, r) ∈ s := by
  apply h.maximal (x := (l, r)) ⟨le_rfl, hl, le_rfl⟩
  intro y hy
  have ht := h.box y hy
  unfold Inside at ht
  simp only [Compatible, Cross]
  omega

lemma tree_zero (l : ℕ) (s : Finset Edge) : Tree l l s ↔ s = ∅ := by
  constructor
  · intro h
    exact Finset.card_eq_zero.mp (h.card.trans (Nat.sub_self _))
  · rintro rfl
    exact ⟨le_rfl, by simp [InBox], by simp [Rigid], by simp⟩

end Rigidity

def node (l r : ℕ) (s t : Finset Edge) : Finset Edge :=
  insert (l, r) (s ∪ t)

section Branches

variable {l k j r : ℕ} {s t u v : Finset Edge} {x : Edge}

lemma mem_node : x ∈ node l r s t ↔ x = (l, r) ∨ x ∈ s ∨ x ∈ t := by
  rw [node, Finset.mem_insert, Finset.mem_union]

lemma node_card (hs : InBox l k s) (ht : InBox (k + 1) r t) (hl : l ≤ k) (hr : k < r) :
    (node l r s t).card = s.card + t.card + 1 := by
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have ha := hs x hx
    have hb := ht x hy
    unfold Inside at ha hb
    omega
  have he : (l, r) ∉ s ∪ t := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (not_le.mpr hr) (hs _ h).2.2
    · exact (not_le.mpr (Nat.lt_succ_of_le hl)) (ht _ h).1
  rw [node, Finset.card_insert_of_notMem he, Finset.card_union_eq_card_add_card.mpr hd]

lemma separated (hs : InBox l k s) (ht : InBox (k + 1) r t)
    {x y : Edge} (hx : x ∈ s) (hy : y ∈ t) : Compatible x y := by
  have ha := hs x hx
  have hb := ht y hy
  unfold Inside at ha hb
  unfold Compatible Cross
  omega

lemma Tree.node_tree (hs : Tree l k s) (ht : Tree (k + 1) r t) :
    Tree l r (node l r s t) := by
  have hl := hs.le
  have hr := ht.le
  have hb : InBox l r (s ∪ t) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨h₁, h₂, h₃⟩ := hs.box x hx
      exact ⟨h₁, h₂, by omega⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ht.box x hx
      exact ⟨by omega, h₂, h₃⟩
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, show l < r by omega, le_rfl⟩
    · exact hb x hx
  · have hu : Rigid (s ∪ t) := by
      intro x hx y hy
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact hs.rigid x hx y hy
      · exact (separated hs.box ht.box hx hy).1
      · exact (separated hs.box ht.box hy hx).2
      · exact ht.rigid x hx y hy
    apply hu.insert
    intro y hy
    obtain ⟨h₁, _, h₂⟩ := hb y hy
    simp only [Compatible, Cross]
    omega
  · rw [node_card hs.box ht.box hl hr, hs.card, ht.card]
    omega

set_option maxHeartbeats 600000 in
lemma Tree.split (h : Tree l r s) (hlr : l < r) :
    ∃ (k : ℕ) (u v : Finset Edge), Tree l k u ∧ Tree (k + 1) r v ∧ s = node l r u v := by
  obtain ⟨k, hl, hr, hg⟩ := h.rigid.gap (h.root hlr) hlr
  change l ≤ k at hl
  change k < r at hr
  let u := s.filter fun x => x.2 ≤ k
  let v := s.filter fun x => k < x.1
  have hu : InBox l k u := by
    intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hx
    exact ⟨(h.box x ha).1, (h.box x ha).2.1, hb⟩
  have hv : InBox (k + 1) r v := by
    intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hx
    exact ⟨hb, (h.box x ha).2⟩
  have he : s = node l r u v := by
    ext x
    rw [mem_node]
    constructor
    · intro hx
      by_cases h₂ : x.2 ≤ k
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hx, h₂⟩))
      by_cases h₁ : k < x.1
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hx, h₁⟩))
      left
      apply (hg x hx (le_of_not_gt h₁) (lt_of_not_ge h₂)).resolve_right
      obtain ⟨hx₁, _, hx₂⟩ := h.box x hx
      change ¬ r - l < x.2 - x.1
      omega
    · rintro (rfl | hx | hx)
      · exact h.root hlr
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hx).1
  have ru : Rigid u := h.rigid.mono (Finset.filter_subset _ _)
  have rv : Rigid v := h.rigid.mono (Finset.filter_subset _ _)
  have cu := ru.bound hu
  have cv := rv.bound hv
  have hc := h.card
  rw [he, node_card hu hv hl hr] at hc
  exact ⟨k, u, v, ⟨hl, hu, ru, by omega⟩, ⟨hr, hv, rv, by omega⟩, he⟩

lemma node_cut_le (hs : Tree l k s) (hu : Tree l j u) (hv : Tree (j + 1) r v)
    (he : node l r s t = node l r u v) (hk : k < r) : k ≤ j := by
  by_contra! h
  have hj := hu.le
  have hx : (l, k) ∈ node l r u v := he ▸ mem_node.mpr (Or.inr (Or.inl (hs.root (by omega))))
  rcases mem_node.mp hx with ha | ha | ha
  · exact hk.ne (congrArg Prod.snd ha)
  · exact (not_le.mpr h) (hu.box _ ha).2.2
  · exact (not_le.mpr (Nat.lt_succ_of_le hj)) (hv.box _ ha).1

lemma node_parts (hs : Tree l k s) (ht : Tree (k + 1) r t) :
    (node l r s t).filter (fun x => x.2 ≤ k) = s ∧
      (node l r s t).filter (fun x => k < x.1) = t := by
  have hl := hs.le
  have hr := ht.le
  constructor
  · ext x
    rw [Finset.mem_filter, mem_node]
    constructor
    · rintro ⟨h, hx⟩
      rcases h with rfl | hx' | hx'
      · exact ((not_le.mpr (show k < r from hr)) hx).elim
      · exact hx'
      · obtain ⟨ha, hb, _⟩ := ht.box x hx'
        omega
    · exact fun hx => ⟨Or.inr (Or.inl hx), (hs.box x hx).2.2⟩
  · ext x
    rw [Finset.mem_filter, mem_node]
    constructor
    · rintro ⟨h, hx⟩
      rcases h with rfl | hx' | hx'
      · exact ((not_lt_of_ge hl) hx).elim
      · obtain ⟨_, ha, hb⟩ := hs.box x hx'
        omega
      · exact hx'
    · exact fun hx => ⟨Or.inr (Or.inr hx), (ht.box x hx).1⟩

lemma node_unique (hs : Tree l k s) (ht : Tree (k + 1) r t)
    (hu : Tree l j u) (hv : Tree (j + 1) r v) (he : node l r s t = node l r u v) :
    k = j ∧ s = u ∧ t = v := by
  have hkj := le_antisymm (node_cut_le hs hu hv he ht.le) (node_cut_le hu hs ht he.symm hv.le)
  subst j
  obtain ⟨h₁, h₂⟩ := node_parts hs ht
  rw [he, (node_parts hu hv).1] at h₁
  rw [he, (node_parts hu hv).2] at h₂
  exact ⟨rfl, h₁.symm, h₂.symm⟩

end Branches

def pool (r : ℕ) : Finset Edge :=
  Finset.range (r + 1) ×ˢ Finset.range (r + 1)

lemma InBox.subset_pool {l r : ℕ} {s : Finset Edge} (h : InBox l r s) : s ⊆ pool r := by
  intro x hx
  obtain ⟨_, h₁, h₂⟩ := h x hx
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

instance (l r : ℕ) (s : Finset Edge) : Decidable (InBox l r s) := by
  unfold InBox Inside
  infer_instance

instance (s : Finset Edge) : Decidable (Rigid s) := by
  unfold Rigid
  infer_instance

instance (l r : ℕ) (s : Finset Edge) : Decidable (Tree l r s) :=
  decidable_of_iff (l ≤ r ∧ InBox l r s ∧ Rigid s ∧ s.card = r - l)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.le, h.box, h.rigid, h.card⟩⟩

-- The second argument of trees is a length.
def trees (l n : ℕ) : Finset (Finset Edge) :=
  (pool (l + n)).powerset.filter (Tree l (l + n))

lemma mem_trees {l n : ℕ} {s : Finset Edge} :
    s ∈ trees l n ↔ Tree l (l + n) s := by
  rw [trees, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.box.subset_pool, h⟩⟩

lemma trees_zero (l : ℕ) : trees l 0 = {∅} := by
  ext s
  rw [mem_trees, Nat.add_zero, tree_zero, Finset.mem_singleton]

lemma trees_right {l i n : ℕ} {t : Finset Edge} (hi : i < n + 1) :
    t ∈ trees (l + i + 1) (n - i) ↔ Tree (l + i + 1) (l + (n + 1)) t := by
  rw [mem_trees, show l + i + 1 + (n - i) = l + (n + 1) by omega]

set_option maxHeartbeats 700000 in
lemma sum_trees (l n : ℕ) (F : Finset Edge → ℕ) :
    (∑ s ∈ trees l (n + 1), F s) =
      ∑ i ∈ Finset.range (n + 1), ∑ s ∈ trees l i, ∑ t ∈ trees (l + i + 1) (n - i),
        F (node l (l + (n + 1)) s t) := by
  let D (i : ℕ) := trees l i ×ˢ trees (l + i + 1) (n - i)
  let A := (Finset.range (n + 1)).sigma D
  let f (p : Σ _ : ℕ, Finset Edge × Finset Edge) := node l (l + (n + 1)) p.2.1 p.2.2
  have ha (i : ℕ) (s t : Finset Edge) : (⟨i, (s, t)⟩ : Σ _ : ℕ, Finset Edge × Finset Edge) ∈ A ↔
      i < n + 1 ∧ Tree l (l + i) s ∧ Tree (l + i + 1) (l + (n + 1)) t := by
    change _ ∈ (Finset.range (n + 1)).sigma D ↔ _
    rw [Finset.mem_sigma]
    change i ∈ Finset.range (n + 1) ∧ (s, t) ∈ trees l i ×ˢ trees (l + i + 1) (n - i) ↔ _
    rw [Finset.mem_range, Finset.mem_product]
    constructor
    · rintro ⟨hi, hs, ht⟩
      exact ⟨hi, mem_trees.mp hs, (trees_right hi).mp ht⟩
    · rintro ⟨hi, hs, ht⟩
      exact ⟨hi, mem_trees.mpr hs, (trees_right hi).mpr ht⟩
  trans ∑ p ∈ A, F (f p)
  · symm
    refine Finset.sum_bij (fun p _ => f p) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨i, s, t⟩ hp
      obtain ⟨_, hs, ht⟩ := (ha i s t).mp hp
      exact mem_trees.mpr (hs.node_tree ht)
    · rintro ⟨i, s, t⟩ hp ⟨j, u, v⟩ hq he
      obtain ⟨_, hs, ht⟩ := (ha i s t).mp hp
      obtain ⟨_, hu, hv⟩ := (ha j u v).mp hq
      obtain ⟨hij, hsu, htv⟩ := node_unique hs ht hu hv he
      obtain rfl : i = j := Nat.add_left_cancel hij
      subst u
      subst v
      rfl
    · intro s hs
      obtain ⟨k, u, v, hu, hv, he⟩ := (mem_trees.mp hs).split (by omega)
      have hk := hu.le
      have hk' := hv.le
      have hki : l + (k - l) = k := by omega
      refine ⟨⟨k - l, u, v⟩, (ha (k - l) u v).mpr ⟨by omega, ?_⟩, he.symm⟩
      rw [hki]
      exact ⟨hu, hv⟩
  · unfold A
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_product (trees l i) (trees (l + i + 1) (n - i))
      (fun p => F (node l (l + (n + 1)) p.1 p.2))

lemma catalan_range (n : ℕ) :
    catalan (n + 1) = ∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i) := by
  rw [catalan_succ, Finset.sum_range]

lemma trees_card (l n : ℕ) : (trees l n).card = catalan n := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases n with
    | zero => rw [trees_zero, Finset.card_singleton, catalan_zero]
    | succ n =>
      calc
        _ = ∑ _s ∈ trees l (n + 1), (1 : ℕ) := by simp
        _ = _ := by
          rw [sum_trees l n (fun _ => 1), catalan_range]
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, ih i hi',
            ih (n - i) (by omega)]

def outer (x y : Edge) : Edge := (x.1, y.2)

def innerEdge (x y : Edge) : Edge := (y.1, x.2)

def Only (s : Finset Edge) (x y : Edge) : Prop :=
  ∀ z ∈ s, z ≠ x → Compatible z y

-- At an exchange x is retained, y is introduced, and d is deleted.
structure Mark (s : Finset Edge) (x y d : Edge) : Prop where
  left : x ∈ s
  cross : Cross x y
  cover : outer x y ∈ s
  del : d ∈ s
  kind : d = outer x y ∨ d = innerEdge x y
  only : Only s x y

abbrev Flag := Edge × Edge × Edge

instance (s : Finset Edge) (x y d : Edge) : Decidable (Mark s x y d) := by
  letI : Decidable (Only s x y) := by
    unfold Only Compatible
    infer_instance
  exact decidable_of_iff (x ∈ s ∧ Cross x y ∧ outer x y ∈ s ∧ d ∈ s ∧
    (d = outer x y ∨ d = innerEdge x y) ∧ Only s x y)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
      fun h => ⟨h.left, h.cross, h.cover, h.del, h.kind, h.only⟩⟩

def flags (s : Finset Edge) : Finset Flag :=
  (s ×ˢ (pool (s.sup Prod.snd) ×ˢ s)).filter fun p => Mark s p.1 p.2.1 p.2.2

def swapIn (s : Finset Edge) (y d : Edge) : Finset Edge := insert y (s.erase d)

section Exchanges

variable {l r n : ℕ} {s t : Finset Edge} {x y z d e : Edge}

lemma mem_flags : (x, y, d) ∈ flags s ↔ Mark s x y d := by
  rw [flags, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have he : y.2 ≤ s.sup Prod.snd := Finset.le_sup (f := Prod.snd) (b := outer x y) h.cover
  have hy : y.1 < y.2 := h.cross.2.1.trans_lt h.cross.2.2
  have hpool : y ∈ pool (s.sup Prod.snd) := by
    unfold pool
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  exact Finset.mem_product.mpr ⟨h.left, Finset.mem_product.mpr ⟨hpool, h.del⟩⟩

lemma Cross.ne (h : Cross x y) : x ≠ y := fun he => h.1.ne (congrArg Prod.fst he)

lemma Cross.outer_ne (h : Cross x y) : outer x y ≠ innerEdge x y := by
  intro he
  have hf := congrArg (fun e : Edge => e.1) he
  exact h.1.ne hf

lemma Cross.valid (h : Cross x y) (hb : Inside l r (outer x y)) : Inside l r y := by
  exact ⟨le_trans hb.1 h.1.le, h.2.1.trans_lt h.2.2, hb.2.2⟩

set_option maxHeartbeats 600000 in
lemma Cross.corners (h : Cross x y)
    (hz : z = x ∨ (Compatible z x ∧ Compatible z y)) :
    Compatible (outer x y) z ∧ Compatible (innerEdge x y) z := by
  rcases hz with rfl | hz
  · unfold Cross at h
    simp only [Compatible, Cross, outer, innerEdge]
    omega
  · unfold Compatible Cross at hz
    unfold Cross at h
    simp only [Compatible, Cross, outer, innerEdge]
    omega

lemma Cross.with_y (h : Cross x y) (hd : d = outer x y ∨ d = innerEdge x y) :
    Compatible d y := by
  unfold Cross at h
  rcases hd with rfl | rfl
  · simp only [Compatible, Cross, outer]
    omega
  · simp only [Compatible, Cross, innerEdge]
    omega

lemma Mark.kept (h : Mark s x y d) : x ≠ d := by
  intro he
  rcases h.kind with hd | hd
  · have hx := he.trans hd
    have hf := congrArg (fun e : Edge => e.2) hx
    exact h.cross.2.2.ne hf
  · have hx := he.trans hd
    have hf := congrArg (fun e : Edge => e.1) hx
    exact h.cross.1.ne hf

lemma Mark.absent (h : Mark s x y d) (hs : Rigid s) : y ∉ s :=
  fun hy => hs x h.left y hy h.cross

lemma Mark.middle (h : Mark s x y d) (hs : Tree l r s) (hp : y.1 < x.2) :
    innerEdge x y ∈ s := by
  have hb := hs.box x h.left
  apply hs.maximal (x := innerEdge x y) ⟨le_trans hb.1 h.cross.1.le, hp, hb.2.2⟩
  intro z hz
  refine (h.cross.corners (z := z) ?_).2
  by_cases he : z = x
  · exact Or.inl he
  · exact Or.inr ⟨hs.rigid.compat hz h.left, h.only z hz he⟩

set_option maxHeartbeats 600000 in
lemma vector_exchange (n : ℕ) (h : Cross x y) :
    vec n x + vec n y = vec n (outer x y) + vec n (innerEdge x y) := by
  funext i
  unfold Cross at h
  simp only [Pi.add_apply, vec, outer, innerEdge]
  split_ifs <;> first | rfl | omega | norm_num

def space (n : ℕ) (s : Finset Edge) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (vec n '' (s : Set Edge))

lemma in_space (n : ℕ) (hx : x ∈ s) : vec n x ∈ space n s :=
  Submodule.subset_span ⟨x, hx, rfl⟩

lemma in_space_inner (hm : y.1 < x.2 → innerEdge x y ∈ s) :
    vec n (innerEdge x y) ∈ space n s := by
  rcases lt_or_ge y.1 x.2 with hp | hp
  · exact in_space n (hm hp)
  · have he : vec n (innerEdge x y) = 0 := by
      funext i
      change (if y.1 ≤ i.val ∧ i.val < x.2 then (1 : ℚ) else 0) = 0
      exact if_neg (by omega)
    rw [he]
    exact (space n s).zero_mem

lemma outside_space (hi : LinearIndepOn ℚ (vec n) (s : Set Edge)) (hx : x ∈ s) :
    vec n x ∉ space n (s.erase x) := by
  unfold space
  rw [Finset.coe_erase]
  exact hi.notMem_span hx

lemma Mark.indep (h : Mark s x y d) (hs : Tree 0 n s) :
    LinearIndepOn ℚ (vec n) (swapIn s y d : Set Edge) := by
  have hi := hs.rigid.indep hs.box
  have ht := (hs.rigid.mono (Finset.erase_subset d s)).indep
    (n := n) (fun z hz => hs.box z (Finset.mem_of_mem_erase hz))
  rw [swapIn, Finset.coe_insert]
  apply ht.insert
  intro hy
  have hx : x ∈ s.erase d := Finset.mem_erase.mpr ⟨h.kept, h.left⟩
  have he := (space n (s.erase d)).add_mem (in_space n hx) hy
  rw [vector_exchange n h.cross] at he
  apply outside_space hi h.del
  rcases h.kind with hd | hd
  · have hm : vec n (innerEdge x y) ∈ space n (s.erase d) :=
      in_space_inner (x := x) (y := y) fun hp =>
        Finset.mem_erase.mpr
          ⟨fun heq => h.cross.outer_ne (hd.symm.trans heq.symm), h.middle hs hp⟩
    have hh := (space n (s.erase d)).sub_mem he hm
    rw [add_sub_cancel_right] at hh
    rw [← hd] at hh
    exact hh
  · have ho : outer x y ∈ s.erase d :=
      Finset.mem_erase.mpr ⟨fun heq => h.cross.outer_ne (heq.trans hd), h.cover⟩
    have hh := (space n (s.erase d)).sub_mem he (in_space n ho)
    rw [add_sub_cancel_left] at hh
    rw [← hd] at hh
    exact hh

lemma Mark.conflicts_eq (h : Mark s x y d) (hs : Rigid s) :
    conflicts (swapIn s y d) = {(x, y)} := by
  have hy : ∀ u ∈ s, ¬ Cross y u := by
    intro u hu
    by_cases he : u = x
    · subst u
      exact fun hc => (lt_asymm h.cross.1 hc.1)
    · exact (h.only u hu he).2
  ext p
  obtain ⟨u, v⟩ := p
  rw [conflicts, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hu, hv⟩, hc⟩
    change Cross u v at hc
    change u ∈ insert y (s.erase d) at hu
    change v ∈ insert y (s.erase d) at hv
    rw [Finset.mem_insert] at hu hv
    rcases hu with hu | hu <;>
      rcases hv with hv | hv
    · rw [hu, hv] at hc
      exact (hc.ne rfl).elim
    · rw [hu] at hc
      exact (hy _ (Finset.mem_of_mem_erase hv) hc).elim
    · rw [hv] at hc ⊢
      have hu' : u = x := by
        by_cases he : u = x
        · exact he
        · exact ((h.only u (Finset.mem_of_mem_erase hu) he).1 hc).elim
      exact Prod.ext hu' rfl
    · exact (hs u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hc).elim
  · intro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h.kept, h.left⟩),
      Finset.mem_insert_self _ _⟩, h.cross⟩

lemma Mark.good (h : Mark s x y d) (hs : Tree 0 n s) : Good n (swapIn s y d) := by
  refine ⟨?_, ?_, h.indep hs, by rw [h.conflicts_eq hs.rigid, Finset.card_singleton]⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h.cross.valid (hs.box _ h.cover)
    · exact hs.box _ (Finset.mem_of_mem_erase hz)
  · have hn : y ∉ s.erase d := fun hy => h.absent hs.rigid (Finset.mem_of_mem_erase hy)
    rw [swapIn, Finset.card_insert_of_notMem hn, Finset.card_erase_add_one h.del, hs.card,
      Nat.sub_zero]

lemma Mark.recover (h : Mark s x y d) (hs : Rigid s) :
    (swapIn s y d).erase y = s.erase d :=
  Finset.erase_insert (fun hy => h.absent hs (Finset.mem_of_mem_erase hy))

lemma Mark.outside (h : Mark s x y d) : outer x y ∉ s.erase d ↔ d = outer x y := by
  rw [Finset.mem_erase, and_iff_left h.cover, not_ne_iff, eq_comm]

lemma Mark.unique {x' y' : Edge} (h : Mark s x y d) (g : Mark t x' y' e)
    (hs : Rigid s) (ht : Rigid t) (he : swapIn s y d = swapIn t y' e) :
    s = t ∧ x = x' ∧ y = y' ∧ d = e := by
  have hc := h.conflicts_eq hs
  rw [he, g.conflicts_eq ht, Finset.singleton_inj] at hc
  obtain ⟨hx, hy⟩ := Prod.mk.inj hc
  subst x'
  subst y'
  have hr := h.recover hs
  rw [he, g.recover ht] at hr
  have hd : d = e := by
    by_cases ho : outer x y ∈ t.erase e
    · have hg := g.kind.resolve_left (fun hh => g.outside.mpr hh ho)
      rw [hr] at ho
      exact (h.kind.resolve_left (fun hh => h.outside.mpr hh ho)).trans hg.symm
    · have hg := g.outside.mp ho
      rw [hr] at ho
      exact (h.outside.mp ho).trans hg.symm
  subst e
  refine ⟨?_, rfl, rfl, rfl⟩
  exact (Finset.insert_erase h.del).symm.trans
    ((congrArg (insert d) hr.symm).trans (Finset.insert_erase g.del))

lemma Good.missing (h : Good n s) (hx : x ∈ s) (hy : y ∈ s) (hc : Cross x y) :
    ∃ d : Edge, (d = outer x y ∨ d = innerEdge x y) ∧ Inside 0 n d ∧
      d ∉ s.erase y ∧ (d = outer x y ∨ outer x y ∈ s.erase y) := by
  have ha := h.box x hx
  have hb := h.box y hy
  by_cases ho : outer x y ∈ s.erase y
  · have hbad : ¬ (y.1 < x.2 → innerEdge x y ∈ s.erase y) := by
      intro hi
      have hm : vec n (innerEdge x y) ∈ space n (s.erase y) := in_space_inner hi
      have hp := (space n (s.erase y)).add_mem (in_space n ho) hm
      rw [← vector_exchange n hc] at hp
      have hx' : x ∈ s.erase y := Finset.mem_erase.mpr ⟨hc.ne, hx⟩
      have hq := (space n (s.erase y)).sub_mem hp (in_space n hx')
      rw [add_sub_cancel_left] at hq
      exact outside_space h.indep hy hq
    have hlt : y.1 < x.2 := by
      by_contra hn
      exact hbad (fun ht => (hn ht).elim)
    exact ⟨innerEdge x y, Or.inr rfl, ⟨Nat.zero_le _, hlt, ha.2.2⟩,
      fun hh => hbad (fun _ => hh), Or.inr ho⟩
  · exact ⟨outer x y, Or.inl rfl, ⟨Nat.zero_le _, hc.1.trans hb.2.1, hb.2.2⟩, ho, Or.inl rfl⟩

set_option maxHeartbeats 700000 in
lemma Good.to_mark (h : Good n s) :
    ∃ (t : Finset Edge) (x y d : Edge), Tree 0 n t ∧ Mark t x y d ∧ swapIn t y d = s := by
  obtain ⟨⟨x, y⟩, he⟩ := Finset.card_eq_one.mp h.one
  have hm : (x, y) ∈ conflicts s := by
    rw [he, Finset.mem_singleton]
  rw [conflicts, Finset.mem_filter, Finset.mem_product] at hm
  obtain ⟨⟨hx, hy⟩, hc⟩ := hm
  change x ∈ s at hx
  change y ∈ s at hy
  change Cross x y at hc
  have uniq (u v : Edge) (hu : u ∈ s) (hv : v ∈ s) (huv : Cross u v) :
      u = x ∧ v = y := by
    have hp : (u, v) ∈ conflicts s :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
    rw [he, Finset.mem_singleton] at hp
    exact Prod.mk.inj hp
  let R := s.erase y
  have hx' : x ∈ R := Finset.mem_erase.mpr ⟨hc.ne, hx⟩
  have hr : Rigid R := by
    intro u hu v hv huv
    exact (Finset.mem_erase.mp hv).1 (uniq u v (Finset.mem_of_mem_erase hu)
      (Finset.mem_of_mem_erase hv) huv).2
  have hOnly : Only R x y := by
    intro z hz hzx
    exact ⟨fun hzy => hzx (uniq z y (Finset.mem_of_mem_erase hz) hy hzy).1,
      fun hyz => hc.ne (uniq y z hy (Finset.mem_of_mem_erase hz) hyz).1.symm⟩
  obtain ⟨d, hd, hb, hn, ho⟩ := h.missing hx hy hc
  have hrd : Rigid (insert d R) := by
    apply hr.insert
    intro z hz
    have hcorn := hc.corners (z := z) (or_iff_not_imp_left.mpr fun hz' =>
      ⟨hr.compat hz hx', hOnly z hz hz'⟩)
    rcases hd with rfl | rfl
    · exact hcorn.1
    · exact hcorn.2
  refine ⟨insert d R, x, y, d, ⟨Nat.zero_le _, ?_, hrd, ?_⟩,
    ⟨Finset.mem_insert_of_mem hx', hc, ?_, Finset.mem_insert_self _ _, hd, ?_⟩, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hb
    · exact h.box z (Finset.mem_of_mem_erase hz)
  · unfold R
    rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hy, h.card, Nat.sub_zero]
  · exact Finset.mem_insert.mpr (ho.imp_left Eq.symm)
  · intro z hz hzx
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hc.with_y hd
    · exact hOnly z hz hzx
  · unfold swapIn R
    rw [Finset.erase_insert hn, Finset.insert_erase hy]

end Exchanges

def weight (s : Finset Edge) : ℕ := (flags s).card

def total (l n : ℕ) : ℕ := ∑ s ∈ trees l n, weight s

set_option maxHeartbeats 800000 in
lemma class_count (K : Type) [Field K] (n : ℕ) :
    Finite (K0BasisClass K n) ∧ Nat.card (K0BasisClass K n) = total 0 n := by
  classical
  let A : Finset (Σ _ : Finset Edge, Flag) := (trees 0 n).sigma flags
  have ha (s : Finset Edge) (x y d : Edge) :
      (⟨s, x, y, d⟩ : Σ _ : Finset Edge, Flag) ∈ A ↔ Tree 0 n s ∧ Mark s x y d := by
    unfold A
    rw [Finset.mem_sigma]
    change s ∈ trees 0 n ∧ (x, y, d) ∈ flags s ↔ _
    rw [mem_trees, Nat.zero_add, mem_flags]
  let f : ↥A → {s : Finset Edge // Good n s} := fun p =>
    ⟨swapIn p.val.1 p.val.2.2.1 p.val.2.2.2, by
      obtain ⟨hs, hm⟩ := (ha p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2).mp p.property
      exact hm.good hs⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨s, x, y, d⟩, hs⟩ ⟨⟨t, u, v, e⟩, ht⟩ he
      obtain ⟨hs', hm⟩ := (ha s x y d).mp hs
      obtain ⟨ht', hn⟩ := (ha t u v e).mp ht
      have heq : swapIn s y d = swapIn t v e := congrArg Subtype.val he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm.unique hn hs'.rigid ht'.rigid heq
      rfl
    · rintro ⟨s, hs⟩
      obtain ⟨t, x, y, d, ht, hm, he⟩ := hs.to_mark
      exact ⟨⟨⟨t, x, y, d⟩, (ha t x y d).mpr ⟨ht, hm⟩⟩, Subtype.ext he⟩
  obtain ⟨e⟩ := classes K n
  let z := (Equiv.ofBijective f hf).trans e
  refine ⟨Finite.of_equiv _ z, (Nat.card_congr z).symm.trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_sigma (trees 0 n) flags

def rootFlags (l r : ℕ) (s : Finset Edge) : Finset Flag :=
  (flags s).filter fun p => outer p.1 p.2.1 = (l, r)

section FlagSplit

variable {l k r : ℕ} {s t : Finset Edge} {x y d : Edge}

lemma mem_rootFlags : (x, y, d) ∈ rootFlags l r s ↔ Mark s x y d ∧ outer x y = (l, r) := by
  rw [rootFlags, Finset.mem_filter, mem_flags]

lemma left_in (l r : ℕ) (t : Finset Edge) (h : x ∈ s) : x ∈ node l r s t :=
  mem_node.mpr (Or.inr (Or.inl h))

lemma right_in (l r : ℕ) (s : Finset Edge) (h : x ∈ t) : x ∈ node l r s t :=
  mem_node.mpr (Or.inr (Or.inr h))

lemma Mark.sub (h : Mark s x y d) (ht : t ⊆ s) (hx : x ∈ t)
    (hc : outer x y ∈ t) (hd : d ∈ t) : Mark t x y d :=
  ⟨hx, h.cross, hc, hd, h.kind, fun z hz => h.only z (ht hz)⟩

lemma Mark.to_left (hs : Tree l k s) (ht : Tree (k + 1) r t)
    (h : Mark (node l r s t) x y d) (ho : outer x y ∈ s) : Mark s x y d := by
  have hy : y.2 ≤ k := (hs.box _ ho).2.2
  have hx : x.2 ≤ k := h.cross.2.2.le.trans hy
  have hd : d.2 ≤ k := by
    rcases h.kind with rfl | rfl
    · exact hy
    · exact hx
  have hh {z} (hz : z ∈ node l r s t) (hk : z.2 ≤ k) : z ∈ s := by
    rw [← (node_parts hs ht).1]
    exact Finset.mem_filter.mpr ⟨hz, hk⟩
  exact h.sub (fun _ hz => left_in _ _ _ hz) (hh h.left hx) ho (hh h.del hd)

lemma Mark.to_right (hs : Tree l k s) (ht : Tree (k + 1) r t)
    (h : Mark (node l r s t) x y d) (ho : outer x y ∈ t) : Mark t x y d := by
  have hx : k < x.1 := (ht.box _ ho).1
  have hd : k < d.1 := by
    rcases h.kind with rfl | rfl
    · exact hx
    · exact hx.trans h.cross.1
  have hh {z} (hz : z ∈ node l r s t) (hk : k < z.1) : z ∈ t := by
    rw [← (node_parts hs ht).2]
    exact Finset.mem_filter.mpr ⟨hz, hk⟩
  exact h.sub (fun _ hz => right_in _ _ _ hz) (hh h.left hx) ho (hh h.del hd)

lemma Mark.of_left (hs : Tree l k s) (ht : Tree (k + 1) r t)
    (h : Mark s x y d) : Mark (node l r s t) x y d := by
  refine ⟨left_in _ _ _ h.left, h.cross, left_in _ _ _ h.cover,
    left_in _ _ _ h.del, h.kind, ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.cross.valid (hs.box _ h.cover)
  have hr := ht.le
  intro z hz he
  rcases mem_node.mp hz with rfl | hz | hz
  · simp only [Compatible, Cross]
    omega
  · exact h.only z hz he
  · obtain ⟨hz₁, hz₂, _⟩ := ht.box z hz
    unfold Compatible Cross
    omega

lemma Mark.of_right (hs : Tree l k s) (ht : Tree (k + 1) r t)
    (h : Mark t x y d) : Mark (node l r s t) x y d := by
  refine ⟨right_in _ _ _ h.left, h.cross, right_in _ _ _ h.cover,
    right_in _ _ _ h.del, h.kind, ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.cross.valid (ht.box _ h.cover)
  have hl := hs.le
  intro z hz he
  rcases mem_node.mp hz with rfl | hz | hz
  · simp only [Compatible, Cross]
    omega
  · obtain ⟨_, hz₁, hz₂⟩ := hs.box z hz
    unfold Compatible Cross
    omega
  · exact h.only z hz he

lemma flags_node (hs : Tree l k s) (ht : Tree (k + 1) r t) :
    flags (node l r s t) = flags s ∪ flags t ∪ rootFlags l r (node l r s t) := by
  ext p
  obtain ⟨x, y, d⟩ := p
  rw [Finset.mem_union, Finset.mem_union, mem_rootFlags, mem_flags, mem_flags, mem_flags]
  constructor
  · intro h
    rcases mem_node.mp h.cover with ho | ho | ho
    · exact Or.inr ⟨h, ho⟩
    · exact Or.inl (Or.inl (h.to_left hs ht ho))
    · exact Or.inl (Or.inr (h.to_right hs ht ho))
  · rintro ((h | h) | ⟨h, _⟩)
    · exact h.of_left hs ht
    · exact h.of_right hs ht
    · exact h

lemma weight_node_raw (hs : Tree l k s) (ht : Tree (k + 1) r t) :
    weight (node l r s t) = weight s + weight t + (rootFlags l r (node l r s t)).card := by
  have h₁ : Disjoint (flags s) (flags t) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x, y, d⟩ hx hy
    have ha := hs.box x (mem_flags.mp hx).left
    have hb := ht.box x (mem_flags.mp hy).left
    unfold Inside at ha hb
    omega
  have h₂ : Disjoint (flags s ∪ flags t) (rootFlags l r (node l r s t)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x, y, d⟩ h hy
    have he := (mem_rootFlags.mp hy).2
    rcases Finset.mem_union.mp h with hx | hx
    · have ha := (mem_flags.mp hx).cover
      rw [he] at ha
      exact (not_le.mpr (show k < r from ht.le)) (hs.box _ ha).2.2
    · have ha := (mem_flags.mp hx).cover
      rw [he] at ha
      exact (not_le.mpr (Nat.lt_succ_of_le hs.le)) (ht.box _ ha).1
  unfold weight
  rw [flags_node hs ht, Finset.card_union_eq_card_add_card.mpr h₂,
    Finset.card_union_eq_card_add_card.mpr h₁]

end FlagSplit

section RootExchange

variable {l j k r : ℕ} {s t u v : Finset Edge} {x y d : Edge}

lemma root_left (hs : Tree l k s) (ht : Tree (k + 1) r t)
    (h : Mark (node l r s t) x y d) (he : outer x y = (l, r)) :
    x = (l, k) ∧ y.2 = r ∧ l < k := by
  have hx : x.1 = l := congrArg Prod.fst he
  have hy : y.2 = r := congrArg Prod.snd he
  obtain ⟨hc₁, hc₂, hc₃⟩ := h.cross
  have hl := hs.le
  have hr := ht.le
  have hxk : x.2 ≤ k := by
    rcases mem_node.mp h.left with h' | h' | h'
    · have : x.2 = r := congrArg Prod.snd h'
      omega
    · exact (hs.box _ h').2.2
    · have := (ht.box _ h').1
      omega
  have hlk : l < k := by omega
  have hkx : k ≤ x.2 := by
    by_contra! hlt
    have hn : (l, k) ≠ x := fun hh => hlt.ne (congrArg Prod.snd hh.symm)
    have hm := h.only (l, k) (left_in _ _ _ (hs.root hlk)) hn
    exact hm.1 ⟨show l < y.1 by omega, show y.1 ≤ k by omega, show k < y.2 by omega⟩
  exact ⟨Prod.ext hx (le_antisymm hxk hkx), hy, hlk⟩

lemma root_empty (hs : Tree l l s) (ht : Tree (l + 1) r t) :
    (rootFlags l r (node l r s t)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y, d⟩ hp
  obtain ⟨h, he⟩ := mem_rootFlags.mp hp
  exact (lt_irrefl _) (root_left hs ht h he).2.2

lemma root_right (hu : Tree l j u) (hv : Tree (j + 1) k v) (ht : Tree (k + 1) r t)
    (h : Mark (node l r (node l k u v) t) x y d) (he : outer x y = (l, r)) :
    y = (j + 1, r) := by
  obtain ⟨hx, hy, _⟩ := root_left (hu.node_tree hv) ht h he
  subst x
  have hl := hu.le
  have hj := hv.le
  have hr := ht.le
  have h₁ : l < y.1 := h.cross.1
  have h₂ : y.1 ≤ k := h.cross.2.1
  have h₃ : j < y.1 := by
    by_contra! hle
    have hz : (l, j) ∈ node l r (node l k u v) t :=
      left_in _ _ _ (left_in _ _ _ (hu.root (by omega)))
    have hn : (l, j) ≠ (l, k) := fun hh =>
      (show j ≠ k by omega) (congrArg Prod.snd hh)
    exact (h.only _ hz hn).1 ⟨h₁, hle, show j < y.2 by omega⟩
  have h₄ : y.1 ≤ j + 1 := by
    by_contra! hlt
    have hz : (j + 1, k) ∈ node l r (node l k u v) t :=
      left_in _ _ _ (right_in _ _ _ (hv.root (by omega)))
    have hn : (j + 1, k) ≠ (l, k) := fun hh =>
      (show j + 1 ≠ l by omega) (congrArg Prod.fst hh)
    exact (h.only _ hz hn).1 ⟨hlt, h₂, show k < y.2 by omega⟩
  exact Prod.ext (le_antisymm h₄ h₃) hy

lemma root_only (hu : Tree l j u) (hv : Tree (j + 1) k v) (ht : Tree (k + 1) r t) :
    Only (node l r (node l k u v) t) (l, k) (j + 1, r) := by
  have hl := hu.le
  have hj := hv.le
  have hr := ht.le
  intro z hz hn
  rcases mem_node.mp hz with rfl | hz | hz <;> simp only [Compatible, Cross]
  · omega
  · rcases mem_node.mp hz with he | hz | hz
    · exact (hn he).elim
    · obtain ⟨_, h₁, h₂⟩ := hu.box z hz
      omega
    · obtain ⟨h₁, h₂, h₃⟩ := hv.box z hz
      omega
  · obtain ⟨h₁, h₂, h₃⟩ := ht.box z hz
    omega

lemma root_iff (hu : Tree l j u) (hv : Tree (j + 1) k v) (ht : Tree (k + 1) r t) :
    (x, y, d) ∈ rootFlags l r (node l r (node l k u v) t) ↔
      x = (l, k) ∧ y = (j + 1, r) ∧ (d = (l, r) ∨ (j + 1 < k ∧ d = (j + 1, k))) := by
  rw [mem_rootFlags]
  constructor
  · rintro ⟨h, he⟩
    have hx := (root_left (hu.node_tree hv) ht h he).1
    have hy := root_right hu hv ht h he
    subst x
    subst y
    refine ⟨rfl, rfl, ?_⟩
    rcases h.kind with hd | hd
    · exact Or.inl hd
    · have hp := (((hu.node_tree hv).node_tree ht).box _ h.del).2.1
      rw [hd] at hp
      exact Or.inr ⟨hp, hd⟩
  · rintro ⟨rfl, rfl, hd⟩
    refine ⟨⟨left_in _ _ _ (Finset.mem_insert_self _ _), ⟨Nat.lt_succ_of_le hu.le, hv.le, ht.le⟩,
      Finset.mem_insert_self _ _, ?_, hd.imp_right And.right, root_only hu hv ht⟩, rfl⟩
    rcases hd with rfl | ⟨hp, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact left_in _ _ _ (right_in _ _ _ (hv.root hp))

lemma root_count (hu : Tree l j u) (hv : Tree (j + 1) k v) (ht : Tree (k + 1) r t) :
    (rootFlags l r (node l r (node l k u v) t)).card = if j + 1 < k then 2 else 1 := by
  by_cases hp : j + 1 < k
  · have he : rootFlags l r (node l r (node l k u v) t) =
        {((l, k), (j + 1, r), (l, r)), ((l, k), (j + 1, r), (j + 1, k))} := by
      ext p
      obtain ⟨x, y, d⟩ := p
      rw [root_iff hu hv ht, Finset.mem_insert, Finset.mem_singleton]
      simp only [Prod.mk.injEq, hp, true_and]
      tauto
    rw [he, if_pos hp]
    apply Finset.card_pair
    intro h
    have hh : l = j + 1 := congrArg (fun a : Flag => a.2.2.1) h
    exact (Nat.lt_succ_of_le hu.le).ne hh
  · have he : rootFlags l r (node l r (node l k u v) t) =
        {((l, k), (j + 1, r), (l, r))} := by
      ext p
      obtain ⟨x, y, d⟩ := p
      rw [root_iff hu hv ht, Finset.mem_singleton]
      simp only [Prod.mk.injEq, hp, false_and, or_false]
    rw [he, if_neg hp, Finset.card_singleton]

end RootExchange

-- Count interactions with a new parent when s is its left subtree.
def bonus (l r : ℕ) (s : Finset Edge) : ℕ :=
  (rootFlags l (r + 1) (node l (r + 1) s ∅)).card

def bonusSum (l n : ℕ) : ℕ := ∑ s ∈ trees l n, bonus l (l + n) s

lemma bonus_node {l j k : ℕ} {u v : Finset Edge} (hu : Tree l j u) (hv : Tree (j + 1) k v) :
    bonus l k (node l k u v) = if j + 1 < k then 2 else 1 :=
  root_count hu hv ((tree_zero (k + 1) ∅).mpr rfl)

lemma weight_node {l k r : ℕ} {s t : Finset Edge} (hs : Tree l k s) (ht : Tree (k + 1) r t) :
    weight (node l r s t) = weight s + weight t + bonus l k s := by
  rw [weight_node_raw hs ht]
  rcases hs.le.eq_or_lt with he | he
  · subst k
    rw [root_empty hs ht, bonus, root_empty hs ((tree_zero _ ∅).mpr rfl)]
  · obtain ⟨j, u, v, hu, hv, rfl⟩ := hs.split he
    rw [root_count hu hv ht, bonus_node hu hv]

lemma bonus_zero (l : ℕ) : bonusSum l 0 = 0 := by
  rw [bonusSum, trees_zero, Finset.sum_singleton, Nat.add_zero]
  exact root_empty ((tree_zero l ∅).mpr rfl) ((tree_zero (l + 1) ∅).mpr rfl)

lemma total_zero (l : ℕ) : total l 0 = 0 := by
  rw [total, trees_zero, Finset.sum_singleton, weight]
  simp [flags]

lemma bonus_succ (l n : ℕ) :
    bonusSum l (n + 1) + catalan n = 2 * catalan (n + 1) := by
  have hb : bonusSum l (n + 1) = ∑ i ∈ Finset.range (n + 1),
      catalan i * catalan (n - i) * (if i < n then 2 else 1) := by
    unfold bonusSum
    rw [sum_trees]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    calc
      _ = ∑ _s ∈ trees l i, ∑ _t ∈ trees (l + i + 1) (n - i),
          (if i < n then 2 else 1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro s hs
        apply Finset.sum_congr rfl
        intro t ht
        rw [bonus_node (mem_trees.mp hs) ((trees_right hi').mp ht)]
        split_ifs with h1 h2 <;> omega
      _ = _ := by
        simp only [Finset.sum_const, Nat.nsmul_eq_mul, trees_card, mul_assoc]
  have he : (∑ i ∈ Finset.range n,
      catalan i * catalan (n - i) * (if i < n then 2 else 1)) =
      (∑ i ∈ Finset.range n, catalan i * catalan (n - i)) * 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
  rw [hb, catalan_range, Finset.sum_range_succ, Finset.sum_range_succ
    (fun i => catalan i * catalan (n - i)) n, he, if_neg (lt_irrefl n), Nat.sub_self, catalan_zero]
  ring

set_option maxHeartbeats 600000 in
lemma total_succ (l n : ℕ) :
    total l (n + 1) = ∑ i ∈ Finset.range (n + 1),
      ((total l i + bonusSum l i) * catalan (n - i) +
        catalan i * total (l + i + 1) (n - i)) := by
  unfold total bonusSum
  rw [sum_trees l n weight]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  let A := trees l i
  let B := trees (l + i + 1) (n - i)
  calc
    _ = ∑ s ∈ A, ∑ t ∈ B, ((weight s + bonus l (l + i) s) + weight t) := by
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro t ht
      rw [weight_node (mem_trees.mp hs) ((trees_right hi').mp ht), add_right_comm]
    _ = _ := by
      unfold A B
      simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, trees_card,
        ← Finset.mul_sum]
      ring

lemma bonus_shift (l m n : ℕ) : bonusSum l n = bonusSum m n := by
  cases n with
  | zero => rw [bonus_zero, bonus_zero]
  | succ n => exact Nat.add_right_cancel ((bonus_succ l n).trans (bonus_succ m n).symm)

lemma total_shift (l m n : ℕ) : total l n = total m n := by
  induction n using Nat.strong_induction_on generalizing l m with
  | h n ih =>
    cases n with
    | zero => rw [total_zero, total_zero]
    | succ n =>
      rw [total_succ l n, total_succ m n]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi) l m, bonus_shift l m i,
        ih (n - i) (by omega) (l + i + 1) (m + i + 1)]

lemma convolution_swap (n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ i ∈ Finset.range (n + 1), f (n - i) i) =
      ∑ i ∈ Finset.range (n + 1), f i (n - i) := by
  rw [← Finset.sum_range_reflect (fun i => f i (n - i)) (n + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [Nat.add_sub_cancel, show n - (n - i) = i by omega]

lemma total_recur (n : ℕ) :
    total 0 (n + 1) =
      ∑ i ∈ Finset.range (n + 1), (2 * total 0 i + bonusSum 0 i) * catalan (n - i) := by
  have he : (∑ i ∈ Finset.range (n + 1), catalan i * total (0 + i + 1) (n - i)) =
      ∑ i ∈ Finset.range (n + 1), total 0 i * catalan (n - i) := by
    rw [← convolution_swap n (fun i j => total 0 i * catalan j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [total_shift (0 + i + 1) 0, mul_comm]
  rw [total_succ, Finset.sum_add_distrib, he, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma catalan_moment (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), 2 * i * catalan i * catalan (n - i)) =
      n * catalan (n + 1) := by
  let f (i j : ℕ) := i * catalan i * catalan j
  calc
    _ = (∑ i ∈ Finset.range (n + 1), f i (n - i)) +
        ∑ i ∈ Finset.range (n + 1), f i (n - i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold f; ring
    _ = (∑ i ∈ Finset.range (n + 1), f i (n - i)) +
        ∑ i ∈ Finset.range (n + 1), f (n - i) i :=
      congrArg (fun z => (∑ i ∈ Finset.range (n + 1), f i (n - i)) + z)
        (convolution_swap n f).symm
    _ = _ := by
      rw [← Finset.sum_add_distrib, catalan_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      calc
        _ = (i + (n - i)) * (catalan i * catalan (n - i)) := by unfold f; ring
        _ = _ := by rw [show i + (n - i) = n by omega]

def correction : ℕ → ℕ
  | 0 => 0
  | i + 1 => (2 * i + 1) * catalan i

lemma correction_sum (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), correction i * catalan (n - i)) = n * catalan n := by
  cases n with
  | zero => simp [correction]
  | succ n =>
    rw [Finset.sum_range_succ', show correction 0 = 0 from rfl, zero_mul, add_zero]
    calc
      _ = (∑ i ∈ Finset.range (n + 1), 2 * i * catalan i * catalan (n - i)) +
          ∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [correction, show n.succ - (i + 1) = n - i by omega]
        ring
      _ = _ := by
        rw [catalan_moment, ← catalan_range]
        ring

lemma total_closed (n : ℕ) :
    total 0 (n + 1) + n * catalan n = n * catalan (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [total_recur, ← correction_sum n, ← Finset.sum_add_distrib, ← catalan_moment]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← add_mul]
    apply congrArg (· * catalan (n - i))
    cases i with
    | zero => simp [total_zero, bonus_zero, correction]
    | succ i =>
      rw [correction]
      have ha := ih i (by omega)
      have hb := bonus_succ 0 i
      change 2 * total 0 (i + 1) + bonusSum 0 (i + 1) + (2 * i + 1) * catalan i =
        2 * (i + 1) * catalan (i + 1)
      calc
        _ = 2 * (total 0 (i + 1) + i * catalan i) + (bonusSum 0 (i + 1) + catalan i) := by
          ring
        _ = _ := by rw [ha, hb]; ring

lemma catalan_step (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  apply Nat.mul_left_cancel (Nat.succ_pos n)
  calc
    _ = (n + 1) * Nat.centralBinom (n + 1) :=
      congrArg ((n + 1) * ·) (succ_mul_catalan_eq_centralBinom (n + 1))
    _ = 2 * (2 * n + 1) * Nat.centralBinom n := Nat.succ_mul_centralBinom_succ n
    _ = _ := by rw [← succ_mul_catalan_eq_centralBinom, Nat.succ_eq_add_one]; ac_rfl

lemma catalan_middle (n : ℕ) :
    (2 * n + 1) * catalan n = Nat.choose (2 * n + 1) n := by
  apply Nat.mul_left_cancel (Nat.succ_pos n)
  calc
    _ = Nat.choose (2 * n) n * (2 * n + 1) := by
      rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom,
        Nat.succ_eq_add_one]
      ac_rfl
    _ = _ := by
      rw [Nat.choose_mul_succ_eq, show 2 * n + 1 - n = n + 1 by omega, mul_comm]

lemma total_scaled (n : ℕ) : (n + 2) * total 0 (n + 1) = 3 * n * n * catalan n := by
  suffices h : (n + 2) * total 0 (n + 1) + (n + 2) * (n * catalan n) =
      3 * n * n * catalan n + (n + 2) * (n * catalan n) from Nat.add_right_cancel h
  rw [← mul_add, total_closed]
  calc
    _ = n * ((n + 2) * catalan (n + 1)) := by ring
    _ = _ := by rw [catalan_step]; ring

lemma total_binomial (n : ℕ) :
    (2 * n + 1) * total 0 (n + 1) = 3 * n * Nat.choose (2 * n + 1) (n - 1) := by
  cases n with
  | zero =>
    have ht := total_closed 0
    simpa using ht
  | succ m =>
    let n := m + 1
    have h : (n + 2) * Nat.choose (2 * n + 1) m = n * Nat.choose (2 * n + 1) n := by
      have he := Nat.choose_succ_right_eq (2 * n + 1) m
      rw [show 2 * n + 1 - m = n + 2 by unfold n; omega] at he
      exact (mul_comm _ _).trans (he.symm.trans (mul_comm _ _))
    change (2 * n + 1) * total 0 (n + 1) = 3 * n * Nat.choose (2 * n + 1) m
    apply Nat.mul_left_cancel (show 0 < n + 2 by omega)
    calc
      _ = (2 * n + 1) * ((n + 2) * total 0 (n + 1)) := by ring
      _ = 3 * n * (n * ((2 * n + 1) * catalan n)) := by rw [total_scaled]; ring
      _ = _ := by rw [catalan_middle, ← h]; ring

end A468966

theorem OMA.solution : type_of% @OMA.S_mo_468966.main := by
  intro K _ n hn
  obtain ⟨hf, hc⟩ := A468966.class_count K n
  refine ⟨hf, ?_⟩
  rw [hc]
  cases n with
  | zero => omega
  | succ m =>
    rw [show 2 * m.succ - 1 = 2 * m + 1 by omega,
      show m.succ - 1 = m by omega, show m.succ - 2 = m - 1 by omega]
    exact A468966.total_binomial m
