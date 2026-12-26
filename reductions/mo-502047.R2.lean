import OMAStatements.S_mo_502047
import Mathlib

-- Credit: @Ethant35

/-!
# Finite walk tests for the simple Lie algebra realization problem

The two construction problems below involve binary matrices whose entries
move up one integer height, and scalar tests on finitely many bracket words.
The third input isolates the usual identification in dimension 248.

Fix a pair X in the proposed abstract algebra. Evaluate the same right-nested
words on X and on a binary matrix A and its transpose. The latter evaluations
are signed sums of directed walks. Choose a finite family S whose abstract
values span, and form J by adjoining the two letters and the one-letter
extensions of S. The only comparison is the following system of linear
tests. Each row of the Frobenius Gram matrix on J must be the evaluation
of some linear functional on the corresponding abstract word values.

No independence of the matrix words or separate lower bound on their rank
is required. Positivity transfers linear relations. The one-letter tests
and Jacobi then give a homomorphism, and simplicity makes it injective.
The one-step height condition recovers the poset and its covers.

The auxiliary results bounded_words and rows_of_representation justify a
finite search at each fixed matrix size. For a generating pair in dimension d
one may use at most d spanning words of bracket depth at most d, hence at
most 3d+2 rows including the auxiliary tests. The bounds do not assert
existence of a successful matrix or put an upper bound on its size.
-/

namespace OMA.R_mo_502047_R2
open OMA.S_mo_502047 Matrix
open scoped Classical Matrix
open scoped ComplexOrder
/-- Graded binary certificates for the cases outside dimension 248. -/
def H1 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L],
    Module.finrank ℂ L ≠ 248 →
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (h : Fin n → ℤ)
      (X : Bool → L) (S : Finset (List Bool × Bool)),
      A ≠ 0 ∧
      (∀ i j, A i j = 0 ∨ (A i j = 1 ∧ h j + 1 = h i)) ∧
      let Y := fun b : Bool => if b then A else A.transpose
      let v := fun w : List Bool × Bool => w.1.foldr (fun b z => ⁅X b,z⁆) (X w.2)
      let M := fun w : List Bool × Bool => w.1.foldr (fun b Z => Y b * Z - Z * Y b) (Y w.2)
      let J := S ∪ {([],true),([],false)} ∪ S.image (fun w => (true :: w.1,w.2)) ∪
        S.image (fun w => (false :: w.1,w.2))
      Submodule.span ℂ (v '' (S : Set (List Bool × Bool))) = ⊤ ∧
      ∀ i ∈ J, ∃ f : L →ₗ[ℂ] ℂ, ∀ j ∈ J, f (v j) = trace ((M i)ᴴ * M j)

/-- The classification input needed to isolate the remaining type. -/
def H2 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L],
    Module.finrank ℂ L = 248 → Nonempty (L ≃ₗ⁅ℂ⁆ LieAlgebra.e₈ ℂ)

/-- A finite walk certificate in the standard Serre presentation of E8. -/
def H3 : Prop :=
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (h : Fin n → ℤ)
      (X : Bool → (LieAlgebra.e₈ ℂ)) (S : Finset (List Bool × Bool)),
      A ≠ 0 ∧
      (∀ i j, A i j = 0 ∨ (A i j = 1 ∧ h j + 1 = h i)) ∧
      let Y := fun b : Bool => if b then A else A.transpose
      let v := fun w : List Bool × Bool => w.1.foldr (fun b z => ⁅X b,z⁆) (X w.2)
      let M := fun w : List Bool × Bool => w.1.foldr (fun b Z => Y b * Z - Z * Y b) (Y w.2)
      let J := S ∪ {([],true),([],false)} ∪ S.image (fun w => (true :: w.1,w.2)) ∪
        S.image (fun w => (false :: w.1,w.2))
      Submodule.span ℂ (v '' (S : Set (List Bool × Bool))) = ⊤ ∧
      ∀ i ∈ J, ∃ f : (LieAlgebra.e₈ ℂ) →ₗ[ℂ] ℂ, ∀ j ∈ J, f (v j) = trace ((M i)ᴴ * M j)

/-- Interpolate a linear map from the rows of a Frobenius Gram matrix.
There is no nonsingularity condition on the Gram matrix. -/
theorem interpolate {V ι P : Type} [AddCommGroup V] [Module ℂ V]
    [Fintype P] [DecidableEq P]
    (J : Finset ι) (v : ι → V) (M : ι → Matrix P P ℂ)
    (sp : Submodule.span ℂ (v '' (J : Set ι)) = ⊤)
    (rows : ∀ i ∈ J, ∃ f : V →ₗ[ℂ] ℂ, ∀ j ∈ J, f (v j) = trace ((M i)ᴴ * M j)) :
    ∃ F : V →ₗ[ℂ] Matrix P P ℂ, ∀ i ∈ J, F (v i) = M i := by
  classical
  let G := Submodule.span ℂ ((fun i => (v i,M i)) '' (J : Set ι))
  have basic (i) (hi : i ∈ J) : (v i,M i) ∈ G :=
    Submodule.subset_span ⟨i,hi,rfl⟩
  have pairing (i) (hi : i ∈ J) :
      ∃ f : V →ₗ[ℂ] ℂ, ∀ z ∈ G, f z.1 = trace ((M i)ᴴ * z.2) := by
    obtain ⟨f,hf⟩ := rows i hi
    refine ⟨f,?_⟩
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨j,hj,rfl⟩ := h
      exact hf j hj
    | zero => simp
    | add x y _ _ hx hy => simp [Matrix.mul_add,hx,hy]
    | smul a x _ hx => simp [hx]
  have kernel (z : V × Matrix P P ℂ) (hz : z ∈ G) (zero : z.1 = 0) : z.2 = 0 := by
    have orth (y : V × Matrix P P ℂ) (hy : y ∈ G) : trace (y.2ᴴ * z.2) = 0 := by
      induction hy using Submodule.span_induction with
      | mem y h =>
        obtain ⟨i,hi,rfl⟩ := h
        obtain ⟨f,hf⟩ := pairing i hi
        exact (hf z hz).symm.trans (by rw [zero,map_zero])
      | zero => simp
      | add x y _ _ hx hy => simp [Matrix.add_mul,hx,hy]
      | smul a x _ hx => simp [hx]
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (orth z hz)
  have unique {x : V} {B C : Matrix P P ℂ} (b : (x,B) ∈ G) (c : (x,C) ∈ G) : B = C :=
    sub_eq_zero.mp (kernel _ (G.sub_mem b c) (sub_self x))
  have total (x : V) : ∃ B, (x,B) ∈ G := by
    have hx : x ∈ Submodule.span ℂ (v '' (J : Set ι)) := by rw [sp]; trivial
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,hi,rfl⟩ := h
      exact ⟨_,basic i hi⟩
    | zero => exact ⟨0,G.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨X,hX⟩ := hx
      obtain ⟨Y,hY⟩ := hy
      exact ⟨X+Y,G.add_mem hX hY⟩
    | smul a x _ hx =>
      obtain ⟨X,hX⟩ := hx
      exact ⟨a • X,G.smul_mem a hX⟩
  choose F hF using total
  let E : V →ₗ[ℂ] Matrix P P ℂ :=
    { toFun := F
      map_add' := fun x y => unique (hF _) (G.add_mem (hF x) (hF y))
      map_smul' := fun a x => unique (hF _) (G.smul_mem a (hF x)) }
  exact ⟨E,fun i hi => unique (hF _) (basic i hi)⟩

/-- The one-step height condition makes edges precisely the covers of the
reachability order. No separate transitive-reduction search is needed. -/
theorem graded_order {P : Type} [Fintype P] [DecidableEq P]
    (A : Matrix P P ℂ) (h : P → ℤ)
    (step : ∀ i j, A i j = 0 ∨ (A i j = 1 ∧ h j + 1 = h i)) :
    ∃ po : PartialOrder P, @upOp P _ _ po = A := by
  let E := fun a b => A b a = 1
  have jump {a b : P} (e : E a b) : h a + 1 = h b := by
    rcases step b a with hz | hs
    · exact (zero_ne_one (hz.symm.trans e)).elim
    · exact hs.2
  have inc {a b : P} (p : Relation.TransGen E a b) : h a < h b := by
    induction p with
    | single e => have := jump e; omega
    | tail _ e ih => have := jump e; omega
  let po : PartialOrder P :=
    { le := fun a b => a = b ∨ Relation.TransGen E a b
      lt := Relation.TransGen E
      le_refl := fun a => Or.inl rfl
      le_trans := by
        rintro a b c (rfl|hab) hbc
        · exact hbc
        rcases hbc with rfl|hbc
        · exact Or.inr hab
        exact Or.inr (hab.trans hbc)
      le_antisymm := by
        rintro a b (hab|hab) (hba|hba)
        · exact hab
        · exact hab
        · exact hba.symm
        · exact (lt_asymm (inc hab) (inc hba)).elim
      lt_iff_le_not_ge := by
        intro a b
        constructor
        · intro e
          refine ⟨Or.inr e,?_⟩
          rintro (rfl|f)
          · exact (lt_irrefl _ (inc e))
          · exact lt_asymm (inc e) (inc f)
        · rintro ⟨rfl|e,hn⟩
          · exact (hn (Or.inl rfl)).elim
          · exact e }
  let _ : PartialOrder P := po
  have cov (a b : P) : a ⋖ b ↔ E a b := by
    constructor
    · rintro ⟨p,no⟩
      rcases (Relation.transGen_iff E a b).mp p with e|⟨c,ac,cb⟩
      · exact e
      · exact (no (c := c) ac (Relation.TransGen.single cb)).elim
    · intro e
      refine ⟨Relation.TransGen.single e,?_⟩
      intro c ac cb
      have := jump e
      have := inc (a := a) (b := c) ac
      have := inc (a := c) (b := b) cb
      omega
  refine ⟨po,?_⟩
  ext i j
  change (if j ⋖ i then (1:ℂ) else 0) = A i j
  rw [cov]
  rcases step i j with hz|hs
  · simp [E,hz]
  · simp [E,hs.1]

/-- A spanning list of brackets makes the two letters Lie generators. -/
theorem words_span {L : Type} [LieRing L] [LieAlgebra ℂ L]
    (X : Bool → L) (S : Finset (List Bool × Bool))
    (sp : Submodule.span ℂ ((fun w : List Bool × Bool =>
      w.1.foldr (fun b z => ⁅X b,z⁆) (X w.2)) '' (S : Set (List Bool × Bool))) = ⊤) :
    LieSubalgebra.lieSpan ℂ L (Set.range X) = ⊤ := by
  let B := LieSubalgebra.lieSpan ℂ L (Set.range X)
  have base (b : Bool) : X b ∈ B := LieSubalgebra.subset_lieSpan ⟨b,rfl⟩
  have hit (l : List Bool) (j : Bool) :
      l.foldr (fun b z => ⁅X b,z⁆) (X j) ∈ B := by
    induction l with
    | nil => exact base _
    | cons b l ih => exact B.lie_mem (base b) ih
  apply top_unique
  intro x hx
  have h : x ∈ (⊤ : Submodule ℂ L) := by trivial
  rw [← sp] at h
  change x ∈ B.toSubmodule
  apply (Submodule.span_le.mpr ?_) h
  rintro _ ⟨w,_,rfl⟩
  exact hit w.1 w.2

/-- It suffices to intertwine the adjoint actions of two generators. -/
theorem extend_bracket {L D : Type} [LieRing L] [LieAlgebra ℂ L]
    [LieRing D] [LieAlgebra ℂ D] (X : Bool → L)
    (sp : LieSubalgebra.lieSpan ℂ L (Set.range X) = ⊤)
    (F : L →ₗ[ℂ] D) (inter : ∀ b z, F ⁅X b,z⁆ = ⁅F (X b),F z⁆)
    (x y : L) : F ⁅x,y⁆ = ⁅F x,F y⁆ := by
  have h : x ∈ LieSubalgebra.lieSpan ℂ L (Set.range X) := by rw [sp]; trivial
  induction h using LieSubalgebra.lieSpan_induction generalizing y with
  | mem x h =>
    obtain ⟨b,rfl⟩ := h
    exact inter b y
  | zero => simp
  | add x z _ _ ihx ihz => simp only [add_lie,map_add,ihx,ihz]
  | smul a x _ ih => simp only [smul_lie,map_smul,ih]
  | lie x z _ _ ihx ihz => rw [lie_lie,map_sub,ihx,ihz,ihx,ihz,ihx,lie_lie]

/-- A search bound for the two matrix tests. Given a generating pair, the
spanning portion needs at most d words with at most d bracket operations,
where d is the dimension. The extension tests only add one further bracket. -/
theorem bounded_words {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (X : Bool → L) (gen : LieSubalgebra.lieSpan ℂ L (Set.range X) = ⊤) :
    let d := Module.finrank ℂ L
    let v := fun w : List Bool × Bool => w.1.foldr (fun b z => ⁅X b,z⁆) (X w.2)
    ∃ S : Finset (List Bool × Bool), S.card ≤ d ∧ (∀ w ∈ S, w.1.length ≤ d) ∧
      Submodule.span ℂ (v '' (S : Set (List Bool × Bool))) = ⊤ := by
  intro d v
  let W := fun n : ℕ => Submodule.span ℂ (v '' {w : List Bool × Bool | w.1.length ≤ n})
  have mono : Monotone W := fun _ _ h =>
    Submodule.span_mono (Set.image_mono fun _ hw => le_trans hw h)
  have stable (n : ℕ) (h : W (n+1) ≤ W n) : W n = ⊤ := by
    have step (b) (z) (hz : z ∈ W n) : ⁅X b,z⁆ ∈ W n := by
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w,hw,rfl⟩ := hy
        exact h (Submodule.subset_span ⟨(b :: w.1,w.2),Nat.succ_le_succ hw,rfl⟩)
      | zero => simp
      | add a c _ _ ha hc => rw [lie_add]; exact (W n).add_mem ha hc
      | smul r a _ ha => rw [lie_smul]; exact (W n).smul_mem r ha
    have closed (x : L) (hx : x ∈ LieSubalgebra.lieSpan ℂ L (Set.range X)) :
        x ∈ W n ∧ ∀ y ∈ W n, ⁅x,y⁆ ∈ W n := by
      induction hx using LieSubalgebra.lieSpan_induction with
      | mem x hx =>
        obtain ⟨b,rfl⟩ := hx
        exact ⟨Submodule.subset_span ⟨([],b),Nat.zero_le n,rfl⟩,step b⟩
      | zero => simp
      | add x z _ _ a b =>
        exact ⟨(W n).add_mem a.1 b.1,fun y hy => by
          rw [add_lie]; exact (W n).add_mem (a.2 _ hy) (b.2 _ hy)⟩
      | smul r x _ a =>
        exact ⟨(W n).smul_mem r a.1,fun y hy => by
          rw [smul_lie]; exact (W n).smul_mem _ (a.2 _ hy)⟩
      | lie x z _ _ a b =>
        exact ⟨a.2 _ b.1,fun y hy => by
          rw [lie_lie]; exact (W n).sub_mem (a.2 _ (b.2 _ hy)) (b.2 _ (a.2 _ hy))⟩
    exact top_unique fun x _ => (closed x (by rw [gen]; trivial)).1
  have full : W d = ⊤ := by
    by_contra h
    have lower (n : ℕ) (hn : n ≤ d) : n ≤ Module.finrank ℂ (W n) := by
      induction n with
      | zero => omega
      | succ n ih =>
        have strict : W n < W (n+1) :=
          lt_of_le_not_ge (mono (by omega)) (fun he =>
            h (top_unique ((stable n he) ▸ mono (show n ≤ d by omega))))
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt strict))
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
    rw [finrank_top] at lt
    exact (lower d le_rfl).not_gt lt
  obtain ⟨f,hf,sp,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ
    (v '' {w : List Bool × Bool | w.1.length ≤ d})
  choose w hw he using hf
  refine ⟨Finset.univ.image w,?_,?_,?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ,Fintype.card_fin]
    change Module.finrank ℂ (W d) ≤ d
    rw [full,finrank_top]
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hw i
  · apply top_unique
    have target : Submodule.span ℂ (Set.range f) = ⊤ := sp.trans full
    rw [← target]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨w i,Finset.mem_image_of_mem _ (Finset.mem_univ _),he i⟩

/-- Conversely any representation taking the pair to the prescribed two
matrices supplies every requested row by a linear functional. -/
theorem rows_of_representation {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {n : ℕ} (X : Bool → L) (Y : Bool → Matrix (Fin n) (Fin n) ℂ)
    (F : L →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) (initial : ∀ b, F (X b) = Y b)
    (compat : ∀ a b, F ⁅a,b⁆ = F a * F b - F b * F a) :
    let v := fun w : List Bool × Bool => w.1.foldr (fun b z => ⁅X b,z⁆) (X w.2)
    let M := fun w : List Bool × Bool => w.1.foldr (fun b Z => Y b * Z - Z * Y b) (Y w.2)
    ∀ i, ∃ f : L →ₗ[ℂ] ℂ, ∀ j, f (v j) = trace ((M i)ᴴ * M j) := by
  intro v M i
  have ev (w : List Bool × Bool) : F (v w) = M w := by
    obtain ⟨l,b⟩ := w
    induction l with
    | nil => exact initial b
    | cons a l ih =>
      change F ⁅X a,v (l,b)⁆ = Y a * M (l,b) - M (l,b) * Y a
      rw [compat,initial,ih]
  let f : L →ₗ[ℂ] ℂ :=
    { toFun := fun z => trace ((M i)ᴴ * F z)
      map_add' := fun a b => by simp [Matrix.mul_add]
      map_smul' := fun r a => by simp }
  refine ⟨f,fun j => ?_⟩
  change trace ((M i)ᴴ * F (v j)) = _
  rw [ev]

/-- Form the linear map on words. The extra one-letter tests give the
relations needed to commute with each generator. -/
theorem from_rows {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (X : Bool → L) (S : Finset (List Bool × Bool))
    (cert :
      let Y := fun b : Bool => if b then A else A.transpose
      let v := fun w : List Bool × Bool => w.1.foldr (fun b z => ⁅X b,z⁆) (X w.2)
      let M := fun w : List Bool × Bool => w.1.foldr (fun b Z => Y b * Z - Z * Y b) (Y w.2)
      let J := S ∪ {([],true),([],false)} ∪ S.image (fun w => (true :: w.1,w.2)) ∪
        S.image (fun w => (false :: w.1,w.2))
      Submodule.span ℂ (v '' (S : Set (List Bool × Bool))) = ⊤ ∧
      ∀ i ∈ J, ∃ f : L →ₗ[ℂ] ℂ, ∀ j ∈ J, f (v j) = trace ((M i)ᴴ * M j)) :
    LieSubalgebra.lieSpan ℂ L (Set.range X) = ⊤ ∧
      ∃ F : L →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
        (∀ b, F (X b) = if b then A else A.transpose) ∧
        ∀ b z, F ⁅X b,z⁆ = F (X b) * F z - F z * F (X b) := by
  let Y := fun b : Bool => if b then A else A.transpose
  let v := fun w : List Bool × Bool => w.1.foldr (fun b z => ⁅X b,z⁆) (X w.2)
  let M := fun w : List Bool × Bool => w.1.foldr (fun b Z => Y b * Z - Z * Y b) (Y w.2)
  let J := S ∪ {([],true),([],false)} ∪ S.image (fun w => (true :: w.1,w.2)) ∪
    S.image (fun w => (false :: w.1,w.2))
  have sub : S ⊆ J := fun w hw =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hw))
  have sp : Submodule.span ℂ (v '' (S : Set (List Bool × Bool))) = ⊤ := cert.1
  have sp' : Submodule.span ℂ (v '' (J : Set (List Bool × Bool))) = ⊤ := by
    apply top_unique
    rw [← sp]
    exact Submodule.span_mono (Set.image_mono (show (S : Set (List Bool × Bool)) ⊆ (J : Set (List Bool × Bool)) from fun _ hw => sub hw))
  obtain ⟨F,hF⟩ := interpolate J v M sp' cert.2
  have first (b : Bool) : F (X b) = Y b := by
    have h : ([],b) ∈ J := by cases b <;> simp [J]
    exact hF ([],b) h
  refine ⟨words_span X S sp,F,first,?_⟩
  intro b z
  have hz : z ∈ Submodule.span ℂ (v '' (S : Set (List Bool × Bool))) := by rw [sp]; trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w,hw,rfl⟩ := hz
    have hh : (b :: w.1,w.2) ∈ J := by
      cases b
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
    rw [first,hF w (sub hw)]
    exact hF _ hh
  | zero => simp
  | add x y _ _ hx hy =>
    rw [lie_add,map_add,hx,hy,map_add,Matrix.mul_add,Matrix.add_mul]
    abel
  | smul a x _ hx =>
    rw [lie_smul,map_smul,hx,map_smul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

/-- In a simple algebra any nonzero representation is faithful. -/
theorem realize {L B : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
    [LieRing B] [LieAlgebra ℂ B] (e : L ≃ₗ⁅ℂ⁆ B)
    (data :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (h : Fin n → ℤ)
      (X : Bool → B) (S : Finset (List Bool × Bool)),
      A ≠ 0 ∧
      (∀ i j, A i j = 0 ∨ (A i j = 1 ∧ h j + 1 = h i)) ∧
      let Y := fun b : Bool => if b then A else A.transpose
      let v := fun w : List Bool × Bool => w.1.foldr (fun b z => ⁅X b,z⁆) (X w.2)
      let M := fun w : List Bool × Bool => w.1.foldr (fun b Z => Y b * Z - Z * Y b) (Y w.2)
      let J := S ∪ {([],true),([],false)} ∪ S.image (fun w => (true :: w.1,w.2)) ∪
        S.image (fun w => (false :: w.1,w.2))
      Submodule.span ℂ (v '' (S : Set (List Bool × Bool))) = ⊤ ∧
      ∀ i ∈ J, ∃ f : B →ₗ[ℂ] ℂ, ∀ j ∈ J, f (v j) = trace ((M i)ᴴ * M j)) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (_ : PartialOrder P),
      Nonempty (L ≃ₗ⁅ℂ⁆ posetLieAlgebra P) := by
  obtain ⟨n,A,h,X,S,ne,step,test⟩ := data
  obtain ⟨gen,F,first,inter⟩ := from_rows A X S test
  let _ : LieRing (Matrix (Fin n) (Fin n) ℂ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := LieAlgebra.ofAssociativeAlgebra
  have int' : ∀ b z, F ⁅X b,z⁆ = ⁅F (X b),F z⁆ := inter
  let g : B →ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ :=
    ⟨F,fun {x y} => extend_bracket X gen F int' x y⟩
  let f := g.comp e.toLieHom
  have comp (z : L) : f z = F (e z) := rfl
  have inj : Function.Injective f := by
    apply (LieHom.ker_eq_bot f).mp
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top f.ker with h0|ht
    · exact h0
    · have hk : e.symm (X true) ∈ f.ker := by rw [ht]; trivial
      have hh := LieHom.mem_ker.mp hk
      rw [comp,e.apply_symm_apply,first] at hh
      exact (ne hh).elim
  have im : g '' (Set.range X) = {A,A.transpose} := by
    ext Z
    constructor
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      change F (X b) ∈ _
      rw [first]
      cases b <;> simp
    · rintro (rfl|h)
      · exact ⟨X true,⟨true,rfl⟩,first true⟩
      · rw [Set.mem_singleton_iff] at h
        exact ⟨X false,⟨false,rfl⟩,(first false).trans h.symm⟩
  have same : f.range = g.range := by
    ext Z
    rw [LieHom.mem_range,LieHom.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e x,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨e.symm y,by rw [comp,e.apply_symm_apply]; rfl⟩
  obtain ⟨po,hpo⟩ := graded_order A h step
  have eq : f.range = @posetLieAlgebra (Fin n) _ _ po := by
    rw [same,LieHom.range_eq_map,← gen,LieSubalgebra.map_lieSpan,im]
    unfold posetLieAlgebra downOp
    rw [hpo]
  refine ⟨Fin n,inferInstance,inferInstance,po,⟨?_⟩⟩
  exact eq ▸ f.equivRangeOfInjective inj

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_502047.main := by
  intro general classify certificate L lr la fd simple
  by_cases h : Module.finrank ℂ L = 248
  · obtain ⟨e⟩ := classify L h
    exact realize e certificate
  · exact realize (LieEquiv.refl : L ≃ₗ⁅ℂ⁆ L) (general L h)

end OMA.R_mo_502047_R2
