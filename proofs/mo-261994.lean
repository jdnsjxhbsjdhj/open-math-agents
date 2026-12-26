import OMAStatements.S_mo_261994

/-! ## Coefficients bounded above in height -/

namespace Branch261
open OMA.S_mo_261994 Finset
open scoped Classical
noncomputable section

variable {L K : Type} [AddCommGroup L] [Field K] {D : WeightSpace L}
  {a b : L} {f g : L → K} {m : ℤ}

def Bound (D : WeightSpace L) (f : L → K) (m : ℤ) := ∀ x, m < D.h x → f x = 0
def Upper (D : WeightSpace L) (f : L → K) := ∃ m, Bound D f m

lemma Upper.sub (u : Upper D f) (v : Upper D g) : Upper D (f-g) := by
  obtain ⟨m,hm⟩ := u
  obtain ⟨n,hn⟩ := v
  exact ⟨max m n,fun x h => by simp [hm x (by omega),hn x (by omega)]⟩

lemma Upper.mul (u : Upper D f) (c : K) : Upper D (fun x => c * f x) := by
  obtain ⟨m,hm⟩ := u
  exact ⟨m,fun x h => by simp [hm x h]⟩

lemma Upper.shift (u : Upper D f) (b : L) : Upper D (fun x => f (x+b)) := by
  obtain ⟨m,hm⟩ := u
  exact ⟨m-D.h b,fun x h => hm _ (by rw [map_add]; omega)⟩

lemma simultaneous {ι : Type} {s : Finset ι} {f : ι → L → K}
    (u : ∀ i ∈ s, Upper D (f i)) : ∃ m, ∀ i ∈ s, Bound D (f i) m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m,hm⟩ := ih (fun i hi => u i (mem_insert_of_mem hi))
    obtain ⟨n,hn⟩ := u a (mem_insert_self _ _)
    refine ⟨max m n,?_⟩
    intro i hi x h
    rcases mem_insert.mp hi with rfl|hi
    · exact hn x (by omega)
    · exact hm i hi x (by omega)

lemma upper_sum {ι : Type} {s : Finset ι} {f : ι → L → K}
    (u : ∀ i ∈ s, Upper D (f i)) : Upper D (fun x => ∑ i ∈ s, f i x) := by
  obtain ⟨m,hm⟩ := simultaneous u
  exact ⟨m,fun x h => sum_eq_zero fun i hi => hm i hi x h⟩

lemma top (u : Upper D f) (ne : f ≠ 0) :
    ∃ x, f x ≠ 0 ∧ Bound D f (D.h x) := by
  obtain ⟨m,hm⟩ := u
  let P (n : ℤ) := ∃ x, D.h x = n ∧ f x ≠ 0
  have upper : ∃ b, ∀ n, P n → n ≤ b := by
    refine ⟨m,?_⟩
    rintro _ ⟨x,rfl,h⟩
    exact le_of_not_gt fun e => h (hm _ e)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  obtain ⟨_,⟨y,rfl,hy⟩,m⟩ := Int.exists_greatest_of_bdd upper ⟨_,x,rfl,hx⟩
  exact ⟨y,hy,fun z h => by_contra fun e => (m _ ⟨z,rfl,e⟩).not_gt h⟩

lemma upper_atom (D : WeightSpace L) (v : L) : Upper D (atom (K := K) v) := by
  refine ⟨D.h v,fun x h => ?_⟩
  have n : x ≠ v := fun e => by rw [e] at h; omega
  simp [atom,n]

lemma ahead (ha : 0 < D.h a) (x : L) (k : ℕ) :
    D.h x + k < D.h (x+(k+1) • a) := by
  rw [map_add,map_nsmul,nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left (show 1 ≤ D.h a by omega)
    (show 0 ≤ ((k+1 : ℕ) : ℤ) by positivity)
  omega

lemma Bound.diagonal (hf : Bound D f (D.h b)) (ha : 0 < D.h a) (z : Factor K) :
    stringOp a z f b = z.u * f b := by
  have e (k : ℕ) : f (b+(k+1) • a) = 0 := hf _ (by have := ahead ha b k; omega)
  simp [stringOp,e]

lemma Bound.op (hf : Bound D f m) (ha : 0 < D.h a) (z : Factor K) :
    Bound D (stringOp a z f) m := by
  intro b hb
  have g : Bound D f (D.h b) := fun x h => hf _ (by omega)
  rw [g.diagonal ha,hf _ hb,mul_zero]

lemma Upper.op (hf : Upper D f) (ha : 0 < D.h a) (z : Factor K) :
    Upper D (stringOp a z f) := hf.imp fun _ u => u.op ha z

lemma cut (hf : Bound D f m) (ha : 0 < D.h a) (z : Factor K) (x : L) (N : ℕ)
    (hn : m ≤ D.h x + N) :
    stringOp a z f x = z.u * f x + (z.u * z.c - z.v) *
      ∑ k ∈ range N, z.c ^ k * f (x+(k+1) • a) := by
  unfold stringOp
  congr 2
  apply finsum_eq_sum_of_support_subset
  intro k h
  by_contra nn
  have t : N ≤ k := by simpa using nn
  have e := ahead ha x k
  exact h (by simp [hf _ (by omega : m < D.h (x+(k+1) • a))])

lemma equation (hf : Upper D f) (ha : 0 < D.h a) (z : Factor K) (x : L) :
    stringOp a z f x - z.c * stringOp a z f (x+a) = z.u * f x - z.v * f (x+a) := by
  obtain ⟨m,hf⟩ := hf
  let n := (m-D.h x).toNat
  have h : m ≤ D.h x + n := by unfold n; omega
  rw [cut hf ha z x (n+1) (by omega),cut hf ha z (x+a) n (by rw [map_add]; omega),
    sum_range_succ']
  have s : (∑ k ∈ range n, z.c ^ (k+1) * f (x+(k+1+1) • a)) =
      z.c * ∑ k ∈ range n, z.c ^ k * f (x+a+(k+1) • a) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [pow_succ,(show x+(k+1+1) • a = x+a+(k+1) • a by rw [succ_nsmul]; abel)]
    ring
  rw [s]
  simp only [zero_add,pow_zero,one_smul,one_mul]
  ring

end
end Branch261

/-! ## Operators on root strings -/

namespace Branch261
open OMA.S_mo_261994 Finset
open scoped Classical
noncomputable section

variable {L K : Type} [AddCommGroup L] [Field K] {D : WeightSpace L}
  {a b : L} {f g : L → K} {m : ℤ}

def stencil (a : L) (p q : K) (f : L → K) (x : L) := p * f x - q * f (x+a)

lemma Upper.stencil (hf : Upper D f) (a : L) (p q : K) :
    Upper D (stencil a p q f) := (hf.mul p).sub ((hf.shift a).mul q)

lemma pencil (hf : Upper D f) (ha : 0 < D.h a) (z : Factor K) :
    stencil a 1 z.c (stringOp a z f) = stencil a z.u z.v f := by
  funext x
  simpa only [stencil,one_mul] using equation hf ha z x

lemma injective (hf : Upper D f) (hg : Upper D g) (ha : 0 < D.h a) (c : K)
    (e : stencil a 1 c f = stencil a 1 c g) : f = g := by
  by_contra ne
  obtain ⟨x,hx,high⟩ := top (hf.sub hg) (sub_ne_zero.mpr ne)
  have k : f (x+a) = g (x+a) := sub_eq_zero.mp (high _ (by rw [map_add]; omega))
  have z := congrFun e x
  simp only [stencil,one_mul,k,sub_left_inj] at z
  exact hx (sub_eq_zero.mpr z)

lemma commute_stencil (a b : L) (p q r s : K) (f : L → K) :
    stencil a p q (stencil b r s f) = stencil b r s (stencil a p q f) := by
  funext x
  simp only [stencil,add_right_comm x a b]
  ring

lemma through (hf : Upper D f) (ha : 0 < D.h a) (z : Factor K)
    (b : L) (p q : K) :
    stringOp a z (stencil b p q f) = stencil b p q (stringOp a z f) := by
  apply injective ((hf.stencil _ _ _).op ha _) ((hf.op ha _).stencil _ _ _) ha z.c
  rw [pencil (hf.stencil _ _ _) ha,commute_stencil a b 1,pencil hf ha,
    commute_stencil]

lemma interchange (hf : Upper D f) (ha : 0 < D.h a) (hb : 0 < D.h b)
    (z u : Factor K) : stringOp a z (stringOp b u f) = stringOp b u (stringOp a z f) := by
  apply injective ((hf.op hb _).op ha _) ((hf.op ha _).op hb _) ha z.c
  rw [pencil (hf.op hb _) ha,← through (hf.op ha _) hb,pencil hf ha,through hf hb]

lemma op_sum {ι : Type} {s : Finset ι} {f : ι → L → K} (h : ∀ i ∈ s, Upper D (f i))
    (ha : 0 < D.h a) (z : Factor K) :
    stringOp a z (fun x => ∑ i ∈ s, f i x) =
    fun x => ∑ i ∈ s, stringOp a z (f i) x := by
  apply injective ((upper_sum h).op ha _)
    (upper_sum (f := fun i => stringOp a z (f i)) (fun i hi => (h i hi).op ha _)) ha z.c
  rw [pencil (upper_sum h) ha]
  funext x
  simp only [stencil,one_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => (equation (h i hi) ha z x).symm

lemma op_smul (hf : Upper D f) (ha : 0 < D.h a) (z : Factor K) (d : K) :
    stringOp a z (fun x => d * f x) = fun x => d * stringOp a z f x := by
  have e := through hf ha z a d 0
  unfold stencil at e
  simpa using e

lemma op_sub (hf : Upper D f) (hg : Upper D g) (ha : 0 < D.h a) (z : Factor K) :
    stringOp a z (f-g) = stringOp a z f - stringOp a z g := by
  apply injective ((hf.sub hg).op ha _) ((hf.op ha _).sub (hg.op ha _)) ha z.c
  rw [pencil (hf.sub hg) ha]
  funext x
  simp only [stencil,Pi.sub_apply,one_mul]
  linear_combination -equation hf ha z x + equation hg ha z x

def peel (t : K) (_ : L) : Factor K := ⟨t,1,1⟩

lemma cancel (hf : Upper D f) (ha : 0 < D.h a) (t u v : K) :
    stringOp a (peel t a) (stringOp a ⟨1,u,v⟩ f) = stringOp a ⟨t,u,v⟩ f := by
  apply injective ((hf.op ha _).op ha _) (hf.op ha _) ha t
  rw [pencil hf ha (⟨t,u,v⟩ : Factor K)]
  exact (pencil (hf.op ha _) ha (peel t a)).trans (pencil hf ha ⟨1,u,v⟩)

end
end Branch261

/-! ## Reordering and localizing a product of string operators -/

namespace Branch261
open OMA.S_mo_261994 Finset
open scoped Classical
noncomputable section

variable {L K : Type} [AddCommGroup L] [Field K] {D : WeightSpace L}
  {a b : L} {f g : L → K} {m : ℤ} {l r : List L}

def Upward (D : WeightSpace L) (l : List L) := ∀ a ∈ l, 0 < D.h a

lemma Upward.tail (h : Upward D (b :: l)) : Upward D l := fun a ha => h a (by simp [ha])

lemma Upward.head (h : Upward D (b :: l)) : 0 < D.h b := h b (by simp)

lemma Upward.reorder (h : Upward D l) (p : l.Perm r) : Upward D r :=
  fun a ha => h a (p.mem_iff.mpr ha)

lemma Upward.perm (h : Upward D l) (p : l.Perm r) (z : L → Factor K)
    (bounded : ∀ (w : List L), Upward D w → Upper D (walk z f w)) :
    walk z f l = walk z f r := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [walk,ih h.tail]
  | swap a b l =>
    simp only [walk]
    exact interchange (bounded _ h.tail.tail) h.head h.tail.head _ _
  | trans p q ih jh => exact (ih h).trans (jh (h.reorder p))

lemma Bound.walk (hf : Bound D f m) (h : Upward D l) (z : L → Factor K) :
    Bound D (walk z f l) m := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (ih h.tail).op h.head _

lemma Upper.walk (hf : Upper D f) (h : Upward D l) (z : L → Factor K) :
    Upper D (walk z f l) := hf.imp fun _ u => u.walk h z

lemma rearrange (h : Upward D l) (hf : Upper D f) (p : l.Perm r) (z : L → Factor K) :
    walk z f l = walk z f r := h.perm p z (fun _ e => hf.walk e z)

lemma walk_sum {ι : Type} {s : Finset ι} {f : ι → L → K}
    (u : ∀ i ∈ s, Upper D (f i)) (h : Upward D l) (z : L → Factor K) :
    walk z (fun x => ∑ i ∈ s, f i x) l = fun x => ∑ i ∈ s, walk z (f i) l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [walk,ih h.tail]
    exact op_sum (f := fun i => walk z (f i) l) (fun i hi => (u i hi).walk h.tail z) h.head _

lemma walk_smul (hf : Upper D f) (h : Upward D l) (z : L → Factor K) (d : K) :
    walk z (fun x => d * f x) l = fun x => d * walk z f l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [walk,ih h.tail]
    exact op_smul (hf.walk h.tail z) h.head _ _

lemma walk_sub (hf : Upper D f) (hg : Upper D g) (h : Upward D l) (z : L → Factor K) :
    walk z (f-g) l = walk z f l - walk z g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [walk,ih h.tail]
    exact op_sub (hf.walk h.tail z) (hg.walk h.tail z) h.head _

lemma walk_diag (hf : Bound D f (D.h b)) (h : Upward D l) (z : L → Factor K) :
    walk z f l b = (l.map fun a => (z a).u).prod * f b := by
  induction l with
  | nil => simp [walk]
  | cons a l ih =>
    rw [walk,(hf.walk h.tail z).diagonal h.head,ih h.tail,List.map_cons,List.prod_cons,mul_assoc]

lemma walk_coeff {S : Finset L} (hf : Bound D f (D.h b)) (h : Upward D S.toList)
    (z : L → Factor K) : walk z f S.toList b = (∏ a ∈ S, (z a).u) * f b := by
  rw [walk_diag hf h,← List.prod_toFinset _ (nodup_toList S),toList_toFinset]

lemma walk_reach {x : L} {z : L → Factor K} (φ : L →+ ℤ)
    (nonneg : ∀ a ∈ l, (z a).u * (z a).c ≠ (z a).v → 0 ≤ φ a)
    (n : walk z f l x ≠ 0) : ∃ y, f y ≠ 0 ∧ φ x ≤ φ y := by
  induction l generalizing x with
  | nil => exact ⟨x,n,le_rfl⟩
  | cons a l ih =>
    have tt (x) (n : walk z f l x ≠ 0) := ih
      (fun b h => nonneg b (List.mem_cons_of_mem _ h)) n
    by_cases e : walk z f l x = 0
    · by_cases trivial : (z a).u * (z a).c = (z a).v
      · simp [walk,stringOp,trivial,e] at n
      have t := nonneg a (by simp) trivial
      by_cases j : ∃ k : ℕ, walk z f l (x+(k+1) • a) ≠ 0
      · obtain ⟨k,hk⟩ := j
        obtain ⟨y,hy,l⟩ := tt _ hk
        refine ⟨y,hy,le_trans ?_ l⟩
        rw [map_add,map_nsmul,nsmul_eq_mul]
        exact le_add_of_nonneg_right (by positivity)
      push Not at j
      simp [walk,stringOp,e,j] at n
    · exact tt _ e

lemma walk_comm (hf : Upper D f) (ha : 0 < D.h a) (h : Upward D l)
    (z : L → Factor K) (u : Factor K) :
    walk z (stringOp a u f) l = stringOp a u (walk z f l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [walk,ih h.tail]
    exact interchange (hf.walk h.tail z) h.head ha _ _

end
end Branch261

/-! ## Reciprocal root factors extract the branching walk -/

namespace Branch261
open OMA.S_mo_261994 Finset
open scoped Classical
noncomputable section

variable {L K : Type} [AddCommGroup L] [Field K] {D : WeightSpace L}
  {f : L → K} {R S : Chamber L} {l : List L}

lemma roots_up (h : Based D R) : Upward D R.roots.toList :=
  fun a ha => h.positive a (mem_toList.mp ha)

lemma adjusted (R : Chamber L) (t : K) (A : Finset L) (w : L ≃+ L)
    (hf : Upper D f) (h : Upward D l) :
    walk (peel t) (walk (factor R t ∅ w) f l) (l.filter (· ∈ A)) =
      walk (factor R t A w) f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h' : Upward D (l.filter (· ∈ A)) :=
      fun b hb => h.tail _ (List.mem_filter.mp hb).1
    have k := walk_comm (hf.walk h.tail (factor R t ∅ w)) h.head h'
      (peel t) (factor R t ∅ w a)
    rw [ih h.tail] at k
    by_cases e : a ∈ A
    · rw [List.filter_cons,if_pos (decide_eq_true e)]
      simp only [walk]
      rw [k]
      have b := hf.walk h.tail (factor R t A w)
      simpa [factor,e] using cancel b h.head t
        (if w.symm a ∈ R.roots then 1 else t) (if w.symm a ∈ R.roots then t else 1)
    · rw [List.filter_cons,if_neg (by simpa using e)]
      simp only [walk]
      rw [k]
      simp [factor,e]

lemma projection_term (h : Based D R) {A : Finset L} (ha : A ⊆ R.roots)
    (t : K) (w : L ≃+ L) (hf : Upper D f) :
    walk (peel t) (walk (factor R t ∅ w) f R.roots.toList) A.toList =
      walk (factor R t A w) f R.roots.toList := by
  have up : Upward D A.toList := fun a hx => h.positive a (ha (mem_toList.mp hx))
  have e : A.toList.Perm (R.roots.toList.filter (· ∈ A)) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) ((nodup_toList _).filter _)).2
    intro a
    simp
    exact fun a' => ha a'
  rw [rearrange up (hf.walk (roots_up h) _) e,adjusted R t A w hf (roots_up h)]

def project (S : Chamber L) (t : K) (f : L → K) := walk (peel t) f S.roots.toList

lemma hall_upper (h : Based D R) (t : K) (y : L) : Upper D (hall R t y) := by
  have b (w : L ≃+ L) (_ : w ∈ R.weyl) :=
    (upper_atom D (w y)).walk (roots_up h) (factor R t ∅ w)
  exact (upper_sum b).mul _

lemma project_hall (h : Based D R) (hs : Based D S) (sub : S.roots ⊆ R.roots)
    (t : K) (y : L) : project S t (hall R t y) = flow R t S.roots y := by
  have b (w : L ≃+ L) (_ : w ∈ R.weyl) :=
    (upper_atom D (w y)).walk (roots_up h) (factor R t ∅ w)
  let g := fun w : L ≃+ L => walk (factor R t ∅ w) (atom (w y)) R.roots.toList
  change walk (peel t) (fun x => (poincare R t y)⁻¹ * ∑ w ∈ R.weyl, g w x)
      S.roots.toList = _
  rw [walk_smul (upper_sum (f := g) b) (roots_up hs),walk_sum (f := g) b (roots_up hs)]
  funext x
  unfold flow
  congr 1
  exact sum_congr rfl fun w _ => congrFun (projection_term h sub t w (upper_atom D (w y))) x

end
end Branch261

/-! ## The effect of a simple reflection on a single Weyl summand -/

namespace Branch261
open OMA.S_mo_261994 Finset
open scoped Classical
noncomputable section

variable {L K : Type} [AddCommGroup L] [Field K] {D : WeightSpace L}
  {R : Chamber L} {a : L} {w : L ≃+ L}

lemma transport (l : List L) (s : L ≃+ L) (R : Chamber L)
    (t : K) (w : L ≃+ L) (y x : L) :
    walk (factor R t ∅ w) (atom (w y)) l x =
    walk (factor R t ∅ (w.trans s)) (atom ((w.trans s) y)) (l.map s) (s x) := by
  induction l generalizing x with
  | nil => simp [walk,atom]
  | cons b l ih =>
    have e : factor R t ∅ (w.trans s) (s b) = factor R t ∅ w b := by simp [factor]
    rw [List.map_cons,walk,walk,e]
    unfold stringOp
    rw [ih]
    congr 2
    apply finsum_congr
    intro i
    rw [ih,map_add,map_nsmul]

lemma remove (R : Chamber L) {a} (ha : a ∈ R.roots) :
    R.roots.toList.Perm (a :: (R.roots.erase a).toList) := by
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_cons.mpr
    ⟨by simp,nodup_toList _⟩)).2
  intro b
  by_cases h : b = a
  · simp [h,ha]
  · simp [h]

lemma tail_up (h : Based D R) (a : L) : Upward D (R.roots.erase a).toList :=
  fun _ e => h.positive _ (mem_of_mem_erase (mem_toList.mp e))

lemma reflected (h : Based D R) (ha : a ∈ R.simple) :
    (R.roots.erase a).toList.Perm ((R.roots.erase a).toList.map (R.refl a)) := by
  let s := R.refl a
  have go (b) (hb : b ∈ R.roots.erase a) : s b ∈ R.roots.erase a := by
    obtain ⟨ne,u⟩ := mem_erase.mp hb
    have b' := h.others a ha b u ne
    refine mem_erase.mpr ⟨?_,b'⟩
    intro e
    have p := h.positive _ u
    have q := h.positive a (h.subset ha)
    have t : b = -a := calc
      b = s (s b) := (h.square _ ha _).symm
      _ = -a := by rw [e]; exact h.reverse _ ha
    rw [t,map_neg] at p
    omega
  apply (List.perm_ext_iff_of_nodup (nodup_toList _)
    ((nodup_toList _).map (R.refl a).injective)).2
  intro b
  simp only [mem_toList,List.mem_map]
  constructor
  · exact fun hb => ⟨_,go _ hb,h.square _ ha b⟩
  · rintro ⟨z,hz,rfl⟩
    exact go _ hz

def term (R : Chamber L) (t : K) (w : L ≃+ L) (y : L) :=
  walk (factor R t ∅ w) (atom (w y)) R.roots.toList

def rest (R : Chamber L) (t : K) (a : L) (w : L ≃+ L) (y : L) :=
  walk (factor R t ∅ w) (atom (w y)) (R.roots.erase a).toList

lemma rest_eq (h : Based D R) (ha : a ∈ R.simple) (t : K) (w : L ≃+ L) (y x : L) :
    rest R t a w y x = rest R t a (w.trans (R.refl a)) y (R.refl a x) := by
  unfold rest
  rw [transport _ (R.refl a) R t w]
  exact congrFun (rearrange (tail_up h a) (upper_atom D _) (reflected h ha) _).symm _

lemma consecutive (h : Based D R) (ha : a ∈ R.simple) (t : K) (w : L ≃+ L) (y x : L) :
    term R t w y x - term R t w y (x+a) =
    (factor R t ∅ w a).u * rest R t a w y x -
      (factor R t ∅ w a).v * rest R t a w y (x+a) := by
  unfold term rest
  rw [rearrange (roots_up h) (upper_atom D _) (remove R (h.subset ha)),walk]
  have z := equation ((upper_atom D (w y)).walk (tail_up h a) (factor R t ∅ w))
    (h.positive a (h.subset ha)) (factor R t ∅ w a) x
  simpa [factor] using z

lemma is_negative (h : Based D R) (ha : a ∈ R.simple) (hw : w ∈ R.weyl) :
    (w.trans (R.refl a)).symm a ∈ R.roots ↔ w.symm a ∉ R.roots := by
  have s : (R.refl a).symm a = -a := by
    apply (R.refl a).injective
    rw [AddEquiv.apply_symm_apply,map_neg,h.reverse _ ha,neg_neg]
  change w.symm ((R.refl a).symm a) ∈ R.roots ↔ _
  rw [s,map_neg]
  constructor
  · intro u v
    have x := h.positive _ u
    have y := h.positive _ v
    rw [map_neg] at x
    omega
  · exact fun e => (h.signs _ hw a (h.subset ha)).resolve_left e

lemma term_reflect (h : Based D R) (ha : a ∈ R.simple) (hw : w ∈ R.weyl)
    (t : K) (y x : L) :
    term R t w y x - term R t w y (x+a) =
    term R t (w.trans (R.refl a)) y (R.refl a x) -
      term R t (w.trans (R.refl a)) y (R.refl a (x+a)) := by
  have e : R.refl a (x+a) + a = R.refl a x := by
    rw [map_add,h.reverse _ ha]; abel
  have g := consecutive h ha t (w.trans (R.refl a)) y (R.refl a (x+a))
  rw [e,← rest_eq h ha,← rest_eq h ha] at g
  rw [consecutive h ha]
  simp only [factor,is_negative h ha hw] at g ⊢
  split_ifs at g ⊢ <;> linear_combination g

end
end Branch261

/-! ## Reflection invariance and the finite norm bound -/

namespace Branch261
open OMA.S_mo_261994 Finset
open scoped Classical
noncomputable section

variable {L K : Type} [AddCommGroup L] [Field K] {D : WeightSpace L}
  {R : Chamber L} {a y x : L}

def Invariant (R : Chamber L) (f : L → K) := ∀ a ∈ R.simple, ∀ x, f (R.refl a x) = f x

omit [Field K] in
lemma along (d : L → K) (a : L) (e : ∀ x, d (x+a) = d x) (x : L) (k : ℤ) :
    d (x+k • a) = d x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_smul,one_smul,← add_assoc,e,ih]
  | pred i ih =>
    rw [sub_smul,one_smul,← e (x+_),show x+(-(i:ℤ) • a-a)+a = x + (-(i:ℤ)) • a by abel,ih]

lemma weyl_diff (h : Based D R) (ha : a ∈ R.simple) (t : K) (y x : L) :
    hall R t y x - hall R t y (x+a) =
      hall R t y (R.refl a x) - hall R t y (R.refl a (x+a)) := by
  simp only [hall,flow,← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_bij (fun w _ => w.trans (R.refl a))
  · exact fun w hw => h.left _ ha w hw
  · intro u _ v _ e
    ext x
    exact (R.refl a).injective (DFunLike.congr_fun e x)
  · intro w hw
    refine ⟨_,h.left _ ha w hw,?_⟩
    ext x
    exact h.square _ ha _
  · exact fun w hw => term_reflect h ha hw t y x

lemma invariant [CharZero K] (h : Based D R) (t : K) (y : L) : Invariant R (hall R t y) := by
  intro a ha x
  let H := hall R t y
  let d (v) := H (R.refl a v) - H v
  have step (v) : d (v+a) = d v := by
    unfold d H
    linear_combination weyl_diff h ha t y v
  obtain ⟨k,e⟩ := h.string a ha x
  have z := along d a step x k
  rw [← e] at z
  unfold d at z
  rw [h.square _ ha] at z
  change H (R.refl a x) = H x
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (2:K) * (H (R.refl a x) - H x) = 0 by
    linear_combination -z)).resolve_left
  norm_num

lemma norm_le (D : WeightSpace L) {x y : L} (h : D.dot x x ≤ D.dot x y) :
    D.dot x x ≤ D.dot y y := by
  by_cases e : x-y = 0
  · rw [sub_eq_zero.mp e]
  have p := D.definite _ e
  simp only [map_sub,AddMonoidHom.sub_apply,D.symm y x] at p
  omega

omit [AddCommGroup L] in
lemma atom_of_ne_zero {k : L} (h : atom (K := K) x k ≠ 0) : k = x := by
  by_contra n
  simp [atom,n] at h

lemma exists_term (R : Chamber L) (A : Finset L) {t : K}
    (h : flow R t A y x ≠ 0) :
    ∃ w ∈ R.weyl, walk (factor R t A w) (atom (w y)) R.roots.toList x ≠ 0 := by
  by_contra! neg
  exact h (by unfold flow; rw [sum_eq_zero neg,mul_zero])

lemma dom_bound (h : Based D R) (d : Dom D R x) {t : K} (n : hall R t y x ≠ 0) :
    D.dot x x ≤ D.dot y y := by
  obtain ⟨w,hw,n⟩ := exists_term R ∅ n
  obtain ⟨v,hv,e⟩ := walk_reach (D.dot x) (fun a ha _ => d a (mem_toList.mp ha)) n
  rw [atom_of_ne_zero hv] at e
  exact (norm_le D e).trans_eq (h.orthogonal _ hw _ _)

lemma support_bound [CharZero K] (h : Based D R) {t : K} (n : hall R t y x ≠ 0) :
    D.dot x x ≤ D.dot y y := by
  let A := (D.ball (D.dot x x)).filter fun u =>
    D.dot u u = D.dot x x ∧ hall R t y u ≠ 0
  have ne : x ∈ A := mem_filter.mpr ⟨(D.inside _ _).mpr le_rfl,rfl,n⟩
  obtain ⟨v,hv,top⟩ := exists_max_image A D.h ⟨_,ne⟩
  obtain ⟨d,hv⟩ := (mem_filter.mp hv).2
  have dom : Dom D R v := by
    by_contra c
    obtain ⟨a,ha,k⟩ := h.raises v c
    have e := (h.norm a ha v).trans d
    exact k.not_ge (top _ (mem_filter.mpr
      ⟨(D.inside _ _).mpr e.le,e,by rw [invariant h t y a ha]; exact hv⟩))
  exact d.ge.trans (dom_bound h dom hv)

end
end Branch261

/-! ## Vanishing of all incorrect dominant projections

A surviving drop at an inverted root pairs nonnegatively with
the difference between the desired weight and the translated
highest weight. The whole displacement would therefore have
nonpositive squared norm.
-/

namespace Branch261
open OMA.S_mo_261994 Finset
open scoped Classical
noncomputable section

variable {L K : Type} [AddCommGroup L] [Field K] {D : WeightSpace L}
  {R S : Chamber L} {y x : L} {w : L ≃+ L}

lemma only_diagonal (h : Based D R) (dy : Dom D R y) (dx : Dom D R x)
    (hw : w ∈ R.weyl) {t : K}
    (n : walk (factor R t R.roots w) (atom (w y)) R.roots.toList x ≠ 0) :
    x = w y := by
  have pos (a) (ha : a ∈ R.roots.toList)
      (e : (factor R t R.roots w a).u * (factor R t R.roots w a).c ≠
        (factor R t R.roots w a).v) : 0 ≤ D.dot (x-w y) a := by
    have u := mem_toList.mp ha
    have m : w.symm a ∉ R.roots := by
      intro b
      simp [factor,u,b] at e
    have neg := (h.signs _ hw _ u).resolve_left m
    have p := dy _ neg
    rw [map_neg] at p
    have q := dx a u
    have r := h.orthogonal _ hw y (w.symm a)
    rw [AddEquiv.apply_symm_apply] at r
    rw [map_sub,AddMonoidHom.sub_apply,r]
    omega
  obtain ⟨k,hk,b⟩ := walk_reach (D.dot (x-w y)) pos n
  rw [atom_of_ne_zero hk] at b
  by_contra ne
  have d := D.definite _ (sub_ne_zero.mpr ne)
  rw [map_sub (D.dot (x-w y))] at d
  omega

lemma diagonal_term (h : Based D R) (dy : Dom D R y) (dx : Dom D R x)
    (hw : w ∈ R.weyl) (t : K) :
    walk (factor R t R.roots w) (atom (w y)) R.roots.toList x =
      if x = y then (if w y = y then ∏ a ∈ R.roots, (factor R t ∅ w a).u else 0)
      else 0 := by
  by_cases p : x = w y
  · have e : w y = y := h.fundamental _ hw y dy (p ▸ dx)
    have u : Bound D (atom (K := K) (w y)) (D.h x) := by
      intro v hv
      exact by_contra fun n => hv.ne (by rw [atom_of_ne_zero n,p])
    rw [walk_coeff u (roots_up h)]
    simp [factor,atom,p,e]
  have n : walk (factor R t R.roots w) (atom (w y)) R.roots.toList x = 0 :=
    by_contra fun z => p (only_diagonal h dy dx hw z)
  rw [n]
  split_ifs <;> simp_all

lemma orthogonal (h : Based D R) (dy : Dom D R y) (dx : Dom D R x)
    {t : K} (u : poincare R t y ≠ 0) :
    project R t (hall R t y) x = if x = y then 1 else 0 := by
  rw [project_hall h h (Subset.refl _)]
  unfold flow
  rw [sum_congr rfl (fun _ hw => diagonal_term h dy dx hw t)]
  by_cases ne : x = y
  · simp only [ne,if_true]
    exact inv_mul_cancel₀ u
  · simp [ne]

lemma projected_bound [CharZero K] (h : Based D R) (d : Dom D S x)
    {t : K} (ne : project S t (hall R t y) x ≠ 0) :
    D.dot x x ≤ D.dot y y := by
  obtain ⟨u,n,k⟩ := walk_reach (D.dot x) (fun a ha _ => d a (mem_toList.mp ha)) ne
  exact (norm_le D k).trans (support_bound h n)

lemma faithful (h : Based D R) {f : L → K} (hf : Upper D f) (sym : Invariant R f)
    (t : K) (zero : ∀ x, Dom D R x → project R t f x = 0) : f = 0 := by
  by_contra n
  obtain ⟨v,nv,b⟩ := top hf n
  have d : Dom D R v := by
    by_contra z
    obtain ⟨a,ha,k⟩ := h.raises v z
    exact nv ((sym a ha v).symm.trans (b _ k))
  have n := zero v d
  rw [project,walk_coeff b (roots_up h)] at n
  exact nv (by simpa [peel] using n)

end
end Branch261

/-! ## Checking the common denominator identity directly -/

namespace Branch261
open OMA.S_mo_261994 Finset
open scoped Classical
noncomputable section

variable {L K : Type} [AddCommGroup L] [Field K] {D : WeightSpace L}
  {R : Chamber L} {f : L → K} {l : List L}

lemma push_binomial (g : L → K × K) (a : L) (p q : K) :
    binomials g (stencil a p q f) l = stencil a p q (binomials g f l) := by
  induction l with
  | nil => rfl
  | cons b r ih =>
    change stencil b (g b).1 (g b).2 (binomials g (stencil a p q f) r) = _
    rw [ih,commute_stencil]
    rfl

lemma binomials_sum {ι} (s : Finset ι) (g : L → K × K) (k : ι → L → K) (x : L) :
    binomials g (fun z => ∑ i ∈ s, k i z) l x = ∑ i ∈ s, binomials g (k i) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons b r ih => simp only [binomials,ih,mul_sum,sum_sub_distrib]

lemma binomials_smul (g : L → K × K) (c : K) (x : L) :
    binomials g (fun z => c * f z) l x = c * binomials g f l x := by
  induction l generalizing x with
  | nil => rfl
  | cons b r ih =>
    simp only [binomials,ih]
    ring

lemma clear_term (hf : Upper D f) (u : Upward D l) (R : Chamber L) (w : L ≃+ L) (t : K) :
    binomials (fun _ => (1,1)) (walk (factor R t ∅ w) f l) l =
      binomials (fun a => if w.symm a ∈ R.roots then (1,t) else (t,1)) f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    let z := factor R t ∅ w
    let B : L → K × K := fun _ => (1,1)
    let g := walk z f l
    change stencil a 1 1 (binomials B (stringOp a (z a) g) l) = _
    rw [← push_binomial]
    have p : stencil a 1 1 (stringOp a (z a) g) = stencil a (z a).u (z a).v g := by
      have e : (z a).c = 1 := by simp [z,factor]
      exact e ▸ pencil (hf.walk u.tail z) u.head (z a)
    rw [p,push_binomial]
    unfold g B z
    rw [ih u.tail]
    funext x
    by_cases e : w.symm a ∈ R.roots <;> simp [binomials,stencil,factor,e]

lemma cleared (h : Based D R) {t : K} {y} (n : poincare R t y ≠ 0) (x : L) :
    poincare R t y * binomials (fun _ => (1,1)) (hall R t y) R.roots.toList x =
      numerator R t y x := by
  let k := fun w => term R t w y
  change poincare R t y * binomials (fun _ => (1,1))
    (fun z => (poincare R t y)⁻¹ * ∑ w ∈ R.weyl, k w z) R.roots.toList x = _
  rw [binomials_smul,← mul_assoc,mul_inv_cancel₀ n,one_mul,binomials_sum]
  exact sum_congr rfl fun w _ => congrFun (clear_term (upper_atom D _) (roots_up h) R w t) x

end
end Branch261

/-! ## Reconstructing the entire polynomial from its branching coefficients -/

namespace Branch261
open OMA.S_mo_261994 Finset
open scoped Classical
noncomputable section

variable {L K : Type} [AddCommGroup L] [Field K] [CharZero K]
  {D : WeightSpace L} {R S : Chamber L}

lemma regular (h : Based D R) {t : K} (ht : Transcendental ℚ t) (y : L) :
    poincare R t y ≠ 0 := by
  let P : Polynomial ℚ := ∑ w ∈ R.weyl, if w y = y then
    ∏ a ∈ R.roots, (if w.symm a ∈ R.roots then (1 : Polynomial ℚ) else Polynomial.X)
    else 0
  have val : Polynomial.aeval t P = poincare R t y := by
    unfold P poincare
    rw [map_sum]
    refine sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [map_prod]
      refine prod_congr rfl fun a _ => ?_
      by_cases g : w.symm a ∈ R.roots <;> simp [factor,g]
    · exact map_zero _
  intro z
  have e : P = 0 := (transcendental_iff_injective.mp ht) (val.trans (z.trans (map_zero _).symm))
  have pos : 0 < Polynomial.eval 1 P := by
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_prod,apply_ite,
      Polynomial.eval_one,Polynomial.eval_zero,Polynomial.eval_X,ite_self,prod_const_one]
    apply sum_pos'
    · intro i _
      split <;> norm_num
    · exact ⟨_,h.identity,by simp⟩
  simp [e] at pos

def reconstruction (D : WeightSpace L) (R S : Chamber L) (t : K) (y x : L) :=
  ∑ m ∈ labels D S y, flow R t S.roots y m * hall S t m x

omit [CharZero K] in
lemma ready (D : WeightSpace L) (R : Chamber L) (hs : Based D S) (t : K) (y : L) :
    Upper D (reconstruction D R S t y) := by
  exact upper_sum (f := fun m x => flow R t S.roots y m * hall S t m x)
    (fun m _ => (hall_upper hs t m).mul _)

lemma reconstruct (h : Based D R) (hs : Based D S) (p : Parabolic R S)
    (t : K) (y : L) (reg : ∀ m ∈ labels D S y, poincare S t m ≠ 0) :
    hall R t y = reconstruction D R S t y := by
  apply sub_eq_zero.mp
  apply faithful hs ((hall_upper h t y).sub (ready _ R hs t y)) _ t
  · intro x dx
    rw [project,walk_sub (hall_upper h t y) (ready _ R hs t y) (roots_up hs),Pi.sub_apply]
    change project S t (hall R t y) x - project S t (reconstruction D R S t y) x = 0
    let g := fun m z => flow R t S.roots y m * hall S t m z
    have u (m) (_ : m ∈ labels D S y) : Upper D (g m) := (hall_upper hs t m).mul _
    have e : project S t (reconstruction D R S t y) x =
        ∑ m ∈ labels D S y, flow R t S.roots y m * (if x = m then 1 else 0) := by
      change walk (peel t) (fun z => ∑ m ∈ labels D S y, g m z) S.roots.toList x = _
      rw [walk_sum (f := g) u (roots_up hs)]
      refine sum_congr rfl fun m hm => ?_
      unfold g
      rw [walk_smul (hall_upper hs t m) (roots_up hs)]
      exact congrArg (flow R t S.roots y m * ·)
        (orthogonal hs (mem_filter.mp hm).2 dx (reg m hm))
    rw [e]
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq]
    by_cases m : x ∈ labels D S y
    · rw [if_pos m,project_hall h hs p.roots,sub_self]
    rw [if_neg m,sub_zero]
    exact by_contra fun ne =>
      m (mem_filter.mpr ⟨(D.inside _ _).2 (projected_bound h dx ne),dx⟩)
  · intro a ha x
    obtain ⟨a',r⟩ := p.generators a ha
    simp only [Pi.sub_apply,reconstruction,r,invariant h t y a a']
    apply congrArg (hall R t y x - ·)
    apply sum_congr rfl
    intro m _
    rw [← r,invariant hs t m a ha]

end
end Branch261

open OMA.S_mo_261994 Branch261

theorem OMA.solution : type_of% @OMA.S_mo_261994.main := by
  intro L K _ _ _ D R S h hs p t
  refine ⟨fun a => ⟨regular h a,regular hs a⟩,?_⟩
  intro y _ n reg
  exact ⟨cleared h n,fun x k => by_contra fun e => k.not_ge (support_bound h e),
    fun x => congrFun (reconstruct h hs p t y reg) x⟩
