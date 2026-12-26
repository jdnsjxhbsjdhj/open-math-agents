import OMAStatements.S_krw_constant_loss

/-!
A disproof using the simultaneous-choice idea of A. Karchmer and M. Karchmer,
"Saying Two Things at Once" (arXiv:2612.41222). Here both layers use
polynomial evaluations at the *same* field point. Auxiliary input bits
record the partial sums, so checking their consistency is inexpensive.
-/
open OMA.S_krw_constant_loss
noncomputable section
namespace KLoss
open scoped Classical

variable {V W : Type}

def flipF : Formula V → Formula V
  | .const b => .const (!b)
  | .lit v b => .lit v (!b)
  | .and a b => .or (flipF a) (flipF b)
  | .or a b => .and (flipF a) (flipF b)

@[simp] lemma flip_eval (x : V → Bool) (a : Formula V) :
    (flipF a).eval x = !(a.eval x) := by
  induction a with
  | lit v b => cases b <;> simp [flipF, Formula.eval]
  | _ => simp_all [flipF, Formula.eval, Bool.not_and, Bool.not_or]

@[simp] lemma flip_size (a : Formula V) : (flipF a).leaves = a.leaves := by
  induction a <;> simp_all [flipF, Formula.leaves]

def substF (g : V → Formula W) : Formula V → Formula W
  | .const b => .const b
  | .lit v b => if b then g v else flipF (g v)
  | .and a b => .and (substF g a) (substF g b)
  | .or a b => .or (substF g a) (substF g b)

lemma subst_eval (g : V → Formula W) (x : W → Bool) (a : Formula V) :
    (substF g a).eval x = a.eval (fun v => (g v).eval x) := by
  induction a with
  | lit v b => cases b <;> simp [substF, Formula.eval]
  | _ => simp_all [substF, Formula.eval]

lemma subst_size (g : V → Formula W) (a : Formula V) {k : ℕ}
    (hk : 1 ≤ k) (hg : ∀ i, (g i).leaves ≤ k) :
    (substF g a).leaves ≤ a.leaves * k := by
  induction a with
  | const b => simpa [substF, Formula.leaves]
  | lit v b => cases b <;> simpa [substF, Formula.leaves] using hg v
  | and a b ha hb | or a b ha hb =>
    simp only [substF, Formula.leaves, add_mul]
    exact Nat.add_le_add ha hb

abbrev PredB (V : Type) := (V → Bool) → Prop
def Cost (P : PredB V) (k : ℕ) : Prop :=
  ∃ a : Formula V, a.leaves ≤ k ∧ ∀ x, a.eval x = true ↔ P x

namespace Cost
variable {P Q : PredB V} {k l : ℕ}

lemma weaken (h : Cost P k) (e : k ≤ l) : Cost P l := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨a, b.trans e, c⟩

lemma congr (h : Cost P k) (e : ∀ x, P x ↔ Q x) : Cost Q k := by
  rwa [show Q = P from funext fun x => propext (e x).symm]

lemma neg (h : Cost P k) : Cost (fun x => ¬ P x) k := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨flipF a, by simpa, fun x => by simp [← c x]⟩

lemma conj (h : Cost P k) (g : Cost Q l) : Cost (fun x => P x ∧ Q x) (k+l) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,e,f⟩ := g
  exact ⟨.and a d, Nat.add_le_add b e, fun x => by simp [Formula.eval,c,f]⟩

lemma disj (h : Cost P k) (g : Cost Q l) : Cost (fun x => P x ∨ Q x) (k+l) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,e,f⟩ := g
  exact ⟨.or a d, Nat.add_le_add b e, fun x => by simp [Formula.eval,c,f]⟩

lemma iffC (h : Cost P k) (g : Cost Q l) :
    Cost (fun x => P x ↔ Q x) ((k+l)+(k+l)) :=
  ((h.conj g).disj (h.neg.conj g.neg)).congr (fun _ => by tauto)

lemma lit (i : V) : Cost (fun x => x i = true) 1 :=
  ⟨.lit i true, le_rfl, fun x => by simp [Formula.eval]⟩

lemma fixed (p : Prop) : Cost (V := V) (fun _ => p) 1 :=
  ⟨.const (decide p), le_rfl, fun _ => by simp [Formula.eval]⟩

lemma allC {I : Type} [Fintype I] {R : I → PredB V} (h : ∀ i, Cost (R i) k) :
    Cost (fun x => ∀ i, R i x) (1 + Fintype.card I * k) := by
  suffices ∀ s : Finset I, Cost (fun x => ∀ i ∈ s, R i x) (1 + s.card * k) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (fixed (V := V) True)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul, ← add_assoc]
    exact (ih.conj (h i)).congr (fun x => by simp [and_comm])

lemma exC {I : Type} [Fintype I] {R : I → PredB V} (h : ∀ i, Cost (R i) k) :
    Cost (fun x => ∃ i, R i x) (1 + Fintype.card I * k) :=
  (allC (R := fun i x => ¬ R i x) (fun i => (h i).neg)).neg.congr (fun x => by simp)

lemma sub (h : Cost P k) {f : V → (W → Bool) → Bool} (hl : 1 ≤ l)
    (hf : ∀ i, Cost (fun x => f i x = true) l) :
    Cost (fun x => P (fun i => f i x)) (k*l) := by
  obtain ⟨a,b,c⟩ := h
  choose g hg he using hf
  refine ⟨substF g a, (subst_size g a hl hg).trans (Nat.mul_le_mul_right l b), fun x => ?_⟩
  rw [subst_eval, c]
  have e : (fun i => (g i).eval x) = (fun i => f i x) := by
    funext i
    exact Bool.eq_iff_iff.mpr (he i x)
  rw [e]

lemma reindex (h : Cost P k) (g : V → W) : Cost (fun x => P (x ∘ g)) k := by
  simpa [Function.comp_def] using h.sub (f := fun i x => x (g i)) (l := 1) le_rfl
    (fun i => lit (g i))
end Cost

-- Prefix notation gives an elementary counting bound even for unbalanced trees.
abbrev Tok (V : Type) := Bool ⊕ ((V × Bool) ⊕ Bool)

def enc : Formula V → List (Tok V)
  | .const b => [.inl b]
  | .lit v b => [.inr (.inl (v,b))]
  | .and a b => .inr (.inr true) :: (enc a ++ enc b)
  | .or a b => .inr (.inr false) :: (enc a ++ enc b)

lemma enc_len (a : Formula V) : (enc a).length + 1 = 2 * a.leaves := by
  induction a <;> simp only [enc, List.length_cons, List.length_nil, List.length_append,
    Formula.leaves] <;> omega

lemma enc_prefix (a z : Formula V) (u v : List (Tok V))
    (h : enc a ++ u = enc z ++ v) : a = z ∧ u = v := by
  induction a generalizing z u v with
  | const c | lit i c => cases z <;> simp_all [enc]
  | and a b ha hb | or a b ha hb =>
    cases z <;> simp only [enc, List.cons_append, List.append_assoc,
      List.cons.injEq, Sum.inr.injEq, reduceCtorEq, true_and, false_and] at h
    all_goals
      try contradiction
      obtain ⟨rfl, e⟩ := ha _ _ _ h
      obtain ⟨rfl, rfl⟩ := hb _ _ _ e
      exact ⟨rfl,rfl⟩

lemma hard [Fintype V] {I : Type} [Fintype I] (P : I → PredB V)
    (hin : Function.Injective P) (k : ℕ)
    (h : Fintype.card (Tok V) ^ (2*k) < Fintype.card I) : ∃ i, ¬ Cost (P i) k := by
  by_contra! hsmall
  unfold Cost at hsmall
  choose a ha he using hsmall
  let pad (i : I) := List.replicate (2*k - (enc (a i)).length) (Sum.inl true : Tok V)
  let code : I → List.Vector (Tok V) (2*k) := fun i => ⟨enc (a i) ++ pad i, by
    simp only [pad, List.length_append, List.length_replicate]
    have := enc_len (a i)
    have := ha i
    omega⟩
  have inj : Function.Injective code := by
    intro i j hij
    have e := (enc_prefix (a i) (a j) (pad i) (pad j) (congrArg Subtype.val hij)).1
    apply hin
    funext x
    exact propext (by rw [← he i x, ← he j x, e])
  apply h.not_ge
  simpa using Fintype.card_le_of_injective code inj

abbrev Addr (r : ℕ) := Fin r → Bool
abbrev WordB (d : ℕ) := Fin d → Bool
abbrev TableB (r d : ℕ) := Addr r → WordB d
abbrev Vars (r d : ℕ) (K : Type) :=
  (Fin r × Bool) ⊕ (Fin d ⊕ (Fin (d+1) × K × K))
abbrev Input (r d : ℕ) (K : Type) := Vars r d K → Bool

variable {r d : ℕ} {K : Type} [Field K]
open Polynomial Finset

def cf (w : WordB d) (n : ℕ) : K :=
  if h : n < d then if w ⟨n,h⟩ then 1 else 0 else 0

def pol (w : WordB d) (n : ℕ) : K[X] :=
  ∑ t ∈ range n, C (cf w t) * X^t

def atPt (w : WordB d) (i : K) := (pol w d).eval i

lemma step_eval (w : WordB d) (i : K) (t : Fin d) :
    (pol w (t.val+1)).eval i =
      (pol w t.val).eval i + (if w t then i^t.val else 0) := by
  rw [pol, sum_range_succ, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  cases h : w t <;> simp [cf,t.isLt,h,pol]

lemma pol_inj : Function.Injective (fun w : WordB d => (pol w d : K[X])) := by
  intro w u e
  funext t
  have h := congrArg (fun p : K[X] => p.coeff t.val) e
  simp [pol, finsetSum_coeff, t.isLt, cf] at h
  cases hw : w t <;> cases hu : u t <;> simp_all

lemma deg_le (w : WordB d) : (pol w d : K[X]).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by simpa using (mem_range.mp hi).le)

def exc (w u : WordB d) : Finset K :=
  ((pol w d - pol u d : K[X]).roots).toFinset

lemma exc_card (w u : WordB d) : (exc w u : Finset K).card ≤ d :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans <|
    natDegree_sub_le _ _ |>.trans (max_le (deg_le w) (deg_le u)))

lemma apart {w u : WordB d} {i : K} (hne : w ≠ u) (hx : i ∉ exc w u) :
    atPt w i ≠ atPt u i := by
  intro e
  apply hx
  have hn : (pol w d - pol u d : K[X]) ≠ 0 := sub_ne_zero.mpr (pol_inj.ne hne)
  rw [exc, Multiset.mem_toFinset, mem_roots hn, IsRoot.def, eval_sub]
  exact sub_eq_zero.mpr e

def A (j : Fin r) (b : Bool) : Vars r d K := .inl (j,b)
def B (t : Fin d) : Vars r d K := .inr (.inl t)
def D (t : Fin (d+1)) (i y : K) : Vars r d K := .inr (.inr (t,i,y))

def addr (x : Input r d K) : Addr r := fun j => x (A j true)
def word (x : Input r d K) : WordB d := fun t => x (B t)
def Valid (x : Input r d K) : Prop :=
  (∀ j, x (A j false) = true ↔ ¬ x (A j true) = true) ∧
  (∀ i y, x (D 0 i y) = true ↔ y = 0) ∧
  (∀ (t : Fin d) i y, x (D t.succ i y) = true ↔
    (x (B t) = true ∧ x (D t.castSucc i (y-i^t.val)) = true) ∨
    (¬ x (B t) = true ∧ x (D t.castSucc i y) = true))

lemma Valid.address {x : Input r d K} (h : Valid x) (j : Fin r) (b : Bool) :
    x (A j b) = true ↔ addr x j = b := by
  cases b <;> simp [h.1,addr]

lemma Valid.data {x : Input r d K} (h : Valid x) (i y : K) :
    x (D (Fin.last d) i y) = true ↔ y = atPt (word x) i := by
  suffices ∀ t : Fin (d+1), ∀ z, x (D t i z) = true ↔
      z = (pol (word x) t.val).eval i from this (Fin.last d) y
  intro t
  induction t using Fin.induction with
  | zero => intro z; simpa [pol] using h.2.1 i z
  | succ t ih =>
    intro z
    rw [h.2.2 t, ih, ih, Fin.val_succ, step_eval]
    cases e : x (B t) <;> simp [word,e,sub_eq_iff_eq_add]

def sample (a : Addr r) (w : WordB d) : Input r d K
  | .inl (j,b) => decide (a j = b)
  | .inr (.inl t) => w t
  | .inr (.inr (t,i,y)) => decide (y = (pol w t.val).eval i)

lemma sample_valid (a : Addr r) (w : WordB d) : Valid (sample a w : Input r d K) := by
  refine ⟨fun j => ?_, fun i y => ?_, fun t i y => ?_⟩
  · simp [sample,A]
  · simp [sample,D,pol]
  · simp only [sample,D,B,decide_eq_true_eq,Fin.val_succ,Fin.val_castSucc,step_eval]
    cases e : w t <;> simp [sub_eq_iff_eq_add]

def Test (T : TableB r d) (x : Input r d K) : Prop :=
  ¬ Valid x ∨ word x ≠ T (addr x)

lemma test_inj : Function.Injective (fun T : TableB r d => (Test T : PredB (Vars r d K))) := by
  intro T S h
  funext a
  let x : Input r d K := sample a (T a)
  have hx : Valid x := sample_valid _ _
  have ha : addr x = a := by funext j; simp [x,sample,addr,A]
  have he : Test T x = Test S x := congrFun h x
  have hw : word x = T a := rfl
  simpa [Test,hx,ha,hw] using he

lemma Cost.someS {I : Type} (s : Finset I) {k : I → ℕ} {P : I → PredB V}
    (h : ∀ i, Cost (P i) (k i)) :
    Cost (fun x => ∃ i ∈ s, P i x) (1 + ∑ i ∈ s, k i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Cost.fixed (V := V) False)
  | @insert i s hi ih =>
    rw [sum_insert hi, add_comm (k i), ← add_assoc]
    exact (ih.disj (h i)).congr (fun x => by simp [or_comm])

-- Pay once per field value for the expensive test on the data row.
lemma Cost.grouped {I J : Type} [Fintype I] [Fintype J] (f : I → J)
    {P : J → PredB V} {Q : I → PredB V} {m n : ℕ}
    (hp : ∀ j, Cost (P j) m) (hq : ∀ i, Cost (Q i) n) :
    Cost (fun x => ∃ i, P (f i) x ∧ Q i x)
      (1 + (Fintype.card J * (m+1) + Fintype.card I * n)) := by
  let s (j : J) := univ.filter (fun i => f i = j)
  have hs : (∑ j, (s j).card) = Fintype.card I :=
    (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
      (fun _ _ => mem_univ _)).symm
  have aux := Cost.someS (V := V) (univ : Finset J)
    (P := fun j x => P j x ∧ ∃ i ∈ s j, Q i x)
    (k := fun j => m + (1 + ∑ _i ∈ s j, n))
    (fun j => (hp j).conj (Cost.someS (s j) (P := Q) (k := fun _ => n) hq))
  simp only [← add_assoc, sum_add_distrib, sum_const, smul_eq_mul, card_univ,
    ← sum_mul, hs] at aux
  simp only [mul_add, ← add_assoc]
  apply aux.congr
  intro x
  constructor
  · rintro ⟨j,_,hj,i,hi,hi'⟩
    exact ⟨i, (mem_filter.mp hi).2.symm ▸ hj, hi'⟩
  · rintro ⟨i,hp',hq'⟩
    exact ⟨f i,mem_univ _,hp',i,mem_filter.mpr ⟨mem_univ _,rfl⟩,hq'⟩

variable [Fintype K]

def vSize (r d p : ℕ) :=
  (1+r*4) + ((1+p*(1+p*4)) + (1+d*(1+p*(1+p*10))))

lemma valid_cost : Cost (Valid : PredB (Vars r d K)) (vSize r d (Fintype.card K)) := by
  unfold Valid vSize
  conv => rhs; rw [← Fintype.card_fin r, ← Fintype.card_fin d]
  refine Cost.conj ?_ (Cost.conj ?_ ?_)
  · refine Cost.allC fun j => ?_
    exact (Cost.lit _).iffC (Cost.lit _).neg
  · refine Cost.allC fun i => Cost.allC fun y => ?_
    exact (Cost.lit _).iffC (Cost.fixed _)
  · refine Cost.allC fun t => Cost.allC fun i => Cost.allC fun y => ?_
    exact (Cost.lit _).iffC (((Cost.lit _).conj (Cost.lit _)).disj
      ((Cost.lit _).neg.conj (Cost.lit _)))

def Hit (T : TableB r d) (i : K) (x : Input r d K) : Prop :=
  ¬ Valid x ∨ ∃ a : Addr r, (∀ j, x (A j (a j)) = true) ∧
    ¬ x (D (Fin.last d) i (atPt (T a) i)) = true

omit [Fintype K] in
lemma match_addr {x : Input r d K} (h : Valid x) (a : Addr r) :
    (∀ j, x (A j (a j)) = true) ↔ addr x = a := by
  simp only [h.address, funext_iff]

omit [Fintype K] in
lemma hit_imp {T : TableB r d} {i : K} {x : Input r d K} (h : Hit T i x) :
    Test T x := by
  by_cases v : Valid x
  · obtain ⟨a,ha,hne⟩ := h.resolve_left (not_not.mpr v)
    right
    intro he
    apply hne
    rw [v.data, he, (match_addr v a).mp ha]
  · exact Or.inl v

def avoid (T : TableB r d) (x : Input r d K) : Finset K := exc (word x) (T (addr x))

omit [Fintype K] in
lemma get_hit {T : TableB r d} {i : K} {x : Input r d K}
    (h : Test T x) (hi : i ∉ avoid T x) : Hit T i x := by
  by_cases v : Valid x
  · refine Or.inr ⟨addr x,(match_addr v _).mpr rfl,?_⟩
    rw [v.data]
    exact (apart (h.resolve_left (not_not.mpr v)) hi).symm
  · exact Or.inl v

def hSize (r d p : ℕ) := vSize r d p + (1+2^r*((1+r*1)+1))

lemma hit_cost (T : TableB r d) (i : K) :
    Cost (Hit T i) (hSize r d (Fintype.card K)) := by
  unfold Hit hSize
  refine Cost.disj valid_cost.neg ?_
  suffices Cost (fun x : Input r d K => ∃ a : Addr r, (∀ j, x (A j (a j)) = true) ∧
      ¬ x (D (Fin.last d) i (atPt (T a) i)) = true)
      (1+Fintype.card (Addr r)*((1+Fintype.card (Fin r)*1)+1)) by
    simpa [Addr] using this
  exact Cost.exC fun a => (Cost.allC fun j => Cost.lit _).conj (Cost.lit _).neg

def fSize (r d p : ℕ) := 1+p*hSize r d p

lemma test_cost (T : TableB r d) (h : d < Fintype.card K) :
    Cost (Test T : PredB (Vars r d K)) (fSize r d (Fintype.card K)) := by
  apply (Cost.exC (R := Hit T) (hit_cost T)).congr
  intro x
  refine ⟨fun ⟨_,e⟩ => hit_imp e, fun e => ?_⟩
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show (avoid T x).card < (univ : Finset K).card from
      (exc_card _ _).trans_lt (by simpa))
  exact ⟨i,get_hit e hi⟩

def bit (P : PredB V) (x : V → Bool) : Bool := decide (P x)
@[simp] lemma bit_iff (P : PredB V) (x : V → Bool) : bit P x = true ↔ P x := by
  simp [bit]

abbrev MatrixB (V : Type) := V × V → Bool
def rowB (X : MatrixB V) (v : V) : V → Bool := fun j => X (v,j)
def outer (P : PredB V) (X : MatrixB V) : V → Bool := fun v => bit P (rowB X v)

def joint (T : TableB r d) (i : K) (X : MatrixB (Vars r d K)) : Prop :=
  ∃ a : Addr r, (¬ Test T (rowB X (D (Fin.last d) i (atPt (T a) i)))) ∧
    ∀ j, Hit T i (rowB X (A j (a j)))

set_option maxHeartbeats 1500000 in
lemma combine (T : TableB r d) (hp : d + r*d < Fintype.card K)
    (X : MatrixB (Vars r d K)) :
    (¬ Valid (outer (Test T) X) ∨ ∃ i, joint T i X) ↔ Test T (outer (Test T) X) := by
  let x := outer (Test T) X
  by_cases v : Valid x
  · change (¬ Valid x ∨ _) ↔ Test T x
    simp only [Test, v, not_true_eq_false, false_or]
    constructor
    · rintro ⟨i,a,hdata,haddr⟩ he
      have ha : addr x = a := (match_addr v _).mp fun j =>
        (bit_iff _ _).mpr (hit_imp (haddr j))
      apply hdata
      apply (bit_iff _ _).mp
      change x (D (Fin.last d) i (atPt (T a) i)) = true
      rw [v.data, he, ha]
    · intro he
      let a := addr x
      let z (j : Fin r) := rowB X (A j (a j))
      let s := univ.biUnion (fun j => avoid T (z j))
      have hs : s.card ≤ r*d := by
        simpa using card_biUnion_le_card_mul univ (fun j => avoid T (z j)) d
          (fun _ _ => exc_card _ _)
      have small : (avoid T x ∪ s).card < (univ : Finset K).card :=
        (card_union_le _ _).trans_lt ((Nat.add_le_add (exc_card _ _) hs).trans_lt hp)
      obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card small
      rw [mem_union, not_or] at hi
      refine ⟨i,a,?_,fun j => ?_⟩
      · intro ht
        have eq : x (D (Fin.last d) i (atPt (T a) i)) = true := (bit_iff _ _).mpr ht
        exact (apart he hi.1) ((v.data _ _).mp eq).symm
      · have ht : Test T (z j) := (bit_iff _ _).mp ((match_addr v a).mpr rfl j)
        exact get_hit ht (fun hj => hi.2 (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩))
  · exact iff_of_true (Or.inl v) (Or.inl v)

def total (r d p : ℕ) :=
  vSize r d p * fSize r d p +
    (1+p*(1+(p*(fSize r d p+1)+2^r*(1+r*hSize r d p))))

set_option maxHeartbeats 1500000 in
lemma upper (T : TableB r d) (hp : d + r*d < Fintype.card K) :
    Cost (fun X : MatrixB (Vars r d K) => Test T (outer (Test T) X))
      (total r d (Fintype.card K)) := by
  have hc := test_cost T (show d < Fintype.card K by omega)
  have row (v : Vars r d K) :
      Cost (fun X : MatrixB (Vars r d K) => Test T (rowB X v)) (fSize r d (Fintype.card K)) :=
    hc.reindex (fun j => (v,j))
  have val : Cost (fun X : MatrixB (Vars r d K) => Valid (outer (Test T) X))
      (vSize r d (Fintype.card K)*fSize r d (Fintype.card K)) :=
    valid_cost.sub (f := fun v X => bit (Test T) (rowB X v)) (by unfold fSize; omega)
      (fun v => (row v).congr fun _ => (bit_iff _ _).symm)
  have cheap (i : K) : Cost (joint T i)
      (1+(Fintype.card K*(fSize r d (Fintype.card K)+1)+
        2^r*(1+r*hSize r d (Fintype.card K)))) := by
    have h := Cost.grouped (V := Vars r d K × Vars r d K)
      (fun a : Addr r => atPt (T a) i)
      (P := fun b X => ¬ Test T (rowB X (D (Fin.last d) i b)))
      (Q := fun a X => ∀ j, Hit T i (rowB X (A j (a j))))
      (m := fSize r d (Fintype.card K)) (n := 1+Fintype.card (Fin r)*hSize r d (Fintype.card K))
      (fun b => (row _).neg)
      (fun a => Cost.allC fun j => (hit_cost T i).reindex (fun k => (A j (a j),k)))
    simp only [Addr,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
    exact h
  exact (val.neg.disj (Cost.exC cheap)).congr (combine T hp)

-- Transfer the purported inequality from Fin to arbitrary finite sets.
lemma transfer [Fintype V] {P : PredB V} {k t : ℕ} (hk : 1 ≤ k)
    (hardP : ¬ Cost P k)
    (cheap : Cost (fun X : MatrixB V => P (outer P X)) t)
    {α : ℝ} (ha : 0 < α)
    (bound : ∀ (m n : ℕ) (g : (Fin m → Bool) → Bool) (f : (Fin n → Bool) → Bool),
      Nonconstant g → Nonconstant f → ∀ H : Formula (Fin m × Fin n),
      (∀ x, H.eval x = compose g f x) →
      ∃ (G : Formula (Fin m)) (F : Formula (Fin n)), (∀ x, G.eval x = g x) ∧
        (∀ x, F.eval x = f x) ∧ α * G.leaves * F.leaves ≤ H.leaves) :
    α * k * k ≤ t := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let f (x : Fin n → Bool) := bit P (x ∘ e)
  have large (a : Formula (Fin n)) (he : ∀ x, a.eval x = f x) : k < a.leaves := by
    by_contra! small
    have hc : Cost (fun x => f x = true) k := ⟨a,small,fun x => by rw [he]⟩
    apply hardP
    apply (hc.reindex e.symm).congr
    intro x
    simp [f,Function.comp_def]
  have nc : Nonconstant f := by
    by_contra h
    unfold Nonconstant at h
    push Not at h
    exact (large (.const (f (fun _ => false))) (fun x => h _ x)).not_ge hk
  obtain ⟨a,hs,he⟩ := cheap.reindex (fun ij => (e ij.1,e ij.2))
  have ea (x) : a.eval x = compose f f x :=
    Bool.eq_iff_iff.mpr ((he x).trans (bit_iff _ _).symm)
  obtain ⟨G,F,hg,hf,b⟩ := bound n n f f nc nc a ea
  have hG : (k : ℝ) ≤ G.leaves := by exact_mod_cast (large G hg).le
  have hF : (k : ℝ) ≤ F.leaves := by exact_mod_cast (large F hf).le
  exact le_trans (by gcongr : α * k * k ≤ α * G.leaves * F.leaves)
    (b.trans (by exact_mod_cast hs))

-- Quantitative estimates. N is the number of addresses.
set_option maxHeartbeats 1500000 in
lemma sizes {r p : ℕ} (hr : 3 ≤ r) (hp : p ≤ 4*r^10)
    (big : 1000*r^30 ≤ 2^r) :
    2 + ((r*2+(r^9+(r^9+1)*(p*p)))*2+2) ≤ 2^r ∧
    total r (r^9) p ≤ 100*r^12*(2^r)^2 := by
  have r1 : 1 ≤ r := by omega
  have mono (j k : ℕ) (h : j ≤ k) : r^j ≤ r^k :=
    pow_le_pow_right₀ r1 h
  have r10 : r ≤ 4*r^10 := by have := mono 1 10 (by decide); simp only [pow_one] at this; omega
  have d10 : r^9 ≤ 4*r^10 := by have := mono 9 10 (by decide); omega
  have a := mono 10 30 (by decide)
  have b := mono 20 30 (by decide)
  have c : 1 ≤ r^30 := one_le_pow₀ r1
  constructor
  · calc
      _ ≤ 2 + ((4*r^10*2+(4*r^10+(4*r^10+1)*(4*r^10*(4*r^10))))*2+2) := by gcongr
      _ ≤ 1000*r^30 := by linarith only [a,b,c]
      _ ≤ _ := big
  have hv : vSize r (r^9) p ≤ 2^r := by
    calc
      _ ≤ vSize (4*r^10) (4*r^10) (4*r^10) := by unfold vSize; gcongr
      _ ≤ 1000*r^30 := by unfold vSize; linarith only [a,b,c]
      _ ≤ _ := big
  let N := 2^r
  have n1 : 1 ≤ N := Nat.succ_le_of_lt (by dsimp [N]; positivity)
  have n2 : 1 ≤ N^2 := one_le_pow₀ n1
  have nr (j : ℕ) : N ≤ r^j*N := Nat.le_mul_of_pos_left N (by positivity)
  have nr2 (j : ℕ) : N^2 ≤ r^j*N^2 := Nat.le_mul_of_pos_left _ (by positivity)
  have hh : hSize r (r^9) p ≤ 5*r*N := by
    change vSize r (r^9) p + (1+N*((1+r*1)+1)) ≤ _
    change vSize r (r^9) p ≤ N at hv
    linarith only [hv,n1,nr 1]
  have hf : fSize r (r^9) p ≤ 21*r^11*N := by
    calc
      _ ≤ 1+4*r^10*(5*r*N) := by unfold fSize; gcongr
      _ ≤ _ := by linarith only [n1,nr 11]
  have hpf : p*(fSize r (r^9) p+1) ≤ N^2 := by
    have aux : 1000*r^30*N ≤ N*N := Nat.mul_le_mul_right N big
    have e : 1 ≤ r^11*N := n1.trans (nr 11)
    calc
      _ ≤ 4*r^10*(21*r^11*N + r^11*N) := by gcongr
      _ ≤ _ := by linarith only [aux,Nat.mul_le_mul_right N (mono 21 30 (by decide)),
        Nat.zero_le (r^30*N)]
  have mid : 1+(p*(fSize r (r^9) p+1)+N*(1+r*hSize r (r^9) p)) ≤ 8*r^2*N^2 := by
    calc
      _ ≤ 1+(N^2+N*(1+r*(5*r*N))) := by gcongr
      _ ≤ _ := by linarith only [n2,nr2 2,Nat.le_self_pow (by decide : 2 ≠ 0) N]
  change vSize r (r^9) p ≤ N at hv
  unfold total
  calc
    _ ≤ N*(21*r^11*N)+(1+4*r^10*(8*r^2*N^2)) := by gcongr
    _ ≤ _ := by
      change _ ≤ 100*r^12*N^2
      linarith only [n2,nr2 12,Nat.mul_le_mul_right (N^2) (mono 11 12 (by decide))]

lemma choose_table (K : Type) [Field K] [Fintype K] (hr : 3 ≤ r)
    (h : 2 + ((r*2+(r^9+(r^9+1)*(Fintype.card K*Fintype.card K)))*2+2) ≤ 2^r) :
    ∃ T : TableB r (r^9), ¬ Cost (Test T : PredB (Vars r (r^9) K)) (r^7*2^r) := by
  apply hard _ test_inj
  have tok : Fintype.card (Tok (Vars r (r^9) K)) ≤ 2^r := by
    simpa [Tok,Vars] using h
  apply lt_of_le_of_lt (Nat.pow_le_pow_left tok _)
  simp only [TableB,Addr,WordB,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    ← pow_mul]
  apply pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
  have h1 : 2*r^8 < r*r^8 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  linarith only [Nat.mul_lt_mul_of_pos_right h1 (show 0 < 2^r by positivity)]

open Filter Topology

lemma parameters (α : ℝ) (ha : 0 < α) :
    ∃ r : ℕ, 3 ≤ r ∧ 1000*r^30 ≤ 2^r ∧ 100 < α*(r:ℝ)^2 := by
  obtain ⟨l,hl⟩ := exists_nat_gt (100/α)
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt 30
    (show (1:ℝ) < 2 by norm_num)).eventually (gt_mem_nhds (show (0:ℝ) < 1/1000 by norm_num))
  obtain ⟨r,hr,hlr,h⟩ := ((eventually_ge_atTop 3).and ((eventually_ge_atTop l).and ev)).exists
  refine ⟨r,hr,?_,?_⟩
  · have he : (r:ℝ)^30 < 1/1000 * 2^r := (div_lt_iff₀ (by positivity)).mp h
    exact_mod_cast (show 1000*(r:ℝ)^30 ≤ 2^r by linarith)
  · rw [mul_comm, ← div_lt_iff₀ ha]
    apply hl.trans_le
    exact_mod_cast hlr.trans (Nat.le_self_pow (by decide : 2 ≠ 0) r)

end KLoss

open KLoss in
theorem OMA.disproof : ¬ (type_of% @OMA.S_krw_constant_loss.main) := by
  rintro ⟨α,ha,bound⟩
  obtain ⟨r,hr,big,hα⟩ := parameters α ha
  obtain ⟨p,hprime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul
    (r^9 + r*r^9) (by positivity)
  let _ : Fact p.Prime := ⟨hprime⟩
  have u : p ≤ 4*r^10 := by
    have h : r^9 ≤ r^10 := pow_le_pow_right₀ (by omega) (by decide)
    linarith
  obtain ⟨tok,sz⟩ := sizes hr u big
  obtain ⟨T,hardT⟩ := choose_table (ZMod p) hr (by rw [ZMod.card]; exact tok)
  have cheap := upper (K := ZMod p) T (by rw [ZMod.card]; exact lo)
  have bot := transfer (Nat.succ_le_of_lt (by positivity)) hardT cheap ha bound
  rw [ZMod.card] at bot
  have le : (total r (r^9) p : ℝ) ≤ 100*(r:ℝ)^12*(2^r)^2 := by exact_mod_cast sz
  push_cast at bot
  have lt := mul_lt_mul_of_pos_right hα (show 0 < (r:ℝ)^12*(2^r)^2 by positivity)
  linarith only [le,bot,lt]

end
