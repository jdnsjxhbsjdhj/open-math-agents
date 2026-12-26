import OMAStatements.S_arxiv_2412_18558

-- Problem: arxiv-2412.18558
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2412_18558
noncomputable section
namespace Ribbon

variable {K : Type} [Field K] [CharP K 2] {V E : Type} (r : V × Fin 3 ≃ E × Bool) {a : E → Bool}

def flag (a : E → Bool) (h : E × Bool) (s : Bool) : Face r a := Quot.mk _ (h,s)

lemma turn (h : E × Bool) :
    flag r a h false = flag r a (next r h) true :=
  Quot.sound (Or.inl rfl)

lemma cross (e : E) (s : Bool) :
    flag r a (e,false) s = flag r a (e,true) (if a e then s else !s) :=
  Quot.sound (Or.inr rfl)

def diff (f : Face r a → K) (e : E) :=
  f (flag r a (e,false) false) + f (flag r a (e,false) true)

lemma both (f : Face r a → K) (h : E × Bool) :
    diff r f h.1 = f (flag r a h false) + f (flag r a h true) := by
  rcases h with ⟨e, _|_⟩ <;> cases he : a e <;> simp [diff, cross, he, add_comm]

lemma next_rot (v : V) (i : Fin 3) :
    next r (r (v,i)) = r (v, i + 1) := by simp [next]

lemma prev_rot (v : V) (i : Fin 3) :
    prev r (r (v,i)) = r (v, i - 1) := by simp [prev]

def Balanced (x : E → K) : Prop := ∀ v : V, ∑ i : Fin 3, x (r (v,i)).1 = 0

lemma balance (f : Face r a → K) : Balanced r (diff r f) := by
  intro v
  simp only [Fin.sum_univ_three, both, turn, next_rot, Fin.reduceAdd]
  grind

lemma constant (hc : IsConnected r) {A : Type} (f : V → A)
    (hf : ∀ e, f (src r (e,false)) = f (src r (e,true))) (u v : V) :
    f u = f v := by
  induction hc u v with
  | refl => rfl
  | tail _ h ih => obtain ⟨e, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;> simp [ih, hf]

lemma kerBound {I J : Type} [Nonempty I] (L : (I → K) →ₗ[K] (J → K))
    (h : ∀ f, L f = 0 → ∀ i j, f i = f j) :
    Module.finrank K (LinearMap.ker L) ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  simpa using (LinearMap.proj i ∘ₗ (LinearMap.ker L).subtype).finrank_le_finrank_of_injective
    fun f g e => Subtype.ext (funext fun j => (h f.1 f.2 j i).trans (e.trans (h g.1 g.2 i j)))

lemma flat (hc : IsConnected r) (f : Face r a → K) (hf : diff r f = 0) :
    ∀ p q, f p = f q := by
  let g (v : V) := f (flag r a (r (v,0)) true)
  have side (h : E × Bool) : f (flag r a h false) = f (flag r a h true) :=
    CharTwo.add_eq_zero.mp ((both r f h).symm.trans (congrFun hf _))
  have loc (h : E × Bool) (s : Bool) : f (flag r a h s) = g (src r h) := by
    obtain ⟨⟨v,i⟩,rfl⟩ := r.surjective h
    simp only [src, Equiv.symm_apply_apply]
    have mv (j : Fin 3) :
        f (flag r a (r (v,j+1)) true) = f (flag r a (r (v,j)) true) := by
      rw [← next_rot, ← turn, side]
    have t : f (flag r a (r (v,i)) true) = g v := by
      fin_cases i
      exacts [rfl, mv 0, (mv 1).trans (mv 0)]
    cases s
    exacts [(side _).trans t, t]
  have edge (e : E) : g (src r (e,false)) = g (src r (e,true)) := by
    rw [← loc (e,false) false, cross, loc]
  rintro ⟨h,s⟩ ⟨k,t⟩
  exact (loc h s).trans ((constant r hc g edge _ _).trans (loc k t).symm)

def delta (a : E → Bool) : (Face r a → K) →ₗ[K] (E → K) where
  toFun := diff r
  map_add' f g := by ext; simp only [diff, Pi.add_apply]; ac_rfl
  map_smul' c f := by ext; simp [diff, mul_add]

instance [Finite E] (a : E → Bool) : Finite (Face r a) := Quot.finite _

instance [Nonempty V] (a : E → Bool) : Nonempty (Face r a) :=
  ⟨flag r a (r (Classical.arbitrary V,0)) false⟩

section Incidence
variable [Fintype V] [Fintype E] [DecidableEq V]
def inc (K : Type) [Field K] : Matrix E V K :=
  Matrix.of fun e v => (if src r (e,false) = v then 1 else 0) +
    (if src r (e,true) = v then 1 else 0)

lemma endpoints (f : V → K) (e : E) : (inc r K).mulVecLin f e =
    f (src r (e,false)) + f (src r (e,true)) := by
  simp [inc, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

lemma stars (x : E → K) (v : V) : (inc r K).transpose.mulVecLin x v =
    ∑ i : Fin 3, x (r (v,i)).1 := by
  let g := fun h : E × Bool => if src r h = v then x h.1 else 0
  calc
    _ = ∑ h, g h := by
      simp [inc, dotProduct, Matrix.vecMul, mul_add, Fintype.sum_prod_type, g, add_comm]
    _ = _ := by
      rw [← r.sum_comp g, Fintype.sum_prod_type, Finset.sum_comm]
      simp [g, src]

-- Euler gives the reverse dimension bound for the inclusion of differences in flows.
lemma integrate [Nonempty V] (hc : IsConnected r) (hp : IsPlanar r)
    (x : E → K) (hx : Balanced r x) :
    ∃ f : Face r (fun _ => false) → K, diff r f = x := by
  classical
  let := Fintype.ofFinite (Face r fun _ => false)
  let D := delta (K := K) r fun _ => false
  have sub : LinearMap.range D ≤ LinearMap.ker (inc r K).transpose.mulVecLin := by
    rintro _ ⟨f,rfl⟩
    exact LinearMap.mem_ker.2 (funext fun v => (stars r _ v).trans (balance r f v))
  have vd := kerBound (inc r K).mulVecLin fun f hf => constant r hc f fun e =>
    CharTwo.add_eq_zero.mp ((endpoints r f e).symm.trans (congrFun hf e))
  have fd := kerBound D (flat r hc)
  have vr := (inc r K).mulVecLin.finrank_range_add_finrank_ker
  have er := (inc r K).transpose.mulVecLin.finrank_range_add_finrank_ker
  have fr := D.finrank_range_add_finrank_ker
  have tr := (inc r K).rank_transpose
  rw [Module.finrank_pi] at vr er fr
  rw [IsPlanar, Nat.card_eq_fintype_card] at hp
  unfold Matrix.rank at tr
  exact (Submodule.eq_of_le_of_finrank_le sub (by omega)).ge
    (LinearMap.mem_ker.2 (funext fun v => (stars r x v).trans (hx v)))

end Incidence

def Flow (K : Type) [Field K] := {x : E → K // Balanced r x ∧ ∀ e, x e ≠ 0}

def toFlow {n : ℕ} (col : Fin n → K) (inj : Function.Injective col)
    (c : FaceColor r a n) : Flow r K :=
  ⟨diff r (col ∘ c.val), balance r _, fun e h =>
    c.2 e (inj (CharTwo.add_eq_zero.mp h))⟩

abbrev Plane := FaceColor r (fun _ => false) 4
abbrev States := Σ a : E → Bool, FaceColor r a 3

def planeMap (b : Fin 4 ≃ K) (p : Face r (fun _ => false)) (c : Plane r) :
    K × Flow r K := (b (c.val p), toFlow r b b.injective c)

lemma planeInj (hc : IsConnected r) (b : Fin 4 ≃ K) (p : Face r (fun _ => false)) :
    Function.Injective (planeMap r b p) := by
  intro c d he
  have h : c.val p = d.val p := b.injective (congrArg Prod.fst he)
  have hfg : delta r _ (b ∘ c.val - b ∘ d.val) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun z => z.2.val) he
  exact Subtype.ext (funext fun q => by simpa [h, sub_eq_zero] using flat r hc _ hfg q p)

lemma planeSurj [Fintype V] [Fintype E] [Nonempty V] (hc : IsConnected r)
    (hp : IsPlanar r) (b : Fin 4 ≃ K) (p : Face r (fun _ => false)) :
    Function.Surjective (planeMap r b p) := by
  classical
  rintro ⟨k,x⟩
  obtain ⟨f,hf⟩ := integrate r hc hp x.val x.2.1
  let g := fun q => f q + (k - f p)
  have dg : diff r g = x.val := by
    rw [← hf]
    funext e
    simp only [diff, g]
    grind
  refine ⟨⟨b.symm ∘ g, fun e h => x.2.2 e (dg ▸ CharTwo.add_eq_zero.2 (b.symm.injective h))⟩,
    Prod.ext ?_ (Subtype.ext ?_)⟩
  · simp [g, planeMap]
  · simpa [planeMap, toFlow, Function.comp_def] using dg

variable [Finite K] (size : Nat.card K = 4)

def three : Fin 3 ≃ { x : K // x ≠ 0 } :=
  (Finite.equivFinOfCardEq (by rw [← Nat.card_congr unitsEquivNeZero, Nat.card_units, size])).symm

include size in
lemma cover (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : a + b = c := by
  let f := (three size).symm
  simpa [f, *] using (by decide : ∀ i j k l : Fin 3,
    i = j ∨ j = k ∨ k = i ∨ l = i ∨ l = j ∨ l = k) (f ⟨a, ha⟩) (f ⟨b, hb⟩) (f ⟨c, hc⟩)
    (f ⟨a + b, mt CharTwo.add_eq_zero.mp hab⟩)

lemma nxnx (h : E × Bool) : next r (next r h) = prev r h := by
  obtain ⟨⟨v,i⟩,rfl⟩ := r.surjective h
  rw [next_rot, next_rot, prev_rot]
  fin_cases i <;> rfl

lemma nxp (h : E × Bool) : next r (prev r h) = h := by
  obtain ⟨⟨v,i⟩,rfl⟩ := r.surjective h
  rw [prev_rot, next_rot, sub_add_cancel]

-- At a corner use the flow on the third edge of the vertex.
def tag (x : Flow r K) (h : E × Bool) (s : Bool) : K :=
  x.val (if s then next r h else prev r h).1

lemma tag_ne (x : Flow r K) (h : E × Bool) (s : Bool) : tag r x h s ≠ 0 :=
  x.2.2 _

lemma tag_sum (x : Flow r K) (h : E × Bool) :
    tag r x h false + tag r x h true = x.val h.1 := by
  obtain ⟨⟨v,i⟩,rfl⟩ := r.surjective h
  have := x.2.1 v
  fin_cases i <;> simp [tag, prev_rot, next_rot, Fin.sum_univ_three] at this ⊢ <;> grind

lemma tag_sep (x : Flow r K) (h : E × Bool) : tag r x h false ≠ tag r x h true :=
  fun e => x.2.2 h.1 ((tag_sum r x h).symm.trans (CharTwo.add_eq_zero.mpr e))

def ink (i : Fin 3) : K := (three size i).val

def stateMap (c : States r) : Flow r K :=
  toFlow r (ink size) (fun _ _ h => (three size).injective (Subtype.ext h)) c.2

lemma recover (c : FaceColor r a 3) (h : E × Bool) (s : Bool) :
    tag r (stateMap r size ⟨a,c⟩) h s = ink size (c.val (flag r a h s)) := by
  let f := ink size ∘ c.val
  have nz (q) : f q ≠ 0 := (three size (c.val q)).2
  have sep (k : E × Bool) : f (flag r a k false) ≠ f (flag r a k true) := fun he =>
    (stateMap r size ⟨a,c⟩).2.2 k.1 ((both r f k).trans (CharTwo.add_eq_zero.2 he))
  have aux (k : E × Bool) : diff r f (next r k).1 = f (flag r a k true) := by
    rw [both]
    exact cover size _ _ _ (nz _) (nz _) (nz _) (sep _) (by simpa [turn] using sep k)
      (by simpa [turn, nxnx, nxp] using sep (prev r k))
  cases s
  · change diff r f (prev r h).1 = f (flag r a h false)
    rw [turn, ← nxnx, aux]
  · exact aux h

def Aligned (x : Flow r K) (a : E → Bool) : Prop :=
  ∀ e s, tag r x (e,false) s = tag r x (e,true) (if a e then s else !s)

lemma aligned_state (c : FaceColor r a 3) :
    Aligned r (stateMap r size ⟨a,c⟩) a := by
  intro e s
  rw [recover, recover, cross]

lemma unique_state (x : Flow r K) {b : E → Bool} (ha : Aligned r x a)
    (hb : Aligned r x b) : a = b := by
  funext e
  have t := (ha e false).symm.trans (hb e false)
  cases h : a e <;> cases k : b e <;> simp [h,k] at t ⊢
  · exact tag_sep r x (e,true) t.symm
  · exact tag_sep r x (e,true) t

lemma stateInj : Function.Injective (stateMap r size) := by
  rintro ⟨a,c⟩ ⟨b,d⟩ he
  obtain rfl := unique_state r _ (aligned_state r size c) (he ▸ aligned_state r size d)
  suffices c = d by rw [this]
  apply Subtype.ext
  funext q
  rcases q with ⟨h,s⟩
  apply (three size).injective
  apply Subtype.ext
  change ink size (c.val (flag r _ h s)) = ink size (d.val (flag r _ h s))
  rw [← recover, ← recover, he]

include size in
lemma matchPairs {u v w z : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (hne : w ≠ z) (he : u + v = w + z) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  have := cover size w z u hw hz hu hne
  by_cases u = w <;> by_cases u = z <;> grind

include size in
lemma choose_state (x : Flow r K) : ∃ a, Aligned r x a := by
  have ex (e : E) : ∃ b : Bool, ∀ s : Bool,
      tag r x (e,false) s = tag r x (e,true) (if b then s else !s) := by
    have t := (tag_sum r x (e,false)).trans (tag_sum r x (e,true)).symm
    rcases matchPairs size (tag_ne r x _ _) (tag_ne r x _ _) (tag_ne r x _ _)
        (tag_ne r x _ _) (tag_sep r x _) t with ⟨h,k⟩|⟨h,k⟩
    · exact ⟨true, fun s => by cases s <;> assumption⟩
    · exact ⟨false, fun s => by cases s <;> assumption⟩
  choose a ha using ex
  exact ⟨a,ha⟩

lemma respects (x : Flow r K) (ha : Aligned r x a) (p q)
    (h : faceRel r a p q) : tag r x p.1 p.2 = tag r x q.1 q.2 := by
  rcases h with rfl|rfl
  · rcases p with ⟨k,_|_⟩
    · simp [corner, tag, nxnx]
    · simp [corner, tag, ← nxnx r (prev r k), nxp]
  · rcases p with ⟨⟨e,_|_⟩,s⟩
    · exact ha e s
    · have t := ha e (if a e then s else !s)
      cases h : a e <;> simp [edgeStep,h] at t ⊢ <;> exact t.symm

lemma stateSurj : Function.Surjective (stateMap r size) := by
  intro x
  obtain ⟨a,ha⟩ := choose_state r size x
  let u : Face r a → K :=
    Quot.lift (fun p => tag r x p.1 p.2) (respects r x ha)
  have un (q : Face r a) : u q ≠ 0 := Quot.inductionOn q fun p => tag_ne r x p.1 p.2
  let f (q : Face r a) := (three size).symm ⟨u q, un q⟩
  let c : FaceColor r a 3 :=
    ⟨f, fun e h => tag_sep r x (e,false) (congrArg Subtype.val ((three size).symm.injective h))⟩
  exact ⟨⟨a,c⟩, Subtype.ext (funext fun e => by
    simp [stateMap, toFlow, diff, c, ink, f]; exact tag_sum r x (e,false))⟩

lemma fiberCard {A B C : Type} (e : A ≃ B × C) (c : C) :
    Nat.card {x : A // (e x).2 = c} = Nat.card B := by
  apply Nat.card_congr
  exact {
    toFun := fun x => (e x).1
    invFun := fun b => ⟨e.symm (b,c), by simp⟩
    left_inv := fun x => Subtype.ext (e.injective (by
      rw [e.apply_symm_apply]
      exact Prod.ext rfl x.2.symm))
    right_inv := fun b => by simp }

-- Both sides record the same flow, with one free base face color on the plane.
include size in
lemma correspondence [Fintype V] [Fintype E] [Nonempty V]
    (hc : IsConnected r) (hp : IsPlanar r) :
    Nonempty (Plane r ≃ K × States r) :=
  ⟨(Equiv.ofBijective _ ⟨planeInj r hc (Finite.equivFinOfCardEq size).symm (Classical.arbitrary _),
    planeSurj r hc hp _ _⟩).trans
    ((Equiv.refl _).prodCongr (Equiv.ofBijective _ ⟨stateInj r size, stateSurj r size⟩).symm)⟩

end Ribbon

open Ribbon

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_18558.main := by
  intro V E _ _ _ _ r hc hp
  have h : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨e⟩ := correspondence r h hc hp
  have (a : E → Bool) : Finite (FaceColor r a 3) := Subtype.finite
  constructor
  · rw [Nat.card_congr e, Nat.card_prod, h, Nat.card_sigma]
  · exact ⟨fun x => (e x).2, fun p => (fiberCard e p).trans h⟩
