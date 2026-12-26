import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1_H2_R1

/-! A switching count for sparse triples. Forcing the three coordinates of a grid point
can spoil avoidance only along its row, column, or diagonal. Each such obstruction
requires two other sampled coordinates. Counting their fibers inside the avoidance
family gives exponential decay without invoking a probabilistic inequality. -/
open Finset Filter
open scoped Classical
namespace SparseCover

abbrev D (i : ℕ) := Nat.sqrt (Nat.sqrt (Nat.sqrt ((i+1)^5))) + 1
abbrev W (N : ℕ) := (i : Fin (N+1)) → Fin (D i.val)
variable {N : ℕ}
def Z (i : Fin (N+1)) (w : W N) := w i = 0
def down (S : Finset (W N)) (i : Fin (N+1)) := ∀ w ∈ S, Z i w → ∀ (v : Fin (D i.val)),
  Function.update w i v ∈ S

lemma slice {S : Finset (W N)} (i : Fin (N+1)) (h : down S i) :
    (S.filter (Z i)).card * D i.val ≤ S.card := by
  let f (p : W N × Fin (D i.val)) := Function.update p.1 i p.2
  rw [← Fintype.card_fin (D i.val), ← card_univ, ← card_product]
  apply card_le_card_of_injOn f
  · intro p hp
    exact h _ (mem_filter.mp (mem_product.mp hp).1).1 (mem_filter.mp (mem_product.mp hp).1).2 _
  intro p hp q hq he
  have a := (mem_filter.mp (mem_product.mp hp).1).2
  have b := (mem_filter.mp (mem_product.mp hq).1).2
  apply Prod.ext
  · funext j
    by_cases hj : j = i
    · subst j
      exact Eq.trans a (Eq.symm b)
    simpa [f,hj] using congrFun he j
  simpa [f] using congrFun he i

lemma pair {S : Finset (W N)} (h : ∀ i, down S i) (i j : Fin (N+1)) (ne : i ≠ j) :
    ((S.filter (Z i)).filter (Z j)).card * (D j.val * D i.val) ≤ S.card := by
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (slice j ?_)).trans (slice i (h i))
  intro w hw hz v
  obtain ⟨ha,hb⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨h j _ ha hz v, by simpa [Z,ne] using hb⟩

def force (i : Fin (N+1)) (w : W N) : W N := Function.update w i 0

lemma changeOne (S : Finset (W N)) (i : Fin (N+1)) :
    S.card ≤ (S.image (force i)).card * D i.val := by
  rw [← Fintype.card_fin (D i.val), ← card_univ, ← card_product]
  apply card_le_card_of_injOn (fun w : W N => (force i w,w i))
  · exact fun w hw => mem_product.mpr ⟨mem_image_of_mem _ hw,mem_univ _⟩
  intro w _ u _ he
  funext j
  by_cases hj : j = i
  · subst j
    exact congrArg Prod.snd he
  simpa [force,hj] using congrFun (congrArg Prod.fst he) j

lemma unionBound {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (a b : ℕ) (h : ∀ i ∈ s, (f i).card * a ≤ b) :
    (s.biUnion f).card * a ≤ s.card * b := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  simpa using sum_le_card_nsmul s (fun i => (f i).card * a) b h

def root (n : ℕ) := n.sqrt.sqrt.sqrt
lemma root_lt (n a : ℕ) : root n < a ↔ n < a^8 := by
  simp only [root, Nat.sqrt_lt]
  ring_nf

lemma bounds (k n i : ℕ) (hk : 0 < k) (hn : n < 12*(k+1)^8)
    (hi : k^8 ≤ i) (hu : i ≤ n) : k^5 ≤ D i ∧ D i ≤ (4*k)^5 := by
  change k^5 ≤ root ((i+1)^5) + 1 ∧ root ((i+1)^5) + 1 ≤ _
  constructor
  · have : ¬ root ((i+1)^5) < k^5 := by
      rw [root_lt, not_lt, ← pow_mul, Nat.mul_comm 5 8, pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    omega
  rw [Nat.add_one_le_iff, root_lt, ← pow_mul, Nat.mul_comm 5 8, pow_mul]
  apply Nat.pow_lt_pow_left _ (by decide)
  calc
    _ ≤ 12*(k+1)^8 := by omega
    _ ≤ 12*(2*k)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ < (4*k)^8 := by rw [mul_pow, mul_pow]; nlinarith [show 0 < k^8 by positivity]

variable {m : ℕ}
abbrev E (m : ℕ) := Fin m × Fin m
abbrev Coord (m N : ℕ) := E m → Fin (N+1)
def hit (x y z : Coord m N) (e : E m) (w : W N) :=
  Z (x e) w ∧ Z (y e) w ∧ Z (z e) w
noncomputable def avoid (x y z : Coord m N) (s : Finset (E m)) :=
  univ.filter fun w => ∀ e ∈ s, ¬ hit x y z e w

lemma downward (x y z : Coord m N) (s : Finset (E m)) (i : Fin (N+1)) :
    down (avoid x y z s) i := by
  intro w hw hi v
  have aux (j : Fin (N+1)) (hj : Z j (Function.update w i v)) : Z j w := by
    by_cases he : j = i
    · exact he.symm ▸ hi
    simpa [Z,he] using hj
  exact mem_filter.mpr ⟨mem_univ _, fun e he h =>
    (mem_filter.mp hw).2 e he ⟨aux _ h.1,aux _ h.2.1,aux _ h.2.2⟩⟩

noncomputable def exc (S : Finset (W N)) (s : Finset (E m)) (x y z : Coord m N) (e : E m) :=
  (s.filter fun t => x t = x e).biUnion fun t => (S.filter (Z (y t))).filter (Z (z t))

lemma excBound (S : Finset (W N)) (s : Finset (E m)) (x y z : Coord m N) (e : E m)
    (h : ∀ i, down S i) (c : E m → Fin m)
    (hc : ∀ a b, x a = x b → c a = c b → a = b)
    (ne : ∀ a, y a ≠ z a) (l : ℕ) (hy : ∀ a, l ≤ D (y a).val)
    (hz : ∀ a, l ≤ D (z a).val) :
    (exc S s x y z e).card * (l*l) ≤ m * S.card := by
  unfold exc
  apply (unionBound _ _ _ S.card ?_).trans
  · apply Nat.mul_le_mul_right
    conv_rhs => rw [← Fintype.card_fin m, ← card_univ]
    apply card_le_card_of_injOn c (fun _ _ => mem_univ _)
    exact fun a ha b hb => hc a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  intro a _
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hz a) (hy a))).trans (pair h _ _ (ne a))

structure Grid (x y z : Coord m N) (l u : ℕ) : Prop where
  xy : ∀ a b, x a ≠ y b
  xz : ∀ a b, x a ≠ z b
  yz : ∀ a b, y a ≠ z b
  ix : ∀ a b, x a = x b → a.2 = b.2 → a = b
  iy : ∀ a b, y a = y b → a.1 = b.1 → a = b
  iz : ∀ a b, z a = z b → a.1 = b.1 → a = b
  lin : ∀ a b, a ≠ b → (x a = x b → y a ≠ y b ∧ z a ≠ z b) ∧
    (y a = y b → z a ≠ z b)
  bx : ∀ a, l ≤ D (x a).val ∧ D (x a).val ≤ u
  byy : ∀ a, l ≤ D (y a).val ∧ D (y a).val ≤ u
  bz : ∀ a, l ≤ D (z a).val ∧ D (z a).val ≤ u

lemma forceZ (i j : Fin (N+1)) (w : W N) :
    Z i (force j w) ↔ i = j ∨ Z i w := by
  by_cases h : i = j
  · subst i; simp [Z,force]
  simp [Z,force,h]

lemma memExc {S : Finset (W N)} {s : Finset (E m)} {x y z : Coord m N}
    {e a : E m} {w : W N} (hw : w ∈ S) (ha : a ∈ s)
    (hx : x a = x e) (hy : Z (y a) w) (hz : Z (z a) w) : w ∈ exc S s x y z e :=
  mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,hx⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨hw,hy⟩,hz⟩⟩

variable {x y z : Coord m N} {l u : ℕ}

set_option maxHeartbeats 800000 in
lemma stepBound (g : Grid x y z l u) (hl : 6*m ≤ l*l) (hp : 0 < l)
    (s : Finset (E m)) (e : E m) (he : e ∉ s) :
    (avoid x y z (insert e s)).card + 0 ≤ (avoid x y z s).card ∧
    (avoid x y z s).card ≤ ((avoid x y z s).card - (avoid x y z (insert e s)).card) *
      (2*u^3) := by
  let S := avoid x y z s
  let A := exc S s x y z e
  let B := exc S s y x z e
  let C := exc S s z x y e
  let T := S \ (A ∪ B ∪ C)
  have hA := excBound S s x y z e (downward x y z s) Prod.snd g.ix (fun a => g.yz a a)
    l (fun a => (g.byy a).1) (fun a => (g.bz a).1)
  have hB := excBound S s y x z e (downward x y z s) Prod.fst g.iy (fun a => g.xz a a)
    l (fun a => (g.bx a).1) (fun a => (g.bz a).1)
  have hC := excBound S s z x y e (downward x y z s) Prod.fst g.iz (fun a => g.xy a a)
    l (fun a => (g.bx a).1) (fun a => (g.byy a).1)
  have ht : S.card ≤ 2*T.card := by
    have h := Nat.mul_le_mul_right S.card hl
    have r : 2*(A.card+B.card+C.card)*(l*l) ≤ S.card*(l*l) := by
      unfold A B C
      linarith
    have r' := Nat.le_of_mul_le_mul_right r (by positivity)
    have p : S.card - (A ∪ B ∪ C).card ≤ T.card := le_card_sdiff _ _
    have hab := card_union_le A B
    have := card_union_le (A ∪ B) C
    omega
  let U := T.image (force (x e))
  let V := U.image (force (y e))
  let R := V.image (force (z e))
  have sub : R ⊆ S.filter (hit x y z e) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht'
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩, by simp [hit,forceZ]⟩
    intro a ha h
    have lin := g.lin a e (by rintro rfl; contradiction)
    simp only [hit, forceZ, g.xy, g.xz, g.yz, (g.xy e a).symm, (g.xz e a).symm,
      (g.yz e a).symm, false_or] at h
    have old := (mem_filter.mp hs).2 a ha
    simp only [mem_union,A,B,C] at hn
    apply hn
    by_cases p : x a = x e
    · exact Or.inl (Or.inl (memExc hs ha p (h.2.1.resolve_left (lin.1 p).1)
        (h.2.2.resolve_left (lin.1 p).2)))
    have hx := h.1.resolve_left p
    by_cases q : y a = y e
    · exact Or.inl (Or.inr (memExc hs ha q hx (h.2.2.resolve_left (lin.2 q))))
    have hy := h.2.1.resolve_left q
    exact Or.inr (memExc hs ha (h.2.2.resolve_right (fun hz => old ⟨hx,hy,hz⟩)) hx hy)
  have eq : avoid x y z (insert e s) = S.filter (fun w => ¬ hit x y z e w) := by
    ext w
    simp [avoid,S,and_comm]
  rw [eq]
  have part := card_filter_add_card_filter_not (s := S) (hit x y z e)
  refine ⟨by change _ ≤ S.card; omega, ?_⟩
  have rr : R.card ≤ S.card - (S.filter fun w => ¬ hit x y z e w).card := by
    have := card_le_card sub
    omega
  calc
    _ ≤ 2*T.card := ht
    _ ≤ 2*(U.card*u) := Nat.mul_le_mul_left _ ((changeOne _ _).trans
      (Nat.mul_le_mul_left _ (g.bx e).2))
    _ ≤ 2*(V.card*u*u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((changeOne _ _).trans
      (Nat.mul_le_mul_left _ (g.byy e).2)))
    _ ≤ 2*(R.card*u*u*u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((changeOne _ _).trans (Nat.mul_le_mul_left _ (g.bz e).2))))
    _ = R.card * (2*u^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ rr

lemma decay (g : Grid x y z l u) (hl : 6*m ≤ l*l) (hp : 0 < l) (hu : 0 < u)
    (s : Finset (E m)) :
    ((avoid x y z s).card : ℝ) ≤ Fintype.card (W N) *
      Real.exp (-(s.card : ℝ) / (2*u^3)) := by
  induction s using Finset.induction_on with
  | empty => simp [avoid]
  | @insert e s he ih =>
    obtain ⟨h1,h2⟩ := stepBound g hl hp s e he
    have ha : ((avoid x y z s).card : ℝ) ≤
        ((avoid x y z s).card - ((avoid x y z (insert e s)).card : ℝ)) * (2*u^3) := by
      rw [Nat.add_zero] at h1
      have h := (Nat.cast_le (α := ℝ)).mpr h2
      push_cast [Nat.cast_sub h1] at h
      exact h
    rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, neg_add, add_div,
      Real.exp_add, ← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    have hd : (0:ℝ) < 2*u^3 := by positivity
    field_simp
    linarith

def scale := 2*4^15
def cutoff := 6 + 4*3073^2*scale^17*Nat.factorial 17

lemma analytic (n k : ℕ) (hk : cutoff ≤ k) (hn : n < 12*(k+1)^8) :
    Real.exp (-((k:ℝ)^8 * k^8) / (2*((4*k)^5)^3)) ≤
      (1/(n+1) - 1/(n+2))/4 := by
  have kp : 0 < k := lt_of_lt_of_le (by unfold cutoff; omega) hk
  have hn' : n+2 ≤ 3073*k^8 := by
    have h := Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 8
    rw [mul_pow] at h
    have : 0 < k^8 := by positivity
    omega
  have b : (n:ℝ)+2 ≤ 3073*k^8 := by exact_mod_cast hn'
  have a : (4:ℝ)*3073^2*scale^17*(Nat.factorial 17 : ℝ) ≤ k := by
    exact_mod_cast (show 4*3073^2*scale^17*Nat.factorial 17 ≤ k from
      (Nat.le_add_left _ 6).trans hk)
  have sp : 0 < scale := by unfold scale; positivity
  have eq : -((k:ℝ)^8 * k^8) / (2*((4*k)^5)^3) = -(k/ (scale:ℝ)) := by
    unfold scale
    push_cast
    field_simp
    ring
  rw [eq, Real.exp_neg]
  have h : 4*((n:ℝ)+1)*(n+2) ≤ Real.exp (k/(scale:ℝ)) := by
    apply le_trans _ (Real.pow_div_factorial_le_exp _ (by positivity) 17)
    calc
      _ ≤ 4*(3073*(k:ℝ)^8)*(3073*k^8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+1 ≤ 3073*k^8)
          (by norm_num)) b (by positivity) (by positivity)
      _ ≤ _ := by
        rw [div_pow]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right a (show 0 ≤ (k:ℝ)^16 by positivity)]
  calc
    _ ≤ (4*((n:ℝ)+1)*(n+2))⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h
    _ = _ := by field_simp; ring

def sample (w : W N) : Set ℕ := {i | ∃ h : i < N+1, w ⟨i,h⟩ = 0}
def rep (C : Set ℕ) (n : ℕ) := ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, x+y+z=n
noncomputable def bad (N n : ℕ) :=
  univ.filter (fun w : W N => 12*cutoff^8 ≤ n ∧ ¬ rep (sample w) n)

set_option maxHeartbeats 1200000 in
lemma single (n : ℕ) (hn : n ≤ N) :
    ((bad N n).card : ℝ) ≤ Fintype.card (W N) * ((1/(n+1) - 1/(n+2))/4) := by
  by_cases hd : 12*cutoff^8 ≤ n
  case neg =>
    simp only [bad,hd,false_and,filter_false,card_empty,Nat.cast_zero]
    apply mul_nonneg (by positivity)
    exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))
      (by norm_num)
  let k := root (n/12)
  have hk : cutoff ≤ k := by
    by_contra! h
    have := (root_lt _ _).mp h
    omega
  have hk6 : 6 ≤ k := le_trans (Nat.le_add_right _ _) hk
  have kp : 0 < k := by omega
  have low : 12*k^8 ≤ n := by
    have h : ¬ n/12 < k^8 := fun h => (lt_irrefl k) ((root_lt _ _).mpr h)
    omega
  have up : n < 12*(k+1)^8 := by
    have := (root_lt (n/12) (k+1)).mp (Nat.lt_succ_self k)
    omega
  let X : Coord (k^8) N := fun a => ⟨k^8+a.1.val,by omega⟩
  let Y : Coord (k^8) N := fun a => ⟨3*k^8+a.2.val,by omega⟩
  let T : Coord (k^8) N := fun a => ⟨n-(X a).val-(Y a).val,by omega⟩
  have g : Grid X Y T (k^5) ((4*k)^5) := by
    constructor
    · intro a b; simp only [Ne,X,Y,Fin.mk.injEq]; omega
    · intro a b; simp only [Ne,T,X,Y,Fin.mk.injEq]; omega
    · intro a b; simp only [Ne,T,X,Y,Fin.mk.injEq]; omega
    · intro a b h h'; apply Prod.ext <;> simp only [X,Fin.mk.injEq] at * <;> omega
    · intro a b h h'; apply Prod.ext <;> simp only [Y,Fin.mk.injEq] at * <;> omega
    · intro a b h h'; apply Prod.ext <;> simp only [T,X,Y,Fin.mk.injEq] at * <;> omega
    · intro a b h
      simp only [T,X,Y,Ne,Prod.ext_iff,Fin.mk.injEq] at *
      omega
    · intro a; apply bounds k n _ kp up <;> simp only [X] <;> omega
    · intro a; apply bounds k n _ kp up <;> simp only [Y] <;> omega
    · intro a; apply bounds k n _ kp up <;> simp only [T,X,Y] <;> omega
  have sub : bad N n ⊆ avoid X Y T univ := by
    intro w hw
    refine mem_filter.mpr ⟨mem_univ _,fun a _ ha => (mem_filter.mp hw).2.2 ?_⟩
    exact ⟨_,⟨(X a).isLt,ha.1⟩,_,⟨(Y a).isLt,ha.2.1⟩,_,⟨(T a).isLt,ha.2.2⟩,
      by simp only [T,X,Y]; omega⟩
  have hl : 6*k^8 ≤ k^5*k^5 := by
    calc
      _ ≤ k^2*k^8 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have dec := decay g hl (by positivity) (by positivity) univ
  simp only [card_univ,E,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat] at dec
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (dec.trans
    (mul_le_mul_of_nonneg_left (analytic n k hk up) (by positivity)))

lemma total (N : ℕ) :
    3 * ((range (N+1)).biUnion (bad N)).card < Fintype.card (W N) := by
  have tel (r : ℕ) : ∑ n ∈ range r, ((1:ℝ)/(n+1) - 1/(n+2)) = 1-1/(r+1) := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [sum_range_succ,ih,Nat.cast_succ,show (r:ℝ)+1+1 = r+2 by ring]
      ring
  have h := sum_le_sum (s := range (N+1)) (fun n hn => single (N := N) n
    (Nat.le_of_lt_succ (mem_range.mp hn)))
  rw [← mul_sum, ← sum_div, tel] at h
  have a := (Nat.cast_le (α := ℝ)).mpr (card_biUnion_le (s := range (N+1)) (t := bad N))
  rw [Nat.cast_sum] at a
  have b := a.trans h
  have p : (0:ℝ) < Fintype.card (W N) := by
    let : Nonempty (W N) := ⟨fun _ => 0⟩
    exact_mod_cast Fintype.card_pos
  have q : (0:ℝ) < 1/((↑(N+1 : ℕ) : ℝ)+1) := by positivity
  have t : (3:ℝ) * ((range (N+1)).biUnion (bad N)).card < Fintype.card (W N) := by
    nlinarith [mul_pos p q]
  exact_mod_cast t

lemma extract {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p d s) : p a := by
  letI := d
  exact (Finset.mem_filter.mp h).2

end SparseCover

open SparseCover in
theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1_H2_R1.H1 := by
  classical
  refine ⟨12*cutoff^8, fun N => ?_⟩
  apply lt_of_le_of_lt _ (total N)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro w hw
  have h := extract hw
  change ¬ ∀ n ≤ N, 12*cutoff^8 ≤ n → rep (sample w) n at h
  push Not at h
  obtain ⟨n,hn,hd,hr⟩ := h
  exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (by omega),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,hr⟩⟩
