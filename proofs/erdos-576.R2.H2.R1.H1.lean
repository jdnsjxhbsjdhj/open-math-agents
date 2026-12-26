import OMAReductions.R_erdos_576_R2_H2_R1

open Finset OMA.S_erdos_576
namespace CubeBound
variable {T : Type} [LinearOrder T]
abbrev Net (T : Type) := Finset (T × T)
variable (s : Net T) (A B : Finset T)

def row (x : T) := B.filter fun y => (x,y) ∈ s
def col (y : T) := A.filter fun x => (x,y) ∈ s
def box (p : T × T) := ((col s A p.2).erase p.1) ×ˢ ((row s B p.1).erase p.2)
def link (p : T × T) := s ∩ box s A B p

lemma inter_def (u v : Net T) : u ∩ v = u.filter (· ∈ v) := by ext; simp

lemma rows (hs : s ⊆ A ×ˢ B) (f : T → ℕ) :
    ∑ p ∈ s, f p.1 = ∑ x ∈ A, (row s B x).card * f x := by
  conv_lhs => rw [← inter_eq_right.mpr hs, inter_def, sum_filter, sum_product]
  apply sum_congr rfl
  intro x _
  simp [row, ← sum_filter]

lemma cols (hs : s ⊆ A ×ˢ B) (f : T → ℕ) :
    ∑ p ∈ s, f p.2 = ∑ y ∈ B, (col s A y).card * f y := by
  conv_lhs => rw [← inter_eq_right.mpr hs, inter_def, sum_filter, sum_product, sum_comm]
  apply sum_congr rfl
  intro y _
  simp [col, ← sum_filter]

lemma paths (hs : s ⊆ A ×ˢ B) :
    ∑ p ∈ A ×ˢ B, (link s A B p).card =
      ∑ q ∈ s, ((col s A q.2).card - 1) * ((row s B q.1).card - 1) := by
  simp only [link, inter_def, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  obtain ⟨ha,hb⟩ := mem_product.mp (hs hq)
  rw [← card_filter]
  have h : ((A ×ˢ B).filter fun p => q ∈ box s A B p) = box s A B q := by
    ext p
    simp only [mem_filter, box, mem_product, mem_erase, col, row, ha, hb, true_and,
      ne_comm (a := q.1), ne_comm (a := q.2)]
    tauto
  rw [h, box, card_product, col, row, card_erase_of_mem (mem_filter.mpr ⟨ha,hq⟩),
    card_erase_of_mem (mem_filter.mpr ⟨hb,hq⟩)]

def cost (e a d : ℕ) := if 8 * a * (d - 1) < e then e^2 else 0

omit [LinearOrder T] in
lemma cheap (D : T → ℕ) (e : ℕ) (he : 8 * A.card ≤ e) :
    4 * (∑ x ∈ A, D x * cost e A.card (D x)) ≤ e^3 := by
  by_cases ha : A.card = 0
  · simp [card_eq_zero.mp ha]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ha)
  conv_rhs => rw [← smul_eq_mul, ← sum_const]
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro x _
  unfold cost
  split
  · have hh : 4 * A.card * D x ≤ e := by
      have := Nat.mul_le_mul_left (8*A.card) (show D x ≤ D x - 1 + 1 by omega)
      rw [mul_add, mul_one] at this
      rename_i h
      linarith only [this,h,he]
    calc
      _ = 4*A.card*D x * e^2 := by ring
      _ ≤ e * e^2 := Nat.mul_le_mul_right _ hh
      _ = _ := by ring
  · simp

lemma lower (hs : s ⊆ A ×ˢ B) (he : 8*(A.card+B.card) ≤ s.card) :
    s.card^3 ≤ 128 * (A.card * B.card) * ∑ p ∈ A ×ˢ B, (link s A B p).card := by
  let e := s.card
  let r := fun x => (row s B x).card
  let c := fun y => (col s A y).card
  have H : e^3 ≤ (∑ p ∈ s, cost e A.card (r p.1)) +
      (∑ p ∈ s, cost e B.card (c p.2)) +
      64 * (A.card * B.card) * ∑ p ∈ s, (c p.2 - 1) * (r p.1 - 1) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _p ∈ s, e^2 := by simp [e, pow_succ']
      _ ≤ _ := by
        apply sum_le_sum
        intro p _
        unfold cost
        split
        · omega
        split
        · omega
        simp only [zero_add]
        rename_i h k
        rw [sq]
        exact (Nat.mul_le_mul (le_of_not_gt h) (le_of_not_gt k)).trans_eq (by ring)
  rw [rows s A B hs (fun x => cost e A.card (r x)),
      cols s A B hs (fun y => cost e B.card (c y))] at H
  rw [paths s A B hs]
  have h := cheap A r e (by unfold e; omega)
  have k := cheap B c e (by unfold e; omega)
  unfold r c e at *
  linarith only [h,k,H]

def Six : Prop := ∃ x y u v w z : T,
  u ≠ x ∧ w ≠ x ∧ u ≠ w ∧ v ≠ y ∧ z ≠ y ∧ v ≠ z ∧
  (x,v) ∈ s ∧ (u,v) ∈ s ∧ (u,y) ∈ s ∧ (w,y) ∈ s ∧ (w,z) ∈ s ∧ (x,z) ∈ s

def Rect (x y u v : T) : Prop :=
  u ≠ x ∧ v ≠ y ∧ (x,y) ∈ s ∧ (x,v) ∈ s ∧ (u,y) ∈ s ∧ (u,v) ∈ s

omit [LinearOrder T] in
lemma clash (h : ¬ Six s) {x y u v w z : T} (a : Rect s x y u v)
    (b : Rect s x y w z) (hu : u ≠ w) (hv : v ≠ z) : False :=
  h ⟨x,y,u,v,w,z,a.1,b.1,hu,a.2.1,b.2.1,hv,a.2.2.2.1,a.2.2.2.2.2,
    a.2.2.2.2.1,b.2.2.2.2.1,b.2.2.2.2.2,b.2.2.2.1⟩

open scoped Classical in
noncomputable def paint (p : T × T) : Bool × Bool :=
  (decide (∃ u v, u < p.1 ∧ Rect s p.1 p.2 u v),
   decide (∃ u v, v < p.2 ∧ Rect s p.1 p.2 u v))

noncomputable def part (i : Bool × Bool) := s.filter fun p => paint s p = i

lemma mono (i : Bool × Bool) (h : ¬ Six s) {x y u v : T}
    (a : x < u) (b : y < v) (r : Rect (part s i) x y u v) : False := by
  classical
  unfold Rect part at r
  simp only [mem_filter] at r
  obtain ⟨_,_,⟨xy,c⟩,⟨xv,d⟩,⟨uy,f⟩,uv,_⟩ := r
  have P : (paint s (x,y)).1 = true := by
    rw [c, ← f]
    exact decide_eq_true ⟨x,v,a,a.ne,b.ne',uy,uv,xy,xv⟩
  have Q : (paint s (x,y)).2 = true := by
    rw [c, ← d]
    exact decide_eq_true ⟨u,y,b,a.ne',b.ne,xv,xy,uv,uy⟩
  simp only [paint, decide_eq_true_eq] at P Q
  obtain ⟨w,z,hw,p⟩ := P
  obtain ⟨l,t,ht,q⟩ := Q
  have R : Rect s x y u v := ⟨a.ne',b.ne',xy,xv,uy,uv⟩
  have uw := (hw.trans a).ne'
  have vt := (ht.trans b).ne'
  have vz : v = z := Classical.byContradiction (clash s h R p uw)
  have ul : u = l := Classical.byContradiction fun k => clash s h R q k vt
  subst l
  subst z
  exact clash s h p q uw.symm vt

lemma noRect (i : Bool × Bool) (h : ¬ Six s) (x y u v : T) :
    ¬ Rect (part s i) x y u v := by
  rintro ⟨a,b,c,d,e,f⟩
  rcases lt_or_gt_of_ne a with ax|ax <;> rcases lt_or_gt_of_ne b with by'|by'
  · exact mono s i h ax by' ⟨a.symm,b.symm,f,e,d,c⟩
  · exact mono s i h ax by' ⟨a.symm,b,e,f,c,d⟩
  · exact mono s i h ax by' ⟨a,b.symm,d,c,f,e⟩
  · exact mono s i h ax by' ⟨a,b,c,d,e,f⟩

lemma uniquePath (i : Bool × Bool) (h : ¬ Six s) (p : T × T) :
    (link (part s i) A B p).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨u,v⟩ a ⟨w,z⟩ b
  simp only [link, mem_inter, box, mem_product, mem_erase, row, col, mem_filter] at a b
  obtain ⟨uv,⟨hu,_,uy⟩,hv,_,xv⟩ := a
  obtain ⟨wz,⟨hw,_,wy⟩,hz,_,xz⟩ := b
  by_cases k : u = w
  · subst w
    by_cases j : v = z
    · rw [j]
    exact (noRect s i h _ _ _ _ ⟨hu,Ne.symm j,xv,xz,uv,wz⟩).elim
  by_cases j : v = z
  · subst z
    exact (noRect s i h _ _ _ _ ⟨Ne.symm k,hv,uy,uv,wy,wz⟩).elim
  have sub : part s i ⊆ s := filter_subset _ _
  exact (h ⟨p.1,p.2,u,v,w,z,hu,hw,k,hv,hz,j,sub xv,sub uv,sub uy,sub wy,sub wz,sub xz⟩).elim

lemma sixBound (hs : s ⊆ A ×ˢ B) (h : ¬ Six s) :
    (s.card - 32*(A.card+B.card))^3 ≤ (128*A.card*B.card)^2 := by
  classical
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => (part s i).card) univ_nonempty
  have H : s.card ≤ 4 * (part s i).card := by
    calc
      _ = ∑ j, (part s j).card :=
        card_eq_sum_card_fiberwise (f := paint s) (fun _ _ => mem_univ _)
      _ ≤ ∑ _j : Bool × Bool, (part s i).card := sum_le_sum hi
      _ = _ := by simp
  by_cases k : 8*(A.card+B.card) ≤ (part s i).card
  · have L := lower (part s i) A B (Subset.trans (filter_subset _ _) hs) k
    have U : (∑ p ∈ A ×ˢ B, (link (part s i) A B p).card) ≤ A.card * B.card := by
      simpa using sum_le_sum (s := A ×ˢ B) (fun p _ => uniquePath s A B i h p)
    calc
      _ ≤ (4*(part s i).card)^3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 4^3 * (128 * (A.card * B.card) * (A.card * B.card)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (L.trans (Nat.mul_le_mul_left _ U))
      _ ≤ _ := by ring_nf; gcongr; norm_num
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    simp

lemma aggregate {I : Type} (S : Finset I) (z t : I → ℕ)
    (h : ∀ i ∈ S, z i ^ 3 ≤ t i ^ 2) :
    (∑ i ∈ S, z i)^3 ≤ S.card * (∑ i ∈ S, t i)^2 := by
  let f := fun i => (z i : ℝ)
  let g := fun i => (t i : ℝ)
  have a : (∑ i ∈ S, f i)^2 ≤ (∑ i ∈ S, g i) * ∑ i ∈ S, Real.sqrt (f i) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => Nat.cast_nonneg _) (fun i _ => Real.sqrt_nonneg _)
    intro i hi
    have H : f i ^ 3 ≤ g i ^ 2 := by unfold f g; exact_mod_cast h i hi
    have hf : 0 ≤ f i := Nat.cast_nonneg _
    have hg : 0 ≤ g i := Nat.cast_nonneg _
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) (mul_nonneg hg (Real.sqrt_nonneg _))
      (show 2 ≠ 0 by decide)).mp
    rw [mul_pow, Real.sq_sqrt hf]
    exact (show (f i ^ 2)^2 = f i ^ 3 * f i by ring).le.trans (mul_le_mul_of_nonneg_right H hf)
  have b : (∑ i ∈ S, Real.sqrt (f i))^2 ≤ (S.card : ℝ) * ∑ i ∈ S, f i := by
    simpa using (sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (f := fun _ => (1 : ℝ)) (g := f) (r := fun i => Real.sqrt (f i))
      (by intros; norm_num) (fun _ _ => Nat.cast_nonneg _)
      (fun i _ => by rw [Real.sq_sqrt (show 0 ≤ f i from Nat.cast_nonneg _), one_mul]))
  have C : (∑ i ∈ S, f i)^3 ≤ (S.card : ℝ) * (∑ i ∈ S, g i)^2 := by
    have nn : 0 ≤ ∑ i ∈ S, f i := sum_nonneg fun _ _ => Nat.cast_nonneg _
    rcases nn.eq_or_lt with k|k
    · rw [← k, zero_pow (by decide : 3 ≠ 0)]; positivity
    apply le_of_mul_le_mul_right _ k
    calc
      _ = ((∑ i ∈ S, f i)^2)^2 := by ring
      _ ≤ _ := (pow_le_pow_left₀ (sq_nonneg _) a 2).trans (by
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq (by ring))
  unfold f g at C
  exact_mod_cast C

def tag (p : Fin 3 → Bool) : Bool × Fin 4 :=
  match p 0, p 1, p 2 with
  | false,false,false => (false,0)
  | true,true,true => (true,0)
  | false,true,true => (false,1)
  | true,false,false => (true,1)
  | true,false,true => (false,2)
  | false,true,false => (true,2)
  | true,true,false => (false,3)
  | false,false,true => (true,3)

set_option maxHeartbeats 1200000 in
lemma tagSpec : ∀ p q : Fin 3 → Bool,
    (tag p = tag q → p = q) ∧
    ((univ.filter fun i => p i ≠ q i).card = 1 →
      (tag p).1 ≠ (tag q).1 ∧ (tag p).2 ≠ (tag q).2) := by
  decide +kernel

variable (G : SimpleGraph T)

omit [LinearOrder T] in
lemma embed (L R : Fin 4 → T)
    (il : Function.Injective L) (ir : Function.Injective R)
    (dis : ∀ i j, L i ≠ R j)
    (adj : ∀ i j, i ≠ j → G.Adj (L i) (R j)) : ContainsQ3 G := by
  let f : Bool × Fin 4 → T := fun p => if p.1 then R p.2 else L p.2
  have I : Function.Injective f := by
    rintro ⟨_|_,i⟩ ⟨_|_,j⟩ h
    · exact Prod.ext rfl (il h)
    · exact (dis i j h).elim
    · exact (dis j i h.symm).elim
    · exact Prod.ext rfl (ir h)
  have D : ∀ p q : Bool × Fin 4, p.1 ≠ q.1 → p.2 ≠ q.2 → G.Adj (f p) (f q) := by
    rintro ⟨_|_,i⟩ ⟨_|_,j⟩ h k
    · exact (h rfl).elim
    · exact adj i j k
    · exact (adj j i (Ne.symm k)).symm
    · exact (h rfl).elim
  refine ⟨f ∘ tag, fun {p q} h => (tagSpec p q).1 (I h), ?_⟩
  intro p q hp
  rw [Q3, SimpleGraph.fromRel_adj] at hp
  rcases hp.2 with h|h
  · exact D _ _ ((tagSpec p q).2 h).1 ((tagSpec p q).2 h).2
  · exact (D _ _ ((tagSpec q p).2 h).1 ((tagSpec q p).2 h).2).symm

omit [LinearOrder T] in
lemma inj4 {a b c d : T} (ab : b ≠ a) (ac : c ≠ a) (ad : d ≠ a)
    (bc : c ≠ b) (bd : d ≠ b) (cd : c ≠ d) :
    Function.Injective ![a,b,c,d] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

set_option maxHeartbeats 800000 in
lemma localFree (hd : Disjoint A B)
    (hg : ∀ p ∈ s, G.Adj p.1 p.2) (hn : ¬ ContainsQ3 G)
    (p : T × T) (hp : p ∈ A ×ˢ B) : ¬ Six (link s A B p) := by
  rintro ⟨x,y,u,v,w,z,ux,wx,uw,vy,zy,vz,xv,uv,uy,wy,wz,xz⟩
  simp only [link, mem_inter, box, mem_product, mem_erase, col, row, mem_filter] at xv uv uy wy wz xz
  obtain ⟨e1,⟨xa,xA,xb⟩,vb,vB,av⟩ := xv
  obtain ⟨e2,⟨ua,uA,ub⟩,_⟩ := uv
  obtain ⟨e3,_,yb,yB,ay⟩ := uy
  obtain ⟨e4,⟨wa,wA,wb⟩,_⟩ := wy
  obtain ⟨e5,_,zb,zB,az⟩ := wz
  obtain ⟨e6,_⟩ := xz
  obtain ⟨pa,pb⟩ := mem_product.mp hp
  apply hn
  apply embed G ![p.1,x,u,w] ![p.2,y,z,v] (inj4 xa ua wa ux wx uw)
    (inj4 yb zb vb zy vy vz.symm)
  · intro i j he
    have l : ![p.1,x,u,w] i ∈ A := by fin_cases i <;> simp [pa,xA,uA,wA]
    have r : ![p.2,y,z,v] j ∈ B := by fin_cases j <;> simp [pb,yB,zB,vB]
    exact disjoint_left.mp hd l (he.symm ▸ r)
  · intro i j hij
    apply hg (![p.1,x,u,w] i, ![p.2,y,z,v] j)
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption

lemma finish (e n P Z : ℕ) (hn : 0 < n) (h : e^3 ≤ 128*n^2*P)
    (u : P ≤ Z + 64*n*e) (k : Z^3 ≤ n^2 * (128*e*e)^2) :
    e^5 ≤ 512^5 * n^8 := by
  by_cases en : n ≤ e
  · have H : P^3 ≤ 2^3 * (n^2 * (512*e*e)^2) := by
      rcases le_total (64*n*e) Z with l|l
      · calc
          _ ≤ (2*Z)^3 := Nat.pow_le_pow_left (by omega) _
          _ ≤ _ := by rw [mul_pow]; gcongr; exact k.trans (by gcongr; norm_num)
      · calc
          _ ≤ (2*(64*n*e))^3 := Nat.pow_le_pow_left (by omega) _
          _ = 2^3 * (n^2 * (512*n*e) * (512*e*e)) := by ring
          _ ≤ _ := by rw [sq (512*e*e), mul_assoc (n^2) (512*n*e)]; gcongr
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (hn.trans_le en) 4)
    calc
      _ = (e^3)^3 := by ring
      _ ≤ (128*n^2*P)^3 := Nat.pow_le_pow_left h _
      _ ≤ (128*n^2)^3 * (2^3 * (n^2 * (512*e*e)^2)) := by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ H
      _ ≤ _ := by ring_nf; gcongr; norm_num
  · exact (Nat.pow_le_pow_left (le_of_not_ge en) 5).trans
      ((Nat.pow_le_pow_right hn (by decide : 5 ≤ 8)).trans (Nat.le_mul_of_pos_left _ (by decide)))

lemma bipBound (hs : s ⊆ A ×ˢ B) (hd : Disjoint A B)
    (hg : ∀ p ∈ s, G.Adj p.1 p.2) (hn : ¬ ContainsQ3 G)
    (n : ℕ) (np : 0 < n) (ha : A.card ≤ n) (hb : B.card ≤ n) :
    s.card^5 ≤ 512^5*n^8 := by
  by_cases he : 8*(A.card+B.card) ≤ s.card
  case neg =>
    calc
      _ ≤ (512*n)^5 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right np (by decide))
  let r := fun x => (row s B x).card
  let c := fun y => (col s A y).card
  have R : ∑ x ∈ A, r x = s.card := by simpa [r] using (rows s A B hs fun _ => 1).symm
  have C : ∑ y ∈ B, c y = s.card := by simpa [c] using (cols s A B hs fun _ => 1).symm
  let L := fun p => (link s A B p).card
  let d := fun p : T × T => 32*(c p.2 + r p.1)
  let z := fun p => L p - d p
  let t := fun p : T × T => 128*c p.2*r p.1
  have ab : A.card * B.card ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul ha hb
  apply finish _ _ (∑ p ∈ A ×ˢ B, L p) (∑ p ∈ A ×ˢ B, z p) np
  · exact (lower s A B hs he).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ab))
  · have D : ∑ p ∈ A ×ˢ B, d p ≤ 64*n*s.card := by
      simp only [d, sum_product, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, C, R]
      linarith only [Nat.mul_le_mul_right s.card ha, Nat.mul_le_mul_right s.card hb]
    exact (sum_le_sum (s := A ×ˢ B) (f := L) (g := fun p => z p + d p)
      (fun p _ => by unfold z; omega)).trans (by rw [sum_add_distrib]; exact Nat.add_le_add_left D _)
  · have M : ∑ p ∈ A ×ˢ B, t p = 128*s.card*s.card := by
      simp only [t, sum_product, ← sum_mul, ← mul_sum, C, R]
    rw [← M]
    refine (aggregate _ z t ?_).trans (Nat.mul_le_mul_right _ (by rw [card_product]; exact ab))
    intro p hp
    let U := (col s A p.2).erase p.1
    let V := (row s B p.1).erase p.2
    have hu : U.card ≤ c p.2 := card_le_card (erase_subset _ _)
    have hv : V.card ≤ r p.1 := card_le_card (erase_subset _ _)
    have H := sixBound (link s A B p) U V inter_subset_right (localFree s A B G hd hg hn p hp)
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.mul_le_mul_left 32
      (Nat.add_le_add hu hv)) (L p)) 3).trans (H.trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hv) 2))

variable [Fintype T]

noncomputable def toggle (x : T) : Equiv.Perm (T → Bool) :=
  Equiv.piCongrRight fun i => if i = x then Equiv.boolNot else Equiv.refl Bool

def hit (p : T × T) (f : T → Bool) : ℕ :=
  if f p.1 = false ∧ f p.2 = true then 1 else 0

lemma average (p : T × T) (h : p.1 ≠ p.2) :
    4 * (∑ f, hit p f) = Fintype.card (T → Bool) := by
  let a := toggle p.1
  let b := toggle p.2
  have H (f : T → Bool) :
      hit p f + hit p (a f) + hit p (b f) + hit p (a (b f)) = 1 := by
    cases hx : f p.1 <;> cases hy : f p.2 <;>
      simp [hit, a, b, toggle, Equiv.piCongrRight, h, h.symm, hx, hy, Equiv.boolNot]
  have K := sum_congr (s₁ := univ) rfl (fun f _ => H f)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, Equiv.sum_comp a (hit p),
    Equiv.sum_comp b (hit p), Equiv.sum_comp b (fun f => hit p (a f)), Equiv.sum_comp a (hit p)] at K
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at K
  omega

lemma cut : ∃ (s : Net T) (A B : Finset T), s ⊆ A ×ˢ B ∧ Disjoint A B ∧
    (∀ p ∈ s, G.Adj p.1 p.2) ∧ Nat.card G.edgeSet ≤ 2*s.card := by
  classical
  let S := (univ ×ˢ univ : Net T).filter fun p => G.Adj p.1 p.2
  have E : S.card = 2 * Nat.card G.edgeSet := by
    have H (x : T) : row S univ x = G.neighborFinset x := by ext; simp [row,S]
    have K := rows S univ univ (filter_subset _ _) (fun _ => 1)
    simpa [H, SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
      Nat.card_eq_fintype_card] using K
  let F := fun f => ∑ p ∈ S, hit p f
  obtain ⟨f,_,H⟩ := univ.exists_max_image F univ_nonempty
  have M : Fintype.card (T → Bool) * S.card ≤ Fintype.card (T → Bool) * (4 * F f) := by
    calc
      _ = ∑ _p ∈ S, Fintype.card (T → Bool) := by simp [mul_comm]
      _ = ∑ p ∈ S, 4 * ∑ g, hit p g := sum_congr rfl fun p hp =>
        (average p (show G.Adj p.1 p.2 from (mem_filter.mp hp).2).ne).symm
      _ = 4 * ∑ g, F g := by rw [← mul_sum, sum_comm]
      _ ≤ 4 * ∑ _g : T → Bool, F f := Nat.mul_le_mul_left _ (sum_le_sum H)
      _ = _ := by simp; ring
  have K := Nat.le_of_mul_le_mul_left M Fintype.card_pos
  refine ⟨S.filter (fun p => f p.1 = false ∧ f p.2 = true),
    univ.filter (fun x => f x = false), univ.filter (fun x => f x = true), ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp at hp ⊢
    exact hp.2
  · simp [disjoint_left]
  · intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2
  · rw [card_filter]
    unfold F hit at K
    omega
end CubeBound

theorem OMA.solution : OMA.R_erdos_576_R2_H2_R1.H1 := by
  classical
  refine ⟨1024, by decide, Filter.eventually_atTop.2 ⟨1, ?_⟩⟩
  intro n hn
  let S := {k : ℕ | ∃ G : SimpleGraph (Fin n), ¬ ContainsQ3 G ∧ Nat.card G.edgeSet = k}
  change sSup S ^ 5 ≤ _
  by_cases h : S.Nonempty
  · have H : BddAbove S := by
      refine ⟨n.choose 2, ?_⟩
      rintro k ⟨G,_,rfl⟩
      simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using
        G.card_edgeFinset_le_card_choose_two
    obtain ⟨G,hg,hk⟩ := Nat.sSup_mem h H
    obtain ⟨s,A,B,hs,hd,ha,hm⟩ := CubeBound.cut G
    have L := CubeBound.bipBound s A B G hs hd ha hg n hn
      (by simpa using card_le_univ A) (by simpa using card_le_univ B)
    rw [← hk]
    calc
      _ ≤ (2*s.card)^5 := Nat.pow_le_pow_left hm _
      _ ≤ 2^5 * (512^5*n^8) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ L
      _ = _ := by ring
  · simp [Set.not_nonempty_iff_eq_empty.mp h]
