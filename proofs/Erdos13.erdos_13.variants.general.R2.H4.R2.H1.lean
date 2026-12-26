import OMAReductions.R_Erdos13_erdos_13_variants_general_R2_H4_R2

/-! A minimal expansion argument in a finite cyclic group. -/
open Finset
open scoped Pointwise Classical

namespace CyclicGrowth
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private lemma atom (S : Finset G) (hs : S.Nonempty) (hp : S.card < Fintype.card G) :
    ∃ X : Finset G, X.Nonempty ∧ X.card < Fintype.card G ∧
      (∀ Y : Finset G, Y.Nonempty → (Y + S).card < Fintype.card G →
        (X + S).card + Y.card ≤ (Y + S).card + X.card) ∧
      ∀ g : G, (X ∩ ({g} + X)).Nonempty → X = {g} + X := by
  let F := univ.filter (fun Y : Finset G => Y.Nonempty ∧ (Y + S).card < Fintype.card G)
  let w := fun Y : Finset G => ((Y + S).card : ℤ) - Y.card
  obtain ⟨A,hA,ha⟩ := exists_min_image F w
    ⟨{0}, by simp [F, hp]⟩
  obtain ⟨X,hX,hx⟩ := exists_min_image (F.filter (fun Y => w Y = w A)) card
    ⟨A, mem_filter.mpr ⟨hA,rfl⟩⟩
  obtain ⟨xf, xe⟩ := mem_filter.mp hX
  obtain ⟨xn,xp⟩ := (mem_filter.mp xf).2
  have opt (Y : Finset G) (yn : Y.Nonempty) (yp : (Y + S).card < Fintype.card G) :
      (X + S).card + Y.card ≤ (Y + S).card + X.card ∧
      ((Y + S).card + X.card ≤ (X + S).card + Y.card → X.card ≤ Y.card) := by
    have yf : Y ∈ F := mem_filter.mpr ⟨mem_univ _,yn,yp⟩
    have hy := ha Y yf
    unfold w at hy xe
    refine ⟨by omega, fun h => hx Y (mem_filter.mpr ⟨yf, ?_⟩)⟩
    unfold w
    omega
  obtain ⟨s,ss⟩ := hs
  have grow (Y : Finset G) : Y.card ≤ (Y + S).card := by
    simpa using card_le_card (add_subset_add (Subset.refl Y) (singleton_subset_iff.mpr ss))
  refine ⟨X,xn,(grow X).trans_lt xp,fun Y yn yp => (opt Y yn yp).1, ?_⟩
  let D := -(X + S)ᶜ
  have dc : D.card = Fintype.card G - (X + S).card := by simp [D,card_compl]
  have ds : D + S ⊆ (-X)ᶜ := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    simp only [D, mem_neg, mem_compl] at hu ⊢
    intro h
    obtain ⟨y,hy,rfl⟩ := hu
    obtain ⟨x,hx',he⟩ := h
    apply hy
    exact mem_add.mpr ⟨_,hx',v,hv,by rw [show x = -(-y + v) by rw [← he,neg_neg]]; abel⟩
  have dl := card_le_card ds
  rw [card_compl,card_neg] at dl
  have pos := card_pos.mpr xn
  have gx := grow X
  have small := (opt D (card_pos.mp (by omega)) (by omega)).2 (by omega)
  intro g hg
  let T := ({g} : Finset G) + X
  have tc : T.card = X.card := card_singleton_add _ _
  have ts : (T + S).card = (X + S).card := by simp [T,add_assoc]
  have i := card_le_card (show (X ∩ T) + S ⊆ (X + S) ∩ (T + S) from
    subset_inter (add_subset_add inter_subset_left (Subset.refl S))
      (add_subset_add inter_subset_right (Subset.refl S)))
  have il := card_le_card (show (X + S) ∩ (T + S) ⊆ X + S from inter_subset_left)
  have u := card_le_card (show (X ∪ T) + S ⊆ (X + S) ∪ (T + S) by
    intro z hz
    obtain ⟨a,ha',b,hb,rfl⟩ := mem_add.mp hz
    rcases mem_union.mp ha' with h|h
    · exact mem_union_left _ (mem_add.mpr ⟨_,h,_,hb,rfl⟩)
    · exact mem_union_right _ (mem_add.mpr ⟨_,h,_,hb,rfl⟩))
  have c := card_union_add_card_inter X T
  have e := card_union_add_card_inter (X + S) (T + S)
  have oi := opt (X ∩ T) hg (by omega)
  have ip : 0 < (X ∩ T).card := card_pos.mpr hg
  have ou := (opt (X ∪ T) (xn.mono subset_union_left) (by omega)).1
  have eq := eq_of_subset_of_card_le (show X ∩ T ⊆ X from inter_subset_left) (oi.2 (by omega))
  exact eq_of_subset_of_card_le (eq ▸ (show X ∩ T ⊆ T from inter_subset_right) : X ⊆ T) tc.le

private lemma period {a : ℕ} [NeZero a] (B : Finset ℕ) (X : Finset (ZMod a))
    (xn : X.Nonempty) (xp : X.card < a)
    (ov : ∀ g : ZMod a, (X ∩ ({g} + X)).Nonempty → X = {g} + X) :
    ∃ d : ℕ, 2 ≤ d ∧ d ∣ a ∧ a = d * X.card ∧
      (B.image (· % d)).card * X.card ≤ (X + B.image (Nat.cast : ℕ → ZMod a)).card := by
  let T := fun n : ℕ => ({(n : ZMod a)} : Finset (ZMod a)) + X
  have plus (m n : ℕ) : T (m+n) = {(m : ZMod a)} + T n := by
    simp [T, ← add_assoc]
  have ah : T a = X := by simp [T]; exact zero_add X
  have ex : ∃ n : ℕ, 0 < n ∧ T n = X := ⟨a,NeZero.pos _,ah⟩
  let d := Nat.find ex
  have hd : 0 < d ∧ T d = X := Nat.find_spec ex
  have red (n : ℕ) : T (n % d) = T n := by
    have aux (k : ℕ) : T (n % d + d*k) = T (n % d) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, plus,hd.2]; exact ih
    exact (aux (n/d)).symm.trans (congrArg T (Nat.mod_add_div n d))
  have da : d ∣ a := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra h
    exact (Nat.not_le.mpr (Nat.mod_lt a hd.1))
      (Nat.find_min' ex ⟨Nat.pos_of_ne_zero h,(red a).trans ah⟩)
  obtain ⟨x,hx⟩ := xn
  let f := fun p : ℕ × ZMod a => (p.1 : ZMod a) + p.2
  have cv : univ ⊆ ((range d) ×ˢ X).image f := by
    intro y _
    have h : y ∈ T ((y-x).val % d) := by
      rw [red]
      exact mem_add.mpr ⟨_,mem_singleton_self _,x,hx,by simp⟩
    obtain ⟨z,hz,w,hw,e⟩ := mem_add.mp h
    obtain rfl := mem_singleton.mp hz
    exact mem_image.mpr ⟨(_,w),mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd.1),hw⟩,e⟩
  have bound := (card_le_card cv).trans card_image_le
  rw [card_univ,ZMod.card,card_product,card_range] at bound
  have sep (i j : ℕ) (hj : j < d) (u v : ZMod a) (hu : u ∈ X) (hv : v ∈ X)
      (e : (i : ZMod a) + u = j + v) : j ≤ i := by
    by_contra! h
    have hit : u ∈ T (j-i) := by
      exact mem_add.mpr ⟨_,mem_singleton_self _,v,hv,by
        rw [Nat.cast_sub h.le, ← add_sub_right_comm, ← e]; abel⟩
    have eq : X = T (j-i) := ov _ ⟨u,mem_inter.mpr ⟨hu,hit⟩⟩
    have : d ≤ j-i := Nat.find_min' ex ⟨by omega,eq.symm⟩
    omega
  have inj : Set.InjOn f ↑(range d ×ˢ X) := by
    rintro ⟨i,u⟩ hi ⟨j,v⟩ hj e
    obtain ⟨hi,hu⟩ := mem_product.mp hi
    obtain ⟨hj,hv⟩ := mem_product.mp hj
    change (i : ZMod a) + u = j + v at e
    have eq := le_antisymm (sep _ _ (mem_range.mp hi) _ _ hv hu e.symm)
      (sep _ _ (mem_range.mp hj) _ _ hu hv e)
    subst j
    rw [add_left_cancel e]
  have up := card_le_univ ((range d ×ˢ X).image f)
  rw [card_image_iff.mpr inj,card_product,card_range,ZMod.card] at up
  refine ⟨d,by by_contra! h; rw [show d = 1 by omega,one_mul] at bound; omega,da,le_antisymm bound up,?_⟩
  rw [← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨i,u⟩ h
    obtain ⟨hi,hu⟩ := mem_product.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    have hit : (↑(b%d) : ZMod a) + u ∈ T b := by
      rw [← red b]
      exact mem_add.mpr ⟨_,mem_singleton_self _,_,hu,rfl⟩
    rw [add_comm]
    exact add_subset_add (singleton_subset_iff.mpr (mem_image_of_mem _ hb)) (Subset.refl X) hit
  · rintro ⟨i,u⟩ hi ⟨j,v⟩ hj e
    obtain ⟨hi,hu⟩ := mem_product.mp hi
    obtain ⟨hj,hv⟩ := mem_product.mp hj
    obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    obtain ⟨c,_,rfl⟩ := mem_image.mp hj
    change (↑(b%d) : ZMod a) + u = ↑(c%d) + v at e
    have eq := le_antisymm (sep _ _ (Nat.mod_lt b hd.1) _ _ hv hu e.symm)
      (sep _ _ (Nat.mod_lt c hd.1) _ _ hu hv e)
    rw [eq] at e ⊢
    rw [add_left_cancel e]


private def R (B : Finset ℕ) (d : ℕ) := B.image (· % d)
private def C (B : Finset ℕ) (d i : ℕ) :=
  (B.filter (fun b => b % d = i)).image (· / d)

private def dense (r a : ℕ) (B : Finset ℕ) :=
  ∀ d, 2 ≤ d → d ∣ a → d+r < r*(R B d).card+2

private lemma splitStep (r a : ℕ) (B : Finset ℕ) (hr : 3 ≤ r) (ha : 1 < a)
    (den : dense r a B) (t : ℕ)
    (free : ∀ g : Fin r → ℕ, (∀ i, g i ∈ B) → (↑(∑ i, g i) : ZMod a) ≠ ↑t) :
    ∃ d m : ℕ, 2 ≤ d ∧ 2 ≤ m ∧ a = d*m ∧ d+r = r*(R B d).card+1 := by
  letI : NeZero a := ⟨by omega⟩
  let S := B.image (Nat.cast : ℕ → ZMod a)
  by_cases bn : B.Nonempty
  · obtain ⟨b,hb⟩ := bn
    have sb : (b : ZMod a) ∈ S := mem_image_of_mem _ hb
    have miss : (↑t : ZMod a) - (r-1 : ℕ) * (b : ZMod a) ∉ S := by
      intro h
      obtain ⟨c,hc,e⟩ := mem_image.mp h
      cases r with
      | zero => omega
      | succ n =>
        apply free (Fin.cons c (fun _ => b))
        · intro i
          cases i using Fin.cases with
          | zero => simpa using hc
          | succ j => simpa using hb
        · simp [Fin.sum_univ_succ] at e ⊢
          linear_combination e
    obtain ⟨X,xn,xp,opt,ov⟩ := CyclicGrowth.atom S ⟨_,sb⟩ (card_lt_univ_of_notMem miss)
    rw [ZMod.card] at xp
    obtain ⟨d,hd,da,cover,lower⟩ := CyclicGrowth.period B X xn xp ov
    have build (n : ℕ) : ∃ Y : Finset (ZMod a), Y.Nonempty ∧
        (∀ y ∈ Y, ∃ g : Fin n → ℕ, (∀ i, g i ∈ B) ∧ (↑(∑ i, g i) : ZMod a) = y) ∧
        (Y.card < a → n * (X + S).card + 1 ≤ Y.card + n * X.card) := by
      induction n with
      | zero =>
        refine ⟨{0},singleton_nonempty _,?_,by simp⟩
        intro y hy
        exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp [mem_singleton.mp hy]⟩
      | succ n ih =>
        obtain ⟨Y,⟨y,hy⟩,rep,ih⟩ := ih
        refine ⟨Y + S,⟨_,mem_add.mpr ⟨_,hy,_,sb,rfl⟩⟩,?_,?_⟩
        · intro z hz
          obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
          obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
          obtain ⟨g,hg,eg⟩ := rep u hu
          refine ⟨Fin.cons c g,?_,?_⟩
          · intro i
            cases i using Fin.cases with
            | zero => simpa using hc
            | succ j => simpa using hg j
          · simp [Fin.sum_univ_succ,eg,add_comm]
        · intro lt
          have yl : Y.card ≤ (Y + S).card := by
            simpa using card_le_card (add_subset_add (Subset.refl Y) (singleton_subset_iff.mpr sb))
          have step := opt Y ⟨_,hy⟩ (by rw [ZMod.card]; exact lt)
          specialize ih (yl.trans_lt lt)
          rw [Nat.succ_mul,Nat.succ_mul]
          omega
    obtain ⟨Y,_,rep,est⟩ := build r
    have ym : (↑t : ZMod a) ∉ Y := by
      intro h
      obtain ⟨g,hg,e⟩ := rep _ h
      exact free g hg e
    have yl := card_lt_univ_of_notMem ym
    rw [ZMod.card] at yl
    specialize est yl
    change _ ≤ (X + S).card at lower
    have ml := Nat.mul_le_mul_left r lower
    rw [← Nat.mul_assoc] at ml
    have bad := den d hd da
    change d+r < r*(B.image (· % d)).card+2 at bad
    have eq : d+r = r*(B.image (· % d)).card+1 := by
      by_contra h
      have big := Nat.mul_le_mul_right X.card (show d+r ≤ r*(B.image (· % d)).card by omega)
      rw [Nat.add_mul] at big
      omega
    refine ⟨d,X.card,hd,?_,cover,eq⟩
    have pos := card_pos.mpr xn
    by_contra! h
    rw [show X.card = 1 by omega,mul_one] at cover ml est
    omega
  · have h := den a ha (dvd_refl _)
    simp [R,not_nonempty_iff_eq_empty.mp bn] at h
    omega

private lemma count (B : Finset ℕ) (d e : ℕ) (he : 0 < e) (I : Finset ℕ)
    (L : Finset (ℕ × ℕ)) (hl : ∀ i ∈ I, ∀ v ∈ R (C B d i) e, (i,v) ∈ L) :
    (R B (d*e)).card ≤ (R B d \ I).card * e + L.card := by
  let f := fun p : ℕ × ℕ => p.1 + d*p.2
  have sub : R B (d*e) ⊆ (((R B d \ I) ×ˢ range e) ∪ L).image f := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨(b%d,b/d%e),?_,Nat.mod_mul.symm⟩
    by_cases h : b%d ∈ I
    · exact mem_union_right _ (hl _ h _ (mem_image_of_mem _ (mem_image_of_mem _
        (mem_filter.mpr ⟨hb,rfl⟩))))
    · exact mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ hb,h⟩,
        mem_range.mpr (Nat.mod_lt _ he)⟩)
  exact ((card_le_card sub).trans card_image_le).trans (by
    simpa using card_union_le ((R B d \ I) ×ˢ range e) L)

private lemma two {m : ℕ} [NeZero m] (A B : Finset ℕ)
    (big : m < (R A m).card + (R B m).card) (z : ZMod m) :
    ∃ x ∈ A, ∃ y ∈ B, (x : ZMod m) + y = z := by
  let U := A.image (Nat.cast : ℕ → ZMod m)
  let V := B.image (Nat.cast : ℕ → ZMod m)
  have cu : (R A m).card ≤ U.card := by
    have eq : R A m = U.image ZMod.val := by simp [U,R,image_image,Function.comp_def,ZMod.val_natCast]
    rw [eq]
    exact card_image_le
  have cv : (R B m).card ≤ V.card := by
    have eq : R B m = V.image ZMod.val := by simp [V,R,image_image,Function.comp_def,ZMod.val_natCast]
    rw [eq]
    exact card_image_le
  let W := V.image (fun y => z-y)
  have cw : W.card = V.card := card_image_iff.mpr (by
    intro u _ v _ h
    exact sub_right_injective h)
  have h := card_union_add_card_inter U W
  have up := card_le_univ (U ∪ W)
  rw [ZMod.card] at up
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (U ∩ W).card by omega)
  obtain ⟨hu,hw⟩ := mem_inter.mp hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hv,eq⟩ := mem_image.mp hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact ⟨x,hx,y,hy,(eq_add_of_sub_eq eq).symm⟩

private lemma full (r : ℕ) (hr : 3 ≤ r) (a : ℕ) (ha : 1 < a)
    (B : Finset ℕ) (den : dense r a B) (t : ℕ) :
    ∃ g : Fin r → ℕ, (∀ i, g i ∈ B) ∧ (↑(∑ i, g i) : ZMod a) = ↑t := by
  induction a using Nat.strong_induction_on generalizing B t with
  | h a ih =>
    by_contra! free
    obtain ⟨d,m,hd,hm,rfl,eq⟩ := splitStep r a B hr ha den t free
    letI : NeZero m := ⟨by omega⟩
    have dl : d < d*m := by nlinarith
    have ml : m < d*m := by nlinarith
    obtain ⟨g,hg,eg⟩ := ih d dl hd B
      (fun e he ed => den e he (ed.trans (dvd_mul_right _ _))) t
    let p := fun i => g i % d
    have hp (i) : p i ∈ R B d := mem_image_of_mem _ (hg i)
    have base : (∑ i, p i) % d = t % d :=
      (Nat.ModEq.sum (s := univ) (f := p) (g := g) (n := d)
        (fun i _ => by simp [p,Nat.ModEq])).trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp eg)
    let z : ZMod m := ↑(t/d) - ↑((∑ i, p i)/d)
    suffices ∃ q : Fin r → ℕ, (∀ i, q i ∈ C B d (p i)) ∧ (↑(∑ i, q i) : ZMod m) = z by
      obtain ⟨q,hq,ez⟩ := this
      apply free (fun i => p i + d*q i)
      · intro i
        obtain ⟨b,hb,eb⟩ := mem_image.mp (hq i)
        obtain ⟨hb,hp'⟩ := mem_filter.mp hb
        rw [← eb,← hp',Nat.mod_add_div]
        exact hb
      · rw [sum_add_distrib,← mul_sum,ZMod.natCast_eq_natCast_iff]
        change _ % (d*m) = t % (d*m)
        rw [Nat.mod_mul,Nat.mod_mul (x := t),Nat.add_mul_mod_self_left,base,
          Nat.add_mul_div_left _ _ (by omega : 0 < d)]
        congr 2
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        rw [Nat.cast_add,ez]
        unfold z
        abel
    by_cases same : ∀ i j, p i = p j
    · let i : Fin r := ⟨0,by omega⟩
      have cd : dense r m (C B d (p i)) := by
        intro e he em
        have big := den (d*e) (by nlinarith) (Nat.mul_dvd_mul_left d em)
        have c := count B d e (by omega) {p i} ({p i} ×ˢ R (C B d (p i)) e) (by
          intro j hj v hv
          obtain rfl := mem_singleton.mp hj
          exact mem_product.mpr ⟨mem_singleton_self _,hv⟩)
        rw [card_product,card_singleton,one_mul] at c
        have k := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (hp i))
        rw [card_singleton] at k
        nlinarith only [big,Nat.mul_le_mul_left r c,congrArg (· * e) eq,
          congrArg (fun n => r*n*e) k]
      obtain ⟨q,hq,ez⟩ := ih m ml hm _ cd z.val
      exact ⟨q,fun j => by rw [same j i]; exact hq j,ez.trans (ZMod.natCast_zmod_val z)⟩
    push Not at same
    obtain ⟨i,j,ne⟩ := same
    have ij : i ≠ j := fun h => ne (congrArg p h)
    let U := R (C B d (p i)) m
    let V := R (C B d (p j)) m
    have big := den (d*m) ha (dvd_refl _)
    have c := count B d m (by omega) {p i,p j} (({p i} ×ˢ U) ∪ ({p j} ×ˢ V)) (by
      intro k hk v hv
      simp at hk
      rcases hk with rfl|rfl
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,hv⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _,hv⟩))
    have cc := c.trans (Nat.add_le_add_left (card_union_le _ _) _)
    simp only [card_product,card_singleton,one_mul] at cc
    have k := card_sdiff_add_card_eq_card (show ({p i,p j} : Finset ℕ) ⊆ R B d by
      intro l hl
      simp at hl
      rcases hl with rfl|rfl
      · exact hp i
      · exact hp j)
    rw [card_pair ne] at k
    have uv : m < U.card + V.card := by
      by_contra! h
      nlinarith only [big,Nat.mul_le_mul_left r cc,congrArg (· * m) eq,
        congrArg (fun n => r*n*m) k,Nat.mul_le_mul_left r h,hm,hr]
    let w := fun l => if l = i ∨ l = j then 0 else g l / d
    obtain ⟨x,hx,y,hy,ex⟩ := two _ _ uv (z - ↑(∑ l, w l))
    refine ⟨fun l => w l + (if i = l then x else 0) + (if j = l then y else 0),?_,?_⟩
    · intro l
      by_cases hi : i = l
      · subst l
        simpa [w,Ne.symm ij] using hx
      by_cases hj : j = l
      · subst l
        simpa [w,ij] using hy
      simp [w,hi,hj,Ne.symm hi,Ne.symm hj]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hg l,rfl⟩)
    · simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,Nat.cast_add]
      rw [add_assoc,ex]
      abel

end CyclicGrowth

theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R2.H1 := by
  intro r a B hr ha free
  by_contra! h
  obtain ⟨g,hg,e⟩ := CyclicGrowth.full r hr a ha B h 0
  exact free g hg ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using e))
