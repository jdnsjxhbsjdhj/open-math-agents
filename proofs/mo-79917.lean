import OMAStatements.S_mo_79917
import Mathlib

/-!
# Collapse at the first uncountable full limit of Cohen forcing
Source: https://mathoverflow.net/questions/79917/full-support-iteration-of-semiproper-forcings
Credit: @Cameron-Lyons

The Boolean values below allow arbitrary earlier names, including
the length of the finite string at each coordinate. Each natural
number n has an antichain predicting bit n at every coordinate,
with earlier names for the predictions. If every request sees more
than ℵ₁ compatible cells in some row, color cells by recursion.

Otherwise list the compatible cells in each row by ω₁. At stage a
use the first free bit n of the current condition to contradict
the first prediction not yet addressed in row n. This computation
is entirely in the earlier algebra. The actual cell selected in
row n can never have been addressed. Hence each slot used in that
row lies in a countable initial segment. The last section turns
this counting argument into Boolean values for a covering function.
-/

namespace OMA.S_mo_79917

open Set

noncomputable section

variable {K J B I : Type} [LinearOrder K] [LinearOrder J] [LinearOrder I]
  [CompleteBooleanAlgebra B] {p q b c : B} {C : K → Set B} {x l t : K → ℕ → B}
  {d : J → B} {k : J → K} {D : ℕ → K → B} {S : K → ℕ → K → B}

/-! ## Boolean regions -/

/-- To show p ≤ q it suffices that every nonzero part of p meets q. -/
theorem byPieces (h : ∀ z, z ≠ ⊥ → z ≤ p → ∃ y, y ≠ ⊥ ∧ y ≤ z ∧ y ≤ q) : p ≤ q := by
  by_contra e
  obtain ⟨y,hy,hyz,hyq⟩ := h _ (mt sdiff_eq_bot_iff.1 e) sdiff_le
  exact hy (bot_unique (disjoint_sdiff_self_left hyz hyq))

omit [LinearOrder I] in
theorem meet {f : I → B} (hp : p ≠ ⊥) (h : p ≤ ⨆ i, f i) :
    ∃ i, ∃ z : B, z ≠ ⊥ ∧ z ≤ p ∧ z ≤ f i := by
  have ⟨i,hi⟩ : ∃ i, p ⊓ f i ≠ ⊥ :=
    not_forall.1 fun e => hp (by rw [← inf_eq_left.2 h, inf_iSup_eq]; exact iSup_eq_bot.2 e)
  exact ⟨i,_,hi,inf_le_left,inf_le_right⟩

theorem same.shrink (h : same p b c) (e : q ≤ p) : same q b c := by
  unfold same at *
  rw [← inf_eq_left.2 e,inf_assoc,h,← inf_assoc]

theorem same.flip (h : same p b c) (h' : same p b cᶜ) : p = ⊥ := by
  have e := h.symm.trans h'
  rw [← sup_inf_inf_compl (x := p) (y := c),← e,sup_idem]
  exact bot_unique (disjoint_compl_right inf_le_right (e.trans_le inf_le_right))

omit [LinearOrder I] in
/-- On a piece of a disjoint family, a glued value reads as that piece's value. -/
theorem readPiece (s h : I → B) (hs : Pairwise (fun i j => Disjoint (s i) (s j)))
    {z : B} {b : I} (hz : z ≤ s b) : same z (⨆ j, s j ⊓ h j) (h b) := by
  refine le_antisymm ((inf_iSup_eq z _).trans_le (iSup_le fun i => ?_))
    (le_inf inf_le_left ((inf_le_inf_right _ hz).trans (le_iSup (fun i => s i ⊓ h i) b)))
  rcases eq_or_ne b i with rfl | e
  · exact inf_le_inf_left z inf_le_right
  exact ((hs e).mono hz inf_le_left).le_bot.trans bot_le

/-! ## Mixing bits from earlier stages -/

theorem earlier.neg (h : earlier C) {a : K} {z : B} (hz : z ∈ C a) :
    zᶜ ∈ C a := (h.2 a).2.2.1 _ hz

theorem earlier.both (h : earlier C) {a : K} {z w : B} (hz : z ∈ C a)
    (hw : w ∈ C a) : z ⊓ w ∈ C a := ((h.2 a).2.2.2.1 _ hz _ hw).1

theorem earlier.any (h : earlier C) {a : K} {I : Type} {f : I → B}
    (hs : ∀ i, f i ∈ C a) : (⨆ i, f i) ∈ C a := (h.2 a).2.2.2.2 _ _ hs

/-- b on u and c off u, glued over the two pieces u and uᶜ. -/
def blend (u b c : B) := ⨆ j : Bool, cond j u uᶜ ⊓ cond j b c

theorem earlier.mix (h : earlier C) {a : K} {u b c : B} (hu : u ∈ C a)
    (hb : b ∈ C a) (hc : c ∈ C a) : blend u b c ∈ C a :=
  h.any fun j => j.casesOn (h.both (h.neg hu) hc) (h.both hu hb)

theorem swapBit {u b c z : B} (h : z ≤ u) : same z (blend u b c) b :=
  readPiece _ _ (pairwise_disjoint_on_bool.2 disjoint_compl_right) (b := true) h

theorem keepBit {u b c z : B} (h : Disjoint z u) : same z (blend u b c) c :=
  readPiece _ _ (pairwise_disjoint_on_bool.2 disjoint_compl_right) (b := false)
    (le_compl_iff_disjoint_right.2 h)

/-! ## Length names, padding and simultaneous one-bit extension -/

def move (m : ℕ) (l : K → ℕ → B) : K → ℕ → B :=
  fun a n => if m ≤ n then l a (n-m) else ⊥

omit [LinearOrder K] in
theorem moved (l : K → ℕ → B) (a : K) (n m : ℕ) :
    move m l a (m+n) = l a n := by simp [move]

theorem shiftLegal (hc : earlier C) (h : legal C l t) (m : ℕ) : legal C (move m l) t := by
  refine ⟨fun a => ⟨top_unique ((h.1 a).1.ge.trans (iSup_le fun n =>
    (moved l a n m).ge.trans (le_iSup (move m l a) _))),fun i j hij => ?_⟩,fun a n => ?_,h.2.2⟩
  · dsimp only [move]
    split_ifs <;> first | exact (h.1 a).2 (by omega) | simp
  · unfold move
    split
    exacts [h.2.1 a _,(hc.2 a).2.1]

omit [LinearOrder K] in
theorem unpad {m : ℕ} (h : fits x (move m l) t p) : fits x l t p :=
  fun a n i hi => moved l a n m ▸ h a (m+n) i (by omega)

theorem predictRow (hc : earlier C) (hf : fullLimit C x)
    (u : B) (hu : u ≠ ⊥) (n : ℕ) :
    ∃ f : K → B, (∀ a, f a ∈ C a) ∧ ∃ p : B, p ≠ ⊥ ∧ p ≤ u ∧
      ∀ a, same p (x a n) (f a) := by
  obtain ⟨l,t,hl,ht⟩ := hf.2 u hu
  obtain ⟨p,hp,e⟩ := hf.1 _ _ (shiftLegal hc hl (n+1))
  refine ⟨fun a => t a n,fun a => hl.2.2 a n,p,hp,ht _ (unpad e),fun a => ?_⟩
  unfold same
  rw [← inf_top_eq p,← (hl.1 a).1,inf_iSup_eq,iSup_inf_eq,iSup_inf_eq]
  exact iSup_congr fun m => moved l a m (n+1) ▸ e a (n+1+m) n (by omega)

theorem appendBits (hc : earlier C) (hf : fullLimit C x)
    (hl : legal C l t) (f : K → ℕ → B) (he : ∀ a i, f a i ∈ C a) :
    ∃ p, p ≠ ⊥ ∧ fits x l t p ∧ ∀ a n, same (p ⊓ l a n) (x a n) (f a n) := by
  obtain ⟨p,hp,hq⟩ := hf.1 _ (fun a i => blend (l a i) (f a i) (t a i))
    (shiftLegal hc ⟨hl.1,hl.2.1,fun a i => hc.mix (hl.2.1 a i) (he a i) (hl.2.2 a i)⟩ 1)
  exact ⟨p,hp,fun a n i hi => (unpad hq a n i hi).trans
    (keepBit (((hl.1 a).2 hi.ne').mono_left inf_le_right)),
    fun a n => (moved l a n 1 ▸ hq a (1+n) n (by omega)).trans (swapBit inf_le_right)⟩

/-! ## Selecting the first available cell -/

def firstCell (f : I → B) (i : I) := f i ⊓ (⨆ j : Iio i, f j)ᶜ

theorem cellDisjoint (f : I → B) :
    Pairwise (fun i j => Disjoint (firstCell f i) (firstCell f j)) :=
  (pairwise_disjoint_on (firstCell f)).2 fun i j h => (disjoint_compl_right.mono_left
    (inf_le_left.trans (le_iSup (fun k : Iio j => f k) ⟨i,h⟩))).mono_right inf_le_right

theorem locate (hw : WellFounded ((· < ·) : I → I → Prop))
    {f : I → B} (hp : p ≠ ⊥) (i : I) (hi : p ≤ f i) :
    ∃ j, j ≤ i ∧ ∃ z : B, z ≠ ⊥ ∧ z ≤ p ∧ z ≤ firstCell f j := by
  have h : p ⊓ f i ≠ ⊥ := (inf_eq_left.2 hi).trans_ne hp
  obtain ⟨j,hj,hmin⟩ := hw.has_min {j | p ⊓ f j ≠ ⊥} ⟨i,h⟩
  exact ⟨j,not_lt.1 (hmin i h),p ⊓ f j,hj,inf_le_left,le_inf inf_le_right
    (inf_le_left.trans (le_compl_iff_disjoint_right.2 (disjoint_iSup_iff.2 fun k =>
      disjoint_iff.2 (of_not_not fun e => hmin k.1 e k.2))))⟩

theorem pickFirst (hw : WellFounded ((· < ·) : I → I → Prop)) (f : I → B)
    (e : p ≤ ⨆ i, f i) : p ≤ ⨆ i, firstCell f i := by
  refine byPieces fun z hz hzp => ?_
  obtain ⟨i,y,hy,hyz,hyi⟩ := meet hz (hzp.trans e)
  obtain ⟨j,_,v,hv,hvy,hvj⟩ := locate hw hy i hyi
  exact ⟨v,hv,hvy.trans hyz,hvj.trans (le_iSup _ j)⟩

/-! ## A maximal antichain of predictions for each row -/

def forecasting (C : K → Set B) (x : K → ℕ → B)
    (A : ℕ → J → B) (g : ℕ → J → K → B) :=
  (∀ n, partitionB (A n)) ∧ (∀ n j a, g n j a ∈ C a) ∧
  ∀ n j a, same (A n j) (x a n) (g n j a)

theorem forecasts (hn : Nonempty K) (hc : earlier C) (hf : fullLimit C x)
    (h : requests d k) :
    ∃ A : ℕ → J → B, ∃ g, forecasting C x A g := by
  choose g hg w hw hw' he using fun n j => predictRow hc hf (d j) (h.2.2.1 j) n
  refine ⟨fun n => firstCell (w n),g,fun n => ⟨top_unique (pickFirst h.1 _
    (byPieces fun z hz _ => ?_)),cellDisjoint _⟩,hg,fun n j a => (he n j a).shrink inf_le_left⟩
  obtain ⟨j,hj,_⟩ := h.2.2.2 z hz hn.some
  exact ⟨w n j,hw n j,(hw' n j).trans hj,le_iSup (w n) j⟩

/-! ## The case with many compatible cells, colored by the target ordinals -/

def widely (A : ℕ → J → B) (K : Type) (p : B) :=
  ∃ n, ∀ f : K → J, ∃ j, p ⊓ A n j ≠ ⊥ ∧ j ∉ range f

omit [LinearOrder K] in
theorem many {A : ℕ → J → B} (ha : ∀ n, partitionB (A n)) (h : requests d k)
    {u : B} (hw : ∀ j, d j ≤ u → widely A K (d j)) : collapse K u := by
  have aux (j : J) (v : ∀ i, i < j → ℕ × J) :
      ∃ w : ℕ × J, d j ≤ u →
        d j ⊓ A w.1 w.2 ≠ ⊥ ∧ ∀ i (hi : i < j), w.2 ≠ (v i hi).2 := by
    by_cases he : d j ≤ u
    · obtain ⟨f,hf⟩ := h.2.1 j
      obtain ⟨n,hn⟩ := hw j he
      obtain ⟨t,ht,ht'⟩ := hn fun z => if h : f z < j then (v _ h).2 else j
      refine ⟨(n,t),fun _ => ⟨ht,fun i hi e => ht' ?_⟩⟩
      obtain ⟨z,rfl⟩ := hf hi
      exact ⟨z,(dif_pos hi).trans e.symm⟩
    exact ⟨(0,j),fun h => (he h).elim⟩
  choose F hF using aux
  let a := h.1.fix (C := fun _ => ℕ × J) F
  have he (j : J) (hj : d j ≤ u) :
      d j ⊓ A (a j).1 (a j).2 ≠ ⊥ ∧ ∀ i < j, (a j).2 ≠ (a i).2 := by
    rw [show a j = _ from h.1.fix_eq _ j]
    exact hF j _ hj
  let T (n : ℕ) (b : K) := {j | d j ≤ u ∧ (a j).1 = n ∧ k j = b}
  refine ⟨fun n b => ⨆ j : T n b, A n (a j).2,fun n b c hbc => iSup_disjoint_iff.2 fun i =>
    disjoint_iSup_iff.2 fun j => (ha n).2 fun e => hbc ?_,fun b => byPieces fun z hz hzu => ?_⟩
  · rw [← i.2.2.2,← j.2.2.2]
    exact congrArg k (le_antisymm (not_lt.1 fun hl => (he i i.2.1).2 j hl e)
      (not_lt.1 fun hl => (he j j.2.1).2 i hl e.symm))
  obtain ⟨j,hj,hk⟩ := h.2.2.2 z hz b
  exact ⟨_,(he j (hj.trans hzu)).1,inf_le_left.trans hj,inf_le_right.trans
    (le_iSup_of_le (a j).1 (le_iSup_of_le ⟨j,hj.trans hzu,rfl,hk⟩ le_rfl))⟩

/-! ## First unused slots along the iteration -/

def unused (S : K → ℕ → K → B) (a : K) (n : ℕ) (b : K) :=
  (⨆ i : Iio a, S i n b)ᶜ

def orderedSlots (l : K → ℕ → B) (S : K → ℕ → K → B) :=
  ∀ a n b, S a n b = l a n ⊓ firstCell (unused S a n) b

theorem schedule (hk : firstUncountable K) (hc : earlier C) (hl : legal C l t) :
    ∃ S, orderedSlots l S ∧ ∀ a n b, S a n b ∈ C a := by
  let S := hk.1.fix (C := fun _ => ℕ → K → B) fun a r n b =>
    l a n ⊓ firstCell (fun j => (⨆ i : Iio a, r i i.2 n j)ᶜ) b
  have e : orderedSlots l S := fun a n b => by
    rw [show S a = _ from hk.1.fix_eq _ a]
    rfl
  refine ⟨S,e,fun a => ?_⟩
  induction a using hk.1.induction with
  | h a ih =>
    intro n b
    have u (j : K) : unused S a n j ∈ C a :=
      hc.neg (hc.any fun i : Iio a => hc.1 i.2.le (ih i i.2 n j))
    rw [e a n b]
    exact hc.both (hl.2.1 a n) (hc.both (u b) (hc.neg (hc.any fun i : Iio b => u i)))

theorem orderedSlots.once (h : orderedSlots l S) (n : ℕ) (b : K) :
    Pairwise (fun a a' => Disjoint (S a n b) (S a' n b)) :=
  (pairwise_disjoint_on fun a => S a n b).2 fun a a' he => (disjoint_compl_right.mono_left
    (le_iSup (fun i : Iio a' => S i n b) ⟨a,he⟩)).mono_right
      ((h a' n b).trans_le (inf_le_right.trans inf_le_left))

theorem orderedSlots.unique (h : orderedSlots l S) (a : K) (n : ℕ) :
    Pairwise (fun i j => Disjoint (S a n i) (S a n j)) := by
  intro i j hne
  rw [h a n i,h a n j]
  exact (cellDisjoint _ hne).mono inf_le_right inf_le_right

/-! ## Refuting the allotted prediction by the first free bit -/

omit [LinearOrder J] in
theorem defeat {A : ℕ → J → B} {g : ℕ → J → K → B}
    (hc : earlier C) (hf : fullLimit C x) (hg : forecasting C x A g)
    (hl : legal C l t) (hs : orderedSlots l S)
    (ht : ∀ a n b, S a n b ∈ C a) (f : ℕ → K → J) :
    ∃ p, p ≠ ⊥ ∧ fits x l t p ∧
      ∀ n b a, Disjoint (p ⊓ A n (f n b)) (S a n b) := by
  obtain ⟨p,hp,hfit,he⟩ := appendBits hc hf hl (fun a n => ⨆ b, S a n b ⊓ (g n (f n b) a)ᶜ)
    fun a n => hc.any fun b => hc.both (ht a n b) (hc.neg (hg.2.1 n (f n b) a))
  refine ⟨p,hp,hfit,fun n b a => disjoint_iff.2
    (((hg.2.2 n (f n b) a).shrink (inf_le_left.trans inf_le_right)).flip ?_)⟩
  exact ((he a n).shrink (le_inf (inf_le_left.trans inf_le_left)
    (inf_le_right.trans ((hs a n b).trans_le inf_le_left)))).trans
      (readPiece _ _ (hs.unique a n) inf_le_right)

/-! ## The case of short lists and the explicit countable cover -/

omit [LinearOrder J] in
theorem shortList {A : ℕ → J → B} (ha : ∀ n, partitionB (A n))
    (hk : firstUncountable K) (hs : ¬widely A K p) :
    ∃ f : ℕ → K → J, ∃ D : ℕ → K → B,
      (∀ n, Pairwise (fun i j => Disjoint (D n i) (D n j))) ∧
      (∀ n b, D n b ≤ A n (f n b)) ∧ ∀ n, p ≤ ⨆ b, D n b := by
  unfold widely at hs
  push Not at hs
  choose f hf using hs
  refine ⟨f,fun n => firstCell fun b => A n (f n b),fun n => cellDisjoint _,
    fun _ _ => inf_le_left,fun n => pickFirst hk.1 _ (byPieces fun z hz hzp => ?_)⟩
  obtain ⟨j,y,hy,hyz,hyj⟩ := meet hz (le_top.trans (ha n).1.ge)
  obtain ⟨b,rfl⟩ := hf n j fun e => hy (bot_unique ((le_inf (hyz.trans hzp) hyj).trans e.le))
  exact ⟨y,hy,hyz,hyj.trans (le_iSup (fun b => A n (f n b)) b)⟩

def address (D : ℕ → K → B) (S : K → ℕ → K → B) (s : K → ℕ → K)
    (j : ℕ) (a : K) : B :=
  ⨆ b, D (Nat.unpair j).1 b ⊓ S a (Nat.unpair j).1 (s b (Nat.unpair j).2)

theorem separate (hd : ∀ n, Pairwise (fun i j => Disjoint (D n i) (D n j)))
    (hs : orderedSlots l S) (s : K → ℕ → K) (j : ℕ) :
    Pairwise (fun a b => Disjoint (address D S s j a) (address D S s j b)) := by
  intro a b hab
  refine iSup_disjoint_iff.2 fun c => disjoint_iSup_iff.2 fun e => ?_
  rcases eq_or_ne c e with rfl | h
  · exact (hs.once _ _ hab).mono inf_le_right inf_le_right
  exact (hd _ h).mono inf_le_left inf_le_left

theorem numberSlots (hk : firstUncountable K) (hl : legal C l t)
    (hs : orderedSlots l S) (hd : ∀ n, Pairwise (fun i j => Disjoint (D n i) (D n j)))
    (hcov : ∀ n, p ≤ ⨆ b, D n b)
    (hfree : ∀ n b a, Disjoint (p ⊓ D n b) (S a n b)) : collapse K p := by
  choose s he using fun b => (hk.2.1 b).exists_eq_range ⟨b,le_rfl⟩
  refine ⟨address D S s,separate hd hs s,fun a => byPieces fun z hz hzp => ?_⟩
  obtain ⟨n,y,hy,hyz,hyn⟩ := meet hz (le_top.trans (hl.1 a).1.ge)
  obtain ⟨b,w,hw,hwy,hwb⟩ := meet hy ((hyz.trans hzp).trans (hcov n))
  obtain ⟨i,hi,v,hv,hvw,hvi⟩ := locate hk.1 (f := unused S a n) hw b (le_compl_iff_disjoint_right.2
    (disjoint_iSup_iff.2 fun i => (hfree n b _).mono_left (le_inf (hwy.trans (hyz.trans hzp)) hwb)))
  obtain ⟨m,rfl⟩ := (he b).subset hi
  refine ⟨v,hv,hvw.trans (hwy.trans hyz),le_iSup_of_le (Nat.pair n m) ?_⟩
  rw [address,Nat.unpair_pair]
  exact le_iSup_of_le b (le_inf (hvw.trans hwb)
    ((le_inf (hvw.trans (hwy.trans hyn)) hvi).trans_eq (hs a n _).symm))

end

end OMA.S_mo_79917

open OMA.S_mo_79917 in
theorem OMA.solution : type_of% @OMA.S_mo_79917.main := by
  intro K J B _ _ _ _ C x d k hk hc hf hr u hu
  obtain ⟨A,g,hg⟩ := forecasts (not_isEmpty_iff.1 fun _ => hk.2.2 Set.countable_univ) hc hf hr
  by_cases h : ∀ j, d j ≤ u → widely A K (d j)
  · exact ⟨u,hu,le_rfl,many hg.1 hr h⟩
  push Not at h
  obtain ⟨j,hj,hs⟩ := h
  obtain ⟨f,D,hd,he,hcov⟩ := shortList hg.1 hk hs
  obtain ⟨l,t,hl,hfit⟩ := hf.2 (d j) (hr.2.2.1 j)
  obtain ⟨S,hS,ht⟩ := schedule hk hc hl
  obtain ⟨p,hp,hp',hdef⟩ := defeat hc hf hg hl hS ht f
  have pd := hfit p hp'
  exact ⟨p,hp,pd.trans hj,numberSlots hk hl hS hd (fun n => pd.trans (hcov n))
    fun n b a => (hdef n b a).mono_left (inf_le_inf_left p (he n b))⟩
