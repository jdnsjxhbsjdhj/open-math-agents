import OMAStatements.S_mo_281548
import Mathlib

open OMA.S_mo_281548
namespace OMA_Helpers
noncomputable section
open Classical

def toP {α : Type} {β : α → Type} : WType β → PSet.{0}
  | ⟨a, f⟩ => ⟨β a, fun i => toP (f i)⟩

variable {α : Type} {β : α → Type}

abbrev Car (β : α → Type) : Type := Quot (fun s t : WType β => ZFSet.mk (toP s) = ZFSet.mk (toP t))
def cz : Car β → ZFSet.{0} := Quot.lift (fun t => ZFSet.mk (toP t)) (fun _ _ h => h)
def cmem (x y : Car β) : Prop := cz x ∈ cz y

lemma cz_inj : Function.Injective (cz (β := β)) := by
  intro x y h
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

lemma mem_mk (a : α) (f : β a → WType β) (z : Car β) :
    cmem z (Quot.mk _ ⟨a, f⟩) ↔ ∃ i, z = Quot.mk _ (f i) := by
  induction z using Quot.ind with
  | mk t =>
  show ZFSet.mk (toP t) ∈ ZFSet.mk (PSet.mk (β a) (fun i => toP (f i))) ↔ _
  rw [ZFSet.mk_mem_iff, PSet.mem_def]
  apply exists_congr
  intro i
  exact ⟨fun h => cz_inj (β := β) (ZFSet.sound h), fun h => ZFSet.exact (congrArg (cz (β := β)) h)⟩

lemma elRange (x : Car β) : ∃ a, ∃ g : β a → Car β, ∀ z, cmem z x ↔ z ∈ Set.range g := by
  induction x using Quot.ind with
  | mk t =>
  obtain ⟨a, f⟩ := t
  refine ⟨a, fun i => Quot.mk _ (f i), fun z => ?_⟩
  rw [mem_mk]
  exact exists_congr fun i => eq_comm

lemma realize' (a : α) (g : β a → Car β) : ∃ x, ∀ z, cmem z x ↔ z ∈ Set.range g := by
  refine ⟨Quot.mk _ ⟨a, fun i => (g i).out⟩, fun z => ?_⟩
  rw [mem_mk]
  exact exists_congr fun i => by rw [Quot.out_eq, eq_comm]

lemma memRange (x : Car β) (z : ZFSet.{0}) (hz : z ∈ cz x) : ∃ w : Car β, cz w = z := by
  induction x using Quot.ind with
  | mk t =>
  obtain ⟨a, f⟩ := t
  induction z using Quotient.inductionOn with
  | h w =>
  change ZFSet.mk w ∈ ZFSet.mk (PSet.mk (β a) (fun i => toP (f i))) at hz
  rw [ZFSet.mk_mem_iff, PSet.mem_def] at hz
  obtain ⟨i, hi⟩ := hz
  exact ⟨Quot.mk _ (f i), (ZFSet.sound hi).symm⟩

lemma hel (G : Set (Car β) → Prop) (hrg : ∀ a (g : β a → Car β), G (Set.range g)) (y : Car β) :
    G {z | cmem z y} := by
  obtain ⟨c, g, hg⟩ := elRange y
  have : {z | cmem z y} = Set.range g := Set.ext hg
  rw [this]; exact hrg c g

def mkM (G : Set (Car β) → Prop)
    (hr : ∀ S, G S → ∃ a, ∃ g : β a → Car β, Set.range g = S)
    (hrg : ∀ a (g : β a → Car β), G (Set.range g))
    (hsub : ∀ S T, S ⊆ T → G T → G S)
    (himg : ∀ S (g : Car β → Car β), G S → G (g '' S))
    (hpair : ∀ a b, G {a, b}) (hemp : G ∅)
    (hun : ∀ S (T : Car β → Set (Car β)), G S → (∀ s, G (T s)) → G (⋃ s ∈ S, T s)) :
    KPModel where
  Carrier := Car β
  mem := cmem
  ext x y h := by
    apply cz_inj
    ext z
    constructor
    · intro hz
      obtain ⟨w, rfl⟩ := memRange x z hz
      exact (h w).1 hz
    · intro hz
      obtain ⟨w, rfl⟩ := memRange y z hz
      exact (h w).2 hz
  empty_ax := by
    obtain ⟨a, g, hg⟩ := hr _ hemp
    obtain ⟨x, hx⟩ := realize' a g
    exact ⟨x, fun z h => by simpa [hg] using (hx z).1 h⟩
  pair_ax a b := by
    obtain ⟨c, g, hg⟩ := hr _ (hpair a b)
    obtain ⟨x, hx⟩ := realize' c g
    exact ⟨x, fun z => by rw [hx, hg]; simp⟩
  union_ax a := by
    obtain ⟨c, g, hg⟩ := hr _ (hun {y | cmem y a} (fun y => {z | cmem z y})
      (hel G hrg a) (hel G hrg))
    obtain ⟨x, hx⟩ := realize' c g
    exact ⟨x, fun z => by rw [hx, hg]; simp⟩
  delta0_sep φ _ a ρ := by
    obtain ⟨c, g, hg⟩ := hr {z | cmem z a ∧ SatSet cmem (extEnv ρ z) φ}
      (hsub _ _ (fun z h => h.1) (hel G hrg a))
    obtain ⟨x, hx⟩ := realize' c g
    exact ⟨x, fun z => by rw [hx, hg]; rfl⟩
  delta0_coll φ _ a ρ h := by
    let k : Car β → Car β := fun x => if hx : cmem x a then (h x hx).choose else x
    obtain ⟨c, g, hg⟩ := hr _ (himg {z | cmem z a} k (hel G hrg a))
    obtain ⟨b, hb⟩ := realize' c g
    refine ⟨b, fun x hx => ⟨k x, ?_, ?_⟩⟩
    · rw [hb, hg]; exact ⟨x, hx, rfl⟩
    · simp only [k, dif_pos hx]; exact (h x hx).choose_spec
  wf := InvImage.wf cz ZFSet.mem_wf

def MF : KPModel := mkM (β := Fin) Set.Finite
  (fun S hS => by
    have := hS.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
    exact ⟨n, fun i => (e.symm i).1, by
      ext z; constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hz; exact ⟨e ⟨z, hz⟩, by simp⟩⟩)
  (fun _ g => Set.finite_range g) (fun _ _ h hT => hT.subset h) (fun _ g h => h.image g)
  (fun a b => by simp) Set.finite_empty (fun S T hS hT => hS.biUnion fun s _ => hT s)

lemma cntRange (S : Set (Car (fun p : ℕ → Prop => {n // p n}))) (hS : S.Countable) :
    ∃ a : ℕ → Prop, ∃ g : {n // a n} → Car (fun p : ℕ → Prop => {n // p n}), Set.range g = S := by
  have := hS.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat S
  refine ⟨fun n => ∃ s : S, e s = n, fun i => i.2.choose.1, ?_⟩
  ext z; constructor
  · rintro ⟨i, rfl⟩; exact i.2.choose.2
  · intro hz
    refine ⟨⟨e ⟨z, hz⟩, ⟨z, hz⟩, rfl⟩, ?_⟩
    have := (⟨⟨z, hz⟩, rfl⟩ : ∃ s : S, e s = e ⟨z, hz⟩).choose_spec
    exact congrArg Subtype.val (he this)

def MC : KPModel := mkM (β := fun p : ℕ → Prop => {n // p n}) Set.Countable cntRange
  (fun _ g => Set.countable_range g) (fun _ _ h hT => hT.mono h) (fun _ g h => h.image g)
  (fun a b => by simp) Set.countable_empty (fun S T hS hT => hS.biUnion fun s _ => hT s)

lemma MF_el (x : MF.Carrier) : {z | MF.mem z x}.Finite :=
  hel (β := Fin) Set.Finite (fun _ g => Set.finite_range g) x

lemma MC_real (S : Set MC.Carrier) (hS : S.Countable) :
    ∃ x : MC.Carrier, ∀ z, MC.mem z x ↔ z ∈ S := by
  obtain ⟨a, g, hg⟩ := cntRange S hS
  obtain ⟨x, hx⟩ := realize' a g
  subst hg
  exact ⟨x, hx⟩

end

noncomputable section
open Classical

variable {M : KPModel}
abbrev el (M : KPModel) (x : M.Carrier) : Set M.Carrier := {z | M.mem z x}

def nilS (M : KPModel) := M.empty_ax.choose
lemma nilE (M : KPModel) : IsEmpty M (nilS M) := M.empty_ax.choose_spec
def pair (M : KPModel) (x y : M.Carrier) := (M.pair_ax x y).choose
lemma pairE (x y : M.Carrier) : ∀ z, M.mem z (pair M x y) ↔ z = x ∨ z = y := (M.pair_ax x y).choose_spec
def un (M : KPModel) (x : M.Carrier) := (M.union_ax x).choose
lemma unE (x z : M.Carrier) : M.mem z (un M x) ↔ ∃ y, M.mem y x ∧ M.mem z y :=
  (M.union_ax x).choose_spec z
def addS (M : KPModel) (x y : M.Carrier) := un M (pair M x (pair M y y))
lemma addE (x y z : M.Carrier) : M.mem z (addS M x y) ↔ M.mem z x ∨ z = y := by
  simp only [addS, unE, pairE, or_and_right, exists_or, exists_eq_left, or_self]
def kp (M : KPModel) (x y : M.Carrier) := pair M (pair M x x) (pair M x y)
lemma kpE (x y : M.Carrier) : IsKPair M (kp M x y) x y :=
  ⟨_, _, fun z => (pairE x x z).trans or_self_iff, pairE x y, pairE _ _⟩

lemma coords {p a b c d : M.Carrier} (h : IsKPair M p a b) (g : IsKPair M p c d) :
    a = c ∧ b = d := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨u,v,hu,hv,hq⟩ := g
  have := hp s
  have := hp t
  have := hq v
  have := hu c
  have := hv c
  have := ht b
  have := hv d
  unfold IsSing at hs hu
  unfold IsPair at ht hp hv hq
  grind

lemma realize {s : Set M.Carrier} (hs : s.Finite) :
    ∃ a : M.Carrier, ∀ z, M.mem z a ↔ z ∈ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨nilS M, fun z => iff_of_false (nilE M z) id⟩
  | @insert a s _ _ ih =>
    obtain ⟨x,h⟩ := ih
    exact ⟨addS M x a, fun z => (addE _ _ _).trans ((or_congr (h z) Iff.rfl).trans or_comm)⟩

lemma irr (x : M.Carrier) : ¬ M.mem x x := M.wf.irrefl.irrefl x

def num (M : KPModel) : ℕ → M.Carrier
  | 0 => nilS M
  | n+1 => addS M (num M n) (num M n)

lemma numE (M : KPModel) (n : ℕ) (x : M.Carrier) :
    M.mem x (num M n) ↔ ∃ i < n, num M i = x := by
  induction n with
  | zero => simp [num, nilE M x]
  | succ n ih =>
    rw [num, addE, ih]
    constructor
    · rintro (⟨i,h,rfl⟩|rfl)
      · exact ⟨i,by omega,rfl⟩
      · exact ⟨n,by omega,rfl⟩
    · rintro ⟨i,h,rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
      · exact .inl ⟨i,h,rfl⟩
      · exact .inr rfl

lemma ltMem (M : KPModel) {i j : ℕ} (h : i < j) : M.mem (num M i) (num M j) :=
  (numE M _ _).mpr ⟨i,h,rfl⟩

lemma numInj (M : KPModel) : Function.Injective (num M) := by
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · have h := ltMem M l
    rw [e] at h
    exact (irr _ h).elim
  · exact l
  · have h := ltMem M l
    rw [e] at h
    exact (irr _ h).elim

lemma numFin (M : KPModel) (n : ℕ) : IsFinOrd M (num M n) := by
  have tr : ∀ i, IsTrans M (num M i) := by
    intro i y z hy hz
    obtain ⟨j,l,rfl⟩ := (numE M _ _).mp hy
    obtain ⟨k,s,rfl⟩ := (numE M _ _).mp hz
    exact ltMem M (s.trans l)
  have st : ∀ i, IsEmpty M (num M i) ∨ IsSucc M (num M i) := by
    rintro (_|i)
    · exact .inl (nilE M)
    · exact .inr ⟨num M i, ltMem M (Nat.lt_succ_self _), addE _ _⟩
  refine ⟨⟨tr n, ?_⟩, st n, ?_⟩ <;> intro y hy <;>
    obtain ⟨i,_,rfl⟩ := (numE M _ _).mp hy
  · exact tr i
  · exact st i

lemma finNum {x : M.Carrier} (h : IsFinOrd M x) : ∃ n, num M n = x := by
  induction x using M.wf.induction with
  | h x ih =>
    rcases h.2.1 with e|⟨y,hy,s⟩
    · exact ⟨0,M.ext _ _ fun z => iff_of_false (nilE M z) (e z)⟩
    have sub := fun z hz => h.1.1 y z hy hz
    obtain ⟨i,rfl⟩ := ih y hy ⟨⟨h.1.2 y hy, fun z hz => h.1.2 z (sub z hz)⟩,
      h.2.2 y hy, fun z hz => h.2.2 z (sub z hz)⟩
    exact ⟨i+1, M.ext _ _ fun z => (addE _ _ z).trans (s z).symm⟩

def enumN (M : KPModel) (n : ℕ) : Fin n ≃ ↥(el M (num M n)) :=
  Equiv.ofBijective (fun i => ⟨num M i, ltMem M i.isLt⟩) (by
    constructor
    · exact fun _ _ e => Fin.ext (numInj M (congrArg Subtype.val e))
    · intro z
      obtain ⟨i,h,e⟩ := (numE M _ _).mp z.property
      exact ⟨⟨i,h⟩,Subtype.ext e⟩)

def Hits (M : KPModel) (f a b : M.Carrier) :=
  ∀ y, M.mem y b → ∃ x p, M.mem x a ∧ M.mem p f ∧ IsKPair M p x y

lemma external {a b f : M.Carrier} (h : IsInj M f a b) :
    ∃ g : ↥(el M a) ↪ ↥(el M b), Hits M f a b → Function.Surjective g := by
  have ht (x : el M a) : ∃ y : el M b, ∃ p, M.mem p f ∧ IsKPair M p x y := by
    obtain ⟨y,p,hb,hp,k⟩ := h.2.1 _ x.property
    exact ⟨⟨y,hb⟩,p,hp,k⟩
  choose g p hp k using ht
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y e
    have kx := k x
    rw [e] at kx
    exact Subtype.ext (h.2.2.2 _ _ _ _ _ x.property y.property (g y).property
      (hp x) (hp y) kx (k y))
  · intro s y
    obtain ⟨x,q,hx,hq,l⟩ := s _ y.property
    let u : el M a := ⟨x,hx⟩
    exact ⟨u,Subtype.ext (h.2.2.1 _ _ _ _ _ hx (g u).property y.property
      (hp u) hq (k u) l)⟩

lemma internal {a b : M.Carrier} (ha : (el M a).Finite) (g : ↥(el M a) ↪ ↥(el M b)) :
    ∃ f, IsInj M f a b ∧ (Function.Surjective g → Hits M f a b) := by
  let _ := ha.fintype
  obtain ⟨f,hf⟩ := realize (M := M) (Set.finite_range fun x : el M a => kp M x (g x))
  have spec (x : el M a) : M.mem (kp M x (g x)) f := (hf _).mpr ⟨x,rfl⟩
  have uniq {p x y} (hp : M.mem p f) (k : IsKPair M p x y) (hx : M.mem x a) :
      y = (g ⟨x,hx⟩).val := by
    obtain ⟨u,rfl⟩ := (hf _).mp hp
    obtain ⟨rfl,rfl⟩ := coords (kpE _ _) k
    rfl
  refine ⟨f,⟨?_,?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,rfl⟩ := (hf _).mp hp
    exact ⟨_,_,x.property,(g x).property,kpE _ _⟩
  · intro x hx
    let u : el M a := ⟨x,hx⟩
    exact ⟨_,_,(g u).property,spec u,kpE _ _⟩
  · intro x y z p q hx _ _ hp hq k l
    exact (uniq hp k hx).trans (uniq hq l hx).symm
  · intro x y z p q hx hy _ hp hq k l
    exact congrArg Subtype.val (g.injective (Subtype.ext ((uniq hp k hx).symm.trans (uniq hq l hy))))
  · intro s y hy
    obtain ⟨x,e⟩ := s ⟨y,hy⟩
    exact ⟨_,_,x.property,spec x,by rw [← show (g x).val = y from congrArg Subtype.val e]; exact kpE _ _⟩

lemma finiteIff (x : M.Carrier) : IsFinite M x ↔ (el M x).Finite := by
  constructor
  · rintro ⟨n,f,hn,hi,hs⟩
    obtain ⟨k,rfl⟩ := finNum hn
    obtain ⟨g,hg⟩ := external hi
    exact Finite.of_surjective (g ∘ enumN M k) ((hg hs).comp (enumN M k).surjective)
  · intro h
    let _ := h.fintype
    let e := (enumN M _).symm.trans (Fintype.equivFin ↥(el M x)).symm
    obtain ⟨f,u,v⟩ := internal (M := M) (a := num M _) (b := x)
      (Set.finite_coe_iff.mp (Finite.of_surjective _ (enumN M _).surjective)) e.toEmbedding
    exact ⟨_,f,numFin M _,u,v e.surjective⟩

lemma subs {s : Set M.Carrier} (h : s.Finite) :
    {x : M.Carrier | el M x ⊆ s}.Finite := by
  have inj : Function.Injective (el M) := fun x y e =>
    M.ext x y fun z => Set.ext_iff.mp e z
  exact h.powerset.preimage inj.injOn

lemma power (x : M.Carrier) (h : IsFinite M x) : ∃ p, IsPowerSet M x p ∧ IsFinite M p := by
  have f := subs ((finiteIff _).mp h)
  obtain ⟨p,hp⟩ := realize f
  refine ⟨p,fun y => (hp y).trans ?_,(finiteIff _).mpr (f.subset fun y hy => (hp y).mp hy)⟩
  exact ⟨fun g z => @g z, fun g {z} => g z⟩

lemma ordMem {a b : M.Carrier} (o : IsOrd M a) (h : M.mem b a) : IsOrd M b :=
  ⟨o.2 b h, fun z hz => o.2 z (o.1 b z h hz)⟩

lemma ordBig {a : M.Carrier} (o : IsOrd M a) (h : ¬ IsFinOrd M a) (n : ℕ) :
    M.mem (num M n) a := by
  induction a using M.wf.induction generalizing n with
  | h a ih =>
    by_cases b : ∃ y, M.mem y a ∧ ¬ IsFinOrd M y
    · obtain ⟨y,hy,ny⟩ := b
      exact o.1 y _ hy (ih y hy (ordMem o hy) ny n)
    push Not at b
    by_contra miss
    have ex : ∃ i, ¬ M.mem (num M i) a := ⟨n,miss⟩
    let k := Nat.find ex
    have hk : ¬ M.mem (num M k) a := Nat.find_spec ex
    apply h
    suffices a = num M k by rw [this]; exact numFin M k
    apply M.ext
    intro x
    rw [numE]
    constructor
    · intro hx
      obtain ⟨i,rfl⟩ := finNum (b x hx)
      refine ⟨i,?_,rfl⟩
      rcases lt_trichotomy i k with l|rfl|l
      · exact l
      · exact (hk hx).elim
      · exact (hk (o.1 _ _ hx (ltMem M l))).elim
    · rintro ⟨i,l,rfl⟩
      by_contra e
      exact (not_le.mpr l) (Nat.find_min' ex e)

variable (M) (r : ℕ → M.Carrier)

lemma satSing (s a : ℕ) : SatSet M.mem r (fSing s a) ↔ IsSing M (r s) (r a) := by
  simp only [fSing,SatSet,extEnv,IsSing]
  grind
lemma satPair (p a b : ℕ) : SatSet M.mem r (fPair p a b) ↔ IsPair M (r p) (r a) (r b) := by
  simp only [fPair,SatSet,extEnv,IsPair]
  grind
lemma satK (p a b : ℕ) : SatSet M.mem r (fKPair p a b) ↔ IsKPair M (r p) (r a) (r b) := by
  simp only [fKPair,SatSet,satSing,satPair,extEnv]
  constructor
  · rintro ⟨s,_,q,_,h⟩
    exact ⟨s,q,h⟩
  · rintro ⟨s,q,h,k,l⟩
    exact ⟨s,(l _).mpr (.inl rfl),q,(l _).mpr (.inr rfl),h,k,l⟩
lemma satInj (f a b : ℕ) : SatSet M.mem r (fInj f a b) ↔ IsInj M (r f) (r a) (r b) := by
  simp only [fInj,SatSet,satK,extEnv,IsInj]
  constructor
  · rintro ⟨u,v,w,t⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp
      obtain ⟨x,hx,y,hy,k⟩ := u p hp
      exact ⟨x,y,hx,hy,k⟩
    · intro x hx
      obtain ⟨y,hy,p,hp,k⟩ := v x hx
      exact ⟨y,p,hy,hp,k⟩
    · exact fun x y z p q hx hy hz hp hq k l =>
        w x hx y hy z hz ⟨⟨p,hp,k⟩,q,hq,l⟩
    · exact fun x y z p q hx hy hz hp hq k l =>
        t x hx y hy z hz ⟨⟨p,hp,k⟩,q,hq,l⟩
  · rintro ⟨u,v,w,t⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp
      obtain ⟨x,y,hx,hy,k⟩ := u p hp
      exact ⟨x,hx,y,hy,k⟩
    · intro x hx
      obtain ⟨y,p,hy,hp,k⟩ := v x hx
      exact ⟨y,hy,p,hp,k⟩
    · rintro x hx y hy z hz ⟨⟨p,hp,k⟩,q,hq,l⟩
      exact w x y z p q hx hy hz hp hq k l
    · rintro x hx y hy z hz ⟨⟨p,hp,k⟩,q,hq,l⟩
      exact t x y z p q hx hy hz hp hq k l
lemma satBij (f a b : ℕ) : SatSet M.mem r (fBij f a b) ↔ IsBij M (r f) (r a) (r b) := by
  simp only [fBij,SatSet,satInj,satK,extEnv,IsBij]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    obtain ⟨x,hx,p,hp,k⟩ := h y hy
    exact ⟨x,p,hx,hp,k⟩
  · intro h y hy
    obtain ⟨x,p,hx,hp,k⟩ := h y hy
    exact ⟨x,hx,p,hp,k⟩
lemma satOrd (a : ℕ) : SatSet M.mem r (fOrd a) ↔ IsOrd M (r a) := by
  simp only [fOrd,fTrans,SatSet,extEnv,IsOrd,OMA.S_mo_281548.IsTrans]
  grind
lemma satEmpty (a : ℕ) : SatSet M.mem r (fEmpty a) ↔ IsEmpty M (r a) := by
  rfl
lemma satStep (a b : ℕ) : SatSet M.mem r (fSuccOf a b) ↔ IsSuccOf M (r a) (r b) := by
  simp only [fSuccOf,SatSet,extEnv,IsSuccOf]
  grind
lemma satFin (a : ℕ) : SatSet M.mem r (fFinOrd a) ↔ IsFinOrd M (r a) := by
  simp only [fFinOrd,fSucc,SatSet,satOrd,satEmpty,satStep,extEnv,IsFinOrd,IsSucc]
lemma satOmega (a : ℕ) : SatSet M.mem r (fOmega a) ↔ IsOmega M (r a) := by
  simp only [fOmega,SatSet,satFin,satEmpty,satStep,extEnv]
  constructor
  · rintro ⟨⟨e,he,ee⟩,f,s⟩ z
    refine ⟨f z,fun h => ?_⟩
    obtain ⟨i,rfl⟩ := finNum h
    clear h
    induction i with
    | zero => rwa [show num M 0 = e from M.ext _ _ fun x => iff_of_false (nilE M x) (ee x)]
    | succ i ih =>
      obtain ⟨y,hy,k⟩ := s _ ih
      rwa [show num M (i+1) = y from M.ext _ _ fun x => (addE _ _ x).trans (k x).symm]
  · intro h
    refine ⟨⟨_,(h _).mpr (numFin M 0),nilE M⟩,fun x => (h x).mp,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := finNum ((h x).mp hx)
    exact ⟨_,(h _).mpr (numFin M (i+1)),addE _ _⟩

lemma satFinite (x : M.Carrier) : SatSet M.mem (fun _ => x) finForm ↔ IsFinite M x := by
  simp only [finForm,SatSet,satFin,satBij,extEnv,IsFinite]

variable {M}

def AtR (M : KPModel) (h z b : M.Carrier) :=
  ∃ p, M.mem p h ∧ IsKPair M p z b
def DomR (M : KPModel) (h z : M.Carrier) := ∃ b, AtR M h z b
def Rule (M : KPModel) (h z b : M.Carrier) :=
  IsOrd M b ∧
  (∀ w, M.mem w z → ∃ c, M.mem c b ∧ AtR M h w c) ∧
  (∀ d, M.mem d b → ∃ w, M.mem w z ∧ ∃ c, M.mem c b ∧ AtR M h w c ∧ (M.mem d c ∨ d = c))
def Good (M : KPModel) (h : M.Carrier) :=
  ∀ p, M.mem p h → ∃ z b, IsKPair M p z b ∧ Rule M h z b

def fAtR (h z b : ℕ) : SetForm := .bex h (fKPair 0 (z+1) (b+1))
def fDomR (h z : ℕ) : SetForm :=
  .bex h (.bex 0 (.bex 0 (fKPair 2 (z+3) 0)))
def fRule (h z b : ℕ) : SetForm :=
  .and (fOrd b) (.and
    (.ball z (.bex (b+1) (fAtR (h+2) 1 0)))
    (.ball b (.bex (z+1) (.bex (b+2)
      (.and (fAtR (h+3) 1 0) (.or (.mem 2 0) (.eq 2 0)))))))
def fGood : SetForm :=
  .ball 0 (.bex 0 (.bex 0 (.bex 1 (.and (fKPair 3 1 0) (fRule 4 1 0)))))

lemma inside {p z b : M.Carrier} (k : IsKPair M p z b) :
    ∃ q, M.mem q p ∧ M.mem z q ∧ M.mem b q := by
  obtain ⟨s,q,_,u,v⟩ := k
  exact ⟨q,(v _).mpr (.inr rfl),(u _).mpr (.inl rfl),(u _).mpr (.inr rfl)⟩

variable (M) (r : ℕ → M.Carrier)
lemma satAt (h z b : ℕ) : SatSet M.mem r (fAtR h z b) ↔ AtR M (r h) (r z) (r b) := by
  simp only [fAtR,SatSet,satK,extEnv,AtR]
lemma satDom (h z : ℕ) : SatSet M.mem r (fDomR h z) ↔ DomR M (r h) (r z) := by
  simp only [fDomR,SatSet,satK,extEnv]
  constructor
  · rintro ⟨p,hp,q,_,b,_,k⟩
    exact ⟨b,p,hp,k⟩
  · rintro ⟨b,p,hp,k⟩
    obtain ⟨q,hq,_,hb⟩ := inside k
    exact ⟨p,hp,q,hq,b,hb,k⟩
lemma satRule (h z b : ℕ) : SatSet M.mem r (fRule h z b) ↔ Rule M (r h) (r z) (r b) := by
  simp only [fRule,SatSet,satOrd,satAt,extEnv,Rule]
lemma satGood : SatSet M.mem r fGood ↔ Good M (r 0) := by
  simp only [fGood,SatSet,satRule,satK,extEnv]
  constructor
  · intro h p hp
    obtain ⟨q,_,z,_,b,_,k,v⟩ := h p hp
    exact ⟨z,b,k,v⟩
  · intro h p hp
    obtain ⟨z,b,k,v⟩ := h p hp
    obtain ⟨q,hq,hz,hb⟩ := inside k
    exact ⟨q,hq,z,hz,b,hb,k,v⟩
variable {M}

lemma ruleOf {h x b : M.Carrier} (g : Good M h) (d : AtR M h x b) : Rule M h x b := by
  obtain ⟨p,hp,k⟩ := d
  obtain ⟨z,c,l,v⟩ := g _ hp
  obtain ⟨rfl,rfl⟩ := coords l k
  exact v

lemma ruleMono {h f x b : M.Carrier} (v : Rule M h x b) (s : IsSub M h f) : Rule M f x b := by
  have tr {y c} : AtR M h y c → AtR M f y c := by
    rintro ⟨p,hp,k⟩
    exact ⟨p,s p hp,k⟩
  refine ⟨v.1,?_,?_⟩
  · intro w hw
    obtain ⟨c,hc,d⟩ := v.2.1 w hw
    exact ⟨c,hc,tr d⟩
  · intro a ha
    obtain ⟨w,hw,c,hc,d,e⟩ := v.2.2 a ha
    exact ⟨w,hw,c,hc,tr d,e⟩

lemma uniqueR {h : M.Carrier} (g : Good M h) (x b c : M.Carrier)
    (u : AtR M h x b) (v : AtR M h x c) : b = c := by
  induction x using M.wf.induction generalizing b c with
  | h x ih =>
    have sub (a t : M.Carrier) (ha : Rule M h x a) (ht : Rule M h x t) : IsSub M a t := by
      intro d hd
      obtain ⟨w,hw,i,_,p,e⟩ := ha.2.2 d hd
      obtain ⟨j,hj,q⟩ := ht.2.1 w hw
      obtain rfl := ih w hw i j p q
      rcases e with e|rfl
      · exact ht.1.1 _ _ hj e
      · exact hj
    have rb := ruleOf g u
    have rc := ruleOf g v
    exact M.ext b c fun z => ⟨sub b c rb rc z,sub c b rc rb z⟩

lemma collectR (x : M.Carrier)
    (ih : ∀ w, M.mem w x → ∃ h, Good M h ∧ DomR M h w) :
    ∃ h, Good M h ∧ ∀ w, M.mem w x → DomR M h w := by
  obtain ⟨a,ha⟩ := M.delta0_coll (.and fGood (fDomR 0 1)) (by
    simp [fGood,fDomR,fRule,fAtR,fOrd,fTrans,fKPair,fPair,fSing,IsDelta0])
    x (fun _ => x) (by simpa only [SatSet,satGood,satDom,extEnv] using ih)
  simp only [SatSet,satGood,satDom,extEnv] at ha
  obtain ⟨b,hb⟩ := M.delta0_sep fGood (by
    simp [fGood,fRule,fAtR,fOrd,fTrans,fKPair,fPair,fSing,IsDelta0]) a (fun _ => x)
  simp only [satGood,extEnv] at hb
  refine ⟨un M b,?_,?_⟩
  · intro p hp
    obtain ⟨f,hf,hp⟩ := (unE _ _).mp hp
    obtain ⟨z,c,k,v⟩ := ((hb f).mp hf).2 p hp
    exact ⟨z,c,k,ruleMono v fun q hq => (unE _ _).mpr ⟨f,hf,hq⟩⟩
  · intro w hw
    obtain ⟨f,hf,g,c,p,hp,k⟩ := ha w hw
    exact ⟨c,p,(unE _ _).mpr ⟨f,(hb _).mpr ⟨hf,g⟩,hp⟩,k⟩

lemma bounds {h z b : M.Carrier} (d : AtR M h z b) :
    M.mem z (un M (un M h)) ∧ M.mem b (un M (un M h)) := by
  obtain ⟨p,hp,k⟩ := d
  obtain ⟨q,hq,hz,hb⟩ := inside k
  have e := (unE _ _).mpr ⟨p,hp,hq⟩
  exact ⟨(unE _ _).mpr ⟨q,e,hz⟩,(unE _ _).mpr ⟨q,e,hb⟩⟩

lemma newRule {h x : M.Carrier} (g : Good M h) (s : ∀ w, M.mem w x → DomR M h w) :
    ∃ b, Rule M h x b := by
  obtain ⟨a,ha⟩ := M.delta0_sep (.bex 1 (fAtR 3 0 1))
    (by simp [fAtR,fKPair,fPair,fSing,IsDelta0]) (un M (un M h)) (extEnv (fun _ => h) x)
  simp only [SatSet,satAt,extEnv] at ha
  have ao (c) (hc : M.mem c a) : IsOrd M c := by
    obtain ⟨w,_,d⟩ := ((ha c).mp hc).2
    exact (ruleOf g d).1
  let b := un M (pair M a (un M a))
  have hb (d) : M.mem d b ↔ M.mem d a ∨ ∃ c, M.mem c a ∧ M.mem d c := by
    simp only [b,unE,pairE,or_and_right,exists_or,exists_eq_left]
  refine ⟨b,⟨?_,?_⟩,?_,?_⟩
  · intro y z hy hz
    apply (hb _).mpr
    rcases (hb y).mp hy with e|⟨c,hc,e⟩
    · exact .inr ⟨y,e,hz⟩
    · exact .inr ⟨c,hc,(ao c hc).1 _ _ e hz⟩
  · intro y hy
    rcases (hb y).mp hy with e|⟨c,hc,e⟩
    · exact (ao y e).1
    · exact (ao c hc).2 _ e
  · intro w hw
    obtain ⟨c,d⟩ := s w hw
    exact ⟨c,(hb _).mpr (.inl ((ha c).mpr ⟨(bounds d).2,w,hw,d⟩)),d⟩
  · intro d hd
    have e : ∃ c, M.mem c a ∧ (M.mem d c ∨ d = c) := by
      rcases (hb _).mp hd with l|⟨c,hc,m⟩
      · exact ⟨d,l,.inr rfl⟩
      · exact ⟨c,hc,.inl m⟩
    obtain ⟨c,hc,l⟩ := e
    obtain ⟨w,hw,t⟩ := ((ha _).mp hc).2
    exact ⟨w,hw,c,(hb _).mpr (.inl hc),t,l⟩

lemma cover (x : M.Carrier) : ∃ h, Good M h ∧ DomR M h x := by
  induction x using M.wf.induction with
  | h x ih =>
    obtain ⟨f,g,s⟩ := collectR x ih
    obtain ⟨b,v⟩ := newRule g s
    let h := addS M f (kp M x b)
    have sub : IsSub M f h := fun p hp => (addE _ _ _).mpr (.inl hp)
    refine ⟨h,?_,b,_,(addE _ _ _).mpr (.inr rfl),kpE _ _⟩
    intro p hp
    rcases (addE _ _ _).mp hp with e|rfl
    · obtain ⟨y,c,k,r⟩ := g p e
      exact ⟨y,c,k,ruleMono r sub⟩
    · exact ⟨x,b,kpE _ _,ruleMono v sub⟩

lemma rankEx (x : M.Carrier) : ∃ b, IsRank M x b := by
  obtain ⟨h,g,b,p,hp,k⟩ := cover x
  obtain ⟨t,ht⟩ := M.delta0_sep (fDomR 1 0)
    (by simp [fDomR,fKPair,fPair,fSing,IsDelta0]) (un M (un M h)) (fun _ => h)
  simp only [satDom,extEnv] at ht
  have dom (z) : M.mem z t ↔ DomR M h z := by
    rw [ht]
    exact ⟨And.right,fun e => ⟨(bounds e.choose_spec).1,e⟩⟩
  refine ⟨b,t,h,p,(dom _).mpr ⟨b,p,hp,k⟩,⟨?_,?_,?_,?_,?_⟩,hp,k⟩
  · intro y z hy hz
    obtain ⟨c,d⟩ := (dom _).mp hy
    obtain ⟨a,_,e⟩ := (ruleOf g d).2.1 z hz
    exact (dom _).mpr ⟨a,e⟩
  · intro q hq
    obtain ⟨z,c,l,r⟩ := g q hq
    exact ⟨z,c,(dom _).mpr ⟨c,q,hq,l⟩,r.1,l⟩
  · intro z hz
    obtain ⟨c,q,hq,l⟩ := (dom _).mp hz
    exact ⟨c,q,(ruleOf g ⟨q,hq,l⟩).1,hq,l⟩
  · exact fun z a c u v hu hv l m => uniqueR g z a c ⟨u,hu,l⟩ ⟨v,hv,m⟩
  · intro z a u hu l d
    have r := ruleOf g (show AtR M h z a from ⟨u,hu,l⟩)
    constructor
    · intro hd
      obtain ⟨w,hw,c,_,⟨q,hq,m⟩,e⟩ := r.2.2 d hd
      exact ⟨w,c,q,hw,hq,m,e⟩
    · rintro ⟨w,c,q,hw,hq,m,e⟩
      obtain ⟨i,hi,j⟩ := r.2.1 w hw
      obtain rfl := uniqueR g w i c j ⟨q,hq,m⟩
      rcases e with e|rfl
      · exact r.1.1 _ _ hi e
      · exact hi

lemma rankDown {x b : M.Carrier} (r : IsRank M x b) :
    IsOrd M b ∧ ∀ y, M.mem y x → ∃ c, M.mem c b ∧ IsRank M y c := by
  obtain ⟨t,h,p,hx,f,hp,k⟩ := r
  obtain ⟨z,a,_,o,l⟩ := f.2.1 p hp
  obtain ⟨rfl,rfl⟩ := coords k l
  refine ⟨o,?_⟩
  intro y hy
  have ht := f.1 _ _ hx hy
  obtain ⟨c,q,_,hq,m⟩ := f.2.2.1 y ht
  exact ⟨c,(f.2.2.2.2 x b p hp k c).mpr ⟨y,c,q,hy,hq,m,.inr rfl⟩,t,h,q,ht,f,hq,m⟩

lemma levels (M : KPModel) (n : ℕ) : ∃ s : Set M.Carrier, s.Finite ∧
    ∀ x i, i ≤ n → IsRank M x (num M i) → el M x ⊆ s := by
  induction n with
  | zero =>
    refine ⟨∅,Set.finite_empty,?_⟩
    intro x i hi r y hy
    obtain ⟨c,hc,_⟩ := (rankDown r).2 y hy
    obtain ⟨j,l,_⟩ := (numE _ _ _).mp hc
    omega
  | succ n ih =>
    obtain ⟨s,hs,H⟩ := ih
    refine ⟨_,subs hs,?_⟩
    intro x i hi r y hy
    obtain ⟨c,hc,t⟩ := (rankDown r).2 y hy
    obtain ⟨j,l,rfl⟩ := (numE _ _ _).mp hc
    exact H y j (by omega) t

lemma rankFin (x b : M.Carrier) (r : IsRank M x b) (h : IsFinOrd M b) : IsFinite M x := by
  obtain ⟨n,rfl⟩ := finNum h
  obtain ⟨s,hs,H⟩ := levels M n
  exact (finiteIff _).mpr (hs.subset (H x n le_rfl r))

lemma omegaEx (M : KPModel) (e : ∃ x, ¬ IsFinite M x) : ∃ w, IsOmega M w := by
  obtain ⟨x,hx⟩ := e
  obtain ⟨a,r⟩ := rankEx x
  have big := ordBig (rankDown r).1 (fun h => hx (rankFin x a r h))
  obtain ⟨w,hw⟩ := M.delta0_sep (fFinOrd 0)
    (by simp [IsDelta0,fFinOrd,fOrd,fTrans,fEmpty,fSucc,fSuccOf]) a (fun _ => x)
  simp only [satFin,extEnv] at hw
  refine ⟨w,fun z => (hw z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨n,rfl⟩ := finNum h
  exact big n

lemma satInfinite (M : KPModel) (x : M.Carrier) :
    SatSet M.mem (fun _ => x) infForm ↔ ¬ IsFinite M x := by
  simp only [infForm,SatSet,satOmega,satInj,extEnv]
  constructor
  · rintro ⟨w,t,hw,h⟩ hx
    let _ := ((finiteIff _).mp hx).fintype
    let n := Fintype.card ↥(el M x) + 1
    obtain ⟨f,_,hi⟩ := h _ ((hw _).mpr (numFin M n))
    obtain ⟨g,_⟩ := external hi
    have le := Fintype.card_le_of_injective (g ∘ enumN M n) (g.injective.comp (enumN M n).injective)
    rw [Fintype.card_fin] at le
    exact Nat.not_succ_le_self _ le
  · intro hx
    have inf : (el M x).Infinite := fun h => hx ((finiteIff _).mpr h)
    obtain ⟨w,hw⟩ := omegaEx M ⟨x,hx⟩
    have e : ∀ a, M.mem a w → ∃ f, IsInj M f a x := by
      intro a ha
      obtain ⟨n,rfl⟩ := finNum ((hw _).mp ha)
      let g : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
      obtain ⟨f,hf,_⟩ := internal (M := M) (a := num M n) (b := x)
        (Set.finite_coe_iff.mp (Finite.of_surjective _ (enumN M n).surjective))
        ((enumN M n).symm.toEmbedding.trans (g.trans (inf.natEmbedding _)))
      exact ⟨f,hf⟩
    obtain ⟨b,hb⟩ := M.delta0_coll (fInj 0 1 2)
      (by simp [IsDelta0,fInj,fKPair,fPair,fSing]) w (fun _ => x)
      (by simpa only [satInj,extEnv] using e)
    exact ⟨w,b,hw,by simpa only [satInj,extEnv] using hb⟩

lemma numSub (M : KPModel) (w : M.Carrier) (hw : IsOmega M w) :
    Set.range (num M) ⊆ el M w := by
  rintro _ ⟨n, rfl⟩
  exact (hw _).mpr (numFin M n)

end
end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_281548.main := by
  refine ⟨fun M x h => power x h, fun M x => rankEx x, fun M x a r h => rankFin x a r h,
    omegaEx, ?_, ⟨?_, ?_, fun M x => ⟨satFinite M x, satInfinite M x⟩⟩,
    fun M => ⟨num M, fun i j h e => h (numInj M e), numFin M⟩, ?_, ?_⟩
  · intro M
    by_cases h : ∃ x, ¬ IsFinite M x
    · exact .inr (omegaEx M h)
    · push Not at h
      exact .inl h
  · simp [IsSigma1, IsDelta0, finForm, fFinOrd, fOrd, fTrans, fEmpty, fSucc, fSuccOf, fBij,
      fInj, fKPair, fPair, fSing]
  · simp [IsSigma1, IsDelta0, infForm, fOmega, fFinOrd, fOrd, fTrans, fEmpty, fSucc, fSuccOf,
      fInj, fKPair, fPair, fSing]
  · refine ⟨MF, fun x => (finiteIff x).mpr (MF_el x), ?_⟩
    rintro ⟨w, hw⟩
    exact (Set.infinite_range_of_injective (numInj MF)).mono (numSub MF w hw) (MF_el w)
  · obtain ⟨w, hw⟩ := MC_real (Set.range (num MC)) (Set.countable_range _)
    have hO : IsOmega MC w := by
      intro z
      rw [hw]
      constructor
      · rintro ⟨n, rfl⟩
        exact numFin MC n
      · intro h
        exact finNum h
    refine ⟨MC, ⟨w, hO⟩, w, fun hf => ?_⟩
    exact (Set.infinite_range_of_injective (numInj MC)).mono (numSub MC w hO)
      ((finiteIff w).mp hf)
