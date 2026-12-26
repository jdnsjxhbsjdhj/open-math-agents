import OMAStatements.S_single_axiom_implication_negation_21

/-!
# A21 does not generate classical propositional logic

We exclude the tautology NN(Cpp) from the calculus of Fitelson and Walsh, section 1.3.
Each formula has a set of worlds J, and a formula is designated when it holds at
every world. A world assigns an independent bit to every formula. For a negation
N x we take the ordinary complement of J x together with the worlds whose bit
at x is set. This permits NN(Cpp) to fail.

The main issue is how to assign implications so that all substitution instances
are designated and detachment preserves designation. The operations below use
the actual subformulas. A21 splits into L and Y, with Y itself an implication
from M to C s q. We give A21 and weakening full truth sets. For an implication
of shape L we sometimes restrict the usual truth set, and for one of shape Y
we sometimes enlarge it. The recursive call on C r q in the L case is smaller
even though C r q need not be a subformula.

The two laws pad and cut below quantify over arbitrary families Z of formulas.
Strong Z means some member holds with its bit unset. Weak Z drops the condition
on the bit. Passing from Strong to Weak allows the bit at one formula to vary
while all smaller formulas keep their values. This is the key to the B case
of pad. In the Y case we need to combine two families, which is why it helps
to prove these laws for an arbitrary Z. The empty family in cut gives detachment.

The B, U, L, M, Y names follow the earlier Left to Solve discussion of A21.
-/

namespace OMA.S_single_axiom_implication_negation_21.Separation
open F

def B (s : F) := C s (N s)
def U (s t : F) := C (B s) t
def L (p q r : F) := C (C p (N q)) r
def M (s t r q : F) := C (U s t) (C r q)
def Y (s t r q : F) := C (M s t r q) (C s q)

def wt : F → Nat
  | .v _ => 1
  | .N a => wt a + 1
  | .C a b => wt a + wt b + 1

abbrev World := F → Prop
abbrev Family := F → Prop
abbrev Profile := F → World → Prop

def Small (Z : Family) (n : Nat) : Prop := ∀ z, Z z → wt z < n

def Strong (j : Profile) (Z : Family) (e : World) : Prop :=
  ∃ z, Z z ∧ j z e ∧ ¬e z

def Weak (j : Profile) (Z : Family) (e : World) : Prop :=
  ∃ z, Z z ∧ j z e

def Mark (j : Profile) (r : F) (e : World) : Prop :=
  ∃ z, r = N z ∧ ¬j z e

def Base (j : Profile) (s t r q : F) (e : World) : Prop :=
  ¬j (M s t r q) e ∨ j (C s q) e ∨ Mark j r e

/- The last clause enlarges Y wherever every member of Z fails. Its guard ensures
that this changes the value only where q holds. The size bound keeps the
definition well founded. The lemma yExtend removes this bound. -/
def Extra (j : Profile) (s t r q : F) (e : World) : Prop :=
  (∀ d, j r d ∨ j q d) ∨ Mark j r e ∨
  (∃ Z, Small Z (wt (Y s t r q)) ∧
    (∀ d, j q d ∨ Base j s t r q d ∨ Strong j Z d) ∧ ¬Weak j Z e)

def IsA (a b : F) : Prop := ∃ p q r s t, a = L p q r ∧ b = Y s t r q
def IsK (a b : F) : Prop := ∃ u, b = C u a

def Imp (j : Profile) (a b : F) (e : World) : Prop :=
  ¬j a e ∨ (b ≠ N a ∧
    (IsA a b ∨ IsK a b ∨
     (j b e ∧ ∀ p x, a = C p (N x) → j x e ∨ ¬j (C b x) e) ∨
     (∃ s t r q, a = M s t r q ∧ b = C s q ∧ Extra j s t r q e)))

def step (j : Profile) (a : F) (e : World) : Prop :=
  match a with
  | .v _ => True
  | .N x => ¬j x e ∨ e x
  | .C x y => Imp j x y e

def J (a : F) : World → Prop :=
  step (fun x => if _h : wt x < wt a then J x else fun _ => False) a
termination_by wt a

theorem jN (a : F) (e : World) : J (N a) e ↔ ¬J a e ∨ e a := by
  rw [J, step, dif_pos (show wt a < wt (N a) by simp [wt])]


/- First remove the size test on each recursive call. We also allow the current
world to change when it agrees on the values of smaller formulas. -/
theorem extra_move {j k : Profile} {s t r q : F} {e d : World}
    (h : ∀ x, wt x < wt (Y s t r q) → ∀ w, j x w ↔ k x w)
    (h' : ∀ x, wt x < wt (Y s t r q) → (j x e ↔ k x d))
    (hex : Extra j s t r q e) : Extra k s t r q d := by
  have hr : wt r < wt (Y s t r q) := by simp only [Y, M, wt]; omega
  have hq : wt q < wt (Y s t r q) := by simp only [Y, M, wt]; omega
  have hm : wt (M s t r q) < wt (Y s t r q) := by simp only [Y, wt]; omega
  have hi : wt (C s q) < wt (Y s t r q) := by simp only [Y, wt]; omega
  rcases hex with hc | ⟨x, hx, hn⟩ | ⟨Z, hs, hc, hn⟩
  · left
    intro w
    exact (hc w).imp (h _ hr w).mp (h _ hq w).mp
  · right; left
    have hx' : wt x < wt (Y s t r q) := by apply Nat.lt_trans _ hr; rw [hx, wt]; omega
    exact ⟨x, hx, fun hkd => hn ((h' _ hx').mpr hkd)⟩
  · right; right
    refine ⟨Z, hs, ?_, ?_⟩
    · intro w
      rcases hc w with h1 | h2 | ⟨x,hx,hw,hw'⟩
      · exact .inl ((h _ hq w).mp h1)
      · right; left
        rcases h2 with h2 | h2 | ⟨x,hx,hnx⟩
        · exact .inl (fun hg => h2 ((h _ hm w).mpr hg))
        · exact .inr (.inl ((h _ hi w).mp h2))
        · have hx' : wt x < wt (Y s t r q) := by apply Nat.lt_trans _ hr; rw [hx, wt]; omega
          exact .inr (.inr ⟨x, hx, fun hg => hnx ((h _ hx' w).mpr hg)⟩)
      · exact .inr (.inr ⟨x,hx,(h _ (hs _ hx) w).mp hw,hw'⟩)
    · rintro ⟨x,hx,hkd⟩
      exact hn ⟨x,hx,(h' _ (hs _ hx)).mpr hkd⟩

theorem imp_move {j k : Profile} {a b : F} {e d : World}
    (h : ∀ x, wt x < wt (C a b) → ∀ w, j x w ↔ k x w)
    (h' : ∀ x, wt x < wt (C a b) → (j x e ↔ k x d))
    (hf : Imp j a b e) : Imp k a b d := by
  rcases hf with hna | ⟨hne, ha | hk | ⟨hb, hl⟩ | ⟨s,t,r,q,hs,hq,he⟩⟩
  · left; exact fun hkd => hna ((h' a (by rw [wt]; omega)).mpr hkd)
  · exact .inr ⟨hne,.inl ha⟩
  · exact .inr ⟨hne,.inr (.inl hk)⟩
  · right; refine ⟨hne,.inr (.inr (.inl ⟨(h' b (by rw [wt]; omega)).mp hb,?_⟩))⟩
    intro p x hax
    rcases hl p x hax with hx | hcx
    · left; exact (h' x (by rw [hax]; simp only [wt]; omega)).mp hx
    · right; exact fun hg => hcx ((h' (C b x) (by rw [hax]; simp only [wt]; omega)).mpr hg)
  · subst a; subst b
    exact .inr ⟨hne,.inr (.inr (.inr ⟨s,t,r,q,rfl,rfl,extra_move h h' he⟩))⟩

theorem jC (a b : F) (e : World) : J (C a b) e ↔ Imp J a b e := by
  conv => lhs; rw [J, step]
  constructor
  · apply imp_move
    · intro x hx w; rw [dif_pos hx]
    · intro x hx; rw [dif_pos hx]
  · apply imp_move
    · intro x hx w; rw [dif_pos hx]
    · intro x hx; rw [dif_pos hx]

theorem depends (a : F) (e d : World)
    (he : ∀ x, wt x < wt a → (e x ↔ d x)) : J a e ↔ J a d := by
  match a with
  | v n =>
    rw [J]
    exact Iff.rfl
  | N a =>
    have ha : wt a < wt (N a) := by rw [wt]; omega
    have ih := depends a e d (fun x hx => he x (Nat.lt_trans hx ha))
    rw [jN, jN, ih, he a ha]
  | C a b =>
    have ih : ∀ x, wt x < wt (C a b) → (J x e ↔ J x d) :=
      fun x hx => depends x e d (fun y hy => he y (Nat.lt_trans hy hx))
    rw [jC, jC]
    exact ⟨imp_move (fun _ _ _ => Iff.rfl) ih,
           imp_move (fun _ _ _ => Iff.rfl) (fun x hx => (ih x hx).symm)⟩
termination_by wt a

def All (a : F) : Prop := ∀ e, J a e
def Cover (a b : F) : Prop := ∀ e, J a e ∨ J b e

theorem anti {a b : F} {e : World} (h : ¬J a e) : J (C a b) e :=
  (jC a b e).mpr (.inl h)

theorem jB (s : F) (e : World) : J (B s) e ↔ ¬J s e := by
  unfold B
  rw [jC]
  exact ⟨fun h => h.elim id (fun h => False.elim (h.1 rfl)), Or.inl⟩

theorem uLeft {s t : F} {e : World} (h : J s e) : J (U s t) e :=
  anti (fun hb => (jB s e).mp hb h)

theorem isA_all {a b : F} (h : IsA a b) : All (C a b) := by
  intro e
  rw [jC]
  right
  refine ⟨?_,.inl h⟩
  obtain ⟨p,q,r,s,t,_,hb⟩ := h
  rw [hb]; unfold Y; exact fun h => F.noConfusion h

theorem isK_all {a b : F} (h : IsK a b) : All (C a b) := by
  intro e
  rw [jC]
  right
  refine ⟨?_,.inr (.inl h)⟩
  obtain ⟨u,hu⟩ := h
  rw [hu]; exact fun h => F.noConfusion h

theorem ordinary {a b : F} {e : World} (hne : b ≠ N a)
    (hb : J b e) (hl : ∀ p x, a = C p (N x) → J x e ∨ ¬J (C b x) e) :
    J (C a b) e :=
  (jC a b e).mpr (.inr ⟨hne,.inr (.inr (.inl ⟨hb, hl⟩))⟩)

theorem yBase {s t r q : F} {e : World} (h : Base J s t r q e) : J (Y s t r q) e := by
  rcases h with hn | hi | hm
  · exact anti hn
  · exact ordinary (fun h => F.noConfusion h) hi (fun _ _ he => by cases he)
  · rw [Y, jC]
    exact .inr ⟨fun h => F.noConfusion h,.inr (.inr (.inr ⟨s,t,r,q,rfl,rfl,.inr (.inl hm)⟩))⟩

theorem yExtra {s t r q : F} {e : World} (h : Extra J s t r q e) : J (Y s t r q) e := by
  rw [Y, jC]
  exact .inr ⟨fun h => F.noConfusion h,.inr (.inr (.inr ⟨s,t,r,q,rfl,rfl,h⟩))⟩

theorem yCover {s t r q : F} (h : Cover r q) : All (Y s t r q) :=
  fun _ => yExtra (.inl h)

theorem strong_weak {Z : Family} {e : World} (h : Strong J Z e) : Weak J Z e := by
  obtain ⟨z,hz,hj,_⟩ := h
  exact ⟨z,hz,hj⟩

theorem weak_truncate {Z : Family} {e : World} {n : Nat} (h : ¬Weak J Z e) :
    ¬Weak J (fun z => Z z ∧ wt z < n) e := by
  rintro ⟨z,⟨hz,_⟩,hj⟩
  exact h ⟨z,hz,hj⟩

/- Turning on all bits at and above the cutoff destroys every large Strong
witness, while preserving the two formulas and every smaller witness. -/
theorem truncate {a b : F} {Z : Family}
    (h : ∀ d, J a d ∨ J b d ∨ Strong J Z d) (ha : wt a ≤ wt b) (e : World) :
    J a e ∨ J b e ∨ Strong J (fun z => Z z ∧ wt z < wt b) e := by
  let d : World := fun x => e x ∨ wt b ≤ wt x
  have he : ∀ x, wt x < wt b → (d x ↔ e x) :=
    fun _ hx => ⟨fun h => h.elim id (fun h => False.elim ((Nat.not_le_of_lt hx) h)), Or.inl⟩
  rcases h d with h | h | ⟨z,hz,hj,hn⟩
  · exact .inl ((depends a d e (fun _ hx => he _ (Nat.lt_of_lt_of_le hx ha))).mp h)
  · exact .inr (.inl ((depends b d e he).mp h))
  · have hlt : wt z < wt b := Nat.lt_of_not_ge fun h => hn (.inr h)
    have hj' := (depends z d e (fun _ hx => he _ (Nat.lt_trans hx hlt))).mp hj
    exact .inr (.inr ⟨z,⟨hz,hlt⟩,hj',fun h => hn (.inl h)⟩)

theorem yCases {s t r q : F} {e : World}
    (h : J (Y s t r q) e) :
    IsA (M s t r q) (C s q) ∨ IsK (M s t r q) (C s q) ∨
    Base J s t r q e ∨ Extra J s t r q e := by
  rw [Y, jC] at h
  rcases h with h | ⟨_, ha | hk | ⟨hi,_⟩ | ⟨s',t',r',q',ha,hb,he⟩⟩
  · exact .inr (.inr (.inl (.inl h)))
  · exact .inl ha
  · exact .inr (.inl hk)
  · exact .inr (.inr (.inl (.inr (.inl hi))))
  · obtain ⟨rfl,rfl⟩ := F.C.inj hb
    unfold M U at ha
    obtain ⟨h1,h2⟩ := F.C.inj ha
    obtain ⟨_,rfl⟩ := F.C.inj h1
    obtain ⟨rfl,_⟩ := F.C.inj h2
    exact .inr (.inr (.inr he))

theorem yExtend {s t r q : F} {Z : Family}
    (h : ∀ d, J q d ∨ J (Y s t r q) d ∨ Strong J Z d) (e : World) :
    J (Y s t r q) e ∨ Weak J Z e := by
  by_cases ha : IsA (M s t r q) (C s q)
  · exact .inl (isA_all ha e)
  by_cases hk : IsK (M s t r q) (C s q)
  · exact .inl (isK_all hk e)
  by_cases hc : Cover r q
  · exact .inl (yCover hc e)
  apply Classical.or_iff_not_imp_right.mpr
  intro hn
  apply yExtra
  right; right
  refine ⟨fun z => Z z ∧ wt z < wt (Y s t r q), fun _ hz => hz.2, ?_, weak_truncate hn⟩
  intro d
  rcases truncate h (by simp only [Y,wt]; omega) d with hq | hy | hz
  · exact .inl hq
  · rcases yCases hy with h1 | h2 | h3 | h4 | h5 | ⟨W,_,hw,hnw⟩
    · exact False.elim (ha h1)
    · exact False.elim (hk h2)
    · exact .inr (.inl h3)
    · exact False.elim (hc h4)
    · exact .inr (.inl (.inr (.inr h5)))
    · rcases hw d with h6 | h7 | h8
      · exact .inl h6
      · exact .inr (.inl h7)
      · exact False.elim (hnw (strong_weak h8))
  · exact .inr (.inr hz)

/- Bounds for the shapes occurring on the left of A21. In particular, even
when the last condition in Imp restricts a truth set, a formula ending in
N x still holds wherever x fails, as does its weakening by one antecedent. -/
theorem negCases {x v : F} {e : World} (h : J (C (N x) v) e) :
    ¬J (N x) e ∨ IsK (N x) v ∨ J v e := by
  rw [jC] at h
  rcases h with hn | ⟨_,⟨p,q,r,s,t,hm,_⟩ | hk | ⟨hv,_⟩ | ⟨s,t,r,q,hm,_⟩⟩
  · exact .inl hn
  · cases hm
  · exact .inr (.inl hk)
  · exact .inr (.inr hv)
  · cases hm

theorem lCases {p x r : F} {e : World} (h : J (L p x r) e) :
    IsA (C p (N x)) r ∨ IsK (C p (N x)) r ∨
    ¬J (C p (N x)) e ∨ (J r e ∧ (J x e ∨ ¬J (C r x) e)) := by
  rw [L,jC] at h
  rcases h with hn | ⟨_,ha | hk | ⟨hr,hl⟩ | ⟨s,t,r',q,hm,_⟩⟩
  · exact .inr (.inr (.inl hn))
  · exact .inl ha
  · exact .inr (.inl hk)
  · exact .inr (.inr (.inr ⟨hr,hl p x rfl⟩))
  · cases hm

theorem negRight (p x : F) {e : World} (hx : ¬J x e) : J (C p (N x)) e := by
  by_cases he : N x = N p
  · obtain rfl := F.N.inj he
    exact anti hx
  have hn := (jN x e).mpr (.inl hx)
  apply ordinary he hn
  intro u v hp
  apply Classical.or_iff_not_imp_left.mpr
  intro hv hnv
  rcases negCases hnv with hn' | ⟨w,hw⟩ | hv'
  · exact hn' hn
  · have hlt : wt w < wt p := by rw [hp,hw]; simp only [wt]; omega
    rw [hw] at hv
    exact hv (negRight w x hx)
  · exact hv hv'
termination_by wt p

theorem lAx {p x r : F} (ha : IsA (C p (N x)) r) : Cover x r := by
  obtain ⟨u,q,v,s,t,he,hr⟩ := ha
  obtain ⟨_, rfl⟩ := F.C.inj he
  rw [hr]
  intro e
  exact Classical.or_iff_not_imp_left.mpr (fun hx =>
    yBase (.inr (.inr ⟨x,rfl,hx⟩)))

theorem padNeg (a p x : F) {e : World} (hx : ¬J x e) : J (C a (C p (N x))) e := by
  have hn := negRight p x hx
  apply ordinary (fun h => F.noConfusion h) hn
  intro u v ha
  apply Classical.or_iff_not_imp_left.mpr
  intro hv hl
  rcases lCases hl with h1 | ⟨w,hw⟩ | hn' | ⟨hv',_⟩
  · exact (lAx h1 e).elim hx hv
  · have hlt : wt w < wt a := by rw [ha,hw]; simp only [wt]; omega
    rw [hw] at hv
    exact hv (padNeg w p x hx)
  · exact hn' hn
  · exact hv hv'
termination_by wt a

theorem lK {p x r : F} (hk : IsK (C p (N x)) r) : Cover x r := by
  obtain ⟨w,hw⟩ := hk
  rw [hw]
  exact fun _ => Classical.or_iff_not_imp_left.mpr (fun hx => padNeg w p x hx)

theorem lBound {p x r : F} {e : World} (h : J (L p x r) e) (hx : ¬J x e) :
    J r e ∧ (Cover x r ∨ ¬J (C r x) e) := by
  rcases lCases h with ha | hk | hn | ⟨hr,hx' | hc⟩
  · exact ⟨(lAx ha e).resolve_left hx,.inl (lAx ha)⟩
  · exact ⟨(lK hk e).resolve_left hx,.inl (lK hk)⟩
  · exact False.elim (hn (negRight p x hx))
  · exact False.elim (hx hx')
  · exact ⟨hr,.inr hc⟩

/- If a and b together cover all worlds up to Strong Z, then a → b is contained
in b up to Weak Z. The companion law pad applies to b and a → b. It handles
the case of a weakening in the induction for cut. -/
def Cut (a b : F) : Prop :=
  ∀ {Z : Family}, (∀ d, J a d ∨ J b d ∨ Strong J Z d) →
    ∀ e, J (C a b) e → J b e ∨ Weak J Z e

structure Laws (a b : F) : Prop where
  inc : (∀ e, J a e → J b e) → All (C a b)
  pad : ∀ {Z : Family}, (∀ d, J b d ∨ J (C a b) d ∨ Strong J Z d) →
    ∀ e, J (C a b) e ∨ Weak J Z e
  cut : Cut a b

theorem cutCover {a b : F} {e : World} (h : Cut a b) (hc : Cover a b)
    (ht : J (C a b) e) : J b e := by
  have hh := h (Z := fun _ => False) (fun d => (hc d).imp_right Or.inl) e ht
  rcases hh with h1 | ⟨_,hf,_⟩
  · exact h1
  · exact False.elim hf

theorem cutEasy {a b : F} (h : ∀ e, J (C a b) e → J a e → J b e) : Cut a b := by
  intro Z hz e ht
  rcases hz e with ha | hb | hs
  · exact .inl (h e ht ha)
  · exact .inl hb
  · exact .inr (strong_weak hs)

theorem lawsRight {a b : F} (hc : Cut a b) (h : ∀ e, J b e → J (C a b) e) : Laws a b where
  inc hi e := by
    by_cases ha : J a e
    · exact h e (hi e ha)
    · exact anti ha
  pad hz e := by
    rcases hz e with hb | ht | hs
    · exact .inl (h e hb)
    · exact .inl ht
    · exact .inr (strong_weak hs)
  cut := hc

/- Set the bit at s to false, preserve every smaller bit and set all other
bits to true. An alleged new Strong witness would have to be s itself or
a smaller formula. Either gives a Weak witness at the original world. -/
theorem fresh {s : F} {Z : Family}
    (h : ∀ d, J (N s) d ∨ J (B s) d ∨ Strong J Z d) (e : World) :
    J (B s) e ∨ Weak J Z e := by
  apply Classical.or_iff_not_imp_right.mpr
  intro hn
  rw [jB]
  intro hs
  let d : World := fun x => (wt x < wt s ∧ e x) ∨ (wt s ≤ wt x ∧ x ≠ s)
  have he : ∀ x, wt x < wt s → (d x ↔ e x) := by
    intro x hx
    refine ⟨?_,fun h => .inl ⟨hx,h⟩⟩
    rintro (⟨_,h⟩ | ⟨h,_⟩)
    · exact h
    · exact False.elim (Nat.not_le_of_lt hx h)
  have hsd := (depends s d e he).mpr hs
  have hns : ¬d s := by
    rintro (⟨h,_⟩ | ⟨_,h⟩)
    · exact Nat.lt_irrefl _ h
    · exact h rfl
  rcases h d with h1 | h2 | ⟨z,hz,hj,hnd⟩
  · exact ((jN s d).mp h1).elim (fun h => h hsd) hns
  · exact (jB s d).mp h2 hsd
  · by_cases hzs : z = s
    · subst z; exact hn ⟨s,hz,hs⟩
    have hlt : wt z < wt s := Nat.lt_of_not_ge (fun h => hnd (.inr ⟨h,hzs⟩))
    exact hn ⟨z,hz,(depends z d e (fun _ hh => he _ (Nat.lt_trans hh hlt))).mp hj⟩

theorem lawsB (s : F) : Laws s (N s) where
  inc hi e := by
    have hh := fresh (s := s) (Z := fun _ => False)
      (fun d => by
        by_cases h : J s d
        · exact .inl (hi d h)
        · exact .inr (.inl (anti h))) e
    rcases hh with hb | ⟨_,hf,_⟩
    · exact hb
    · exact False.elim hf
  pad := fresh
  cut := cutEasy (fun e ht hs => False.elim ((jB s e).mp ht hs))

theorem lawsK {u a : F} (h : Laws u a) : Laws a (C u a) :=
  lawsRight (fun hz e _ => h.pad hz e) (fun e _ => isK_all ⟨u,rfl⟩ e)

theorem lawsL {p x r : F} (hne : r ≠ N (C p (N x))) (ha : ¬IsA (C p (N x)) r)
    (hk : ¬IsK (C p (N x)) r) (hr : Laws r x) : Laws (C p (N x)) r := by
  have form : ∀ {d}, J r d → (J x d ∨ ¬J (C r x) d) → J (L p x r) d := by
    intro d h1 h2
    apply ordinary hne h1
    intro p' x' h3
    have hh := F.N.inj (F.C.inj h3).2
    rw [←hh]
    exact h2
  have upper : ∀ {d}, J (L p x r) d → J (C p (N x)) d → J r d := by
    intro d ht hp
    rcases lCases ht with h1 | h2 | h3 | ⟨h4,_⟩
    · exact False.elim (ha h1)
    · exact False.elim (hk h2)
    · exact False.elim (h3 hp)
    · exact h4
  refine ⟨?_, ?_, cutEasy (fun _ => upper)⟩
  · intro hi e
    by_cases hp : J (C p (N x)) e
    · apply form (hi e hp)
      have hc : Cover r x := fun d =>
        Classical.or_iff_not_imp_right.mpr (fun hx => hi d (negRight p x hx))
      exact Classical.or_iff_not_imp_left.mpr (fun hx hcx => hx (cutCover hr.cut hc hcx))
    · exact anti hp
  · intro Z h e
    have h' : ∀ d, J r d ∨ J x d ∨ Strong J Z d := by
      intro d
      rcases h d with h1 | h2 | h3
      · exact .inl h1
      · by_cases hx : J x d
        · exact .inr (.inl hx)
        · exact .inl (upper h2 (negRight p x hx))
      · exact .inr (.inr h3)
    rcases h e with h1 | h2 | h3
    · by_cases hcx : J (C r x) e
      · rcases hr.cut h' e hcx with hx | hw
        · exact .inl (form h1 (.inl hx))
        · exact .inr hw
      · exact .inl (form h1 (.inr hcx))
    · exact .inl h2
    · exact .inr (strong_weak h3)

/- Inspect an occurrence of M which is true while its intended conclusion
C s q fails. The only overlap that need not give C r q directly is when M
itself has shape Y. In that case s is forced to be B r. -/
theorem mBound {s t r q : F} {e : World} (hi : Laws s q)
    (hm : J (M s t r q) e) (hn : ¬J (C s q) e) :
    J (C r q) e ∨ s = B r := by
  rw [M,jC] at hm
  rcases hm with hnu | ⟨_,⟨p,x,y,a,b,hu,hc⟩ | ⟨u,hu⟩ | ⟨hc,_⟩ | ⟨a,b,x,y,hu,hc,_⟩⟩
  · exact False.elim (hn (anti (fun hs => hnu (uLeft hs))))
  · have hxs : s = x := F.N.inj (F.C.inj (F.C.inj hu).1).2
    have hq : q = C a x := (F.C.inj hc).2
    rw [←hxs] at hq
    exact False.elim (hn (isK_all ⟨a,hq⟩ e))
  · have hq : q = U s t := (F.C.inj hu).2
    exact False.elim (hn (hi.inc (fun d hs => by rw [hq]; exact uLeft hs) e))
  · exact .inl hc
  · have hsa : s = B a := (F.C.inj (F.C.inj hu).1).1
    have hra : r = a := (F.C.inj hc).1
    exact .inr (hra.symm ▸ hsa)

theorem mNoCover {s t r q : F} {e : World} (hi : Laws s q) (hr : Laws r q)
    (hc : Cover r q) (hm : J (M s t r q) e) (hn : ¬J (C s q) e) (hq : ¬J q e) :
    False := by
  rcases mBound hi hm hn with hcr | hsr
  · exact hq (cutCover hr.cut hc hcr)
  · apply hn
    apply hi.inc _ e
    intro d hs
    rw [hsr, jB] at hs
    exact (hc d).resolve_left hs

theorem mNoMark {s t r q : F} {e : World} (hi : Laws s q)
    (hm : J (M s t r q) e) (hn : ¬J (C s q) e) (hq : ¬J q e) :
    ¬Mark J r e := by
  rintro ⟨x,rfl,hx⟩
  rcases mBound hi hm hn with hc | hs
  · rcases negCases hc with hn' | ⟨w,hw⟩ | hq'
    · exact hn' ((jN x e).mpr (.inl hx))
    · rw [hw] at hq
      exact hq (negRight w x hx)
    · exact hq hq'
  · rw [hs] at hn
    exact hn (uLeft ((jN x e).mpr (.inl hx)))

theorem lawsA (p q r s t : F) (hi : Laws s q) : Laws (L p q r) (Y s t r q) := by
  apply lawsRight _ (fun e _ => isA_all ⟨p,q,r,s,t,rfl,rfl⟩ e)
  intro Z h e _
  apply yExtend (Z := Z) _ e
  intro d
  by_cases hq : J q d
  · exact .inl hq
  right
  rcases h d with hl | hy | hs
  · obtain ⟨hr,hc | hnc⟩ := lBound hl hq
    · exact .inl (yCover (fun w => (hc w).symm) d)
    · left; apply yBase
      by_cases hm : J (M s t r q) d
      · right; left
        apply Classical.byContradiction
        intro hn
        rcases mBound hi hm hn with hcr | hsr
        · exact hnc hcr
        · rw [hsr] at hn
          exact hn (uLeft hr)
      · exact .inl hm
  · exact .inl hy
  · exact .inr hs

/- The following three lemmas treat the three ways to enlarge the truth set of Y.
We use pad on C s q, adjoining a singleton for Mark and a whole family for
the final clause of Extra. -/
theorem coverCut {s t r q : F} {Z : Family}
    (hi : Laws s q) (hr : Laws r q) (hc : Cover r q)
    (h : ∀ d, J (M s t r q) d ∨ J (C s q) d ∨ Strong J Z d)
    (e : World) : J (C s q) e ∨ Weak J Z e := by
  apply hi.pad _ e
  intro d
  rcases h d with hm | hi' | hz
  · apply Classical.or_iff_not_imp_left.mpr
    intro hq
    exact .inl (Classical.byContradiction (fun hn => mNoCover hi hr hc hm hn hq))
  · exact .inr (.inl hi')
  · exact .inr (.inr hz)

theorem markCut {s t r q : F} {Z : Family} (hi : Laws s q)
    (h : ∀ d, J (M s t r q) d ∨ J (C s q) d ∨ Strong J Z d)
    {e : World} (hmark : Mark J r e) : J (C s q) e ∨ Weak J Z e := by
  obtain ⟨x,rfl,hx⟩ := hmark
  by_cases hs : s = B (N x)
  · left; rw [hs]
    exact uLeft ((jN x e).mpr (.inl hx))
  by_cases hk : IsK (N x) q
  · obtain ⟨u,hu⟩ := hk
    left; rw [hu]
    exact padNeg s u x hx
  let W : Family := fun z => Z z ∨ z = x
  have hw : ∀ d, J q d ∨ J (C s q) d ∨ Strong J W d := by
    intro d
    rcases h d with hm | hi' | ⟨z,hz,hj,hnd⟩
    · apply Classical.or_iff_not_imp_left.mpr
      intro hq
      apply Classical.or_iff_not_imp_left.mpr
      intro hn
      have hc := (mBound hi hm hn).resolve_right hs
      rcases negCases hc with hnn | hk' | hq'
      · rw [jN] at hnn
        exact ⟨x, .inr rfl, Classical.byContradiction (fun h => hnn (.inl h)),
          fun h => hnn (.inr h)⟩
      · exact False.elim (hk hk')
      · exact False.elim (hq hq')
    · exact .inr (.inl hi')
    · exact .inr (.inr ⟨z,.inl hz,hj,hnd⟩)
  rcases hi.pad hw e with hi' | ⟨z,hz | rfl,hj⟩
  · exact .inl hi'
  · exact .inr ⟨z,hz,hj⟩
  · exact False.elim (hx hj)

theorem extendCut {s t r q : F} {Z W : Family} (hi : Laws s q)
    (h : ∀ d, J (M s t r q) d ∨ J (C s q) d ∨ Strong J Z d)
    (hw : ∀ d, J q d ∨ Base J s t r q d ∨ Strong J W d)
    {e : World} (hnw : ¬Weak J W e) : J (C s q) e ∨ Weak J Z e := by
  let V : Family := fun z => Z z ∨ W z
  have hv : ∀ d, J q d ∨ J (C s q) d ∨ Strong J V d := by
    intro d
    apply Classical.or_iff_not_imp_left.mpr
    intro hq
    apply Classical.or_iff_not_imp_left.mpr
    intro hn
    rcases h d with hm | hi' | ⟨z,hz,hj,hnd⟩
    · rcases hw d with hq' | (hm' | hi' | hk) | ⟨z,hz,hj,hnd⟩
      · exact False.elim (hq hq')
      · exact False.elim (hm' hm)
      · exact False.elim (hn hi')
      · exact False.elim (mNoMark hi hm hn hq hk)
      · exact ⟨z,.inr hz,hj,hnd⟩
    · exact False.elim (hn hi')
    · exact ⟨z,.inl hz,hj,hnd⟩
  rcases hi.pad hv e with hi' | ⟨z,hz | hw',hj⟩
  · exact .inl hi'
  · exact .inr ⟨z,hz,hj⟩
  · exact False.elim (hnw ⟨z,hw',hj⟩)

theorem lawsY {s t r q : F} (hi : Laws s q) (hr : Laws r q)
    (ha : ¬IsA (M s t r q) (C s q)) (hk : ¬IsK (M s t r q) (C s q)) :
    Laws (M s t r q) (C s q) := by
  apply lawsRight _ (fun _ hj => yBase (.inr (.inl hj)))
  intro Z h e hy
  rcases yCases hy with ha' | hk' | (hnm | hi' | hm) | hc | hm | ⟨W,_,hw,hnw⟩
  · exact False.elim (ha ha')
  · exact False.elim (hk hk')
  · rcases (h e).resolve_left hnm with hi' | hz
    · exact .inl hi'
    · exact .inr (strong_weak hz)
  · exact .inl hi'
  · exact markCut hi h hm
  · exact coverCut hi hr hc h e
  · exact markCut hi h hm
  · exact extendCut hi h hw hnw

/- All the implications used in each case have strictly smaller weight. -/
theorem lawsAux : ∀ n a b, wt (C a b) ≤ n → Laws a b
  | 0, a, b, hw => by rw [wt] at hw; omega
  | n+1, a, b, hw => by
      by_cases hb : b = N a
      · subst b; exact lawsB a
      by_cases ha : IsA a b
      · obtain ⟨p,q,r,s,t,rfl,rfl⟩ := ha
        exact lawsA p q r s t (lawsAux n s q (by simp only [Y,L,M,wt] at hw ⊢; omega))
      by_cases hk : IsK a b
      · obtain ⟨u,rfl⟩ := hk
        exact lawsK (lawsAux n u a (by simp only [wt] at hw ⊢; omega))
      by_cases hy : ∃ s t r q, a = M s t r q ∧ b = C s q
      · obtain ⟨s,t,r,q,rfl,rfl⟩ := hy
        exact lawsY (lawsAux n s q (by simp only [wt] at hw ⊢; omega))
          (lawsAux n r q (by simp only [M,wt] at hw ⊢; omega)) ha hk
      by_cases hl : ∃ p x, a = C p (N x)
      · obtain ⟨p,x,rfl⟩ := hl
        exact lawsL hb ha hk (lawsAux n b x (by simp only [wt] at hw ⊢; omega))
      apply lawsRight
      · apply cutEasy
        intro e ht he
        rw [jC] at ht
        rcases ht with hn | ⟨_,ha' | hk' | ⟨hj,_⟩ | ⟨s,t,r,q,h1,h2,_⟩⟩
        · exact False.elim (hn he)
        · exact False.elim (ha ha')
        · exact False.elim (hk hk')
        · exact hj
        · exact False.elim (hy ⟨s,t,r,q,h1,h2⟩)
      · exact fun _ hj => ordinary hb hj (fun p x h => False.elim (hl ⟨p,x,h⟩))

theorem laws (a b : F) : Laws a b := lawsAux _ a b (Nat.le_refl _)

/- All substitutions are handled at once by the shape test IsA. -/
theorem sound {a : F} (h : Thm A21 a) : All a := by
  induction h with
  | ax sub =>
    exact isA_all ⟨sub 0,sub 1,sub 2,sub 3,sub 4,rfl,rfl⟩
  | @mp a b _ _ himp ha =>
    exact fun e => cutCover (laws a b).cut (fun d => .inl (ha d)) (himp e)

theorem incomplete : ¬ (∀ a : F, (∀ e, a.val e = true) → Thm A21 a) := by
  intro hc
  let i := C (v 0) (v 0)
  let w : World := fun x => x = i
  have htaut : ∀ e, (N (N i)).val e = true := by
    intro e
    simp only [i, F.val]
    cases e 0 <;> rfl
  have h := sound (hc _ htaut) w
  have hn : J (N i) w := (jN i w).mpr (.inr rfl)
  rcases (jN (N i) w).mp h with h' | h'
  · exact h' hn
  · exact F.noConfusion (show N i = C (v 0) (v 0) from h')

end OMA.S_single_axiom_implication_negation_21.Separation

theorem OMA.disproof : ¬ (type_of% @OMA.S_single_axiom_implication_negation_21.main) := by
  exact OMA.S_single_axiom_implication_negation_21.Separation.incomplete
