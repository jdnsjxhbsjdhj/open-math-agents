import OMAStatements.S_mo_219659
import Mathlib.Data.List.Basic

open OMA.S_mo_219659

namespace PrefixProof

variable {K : Type}

lemma splitPrefix {a b s : List K} (h : b = a ++ s) :
    b.drop a.length = s := by
  rw [h, List.drop_left]

lemma replacePrefix {a b c s : List K} (d : List K)
    (h : b = a ++ s) (e : c = a ++ c.drop a.length) (t : List K) :
    d ++ b.drop a.length = (d ++ c.drop a.length) ++ t ↔ b = c ++ t := by
  rw [splitPrefix h, List.append_assoc, List.append_cancel_left_eq]
  conv_rhs => lhs; rw [h]
  conv_rhs => rhs; rw [e, List.append_assoc]
  rw [List.append_cancel_left_eq]

section Standard

variable {U : FilterOn K}

def std (U : FilterOn K) : ForcingPoset (PrikryCond U) where
  le := prikryLe U
  le_refl p := ⟨[], by simp, by simp, fun _ h => h⟩
  le_trans := by
    rintro p q r ⟨s, hs, hq, hp⟩ ⟨t, ht, hr, hqr⟩
    refine ⟨t ++ s, by rw [hs, ht, List.append_assoc], ?_, fun x h => hqr x (hp x h)⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (hr x) (fun h => hqr x (hq x h))

abbrev SC (p : PrikryCond U) := {r // (std U).le r p}

def smap (p q : PrikryCond U) (h : p.res = q.res) (r : SC p) : SC q :=
  ⟨⟨q.stem ++ r.val.stem.drop p.stem.length, r.val.res, r.val.hres⟩, by
    obtain ⟨s, hs, hv, hr⟩ := r.property
    exact ⟨s, congrArg (q.stem ++ ·) (splitPrefix hs), h ▸ hv, h ▸ hr⟩⟩

lemma sinv (p q : PrikryCond U) (h : p.res = q.res) (r : SC p) :
    smap q p h.symm (smap p q h r) = r := by
  obtain ⟨s, hs, _⟩ := r.property
  apply Subtype.ext
  simp only [smap, List.drop_left, splitPrefix hs, ← hs]

def siso (p q : PrikryCond U) (h : p.res = q.res) : ConeIso (std U) p q where
  toFun := smap p q h
  invFun := smap q p h.symm
  left_inv := sinv p q h
  right_inv := sinv q p h.symm
  map_le_iff := by
    intro x y
    obtain ⟨s, hs, _⟩ := x.property
    obtain ⟨t, ht, _⟩ := y.property
    change prikryLe U _ _ ↔ prikryLe U _ _
    unfold prikryLe
    apply exists_congr
    intro u
    exact and_congr (replacePrefix q.stem hs (by rw [splitPrefix ht, ht]) u) Iff.rfl

end Standard

lemma trunkSplit {U : K → FilterOn K} {A : K → K → Prop}
    {r p : VarPrikryCond U A} {s : List K}
    (h : fullTrunk r = fullTrunk p ++ s) :
    r.init = p.init ++ r.init.drop p.init.length := by
  unfold fullTrunk at h
  rw [List.append_assoc] at h
  have g := congrArg List.dropLast h
  rw [List.dropLast_append_of_ne_nil (by simp : [p.last] ++ s ≠ [])] at g
  simp at g
  rw [splitPrefix g]
  exact g

section Variant

variable {U : K → FilterOn K} {A : K → K → Prop}

lemma joinPath {f g : List K → K → Prop} {s t : List K}
    (hs : ValidPath f s) (ht : ValidPath g t)
    (sub : ∀ u x, g u x → f (s ++ u) x) : ValidPath f (s ++ t) := by
  induction s generalizing f with
  | cons x s ih =>
    rw [ValidPath] at hs
    exact ⟨hs.1, ih hs.2 sub⟩
  | nil =>
    induction t generalizing f g with
    | nil => trivial
    | cons x t ih =>
      rw [ValidPath] at ht
      exact ⟨sub [] x ht.1, ih (f := fun u => f (x :: u))
        (g := fun u => g (x :: u)) ht.2 trivial (fun u => sub (x :: u))⟩

def variant (U : K → FilterOn K) (A : K → K → Prop) :
    ForcingPoset (VarPrikryCond U A) where
  le := varPrikryLe U A
  le_refl p := ⟨[], by simp, trivial, fun _ _ h => h⟩
  le_trans := by
    rintro p q r ⟨s, hs, hv, hp⟩ ⟨t, ht, hw, hq⟩
    refine ⟨t ++ s, by rw [hs, ht, List.append_assoc], joinPath hw hv hq, ?_⟩
    intro u x hx
    rw [List.append_assoc]
    exact hq _ _ (hp u x hx)

abbrev VC (p : VarPrikryCond U A) := {r // (variant U A).le r p}

def swap (p q r : VarPrikryCond U A) : VarPrikryCond U A :=
  { r with init := q.init ++ r.init.drop p.init.length }

lemma swapTrunk (p q r : VarPrikryCond U A) {s : List K}
    (hs : fullTrunk r = fullTrunk p ++ s) (hl : p.last = q.last) :
    fullTrunk (swap p q r) = fullTrunk q ++ s := by
  have he := trunkSplit hs
  unfold fullTrunk at *
  rw [he, List.append_assoc, List.append_assoc] at hs
  simp only [swap, List.append_assoc, List.append_cancel_left_eq]
  rw [← hl]
  exact List.append_cancel_left hs

def vmap (p q : VarPrikryCond U A) (hl : p.last = q.last)
    (h : p.suc = q.suc) (r : VC p) : VC q :=
  ⟨swap p q r.val, by
    obtain ⟨s, hs, hv, hr⟩ := r.property
    refine ⟨s, swapTrunk p q _ hs hl, ?_, ?_⟩
    · rw [← h]; exact hv
    · rw [← h]; exact hr⟩

lemma vinv (p q : VarPrikryCond U A) (hl : p.last = q.last)
    (h : p.suc = q.suc) (r : VC p) :
    vmap q p hl.symm h.symm (vmap p q hl h r) = r := by
  obtain ⟨s, hs, _⟩ := r.property
  apply Subtype.ext
  simp only [vmap, swap, List.drop_left, ← trunkSplit hs]

def viso (p q : VarPrikryCond U A) (hl : p.last = q.last)
    (h : p.suc = q.suc) : ConeIso (variant U A) p q where
  toFun := vmap p q hl h
  invFun := vmap q p hl.symm h.symm
  left_inv := vinv p q hl h
  right_inv := vinv q p hl.symm h.symm
  map_le_iff := by
    intro x y
    obtain ⟨s, hs, _⟩ := x.property
    obtain ⟨t, ht, _⟩ := y.property
    change varPrikryLe U A _ _ ↔ varPrikryLe U A _ _
    unfold varPrikryLe
    apply exists_congr
    intro u
    refine and_congr ?_ Iff.rfl
    simp only [vmap]
    rw [swapTrunk p q _ hs hl, swapTrunk p q _ ht hl, hs, ht]
    simp only [List.append_assoc, List.append_cancel_left_eq]

lemma pathReach (a : K) (f : List K → K → Prop) (s : List K)
    (sub : ∀ u x, f u x → A (lastOf a u) x) (h : ValidPath f s) :
    Reachable A a (lastOf a s) := by
  induction s generalizing a f with
  | nil => exact .refl _
  | cons x s ih =>
    rw [ValidPath] at h
    exact .step (sub [] x h.1) (ih x (fun u => f (x :: u))
      (fun u => sub (x :: u)) h.2)

lemma lastEq (a b : K) (s : List K) : lastOf a (s ++ [b]) = b := by
  induction s generalizing a with
  | nil => rfl
  | cons x s ih => exact ih x

lemma reaches (r p : VarPrikryCond U A) (h : varPrikryLe U A r p) :
    Reachable A p.last r.last := by
  obtain ⟨s, hs, hv, _⟩ := h
  have he := trunkSplit hs
  unfold fullTrunk at hs
  rw [he, List.append_assoc, List.append_assoc] at hs
  have eq := congrArg (lastOf p.last) (List.append_cancel_left hs)
  rw [lastEq] at eq
  rw [eq]
  exact pathReach _ _ s p.hsuc_sub hv

end Variant

section Rigidity

variable {A : Nat → Nat → Prop} {i j k : Nat}

lemma peel (h : Reachable A i k) :
    i = k ∨ ∃ b, Reachable A i b ∧ A b k := by
  induction h with
  | refl => exact Or.inl rfl
  | @step a b c e _ ih =>
    right
    rcases ih with rfl | ⟨d, hd, he⟩
    · exact ⟨a, .refl _, e⟩
    · exact ⟨d, .step e hd, he⟩

lemma comparable (uniq : ∀ i j x, A i x → A j x → i = j)
    (inc : ∀ i x, A i x → i < x)
    (h : Reachable A i k) (g : Reachable A j k) :
    Reachable A i j ∨ Reachable A j i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases peel h with rfl | ⟨b, hb, eb⟩
    · exact Or.inr g
    rcases peel g with rfl | ⟨c, hc, ec⟩
    · exact Or.inl h
    obtain rfl := uniq b c k eb ec
    exact ih b (inc b k eb) hb hc

lemma small (h : Reachable (fun i x : Nat => x = 2 * i + 2) i k) (hk : k < 2) :
    i = k := by
  rcases peel h with e | ⟨b, _, eb⟩
  · exact e
  · change k = 2 * b + 2 at eb
    omega

end Rigidity

end PrefixProof

open PrefixProof

theorem OMA.solution : type_of% @OMA.S_mo_219659.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro P F T hom down dense inv ⟨p, hp⟩ q
    apply dense q
    intro r _
    obtain ⟨a, b, ha, hb, iso⟩ := hom p r
    exact ⟨b, hb, (inv a b iso).mp (down p a ha hp)⟩
  · intro K U
    refine ⟨std U, fun _ _ => Iff.rfl, ?_⟩
    intro p q
    have hm := U.inter p.res q.res p.hres q.hres
    let a : PrikryCond U := ⟨p.stem, _, hm⟩
    let b : PrikryCond U := ⟨q.stem, _, hm⟩
    exact ⟨a, b, ⟨[], by simp [a], by simp, fun _ h => h.1⟩,
      ⟨[], by simp [b], by simp, fun _ h => h.2⟩, ⟨siso a b rfl⟩⟩
  · intro K U A
    refine ⟨variant U A, fun _ _ => Iff.rfl, ?_⟩
    intro p q hl
    let f := fun s x => p.suc s x ∧ q.suc s x
    have hm (s) : (U (lastOf p.last s)).mem (f s) := by
      exact (U _).inter _ _ (p.hsuc_mem s) (by rw [hl]; exact q.hsuc_mem s)
    let a : VarPrikryCond U A :=
      ⟨p.init, p.last, f, hm, fun s x h => p.hsuc_sub s x h.1⟩
    let b : VarPrikryCond U A :=
      ⟨q.init, q.last, f, by rw [← hl]; exact hm, fun s x h => q.hsuc_sub s x h.2⟩
    exact ⟨a, b, ⟨[], by simp [fullTrunk, a], trivial, fun _ _ h => h.1⟩,
      ⟨[], by simp [fullTrunk, b], trivial, fun _ _ h => h.2⟩, ⟨viso a b hl rfl⟩⟩
  · exact fun _ _ => reaches
  · exact fun _ uniq inc _ _ _ => comparable uniq inc
  · rintro U p q hp hq ⟨a, b, ha, hb, he⟩
    have x := reaches a p ha
    have y := reaches b q hb
    rw [hp, he] at x
    rw [hq] at y
    rcases comparable (A := fun i x => x = 2 * i + 2)
      (by intros; omega) (by intros; omega) x y with h | h
    · exact Nat.zero_ne_one (small h (by decide))
    · exact Nat.zero_ne_one (small h (by decide)).symm
