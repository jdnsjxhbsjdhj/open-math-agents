import OMAStatements.S_mo_120381
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Perm


theorem OMA.solution : type_of% @OMA.S_mo_120381.main := by
  intro N M
  simp [Fintype.card_sum, pow_mul]

namespace NORSubset
open Finset OMA.S_mo_120381.NORSubset

theorem count (N M : ℕ) :
    Fintype.card (Diagram N M) =
      ∑ k ∈ range N, N.choose (k+1) * (M + (k+1)) ^ (2*(k+1)) := by
  unfold Diagram
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_sigma]
  have h : ∀ s : Gates N (i.val+1),
      Fintype.card (↥s.val → Fin 2 → (Fin M ⊕ ↥s.val)) =
      (M + (i.val+1)) ^ (2*(i.val+1)) := by
    intro s
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_coe, s.property, pow_mul]
  simp_rw [h]
  rw [sum_const, nsmul_eq_mul, card_univ]
  simp [Gates]

theorem countUnordered (N M : ℕ) :
    Fintype.card (Unordered N M) =
      ∑ k ∈ range N, N.choose (k+1) * (M + (k+1) + 1).choose 2 ^ (k+1) := by
  unfold Unordered
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_sigma]
  have h : ∀ s : Gates N (i.val+1),
      Fintype.card (↥s.val → Sym2 (Fin M ⊕ ↥s.val)) =
      (M + (i.val+1) + 1).choose 2 ^ (i.val+1) := by
    intro s
    rw [Fintype.card_fun, Sym2.card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_coe, s.property]
  simp_rw [h]
  rw [sum_const, nsmul_eq_mul, card_univ]
  simp [Gates]

end NORSubset

/- MO 120381, gate renaming with interchangeable pins, following #167294.
The receiver type is the active set, canonically modelled by Fin k.
No output, acyclicity, reachability or distinct-source conditions. -/
noncomputable section
open Equiv Function Finset
open scoped Classical
namespace NOR
variable {A B : Type}

abbrev Fix (f : A → A) := {x // f x = x}

theorem two [Fintype A] (p : A → Prop) [DecidablePred p]
    (x y : A) (h : x ≠ y) (hp : ∀ z, p z ↔ z = x ∨ z = y) :
    Fintype.card {z // p z} = 2 := by
  rw [Fintype.card_subtype]
  have e : univ.filter p = {x,y} := by ext z; simp [hp]
  rw [e]; simp [h]

variable [Fintype A] [DecidableEq A]
abbrev Tagged (f : A → A) := (Fix f × Fix f) ⊕ Fix (f ∘ f)

def forget (f : A → A) : Tagged f → Fix (Sym2.map f)
  | .inl (x,y) => ⟨s(x.val,y.val), by simp [x.property,y.property]⟩
  | .inr x => ⟨s(x.val,f x.val), by
      have h : f (f x.val) = x.val := x.property
      rw [Sym2.map_mk,h,Sym2.eq_swap]⟩

theorem fiber (f : A → A) (q : Fix (Sym2.map f)) :
    Fintype.card {z // forget f z = q} = 2 := by
  obtain ⟨q,h⟩ := q
  induction q using Sym2.inductionOn with
  | _ x y =>
    rw [Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · by_cases e : x = y
      · subst e
        apply two _ (.inl (⟨x,hx⟩,⟨x,hx⟩)) (.inr ⟨x,by simp [hx]⟩) (by simp)
        rintro (⟨a,b⟩|a) <;> simp [forget, Subtype.ext_iff]; grind
      · apply two _ (.inl (⟨x,hx⟩,⟨y,hy⟩)) (.inl (⟨y,hy⟩,⟨x,hx⟩))
          (by simp [Subtype.ext_iff,e])
        rintro (⟨a,b⟩|a) <;> simp [forget, Subtype.ext_iff]; grind
    · by_cases e : x = y
      · subst e
        apply two _ (.inl (⟨x,hx⟩,⟨x,hx⟩)) (.inr ⟨x,by simp [hx]⟩) (by simp)
        rintro (⟨a,b⟩|a) <;> simp [forget, Subtype.ext_iff]; grind
      · apply two _ (.inr ⟨x,by change f (f x) = x; rw [hx,hy]⟩)
          (.inr ⟨y,by change f (f y) = y; rw [hy,hx]⟩) (by intro H; exact e (congrArg Subtype.val (Sum.inr.inj H)))
        rintro (⟨a,b⟩|a)
        · have ha := a.property
          simp [forget, Subtype.ext_iff]; grind
        · simp [forget, Subtype.ext_iff]; grind

theorem pins (f : A → A) :
    Fintype.card (Fix (Sym2.map f)) =
    (Fintype.card (Fix f)^2 + Fintype.card (Fix (f ∘ f))) / 2 := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (forget f))
  rw [Fintype.card_sigma] at h
  simp only [fiber, sum_const, card_univ, smul_eq_mul, Tagged,
    Fintype.card_sum, Fintype.card_prod] at h
  rw [sq, ← h, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/- Cycles include singletons. Each is coordinatized starting at its quotient representative. -/
abbrev Cy (p : Perm A) := Quotient (Perm.SameCycle.setoid p)
def len (p : Perm A) (c : Cy p) := minimalPeriod p c.out
def atN (p : Perm A) (c : Cy p) (n : ℕ) := p^[n] c.out

omit [Fintype A] [DecidableEq A] in
theorem class_at (p : Perm A) (c : Cy p) (n : ℕ) :
    Quotient.mk (Perm.SameCycle.setoid p) (atN p c n) = c := by
  refine Eq.trans ?_ c.out_eq
  apply Quotient.sound
  unfold atN
  rw [p.iterate_eq_pow]
  exact (Perm.SameCycle.refl p c.out).pow_right.symm

omit [DecidableEq A] in
theorem cover (p : Perm A) (x : A) : ∃ c n, atN p c n = x := by
  let c : Cy p := Quotient.mk _ x
  have h : p.SameCycle c.out x := Quotient.mk_out (s := Perm.SameCycle.setoid p) x
  obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
  exact ⟨c,n,by unfold atN; rw [p.iterate_eq_pow]; exact hn⟩

omit [DecidableEq A] in
theorem positive (p : Perm A) (c : Cy p) : 0 < len p c := by
  apply minimalPeriod_pos_iff_mem_periodicPts.mpr
  refine ⟨orderOf p, orderOf_pos p, ?_⟩
  change p^[orderOf p] c.out = _
  rw [p.iterate_eq_pow,pow_orderOf_eq_one]; rfl

omit [DecidableEq A] in
theorem coordEq (p : Perm A) (c : Cy p) (i j : ℕ) :
    atN p c i = atN p c j ↔ i % len p c = j % len p c := by
  have h : IsPeriodicPt p (len p c) c.out := isPeriodicPt_minimalPeriod _ _
  unfold len at h ⊢
  rw [← iterate_eq_iterate_iff_of_lt_minimalPeriod
    (f := ⇑p) (x := c.out) (Nat.mod_lt i (positive p c)) (Nat.mod_lt j (positive p c)),
    h.iterate_mod_apply, h.iterate_mod_apply]
  rfl

def coords (p : Perm A) : (Σ c : Cy p, Fin (len p c)) ≃ A :=
  Equiv.ofBijective (fun z => atN p z.1 z.2.val) (by
    constructor
    · rintro ⟨c,i⟩ ⟨d,j⟩ (h : atN p c i.val = atN p d j.val)
      have e : c = d := by rw [← class_at p c i.val,h,class_at]
      subst d
      have he := (coordEq p c _ _).mp h
      rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at he
      rw [Fin.ext he]
    · intro x
      obtain ⟨c,n,rfl⟩ := cover p x
      exact ⟨⟨c,⟨n % len p c,Nat.mod_lt _ (positive p c)⟩⟩,
        (isPeriodicPt_minimalPeriod p c.out).iterate_mod_apply n⟩)

/-- A fixed wiring is specified by one periodic choice per receiver cycle. -/
def transport (p : Perm A) (g : B → B) :
    {w : A → B // Semiconj w p g} ≃ (∀ c : Cy p, Fix (g^[len p c])) :=
  Equiv.ofBijective (fun w c => ⟨w.val c.out, by
    rw [← w.property.iterate_right (len p c) c.out]
    exact congrArg w.val (isPeriodicPt_minimalPeriod p c.out).eq⟩) (by
    constructor
    · intro u v h
      apply Subtype.ext
      funext x
      obtain ⟨c,n,rfl⟩ := cover p x
      unfold atN
      rw [u.property.iterate_right n c.out,v.property.iterate_right n c.out]
      exact congrArg (g^[n]) (congrArg Subtype.val (congrFun h c))
    · intro b
      let w : A → B := fun x =>
        let z := (coords p).symm x
        g^[z.2.val] (b z.1).val
      have hw (c : Cy p) (i : Fin (len p c)) :
          w (coords p ⟨c,i⟩) = g^[i.val] (b c).val := by
        exact congrArg (fun z : Σ c : Cy p, Fin (len p c) => g^[z.2.val] (b z.1).val)
          ((coords p).symm_apply_apply ⟨c,i⟩)
      have eval (c : Cy p) (n : ℕ) : w (atN p c n) = g^[n] (b c).val := by
        let i : Fin (len p c) := ⟨n % len p c,Nat.mod_lt _ (positive p c)⟩
        have e : coords p ⟨c,i⟩ = atN p c n :=
          (isPeriodicPt_minimalPeriod p c.out).iterate_mod_apply n
        rw [← e, hw]
        exact IsPeriodicPt.iterate_mod_apply (show IsPeriodicPt g (len p c) (b c).val
          from (b c).property) n
      have h : Semiconj w p g := by
        intro x
        obtain ⟨c,n,rfl⟩ := cover p x
        rw [show p (atN p c n) = atN p c (n+1) from
          (iterate_succ_apply' p n c.out).symm, eval, eval, iterate_succ_apply']
      exact ⟨⟨w,h⟩,funext fun c => Subtype.ext (eval c 0)⟩)

abbrev Wire (A : Type) (M : ℕ) := A → Sym2 (Fin M ⊕ A)
def src (M : ℕ) (p : Perm A) : Fin M ⊕ A → Fin M ⊕ A := Sum.map id p

local instance rename (M : ℕ) : MulAction (Perm A) (Wire A M) where
  smul p w := fun x => Sym2.map (src M p) (w (p⁻¹ x))
  one_smul w := by
    have h : src M (1 : Perm A) = id := by funext x; cases x <;> rfl
    funext x
    change Sym2.map (src M (1 : Perm A)) (w x) = _
    rw [h,Sym2.map_id]; rfl
  mul_smul p q w := by
    have h : src M (p*q) = src M p ∘ src M q := by funext x; cases x <;> rfl
    funext x
    change Sym2.map (src M (p*q)) _ = Sym2.map (src M p) (Sym2.map (src M q) _)
    rw [Sym2.map_map,h]; rfl


def fixedEquiv (M : ℕ) (p : Perm A) :
    MulAction.fixedBy (Wire A M) p ≃ {w : Wire A M // Semiconj w p (Sym2.map (src M p))} :=
  Equiv.subtypeEquivRight (by
    intro w
    change ((fun x => Sym2.map (src M p) (w (p⁻¹ x))) = w) ↔ _
    constructor
    · intro h x
      simpa using (congrFun h (p x)).symm
    · intro h
      funext x
      simpa using (h (p⁻¹ x)).symm)

def F (M : ℕ) (p : Perm A) (t : ℕ) :=
  M + ∑ c : Cy p, if len p c ∣ t then len p c else 0

theorem sources (M : ℕ) (p : Perm A) (t : ℕ) :
    Fintype.card (Fix ((src M p)^[t])) = F M p t := by
  have ext (x : Fin M) : (src M p)^[t] (.inl x) = .inl x :=
    (show IsFixedPt (src M p) (.inl x) from rfl).iterate t
  have gate (x : A) : (src M p)^[t] (.inr x) = .inr (p^[t] x) :=
    ((show Semiconj Sum.inr p (src M p) from fun _ => rfl).iterate_right t x).symm
  rw [Fintype.card_subtype, ← show (∑ x : Fin M ⊕ A,
    if (src M p)^[t] x = x then 1 else 0 : ℕ) =
    (univ.filter fun x => (src M p)^[t] x = x).card by simp, Fintype.sum_sum_type]
  simp only [ext, gate, Sum.inr.injEq, ↓reduceIte, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  unfold F
  congr 1
  rw [← Equiv.sum_comp (coords p), Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  have test (i : Fin (len p c)) : p^[t] (coords p ⟨c,i⟩) = coords p ⟨c,i⟩ ↔ len p c ∣ t := by
    change p^[t] (p^[i.val] c.out) = p^[i.val] c.out ↔ _
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply,
      (p.injective.iterate i.val).eq_iff]
    exact isPeriodicPt_iff_minimalPeriod_dvd
  simp only [test,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  split <;> simp

theorem iterMap (f : B → B) (d : ℕ) : (Sym2.map f)^[d] = Sym2.map (f^[d]) := by
  induction d with
  | zero => exact Sym2.map_id.symm
  | succ d ih =>
    funext x
    rw [iterate_succ_apply,ih,Sym2.map_map]
    rfl

def factor (M : ℕ) (p : Perm A) (d : ℕ) :=
  (F M p d ^ 2 + F M p (2*d)) / 2

theorem fixedCount (M : ℕ) (p : Perm A) :
    Fintype.card (MulAction.fixedBy (Wire A M) p) =
      ∏ c : Cy p, factor M p (len p c) := by
  rw [Fintype.card_congr ((fixedEquiv M p).trans (transport p _)), Fintype.card_pi]
  apply prod_congr rfl
  intro c _
  unfold factor
  rw [iterMap]
  rw [pins,sources, ← iterate_add, ← two_mul, sources]

abbrev Orbits (k M : ℕ) := Quotient (MulAction.orbitRel (Perm (Fin k)) (Wire (Fin k) M))

theorem burnside (k M : ℕ) :
    Fintype.card (Orbits k M) =
      (∑ p : Perm (Fin k), ∏ c : Cy p, factor M p (len p c)) / k.factorial := by
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Perm (Fin k)) (Wire (Fin k) M)
  have e (p : Perm (Fin k)) : Fintype.card (MulAction.fixedBy (Wire (Fin k) M) p) =
      ∏ c : Cy p, factor M p (len p c) := by
    exact fixedCount M p
  simp_rw [e] at h
  rw [h,Fintype.card_perm,Fintype.card_fin,Nat.mul_div_cancel _ (Nat.factorial_pos _)]

abbrev Diagram (N M : ℕ) := Σ i : Fin N, Orbits (i.val+1) M

theorem count (N M : ℕ) :
    Fintype.card (Diagram N M) =
      ∑ i ∈ range N, (∑ p : Perm (Fin (i+1)),
        ∏ c : Cy p, factor M p (len p c)) / (i+1).factorial := by
  unfold Diagram
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => burnside _ _

def lengths (p : Perm A) := univ.image (len p)
def multiplicity (p : Perm A) (d : ℕ) := (univ.filter fun c => len p c = d).card

omit [DecidableEq A] in
theorem F_grouped (M : ℕ) (p : Perm A) (t : ℕ) :
    F M p t = M + ∑ j ∈ lengths p, if j ∣ t then j * multiplicity p j else 0 := by
  unfold F lengths multiplicity
  congr 1
  rw [Finset.sum_comp (s := univ) (fun j : ℕ => if j ∣ t then j else 0) (len p)]
  apply sum_congr rfl
  intro j _
  split <;> simp [mul_comm]

/-- Issue #167294, grouped by all positive cycle lengths that occur. -/
theorem general (N M : ℕ) :
    Fintype.card (Diagram N M) =
      ∑ i ∈ range N, (∑ p : Perm (Fin (i+1)),
        ∏ d ∈ lengths p, ((F M p d ^ 2 + F M p (2*d)) / 2) ^ multiplicity p d)
        / (i+1).factorial := by
  rw [count]
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro p _
  exact Finset.prod_comp (s := univ) (factor M p) (len p)


/- Bridge to the active subsets in #331271. A numbering is any equivalence
from the chosen subtype to Fin k. External names are never permuted. -/
def number {k M : ℕ} (e : A ≃ Fin k) (w : Wire A M) : Wire (Fin k) M :=
  fun x => Sym2.map (Sum.map id e) (w (e.symm x))

omit [Fintype A] [DecidableEq A] in
theorem independent {k M : ℕ} (e f : A ≃ Fin k) (w : Wire A M) :
    (Quotient.mk _ (number e w) : Orbits k M) = Quotient.mk _ (number f w) := by
  apply Quotient.sound
  let p : Perm (Fin k) := f.symm.trans e
  refine ⟨p, ?_⟩
  funext x
  change Sym2.map (src M p) (Sym2.map (Sum.map id f) (w (f.symm (f (e.symm x))))) =
    Sym2.map (Sum.map id e) (w (e.symm x))
  rw [f.symm_apply_apply, Sym2.map_map]
  have h : src M p ∘ Sum.map (id : Fin M → Fin M) f = Sum.map id e := by
    funext z
    cases z <;> simp [src,p]
  rw [h]

open OMA.S_mo_120381.NORSubset

def forgetNames {N M : ℕ} (u : Unordered N M) : Diagram N M :=
  ⟨u.1, Quotient.mk _ (number (Fintype.equivFinOfCardEq
    ((Fintype.card_coe u.2.1.val).trans u.2.1.property)) u.2.2)⟩

theorem onto (N M : ℕ) : Surjective (@forgetNames N M) := by
  rintro ⟨i,q⟩
  obtain ⟨w,rfl⟩ := Quotient.exists_rep q
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin N))) (n := i.val+1) (by rw [card_univ,Fintype.card_fin]; exact i.isLt)
  let a : Gates N (i.val+1) := ⟨s,hs⟩
  let e : ↥a.val ≃ Fin (i.val+1) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe a.val).trans a.property)
  let u : Wire (↥a.val) M := fun x => Sym2.map (Sum.map id e.symm) (w (e x))
  have h : number e u = w := by
    funext x
    have h' : Sum.map (id : Fin M → Fin M) e ∘ Sum.map id e.symm = id := by
      funext z
      cases z <;> simp
    unfold number u
    rw [e.apply_symm_apply,Sym2.map_map,h',Sym2.map_id]; rfl
  refine ⟨⟨i,a,u⟩,?_⟩
  change (⟨i,Quotient.mk _ (number e u)⟩ : Diagram N M) = _
  rw [h]
end NOR
