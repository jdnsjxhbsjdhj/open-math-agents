import OMAStatements.S_mo_167498
import Mathlib

open OMA.S_mo_167498
namespace Artin

section
variable {V : Type} [DecidableEq V] {K : V → Type} [∀ v, CommGroup (K v)]
  {U : ∀ v, UnitSubgroup (K v)} {G : Type} [CommGroup G]
  {ψ : ∀ v, K v → G}

def Good (ψ : ∀ v, K v → G) (x : Idele K U) (s : List V) :=
  ∀ v, v ∉ s → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1

lemma cover (h : IsUnramifiedAE U ψ) (x : Idele K U) :
    ∃ s, List.Nodup s ∧ Good ψ x s := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := x.fin_support
  refine ⟨(a ++ b).dedup, List.nodup_dedup _, fun v hv => ?_⟩
  simp at hv
  exact ⟨hb v hv.2, ha v hv.1⟩

noncomputable def F (ψ : ∀ v, K v → G) (x : Idele K U) :=
  ∏ᶠ v, ψ v (x.val v)

lemma supp {x : Idele K U} {s : List V} (hs : Good ψ x s) :
    Function.mulSupport (fun v => ψ v (x.val v)) ⊆ (s.toFinset : Set V) := by
  intro v hv
  by_contra hn
  obtain ⟨a,b⟩ := hs v (by simpa using hn)
  exact hv (b _ a)

lemma finite (h : IsUnramifiedAE U ψ) (x : Idele K U) :
    Function.HasFiniteMulSupport (fun v => ψ v (x.val v)) := by
  obtain ⟨s,_,hs⟩ := cover h x
  exact s.toFinset.finite_toSet.subset (supp hs)

lemma formula (s : List V) (x : Idele K U) (hn : s.Nodup) (hs : Good ψ x s) :
    F ψ x = listProd (s.map fun v => ψ v (x.val v)) := by
  unfold F
  rw [finprod_eq_prod_of_mulSupport_subset _ (supp hs), List.prod_toFinset _ hn]
  generalize s.map _ = l
  clear hn hs
  induction l <;> simp_all [listProd]

lemma oneF (h : ∀ v, IsGroupHom (ψ v)) : F ψ (ideleOne (U := U)) = 1 := by
  simp [F, ideleOne, fun v => (h v).1]

lemma mulF (h : ∀ v, IsGroupHom (ψ v)) (r : IsUnramifiedAE U ψ) (x y : Idele K U) :
    F ψ (ideleMul x y) = F ψ x * F ψ y := by
  simp only [F, ideleMul, fun v => (h v).2]
  exact finprod_mul_distrib (finite r x) (finite r y)

lemma locF (h : ∀ v, IsGroupHom (ψ v)) (v : V) (a : K v) :
    F ψ (embedLocal (U := U) v a) = ψ v a := by
  unfold F
  rw [finprod_eq_single _ v]
  · simp [embedLocal]
  · intro w hw
    simp [embedLocal, hw, (h w).1]

lemma uniqueF (h : ∀ v, IsGroupHom (ψ v)) (r : IsUnramifiedAE U ψ)
    (f : Idele K U → G) (hm : ∀ x y, f (ideleMul x y) = f x * f y)
    (hl : ∀ v a, f (embedLocal v a) = ψ v a)
    (hu : ∀ x : Idele K U, (∀ v, (U v).mem (x.val v) → ψ v (x.val v) = 1) →
      (∀ v, (U v).mem (x.val v)) → f x = 1) (x : Idele K U) : f x = F ψ x := by
  obtain ⟨s,hn,hs⟩ := cover r x
  clear hn
  replace hs : ∀ w, w ∉ s → (U w).mem (x.val w) ∧ ψ w (x.val w) = 1 :=
    fun w hw => ⟨(hs w hw).1, (hs w hw).2 _ (hs w hw).1⟩
  induction s generalizing x with
  | nil =>
    rw [hu x (fun v _ => (hs v (by simp)).2) (fun v => (hs v (by simp)).1)]
    simp [F, fun v => (hs v (by simp)).2]
  | cons v s ih =>
    let y := embedLocal (U := U) v (x.val v)⁻¹
    have hy : ∀ w, w ∉ s → (U w).mem ((ideleMul x y).val w) ∧ ψ w ((ideleMul x y).val w) = 1 := by
      intro w hw
      by_cases e : w = v
      · subst w
        simp [ideleMul, y, embedLocal, (U v).one_mem, (h v).1]
      · simpa [ideleMul, y, embedLocal, e] using hs w (by simp [e,hw])
    have eq := ih _ hy
    rw [hm, mulF h r, show f y = F ψ y from (hl _ _).trans (locF h _ _).symm] at eq
    exact mul_right_cancel eq

lemma generated (r : IsUnramifiedAE U ψ) (x : Idele K U) :
    InGeneratedByLocalImages ψ (F ψ x) := by
  obtain ⟨s,hn,hs⟩ := cover r x
  refine ⟨s.map (fun v => ⟨v,x.val v⟩), ?_⟩
  rw [formula s x hn hs, List.map_map]
  rfl

lemma realize (h : ∀ v, IsGroupHom (ψ v)) (r : IsUnramifiedAE U ψ)
    {g : G} (hg : InGeneratedByLocalImages ψ g) : ∃ x : Idele K U, F ψ x = g := by
  obtain ⟨l,rfl⟩ := hg
  induction l with
  | nil => exact ⟨ideleOne, oneF h⟩
  | cons p l ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨ideleMul (embedLocal p.1 p.2) x, ?_⟩
    rw [mulF h r, locF h, hx]
    rfl

lemma project {H : Type} [CommGroup H] {φ : ∀ v, K v → H}
    {p : G → H} (hp : IsGroupHom p) (r : IsUnramifiedAE U ψ)
    (hc : ∀ v a, p (ψ v a) = φ v a) (x : Idele K U) :
    p (F ψ x) = F φ x := by
  obtain ⟨s,hn,hs⟩ := cover r x
  have ht : Good φ x s := by
    intro v hv
    refine ⟨(hs v hv).1, fun u hu => ?_⟩
    rw [← hc, (hs v hv).2 u hu, hp.1]
  rw [formula s x hn hs, formula s x hn ht]
  clear hn hs ht
  induction s <;> simp_all [listProd, hp.1, hp.2]

end

section
open Polynomial
variable {k : Type} [Field k] [DecidableEq k]

noncomputable def P : List k → k[X]
  | [] => 0
  | a :: l => C a + X * P l

lemma zeroP (l : List k) : P l = 0 ↔ polyTrim l = [] := by
  induction l with
  | nil => simp [P, polyTrim]
  | cons a l ih =>
    have e : P (a :: l) = 0 ↔ P l = 0 ∧ a = 0 := by
      constructor
      · intro h
        have ha : a = 0 := by simpa [P] using congrArg constantCoeff h
        simpa [P,ha] using h
      · rintro ⟨h,rfl⟩
        simp [P,h]
    rw [e, ih, polyTrim]
    split <;> simp_all

lemma trim {l m : List k} : polyTrim l = polyTrim m ↔ P l = P m := by
  induction l generalizing m with
  | nil => change [] = polyTrim m ↔ 0 = P m
           exact eq_comm.trans ((zeroP m).symm.trans eq_comm)
  | cons a l ih =>
    cases m with
    | nil => rw [P, zeroP]; rfl
    | cons b m =>
      have e : P (a :: l) = P (b :: m) ↔ a = b ∧ P l = P m := by
        constructor
        · intro h
          have ha : a = b := by simpa [P] using congrArg constantCoeff h
          subst b
          exact ⟨rfl, mul_left_cancel₀ X_ne_zero (add_left_cancel h)⟩
        · rintro ⟨rfl,h⟩
          simp [P,h]
      rw [e, ← ih, polyTrim, polyTrim]
      split <;> split <;> grind

lemma info (l : List k) :
    polyDeg l = (P l).natDegree ∧ polyLead l = (P l).leadingCoeff := by
  induction l with
  | nil => simp [polyDeg, polyLead, P, polyTrim]
  | cons a l ih =>
    by_cases h : P l = 0
    · simp [polyDeg, polyLead, P, polyTrim, (zeroP l).mp h, h]
      split <;> simp_all
    have hn := mt (zeroP l).mpr h
    have hd : (C a).degree < (X * P l).degree := by
      apply degree_lt_degree
      simp [natDegree_X_mul h]
    rw [P, natDegree_add_eq_right_of_degree_lt hd, leadingCoeff_add_of_degree_lt hd,
      natDegree_X_mul h, leadingCoeff_mul, leadingCoeff_X, one_mul, ← ih.1, ← ih.2]
    have hl := List.length_pos_iff.mpr hn
    have hr : (polyTrim l).reverse ≠ [] := by simpa using hn
    simp only [polyDeg, polyLead, polyTrim, hn, false_and, if_false, List.length_cons,
      List.reverse_cons]
    constructor
    · omega
    · cases e : (polyTrim l).reverse <;> simp_all

lemma scale (c : k) (p : List k) : P (polyScale c p) = C c * P p := by
  induction p <;> simp [polyScale,P, *] <;> ring

lemma plus (p q : List k) : P (polyAdd p q) = P p + P q := by
  induction p generalizing q with
  | nil => simp [polyAdd,P]
  | cons a p ih => cases q <;> simp [polyAdd,P,ih] <;> ring

lemma times (p q : List k) : P (polyMul p q) = P p * P q := by
  induction p <;> simp [polyMul,plus,scale,P, *] <;> ring

lemma app (l m : List (List k)) :
    P (polyProd (l ++ m)) = P (polyProd l) * P (polyProd m) := by
  induction l <;> simp [polyProd,times,P, *,mul_assoc]

lemma degs (l : List (List k)) (h : ∀ p ∈ l, polyIsMonic p ∧ polyIsIrred p) :
    P (polyProd l) ≠ 0 ∧ natListSum (l.map polyDeg) = (P (polyProd l)).natDegree := by
  induction l with
  | nil => simp [polyProd,P,natListSum]
  | cons p l ih =>
    have hp := mt (zeroP p).mp (h p (by simp)).1.1
    obtain ⟨hn,he⟩ := ih (fun q hq => h q (by simp [hq]))
    simp [polyProd,times,mul_ne_zero hp hn,natDegree_mul hp hn,natListSum,he,(info p).1]

lemma total {f : List k} {c : k} {l : List (List k)} (hc : c ≠ 0)
    (h : ∀ p ∈ l, polyIsMonic p ∧ polyIsIrred p)
    (e : polyTrim f = polyTrim (polyScale c (polyProd l))) :
    natListSum (l.map polyDeg) = polyDeg f := by
  rw [(info f).1, trim.mp e, scale, natDegree_C_mul hc, (degs l h).2]

lemma splitDeg {f a b : List k} (hn : P f ≠ 0)
    (e : polyTrim (polyMul a b) = polyTrim f) :
    P a ≠ 0 ∧ P b ≠ 0 ∧ polyDeg f = polyDeg a + polyDeg b := by
  have he := trim.mp e
  rw [times] at he
  rw [← he, mul_ne_zero_iff] at hn
  exact ⟨hn.1, hn.2, by rw [(info f).1, ← he, natDegree_mul hn.1 hn.2,
    (info a).1, (info b).1]⟩

lemma factor (f : List k) (hn : P f ≠ 0) :
    ∃ (c : k) (l : List (List k)), c ≠ 0 ∧
      (∀ p ∈ l, polyIsMonic p ∧ polyIsIrred p) ∧ P f = C c * P (polyProd l) := by
  induction f using WellFounded.induction (measure (fun f : List k => polyDeg f)).wf with
  | h f ih =>
    by_cases hz : polyDeg f = 0
    · have he := eq_C_of_natDegree_eq_zero ((info f).1.symm.trans hz)
      refine ⟨(P f).coeff 0, [], ?_, by simp, by simpa [polyProd,P] using he⟩
      intro h
      exact hn (he.trans (by simp [h]))
    let c := (P f).leadingCoeff
    have hc : c ≠ 0 := by simpa [c] using hn
    let p := polyScale c⁻¹ f
    have ep : P p = C c⁻¹ * P f := scale _ _
    have hp : P p ≠ 0 := by rw [ep]; simp [hc,hn]
    have dp : polyDeg p = polyDeg f := by
      rw [(info p).1, ep, natDegree_C_mul (inv_ne_zero hc), (info f).1]
    have ef : P f = C c * P p := by
      rw [ep, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    by_cases hi : polyIsIrred p
    · have hm : polyIsMonic p := by
        refine ⟨mt (zeroP p).mpr hp, ?_⟩
        rw [(info p).2, ep, leadingCoeff_mul, leadingCoeff_C]
        exact inv_mul_cancel₀ hc
      exact ⟨c,[p],hc,by simpa using And.intro hm hi, by simpa [polyProd,times,P] using ef⟩
    unfold polyIsIrred at hi
    have hpos : 1 ≤ polyDeg p := by omega
    replace hi := mt (And.intro hpos) hi
    push Not at hi
    obtain ⟨a,b,e,da,db⟩ := hi
    obtain ⟨ha,hb,de⟩ := splitDeg hp e
    obtain ⟨u,l,hu,hl,el⟩ := ih a (show polyDeg a < polyDeg f by omega) ha
    obtain ⟨v,m,hv,hm,em⟩ := ih b (show polyDeg b < polyDeg f by omega) hb
    refine ⟨c*u*v,l++m,mul_ne_zero (mul_ne_zero hc hu) hv,?_,?_⟩
    · intro q hq
      exact (List.mem_append.mp hq).elim (hl q) (hm q)
    · rw [ef, ← trim.mp e, times, el, em, app, map_mul, map_mul]
      ring

end

open Nat in
def acc : ℕ → ℕ
  | 0 => 0
  | n+1 => acc n + factorial n

open Nat

lemma bound (n : ℕ) : acc n ≤ factorial n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [acc, factorial_succ]
    cases n with
    | zero => decide
    | succ n => nlinarith

lemma stable {d i j : ℕ} (h : i ≤ j) (hd : d ∣ factorial i) :
    acc j % d = acc i % d := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [acc, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hd.trans (factorial_dvd_factorial hj)),
      Nat.add_zero, Nat.mod_mod, ih]

def limitZ : ZHat where
  val m _ := acc m % m
  lt_mod _ hm := Nat.mod_lt _ hm
  compat d m hd hm h := by
    rw [Nat.mod_mod_of_dvd _ h]
    exact stable (Nat.le_of_dvd hm h) (dvd_factorial hd le_rfl)

lemma residue {a : ℤ} {m : ℕ} (hm : 0 < m) :
    ((zToZHat a).val m hm : ℤ) = a % m :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma missed (n : ℤ) : zToZHat n ≠ limitZ := by
  intro e
  let i := n.natAbs + 3
  let m := factorial (i+1)
  have hm : 0 < m := factorial_pos _
  have hi : 4 * factorial i ≤ m := by
    unfold m
    rw [factorial_succ]
    exact Nat.mul_le_mul_right _ (by unfold i; omega)
  have ha := self_le_factorial i
  have hb := bound i
  have hc : i+1 ≤ m := self_le_factorial _
  have hr := residue (a := n) hm
  rw [e] at hr
  change ((acc m % m : ℕ) : ℤ) = _ at hr
  rw [stable hc (dvd_refl m), Int.natCast_emod] at hr
  have hd : (m : ℤ) ∣ (acc (i+1) : ℤ) - n := Int.modEq_iff_dvd.mp hr.symm
  rw [acc] at hd
  have hpos : 0 < ((acc i + factorial i : ℕ) : ℤ) - n := by unfold i at *; omega
  have := Int.le_of_dvd hpos hd
  unfold i at *
  omega

lemma zext {a b : ZHat} (h : ∀ m hm, a.val m hm = b.val m hm) : a = b := by
  cases a
  cases b
  congr
  funext m hm
  exact h m hm
end Artin

open Artin

theorem OMA.solution : type_of% @OMA.S_mo_167498.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V d K k U G g ψ h r
    refine ⟨F ψ, ⟨oneF h, mulF h r, ?_, locF h, formula⟩,
      fun f hf => uniqueF h r f hf.2.1 hf.2.2.1 hf.2.2.2⟩
    intro x
    apply eq_inv_of_mul_eq_one_left
    rw [← mulF h r, show ideleMul (ideleInv x) x = ideleOne by
      simp [ideleMul, ideleInv, ideleOne], oneF h]
  · intro V d K k U I sys ψ h r c lift
    letI := sys.instG
    let f : Idele K U → ProfiniteLim sys := fun x =>
      ⟨fun i => F (ψ i) x, fun {i j} e => project (sys.proj_hom e) (r j) (c e) x⟩
    refine ⟨f, fun i => locF (U := U) (h i), ?_, ?_⟩
    · intro hd i g
      obtain ⟨z,hz⟩ := lift i g
      obtain ⟨_,⟨x,rfl⟩,hx⟩ := hd z i
      rw [← hz, ← hx]
      exact generated (r i) x
    · intro hg z i
      obtain ⟨x,hx⟩ := realize (h i) (r i) (hg i (z.val i))
      exact ⟨f x, ⟨x,rfl⟩, hx⟩
  · intro V d K k U G g D diag ψ f h r hf hd v a b x ha hb ba ab ne
    let φ := fun w (u : K w) => if w = v then a (ψ w u) else ψ w u
    let t := fun y : Idele K U => f y * a (ψ v (y.val v)) / ψ v (y.val v)
    have ker : ∀ w u, φ w u = 1 ↔ ψ w u = 1 := by
      intro w u
      unfold φ
      split
      · exact ⟨fun e => by rw [← ba (ψ w u), e, hb.1], fun e => by rw [e, ha.1]⟩
      · rfl
    refine ⟨φ,t,?_,?_,ker,?_,?_,?_,?_⟩
    · intro w
      constructor
      · exact (ker w _).mpr (h w).1
      · intro u z
        simp only [φ, (h w).2, ha.2]
        split <;> rfl
    · obtain ⟨s,hs⟩ := r
      exact ⟨s, fun w hw u hu => (ker w u).mpr (hs w hw u hu)⟩
    · simp only [ker, implies_true]
    · intro w u
      by_cases e : w = v
      · subst w
        unfold t
        rw [hf.2.2.1]
        simp [embedLocal, φ, mul_comm]
      · unfold t
        rw [hf.2.2.1]
        simp [embedLocal, φ, e, Ne.symm e, (h v).1, ha.1]
    · intro y z
      unfold t
      rw [hf.2.1]
      simp only [ideleMul, (h v).2, ha.2, div_eq_mul_inv, mul_inv]
      ac_rfl
    · simpa [t, hd, div_eq_one] using ne
  · intro k inst d
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro f hf
      obtain ⟨c,l,hc,hl,he⟩ := factor f (mt (zeroP f).mp hf)
      have e : polyTrim f = polyTrim (polyScale c (polyProd l)) :=
        trim.mpr (by rw [scale,he])
      exact ⟨c,l,hc,hl,e,total hc hl e⟩
    · intro f g c d l m hc hd hl hm ef eg
      rw [total hc hl ef, total hd hm eg]
      omega
    · simp [polyIsMonic,polyTrim,polyLead]
    · have h : polyDeg ([0,1] : List k) = 1 := by simp [polyDeg,polyTrim]
      refine ⟨h.ge, fun a b e => ?_⟩
      have hn : P ([0,1] : List k) ≠ 0 := by simp [P]
      have := (splitDeg hn e).2.2
      omega
    · simp [polyDeg,polyTrim]
    · norm_num [polyDeg,polyTrim]
    · intro m hm
      rw [Nat.mod_eq_of_lt (by omega : 2 < m)]
      decide
  · refine ⟨?_,?_,?_,limitZ,missed⟩
    · intro a b
      apply zext
      intro m hm
      apply Int.ofNat.inj
      change ((zToZHat (a+b)).val m hm : ℤ) =
        ((((zToZHat a).val m hm + (zToZHat b).val m hm) % m : ℕ) : ℤ)
      rw [Int.natCast_emod, Int.natCast_add, residue, residue, residue, Int.add_emod a b]
    · intro a b e
      let m := (b-a).natAbs + 1
      have hm : 0 < m := Nat.succ_pos _
      have hd : (m : ℤ) ∣ b-a := Int.modEq_iff_dvd.mp (by
        show a % m = b % m
        rw [← residue hm, ← residue hm, e])
      have hn := Int.natAbs_dvd_natAbs.mpr hd
      simp only [Int.natAbs_natCast] at hn
      by_contra h
      have := Nat.le_of_dvd (by omega : 0 < (b-a).natAbs) hn
      unfold m at this
      omega
    · intro x m hm
      exact ⟨x.val m hm, by
        apply Int.ofNat.inj
        exact (residue hm).trans (Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.lt_mod m hm))⟩
