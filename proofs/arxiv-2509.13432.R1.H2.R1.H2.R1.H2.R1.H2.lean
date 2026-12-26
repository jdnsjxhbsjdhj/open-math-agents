import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1
-- Credit: @TheBeems

namespace FaberR55

/-- A finite nontrivial group contains a prime-order element which either has
odd order or is central. This is the group-theoretic input to the
semiregular-automorphism argument for outdegree-two digraphs. -/
theorem exists_prime_order_non_two_or_center
    (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ p : ℕ, p.Prime ∧ ∃ g : G, orderOf g = p ∧
      (p ≠ 2 ∨ g ∈ Subgroup.center G) := by
  classical
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ p ≠ 2
  · obtain ⟨p, hp, hd, hne⟩ := h
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p hd
    exact ⟨p, hp, g, hg, Or.inl hne⟩
  · have hc : Nat.card G = 2 ^ (Nat.card G).primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (ne_of_gt (Finite.card_pos_iff.mpr ⟨1⟩))
        (fun {d} hp hd => by by_contra hne; exact h ⟨d, hp, hd, hne⟩)
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hG : IsPGroup 2 G := IsPGroup.of_card hc
    letI : Nontrivial (Subgroup.center G) := hG.center_nontrivial
    have hcard : Nat.card (Subgroup.center G) ≠ 1 := ne_of_gt Finite.one_lt_card
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hcard
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p hd
    refine ⟨p, hp, z.val, ?_, Or.inr z.property⟩
    rw [← hz]
    exact orderOf_injective (Subgroup.center G).subtype Subtype.coe_injective z


theorem odd_power_fixed_neighbor {n p : ℕ} {E : Fin n → Fin n → Prop}
    (g : Equiv.Perm (Fin n)) (hodd : p % 2 = 1) (hpow : g ^ p = 1)
    (ha : ∀ u v, E (g u) (g v) ↔ E u v)
    (hdeg : ∀ x, {z | E x z}.ncard = 2)
    {x y : Fin n} (hx : g x = x) (hy : E x y) : g y = y := by
  classical
  have hgy : E x (g y) := by simpa only [hx] using (ha x y).mpr hy
  have hggy : E x (g (g y)) := by simpa only [hx] using (ha x (g y)).mpr hgy
  obtain ⟨a,b,hab,hs⟩ := Set.ncard_eq_two.mp (hdeg x)
  have mem_pair (z : Fin n) (hz : E x z) : z = a ∨ z = b := by
    have hz' : z ∈ {z' | E x z'} := hz
    rw [hs] at hz'
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz'
  by_contra hne
  have hgg : g (g y) = y := by
    rcases mem_pair y hy with hya | hyb <;>
      rcases mem_pair (g y) hgy with hgya | hgyb <;>
      rcases mem_pair (g (g y)) hggy with hggya | hggyb <;>
      grind [g.injective]
  have htwo : (g ^ 2) y = y := by simpa [pow_two] using hgg
  have heven : ∀ j : ℕ, (g ^ (2*j)) y = y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j+1) = 2*j+2 by omega, pow_add,
        Equiv.Perm.mul_apply, htwo, ih]
  have hp : p = 1 + 2*(p/2) := by omega
  have hresult : (g^p) y = g y := by
    rw [hp, pow_add, Equiv.Perm.mul_apply, heven, pow_one]
  rw [hpow, Equiv.Perm.one_apply] at hresult
  exact hne hresult.symm

theorem odd_prime_automorphism_semiregular {n p : ℕ}
    {E : Fin n → Fin n → Prop} (g : Equiv.Perm (Fin n))
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (horder : orderOf g = p)
    (ha : ∀ u v, E (g u) (g v) ↔ E u v)
    (hdeg : ∀ x, {z | E x z}.ncard = 2)
    (hconn : ∀ x y, Relation.ReflTransGen E x y) : ∀ x, g x ≠ x := by
  intro x hx
  have hpow : g ^ p = 1 := horder ▸ pow_orderOf_eq_one g
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have fix_all : ∀ y, g y = y := by
    intro y
    induction hconn x y with
    | refl => exact hx
    | tail _ hxy ih => exact odd_power_fixed_neighbor g hodd hpow ha hdeg ih hxy
  have hg : g = 1 := Equiv.ext fix_all
  have h : p = 1 := horder.symm.trans (orderOf_eq_one_iff.mpr hg)
  exact hp.ne_one h


def digraphAut {n : ℕ} (E : Fin n → Fin n → Prop) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∀ u v, E (g u) (g v) ↔ E u v}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb u v
    change E (a (b u)) (a (b v)) ↔ E u v
    exact (ha (b u) (b v)).trans (hb u v)
  inv_mem' := by
    intro a ha u v
    have hh := ha (a⁻¹ u) (a⁻¹ v)
    simpa using hh.symm

theorem exists_prime_semiregular_aut {n : ℕ} (hn : 2 ≤ n)
    (E : Fin n → Fin n → Prop)
    (hvt : ∀ x y, ∃ g : Equiv.Perm (Fin n), g x = y ∧
      ∀ u v, E (g u) (g v) ↔ E u v)
    (hdeg : ∀ x, {z | E x z}.ncard = 2)
    (hconn : ∀ x y, Relation.ReflTransGen E x y) :
    ∃ p : ℕ, p.Prime ∧ ∃ g : Equiv.Perm (Fin n),
      orderOf g = p ∧ (∀ u v, E (g u) (g v) ↔ E u v) ∧
      ∀ x, g x ≠ x := by
  classical
  let G := digraphAut E
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hxy : x ≠ y := by
    intro h
    have h' := congrArg Fin.val h
    change 0 = 1 at h'
    omega
  obtain ⟨s, hs, hsmem⟩ := hvt x y
  let t : G := ⟨s, hsmem⟩
  have hnt : t ≠ 1 := by
    intro h
    have h' := congrArg (fun a : G => a.val x) h
    change s x = x at h'
    exact hxy (h'.symm.trans hs)
  letI : Nontrivial G := ⟨⟨t,1,hnt⟩⟩
  obtain ⟨p,hp,g,hg,hcond⟩ := exists_prime_order_non_two_or_center G
  have ho : orderOf g.val = p :=
    (orderOf_injective G.subtype Subtype.coe_injective g).trans hg
  refine ⟨p,hp,g.val,ho,g.property,?_⟩
  rcases hcond with hodd | hcentral
  · exact odd_prime_automorphism_semiregular g.val hp hodd ho g.property hdeg hconn
  · intro z hz
    have allfix : ∀ w, g.val w = w := by
      intro w
      obtain ⟨r,hr,hrmem⟩ := hvt z w
      let u : G := ⟨r,hrmem⟩
      have he := Subgroup.mem_center_iff.mp hcentral u
      have he' := congrArg (fun a : G => a.val z) he
      change r (g.val z) = g.val (r z) at he'
      rw [hz,hr] at he'
      exact he'.symm
    have heq : g.val = 1 := Equiv.ext allfix
    exact hp.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr heq))

end FaberR55


namespace FaberR57
open Equiv.Perm

/-- R56 lead orbit-card argument, reused here. Every orbit of a fixed-point-free prime-order permutation has size p. -/
theorem card_sameCycle_prime {n p : ℕ} (g : Equiv.Perm (Fin n))
    (hp : p.Prime) (ho : orderOf g = p) (hf : ∀ x, g x ≠ x)
    (x : Fin n) : {y | g.SameCycle x y}.ncard = p := by
  classical
  have hd : orderOf (g.cycleOf x) ∣ p := ho ▸ orderOf_cycleOf_dvd_orderOf g x
  have hcard : orderOf (g.cycleOf x) = (g.cycleOf x).support.card :=
    (isCycle_cycleOf g (hf x)).orderOf
  have htwo : 2 ≤ (g.cycleOf x).support.card :=
    two_le_card_support_cycleOf_iff.mpr (hf x)
  rw [hcard] at hd
  have hsize : (g.cycleOf x).support.card = p :=
    (Nat.dvd_prime_two_le hp htwo).mp hd
  have heq : {y | g.SameCycle x y} = (↑(g.cycleOf x).support : Set (Fin n)) := by
    ext y
    exact (mem_support_cycleOf_iff' (hf x)).symm
  rw [heq, Set.ncard_coe_finset, hsize]


/-- Orbit quotient and a chart obtained by evaluating powers at chosen cycle
representatives. Static draft only; no Lean checker run in R57. -/
theorem primeOrbitCoordinates {n p : ℕ} (g : Equiv.Perm (Fin n))
    (hn : 0 < n) (hnp : ¬n.Prime) (hp : p.Prime)
    (ho : orderOf g = p) (hf : ∀ x, g x ≠ x) :
    ∃ k : ℕ, 1 < k ∧ k < n ∧ n = k * p ∧
      ∃ π : Fin n → Fin k, Function.Surjective π ∧
        (∀ x y, π x = π y ↔ g.SameCycle x y) ∧
        (∀ c, Nat.card {x : Fin n // π x = c} = p) ∧
        ∃ rep : Fin k → Fin n, ∃ e : Fin n ≃ Fin k × Fin p,
          (∀ x, (e x).1 = π x) ∧
          (∀ c i, e.symm (c,i) = (g ^ i.val) (rep c)) := by
  classical
  let s := SameCycle.setoid g
  let Q := Quotient s
  let q : Fin n → Q := Quotient.mk s
  have hq : Function.Surjective q := Quotient.mk_surjective
  letI : Fintype Q := Fintype.ofSurjective q hq
  let k := Fintype.card Q
  let eQ := Fintype.equivFin Q
  let π : Fin n → Fin k := fun x => eQ (q x)
  have hπs : Function.Surjective π := by
    intro c
    obtain ⟨x,hx⟩ := hq (eQ.symm c)
    refine ⟨x,?_⟩
    change eQ (q x) = c
    rw [hx,eQ.apply_symm_apply]
  have hπ : ∀ x y, π x = π y ↔ g.SameCycle x y := by
    intro x y
    constructor
    · intro h
      exact @Quotient.exact (Fin n) s x y (eQ.injective h)
    · intro h
      exact congrArg eQ (@Quotient.sound (Fin n) s x y h)
  let rep : Fin k → Fin n := fun c => Classical.choose (hπs c)
  have hrep (c : Fin k) : π (rep c) = c := Classical.choose_spec (hπs c)
  have hcard (c : Fin k) : Nat.card {x : Fin n // π x = c} = p := by
    have hsets : {x : Fin n | π x = c} = {y | g.SameCycle (rep c) y} := by
      ext y
      change π y = c ↔ g.SameCycle (rep c) y
      constructor
      · intro h
        exact (hπ (rep c) y).1 ((hrep c).trans h.symm)
      · intro h
        exact ((hπ (rep c) y).2 h).symm.trans (hrep c)
    change Nat.card ({x : Fin n | π x = c} : Set (Fin n)) = p
    rw [Nat.card_coe_set_eq,hsets]
    exact card_sameCycle_prime g hp ho hf (rep c)
  let powMap (c : Fin k) (i : Fin p) : {x : Fin n // π x = c} := by
    have hcy : g.SameCycle ((g ^ i.val) (rep c)) (rep c) :=
      (SameCycle.refl g (rep c)).pow_left
    exact ⟨(g ^ i.val) (rep c), ((hπ _ _).2 hcy).trans (hrep c)⟩
  have hs (c : Fin k) : Function.Surjective (powMap c) := by
    intro y
    have hcy : g.SameCycle (rep c) y.val :=
      (hπ _ _).1 ((hrep c).trans y.property.symm)
    obtain ⟨i,hi,hiy⟩ := hcy.exists_pow_eq'
    rw [ho] at hi
    refine ⟨⟨i,hi⟩,Subtype.ext ?_⟩
    exact hiy
  let efib (c : Fin k) : Fin p ≃ {x : Fin n // π x = c} :=
    Equiv.ofBijective (powMap c)
      ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hs c, by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩)
  let e : Fin n ≃ Fin k × Fin p :=
    (Equiv.sigmaFiberEquiv π).symm.trans
      (Equiv.sigmaEquivProdOfEquiv (fun c => (efib c).symm))
  have he (x : Fin n) : (e x).1 = π x := rfl
  have hepow (c : Fin k) (i : Fin p) :
      e.symm (c,i) = (g ^ i.val) (rep c) := rfl
  have hsize : n = k * p := by
    simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_congr e
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0,zero_mul] at hsize
    omega
  have hk1 : k ≠ 1 := by
    intro h
    have heq : n = p := by simpa [h] using hsize
    apply hnp
    rw [heq]
    exact hp
  have hkn : k < n := by
    have hh : k * 1 < k * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hkpos
    simpa only [mul_one,←hsize] using hh
  exact ⟨k,by omega,hkn,hsize,π,hπs,hπ,hcard,rep,e,he,hepow⟩

/-- The same quotient, with the explicit orbit chart turning the deck
generator into translation by one. No claim that arbitrary graph factors
commute with the deck generator. -/
theorem primeOrbitAddChart {n p : ℕ} (g : Equiv.Perm (Fin n))
    (hn : 0 < n) (hnp : ¬n.Prime) (hp : p.Prime)
    (ho : orderOf g = p) (hf : ∀ x, g x ≠ x) :
    ∃ k : ℕ, 1 < k ∧ k < n ∧ n = k * p ∧
      ∃ π : Fin n → Fin k, Function.Surjective π ∧
        (∀ x y, π x = π y ↔ g.SameCycle x y) ∧
        (∀ c, Nat.card {x : Fin n // π x = c} = p) ∧
        ∃ e : Fin n ≃ Fin k × ZMod p,
          (∀ x, (e x).1 = π x) ∧
          (∀ x, e (g x) = ((e x).1,(e x).2 + 1)) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k,hk,hkn,hsize,π,hπs,hπ,hcard,rep,e,he,hepow⟩ :=
    primeOrbitCoordinates g hn hnp hp ho hf
  have hstep (c : Fin k) (i : Fin p) :
      g (e.symm (c,i)) = e.symm (c,i+1) := by
    simp only [hepow]
    have hval : (i+1).val = (i.val+1)%p := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hp.one_lt]
    have hmod : g^((i.val+1)%p) = g^(i.val+1) := by
      simpa only [ho] using pow_mod_orderOf g (i.val+1)
    rw [hval,hmod,pow_succ',Equiv.Perm.mul_apply]
  let ez : Fin n ≃ Fin k × ZMod p :=
    e.trans (Equiv.prodCongr (Equiv.refl (Fin k)) (ZMod.finEquiv p).toEquiv)
  refine ⟨k,hk,hkn,hsize,π,hπs,hπ,hcard,ez,?_,?_⟩
  · exact he
  · intro x
    obtain ⟨⟨c,i⟩,rfl⟩ := e.symm.surjective x
    rw [hstep]
    change
      ((e (e.symm (c,i+1))).1, ZMod.finEquiv p (e (e.symm (c,i+1))).2) =
      ((e (e.symm (c,i))).1, ZMod.finEquiv p (e (e.symm (c,i))).2 + 1)
    simp only [e.apply_symm_apply, map_add, map_one]

end FaberR57


/-!
PRIVATE STATIC HELPER — R57, not locally compiled.
Abstract finite regular bipartite multigraph, including parallel arcs and loops.
Credit: @TheBeems.
The private Hall/regular-row dependencies below are copied verbatim from the
already merged parent reduction, pinned public Wiki source (read locally):
https://github.com/lefttosolve2/open-math-agents/blob/42d9ed9072788bc32b19a9ed061c1988bf901a4e/reductions/arxiv-2509.13432.R1.H2.R1.H2.R1.lean#L17-L172 (via LTS Wiki)
Its regularColor in turn credits:
https://github.com/lefttosolve2/open-math-agents/blob/a547d3b9738ea5aa1d2b48e46300352ff21a9e03/proofs/opg-wide-partition-conjecture.R1.H3.lean#L15-L132 (via LTS Wiki)
Only the wrappers below are new. No local Lean or external calls.
-/

namespace FaberR57MultigraphHall
open Finset
open scoped BigOperators Classical

private theorem card_filter_endpoints {E A : Type} [Fintype E] (f : E → A) (S : Finset A) :
    (univ.filter fun e => f e ∈ S).card = ∑ a ∈ S, (univ.filter fun e => f e = a).card := by
  classical
  exact (sum_card_fiberwise_eq_card_filter univ S f).symm

private theorem sum_degree {E A : Type} [Fintype E] [Fintype A] (f : E → A) :
    (∑ a, (univ.filter fun e => f e = a).card) = Fintype.card E := by
  classical
  rw [← card_filter_endpoints]
  simp

private theorem removed_degree {E A : Type} [Fintype E] (f : E → A)
    (Q : Finset E) (e : A → E) (he : ∀ a, f (e a) = a)
    (hQ : ∀ x, x ∈ Q ↔ ∃ a, e a = x) (a : A) :
    (univ.filter fun x : {x : E // x ∉ Q} => f x.val = a).card = (univ.filter fun e => f e = a).card - 1 := by
  classical
  have hEq : ((univ.filter fun x => f x = a).erase (e a) : Finset E) =
      univ.filter (fun x => x ∉ Q ∧ f x = a) := by
    ext x
    simp only [mem_erase, mem_filter, mem_univ, true_and, hQ, not_exists]
    constructor
    · rintro ⟨hne, ha⟩
      refine ⟨fun b hb => hne ?_, ha⟩
      have hab : b = a := (he b).symm.trans ((congrArg f hb).trans ha)
      subst b
      exact hb.symm
    · rintro ⟨hn, ha⟩
      exact ⟨fun h => hn a h.symm, ha⟩
  let S : Finset {x : E // x ∉ Q} := univ.filter fun x => f x.val = a
  have himage : S.image Subtype.val = univ.filter (fun x => x ∉ Q ∧ f x = a) := by
    ext x
    simp only [S, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨y, hy, ha, rfl⟩
      exact ⟨hy, ha⟩
    · rintro ⟨hx, ha⟩
      exact ⟨x, hx, ha, rfl⟩
  change S.card = (univ.filter fun e => f e = a).card - 1
  have hm : e a ∈ (univ.filter fun x => f x = a) :=
    mem_filter.mpr ⟨mem_univ _, he a⟩
  rw [← card_image_of_injective S Subtype.val_injective, himage, ← hEq, card_erase_of_mem hm]

-- A regular bipartite multigraph has a perfect matching by Hall's theorem.
-- Removing one chosen edge per vertex reduces the common degree by one.
private theorem regularColor {E A B : Type} [Fintype E] [Fintype A] [Fintype B]
    (l : E → A) (r : E → B) (d : ℕ)
    (hl : ∀ a, (univ.filter fun e => l e = a).card = d) (hr : ∀ b, (univ.filter fun e => r e = b).card = d) :
    ∃ c : E → Fin d, Function.Injective (fun e => (l e, c e)) ∧
      Function.Injective (fun e => (r e, c e)) := by
  classical
  induction d generalizing E with
  | zero =>
    have hcard : Fintype.card E = 0 := by rw [← sum_degree l]; simp [hl]
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨isEmptyElim, fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  | succ d ih =>
    let rel (a : A) (b : B) : Prop := ∃ e, l e = a ∧ r e = b
    have hHall (S : Finset A) :
        S.card ≤ (univ.filter fun b => ∃ a ∈ S, rel a b).card := by
      let N : Finset B := univ.filter fun b => ∃ a ∈ S, rel a b
      have hsub : (univ.filter fun e => l e ∈ S) ⊆ (univ.filter fun e => r e ∈ N) := by
        intro e he
        simp only [mem_filter, mem_univ, true_and, N] at he ⊢
        exact ⟨l e, he, e, rfl, rfl⟩
      have hcards := card_le_card hsub
      rw [card_filter_endpoints l S, card_filter_endpoints r N] at hcards
      simp only [hl, hr, sum_const, smul_eq_mul] at hcards
      exact Nat.le_of_mul_le_mul_right hcards (by omega)
    obtain ⟨g, hg, heg⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hHall
    have hL : Fintype.card E = Fintype.card A * (d + 1) := by
      rw [← sum_degree l]; simp [hl]
    have hR : Fintype.card E = Fintype.card B * (d + 1) := by
      rw [← sum_degree r]; simp [hr]
    have hAB : Fintype.card A = Fintype.card B :=
      Nat.eq_of_mul_eq_mul_right (by omega) (hL.symm.trans hR)
    have hgs := hg.surjective_of_finite (Fintype.equivOfCardEq hAB)
    let eqv := Equiv.ofBijective g ⟨hg, hgs⟩
    choose edge hleft hright using heg
    let Q : Finset E := univ.image edge
    have hQ (e : E) : e ∈ Q ↔ ∃ a, edge a = e := by simp [Q]
    let edge' (b : B) := edge (eqv.symm b)
    have hright' (b : B) : r (edge' b) = b := by
      exact (hright (eqv.symm b)).trans (eqv.apply_symm_apply b)
    have hQ' (e : E) : e ∈ Q ↔ ∃ b, edge' b = e := by
      rw [hQ]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨eqv a, by simp [edge']⟩
      · rintro ⟨b, hb⟩
        exact ⟨eqv.symm b, hb⟩
    obtain ⟨c, hcL, hcR⟩ := ih
      (fun e : {e : E // e ∉ Q} => l e.val) (fun e : {e : E // e ∉ Q} => r e.val)
      (fun a => by rw [removed_degree l Q edge hleft hQ, hl]; omega)
      (fun b => by rw [removed_degree r Q edge' hright' hQ', hr]; omega)
    let color (e : E) : Fin (d + 1) := if he : e ∈ Q then 0 else (c ⟨e, he⟩).succ
    have hinj {D : Type} (f : E → D) (ed : D → E)
        (hf : ∀ a, f (ed a) = a)
        (hmem : ∀ x, x ∈ Q ↔ ∃ a, ed a = x)
        (hc : Function.Injective (fun e : {e : E // e ∉ Q} => (f e.val, c e))) :
        Function.Injective (fun e => (f e, color e)) := by
      intro x y heq
      obtain ⟨hxy, hcol⟩ := Prod.mk.inj heq
      by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q
      · obtain ⟨a, rfl⟩ := (hmem x).mp hx
        obtain ⟨b, rfl⟩ := (hmem y).mp hy
        simpa [hf] using congrArg ed (show a = b by simpa [hf] using hxy)
      · have hv := congrArg Fin.val hcol
        simp [color, hx, hy] at hv
      · simp [color, hx, hy] at hcol
      · have hcc : c ⟨x, hx⟩ = c ⟨y, hy⟩ := Fin.succ_injective _ (by simpa [color, hx, hy] using hcol)
        exact congrArg Subtype.val (hc (Prod.ext hxy hcc))
    exact ⟨color, hinj l edge hleft hQ hcL, hinj r edge' hright' hQ' hcR⟩


/-- Convert the reused edge coloring into indexed bijective rows. -/
private theorem rows_of_regular {E C : Type} [Fintype E] [Fintype C]
    (left right : E → C) (d : ℕ)
    (hl : ∀ u, (univ.filter fun e => left e = u).card = d) (hr : ∀ u, (univ.filter fun e => right e = u).card = d) :
    ∃ rows : Fin d → C → E,
      (∀ i u, left (rows i u) = u) ∧
      (∀ i, Function.Bijective (fun u => right (rows i u))) ∧
      (∀ e, ∃! i, rows i (left e) = e) := by
  classical
  obtain ⟨c, hL, hR⟩ := regularColor left right d hl hr
  have hcE : Fintype.card E = Fintype.card (C × Fin d) := by
    rw [← sum_degree left, Fintype.card_prod]
    simp [hl]
  let eq : E ≃ C × Fin d :=
    Equiv.ofBijective (fun e => (left e, c e))
      ⟨hL, hL.surjective_of_finite (Fintype.equivOfCardEq hcE)⟩
  let rows : Fin d → C → E := fun i u => eq.symm (u, i)
  have coords (i : Fin d) (u : C) :
      (left (rows i u), c (rows i u)) = (u, i) :=
    eq.apply_symm_apply (u, i)
  refine ⟨rows, fun i u => congrArg Prod.fst (coords i u), ?_, ?_⟩
  · intro i
    apply Finite.injective_iff_bijective.mp
    intro u v h
    have hcu : c (rows i u) = i := congrArg Prod.snd (coords i u)
    have hcv : c (rows i v) = i := congrArg Prod.snd (coords i v)
    have hrows : rows i u = rows i v := hR (Prod.ext h (hcu.trans hcv.symm))
    exact (congrArg Prod.fst (coords i u)).symm.trans
      ((congrArg left hrows).trans (congrArg Prod.fst (coords i v)))
  · intro e
    refine ⟨c e, eq.symm_apply_apply e, ?_⟩
    intro i hi
    have h : c (rows i (left e)) = i := congrArg Prod.snd (coords i (left e))
    rw [hi] at h
    exact h.symm


private theorem degree_eq_natcard {E C : Type} [Fintype E] (f : E → C) (u : C) :
    (univ.filter fun e => f e = u).card = Nat.card {e // f e = u} := by
  classical
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A finite d-regular bipartite multigraph given by an abstract arc type
has d indexed arc rows, each a perfect matching. Cardinal hypotheses
use `Nat.card` of fibers, so callers need no decidability/Fintype instance
on the particular dependent fiber types. Parallel arcs remain distinct. -/
theorem regularMultigraphRows {Arc Q : Type} [Fintype Arc] [Fintype Q]
    (src tgt : Arc → Q) (d : ℕ)
    (hs : ∀ q, Nat.card {a : Arc // src a = q} = d)
    (ht : ∀ q, Nat.card {a : Arc // tgt a = q} = d) :
    ∃ (F : Fin d → Q → Arc) (σ : Fin d → Equiv.Perm Q),
      (∀ i q, src (F i q) = q) ∧
      (∀ i q, tgt (F i q) = σ i q) ∧
      (∀ q, Function.Injective (fun i => F i q)) ∧
      (∀ a, ∃! i, F i (src a) = a) := by
  classical
  have hsrc : ∀ q, (Finset.univ.filter fun a => src a = q).card = d := by
    intro q
    rw [degree_eq_natcard src q, hs q]
  have htgt : ∀ q, (Finset.univ.filter fun a => tgt a = q).card = d := by
    intro q
    rw [degree_eq_natcard tgt q, ht q]
  obtain ⟨F, hFsrc, hFtgt, hcover⟩ := rows_of_regular src tgt d hsrc htgt
  let σ : Fin d → Equiv.Perm Q := fun i => Equiv.ofBijective (fun q => tgt (F i q)) (hFtgt i)
  refine ⟨F, σ, hFsrc, fun i q => rfl, ?_, hcover⟩
  intro q i j hij
  obtain ⟨k, hk, hu⟩ := hcover (F i q)
  have hi : F i (src (F i q)) = F i q := by rw [hFsrc i q]
  have hj : F j (src (F i q)) = F i q := by
    rw [hFsrc i q]
    exact hij.symm
  exact (hu i hi).trans (hu j hj).symm

/-- Requested two-colour specialization. Each row chooses one outgoing
arc at each source, induces a permutation of the target labels, the rows
choose distinct arcs, and every arc appears at its unique source/color. -/
theorem twoRegularMultigraphRows {Arc Q : Type} [Fintype Arc] [Fintype Q]
    (src tgt : Arc → Q)
    (hs : ∀ q, Nat.card {a : Arc // src a = q} = 2)
    (ht : ∀ q, Nat.card {a : Arc // tgt a = q} = 2) :
    ∃ (F : Fin 2 → Q → Arc) (σ : Fin 2 → Equiv.Perm Q),
      (∀ i q, src (F i q) = q) ∧
      (∀ i q, tgt (F i q) = σ i q) ∧
      (∀ q, F 0 q ≠ F 1 q) ∧
      (∀ a, ∃! i, F i (src a) = a) := by
  classical
  obtain ⟨F, σ, hsF, htF, hinj, hcover⟩ := regularMultigraphRows src tgt 2 hs ht
  refine ⟨F, σ, hsF, htF, ?_, hcover⟩
  intro q heq
  exact (by decide : (0 : Fin 2) ≠ 1) (hinj q heq)

/-- Equivalent cover statement at a fixed source, convenient for
lifting quotient arcs back to original graph arcs. -/
theorem coverAtSource {Arc Q : Type} (src : Arc → Q)
    (F : Fin 2 → Q → Arc)
    (hsrc : ∀ i q, src (F i q) = q)
    (hcover : ∀ a, ∃! i, F i (src a) = a) :
    ∀ q a, src a = q → ∃! i, F i q = a := by
  intro q a h
  simpa only [h] using hcover a



/-- Bridge the abstract arc matching to representative-edge data.
`R q r w` describes the existence of a representative edge with
source label q, target label r and deck offset w. The arc type must
retain each representative edge exactly once: validity, surjectivity,
and injectivity of the (src,tgt,volt) triple are explicit hypotheses.
No assumption that a pair (q,r) determines an arc. -/
theorem twoRegularLabeledRows {Arc Q D : Type} [Fintype Arc] [Fintype Q]
    (src tgt : Arc → Q) (volt : Arc → D) (R : Q → Q → D → Prop)
    (hs : ∀ q, Nat.card {a : Arc // src a = q} = 2)
    (ht : ∀ q, Nat.card {a : Arc // tgt a = q} = 2)
    (valid : ∀ a, R (src a) (tgt a) (volt a))
    (surj : ∀ q r w, R q r w →
      ∃ a, src a = q ∧ tgt a = r ∧ volt a = w)
    (inj : Function.Injective (fun a => (src a, tgt a, volt a))) :
    ∃ (σ : Fin 2 → Equiv.Perm Q) (δ : Fin 2 → Q → D),
      (∀ q i, R q (σ i q) (δ i q)) ∧
      (∀ q r w, R q r w → ∃! i, σ i q = r ∧ δ i q = w) := by
  classical
  obtain ⟨F, σ, hsrc, htgt, hdistinct, hcover⟩ :=
    twoRegularMultigraphRows src tgt hs ht
  let δ : Fin 2 → Q → D := fun i q => volt (F i q)
  refine ⟨σ, δ, ?_, ?_⟩
  · intro q i
    have h := valid (F i q)
    rw [hsrc i q, htgt i q] at h
    exact h
  · intro q r w he
    obtain ⟨a, ha1, ha2, ha3⟩ := surj q r w he
    obtain ⟨i, hi, hu⟩ := hcover a
    have hrow : F i q = a := by simpa only [ha1] using hi
    refine ⟨i, ?_, ?_⟩
    · constructor
      · rw [← htgt i q, hrow]
        exact ha2
      · change volt (F i q) = w
        rw [hrow, ha3]
    · intro j hj
      have haj : F j q = a := by
        apply inj
        change (src (F j q), tgt (F j q), volt (F j q)) =
          (src a, tgt a, volt a)
        rw [hsrc j q, htgt j q, ha1, ha2, ha3]
        exact Prod.ext rfl (Prod.ext hj.1 hj.2)
      apply hu j
      simpa only [ha1] using haj

end FaberR57MultigraphHall


/-!
PRIVATE FUTURE-CHILD HELPER, static draft only.
Credit: @TheBeems.
Lift a two-color matching of quotient ARC ORBITS (not necessarily a
simple quotient graph) through a cyclic deck coordinate chart. This
file does not construct the quotient chart or the quotient Hall
matching. No local Lean check, no public submission.
-/

namespace FaberR57Lift

/-- The chart of a cyclic automorphism transports its powers to ordinary
addition. This concerns the given coordinate chart, not its existence. -/
theorem powCoordinate {V Q : Type*} {p : ℕ}
    (e : V ≃ Q × ZMod p) (g : Equiv.Perm V)
    (hg : ∀ x, e (g x)=((e x).1,(e x).2+1)) :
    ∀ k : ℕ, ∀ x : V,
      e ((g^k) x)=((e x).1,(e x).2+(k : ZMod p)) := by
  intro k
  induction k with
  | zero =>
    intro x
    simp
  | succ k ih =>
    intro x
    rw [pow_succ', Equiv.Perm.mul_apply, hg, ih]
    simp [Nat.cast_succ, add_assoc]

/-- Invariance under a generator implies invariance under its powers. -/
theorem powPreserves {V : Type*} (E : V → V → Prop)
    (g : Equiv.Perm V) (ha : ∀ x y, E (g x) (g y) ↔ E x y) :
    ∀ k : ℕ, ∀ x y : V, E ((g^k) x) ((g^k) y) ↔ E x y := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro x y
    simp only [pow_succ', Equiv.Perm.mul_apply, ha, ih]

/-- If g adds one on ZMod p, every simultaneous cyclic-coordinate shift
preserves the graph relation. In particular an arbitrary source can be
shifted to its zero-coordinate representative. -/
theorem allShiftsPreserve {V Q : Type*} {p : ℕ} [NeZero p]
    (e : V ≃ Q × ZMod p) (E : V → V → Prop)
    (g : Equiv.Perm V)
    (hg : ∀ x, e (g x)=((e x).1,(e x).2+1))
    (ha : ∀ x y, E (g x) (g y) ↔ E x y) :
    ∀ (q r : Q) (z w t : ZMod p),
      E (e.symm (q,z)) (e.symm (r,w)) ↔
      E (e.symm (q,z+t)) (e.symm (r,w+t)) := by
  intro q r z w t
  have hmove (c : Q) (u : ZMod p) :
      (g^t.val) (e.symm (c,u)) = e.symm (c,u+t) := by
    apply e.injective
    rw [powCoordinate e g hg]
    simp only [e.apply_symm_apply, ZMod.natCast_zmod_val]
  have h := powPreserves E g ha t.val (e.symm (q,z)) (e.symm (r,w))
  rw [hmove q z, hmove r w] at h
  exact h.symm

/-- Abstract arc-orbit matching interface. Each quotient colour i consists
of a block permutation sigma_i and a chosen outgoing arc orbit delta_i
at each zero-coordinate source. Distinct arc orbits are specified by the
PAIR (target block, shift); on a multigraph this can distinguish parallel
arcs or loops with the same projected endpoints.

The two hypotheses repValid/repCover say that the chosen orbit labels
are exactly all outgoing edges at every zero-coordinate representative.
The lifted factors cover all original edges, descend to sigma, and
commute with every common deck translation. No simple quotient assumed.
-/
theorem liftMatchings {V Q D : Type*} [AddGroup D]
    (e : V ≃ Q × D) (E : V → V → Prop)
    (hshift : ∀ (q r : Q) (z w t : D),
      E (e.symm (q,z)) (e.symm (r,w)) ↔
      E (e.symm (q,z+t)) (e.symm (r,w+t)))
    (sigma : Fin 2 → Equiv.Perm Q) (delta : Fin 2 → Q → D)
    (repValid : ∀ q i, E (e.symm (q,0)) (e.symm (sigma i q,delta i q)))
    (repCover : ∀ q r w, E (e.symm (q,0)) (e.symm (r,w)) →
      ∃! i : Fin 2, sigma i q=r ∧ delta i q=w) :
    ∃ F : Fin 2 → Equiv.Perm V,
      (∀ x i, E x (F i x)) ∧
      (∀ x y, E x y → ∃! i, F i x=y) ∧
      (∀ i x, (e (F i x)).1=sigma i (e x).1) ∧
      (∀ (g : Equiv.Perm V) (t : D),
        (∀ x, e (g x)=((e x).1,(e x).2+t)) →
        ∀ i x, F i (g x)=g (F i x)) := by
  classical
  let L : Fin 2 → Equiv.Perm (Q × D) := fun i =>
    { toFun := fun x => (sigma i x.1,delta i x.1+x.2)
      invFun := fun y => ((sigma i).symm y.1,-delta i ((sigma i).symm y.1)+y.2)
      left_inv := by
        rintro ⟨q,z⟩
        simp [← add_assoc]
      right_inv := by
        rintro ⟨r,w⟩
        simp [← add_assoc] }
  let F : Fin 2 → Equiv.Perm V := fun i => e.trans ((L i).trans e.symm)
  have hf : ∀ i x, e (F i x)=
      (sigma i (e x).1,delta i (e x).1+(e x).2) := by
    intro i x
    change e (e.symm (sigma i (e x).1,delta i (e x).1+(e x).2)) = _
    rw [e.apply_symm_apply]
  refine ⟨F,?_,?_,?_,?_⟩
  · intro x i
    have h := (hshift (e x).1 (sigma i (e x).1) 0
      (delta i (e x).1) (e x).2).mp (repValid (e x).1 i)
    have hx : e.symm ((e x).1,0+(e x).2)=x := by
      simp
    have hout : e.symm (sigma i (e x).1,delta i (e x).1+(e x).2)=F i x := by
      apply e.injective
      rw [e.apply_symm_apply,hf]
    rw [hx,hout] at h
    exact h
  · intro x y hxy
    have h : E (e.symm ((e x).1,0))
        (e.symm ((e y).1,(e y).2-(e x).2)) := by
      have hh := (hshift (e x).1 (e y).1 0
        ((e y).2-(e x).2) (e x).2).mpr
      apply hh
      rw [zero_add,sub_add_cancel]
      change E (e.symm (e x)) (e.symm (e y))
      simpa only [e.symm_apply_apply] using hxy
    obtain ⟨i,hi,hu⟩ := repCover (e x).1 (e y).1 ((e y).2-(e x).2) h
    refine ⟨i,?_,?_⟩
    · apply e.injective
      rw [hf]
      apply Prod.ext hi.1
      rw [hi.2,sub_add_cancel]
    · intro j hj
      have he := congrArg e hj
      rw [hf] at he
      have h1 : sigma j (e x).1=(e y).1 := congrArg Prod.fst he
      have h2 : delta j (e x).1=(e y).2-(e x).2 := by
        have hh := congrArg Prod.snd he
        change delta j (e x).1 + (e x).2 = (e y).2 at hh
        calc
          delta j (e x).1 = (delta j (e x).1+(e x).2)-(e x).2 := by simp
          _ = _ := by rw [hh]
      exact hu j ⟨h1,h2⟩
  · intro i x
    exact congrArg Prod.fst (hf i x)
  · intro g t hg i x
    apply e.injective
    calc
      e (F i (g x)) = (sigma i (e x).1,delta i (e x).1+((e x).2+t)) := by
        rw [hf,hg]
      _ = (sigma i (e x).1,(delta i (e x).1+(e x).2)+t) := by
        rw [add_assoc]
      _ = e (g (F i x)) := by rw [hg,hf]

/-- Specialization to the semiregular prime cyclic chart that R55/R56
will construct. The Hall stage supplies the two quotient permutations
and actual arc-orbit shifts at zero representatives. -/
theorem liftCyclicMatchings {V Q : Type*} {p : ℕ} [NeZero p]
    (e : V ≃ Q × ZMod p) (E : V → V → Prop)
    (g : Equiv.Perm V)
    (hg : ∀ x, e (g x)=((e x).1,(e x).2+1))
    (ha : ∀ x y, E (g x) (g y) ↔ E x y)
    (sigma : Fin 2 → Equiv.Perm Q) (delta : Fin 2 → Q → ZMod p)
    (repValid : ∀ q i, E (e.symm (q,0)) (e.symm (sigma i q,delta i q)))
    (repCover : ∀ q r w, E (e.symm (q,0)) (e.symm (r,w)) →
      ∃! i : Fin 2, sigma i q=r ∧ delta i q=w) :
    ∃ F : Fin 2 → Equiv.Perm V,
      (∀ x i, E x (F i x)) ∧
      (∀ x y, E x y → ∃! i, F i x=y) ∧
      (∀ i x, (e (F i x)).1=sigma i (e x).1) ∧
      (∀ i x, F i (g x)=g (F i x)) := by
  obtain ⟨F,hvalid,hcover,hproj,hcomm⟩ :=
    liftMatchings e E (allShiftsPreserve e E g hg ha) sigma delta repValid repCover
  exact ⟨F,hvalid,hcover,hproj,hcomm g 1 hg⟩


/-- Abstract quotient arc orbit = triple of source block, target block,
and voltage. The source fiber is exactly the out-neighbor subtype of
the zero-coordinate representative. This equivalence lets the Hall
stage transfer actual degree counts without identifying parallel arcs. -/
theorem outArcEquiv {V Q D : Type*} [Zero D]
    (e : V ≃ Q × D) (E : V → V → Prop) (q : Q) :
    Nonempty ({a : {b : Q × (Q × D) //
      E (e.symm (b.1,0)) (e.symm b.2)} // a.val.1=q} ≃
      {x : V // E (e.symm (q,0)) x}) := by
  classical
  refine ⟨{ toFun := fun a => ⟨e.symm a.val.val.2,?_⟩
            invFun := fun x => ⟨⟨(q,e x.val),?_⟩,rfl⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · have ha := a.val.property
    rw [a.property] at ha
    exact ha
  · change E (e.symm (q,0)) (e.symm (e x.val))
    simpa only [e.symm_apply_apply] using x.property
  · rintro ⟨⟨⟨q',r,w⟩,ha⟩,hsrc⟩
    change q'=q at hsrc
    subst q'
    apply Subtype.ext
    apply Subtype.ext
    change (q,e (e.symm (r,w)))=(q,(r,w))
    rw [e.apply_symm_apply]
  · intro x
    apply Subtype.ext
    change e.symm (e x.val)=x.val
    exact e.symm_apply_apply _

/-- The target fiber counts incoming neighbors with multiplicity too:
shift the representative arc by minus its voltage to make its target
coordinate zero. All inverse voltages of actual incoming neighbors
are retained. -/
theorem inArcEquiv {V Q D : Type*} [AddGroup D]
    (e : V ≃ Q × D) (E : V → V → Prop)
    (hshift : ∀ (q r : Q) (z w t : D),
      E (e.symm (q,z)) (e.symm (r,w)) ↔
      E (e.symm (q,z+t)) (e.symm (r,w+t)))
    (r : Q) :
    Nonempty ({a : {b : Q × (Q × D) //
      E (e.symm (b.1,0)) (e.symm b.2)} // a.val.2.1=r} ≃
      {x : V // E x (e.symm (r,0))}) := by
  classical
  refine ⟨{ toFun := fun a => ⟨e.symm (a.val.val.1,-a.val.val.2.2),?_⟩
            invFun := fun x => ⟨⟨((e x.val).1,r,-(e x.val).2),?_⟩,rfl⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · have ha := a.val.property
    have h := (hshift a.val.val.1 a.val.val.2.1 0 a.val.val.2.2
      (-a.val.val.2.2)).mp ha
    simpa only [zero_add,add_neg_cancel,a.property] using h
  · apply (hshift (e x.val).1 r 0 (-(e x.val).2) (e x.val).2).mpr
    rw [zero_add,neg_add_cancel]
    change E (e.symm (e x.val)) (e.symm (r,0))
    simpa only [e.symm_apply_apply] using x.property
  · rintro ⟨⟨⟨q,r',w⟩,ha⟩,htgt⟩
    change r'=r at htgt
    subst r'
    apply Subtype.ext
    apply Subtype.ext
    change ((e (e.symm (q,-w))).1,r,-(e (e.symm (q,-w))).2)=(q,r,w)
    simp only [e.apply_symm_apply,neg_neg]
  · intro x
    apply Subtype.ext
    change e.symm ((e x.val).1,-(-(e x.val).2))=x.val
    rw [neg_neg]
    change e.symm (e x.val)=x.val
    exact e.symm_apply_apply _

end FaberR57Lift


/-! PRIVATE STATIC GLUE. Concatenate AFTER namespaces in
faber-r57-multigraph-labeled.lean and faber-r57-lift.lean (skip duplicate
imports in concatenation). Same theorem names expected. No local Lean.
Credit: @TheBeems.
-/
namespace FaberR57LiftGlue
open scoped BigOperators


/-- Complete the quotient incidence-multigraph and lift its two colors.
Outdegree and indegree both two are explicit here. -/
theorem chartHallLift {n p : ℕ} {Q : Type} [Fintype Q] [NeZero p]
    (e : Fin n ≃ Q × ZMod p) (E : Fin n → Fin n → Prop)
    (g : Equiv.Perm (Fin n))
    (hg : ∀ x, e (g x)=((e x).1,(e x).2+1))
    (ha : ∀ x y, E (g x) (g y) ↔ E x y)
    (hout : ∀ x, {y | E x y}.ncard=2)
    (hin : ∀ y, {x | E x y}.ncard=2) :
    ∃ (F : Fin 2 → Equiv.Perm (Fin n)) (sigma : Fin 2 → Equiv.Perm Q),
      (∀ x i, E x (F i x)) ∧
      (∀ x y, E x y → ∃! i, F i x=y) ∧
      (∀ i x, (e (F i x)).1=sigma i (e x).1) ∧
      (∀ i x, F i (g x)=g (F i x)) := by
  classical
  let R : Q → Q → ZMod p → Prop := fun q r w =>
    E (e.symm (q,0)) (e.symm (r,w))
  let Arc := {a : Q × (Q × ZMod p) // R a.1 a.2.1 a.2.2}
  letI : Fintype Arc := Fintype.ofFinite Arc
  let src : Arc → Q := fun a => a.val.1
  let tgt : Arc → Q := fun a => a.val.2.1
  let volt : Arc → ZMod p := fun a => a.val.2.2
  have hshift := FaberR57Lift.allShiftsPreserve e E g hg ha
  have hs : ∀ q, Nat.card {a : Arc // src a=q}=2 := by
    intro q
    obtain ⟨eo⟩ := FaberR57Lift.outArcEquiv e E q
    calc
      Nat.card {a : Arc // src a=q} = Nat.card {x : Fin n // E (e.symm (q,0)) x} :=
        Nat.card_congr eo
      _ = 2 := by
        change Nat.card ({x : Fin n | E (e.symm (q,0)) x} : Set (Fin n)) = 2
        rw [Nat.card_coe_set_eq]
        exact hout _
  have ht : ∀ r, Nat.card {a : Arc // tgt a=r}=2 := by
    intro r
    obtain ⟨ei⟩ := FaberR57Lift.inArcEquiv e E hshift r
    calc
      Nat.card {a : Arc // tgt a=r} = Nat.card {x : Fin n // E x (e.symm (r,0))} :=
        Nat.card_congr ei
      _ = 2 := by
        change Nat.card ({x : Fin n | E x (e.symm (r,0))} : Set (Fin n)) = 2
        rw [Nat.card_coe_set_eq]
        exact hin _
  have valid : ∀ a : Arc, R (src a) (tgt a) (volt a) := fun a => a.property
  have surj : ∀ q r w, R q r w →
      ∃ a : Arc, src a=q ∧ tgt a=r ∧ volt a=w := by
    intro q r w h
    exact ⟨⟨(q,r,w),h⟩,rfl,rfl,rfl⟩
  have inj : Function.Injective (fun a : Arc => (src a,tgt a,volt a)) := by
    intro a b h
    apply Subtype.ext
    exact h
  obtain ⟨sigma,delta,hv,hc⟩ :=
    FaberR57MultigraphHall.twoRegularLabeledRows src tgt volt R hs ht valid surj inj
  obtain ⟨F,hF,hcover,hproj,hcomm⟩ :=
    FaberR57Lift.liftCyclicMatchings e E g hg ha sigma delta hv hc
  exact ⟨F,sigma,hF,hcover,hproj,hcomm⟩

/-- Proper Fin k block witness from an arbitrary finite prime cyclic chart.
The `cardp` proof is included using the same ZMod.finEquiv API as R57's
orbit-chart helper. If the chart is already Fin k with proper k, the
following cardinality step can instead be skipped. -/
theorem chartBlockFactor {n p : ℕ} {Q : Type} [Fintype Q]
    (hn : 0<n) (hnp : ¬ n.Prime) (hp : p.Prime)
    (e : Fin n ≃ Q × ZMod p) (E : Fin n → Fin n → Prop)
    (g : Equiv.Perm (Fin n))
    (hg : ∀ x, e (g x)=((e x).1,(e x).2+1))
    (ha : ∀ x y, E (g x) (g y) ↔ E x y)
    (hout : ∀ x, {y | E x y}.ncard=2)
    (hin : ∀ y, {x | E x y}.ncard=2) :
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ x i, E x (F i x)) ∧
      (∀ x y, E x y → ∃! i, F i x=y) ∧
      ∃ k : ℕ, 1<k ∧ k<n ∧
        ∃ π : Fin n → Fin k, Function.Surjective π ∧
        ∃ sigma : Fin 2 → Equiv.Perm (Fin k),
          ∀ i x, π (F i x)=sigma i (π x) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨F,sigma,hF,hcover,hproj,hcomm⟩ :=
    chartHallLift e E g hg ha hout hin
  let k := Fintype.card Q
  have cardp : Fintype.card (ZMod p)=p := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_congr (ZMod.finEquiv p).toEquiv).symm
  have hsize : n=k*p := by
    simpa only [Fintype.card_fin,Fintype.card_prod,cardp,k] using Fintype.card_congr e
  have hkpos : 0<k := by
    by_contra h
    have hk0 : k=0 := by omega
    rw [hk0,zero_mul] at hsize
    omega
  have hk1 : k≠1 := by
    intro h
    have heq : n=p := by simpa only [h,one_mul] using hsize
    exact hnp (heq.symm ▸ hp)
  have hkn : k<n := by
    have hh : k*1<k*p := Nat.mul_lt_mul_of_pos_left hp.one_lt hkpos
    simpa only [mul_one,←hsize] using hh
  let eQ : Q ≃ Fin k := Fintype.equivFin Q
  let π : Fin n → Fin k := fun x => eQ (e x).1
  let σ : Fin 2 → Equiv.Perm (Fin k) := fun i =>
    eQ.symm.trans ((sigma i).trans eQ)
  refine ⟨F,hF,hcover,k,by omega,hkn,π,?_,σ,?_⟩
  · intro c
    refine ⟨e.symm (eQ.symm c,0),?_⟩
    change eQ (e (e.symm (eQ.symm c,0))).1=c
    rw [e.apply_symm_apply,eQ.apply_symm_apply]
  · intro i x
    change eQ (e (F i x)).1=eQ (sigma i (eQ.symm (eQ (e x).1)))
    rw [hproj,eQ.symm_apply_apply]

/-- Indegree two from finite vertex-transitive outdegree two.
Adapted from the public accepted R4.H1 matching proof, credit @MBimrose.
Explicit automorphism iff convention is the same as the parent definition.
No factorization assumption is needed. -/
theorem indegreeTwo {n : ℕ} (hn : 0<n) (E : Fin n → Fin n → Prop)
    (vt : ∀ x y, ∃ σ : Equiv.Perm (Fin n), σ x=y ∧
      ∀ a b, E (σ a) (σ b) ↔ E a b)
    (hdeg : ∀ v, {u | E v u}.ncard=2) :
    ∀ y, {x | E x y}.ncard=2 := by
  classical
  let Out (v : Fin n) : Finset (Fin n) := Finset.univ.filter (E v)
  let In (v : Fin n) : Finset (Fin n) := Finset.univ.filter (fun u => E u v)
  have memOut (v u : Fin n) : u ∈ Out v ↔ E v u := by simp [Out]
  have memIn (v u : Fin n) : u ∈ In v ↔ E u v := by simp [In]
  have outCard (v : Fin n) : (Out v).card=2 := by
    have hs : (↑(Out v) : Set (Fin n)) = {u | E v u} := by
      ext u
      change u ∈ Out v ↔ E v u
      exact memOut v u
    simpa only [← hs, Set.ncard_coe_finset] using hdeg v
  have inCardEq (x y : Fin n) : (In x).card=(In y).card := by
    obtain ⟨σ, hσ, haut⟩ := vt x y
    have hm : (In x).map σ.toEmbedding = In y := by
      ext a
      constructor
      · intro ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
        apply (memIn y (σ b)).2
        rw [← hσ]
        exact (haut b x).2 ((memIn x b).1 hb)
      · intro ha
        obtain ⟨b, rfl⟩ := σ.surjective a
        refine Finset.mem_map.mpr ⟨b, (memIn x b).2 ?_, rfl⟩
        apply (haut b x).1
        rw [hσ]
        exact (memIn y (σ b)).1 ha
    simpa only [Finset.card_map] using congrArg Finset.card hm
  have filterCount (s : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ v ∈ s, (if p v then (1 : ℕ) else 0) := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const]
  have count (s t : Finset (Fin n)) :
      (∑ v ∈ s, (t.filter (E v)).card) =
        ∑ u ∈ t, (s.filter (fun v => E v u)).card := by
    simp only [filterCount]
    exact Finset.sum_comm
  have inCard (x : Fin n) : (In x).card=2 := by
    have h := count Finset.univ Finset.univ
    change (∑ v : Fin n, (Out v).card) = ∑ u : Fin n, (In u).card at h
    have hInEq : ∀ u, (In u).card = (In x).card := fun u => inCardEq u x
    simp only [outCard, hInEq, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at h
    exact (mul_left_cancel₀ (Nat.ne_of_gt hn) h).symm
  intro y
  have hs : (↑(In y) : Set (Fin n))={x | E x y} := by
    ext x
    change x ∈ In y ↔ E x y
    exact memIn y x
  simpa only [← hs, Set.ncard_coe_finset] using inCard y

end FaberR57LiftGlue


namespace FaberR57Full

/-- Every nonempty vertex-transitive strongly connected degree-two graph of
nonprime order has a legal permutation factorization preserving proper blocks.
No sharpness claim is made here. This is the mathematical statement needed
to discharge the no-block-factor branch of the submitted reduction. -/
theorem composite_block_factor {n : ℕ} (hn : 0<n) (hnp : ¬ n.Prime)
    (E : Fin n → Fin n → Prop)
    (hvt : ∀ x y, ∃ g : Equiv.Perm (Fin n), g x=y ∧
       ∀ a b, E (g a) (g b) ↔ E a b)
    (hout : ∀ x, {y | E x y}.ncard=2)
    (hconn : ∀ x y, Relation.ReflTransGen E x y) :
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ x i, E x (F i x)) ∧ (∀ x y, E x y → ∃! i, F i x=y) ∧
      ∃ k : ℕ, 1<k ∧ k<n ∧
        ∃ π : Fin n → Fin k, Function.Surjective π ∧
        ∃ sigma : Fin 2 → Equiv.Perm (Fin k),
          ∀ i x, π (F i x)=sigma i (π x) := by
  classical
  let x : Fin n := ⟨0,hn⟩
  have hc : {y | E x y}.ncard ≤ Nat.card (Fin n) := Set.ncard_le_card _
  rw [hout x, Nat.card_fin] at hc
  obtain ⟨p,hp,g,ho,ha,hfree⟩ := FaberR55.exists_prime_semiregular_aut hc E hvt hout hconn
  obtain ⟨k,hk,hkn,hsize,π,hπs,hπ,hcard,e,he,hshift⟩ :=
    FaberR57.primeOrbitAddChart g hn hnp hp ho hfree
  have hin := FaberR57LiftGlue.indegreeTwo hn E hvt hout
  exact FaberR57LiftGlue.chartBlockFactor hn hnp hp e E g hshift ha hout hin

end FaberR57Full


open OMA.S_arxiv_2509_13432

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  unfold OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1.H2
  intro n hn E
  dsimp only
  intro hloop hconn hvt hdeg hshift hasym hneq hnprime hnowreath hnogood hnoblock
  have hb := FaberR57Full.composite_block_factor hn hnprime E hvt hdeg hconn
  exact False.elim (hnoblock (by simpa only [and_assoc] using hb))
