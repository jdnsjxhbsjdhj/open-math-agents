import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5
import Mathlib.Tactic

/-! # Prime two-distance targets by simultaneous middle-third characters

A strict middle-third character on both jumps of a cyclic two-distance
template sends every graph placed on it into an ordinary Andrásfai graph.
The map stretches residues by three onto the circle of length 3p−1;
strictness on BOTH sides handles the one-unit wraparound. H1 is an arithmetic
character theorem for all prime orders, with the Ramsey-13 exception explicit.
H2 rules out every such placement of a residual counterexample. No fibre
balance, completeness or degree bound on the source graph is assumed.
Uses the Bedenknecht–Mota–Reiher–Schacht Andrásfai case in @iskamag's
merged R2 and @damred's spectral residual R5. Not unrestricted Erdős #128. -/
-- Reduction Erdos128.erdos_128.R2.H3.R5.H3.R1 of Erdős Problem 128
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R1
open SimpleGraph

def H1 : Prop :=
 ∀ (p:ℕ) [Fact p.Prime] (r:Fin p), (r.val:ZMod p) ≠ 0 → (r.val:ZMod p) ≠ 2 → (r.val:ZMod p) ≠ -2 →
  2*(r.val:ZMod p) ≠ 1 → 2*(r.val:ZMod p) ≠ -1 → (p≠13 ∨ (r.val≠5 ∧ r.val≠8)) →
  ∃ k:ℤ, (∃q:ℤ, (p:ℤ)<3*((k)-p*q) ∧ 3*((k)-p*q)<2*p) ∧ (∃q:ℤ, (p:ℤ)<3*((k*r.val)-p*q) ∧ 3*((k*r.val)-p*q)<2*p)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →

    (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.CliqueFree 3 → {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4 →
      IsEmpty (G →g J)) →
    (∀ (p:ℕ) [Fact p.Prime] (r:Fin p), (r.val:ZMod p) ≠ 0 → (r.val:ZMod p) ≠ 2 → (r.val:ZMod p) ≠ -2 →
  2*(r.val:ZMod p) ≠ 1 → 2*(r.val:ZMod p) ≠ -1 → (p≠13 ∨ (r.val≠5 ∧ r.val≠8)) →
      ∀ f:V→ ZMod p, ¬ (∀ u v,G.Adj u v → f v-f u=1 ∨ f v-f u= -1 ∨ f v-f u=r.val ∨ f v-f u= -(r.val:ZMod p))) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

theorem midNeg {p z : ℤ} (h : (∃q:ℤ, (p:ℤ)<3*((z)-p*q) ∧ 3*((z)-p*q)<2*p)) : (∃q:ℤ, (p:ℤ)<3*((-z)-p*q) ∧ 3*((-z)-p*q)<2*p) := by
 obtain ⟨q,h₁,h₂⟩:=h
 refine ⟨-q-1,?_,?_⟩ <;> linarith
theorem midShift {p x y : ℤ} (h : x ≡ y [ZMOD p]) (v : (∃q:ℤ, (p:ℤ)<3*((x)-p*q) ∧ 3*((x)-p*q)<2*p)) : (∃q:ℤ, (p:ℤ)<3*((y)-p*q) ∧ 3*((y)-p*q)<2*p) := by
 obtain ⟨q,hq⟩:=Int.modEq_iff_dvd.mp h
 obtain ⟨l,h₁,h₂⟩:=v
 refine ⟨l+q,?_,?_⟩ <;> linarith


theorem edge {p:ℕ}(hp:0<p)(x y:Fin p)
 (h:∃q:ℤ,(p:ℤ)<3*((y.val:ℤ)-x.val-p*q) ∧ 3*((y.val:ℤ)-x.val-p*q)<2*p):
 p≤(3*y.val+(3*p-1)-3*x.val)%(3*p-1) ∧ (3*y.val+(3*p-1)-3*x.val)%(3*p-1)<2*p:=by
 obtain ⟨q,lo,hi⟩:=h
 have xz:=x.isLt;have yz:=y.isLt
 have x₀:(0:ℤ)≤ x.val:=Int.natCast_nonneg _
 have y₀:(0:ℤ)≤ y.val:=Int.natCast_nonneg _
 have x₁:(x.val:ℤ)<p:=by omega
 have y₁:(y.val:ℤ)<p:=by omega
 have pp:(0:ℤ)<p:=by omega
 have qs:q=0 ∨ q= -1:=by
  by_contra hq
  rcases (show q≤ -2 ∨ 1≤ q by omega) with bad|bad
  · have z:=mul_le_mul_of_nonneg_left bad pp.le
    linarith only[z,hi,x₁,y₀,pp]
  · have z:=mul_le_mul_of_nonneg_left bad pp.le
    linarith only[z,lo,x₀,y₁,pp]
 rcases qs with rfl|rfl
 · simp only[mul_zero,sub_zero]at lo hi
   have e:3*y.val+(3*p-1)-3*x.val=(3*y.val-3*x.val)+(3*p-1):=by omega
   have small:3*y.val-3*x.val<3*p-1:=by omega
   rw[e,Nat.add_mod_right,Nat.mod_eq_of_lt small];omega
 · simp only[mul_neg,mul_one,sub_neg_eq_add]at lo hi
   have small:3*y.val+(3*p-1)-3*x.val<3*p-1:=by omega
   rw[Nat.mod_eq_of_lt small];omega

theorem transfer {p:ℕ} [NeZero p] (r:Fin p) (k:ℤ)(hk:(∃q:ℤ, (p:ℤ)<3*((k)-p*q) ∧ 3*((k)-p*q)<2*p))(hkr:(∃q:ℤ, (p:ℤ)<3*((k*r.val)-p*q) ∧ 3*((k*r.val)-p*q)<2*p))
 (a b:ZMod p)(ed:b-a=1 ∨ b-a= -1 ∨ b-a=r.val ∨ b-a= -(r.val:ZMod p)):
 (∃q:ℤ, (p:ℤ)<3*(((((k:ZMod p)*b).val:ℤ)-((k:ZMod p)*a).val)-p*q) ∧ 3*(((((k:ZMod p)*b).val:ℤ)-((k:ZMod p)*a).val)-p*q)<2*p):=by
 have tr (z:ℤ)(hz:(∃q:ℤ, (p:ℤ)<3*((z)-p*q) ∧ 3*((z)-p*q)<2*p))(e:(z:ZMod p)=(k:ZMod p)*(b-a)):
   (∃q:ℤ, (p:ℤ)<3*(((((k:ZMod p)*b).val:ℤ)-((k:ZMod p)*a).val)-p*q) ∧ 3*(((((k:ZMod p)*b).val:ℤ)-((k:ZMod p)*a).val)-p*q)<2*p):=by
  apply midShift _ hz
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  simpa only[Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,←mul_sub] using e
 rcases ed with h|h|h|h
 · exact tr k hk (by rw[h,mul_one])
 · exact tr (-k) (midNeg hk) (by rw[h];simp)
 · exact tr (k*r.val) hkr (by rw[h];push_cast;rfl)
 · exact tr (-(k*r.val)) (midNeg hkr) (by rw[h];push_cast;ring)

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R5.H3 := by
 intro choose residual V _ G order lo hi indep square pent pair degree hosts bad tri
 apply residual V G order lo hi indep square pent pair degree hosts _ bad tri
 intro p hp r a b c d e ex f placing
 obtain ⟨k,hk,hkr⟩:=choose p r a b c d e ex
 have pp:p.Prime:=Fact.out
 let φ(v:V):Fin (3*p-1):=⟨3*((k:ZMod p)*f v).val,by have z:=ZMod.val_lt ((k:ZMod p)*f v);omega⟩
 apply OMA.R_Erdos128_erdos_128_R2.not_hom_andrasfai G bad (fun L=>OMA.R_Erdos128_erdos_128_R2.five_mul_edges_lt_sq L) p pp.pos φ
 intro u v huv
 exact edge pp.pos ⟨((k:ZMod p)*f u).val,ZMod.val_lt _⟩ ⟨((k:ZMod p)*f v).val,ZMod.val_lt _⟩ (transfer r k hk hkr _ _ (placing u v huv))

end OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R1
