import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Lower-bound the edges outside the root union by local density, and
charge them against the outside degree budget. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b : V),
    let N := G.neighborSet; let d := fun v => (N v).ncard
    let U := N a ∪ N b; let C := N a ∩ N b; let m := C.ncard
    let n := Fintype.card V; let u := U.ncard; let k := n/2-u
    let e := G.edgeSet.ncard; let E := fun S => (G.induce S).edgeSet.ncard
    G.CliqueFree 3 → a ≠ b → ¬ G.Adj a b → 2*u ≤ n →
    (∀ x ∉ U, x ≠ a → x ≠ b → 2*(u+d x+(N x∩N a∩N b).ncard)<n+4*m) →
    (∀ S, n≤2*S.ncard → 2*S.ncard^2<25*E S) →
    25*(e+(∑ v∈(Set.toFinite C).toFinset,d v))+2*(n-u)^2 < 25*(E U+(n-u-2)*(k+2*m)+u+3*m)

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) (a b:V),
  let n := Fintype.card V; let e := G.edgeSet.ncard
  let N := G.neighborSet; let d := fun v=> (N v).ncard
  let c := fun u v=> (N u∩N v).ncard
  let C := N a∩N b; let m := C.ncard; let E := fun S=> (G.induce S).edgeSet.ncard; let U := N a∪N b; let D := ∑ v,d v^2
  let Q := fun r s u b:ℕ=>
    let B := b-r*s; let L := n-u-r; let M := (m-r)*s*(s-1)
    B^2≤L*(B+M)∧∀ k:ℕ,2*k*B≤k*(k+1)*L+M
  let u := U.ncard; let k := n/2-u
  G.CliqueFree 3→ 16≤n→ ¬ G.Colorable 4→
  934*n^2<10000*e→ 200*e<23*n^2→
  2*D≤n*e→ 11240*D+931*n^3<14163*n*e→
  (∀ I,G.IsIndepSet I→ 1000*I.ncard<357*n)→
  (¬ ∃ φ:V→ Fin 5,∀ u v,G.Adj u v→ φ u+1=φ v∨φ v+1=φ u)→
  (∀ u v,¬ G.Adj u v→ 2*(N u∪N v).ncard<n)→
  (∀ u v w,¬ G.Adj u v→ ¬ G.Adj u w→ ¬ G.Adj v w→
    2*(N u∪N v∪N w).ncard<n)→
  10*n*e<6*D+n^3→
  3*n*D+8*e^2<2*n^2*e+6*(∑ v,d v^3)→
  (∀ v,4*E (Set.univ \ N v)<(n-1-d v)*(n-2*d v))→
  (∀ v,250*d v<67*n)→ (∃ v,4*d v<n)→
  (∀ u v,G.Adj u v→ 2*(d u+d v)≤n)→
  (∃ u v,let R := Set.univ \ (N u∪N v)
    G.Adj u v∧d u≤d v∧33*n<200*d u∧4*e≤n*(d u+d v)∧
    (∀ x y,G.Adj x y→ d x+d y≤d u+d v)∧
    1000*E R<43*n^2∧¬ (G.induce R).Colorable 2)→
  a≠b→ ¬ G.Adj a b→ 2≤ m→ 3*n≤70*m+12→
  (∀ x y,x≠y→ ¬ G.Adj x y→ c x y≤ m)→
  D+m*(2*e+n)≤2*e+m*(n*n)→ (2*e)^2+n*(m*(2*e+n))≤n*(2*e+m*(n*n))→
  (∀ R S:Finset V,G.IsIndepSet (S:Set V)→ (∀ r∈R,∀ s∈S,G.Adj r s)→
    Q R.card S.card S.card (∑ v∈S,d v))→
  (∀ S:Finset V,(S:Set V)⊆C→
    Q 2 S.card u (∑ v∈S,d v))→
  (∀ x∉U,x≠a→ x≠b→
    2*(u+d x+(N x∩C).ncard)<n+4*m)→
  (∀ S,n≤2*S.ncard→ 2*S.ncard^2<25*E S)→
  (∀ S,n^2<50*(E S+(n/2-S.ncard)*((67*n-1)/250)))→
  (20*m≤n→39*u<16*n)→
  (8*n^2+200*m^2<100*n*m+600*m*k+100*k^2)→
  2*(e+∑ v∈(Set.toFinite C).toFinset,d v)≤2*E U+(n-u-2)*(k+4*m)+2*u+6*m→
  25*(e+(∑ v∈(Set.toFinite C).toFinset,d v))+2*(n-u)^2 < 25*(E U+(n-u-2)*(k+2*m)+u+3*m)→
  (∀ S⊆U,let x := (S∩(N a \ N b)).ncard; let y := (S∩(N b \ N a)).ncard
    E S≤ min x y*min m (max x y))→ False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hcount hrest V _ G a b n e N d c C m E U D Q k hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu
    hcomp hdeg hmin hsum hedge hab hna hM2 hshort hmax hmom hpoly hind hsharp hbudget hlarge hglobal
    hbound hsize hquad hcross hcut
  have hu : 2*U.ncard ≤ n := le_of_lt (hp a b hna)
  have hout := hcount V G a b hTF hab hna hu hbudget hlarge
  have hb (x : V) (hx : x ∉ U) (ha : x ≠ a) (hnb : x ≠ b) :
      2*(U.ncard+d x+(N x∩C).ncard)<n+4*m := by
    simpa only [C, Set.inter_assoc] using hbudget x hx ha hnb
  have hcross' : 2*(e+∑ v∈(Set.toFinite C).toFinset,d v)≤
      2*E U+(n-U.ncard-2)*(k+4*m)+2*U.ncard+6*m := by
    rw [Nat.mul_add]
    exact hcross
  exact hrest V G a b hTF hn h4 hf hc hD hm hI hC5 hp ht hq hcu hcomp hdeg hmin hsum hedge hab hna
    hM2 hshort hmax hmom hpoly hind hsharp hb hlarge hglobal hsize hquad hcross' hout hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
