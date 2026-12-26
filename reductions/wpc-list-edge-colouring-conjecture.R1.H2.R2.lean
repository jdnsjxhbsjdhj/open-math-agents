import OMAReductions.R_wpc_list_edge_colouring_conjecture_R1

-- Reduction wpc-list-edge-colouring-conjecture.R1.H2.R2 of step wpc-list-edge-colouring-conjecture.R1.H2
-- Credit: @para1lel

namespace OMA.R_wpc_list_edge_colouring_conjecture_R1_H2_R2

open Finset OMA.S_wpc_list_edge_colouring_conjecture
open scoped Classical

private theorem extend {E : Type} {R : E → E → Prop} (sym : ∀ ⦃x y⦄, R x y → R y x)
    {L : E → Finset ℕ} (U C : Finset E) (c d : E → ℕ)
    (outL : ∀ x ∈ U \ C, c x ∈ L x)
    (outP : ∀ x ∈ U \ C, ∀ y ∈ U \ C, R x y → c x ≠ c y)
    (inL : ∀ x ∈ C, d x ∈ L x \ (((U \ C).filter (R x)).image c))
    (inP : ∀ x ∈ C, ∀ y ∈ C, R x y → d x ≠ d y) :
    ∃ t : E → ℕ, (∀ x ∈ U, t x ∈ L x) ∧ ∀ x ∈ U, ∀ y ∈ U, R x y → t x ≠ t y := by
  classical
  have cross : ∀ x ∈ C, ∀ y ∈ U \ C, R x y → d x ≠ c y := by
    intro x hx y hy hxy e
    exact (mem_sdiff.mp (inL x hx)).2 (e ▸ mem_image_of_mem c (mem_filter.mpr ⟨hy,hxy⟩))
  refine ⟨fun x => if x ∈ C then d x else c x, ?_, ?_⟩
  · intro x hx; dsimp only; split_ifs with h
    · exact (mem_sdiff.mp (inL x h)).1
    · exact outL x (mem_sdiff.mpr ⟨hx,h⟩)
  · intro x hx y hy hxy; dsimp only; split_ifs with h g g
    · exact inP x h y g hxy
    · exact cross x h y (mem_sdiff.mpr ⟨hy,g⟩) hxy
    · exact (cross y g x (mem_sdiff.mpr ⟨hx,h⟩) (sym hxy)).symm
    · exact outP x (mem_sdiff.mpr ⟨hx,h⟩) y (mem_sdiff.mpr ⟨hy,g⟩) hxy

private theorem outside_degree {E : Type} [DecidableEq E] {m k : ℕ} (hm : 4 ≤ m)
    (v : Fin m → E) (hv : Function.Injective v) (R : E → E → Prop) (U : Finset E)
    (inside : ∀ i, v i ∈ U) (succAdj : ∀ i j : Fin m,
      (j.val=(i.val+1)%m ∨ i.val=(j.val+1)%m) → R (v i) (v j))
    (deg : ∀ i, (U.filter (R (v i))).card ≤ k) (i : Fin m) :
    (((U \ univ.image v).filter (R (v i))).card) + 2 ≤ k := by
  classical
  let a : Fin m := if h : i.val+1 < m then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
  let b : Fin m := if h : i.val=0 then ⟨m-1,by omega⟩ else ⟨i.val-1,by omega⟩
  have ha : a.val = (i.val+1)%m := by
    dsimp [a]; split_ifs with h
    · exact (Nat.mod_eq_of_lt h).symm
    · rw [show i.val+1=m by omega,Nat.mod_self]
  have hb : i.val = (b.val+1)%m := by
    dsimp [b]; split_ifs with h
    · rw [show m-1+1=m by omega,Nat.mod_self,h]
    · rw [show i.val-1+1=i.val by omega,Nat.mod_eq_of_lt i.isLt]
  have ne : a ≠ b := by
    intro e; have hh := congrArg Fin.val e; dsimp [a,b] at hh
    split_ifs at hh <;> simp only at hh <;> omega
  let P := (U \ univ.image v).filter (R (v i))
  let Q : Finset E := {v a,v b}
  have hq : Q.card = 2 := by simp [Q,hv.ne ne]
  have dq : Disjoint P Q := by
    apply disjoint_left.mpr; intro x hx h
    have hx' := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have e : x = v a ∨ x = v b := by simpa [Q] using h
    rcases e with rfl | rfl <;> exact hx' (mem_image_of_mem _ (mem_univ _))
  have sub : P ∪ Q ⊆ U.filter (R (v i)) := by
    intro x hx; rcases mem_union.mp hx with h | h
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    · rcases (show x=v a ∨ x=v b by simpa [Q] using h) with rfl | rfl
      · exact mem_filter.mpr ⟨inside _,succAdj i a (Or.inl ha)⟩
      · exact mem_filter.mpr ⟨inside _,succAdj i b (Or.inr hb)⟩
  have h := (card_le_card sub).trans (deg i); rwa [card_union_of_disjoint dq,hq] at h

/-- List coloring a single even polygon from arbitrary pairs of available colors. -/
def H1 : Prop := ∀ (m : ℕ), 4 ≤ m → Even m → ∀ A : Fin m → Finset ℕ,
    (∀ i, 2 ≤ (A i).card) → ∃ d : Fin m → ℕ, (∀ i, d i ∈ A i) ∧
      ∀ i j, (j.val = (i.val+1)%m ∨ i.val = (j.val+1)%m) → d i ≠ d j

/-- Only core edge sets with high minimum conflict degree and no induced even polygon
entirely on tight edges need a coloring. All degrees are internal to the core. -/
def H2 : Prop := ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    (¬ ∃ side : V → Bool, ∀ e : E, ∀ u v : V, ends e = s(u,v) → side u ≠ side v) →
    (∀ e f : E, Relation.ReflTransGen (Adj ends) e f) →
    4 ≤ chromaticIndex ends → chromaticIndex ends < Fintype.card E →
    ∀ (L : E → Finset ℕ) (U : Finset E), U.Nonempty →
    (∀ e ∈ U, (L e).card = chromaticIndex ends) →
    (∀ e ∈ U, chromaticIndex ends ≤ (U.filter (Adj ends e)).card) →
    (∀ (m : ℕ), 4 ≤ m → Even m → ∀ v : Fin m → E, Function.Injective v → (∀ i, v i ∈ U) →
      (∀ i j, Adj ends (v i) (v j) ↔ j.val=(i.val+1)%m ∨ i.val=(j.val+1)%m) →
      ∃ i, chromaticIndex ends < (U.filter (Adj ends (v i))).card) →
    ∃ c : E → ℕ, (∀ e ∈ U, c e ∈ L e) ∧ ∀ e ∈ U, ∀ f ∈ U, Adj ends e f → c e ≠ c f

theorem main : H1 → H2 → OMA.R_wpc_list_edge_colouring_conjecture_R1.H2 := by
  classical
  intro polygon core V E _ ends loop bip conn four size L lists
  let R := Adj ends
  let k := chromaticIndex ends
  have sym : ∀ ⦃x y⦄, R x y → R y x := by
    rintro x y ⟨hne,w,hx,hy⟩; exact ⟨hne.symm,w,hy,hx⟩
  let good (U : Finset E) := ∃ c : E → ℕ, (∀ x ∈ U, c x ∈ L x) ∧
    ∀ x ∈ U, ∀ y ∈ U, R x y → c x ≠ c y
  suffices all : ∀ U, good U by
    obtain ⟨c,hL,hP⟩ := all univ
    exact ⟨c,fun e f => hP e (mem_univ _) f (mem_univ _),fun e => hL e (mem_univ _)⟩
  intro U; induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases nonempty : U.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp nonempty]; exact ⟨fun _ => 0,by simp,by simp⟩
    have residual (C : Finset E) (c : E → ℕ) (x : E) :
        k - (((U \ C).filter (R x)).card) ≤ (L x \ (((U \ C).filter (R x)).image c)).card :=
      (tsub_le_tsub (lists x).ge card_image_le).trans (le_card_sdiff _ _)
    by_cases minDeg : ∀ e ∈ U, k ≤ (U.filter (R e)).card
    swap
    · push Not at minDeg; obtain ⟨x,hx,lt⟩ := minDeg
      obtain ⟨c,cl,cp⟩ := ih (U \ {x}) (by rw [sdiff_singleton_eq_erase]; exact erase_ssubset hx)
      have sub : (U \ {x}).filter (R x) ⊆ U.filter (R x) :=
        fun y hy => mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
      obtain ⟨a,ha⟩ := card_pos.mp ((Nat.sub_pos_of_lt ((card_le_card sub).trans_lt lt)).trans_le
        (residual {x} c x))
      apply extend sym U {x} c (fun _ => a) cl cp
      · simpa only [mem_singleton,forall_eq] using ha
      · intro y hy z hz h; rw [mem_singleton.mp hy,mem_singleton.mp hz] at h; exact (h.1 rfl).elim
    by_contra impossible
    apply impossible
    apply core V E ends loop bip conn four size L U nonempty (fun x _ => lists x) minDeg
    intro m hm even v inj inside cycle
    by_contra! deg
    let C := univ.image v
    let i₀ : Fin m := ⟨0,by omega⟩
    have hC (i : Fin m) : v i ∈ C := mem_image_of_mem _ (mem_univ _)
    have lt : U \ C ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun h =>
      (mem_sdiff.mp (show v i₀ ∈ U \ C by rw [h]; exact inside i₀)).2 (hC _)⟩
    obtain ⟨c,cl,cp⟩ := ih _ lt
    let A (i : Fin m) := L (v i) \ (((U \ C).filter (R (v i))).image c)
    have two (i : Fin m) : 2 ≤ (A i).card := by
      have outside := outside_degree hm v inj R U inside (fun x y => (cycle x y).mpr) deg i
      have h := residual C c (v i)
      change (((U \ C).filter (R (v i))).card) + 2 ≤ k at outside
      change k - (((U \ C).filter (R (v i))).card) ≤ (A i).card at h
      omega
    obtain ⟨d,hd,hadj⟩ := polygon m hm even A two
    let _ : Nonempty (Fin m) := ⟨i₀⟩
    have left := Function.leftInverse_invFun inj
    apply impossible (extend sym U C c (fun x => d (Function.invFun v x)) cl cp ?_ ?_)
    · intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; simpa only [left i] using hd i
    · intro x hx y hy h; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      simpa [left i,left j] using hadj i j ((cycle i j).mp h)

end OMA.R_wpc_list_edge_colouring_conjecture_R1_H2_R2
