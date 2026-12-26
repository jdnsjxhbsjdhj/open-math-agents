import OMAReductions.R_Erdos665_erdos_665_R2

/-! Separate the spectrum of plane orders from an aggregate incidence bound.
The latter permits arbitrarily large individual loads. Deleting a union of
local excess sets pays at most the sum of their sizes. -/
namespace OMA.R_Erdos665_erdos_665_R2_H1_R2
open Configuration Finset
open scoped Classical

/-- The spectrum of finite projective planes has bounded gaps. -/
def H1 : Prop :=
  ∃ B M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ProjectivePlane P L),
      m ≤ ProjectivePlane.order P L ∧ ProjectivePlane.order P L ≤ m + B

/-- At each realizable order, some realization admits a sample of twice
the order with at most half its size in total excess incidences. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ q : ℕ,
    (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ProjectivePlane P L), ProjectivePlane.order P L = q) →
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (_ : ProjectivePlane P L), ProjectivePlane.order P L = q ∧
      ∃ S : Finset P, S.card = 2*q ∧
        ∑ l : L, ((S.filter (· ∈ l)).card - K) ≤ q

/-- Local trimming in a finite set system can be done simultaneously
at cost at most the sum of the local excesses. -/
def H3 : Prop :=
  ∀ (P L : Type) [Fintype L] (F : L → Finset P) (K : ℕ),
    ∃ D : Finset P, D.card ≤ ∑ l : L, ((F l).card - K) ∧
      ∀ l : L, (F l \ D).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos665_erdos_665_R2.H1 := by
  classical
  rintro ⟨B,M,gaps⟩ ⟨K,sample⟩ trim
  refine ⟨K,B,M,fun m hm => ?_⟩
  obtain ⟨P,L,mem,fp,fl,plane,lo,hi⟩ := gaps m hm
  let q := ProjectivePlane.order P L
  obtain ⟨X,Y,inc,fx,fy,proj,eq,S,sz,budget⟩ :=
    sample q ⟨P,L,mem,fp,fl,plane,rfl⟩
  obtain ⟨D,cost,cap⟩ := trim X Y (fun l => S.filter (· ∈ l)) K
  have small : D.card ≤ q := cost.trans budget
  have enough : q ≤ (S \ D).card := by
    have h := Finset.le_card_sdiff D S
    omega
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq enough
  refine ⟨X,Y,inc,fx,fy,proj,?_⟩
  dsimp only
  rw [eq]
  refine ⟨lo,hi,A,size,fun l => le_trans (card_le_card ?_) (cap l)⟩
  intro x hx
  obtain ⟨ha,hl⟩ := mem_filter.mp hx
  obtain ⟨hs,hd⟩ := mem_sdiff.mp (sub ha)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,hl⟩,hd⟩

end OMA.R_Erdos665_erdos_665_R2_H1_R2
