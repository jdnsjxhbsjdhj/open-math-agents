import OMAReductions.R_oeis_a304525_R1
import Mathlib

-- Reduction oeis-a304525.R1.H1.R1 of step oeis-a304525.R1.H1
-- Credit: @MonMothma1ABY

/- A vertex x has a palette P x. Each edge xy has a symmetric list L x y
of at least q labels, all present at both ends. The exclusion test uses
three vertices: if a label for xy appears at z, then no label for xz
may appear at y. This forces disjoint lists at a vertex. Selecting one
label per edge rules out every alternating four-edge path or cycle.
Conversely, the supports of a star colouring satisfy the test.

The open questions separate the cost per unit of coverage from the
loss in passing to a single cover. Rounding may redesign the palettes.
The counting lemma below shows why a bounded loss is necessary too:
any q-cover costs at least (n-1)q labels. -/

namespace OMA.R_oeis_a304525_R1_H1_R1
open Finset OMA.S_oeis_a304525

variable {n m q : ℕ} (P : Fin n → Finset (Fin m)) (L : Fin n → Fin n → Finset (Fin m))


lemma separate
    (sym : ∀ x y, L x y = L y x)
    (inc : ∀ x y, x ≠ y → L x y ⊆ P x)
    (test : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      Disjoint (L x y) (P z) ∨ Disjoint (L x z) (P y))
    (x y z : Fin n) (hy : x ≠ y) (hz : x ≠ z) (hne : y ≠ z) :
    Disjoint (L x y) (L x z) := by
  apply disjoint_left.mpr
  intro i h₁ h₂
  rcases test x y z hy hz hne with h|h
  · exact disjoint_left.mp h h₁ (inc z x hz.symm (by rwa [sym z x]))
  · exact disjoint_left.mp h h₂ (inc y x hy.symm (by rwa [sym y x]))

/-- Normalized cost is at least n-1, regardless of multiplicity. -/
lemma capacity
    (sym : ∀ x y, L x y = L y x)
    (inc : ∀ x y, x ≠ y → L x y ⊆ P x)
    (test : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      Disjoint (L x y) (P z) ∨ Disjoint (L x z) (P y))
    (many : ∀ x y, x ≠ y → q ≤ (L x y).card) :
    (n-1) * q ≤ m := by
  by_cases hn : n = 0
  · simp [hn]
  let x : Fin n := ⟨0, by omega⟩
  let U := (univ : Finset (Fin n)).erase x
  have hU : U.card = n-1 := by simp [U]
  have hd : (U : Set (Fin n)).PairwiseDisjoint (L x) := by
    intro y hy z hz hne
    exact separate P L sym inc test x y z (mem_erase.mp hy).1.symm (mem_erase.mp hz).1.symm hne
  calc
    (n-1) * q = ∑ _y ∈ U, q := by rw [sum_const,hU,Nat.nsmul_eq_mul]
    _ ≤ ∑ y ∈ U, (L x y).card := sum_le_sum fun y hy => many x y (mem_erase.mp hy).1.symm
    _ = (U.biUnion (L x)).card := (card_biUnion hd).symm
    _ ≤ m := by simpa only [Fintype.card_fin] using (U.biUnion (L x)).card_le_univ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7294193c813c5977843489bac963c507d616ecb/reductions/oeis-a304525.R1.lean#L69-L91 (via LTS Wiki)
-- Credit: @Deldor14 for the indexing of a path or cycle used below.
/-- A single choice per undirected edge suffices. -/
lemma choose_labels
    (sym : ∀ x y, L x y = L y x)
    (inc : ∀ x y, x ≠ y → L x y ⊆ P x)
    (test : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      Disjoint (L x y) (P z) ∨ Disjoint (L x z) (P y))
    (many : ∀ x y, x ≠ y → 1 ≤ (L x y).card) :
    ∃ c : Fin n → Fin n → ℕ,
      (∀ x y, c x y = c y x) ∧ (∀ x y, x ≠ y → c x y < m) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → c x y ≠ c x z) ∧
      ∀ w : Fin 5 → Fin n, (Function.Injective w ∨
        (Function.Injective (fun i : Fin 4 => w i.castSucc) ∧ w 4 = w 0)) →
        c (w 0) (w 1) = c (w 2) (w 3) → c (w 1) (w 2) ≠ c (w 3) (w 4) := by
  let pick (s : Finset (Fin m)) : ℕ := if h : s.Nonempty then (s.min' h).val else 0
  let c (x y : Fin n) := pick (L x y)
  have chosen (x y : Fin n) (h : x ≠ y) : ∃ t ∈ L x y, t.val = c x y := by
    have ne := card_pos.mp (many x y h)
    refine ⟨_,min'_mem _ ne,?_⟩
    simp only [c,pick,dif_pos ne]
  have same (x y : Fin n) : c x y = c y x := congrArg pick (sym x y)
  refine ⟨c,same,?_,?_,?_⟩
  · intro x y h
    obtain ⟨t,_,ht⟩ := chosen x y h
    rw [← ht]
    exact t.isLt
  · intro x y z hy hz hne eq
    obtain ⟨t,ht,he⟩ := chosen x y hy
    obtain ⟨s,hs,hf⟩ := chosen x z hz
    have et : t = s := Fin.ext (he.trans (eq.trans hf.symm))
    subst s
    exact disjoint_left.mp (separate P L sym inc test x y z hy hz hne) ht hs
  · intro w hw h₀ h₁
    have inj : Function.Injective (fun i : Fin 4 => w i.castSucc) := by
      rcases hw with h|h
      · exact fun _ _ e => Fin.castSucc_injective _ (h e)
      · exact h.1
    have ne (i j : Fin 4) (h : i ≠ j) : w i.castSucc ≠ w j.castSucc :=
      fun e => h (inj e)
    have last : w 3 ≠ w 4 := by
      rcases hw with h|⟨_,h⟩
      · exact fun e => (by decide : (3 : Fin 5) ≠ 4) (h e)
      · rw [h]
        exact ne 3 0 (by decide)
    obtain ⟨a,ha,ea⟩ := chosen (w 2) (w 3) (ne 2 3 (by decide))
    obtain ⟨b,hb,eb⟩ := chosen (w 1) (w 0) (ne 1 0 (by decide))
    obtain ⟨u,hu,eu⟩ := chosen (w 2) (w 1) (ne 2 1 (by decide))
    obtain ⟨v,hv,ev⟩ := chosen (w 3) (w 4) last
    have ab : a = b := Fin.ext (ea.trans (h₀.symm.trans ((same _ _).trans eb.symm)))
    have uv : u = v := Fin.ext (eu.trans ((same _ _).trans (h₁.trans ev.symm)))
    subst b
    subst v
    rcases test (w 2) (w 3) (w 1) (ne 2 3 (by decide)) (ne 2 1 (by decide))
      (ne 3 1 (by decide)) with h|h
    · exact disjoint_left.mp h ha (inc _ _ (ne 1 0 (by decide)) hb)
    · exact disjoint_left.mp h hu (inc _ _ last hv)

/-- A failure of the local exclusion test gives a path or a cycle.
The two extra endpoints are allowed to coincide with each other. -/
lemma no_mutual (c : Fin n → Fin n → ℕ) (h : IsStarColoring n m c)
    (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (u v : Fin n) (zu : z ≠ u) (yv : y ≠ v)
    (e : c x y = c z u) (f : c x z = c y v) : False := by
  obtain ⟨sym,_,proper,star⟩ := h
  have ux : u ≠ x := by
    intro he
    subst u
    exact proper x y z xy xz yz (e.trans (sym z x))
  have uy : u ≠ y := by
    intro he
    subst u
    exact proper y x z xy.symm yz xz ((sym y x).trans (e.trans (sym z y)))
  have vx : v ≠ x := by
    intro he
    subst v
    exact proper x z y xz xy yz.symm (f.trans (sym y x))
  have vz : v ≠ z := by
    intro he
    subst v
    exact proper z x y xz.symm yz.symm xy ((sym z x).trans (f.trans (sym y z)))
  let w : Fin 5 → Fin n := ![u,z,x,y,v]
  have walk : Function.Injective w ∨
      (Function.Injective (fun i : Fin 4 => w i.castSucc) ∧ w 4 = w 0) := by
    by_cases uv : u = v
    · right
      refine ⟨?_,uv.symm⟩
      intro i j he
      fin_cases i <;> fin_cases j <;> simp [w] at he ⊢ <;> grind
    · left
      intro i j he
      fin_cases i <;> fin_cases j <;> simp [w] at he ⊢ <;> grind
  have small : univ.image (fun i : Fin 4 => c (w i.castSucc) (w i.succ)) ⊆
      ({c x y, c x z} : Finset ℕ) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [mem_insert,mem_singleton]
    fin_cases i
    · exact Or.inl ((sym u z).trans e.symm)
    · exact Or.inr (sym z x)
    · exact Or.inl rfl
    · exact Or.inr f.symm
  have low := (star w walk).trans (card_le_card small)
  rw [card_pair (proper x y z xy xz yz)] at low
  omega

/-- Every star colouring supplies lists of size one. Only labels of
off-diagonal edges are allowed to contribute to a vertex palette. -/
lemma local_of_star (c : Fin n → Fin n → ℕ) (h : IsStarColoring n m c) :
    ∃ (P : Fin n → Finset (Fin m)) (L : Fin n → Fin n → Finset (Fin m)),
      (∀ x y, L x y = L y x) ∧ (∀ x y, x ≠ y → L x y ⊆ P x) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
        Disjoint (L x y) (P z) ∨ Disjoint (L x z) (P y)) ∧
      ∀ x y, x ≠ y → 1 ≤ (L x y).card := by
  classical
  let B (x : Fin n) := univ.filter (fun i : Fin m => ∃ u, x ≠ u ∧ i.val = c x u)
  let E (x y : Fin n) := univ.filter (fun i : Fin m => i.val = c x y)
  refine ⟨B,E,?_,?_,?_,?_⟩
  · intro x y
    unfold E
    rw [h.1 x y]
  · intro x y hxy t ht
    exact mem_filter.mpr ⟨mem_univ _, y,hxy,(mem_filter.mp ht).2⟩
  · intro x y z xy xz yz
    by_contra! bad
    obtain ⟨i,hi,hiz⟩ := not_disjoint_iff.mp bad.1
    obtain ⟨j,hj,hjy⟩ := not_disjoint_iff.mp bad.2
    obtain ⟨u,zu,hu⟩ := (mem_filter.mp hiz).2
    obtain ⟨v,yv,hv⟩ := (mem_filter.mp hjy).2
    exact no_mutual c h x y z xy xz yz u v zu yv
      ((mem_filter.mp hi).2.symm.trans hu) ((mem_filter.mp hj).2.symm.trans hv)
  · intro x y hxy
    exact card_pos.mpr ⟨⟨c x y,h.2.1 x y hxy⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

/-- A linear cost per unit of coverage. The multiplicity may grow with n. -/
def H1 : Prop :=
  let cover := fun n m q : ℕ =>
    ∃ (P : Fin n → Finset (Fin m)) (L : Fin n → Fin n → Finset (Fin m)),
      (∀ x y, L x y = L y x) ∧ (∀ x y, x ≠ y → L x y ⊆ P x) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
        Disjoint (L x y) (P z) ∨ Disjoint (L x z) (P y)) ∧
      ∀ x y, x ≠ y → q ≤ (L x y).card
  ∃ C : ℕ, ∀ n : ℕ, ∃ m q : ℕ, 0 < q ∧ m ≤ C*n*q ∧ cover n m q

/-- A bounded integrality gap. The replacement may use arbitrary new palettes. -/
def H2 : Prop :=
  let cover := fun n m q : ℕ =>
    ∃ (P : Fin n → Finset (Fin m)) (L : Fin n → Fin n → Finset (Fin m)),
      (∀ x y, L x y = L y x) ∧ (∀ x y, x ≠ y → L x y ⊆ P x) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
        Disjoint (L x y) (P z) ∨ Disjoint (L x z) (P y)) ∧
      ∀ x y, x ≠ y → q ≤ (L x y).card
  ∃ D : ℕ, ∀ n m q : ℕ, 0 < q → cover n m q →
    ∃ k : ℕ, k*q ≤ D*m ∧ cover n k 1

/-- Neither proposed estimate imposes an additional conjecture on a
linear family of star colourings. -/
lemma necessary (C : ℕ)
    (linear : ∀ n, ∃ c : Fin n → Fin n → ℕ, IsStarColoring n (C*n) c) :
    H1 ∧ H2 := by
  constructor
  · refine ⟨C,?_⟩
    intro n
    obtain ⟨c,hc⟩ := linear n
    exact ⟨C*n,1,by decide,by simp,local_of_star c hc⟩
  · refine ⟨2*C,?_⟩
    rintro n m q _ ⟨B,E,sym,inc,test,many⟩
    by_cases hn : n ≤ 1
    · have eq : ∀ x y : Fin n, x = y := fun x y => Fin.ext (by omega)
      refine ⟨0,by simp,fun _ => ∅,fun _ _ => ∅,fun _ _ => rfl,?_,?_,?_⟩
      · exact fun x y ne => (ne (eq x y)).elim
      · exact fun x y _ ne => (ne (eq x y)).elim
      · exact fun x y ne => (ne (eq x y)).elim
    obtain ⟨c,hc⟩ := linear n
    refine ⟨C*n,?_,local_of_star c hc⟩
    calc
      C*n*q ≤ C*(2*(n-1))*q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2*C*((n-1)*q) := by ring
      _ ≤ 2*C*m := Nat.mul_le_mul_left _ (capacity B E sym inc test many)

theorem main : H1 → H2 → OMA.R_oeis_a304525_R1.H1 := by
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨D*C,0,?_⟩
  intro n
  obtain ⟨m,q,hq,hm,h⟩ := hC n
  obtain ⟨k,hk,B,E,sym,inc,test,many⟩ := hD n m q hq h
  have bound : k ≤ D*C*n := by
    apply Nat.le_of_mul_le_mul_right _ hq
    exact hk.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left D hm)
  obtain ⟨c,cs,cb,cp,avoid⟩ := choose_labels B E sym inc test many
  refine ⟨c,∅,cs,fun x y ne => lt_of_lt_of_le (cb x y ne) bound,cp,?_,?_,?_⟩
  · simp
  · simp
  · intro w hw h₀ h₁
    exact (avoid w hw h₀ h₁).elim

end OMA.R_oeis_a304525_R1_H1_R1

