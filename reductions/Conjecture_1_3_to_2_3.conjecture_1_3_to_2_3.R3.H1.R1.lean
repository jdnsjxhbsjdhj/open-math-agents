import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

-- Credit: @markjspivey-xwisee
/- Reduce the six-thin case by looking only at the first few levels at
   either end. The second level consists of the new minimal elements
   after deleting all the minima simultaneously. The first two steps
   use a bound on incomparability just at the minima, then just on
   points with at most three predecessors. Rank reversal lets us use
   those steps at both ends. This leaves a second level of size three
   at one end, or size four at both ends. The last two steps only
   require the degree bound near one end.
   This is a reduction of a known result (Peczarski, 2008).
   Rank reversal follows our two-minimum and marked-extension work. -/

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1

def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (_many : 3 ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m})
    (_thin : ∀ x : P, (∀ y : P, ¬ y < x) → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (F : Set (P →o ℕ)) (_all : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

def H2 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (_two : Set.ncard {m : P | ∀ y : P, ¬ y < m} = 2)
    (_cap : ∀ x : P, (Set.Iio x).ncard ≤ 3 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (F : Set (P →o ℕ)) (_all : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (_no : ¬ ∃ x y : P, ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)),
    let s := Set.ncard {t : P | (∃ i, i < t) ∧ ∀ i, i < t → ∀ j, ¬ j < i}
    s = 3 ∨ s = 4

def H3 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (_two : Set.ncard {m : P | ∀ y : P, ¬ y < m} = 2)
    (_three : Set.ncard {t : P | (∃ i, i < t) ∧ ∀ i, i < t → ∀ j, ¬ j < i} = 3)
    (_cap : ∀ x : P, (Set.Iio x).ncard ≤ 4 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (F : Set (P →o ℕ)) (_all : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

def H4 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (_two : Set.ncard {m : P | ∀ y : P, ¬ y < m} = 2)
    (_twoTop : Set.ncard {m : P | ∀ y : P, ¬ m < y} = 2)
    (_four : Set.ncard {t : P | (∃ i, i < t) ∧ ∀ i, i < t → ∀ j, ¬ j < i} = 4)
    (_fourTop : Set.ncard {t : P | (∃ i, t < i) ∧ ∀ i, t < i → ∀ j, ¬ i < j} = 4)
    (_cap : ∀ x : P, (Set.Iio x).ncard ≤ 4 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (F : Set (P →o ℕ)) (_all : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

theorem lower_end (many : H1) (level : H2) (three : H3)
    (P : Type) [Finite P] [PartialOrder P]
    (nt : ¬ Std.Total (α := P) (· ≤ ·))
    (prime : ∀ M : Set P, (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M,
      (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a)
    (thin : ∀ x : P, Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (F : Set (P →o ℕ)) (all : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬ ∃ x y : P, ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)) :
    Set.ncard {m : P | ∀ y : P, ¬ y < m} = 2 ∧
    Set.ncard {t : P | (∃ i, i < t) ∧ ∀ i, i < t → ∀ j, ¬ j < i} = 4 := by
  classical
  have lower : 2 ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m} := by
    by_contra! small
    have unique := (Set.ncard_le_one (Set.toFinite {m : P | ∀ y : P, ¬ y < m})).mp
      (show Set.ncard {m : P | ∀ y : P, ¬ y < m} ≤ 1 by omega)
    have below (a : P) : ∃ m : P, (∀ y, ¬ y < m) ∧ m ≤ a := by
      obtain ⟨m,h,l⟩ := (Set.toFinite (Set.Iic a)).exists_minimal ⟨a,le_rfl⟩
      exact ⟨m,fun y hy => hy.not_ge (l (hy.le.trans h) hy.le),h⟩
    apply nt
    constructor
    intro a b
    obtain ⟨m,mn,_⟩ := below a
    have bot (x : P) : m ≤ x := by
      obtain ⟨k,kn,hk⟩ := below x
      rwa [unique m mn k kn]
    by_cases ha : a = m
    · exact Or.inl (ha.symm ▸ bot b)
    by_cases hb : b = m
    · exact Or.inr (hb.symm ▸ bot a)
    let M := {x : P | x ≠ m}
    have proper : M ≠ Set.univ := fun e => (show m ∈ M from e.symm ▸ Set.mem_univ m) rfl
    refine prime M ?_ proper a ha b hb
    intro z hz x hx y hy
    have ze : z = m := Classical.byContradiction hz
    subst z
    exact ⟨iff_of_true (lt_of_le_of_ne (bot x) (Ne.symm hx)) (lt_of_le_of_ne (bot y) (Ne.symm hy)),
      iff_of_false (not_lt_of_ge (bot x)) (not_lt_of_ge (bot y))⟩
  have upper : ¬ 3 ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m} :=
    fun h => no (many P h (fun x _ => thin x) F all)
  have two : Set.ncard {m : P | ∀ y : P, ¬ y < m} = 2 := by omega
  exact ⟨two,(level P two (fun x _ => thin x) F all no).resolve_left
    (fun eq => no (three P two eq (fun x _ => thin x) F all))⟩

theorem reversal {P : Type} [PartialOrder P]
    (F : Set (P →o ℕ)) (all : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬ ∃ x y : P, ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)) :
    let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
    ¬ ∃ x y : Pᵒᵈ, ({g ∈ G | g x < g y}.ncard / G.ncard : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  intro G
  rintro ⟨x,y,p⟩
  let rev {Q : Type} [PartialOrder Q] (f : Q →o ℕ) : Qᵒᵈ →o ℕ :=
    ⟨fun i => Nat.card Q + 1 - f (OrderDual.ofDual i),
     fun _ _ h => Nat.sub_le_sub_left (f.monotone h) _⟩
  have bound {Q : Type} [PartialOrder Q] {f : Q →o ℕ}
      (h : Set.range f = Set.Icc 1 (Nat.card Q)) (i : Q) : 1 ≤ f i ∧ f i ≤ Nat.card Q :=
    show f i ∈ Set.Icc 1 (Nat.card Q) from h ▸ Set.mem_range_self i
  have full {Q : Type} [PartialOrder Q] {f : Q →o ℕ}
      (h : Set.range f = Set.Icc 1 (Nat.card Q)) :
      Set.range (rev f) = Set.Icc 1 (Nat.card Qᵒᵈ) := by
    change Set.range (rev f) = Set.Icc 1 (Nat.card Q)
    ext k
    constructor
    · rintro ⟨i,rfl⟩
      have hi := bound h (OrderDual.ofDual i)
      change 1 ≤ Nat.card Q + 1 - f (OrderDual.ofDual i) ∧
        Nat.card Q + 1 - f (OrderDual.ofDual i) ≤ Nat.card Q
      omega
    · rw [Set.mem_Icc]
      rintro ⟨l,u⟩
      have hm : Nat.card Q + 1 - k ∈ Set.range f := by rw [h,Set.mem_Icc];omega
      obtain ⟨i,hi⟩ := hm
      refine ⟨OrderDual.toDual i,?_⟩
      change Nat.card Q + 1 - f i = k
      omega
  have twice {Q : Type} [PartialOrder Q] {f : Q →o ℕ}
      (h : Set.range f = Set.Icc 1 (Nat.card Q)) : rev (rev f) = f := by
    ext i
    change Nat.card Q + 1 - (Nat.card Q + 1 - f i) = f i
    have hi := bound h i
    omega
  have inj (f g : P →o ℕ) (hf : f ∈ F) (hg : g ∈ F) (e : rev f = rev g) : f = g :=
    (twice ((all f).mp hf)).symm.trans ((congrArg rev e).trans (twice ((all g).mp hg)))
  have n : F.ncard = G.ncard := by
    refine Set.ncard_congr (fun f _ => rev f) (fun f h => full ((all f).mp h)) ?_ ?_
    · exact fun f g hf hg e => inj f g hf hg e
    exact fun g h => ⟨rev g,(all _).mpr (full h),twice h⟩
  have c : {f ∈ F | f (OrderDual.ofDual y) < f (OrderDual.ofDual x)}.ncard =
      {g ∈ G | g x < g y}.ncard := by
    refine Set.ncard_congr (fun f _ => rev f) ?_ ?_ ?_
    · rintro f ⟨hf,a⟩
      have h := (all _).mp hf
      have u := bound h (OrderDual.ofDual x)
      have v := bound h (OrderDual.ofDual y)
      refine ⟨full h,?_⟩
      change Nat.card P + 1 - f (OrderDual.ofDual x) < Nat.card P + 1 - f (OrderDual.ofDual y)
      omega
    · exact fun f g hf hg e => inj f g hf.1 hg.1 e
    rintro g ⟨hg,a⟩
    have h : Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ) := hg
    have u := bound h x
    have v := bound h y
    refine ⟨rev g,⟨(all _).mpr (full h),?_⟩,twice h⟩
    change Nat.card Pᵒᵈ + 1 - g y < Nat.card Pᵒᵈ + 1 - g x
    omega
  exact no ⟨OrderDual.ofDual y,OrderDual.ofDual x,by rw [c,n];exact p⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3.H1 := by
  intro many level three four P _ _ nt prime thin F all
  by_contra no
  have left := lower_end many level three P nt prime thin F all no
  have dt : ¬ Std.Total (α := Pᵒᵈ) (· ≤ ·) := by
    intro tot
    apply nt
    exact ⟨fun a b => tot.total (OrderDual.toDual b) (OrderDual.toDual a)⟩
  have right := lower_end many level three Pᵒᵈ dt
    (fun M aut proper a ha b hb => prime M
      (fun z hz i hi j hj => ⟨(aut z hz i hi j hj).2,(aut z hz i hi j hj).1⟩)
      proper b hb a ha)
    (fun x => by
      let a := OrderDual.ofDual x
      change Set.ncard {y : P | ¬ y ≤ a ∧ ¬ a ≤ y} ≤ 6
      have e : {y : P | ¬ y ≤ a ∧ ¬ a ≤ y} = {y : P | ¬ a ≤ y ∧ ¬ y ≤ a} :=
        Set.ext (fun _ => and_comm)
      rw [e]
      exact thin a)
    _ (fun _ => Iff.rfl) (reversal F all no)
  exact no (four P left.1 right.1 left.2 right.2 (fun x _ => thin x) F all)

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1
