import OMAStatements.S_mo_440757

namespace OMA.P_mo_440757

open OMA.S_mo_440757

/-! ### Part 1: Milnor Basis and Adams Cobar Complex Dimension Bounds -/

section Part1_SteenrodAndCobar

/-- Integer compositions of `d`: lists of positive natural numbers summing to `d`. -/
abbrev Composition (d : ℕ) : Type :=
  { l : List ℕ // (∀ x ∈ l, 1 ≤ x) ∧ l.sum = d }

lemma composition_one_card : Finite (Composition 1) ∧ Nat.card (Composition 1) = 1 := by
  have heq : Composition 1 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨[1], by simp, by simp⟩
      left_inv := fun ⟨l, hpos, hsum⟩ => by
        ext
        cases l with
        | nil => simp at hsum
        | cons a t =>
          have ha : 1 ≤ a := hpos a (by simp)
          simp only [List.sum_cons] at hsum
          cases t with
          | nil =>
            simp at hsum
            simp [hsum]
          | cons b u =>
            have hb : 1 ≤ b := hpos b (by simp)
            simp only [List.sum_cons] at hsum
            omega
      right_inv := fun () => rfl }
  exact ⟨Finite.of_equiv Unit heq.symm, by rw [Nat.card_congr heq]; simp⟩

def compSuccEquiv (d : ℕ) (hd : 1 ≤ d) : Composition (d + 1) ≃ Composition d ⊕ Composition d where
  toFun := fun ⟨l, hpos, hsum⟩ =>
    match l, hpos, hsum with
    | [], _, hsum => by simp at hsum
    | a :: t, hpos, hsum =>
      if ha1 : a = 1 then
        Sum.inl ⟨t, fun x hx => hpos x (by simp [hx]), by
          simp only [List.sum_cons, ha1] at hsum; omega⟩
      else
        Sum.inr ⟨(a - 1) :: t, by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · have ha : 1 ≤ a := hpos a (by simp)
            omega
          · exact hpos x (by simp [hx']), by
          have ha : 1 ≤ a := hpos a (by simp)
          simp only [List.sum_cons] at hsum ⊢
          omega⟩
  invFun := fun s =>
    match s with
    | Sum.inl ⟨t, hpos, hsum⟩ =>
      ⟨1 :: t, by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hpos x hx', by simp [hsum, Nat.add_comm]⟩
    | Sum.inr ⟨l, hpos, hsum⟩ =>
      match l, hpos, hsum with
      | [], _, hsum => by simp at hsum; omega
      | a :: t, hpos, hsum =>
        ⟨(a + 1) :: t, by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hpos x (by simp [hx']), by
          simp only [List.sum_cons] at hsum ⊢; omega⟩
  left_inv := fun ⟨l, hpos, hsum⟩ => by
    cases l with
    | nil => simp at hsum
    | cons a t =>
      by_cases ha1 : a = 1
      · subst ha1
        rfl
      · have ha : 1 ≤ a := hpos a (by simp)
        apply Subtype.ext
        simp only [ha1, ↓reduceDIte]
        have : a - 1 + 1 = a := by omega
        simp [this]
  right_inv := fun s => by
    cases s with
    | inl c =>
      rcases c with ⟨t, hpos, hsum⟩
      simp
    | inr c =>
      rcases c with ⟨l, hpos, hsum⟩
      cases l with
      | nil => simp at hsum; omega
      | cons a t =>
        have ha : 1 ≤ a := hpos a (by simp)
        have ha0 : a ≠ 0 := by omega
        simp [ha0]

lemma composition_card (d : ℕ) (hd : 1 ≤ d) :
    Finite (Composition d) ∧ Nat.card (Composition d) = 2 ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using composition_one_card
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      obtain ⟨hfin, hcard⟩ := ih hm
      have : Finite (Composition (m + 1)) := hfin
      have e := compSuccEquiv (m + 1) hm
      have hfin' : Finite (Composition (m + 2)) := Finite.of_equiv _ e.symm
      have := Fintype.ofFinite (Composition (m + 1))
      have := Fintype.ofFinite (Composition (m + 2))
      refine ⟨hfin', ?_⟩
      rw [Nat.card_congr e]
      simp only [Nat.card_eq_fintype_card, Fintype.card_sum]
      rw [← Nat.card_eq_fintype_card, hcard]
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      rw [h1, h2, pow_succ]
      ring

lemma milnor_deg_pos (i : ℕ) : 1 ≤ 2 ^ (i + 1) - 1 := by
  have : 2 ≤ 2 ^ (i + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

lemma milnor_deg_inj {i j : ℕ} (h : 2 ^ (i + 1) - 1 = 2 ^ (j + 1) - 1) : i = j := by
  have hi : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow _ _ (by omega)
  have hj : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
  have hpow : 2 ^ (i + 1) = 2 ^ (j + 1) := by omega
  have : i + 1 = j + 1 := Nat.pow_right_injective (by omega : 1 < 2) hpow
  omega

lemma list_sum_flatMap_replicate {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.flatMap (fun a => List.replicate (f a) (g a))).sum = (l.map (fun a => f a * g a)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, List.sum_append, List.sum_replicate, ih]

lemma list_count_flatMap_replicate {α : Type*} (l : List α) (f g : α → ℕ) (v : ℕ) :
    (l.flatMap (fun a => List.replicate (f a) (g a))).count v =
      (l.map (fun a => if g a = v then f a else 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
    congr 1
    by_cases h : g a = v
    · subst h; simp [List.count_replicate]
    · simp [List.count_replicate, h]

lemma list_sum_map_finRange {d : ℕ} (f : Fin d → ℕ) :
    ((List.finRange d).map f).sum = ∑ i : Fin d, f i := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (fun i => f i.succ))

def milnorToComp (d : ℕ) (r : MilnorMonomial d) : Composition d :=
  ⟨(List.finRange d).flatMap (fun i => List.replicate (r.1 i) (2 ^ (i.val + 1) - 1)), by
    intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨i, _, hxi⟩
    rw [List.mem_replicate] at hxi
    rw [hxi.2]
    exact milnor_deg_pos i.val, by
    rw [list_sum_flatMap_replicate, list_sum_map_finRange]
    exact r.2⟩

lemma milnorToComp_injective (d : ℕ) : Function.Injective (milnorToComp d) := by
  intro r₁ r₂ h
  have hlist : (milnorToComp d r₁).1 = (milnorToComp d r₂).1 := congrArg Subtype.val h
  apply Subtype.ext
  funext i
  have hcnt := congrArg (fun l => l.count (2 ^ (i.val + 1) - 1)) hlist
  simp only [milnorToComp, list_count_flatMap_replicate, list_sum_map_finRange] at hcnt
  have h1 : (∑ j : Fin d, if 2 ^ (j.val + 1) - 1 = 2 ^ (i.val + 1) - 1 then r₁.1 j else 0) = r₁.1 i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp only [ite_eq_right_iff]
      intro heq
      exfalso
      exact hji (Fin.ext (milnor_deg_inj heq))
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ j : Fin d, if 2 ^ (j.val + 1) - 1 = 2 ^ (i.val + 1) - 1 then r₂.1 j else 0) = r₂.1 i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp only [ite_eq_right_iff]
      intro heq
      exfalso
      exact hji (Fin.ext (milnor_deg_inj heq))
    · intro hi; exact absurd (Finset.mem_univ i) hi
  omega

lemma milnor_finite_all (d : ℕ) : Finite (MilnorMonomial d) := by
  cases d with
  | zero =>
    refine Finite.of_injective (fun _ : MilnorMonomial 0 => ()) ?_
    intro a b _
    apply Subtype.ext
    funext i
    exact Fin.elim0 i
  | succ k =>
    have : Finite (Composition (k + 1)) := (composition_card (k + 1) (by omega)).1
    exact Finite.of_injective (milnorToComp (k + 1)) (milnorToComp_injective (k + 1))

lemma milnor_card_le (d : ℕ) (hd : 1 ≤ d) : Nat.card (MilnorMonomial d) ≤ 2 ^ (d - 1) := by
  obtain ⟨hfin, hcard⟩ := composition_card d hd
  have : Finite (Composition d) := hfin
  calc Nat.card (MilnorMonomial d)
      ≤ Nat.card (Composition d) :=
        Nat.card_le_card_of_injective (milnorToComp d) (milnorToComp_injective d)
    _ = 2 ^ (d - 1) := hcard

/-- Positive `s`-tuples summing to `t`. -/
abbrev PosTuple (s t : ℕ) : Type :=
  { deg : Fin s → ℕ // (∀ j : Fin s, 1 ≤ deg j) ∧ (∑ j : Fin s, deg j) = t }

def posTupleEquivStep (s t : ℕ) :
    PosTuple (s + 2) (t + 2) ≃ PosTuple (s + 1) (t + 1) ⊕ PosTuple (s + 2) (t + 1) where
  toFun := fun ⟨deg, hpos, hsum⟩ =>
    if h0 : deg 0 = 1 then
      Sum.inl ⟨fun j => deg j.succ, fun j => hpos j.succ, by
        rw [Fin.sum_univ_succ] at hsum; dsimp only; omega⟩
    else
      Sum.inr ⟨Fin.cons (deg 0 - 1) (fun j => deg j.succ), by
        intro j
        refine Fin.cases ?_ ?_ j
        · have := hpos 0; simp; omega
        · intro k; simp [hpos k.succ], by
        rw [Fin.sum_univ_succ] at hsum ⊢
        have := hpos 0
        simp only [Fin.cons_zero, Fin.cons_succ]
        change deg 0 - 1 + ∑ j : Fin (s + 1), deg j.succ = t + 1
        omega⟩
  invFun := fun u =>
    match u with
    | Sum.inl ⟨deg, hpos, hsum⟩ =>
      ⟨Fin.cons 1 deg, by
        intro j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro k; simp [hpos k], by
        rw [Fin.sum_univ_succ]; simp [hsum]; omega⟩
    | Sum.inr ⟨deg, hpos, hsum⟩ =>
      ⟨Fin.cons (deg 0 + 1) (fun j => deg j.succ), by
        intro j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro k; simp [hpos k.succ], by
        rw [Fin.sum_univ_succ] at hsum ⊢
        simp only [Fin.cons_zero, Fin.cons_succ]
        change deg 0 + 1 + ∑ j : Fin (s + 1), deg j.succ = t + 2
        omega⟩
  left_inv := fun ⟨deg, hpos, hsum⟩ => by
    by_cases h0 : deg 0 = 1
    · simp only [h0, ↓reduceDIte]
      apply Subtype.ext; funext j
      refine Fin.cases ?_ ?_ j
      · simp [h0]
      · intro k; simp
    · simp only [h0, ↓reduceDIte]
      apply Subtype.ext; funext j
      refine Fin.cases ?_ ?_ j
      · have := hpos 0; simp; omega
      · intro k; simp
  right_inv := fun u => by
    cases u with
    | inl p =>
      rcases p with ⟨deg, hpos, hsum⟩
      simp
    | inr p =>
      rcases p with ⟨deg, hpos, hsum⟩
      have h0 : 1 ≤ deg 0 := hpos 0
      have hne : deg 0 + 1 ≠ 1 := by omega
      simp only [Fin.cons_zero, hne, ↓reduceDIte, Sum.inr.injEq]
      apply Subtype.ext; funext j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro k; simp

lemma posTuple_card_succ (t : ℕ) :
    ∀ s : ℕ, Finite (PosTuple (s + 1) (t + 1)) ∧
      Nat.card (PosTuple (s + 1) (t + 1)) = Nat.choose t s := by
  induction t with
  | zero =>
    intro s
    cases s with
    | zero =>
      have e : PosTuple 1 1 ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨fun _ => 1, fun _ => le_rfl, by simp⟩
          left_inv := fun ⟨deg, _, hsum⟩ => by
            apply Subtype.ext; funext j
            fin_cases j
            simpa using hsum.symm
          right_inv := fun () => rfl }
      exact ⟨Finite.of_equiv Unit e.symm, by rw [Nat.card_congr e]; simp⟩
    | succ s' =>
      have : IsEmpty (PosTuple (s' + 2) 1) := ⟨fun ⟨deg, hpos, hsum⟩ => by
        have hge : ∑ _j : Fin (s' + 2), 1 ≤ ∑ j : Fin (s' + 2), deg j :=
          Finset.sum_le_sum (fun j _ => hpos j)
        simp [hsum] at hge⟩
      exact ⟨inferInstance, by simp⟩
  | succ t' ih =>
    intro s
    cases s with
    | zero =>
      have e : PosTuple 1 (t' + 2) ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨fun _ => t' + 2, fun _ => Nat.succ_le_succ (Nat.zero_le _), by simp⟩
          left_inv := fun ⟨deg, _, hsum⟩ => by
            apply Subtype.ext; funext j
            fin_cases j
            simpa using hsum.symm
          right_inv := fun () => rfl }
      exact ⟨Finite.of_equiv Unit e.symm, by rw [Nat.card_congr e]; simp⟩
    | succ s' =>
      obtain ⟨hfin1, hcard1⟩ := ih s'
      obtain ⟨hfin2, hcard2⟩ := ih (s' + 1)
      have : Finite (PosTuple (s' + 1) (t' + 1)) := hfin1
      have : Finite (PosTuple (s' + 2) (t' + 1)) := hfin2
      have e := posTupleEquivStep s' t'
      have hfin : Finite (PosTuple (s' + 2) (t' + 2)) := Finite.of_equiv _ e.symm
      have := Fintype.ofFinite (PosTuple (s' + 1) (t' + 1))
      have := Fintype.ofFinite (PosTuple (s' + 2) (t' + 1))
      have := Fintype.ofFinite (PosTuple (s' + 2) (t' + 2))
      refine ⟨hfin, ?_⟩
      rw [Nat.card_congr e]
      simp only [Nat.card_eq_fintype_card, Fintype.card_sum]
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard1, hcard2]
      rw [Nat.choose_succ_succ, Nat.add_comm]

lemma posTuple_finite_all (s t : ℕ) : Finite (PosTuple s t) := by
  cases s with
  | zero =>
    refine Finite.of_injective (fun _ : PosTuple 0 t => ()) ?_
    intro a b _
    apply Subtype.ext; funext j; exact Fin.elim0 j
  | succ s' =>
    cases t with
    | zero =>
      have : IsEmpty (PosTuple (s' + 1) 0) := ⟨fun ⟨deg, hpos, hsum⟩ => by
        have hge : ∑ _j : Fin (s' + 1), 1 ≤ ∑ j : Fin (s' + 1), deg j :=
          Finset.sum_le_sum (fun j _ => hpos j)
        simp [hsum] at hge⟩
      exact inferInstance
    | succ t' =>
      exact (posTuple_card_succ t' s').1

def cobarEquivSigma (s t : ℕ) :
    CobarMonomial s t ≃ Σ deg : PosTuple s t, ∀ j : Fin s, MilnorMonomial (deg.1 j) where
  toFun := fun ⟨⟨deg, m⟩, hpos, hsum⟩ => ⟨⟨deg, hpos, hsum⟩, m⟩
  invFun := fun ⟨⟨deg, hpos, hsum⟩, m⟩ => ⟨⟨deg, m⟩, hpos, hsum⟩
  left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl

lemma cobar_finite_all (s t : ℕ) : Finite (CobarMonomial s t) := by
  have : Finite (PosTuple s t) := posTuple_finite_all s t
  have : ∀ deg : PosTuple s t, Finite (∀ j : Fin s, MilnorMonomial (deg.1 j)) := fun deg => by
    have : ∀ j : Fin s, Finite (MilnorMonomial (deg.1 j)) := fun j => milnor_finite_all (deg.1 j)
    infer_instance
  exact Finite.of_equiv _ (cobarEquivSigma s t).symm

lemma cobar_card_le (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t) :
    Nat.card (CobarMonomial s t) ≤ Nat.choose (t - 1) (s - 1) * 2 ^ (t - s) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have : Finite (PosTuple (s' + 1) (t' + 1)) := (posTuple_card_succ t' s').1
  have := Fintype.ofFinite (PosTuple (s' + 1) (t' + 1))
  have : ∀ n : ℕ, Finite (MilnorMonomial n) := milnor_finite_all
  have : ∀ n : ℕ, Fintype (MilnorMonomial n) := fun n => Fintype.ofFinite (MilnorMonomial n)
  rw [Nat.card_congr (cobarEquivSigma (s' + 1) (t' + 1))]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ deg : PosTuple (s' + 1) (t' + 1),
      Fintype.card (∀ j : Fin (s' + 1), MilnorMonomial (deg.1 j)) ≤ 2 ^ (t' + 1 - (s' + 1)) := by
    intro deg
    rw [Fintype.card_pi]
    calc ∏ j : Fin (s' + 1), Fintype.card (MilnorMonomial (deg.1 j))
        = ∏ j : Fin (s' + 1), Nat.card (MilnorMonomial (deg.1 j)) := by
          simp [Nat.card_eq_fintype_card]
      _ ≤ ∏ j : Fin (s' + 1), 2 ^ (deg.1 j - 1) :=
          Finset.prod_le_prod' (fun j _ => milnor_card_le (deg.1 j) (deg.2.1 j))
      _ = 2 ^ (∑ j : Fin (s' + 1), (deg.1 j - 1)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = 2 ^ (t' + 1 - (s' + 1)) := by
          congr 1
          have hsub : (∑ j : Fin (s' + 1), (deg.1 j - 1)) + (∑ _j : Fin (s' + 1), 1) =
              ∑ j : Fin (s' + 1), deg.1 j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have := deg.2.1 j; omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
            deg.2.2] at hsub
          omega
  calc ∑ deg : PosTuple (s' + 1) (t' + 1),
        Fintype.card (∀ j : Fin (s' + 1), MilnorMonomial (deg.1 j))
      ≤ ∑ _deg : PosTuple (s' + 1) (t' + 1), 2 ^ (t' + 1 - (s' + 1)) :=
        Finset.sum_le_sum (fun deg _ => hfiber deg)
    _ = Fintype.card (PosTuple (s' + 1) (t' + 1)) * 2 ^ (t' + 1 - (s' + 1)) := by simp
    _ = Nat.card (PosTuple (s' + 1) (t' + 1)) * 2 ^ (t' + 1 - (s' + 1)) := by
        rw [Nat.card_eq_fintype_card]
    _ = Nat.choose t' s' * 2 ^ (t' + 1 - (s' + 1)) := by
        rw [(posTuple_card_succ t' s').2]
    _ = Nat.choose (t' + 1 - 1) (s' + 1 - 1) * 2 ^ (t' + 1 - (s' + 1)) := by simp

lemma hockey_stick_choose (m n : ℕ) :
    (∑ s ∈ Finset.range (n + 1), Nat.choose (s + m) s) = Nat.choose (n + m + 1) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + 1 + m = k + m + 1 := by omega
    rw [h1, Nat.choose_succ_succ (k + m + 1) k]

lemma central_choose_le_pow (m : ℕ) : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at this
    exact this
  have hsum_all : (∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k) = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hpair : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k := by
    have hm1 : m ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
    have hm2 : m + 1 ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => Nat.choose (2 * m + 1) k) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega : m ≠ m + 1)] at hle
    exact hle
  rw [hsym, hsum_all] at hpair
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]; norm_num; ring
  omega

lemma adams_cobar_sum_le (m : ℕ) (hm : 1 ≤ m) :
    (∑ s : Fin (m + 1), Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m))) ≤ 8 ^ m ∧
    (∑ s : Fin (m + 1), Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m))) ^ 3 ≤ 2 ^ (9 * m) := by
  have h1 : (∑ s : Fin (m + 1), Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m))) ≤ 8 ^ m := by
    calc ∑ s : Fin (m + 1), Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m))
        ≤ ∑ s : Fin (m + 1), Nat.choose (s.val + 1 + m - 1) (s.val + 1 - 1) *
            2 ^ (s.val + 1 + m - (s.val + 1)) :=
          Finset.sum_le_sum (fun s _ => cobar_card_le (s.val + 1) (s.val + 1 + m) (by omega) (by omega))
      _ = ∑ s : Fin (m + 1), Nat.choose (s.val + m) s.val * 2 ^ m := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have h1 : s.val + 1 + m - 1 = s.val + m := by omega
          have h2 : s.val + 1 - 1 = s.val := by omega
          have h3 : s.val + 1 + m - (s.val + 1) = m := by omega
          rw [h1, h2, h3]
      _ = (∑ s ∈ Finset.range (m + 1), Nat.choose (s + m) s) * 2 ^ m := by
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun s => Nat.choose (s + m) s)]
      _ = Nat.choose (m + m + 1) m * 2 ^ m := by
          rw [hockey_stick_choose m m]
      _ = Nat.choose (2 * m + 1) m * 2 ^ m := by
          have : m + m + 1 = 2 * m + 1 := by omega
          rw [this]
      _ ≤ 4 ^ m * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) (central_choose_le_pow m)
      _ = 8 ^ m := by rw [← mul_pow]; norm_num
  refine ⟨h1, ?_⟩
  calc (∑ s : Fin (m + 1), Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m))) ^ 3
      ≤ (8 ^ m) ^ 3 := Nat.pow_le_pow_left h1 3
    _ = 2 ^ (9 * m) := by
        have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
        rw [h8, ← pow_mul, ← pow_mul]
        congr 1; ring

end Part1_SteenrodAndCobar

/-! ### Part 2: Exact-Sequence, Cohomology Subquotient, Filtration, and Adams Bounds -/

section Part2_HomologicalBounds

noncomputable def addGroupEquivQuotientProd {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    G ≃ (G ⧸ H) × H where
  toFun g :=
    ⟨QuotientAddGroup.mk g,
     ⟨g - Quotient.out (QuotientAddGroup.mk g : G ⧸ H), by
       have h : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk g : G ⧸ H)) : G ⧸ H) =
           QuotientAddGroup.mk g := Quotient.out_eq _
       rw [QuotientAddGroup.eq] at h
       simpa [sub_eq_add_neg, add_comm] using h⟩⟩
  invFun p := p.2.1 + Quotient.out p.1
  left_inv g := by simp
  right_inv p := by
    rcases p with ⟨q, ⟨h, hh⟩⟩
    have hmk : (QuotientAddGroup.mk (h + Quotient.out q) : G ⧸ H) = q := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff h).2 hh, zero_add]
      exact Quotient.out_eq q
    ext
    · exact hmk
    · simp [hmk]

lemma card_eq_quotient_mul_subgroup {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    Nat.card G = Nat.card (G ⧸ H) * Nat.card H := by
  rw [Nat.card_congr (addGroupEquivQuotientProd H), Nat.card_prod]

lemma exact_seq_card_bound {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C)
    (hex : ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b)
    (hA : Finite A) (hC : Finite C) :
    Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  have : Finite A := hA
  have : Finite C := hC
  -- Inject `B ⧸ g.ker` into `C`
  let φ : (B ⧸ g.ker) →+ C := QuotientAddGroup.lift g.ker g (fun _ hx => hx)
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    refine QuotientAddGroup.induction_on q₁ (fun b₁ => ?_) q₂ hq
    intro q₂
    refine QuotientAddGroup.induction_on q₂ (fun b₂ hq => ?_)
    have hsub : g (-b₁ + b₂) = 0 := by
      change g b₁ = g b₂ at hq
      simp [hq]
    exact QuotientAddGroup.eq.2 hsub
  have : Finite (B ⧸ g.ker) := Finite.of_injective φ hφ_inj
  have hquot_le : Nat.card (B ⧸ g.ker) ≤ Nat.card C :=
    Nat.card_le_card_of_injective φ hφ_inj
  -- Surject `A` onto `g.ker`
  let ψ : A → g.ker := fun a => ⟨f a, (hex (f a)).2 ⟨a, rfl⟩⟩
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := (hex b).1 hb
    exact ⟨a, Subtype.ext ha⟩
  have : Finite g.ker := Finite.of_surjective ψ hψ_surj
  have hker_le : Nat.card g.ker ≤ Nat.card A :=
    Nat.card_le_card_of_surjective ψ hψ_surj
  have hfinB : Finite B := Finite.of_equiv ((B ⧸ g.ker) × g.ker) (addGroupEquivQuotientProd g.ker).symm
  refine ⟨hfinB, ?_⟩
  rw [card_eq_quotient_mul_subgroup g.ker, Nat.mul_comm]
  exact Nat.mul_le_mul hker_le hquot_le

lemma cohomology_card_dvd {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (d₁ : A →+ B) (d₂ : B →+ C)
    (_hcomp : ∀ a : A, d₂ (d₁ a) = 0)
    (hB : Finite B) :
    Finite (d₂.ker ⧸ (d₁.range.comap d₂.ker.subtype)) ∧
    Nat.card (d₂.ker ⧸ (d₁.range.comap d₂.ker.subtype)) ∣ Nat.card B := by
  have : Finite B := hB
  have : Finite d₂.ker := Subtype.finite
  set H := d₁.range.comap d₂.ker.subtype
  have hfinQ : Finite (d₂.ker ⧸ H) :=
    Finite.of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  refine ⟨hfinQ, ?_⟩
  have hdvd1 : Nat.card (d₂.ker ⧸ H) ∣ Nat.card d₂.ker := by
    rw [card_eq_quotient_mul_subgroup H]
    exact dvd_mul_right _ _
  have hdvd2 : Nat.card d₂.ker ∣ Nat.card B := by
    rw [card_eq_quotient_mul_subgroup d₂.ker]
    exact dvd_mul_left _ _
  exact dvd_trans hdvd1 hdvd2

lemma filtration_card_bound {G : Type} [AddCommGroup G]
    (N : ℕ) (F : Fin (N + 1) → AddSubgroup G) (b : Fin N → ℕ)
    (hbot : F 0 = ⊥)
    (htop : F ⟨N, Nat.lt_succ_self N⟩ = ⊤)
    (hmono : ∀ i : Fin N, F i.castSucc ≤ F i.succ)
    (hgrad : ∀ i : Fin N,
      Finite ((F i.succ) ⧸ ((F i.castSucc).comap (F i.succ).subtype)) ∧
      Nat.card ((F i.succ) ⧸ ((F i.castSucc).comap (F i.succ).subtype)) ≤ b i) :
    Finite G ∧ Nat.card G ≤ ∏ i : Fin N, b i := by
  have hstep : ∀ k (hk : k ≤ N),
      Finite (F ⟨k, Nat.lt_succ_of_le hk⟩) ∧
      Nat.card (F ⟨k, Nat.lt_succ_of_le hk⟩) ≤ ∏ i : Fin k, b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : F ⟨0, Nat.lt_succ_of_le hk⟩ = ⊥ := hbot
      have e : (F ⟨0, Nat.lt_succ_of_le hk⟩) ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨0, (F _).zero_mem⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            rw [h0] at hx
            exact (AddSubgroup.mem_bot.mp hx).symm
          right_inv := fun () => rfl }
      exact ⟨Finite.of_equiv Unit e.symm, by rw [Nat.card_congr e]; simp⟩
    | succ k' ih =>
      intro hk
      have hk' : k' ≤ N := Nat.le_of_succ_le hk
      obtain ⟨hfin_prev, hcard_prev⟩ := ih hk'
      let idx : Fin N := ⟨k', hk⟩
      have hle : F idx.castSucc ≤ F idx.succ := hmono idx
      set H : AddSubgroup (F idx.succ) := (F idx.castSucc).comap (F idx.succ).subtype
      have eH : H ≃ F idx.castSucc :=
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨⟨x, hle hx⟩, hx⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have : Finite (F idx.castSucc) := hfin_prev
      have : Finite H := Finite.of_equiv _ eH.symm
      obtain ⟨hfinQ, hcardQ⟩ := hgrad idx
      have : Finite ((F idx.succ) ⧸ H) := hfinQ
      have hfin_cur : Finite (F idx.succ) :=
        Finite.of_equiv ((F idx.succ ⧸ H) × H) (addGroupEquivQuotientProd H).symm
      have hcard_cur : Nat.card (F idx.succ) ≤
          (∏ i : Fin k', b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk'⟩) * b idx := by
        rw [card_eq_quotient_mul_subgroup H, Nat.mul_comm, Nat.card_congr eH]
        exact Nat.mul_le_mul hcard_prev hcardQ
      have hprod_eq : (∏ i : Fin (k' + 1), b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
          (∏ i : Fin k', b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk'⟩) * b idx := by
        rw [Fin.prod_univ_castSucc]
        rfl
      rw [hprod_eq]
      exact ⟨hfin_cur, hcard_cur⟩
  obtain ⟨hfinTop, hcardTop⟩ := hstep N le_rfl
  have eTop : G ≃ F ⟨N, Nat.lt_succ_self N⟩ :=
    { toFun := fun g => ⟨g, by rw [htop]; trivial⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have : Finite (F ⟨N, Nat.lt_succ_self N⟩) := hfinTop
  refine ⟨Finite.of_equiv _ eTop.symm, ?_⟩
  rw [Nat.card_congr eTop]
  exact hcardTop

lemma adams_filtration_stable_bound {G : Type} [AddCommGroup G] (m : ℕ) (hm : 1 ≤ m)
    (F : Fin (m + 2) → AddSubgroup G)
    (hbot : F 0 = ⊥)
    (htop : F ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = ⊤)
    (hmono : ∀ s : Fin (m + 1), F s.castSucc ≤ F s.succ)
    (hgrad : ∀ s : Fin (m + 1),
      Finite ((F s.succ) ⧸ ((F s.castSucc).comap (F s.succ).subtype)) ∧
      Nat.card ((F s.succ) ⧸ ((F s.castSucc).comap (F s.succ).subtype)) ≤
        2 ^ Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m))) :
    Finite G ∧ Nat.card G ≤ 2 ^ (8 ^ m) := by
  obtain ⟨hfin, hcard⟩ := filtration_card_bound (m + 1) F
    (fun s => 2 ^ Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m)))
    hbot htop hmono hgrad
  refine ⟨hfin, ?_⟩
  calc Nat.card G
      ≤ ∏ s : Fin (m + 1), 2 ^ Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m)) := hcard
    _ = 2 ^ (∑ s : Fin (m + 1), Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m))) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ (8 ^ m) := Nat.pow_le_pow_right (by omega) (adams_cobar_sum_le m hm).1

end Part2_HomologicalBounds

/-! ### Part 3: EHP Exact-Sequence Propagation & Exponential Tower Comparison -/

section Part3_EHPAndTowers

lemma geom_sum_16 (m : ℕ) : 15 * (∑ r ∈ Finset.range m, 16 ^ r) + 1 = 16 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hpow : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [pow_succ, Nat.mul_comm]
    omega

lemma linear_le_pow_16 (m : ℕ) : m ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 16 ^ k := Nat.one_le_pow _ _ (by omega)
    have hpow : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [pow_succ, Nat.mul_comm]
    omega

lemma ehp_exponent_budget (m : ℕ) :
    8 ^ m + m + 4 * (∑ r ∈ Finset.range m, 16 ^ r) ≤ 4 * 16 ^ m := by
  have h8 : 8 ^ m ≤ 16 ^ m := Nat.pow_le_pow_left (by omega) m
  have hm : m ≤ 16 ^ m := linear_le_pow_16 m
  have hg := geom_sum_16 m
  omega

lemma ehp_unstable_bound (E : EHPSystem) :
    ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, 2 ≤ k →
      Finite (E.T m k) ∧
      Nat.card (E.T m k) ≤ 2 ^ (4 * 16 ^ m) ∧
      Nat.card (E.T m k) ≤ 2 ^ (2 ^ (4 * m + 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    -- Step 1: Descending induction from k = m + 2 down to k = 2
    have hdesc : ∀ d : ℕ, d ≤ m →
        Finite (E.T m (m + 2 - d)) ∧
        Nat.card (E.T m (m + 2 - d)) ≤
          2 ^ (8 ^ m + d + ∑ j ∈ Finset.range d,
            (if j = 0 then 0 else 4 * 16 ^ j)) := by
      intro d
      induction d with
      | zero =>
        intro _
        obtain ⟨hfin, hcard⟩ := E.stable_bound m (m + 2) hm (by omega)
        simpa using And.intro hfin hcard
      | succ d' ihd =>
        intro hd
        have hd' : d' ≤ m := by omega
        obtain ⟨hfin_next, hcard_next⟩ := ihd hd'
        set k := m + 2 - (d' + 1)
        have hk2 : 2 ≤ k := by omega
        have hkm : k ≤ m + 1 := by omega
        have hksucc : k + 1 = m + 2 - d' := by omega
        have hfin_k1 : Finite (E.T m (k + 1)) := by rw [hksucc]; exact hfin_next
        have hcard_k1 : Nat.card (E.T m (k + 1)) ≤
            2 ^ (8 ^ m + d' + ∑ j ∈ Finset.range d', (if j = 0 then 0 else 4 * 16 ^ j)) := by
          rw [hksucc]; exact hcard_next
        obtain ⟨f, g, hex⟩ := E.ehp_exact m k hm hk2 hkm
        have hstem : m + 1 - k = d' := by omega
        have hleft : Finite (E.T (m + 1 - k) (2 * k + 1)) ∧
            Nat.card (E.T (m + 1 - k) (2 * k + 1)) ≤
              2 ^ (if d' = 0 then 0 else 4 * 16 ^ d') := by
          rw [hstem]
          by_cases hd0 : d' = 0
          · subst hd0
            obtain ⟨hf0, hc0⟩ := E.stem_zero (2 * k + 1)
            simp [hf0, hc0]
          · simp only [hd0, ↓reduceIte]
            have hlt : d' < m := by omega
            have hd1 : 1 ≤ d' := by omega
            have h2k : 2 ≤ 2 * k + 1 := by omega
            obtain ⟨hf, hc, _⟩ := ih d' hlt hd1 (2 * k + 1) h2k
            exact ⟨hf, hc⟩
        have : Finite (E.T (m + 1 - k) (2 * k + 1)) := hleft.1
        have : Finite (ZMod 2 × E.T (m + 1 - k) (2 * k + 1)) := inferInstance
        obtain ⟨hfin_k, hcard_k⟩ := exact_seq_card_bound f g hex inferInstance hfin_k1
        refine ⟨hfin_k, ?_⟩
        have hprod_left : Nat.card (ZMod 2 × E.T (m + 1 - k) (2 * k + 1)) ≤
            2 * 2 ^ (if d' = 0 then 0 else 4 * 16 ^ d') := by
          rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
          exact Nat.mul_le_mul_left 2 hleft.2
        calc Nat.card (E.T m k)
            ≤ Nat.card (ZMod 2 × E.T (m + 1 - k) (2 * k + 1)) * Nat.card (E.T m (k + 1)) := hcard_k
          _ ≤ (2 * 2 ^ (if d' = 0 then 0 else 4 * 16 ^ d')) *
                2 ^ (8 ^ m + d' + ∑ j ∈ Finset.range d', (if j = 0 then 0 else 4 * 16 ^ j)) :=
              Nat.mul_le_mul hprod_left hcard_k1
          _ = 2 ^ (1 + (if d' = 0 then 0 else 4 * 16 ^ d') +
                (8 ^ m + d' + ∑ j ∈ Finset.range d', (if j = 0 then 0 else 4 * 16 ^ j))) := by
              rw [← pow_succ', ← pow_add]
              congr 1; ring
          _ = 2 ^ (8 ^ m + (d' + 1) +
                ∑ j ∈ Finset.range (d' + 1), (if j = 0 then 0 else 4 * 16 ^ j)) := by
              rw [Finset.sum_range_succ]
              congr 1; ring
    -- Step 2: Combine stable range and descending range
    intro k hk
    have hpow_eq : 4 * 16 ^ m = 2 ^ (4 * m + 2) := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h16, h4, ← pow_mul, ← pow_add]
      congr 1; ring
    by_cases hst : m + 2 ≤ k
    · obtain ⟨hfin, hcard⟩ := E.stable_bound m k hm hst
      have hle : 2 ^ (8 ^ m) ≤ 2 ^ (4 * 16 ^ m) := by
        apply Nat.pow_le_pow_right (by omega)
        have h8 : 8 ^ m ≤ 16 ^ m := Nat.pow_le_pow_left (by omega) m
        omega
      refine ⟨hfin, le_trans hcard hle, ?_⟩
      rw [← hpow_eq]
      exact le_trans hcard hle
    · set d := m + 2 - k
      have hd : d ≤ m := by omega
      have hk_eq : m + 2 - d = k := by omega
      obtain ⟨hfin, hcard⟩ := hdesc d hd
      rw [hk_eq] at hfin hcard
      have hexp : 8 ^ m + d + ∑ j ∈ Finset.range d, (if j = 0 then 0 else 4 * 16 ^ j) ≤
          4 * 16 ^ m := by
        have hsum_le : ∑ j ∈ Finset.range d, (if j = 0 then 0 else 4 * 16 ^ j) ≤
            4 * ∑ r ∈ Finset.range m, 16 ^ r := by
          calc ∑ j ∈ Finset.range d, (if j = 0 then 0 else 4 * 16 ^ j)
              ≤ ∑ j ∈ Finset.range d, 4 * 16 ^ j := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                split_ifs <;> omega
            _ ≤ ∑ j ∈ Finset.range m, 4 * 16 ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd) (fun _ _ _ => Nat.zero_le _)
            _ = 4 * ∑ r ∈ Finset.range m, 16 ^ r := by rw [Finset.mul_sum]
        have hbud := ehp_exponent_budget m
        omega
      have hcard' : Nat.card (E.T m k) ≤ 2 ^ (4 * 16 ^ m) :=
        le_trans hcard (Nat.pow_le_pow_right (by omega) hexp)
      refine ⟨hfin, hcard', ?_⟩
      rw [← hpow_eq]
      exact hcard'

lemma four_m_add_two_le_pow (m : ℕ) : 4 * m + 2 ≤ 2 ^ (m + 4) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h16 : 16 ≤ 2 ^ (k + 4) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ, Nat.mul_comm]
    omega

lemma exp_tower_bounds (E : EHPSystem) (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) :
    Nat.card (E.T (n - k) k) ≤ expTower 3 (n + k) ∧
    Nat.card (E.T (n - k) k) ≤ expTower 4 (n + k) := by
  set m := n - k
  have hm : 1 ≤ m := by omega
  have hnk : m + 4 ≤ n + k := by omega
  have h1 : Nat.card (E.T m k) ≤ 2 ^ (2 ^ (4 * m + 2)) :=
    (ehp_unstable_bound E m hm k hk).2.2
  have h3 : Nat.card (E.T m k) ≤ expTower 3 (n + k) := by
    simp only [expTower]
    refine le_trans h1 ?_
    apply Nat.pow_le_pow_right (by omega)
    apply Nat.pow_le_pow_right (by omega)
    calc 4 * m + 2 ≤ 2 ^ (m + 4) := four_m_add_two_le_pow m
      _ ≤ 2 ^ (n + k) := Nat.pow_le_pow_right (by omega) hnk
  have h34 : expTower 3 (n + k) ≤ expTower 4 (n + k) := by
    simp only [expTower]
    exact le_of_lt (Nat.lt_two_pow_self)
  exact ⟨h3, le_trans h3 h34⟩

def witnessT : ℕ → ℕ → Type
  | 1, 2 => ZMod 2
  | _, _ => PUnit

instance witnessAddCommGroup : ∀ m k, AddCommGroup (witnessT m k)
  | 1, 2 => inferInstanceAs (AddCommGroup (ZMod 2))
  | 0, _ => inferInstanceAs (AddCommGroup PUnit)
  | _ + 2, _ => inferInstanceAs (AddCommGroup PUnit)
  | 1, 0 => inferInstanceAs (AddCommGroup PUnit)
  | 1, 1 => inferInstanceAs (AddCommGroup PUnit)
  | 1, _ + 3 => inferInstanceAs (AddCommGroup PUnit)

lemma witnessT_eq_punit {m k : ℕ} (h : ¬ (m = 1 ∧ k = 2)) : witnessT m k = PUnit := by
  cases m with
  | zero => rfl
  | succ m' =>
    cases m' with
    | zero =>
      cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ k'' =>
          cases k'' with
          | zero => exact absurd ⟨rfl, rfl⟩ h
          | succ _ => rfl
    | succ _ => rfl

def witnessEHPSystem : EHPSystem where
  T := witnessT
  instAddCommGroup := witnessAddCommGroup
  stem_zero := fun k => by
    change Finite PUnit ∧ Nat.card PUnit = 1
    exact ⟨inferInstance, by simp⟩
  stable_bound := fun m k hm hmk => by
    have h : witnessT m k = PUnit := witnessT_eq_punit (by omega)
    rw [h]
    exact ⟨inferInstance, by simp; exact Nat.one_le_pow _ _ (by omega)⟩
  ehp_exact := fun m k hm hk hkm => by
    by_cases h12 : m = 1 ∧ k = 2
    · rcases h12 with ⟨rfl, rfl⟩
      let f : (ZMod 2 × witnessT 0 5) →+ witnessT 1 2 := AddMonoidHom.fst (ZMod 2) PUnit
      let g : witnessT 1 2 →+ witnessT 1 3 := 0
      refine ⟨f, g, fun x => ?_⟩
      simp only [g, AddMonoidHom.zero_apply, true_iff]
      exact ⟨(x, PUnit.unit), rfl⟩
    · have hmk' : witnessT m k = PUnit := witnessT_eq_punit h12
      refine ⟨0, 0, fun x => ?_⟩
      simp only [AddMonoidHom.zero_apply, true_iff]
      refine ⟨0, ?_⟩
      have hsub : Subsingleton (witnessT m k) := by rw [hmk']; infer_instance
      exact Subsingleton.elim _ _

lemma witness_exists : ∃ E : EHPSystem, Nat.card (E.T 1 2) = 2 := by
  refine ⟨witnessEHPSystem, ?_⟩
  change Nat.card (ZMod 2) = 2
  rw [Nat.card_eq_fintype_card, ZMod.card]

end Part3_EHPAndTowers

end OMA.P_mo_440757

open OMA.S_mo_440757 OMA.P_mo_440757

theorem OMA.solution : type_of% @OMA.S_mo_440757.main :=
  ⟨⟨milnor_finite_all, milnor_card_le, cobar_finite_all, cobar_card_le, adams_cobar_sum_le⟩,
   ⟨exact_seq_card_bound, cohomology_card_dvd, filtration_card_bound, adams_filtration_stable_bound⟩,
   ⟨fun E m k hm hk => ehp_unstable_bound E m hm k hk, exp_tower_bounds, witness_exists⟩⟩
