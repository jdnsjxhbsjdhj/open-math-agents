import OMAReductions.R_wp_woodall_s_conjecture_R1

-- Step wp-woodall-s-conjecture.R1.H1: hypothesis H1 of reduction wp-woodall-s-conjecture.R1
-- Credit: @para1lel

open scoped Classical
open Finset OMA.S_wp_woodall_s_conjecture

namespace OMA_wp_woodall_s_conjecture_R1_H1

section Graph

variable {V : Type} [Fintype V] [DecidableEq V]

private def ucut (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter fun a => (a.1 ∈ S ∧ a.2 ∉ S) ∨ (a.1 ∉ S ∧ a.2 ∈ S)

private def orient (F J : Finset (V × V)) : Finset (V × V) :=
  J ∪ (F \ J).image Prod.swap

private def DReach (H : Finset (V × V)) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => (x, y) ∈ H) u v

private def UStep (A : Finset (V × V)) (x y : V) : Prop :=
  (x, y) ∈ A ∨ (y, x) ∈ A

private def UReach (A : Finset (V × V)) (x y : V) : Prop :=
  Relation.ReflTransGen (UStep A) x y

private def IsUPath (A : Finset (V × V)) (l : List V) : Prop :=
  ∀ i (hi : i + 1 < l.length), UStep A (l[i]'(by omega)) (l[i + 1]'hi)

private noncomputable def pickArc (A : Finset (V × V)) (x y : V) : V × V :=
  if (x, y) ∈ A then (x, y) else (y, x)

omit [Fintype V] in
private lemma mem_orient {F J : Finset (V × V)} {x y : V} :
    (x, y) ∈ orient F J ↔ (x, y) ∈ J ∨ (y, x) ∈ F \ J := by
  simp only [orient, mem_union, mem_image]
  constructor
  · rintro (h | ⟨⟨a, b⟩, hab, heq⟩)
    · exact Or.inl h
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact Or.inr hab
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨(y, x), h, rfl⟩

omit [Fintype V] in
private lemma orient_subset_of_sdiff_subset {F F' J J' : Finset (V × V)}
    (hJ : J ⊆ J') (hFJ : F \ J ⊆ F' \ J') :
    orient F J ⊆ orient F' J' := by
  intro a ha
  rcases a with ⟨x, y⟩
  rw [mem_orient] at ha ⊢
  rcases ha with h | h
  · exact Or.inl (hJ h)
  · exact Or.inr (hFJ h)

omit [Fintype V] [DecidableEq V] in
private lemma dreach_mono {H₁ H₂ : Finset (V × V)} (hsub : H₁ ⊆ H₂) {u v : V}
    (h : DReach H₁ u v) : DReach H₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.tail ih (hsub hab)

omit [Fintype V] in
private lemma dreach_exit_cut {H : Finset (V × V)} {S : Finset V} {u v : V}
    (h : DReach H u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x y : V, x ∈ S ∧ y ∉ S ∧ (x, y) ∈ H := by
  induction h with
  | refl => exact absurd hu hv
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, c, hb, hv, hbc⟩
    · exact ih hb

omit [Fintype V] in
private lemma dreach_enter_cut {H : Finset (V × V)} {S : Finset V} {u v : V}
    (h : DReach H u v) (hu : u ∉ S) (hv : v ∈ S) :
    ∃ x y : V, x ∉ S ∧ y ∈ S ∧ (x, y) ∈ H := by
  induction h with
  | refl => exact absurd hv hu
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · exact ih hb
    · exact ⟨b, c, hb, hv, hbc⟩

private lemma two_le_card_ucut {E : Finset (V × V)}
    (hmin : ∀ S : Finset V, IsDicutSet E S → 2 ≤ (dicutEdges E S).card)
    {S : Finset V} (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    2 ≤ (ucut E S).card := by
  by_cases hin : ∀ a ∈ E, a.1 ∉ S → a.2 ∉ S
  · have hdic : IsDicutSet E S := ⟨hne, hnu, hin⟩
    have hsub : dicutEdges E S ⊆ ucut E S := by
      intro a ha
      simp only [dicutEdges, ucut, mem_filter] at ha ⊢
      exact ⟨ha.1, Or.inl ha.2⟩
    exact (hmin S hdic).trans (card_le_card hsub)
  · by_cases hout : ∀ a ∈ E, a.1 ∈ S → a.2 ∈ S
    · let T := Finset.univ \ S
      have hTne : T.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        apply hnu
        ext x
        simp only [mem_univ, iff_true]
        by_contra hx
        have : x ∈ T := mem_sdiff.mpr ⟨mem_univ x, hx⟩
        rw [hemp] at this
        exact notMem_empty x this
      have hTnu : T ≠ Finset.univ := by
        intro htu
        rcases hne with ⟨x, hx⟩
        have : x ∈ T := by rw [htu]; exact mem_univ x
        exact (mem_sdiff.mp this).2 hx
      have hTdic : IsDicutSet E T := by
        refine ⟨hTne, hTnu, fun a ha ha1 => ?_⟩
        have h1 : a.1 ∈ S := by
          by_contra h1
          exact ha1 (mem_sdiff.mpr ⟨mem_univ _, h1⟩)
        have h2 : a.2 ∈ S := hout a ha h1
        intro h2T
        exact (mem_sdiff.mp h2T).2 h2
      have hsub : dicutEdges E T ⊆ ucut E S := by
        intro a ha
        simp only [dicutEdges, ucut, mem_filter, T, mem_sdiff, mem_univ, true_and] at ha ⊢
        exact ⟨ha.1, Or.inr ⟨ha.2.1, by tauto⟩⟩
      exact (hmin T hTdic).trans (card_le_card hsub)
    · push Not at hin hout
      rcases hin with ⟨a₁, ha₁E, ha₁1, ha₁2⟩
      rcases hout with ⟨a₂, ha₂E, ha₂1, ha₂2⟩
      have hne12 : a₁ ≠ a₂ := fun heq => ha₁1 (heq ▸ ha₂1)
      have hsub : ({a₁, a₂} : Finset (V × V)) ⊆ ucut E S := by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mem_filter.mpr ⟨ha₁E, Or.inr ⟨ha₁1, ha₁2⟩⟩
        · exact mem_filter.mpr ⟨ha₂E, Or.inl ⟨ha₂1, ha₂2⟩⟩
      calc 2 = ({a₁, a₂} : Finset (V × V)).card := (card_pair hne12).symm
        _ ≤ (ucut E S).card := card_le_card hsub

omit [Fintype V] [DecidableEq V] in
private lemma ustep_symm {A : Finset (V × V)} {x y : V} (h : UStep A x y) : UStep A y x :=
  h.symm

omit [Fintype V] in
private lemma pickArc_mem {A : Finset (V × V)} {x y : V} (h : UStep A x y) :
    pickArc A x y ∈ A := by
  unfold pickArc
  split_ifs with hxy
  · exact hxy
  · rcases h with h1 | h2
    · exact absurd h1 hxy
    · exact h2

omit [Fintype V] in
private lemma pickArc_eq {A : Finset (V × V)} {x y : V} (_h : UStep A x y) :
    pickArc A x y = (x, y) ∨ pickArc A x y = (y, x) := by
  unfold pickArc
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype V] [DecidableEq V] in
private lemma ureach_exists_path {A : Finset (V × V)} {x y : V} (h : UReach A x y) :
    ∃ l : List V, 1 ≤ l.length ∧
      (∀ (h0 : 0 < l.length), l[0]'h0 = x) ∧
      (∀ (hl : l.length - 1 < l.length), l[l.length - 1]'hl = y) ∧
      IsUPath A l := by
  induction h with
  | refl =>
    refine ⟨[x], by simp, fun _ => rfl, fun _ => rfl, fun i hi => by simp at hi⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨l, hlen, h0, hlast, hpath⟩
    refine ⟨l ++ [c], by simp, ?_, ?_, ?_⟩
    · intro h0'
      rw [List.getElem_append_left (by omega)]
      exact h0 (by omega)
    · intro hl'
      have hidx : (l ++ [c]).length - 1 = l.length := by simp
      simp only [hidx, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i + 1 < l.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
        exact hpath i hil
      · have hi_eq : i = l.length - 1 := by omega
        have h1 : (l ++ [c])[i]'(by simp; omega) = b := by
          rw [List.getElem_append_left (by omega)]
          simp only [hi_eq]
          exact hlast (by omega)
        have h2 : (l ++ [c])[i + 1]'(by simp; omega) = c := by
          have : i + 1 = l.length := by omega
          simp only [this, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton]
        rw [h1, h2]
        exact hbc

private lemma exists_ureach_to_R {E : Finset (V × V)}
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (ucut E S).card)
    {R : Finset V} {e₀ : V × V} {u x₁ : V}
    (hu : u ∈ R) (_hx₁ : x₁ ∉ R) (_he₀ : e₀ = (u, x₁) ∨ e₀ = (x₁, u)) :
    ∃ w ∈ R, UReach (E.erase e₀) x₁ w := by
  by_contra hno
  push Not at hno
  let C : Finset V := Finset.univ.filter fun y => UReach (E.erase e₀) x₁ y
  have hx₁C : x₁ ∈ C := by
    simp only [C, mem_filter, mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hCne : C.Nonempty := ⟨x₁, hx₁C⟩
  have huC : u ∉ C := by
    intro hu'
    exact hno u hu (mem_filter.mp hu').2
  have hCnu : C ≠ Finset.univ := fun heq => huC (by rw [heq]; exact mem_univ u)
  have hsub : ucut E C ⊆ {e₀} := by
    intro a ha
    rw [mem_singleton]
    by_contra hne
    have ha' : a ∈ E.erase e₀ := mem_erase.mpr ⟨hne, (mem_filter.mp ha).1⟩
    rcases (mem_filter.mp ha).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hr1 : UReach (E.erase e₀) x₁ a.1 := (mem_filter.mp h1).2
      have hr2 : UReach (E.erase e₀) x₁ a.2 :=
        Relation.ReflTransGen.tail hr1 (Or.inl ha')
      exact h2 (mem_filter.mpr ⟨mem_univ _, hr2⟩)
    · have hr2 : UReach (E.erase e₀) x₁ a.2 := (mem_filter.mp h2).2
      have hr1 : UReach (E.erase e₀) x₁ a.1 :=
        Relation.ReflTransGen.tail hr2 (Or.inr ha')
      exact h1 (mem_filter.mpr ⟨mem_univ _, hr1⟩)
  have hle : (ucut E C).card ≤ 1 := (card_le_card hsub).trans (by simp)
  have hge := hcut C hCne hCnu
  omega

private lemma exists_min_ear_path {E : Finset (V × V)}
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (ucut E S).card)
    {R : Finset V} {e₀ : V × V} {u x₁ : V}
    (hu : u ∈ R) (hx₁ : x₁ ∉ R) (he₀ : e₀ = (u, x₁) ∨ e₀ = (x₁, u)) :
    ∃ l : List V, 2 ≤ l.length ∧
      (∀ (h0 : 0 < l.length), l[0]'h0 = x₁) ∧
      (∀ (hl : l.length - 1 < l.length), l[l.length - 1]'hl ∈ R) ∧
      (∀ i (hi : i + 1 < l.length), l[i]'(by omega) ∉ R) ∧
      (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i]'hi ≠ l[j]'hj) ∧
      IsUPath (E.erase e₀) l := by
  obtain ⟨w, hwR, hreach⟩ := exists_ureach_to_R hcut hu hx₁ he₀
  let P : ℕ → Prop := fun k =>
    ∃ l : List V, l.length = k ∧ 2 ≤ l.length ∧
      (∀ (h0 : 0 < l.length), l[0]'h0 = x₁) ∧
      (∀ (hl : l.length - 1 < l.length), l[l.length - 1]'hl ∈ R) ∧
      IsUPath (E.erase e₀) l
  have hex : ∃ k, P k := by
    obtain ⟨l, hlen, h0, hlast, hpath⟩ := ureach_exists_path hreach
    have hlen2 : 2 ≤ l.length := by
      by_contra hlt
      have heq1 : l.length = 1 := by omega
      have hx : l[0]'(by omega) = x₁ := h0 (by omega)
      have hw : l[l.length - 1]'(by omega) = w := hlast (by omega)
      have hidx : l.length - 1 = 0 := by omega
      simp only [hidx] at hw
      exact hx₁ (hx ▸ hw ▸ hwR)
    exact ⟨l.length, l, rfl, hlen2, h0, fun hl => by rw [hlast hl]; exact hwR, hpath⟩
  let k₀ := Nat.find hex
  obtain ⟨l, hlk, hlen2, h0, hlast, hpath⟩ := Nat.find_spec hex
  have hmin_k : ∀ k, P k → k₀ ≤ k := fun k hk => Nat.find_min' hex hk
  have hnoR : ∀ i (hi : i + 1 < l.length), l[i]'(by omega) ∉ R := by
    intro i hi hmem
    have hi1 : 1 ≤ i := by
      by_contra hz
      have hi0 : i = 0 := by omega
      subst hi0
      exact hx₁ (h0 (by omega) ▸ hmem)
    let l' := l.take (i + 1)
    have hl'len : l'.length = i + 1 := List.length_take_of_le (by omega)
    have hP' : P (i + 1) := by
      refine ⟨l', hl'len, by omega, ?_, ?_, ?_⟩
      · intro h0'
        rw [List.getElem_take]
        exact h0 (by omega)
      · intro hl'
        rw [List.getElem_take]
        simpa [hl'len] using hmem
      · intro j hj
        rw [List.getElem_take, List.getElem_take]
        exact hpath j (by omega)
    have := hmin_k (i + 1) hP'
    omega
  have hnodup : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i]'hi ≠ l[j]'hj := by
    intro i j hi hj hij heq
    by_cases hjlast : j = l.length - 1
    · have hiR : l[i]'hi ∈ R := by rw [heq]; simpa [hjlast] using hlast (by omega)
      exact hnoR i (by omega) hiR
    · have hjlt : j + 1 < l.length := by omega
      let l' := l.take (i + 1) ++ l.drop (j + 1)
      have hltake : (l.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
      have hldrop : (l.drop (j + 1)).length = l.length - (j + 1) := List.length_drop
      have hl'len : l'.length = i + 1 + (l.length - (j + 1)) := by
        simp [l', hltake, hldrop]
      have hP' : P l'.length := by
        refine ⟨l', rfl, by omega, ?_, ?_, ?_⟩
        · intro h0'
          dsimp only [l']
          rw [List.getElem_append_left (by rw [hltake]; omega), List.getElem_take]
          exact h0 (by omega)
        · intro hl'
          have hidx : j + 1 + (l'.length - 1 - (l.take (i + 1)).length) = l.length - 1 := by
            rw [hl'len, hltake]; omega
          have hge_take : (l.take (i + 1)).length ≤ l'.length - 1 := by
            rw [hl'len, hltake]; omega
          dsimp only [l']
          rw [List.getElem_append_right hge_take, List.getElem_drop]
          simp only [hidx]
          exact hlast (by omega)
        · intro r hr
          dsimp only [l']
          by_cases hr1 : r + 1 < i + 1
          · rw [List.getElem_append_left (by rw [hltake]; omega),
              List.getElem_append_left (by rw [hltake]; omega),
              List.getElem_take, List.getElem_take]
            exact hpath r (by omega)
          · by_cases hr2 : r = i
            · subst hr2
              rw [List.getElem_append_left (by rw [hltake]; omega),
                List.getElem_append_right (by rw [hltake]),
                List.getElem_take, List.getElem_drop]
              have hidx : j + 1 + (r + 1 - (l.take (r + 1)).length) = j + 1 := by
                rw [hltake]; omega
              simp only [hidx]
              rw [heq]
              exact hpath j hjlt
            · rw [List.getElem_append_right (by rw [hltake]; omega),
                List.getElem_append_right (by rw [hltake]; omega),
                List.getElem_drop, List.getElem_drop]
              have hidx1 : j + 1 + (r + 1 - (l.take (i + 1)).length) =
                  (j + 1 + (r - (l.take (i + 1)).length)) + 1 := by omega
              simp only [hidx1]
              exact hpath (j + 1 + (r - (l.take (i + 1)).length)) (by omega)
      have := hmin_k l'.length hP'
      omega
  exact ⟨l, hlen2, h0, hlast, hnoR, hnodup, hpath⟩

omit [Fintype V] [DecidableEq V] in
private lemma dreach_along_list {H : Finset (V × V)} (p : List V)
    (hstep : ∀ i (hi : i + 1 < p.length), (p[i]'(by omega), p[i + 1]'hi) ∈ H) :
    ∀ d i (hi : i + d < p.length), DReach H (p[i]'(by omega)) (p[i + d]'hi) := by
  intro d
  induction d with
  | zero =>
    intro i hi
    simp only [Nat.add_zero]
    exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := hstep (i + d) (by omega)
    exact Relation.ReflTransGen.tail h1 h2

private lemma ear_step {E : Finset (V × V)}
    (hloop : ∀ a ∈ E, a.1 ≠ a.2)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (ucut E S).card)
    {R : Finset V} {F J : Finset (V × V)}
    (hRne : R.Nonempty) (hRnu : R ≠ Finset.univ)
    (hFE : F ⊆ E) (hJF : J ⊆ F)
    (hFR : ∀ a ∈ F, a.1 ∈ R ∧ a.2 ∈ R)
    (hstrong : ∀ x ∈ R, ∀ y ∈ R, DReach (orient F J) x y) :
    ∃ (R' : Finset V) (F' J' : Finset (V × V)),
      R ⊆ R' ∧ R.card < R'.card ∧
      F' ⊆ E ∧ J' ⊆ F' ∧
      (∀ a ∈ F', a.1 ∈ R' ∧ a.2 ∈ R') ∧
      (∀ x ∈ R', ∀ y ∈ R', DReach (orient F' J') x y) := by
  have hcutR := hcut R hRne hRnu
  have hcut_ne : (ucut E R).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₀, he₀_uc⟩ := hcut_ne
  have he₀E : e₀ ∈ E := (mem_filter.mp he₀_uc).1
  obtain ⟨u, x₁, huR, hx₁R, he₀_eq⟩ :
      ∃ u x₁ : V, u ∈ R ∧ x₁ ∉ R ∧ (e₀ = (u, x₁) ∨ e₀ = (x₁, u)) := by
    rcases (mem_filter.mp he₀_uc).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e₀.1, e₀.2, h1, h2, Or.inl (Prod.eta e₀).symm⟩
    · exact ⟨e₀.2, e₀.1, h2, h1, Or.inr (Prod.eta e₀).symm⟩
  obtain ⟨l, hlen2, hl0, hllast, hlnoR, hlnodup, hlpath⟩ :=
    exists_min_ear_path hcut huR hx₁R he₀_eq
  let p : List V := u :: l
  let m : ℕ := l.length - 1
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hplen : p.length = m + 2 := by simp [p, m]; omega
  have hlstep : ∀ k (hk0 : k ≠ 0) (hkl : k < l.length),
      UStep (E.erase e₀) (l[k - 1]'(by omega)) (l[k]'hkl) := by
    intro k hk0 hkl
    have hstep := hlpath (k - 1) (by omega)
    have hk1 : k - 1 + 1 = k := by omega
    simpa [hk1] using hstep
  let arc : Fin (m + 1) → V × V := fun t =>
    if ht : t.val = 0 then e₀
    else pickArc (E.erase e₀) (l[t.val - 1]'(by omega)) (l[t.val]'(by omega))
  have harc_E : ∀ t : Fin (m + 1), arc t ∈ E := by
    intro t
    dsimp only [arc]
    split_ifs with ht
    · exact he₀E
    · exact (mem_erase.mp (pickArc_mem (hlstep t.val ht (by omega)))).2
  have harc_endpoints : ∀ t : Fin (m + 1),
      arc t = (p[t.val]'(by omega), p[t.val + 1]'(by omega)) ∨
      arc t = (p[t.val + 1]'(by omega), p[t.val]'(by omega)) := by
    intro t
    dsimp only [arc]
    split_ifs with ht
    · have hp0 : p[t.val]'(by omega) = u := by simp [p, ht]
      have hp1 : p[t.val + 1]'(by omega) = x₁ := by
        simp only [p, ht, zero_add, List.getElem_cons_succ]
        exact hl0 (by omega)
      rw [hp0, hp1]
      exact he₀_eq
    · have hpa : p[t.val]'(by omega) = l[t.val - 1]'(by omega) := by
        rcases Nat.exists_eq_succ_of_ne_zero ht with ⟨r, hr⟩
        simp [p, hr]
      have hpb : p[t.val + 1]'(by omega) = l[t.val]'(by omega) := by
        simp [p]
      rw [hpa, hpb]
      exact pickArc_eq (hlstep t.val ht (by omega))
  have harc_notF : ∀ t : Fin (m + 1), arc t ∉ F := by
    intro t hmem
    have hR2 := hFR (arc t) hmem
    rcases harc_endpoints t with heq | heq
    · rw [heq] at hR2
      by_cases ht : t.val = 0
      · have hp1 : p[t.val + 1]'(by omega) = x₁ := by
          simp only [p, ht, zero_add, List.getElem_cons_succ]
          exact hl0 (by omega)
        exact hx₁R (hp1 ▸ hR2.2)
      · have hpa : p[t.val]'(by omega) = l[t.val - 1]'(by omega) := by
          rcases Nat.exists_eq_succ_of_ne_zero ht with ⟨r, hr⟩
          simp [p, hr]
        exact hlnoR (t.val - 1) (by omega) (hpa ▸ hR2.1)
    · rw [heq] at hR2
      by_cases ht : t.val = 0
      · have hp1 : p[t.val + 1]'(by omega) = x₁ := by
          simp only [p, ht, zero_add, List.getElem_cons_succ]
          exact hl0 (by omega)
        exact hx₁R (hp1 ▸ hR2.1)
      · have hpa : p[t.val]'(by omega) = l[t.val - 1]'(by omega) := by
          rcases Nat.exists_eq_succ_of_ne_zero ht with ⟨r, hr⟩
          simp [p, hr]
        exact hlnoR (t.val - 1) (by omega) (hpa ▸ hR2.2)
  have harc_inj : Function.Injective arc := by
    intro t₁ t₂ heq
    by_contra hne
    wlog hlt : t₁.val < t₂.val generalizing t₁ t₂
    · exact this heq.symm (Ne.symm hne) (by omega)
    by_cases ht₁ : t₁.val = 0
    · have ha1 : arc t₁ = e₀ := by dsimp only [arc]; rw [dif_pos ht₁]
      have ht₂ : t₂.val ≠ 0 := by omega
      have ha2 : arc t₂ ∈ E.erase e₀ := by
        dsimp only [arc]; rw [dif_neg ht₂]
        exact pickArc_mem (hlstep t₂.val ht₂ (by omega))
      rw [← heq, ha1] at ha2
      exact (mem_erase.mp ha2).1 rfl
    · have ht₂ : t₂.val ≠ 0 := by omega
      have h1 : arc t₁ = (l[t₁.val - 1]'(by omega), l[t₁.val]'(by omega)) ∨
          arc t₁ = (l[t₁.val]'(by omega), l[t₁.val - 1]'(by omega)) := by
        dsimp only [arc]; rw [dif_neg ht₁]
        exact pickArc_eq (hlstep t₁.val ht₁ (by omega))
      have h2 : arc t₂ = (l[t₂.val - 1]'(by omega), l[t₂.val]'(by omega)) ∨
          arc t₂ = (l[t₂.val]'(by omega), l[t₂.val - 1]'(by omega)) := by
        dsimp only [arc]; rw [dif_neg ht₂]
        exact pickArc_eq (hlstep t₂.val ht₂ (by omega))
      rw [heq] at h1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have := h1.symm.trans h2
        simp only [Prod.mk.injEq] at this
        exact hlnodup (t₁.val - 1) (t₂.val - 1) (by omega) (by omega) (by omega) this.1
      · have := h1.symm.trans h2
        simp only [Prod.mk.injEq] at this
        exact hlnodup (t₁.val - 1) t₂.val (by omega) (by omega) (by omega) this.1
      · have := h1.symm.trans h2
        simp only [Prod.mk.injEq] at this
        exact hlnodup (t₁.val - 1) t₂.val (by omega) (by omega) (by omega) this.2
      · have := h1.symm.trans h2
        simp only [Prod.mk.injEq] at this
        exact hlnodup (t₁.val - 1) (t₂.val - 1) (by omega) (by omega) (by omega) this.2
  let earArcs : Finset (V × V) := Finset.univ.image arc
  let earFwd : Finset (V × V) :=
    (Finset.univ.filter fun t : Fin (m + 1) =>
      arc t = (p[t.val]'(by omega), p[t.val + 1]'(by omega))).image arc
  let F' : Finset (V × V) := F ∪ earArcs
  let J' : Finset (V × V) := J ∪ earFwd
  let R' : Finset V := R ∪ l.toFinset
  have hRR' : R ⊆ R' := subset_union_left
  have hx₁R' : x₁ ∈ R' := by
    apply mem_union_right
    rw [List.mem_toFinset]
    have hmem : l[0]'(by omega) ∈ l := List.getElem_mem (by omega)
    rwa [hl0 (by omega)] at hmem
  have hcard_lt : R.card < R'.card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hRR', fun heq => hx₁R (heq ▸ hx₁R')⟩
  have hF'E : F' ⊆ E := by
    refine union_subset hFE ?_
    intro a ha
    rcases mem_image.mp ha with ⟨t, _, rfl⟩
    exact harc_E t
  have hJ'F' : J' ⊆ F' := by
    refine union_subset (hJF.trans subset_union_left) ?_
    intro a ha
    rcases mem_image.mp ha with ⟨t, _, rfl⟩
    exact mem_union_right _ (mem_image_of_mem arc (mem_univ t))
  have hp_in_R' : ∀ i (hi : i < p.length), p[i]'hi ∈ R' := by
    intro i hi
    cases i with
    | zero => exact hRR' huR
    | succ i =>
      apply mem_union_right
      rw [List.mem_toFinset]
      exact List.getElem_mem (by simp [p] at hi; omega)
  have hF'R' : ∀ a ∈ F', a.1 ∈ R' ∧ a.2 ∈ R' := by
    intro a ha
    rcases mem_union.mp ha with haF | haEar
    · have h1 := hFR a haF
      exact ⟨hRR' h1.1, hRR' h1.2⟩
    · rcases mem_image.mp haEar with ⟨t, _, rfl⟩
      rcases harc_endpoints t with heq | heq
      · rw [heq]; exact ⟨hp_in_R' t.val (by omega), hp_in_R' (t.val + 1) (by omega)⟩
      · rw [heq]; exact ⟨hp_in_R' (t.val + 1) (by omega), hp_in_R' t.val (by omega)⟩
  have horient_sub : orient F J ⊆ orient F' J' := by
    refine orient_subset_of_sdiff_subset subset_union_left ?_
    intro a ha
    rcases mem_sdiff.mp ha with ⟨haF, haJ⟩
    refine mem_sdiff.mpr ⟨mem_union_left _ haF, fun haJ' => ?_⟩
    rcases mem_union.mp haJ' with h1 | h2
    · exact haJ h1
    · rcases mem_image.mp h2 with ⟨t, _, rfl⟩
      exact harc_notF t haF
  have hp_step : ∀ i (hi : i + 1 < p.length),
      (p[i]'(by omega), p[i + 1]'hi) ∈ orient F' J' := by
    intro i hi
    let t : Fin (m + 1) := ⟨i, by omega⟩
    have hpt : p[t.val]'(by omega) = p[i]'(by omega) := rfl
    have hpt1 : p[t.val + 1]'(by omega) = p[i + 1]'hi := rfl
    rcases harc_endpoints t with heq | heq
    · rw [mem_orient]
      left
      rw [← hpt, ← hpt1, ← heq]
      apply mem_union_right
      exact mem_image_of_mem arc (mem_filter.mpr ⟨mem_univ t, heq⟩)
    · rw [mem_orient]
      right
      rw [← hpt, ← hpt1, ← heq]
      refine mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem arc (mem_univ t)), fun hmem => ?_⟩
      rcases mem_union.mp hmem with hJ_mem | hFwd_mem
      · exact harc_notF t (hJF hJ_mem)
      · rcases mem_image.mp hFwd_mem with ⟨s, hs, hse⟩
        have hst : s = t := harc_inj hse
        subst hst
        have hfwd := (mem_filter.mp hs).2
        have heq2 : (p[t.val]'(by omega), p[t.val + 1]'(by omega)) =
            (p[t.val + 1]'(by omega), p[t.val]'(by omega)) := hfwd.symm.trans heq
        have hloop_t := hloop (arc t) (harc_E t)
        rw [hfwd] at hloop_t
        exact hloop_t (Prod.mk.inj heq2).1
  have hstrong' : ∀ x ∈ R', ∀ y ∈ R', DReach (orient F' J') x y := by
    have hpath_reach := dreach_along_list p hp_step
    have hu_p0 : p[0]'(by omega) = u := rfl
    have hpm_in_R : p[m + 1]'(by omega) ∈ R := by
      have : p[m + 1]'(by omega) = l[m]'(by omega) := rfl
      rw [this]
      exact hllast (by omega)
    have hto_R : ∀ x ∈ R', ∃ r ∈ R, DReach (orient F' J') x r := by
      intro x hx
      rcases mem_union.mp hx with hxR | hxl
      · exact ⟨x, hxR, Relation.ReflTransGen.refl⟩
      · rw [List.mem_toFinset] at hxl
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxl
        refine ⟨p[m + 1]'(by omega), hpm_in_R, ?_⟩
        have hp_eq : p[idx + 1]'(by omega) = l[idx]'hidx := rfl
        rw [← hp_eq]
        have hr := hpath_reach (m - idx) (idx + 1) (by omega)
        have hp_end : p[idx + 1 + (m - idx)]'(by omega) = p[m + 1]'(by omega) := by
          congr 1; omega
        exact hp_end ▸ hr
    have hfrom_R : ∀ y ∈ R', ∃ r ∈ R, DReach (orient F' J') r y := by
      intro y hy
      rcases mem_union.mp hy with hyR | hyl
      · exact ⟨y, hyR, Relation.ReflTransGen.refl⟩
      · rw [List.mem_toFinset] at hyl
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hyl
        refine ⟨u, huR, ?_⟩
        have hp_eq : p[idx + 1]'(by omega) = l[idx]'hidx := rfl
        rw [← hu_p0, ← hp_eq]
        simpa using hpath_reach (idx + 1) 0 (by omega)
    intro x hx y hy
    obtain ⟨r₁, hr₁R, hxr₁⟩ := hto_R x hx
    obtain ⟨r₂, hr₂R, hr₂y⟩ := hfrom_R y hy
    exact hxr₁.trans ((dreach_mono horient_sub (hstrong r₁ hr₁R r₂ hr₂R)).trans hr₂y)
  exact ⟨R', F', J', hRR', hcard_lt, hF'E, hJ'F', hF'R', hstrong'⟩

private lemma robbins_multigraph {E : Finset (V × V)} [Nonempty V]
    (hloop : ∀ a ∈ E, a.1 ≠ a.2)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (ucut E S).card) :
    ∃ J : Finset (V × V), J ⊆ E ∧ ∀ u v : V, DReach (orient E J) u v := by
  have haux : ∀ d : ℕ, ∀ (R : Finset V) (F J : Finset (V × V)),
      Fintype.card V - R.card = d →
      R.Nonempty → F ⊆ E → J ⊆ F →
      (∀ a ∈ F, a.1 ∈ R ∧ a.2 ∈ R) →
      (∀ x ∈ R, ∀ y ∈ R, DReach (orient F J) x y) →
      ∃ J₀ : Finset (V × V), J₀ ⊆ E ∧ ∀ u v : V, DReach (orient E J₀) u v := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro R F J hd hRne hFE hJF hFR hstrong
      by_cases hRu : R = Finset.univ
      · refine ⟨J, hJF.trans hFE, fun u v => ?_⟩
        have hsub : orient F J ⊆ orient E J :=
          orient_subset_of_sdiff_subset subset_rfl (sdiff_subset_sdiff hFE subset_rfl)
        exact dreach_mono hsub (hstrong u (by rw [hRu]; exact mem_univ u) v
          (by rw [hRu]; exact mem_univ v))
      · obtain ⟨R', F', J', hRR', hlt, hF'E, hJ'F', hF'R', hstrong'⟩ :=
          ear_step hloop hcut hRne hRu hFE hJF hFR hstrong
        have hleV : R'.card ≤ Fintype.card V := card_le_univ R'
        have hd' : Fintype.card V - R'.card < d := by omega
        exact ih (Fintype.card V - R'.card) hd' R' F' J' rfl (hRne.mono hRR')
          hF'E hJ'F' hF'R' hstrong'
  let v₀ : V := Classical.arbitrary V
  exact haux (Fintype.card V - ({v₀} : Finset V).card) {v₀} ∅ ∅ rfl
    (singleton_nonempty v₀) (empty_subset E) (empty_subset ∅)
    (fun a ha => absurd ha (notMem_empty a))
    (fun x hx y hy => by
      rw [mem_singleton.mp hx, mem_singleton.mp hy]
      exact Relation.ReflTransGen.refl)

private lemma dijoins_of_strong_orient {E J : Finset (V × V)}
    (hJE : J ⊆ E) (hstrong : ∀ u v : V, DReach (orient E J) u v) :
    IsDijoin E J ∧ IsDijoin E (E \ J) ∧ Disjoint J (E \ J) := by
  refine ⟨⟨hJE, fun S hS => ?_⟩, ⟨sdiff_subset, fun S hS => ?_⟩, disjoint_sdiff⟩
  · rcases hS.1 with ⟨u, huS⟩
    have hexv : ∃ v : V, v ∉ S := by
      by_contra hall
      push Not at hall
      exact hS.2.1 (Finset.eq_univ_iff_forall.mpr hall)
    rcases hexv with ⟨v, hvS⟩
    obtain ⟨x, y, hxS, hyS, hxy⟩ := dreach_exit_cut (hstrong u v) huS hvS
    rcases mem_orient.mp hxy with hJxy | hEyx
    · exact ⟨(x, y), mem_inter.mpr ⟨hJxy, mem_filter.mpr ⟨hJE hJxy, hxS, hyS⟩⟩⟩
    · exact absurd hxS (hS.2.2 (y, x) (mem_sdiff.mp hEyx).1 hyS)
  · rcases hS.1 with ⟨u, huS⟩
    have hexv : ∃ v : V, v ∉ S := by
      by_contra hall
      push Not at hall
      exact hS.2.1 (Finset.eq_univ_iff_forall.mpr hall)
    rcases hexv with ⟨v, hvS⟩
    obtain ⟨x, y, hxS, hyS, hxy⟩ := dreach_enter_cut (hstrong v u) hvS huS
    rcases mem_orient.mp hxy with hJxy | hEyx
    · exact absurd hyS (hS.2.2 (x, y) (hJE hJxy) hxS)
    · exact ⟨(y, x), mem_inter.mpr ⟨hEyx, mem_filter.mpr ⟨(mem_sdiff.mp hEyx).1, hyS, hxS⟩⟩⟩

end Graph

end OMA_wp_woodall_s_conjecture_R1_H1

theorem OMA.solution : OMA.R_wp_woodall_s_conjecture_R1.H1 := by
  intro n hn E hloop _hS₀ hmin
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      2 ≤ (OMA_wp_woodall_s_conjecture_R1_H1.ucut E S).card :=
    fun S hne hnu => OMA_wp_woodall_s_conjecture_R1_H1.two_le_card_ucut hmin hne hnu
  obtain ⟨J, hJE, hstrong⟩ :=
    OMA_wp_woodall_s_conjecture_R1_H1.robbins_multigraph hloop hcut
  exact ⟨J, E \ J, OMA_wp_woodall_s_conjecture_R1_H1.dijoins_of_strong_orient hJE hstrong⟩
