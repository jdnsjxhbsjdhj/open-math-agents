import OMAStatements.S_extremal_square_free_four_letters

/-!
Reduction to two short-safe insertion choices in a scale-proportional prefix.
The two cases separate the distinct-letter and palindromic opening.
The elementary two-witness argument specializes the accepted left_end lemma by @nlhoahiep
(PR359333), with no additional axioms or native evaluation.
-/
namespace OMA.R_extremal_square_free_four_letters_R2
open OMA.S_extremal_square_free_four_letters (SquareFree)

def H1 : Prop := ∀ B : ℕ, 1 ≤ B → ∀ w : List (Fin 4), SquareFree w → w[0]? ≠ w[2]? →
      5*B-1 ≤ w.length →
      ∃ p q : ℕ × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧
        (∀ i l : ℕ, 1 ≤ l → l ≤ 2*B → i+2*l ≤ w.length+1 →
          ¬ ∀ t, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
            (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) ∧
        (∀ i l : ℕ, 1 ≤ l → l ≤ 2*B → i+2*l ≤ w.length+1 →
          ¬ ∀ t, t<l → (w.take q.1 ++ q.2 :: w.drop q.1)[i+t]? =
            (w.take q.1 ++ q.2 :: w.drop q.1)[i+l+t]?)

def H2 : Prop := ∀ B : ℕ, 1 ≤ B → ∀ w : List (Fin 4), SquareFree w → w[0]? = w[2]? →
      5*B-1 ≤ w.length →
      ∃ p q : ℕ × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧
        (∀ i l : ℕ, 1 ≤ l → l ≤ 2*B → i+2*l ≤ w.length+1 →
          ¬ ∀ t, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
            (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) ∧
        (∀ i l : ℕ, 1 ≤ l → l ≤ 2*B → i+2*l ≤ w.length+1 →
          ¬ ∀ t, t<l → (w.take q.1 ++ q.2 :: w.drop q.1)[i+t]? =
            (w.take q.1 ++ q.2 :: w.drop q.1)[i+l+t]?)

theorem ins_get {α : Type} (w : List α) (b : Nat) (c : α) (hb : b ≤ w.length) (j : Nat) :
    (w.take b ++ c :: w.drop b)[j]? =
      if j < b then w[j]? else if j = b then some c else w[j - 1]? := by
  have hl : (w.take b).length = b := by simp [hb]
  by_cases h1 : j < b
  · rw [List.getElem?_append_left (by omega), List.getElem?_take, if_pos h1, if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : j = b
    · subst j
      rw [List.getElem?_append_right (by omega), hl]
      simp
    · rw [if_neg h2, List.getElem?_append_right (by omega), hl]
      obtain ⟨k, rfl⟩ : ∃ k, j = b + k + 1 := ⟨j - b - 1, by omega⟩
      rw [show b + k + 1 - b = k + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
      congr 1

theorem append_fresh {α : Type} (w : List α) (h : (fun (w : List α) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w) (c : α)
    (hc : ∀ j, j < w.length → w[j]? ≠ some c) : (fun (w : List α) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) (w ++ [c]) := by
  intro i l hl hi hs
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hle : i+2*l ≤ w.length
  · apply h i l hl hle
    intro j hj hj'
    have he := hs j hj hj'
    rwa [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at he
  · have he := hs (w.length-l) (by omega) (by omega)
    rw [show w.length-l+l = w.length by omega,
      List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega)] at he
    have he' : w[w.length-l]? = some c := by simpa using he
    exact hc (w.length-l) (by omega) he'

theorem scaled_reduction (w : List (Fin 4)) (hn : 4 ≤ w.length)
    (hD : (fun (w : List (Fin 4)) => ∀ B (p q : Nat × Fin 4), p ≠ q → p.1 ≤ B → q.1 ≤ B → p.1 ≤ w.length → q.1 ≤ w.length → ∀ lp lq, 2*B+1 ≤ lp → 2*B+1 ≤ lq → (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p lp → (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w q lq → 4*(B+1)+2*B ≤ w.length+1) w) (hS : (fun (w : List (Fin 4)) => ∀ B : Nat, 1 ≤ B → 5*B-1 ≤ w.length → ∃ p q : Nat × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧ (∀ l : Nat, l ≤ 2*B → ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p l) ∧ (∀ l : Nat, l ≤ 2*B → ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w q l)) w) : (fun (w : List (Fin 4)) => ∃ p : Nat × Fin 4, p.1 ≤ w.length ∧ ∀ l : Nat, ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p l) w := by
  classical
  apply Classical.byContradiction
  intro he
  let B := (w.length+1)/5
  have hb : 1 ≤ B := by dsimp [B]; omega
  have hB : 5*B-1 ≤ w.length := by dsimp [B]; omega
  have hN : w.length+1 ≤ 5*B+4 := by dsimp [B]; omega
  obtain ⟨p,q,hpq,hp,hq,hsp,hsq⟩ := hS B hb hB
  have getW (r : Nat × Fin 4) (hr : r.1 ≤ B) : ∃ l, (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w r l := by
    apply Classical.byContradiction
    intro hnw
    exact he ⟨r,by omega,fun l hl => hnw ⟨l,hl⟩⟩
  obtain ⟨lp,hlp⟩ := getW p hp
  obtain ⟨lq,hlq⟩ := getW q hq
  have hpl : 2*B+1 ≤ lp := by apply Classical.byContradiction; intro hh; exact hsp lp (by omega) hlp
  have hql : 2*B+1 ≤ lq := by apply Classical.byContradiction; intro hh; exact hsq lq (by omega) hlq
  have h := hD B p q hpq hp hq (by omega) (by omega) lp lq hpl hql hlp hlq
  omega
theorem exI (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (b : Nat) (c : Fin 4) (hb : b ≤ w.length) (i l : Nat) (hl : b < l) (hi : i + 2 * l ≤ w.length + 1)
    (h : ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? = (w.take b ++ c :: w.drop b)[i + l + t]?) :
    i ≤ b ∧ (∀ j, i ≤ j → j < b → w[j]? = w[j + l - 1]?) ∧
      (∀ j, b ≤ j → j + 1 < i + l → w[j]? = w[j + l]?) ∧ some c = w[b + l - 1]? := by
  have h' : ∀ j, i ≤ j → j < i + l → (if j < b then w[j]? else if j = b then some c else w[j - 1]?) =
      (if j + l < b then w[j + l]? else if j + l = b then some c else w[j + l - 1]?) := by
    intro j h1 h2
    have := h (j - i) (by omega)
    rwa [ins_get w b c hb, ins_get w b c hb, show i + (j - i) = j by omega,
      show i + l + (j - i) = j + l by omega] at this
  rcases Nat.lt_or_ge b i with h1 | h1
  · refine absurd (fun j hj1 hj2 => ?_) (hsq (i - 1) l (by omega) (by omega))
    have := h' (j + 1) (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show j + 1 - 1 = j by omega, show j + 1 + l - 1 = j + l by omega] at this
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    have := h' j hj1 (by omega)
    rwa [if_pos hj2, if_neg (by omega), if_neg (by omega)] at this
  · intro j hj1 hj2
    have := h' (j + 1) (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show j + 1 - 1 = j by omega, show j + 1 + l - 1 = j + l by omega] at this
  · have := h' b h1 (by omega)
    rwa [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)] at this


theorem samePeriod (w : List (Fin 4)) (h : (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w)
    (B b b' i i' l : Nat) (hB : 2*B+1 ≤ l) (hb : b ≤ B) (hb' : b' ≤ B)
    (hi : i ≤ b) (hi' : i' ≤ b')
    (hn : i+2*l ≤ w.length+1) (hn' : i'+2*l ≤ w.length+1)
    (hR : ∀ j, b ≤ j → j+1 < i+l → w[j]? = w[j+l]?)
    (hL' : ∀ j, i' ≤ j → j<b' → w[j]? = w[j+l-1]?)
    (hR' : ∀ j, b' ≤ j → j+1 < i'+l → w[j]? = w[j+l]?) :
    ¬ b < b' := by
  intro hlt
  rcases Nat.lt_or_ge i' b' with h1 | h1
  · have e1 := hL' (b'-1) (by omega) (by omega)
    have e2 := hR (b'-1) (by omega) (by omega)
    refine h (b'-1+l-1) 1 (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have hj : j=b'-1+l-1 := by omega
    subst j
    rw [← e1,e2]
    congr 1
    omega
  · refine h (b'-1) l (by omega) (by omega) (fun j hj1 hj2 => ?_)
    rcases Nat.lt_or_ge j b' with h2 | h2
    · exact hR j (by omega) (by omega)
    · exact hR' j h2 (by omega)

theorem separated (w : List (Fin 4)) (h : (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w) (B b b' i i' l l' : Nat)
    (hB : 2*B+1 ≤ l) (hlt : l<l') (hb : b≤B) (hb' : b'≤B)
    (hi : i≤b) (hi' : i'≤b')
    (hn : i+2*l≤w.length+1) (hn' : i'+2*l'≤w.length+1)
    (hR : ∀ j, b≤j → j + 1 < i + l → w[j]? = w[j+l]?)
    (hR' : ∀ j, b'≤j → j + 1 < i' + l' → w[j]? = w[j+l']?) :
    2*l ≤ l'+B := by
  apply Classical.byContradiction
  intro hbad
  refine h (B+l) (l'-l) (by omega) (by omega) (fun j hj1 hj2 => ?_)
  have e1 := hR (j-l) (by omega) (by omega)
  have e2 := hR' (j-l) (by omega) (by omega)
  rw [show j-l+l=j by omega] at e1
  rw [show j-l+l'=j+(l'-l) by omega] at e2
  rw [← e1,e2]

theorem doublingTwo_proved (w : List (Fin 4)) (h : (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w) : (fun (w : List (Fin 4)) => ∀ B (p q : Nat × Fin 4), p ≠ q → p.1 ≤ B → q.1 ≤ B → p.1 ≤ w.length → q.1 ≤ w.length → ∀ lp lq, 2*B+1 ≤ lp → 2*B+1 ≤ lq → (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p lp → (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w q lq → 4*(B+1)+2*B ≤ w.length+1) w := by
  intro B p q hpq hp hq hpw hqw lp lq hlp hlq hwp hwq
  obtain ⟨i,_,hni,he⟩ := hwp
  obtain ⟨i',_,hni',he'⟩ := hwq
  obtain ⟨hI,hL,hR,hc⟩ := exI w h p.1 p.2 hpw i lp (by omega) hni he
  obtain ⟨hI',hL',hR',hc'⟩ := exI w h q.1 q.2 hqw i' lq (by omega) hni' he'
  have hneq : lp ≠ lq := by
    intro eq
    subst lq
    have h1 := samePeriod w h B p.1 q.1 i i' lp hlp hp hq hI hI' hni hni' hR hL' hR'
    have h2 := samePeriod w h B q.1 p.1 i' i lp hlq hq hp hI' hI hni' hni hR' hL hR
    have hg : p.1=q.1 := by omega
    have hc2 : p.2=q.2 := by
      rw [hg,←hc'] at hc
      exact Option.some.inj hc
    exact hpq (Prod.ext hg hc2)
  rcases Nat.lt_or_ge lp lq with hlt | hge
  · have hsep := separated w h B p.1 q.1 i i' lp lq hlp hlt hp hq hI hI' hni hni' hR hR'
    omega
  · have hlt' : lq<lp := by omega
    have hsep := separated w h B q.1 p.1 i' i lq lp hlq hlt' hq hp hI' hI hni' hni hR' hR
    omega

theorem scaled_complete (w : List (Fin 4)) (h : (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w) (hn : 4 ≤ w.length) (hS : (fun (w : List (Fin 4)) => ∀ B : Nat, 1 ≤ B → 5*B-1 ≤ w.length → ∃ p q : Nat × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧ (∀ l : Nat, l ≤ 2*B → ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p l) ∧ (∀ l : Nat, l ≤ 2*B → ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w q l)) w) : (fun (w : List (Fin 4)) => ∃ p : Nat × Fin 4, p.1 ≤ w.length ∧ ∀ l : Nat, ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p l) w :=
  scaled_reduction w hn (doublingTwo_proved w h) hS

theorem fresh4 : ∀ a b c : Fin 4, ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by decide +kernel

theorem short_ext (w : List (Fin 4)) (h : (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w) (hn : w.length < 4) : (fun (w : List (Fin 4)) => ∃ p : Nat × Fin 4, p.1 ≤ w.length ∧ ∀ l : Nat, ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p l) w := by
  have hf : ∃ d : Fin 4, ∀ j, j < w.length → w[j]? ≠ some d := by
    cases w with
    | nil => exact ⟨0,by simp⟩
    | cons a t =>
      cases t with
      | nil =>
        obtain ⟨d,hd,_,_⟩ := fresh4 a a a
        refine ⟨d,fun j hj => ?_⟩
        have : j=0 := by simp at hj; omega
        subst j
        simpa using Ne.symm hd
      | cons b t =>
        cases t with
        | nil =>
          obtain ⟨d,ha,hb,_⟩ := fresh4 a b b
          refine ⟨d,fun j hj => ?_⟩
          have : j=0 ∨ j=1 := by simp at hj; omega
          rcases this with rfl|rfl
          · simpa using Ne.symm ha
          · simpa using Ne.symm hb
        | cons c t =>
          cases t with
          | nil =>
            obtain ⟨d,ha,hb,hc⟩ := fresh4 a b c
            refine ⟨d,fun j hj => ?_⟩
            have : j=0 ∨ j=1 ∨ j=2 := by simp at hj; omega
            rcases this with rfl|rfl|rfl
            · simpa using Ne.symm ha
            · simpa using Ne.symm hb
            · simpa using Ne.symm hc
          | cons e t =>
            simp at hn; omega
  obtain ⟨d,hd⟩ := hf
  have he := append_fresh w h d hd
  refine ⟨(w.length,d),Nat.le_refl _,fun l hl => ?_⟩
  obtain ⟨i,h1,h2,h3⟩ := hl
  simp at h3
  apply he i l h1 (by simp; omega)
  intro j hj hj'
  have hh := h3 (j-i) (by omega)
  simpa only [show i+(j-i)=j by omega, show i+l+(j-i)=j+l by omega] using hh

theorem scaled_complete_all (H : ∀ w : List (Fin 4), (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w → (fun (w : List (Fin 4)) => ∀ B : Nat, 1 ≤ B → 5*B-1 ≤ w.length → ∃ p q : Nat × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧ (∀ l : Nat, l ≤ 2*B → ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p l) ∧ (∀ l : Nat, l ≤ 2*B → ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w q l)) w) :
    ∀ w : List (Fin 4), (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w → (fun (w : List (Fin 4)) => ∃ p : Nat × Fin 4, p.1 ≤ w.length ∧ ∀ l : Nat, ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p l) w := by
  intro w h
  by_cases hn : 4 ≤ w.length
  · exact scaled_complete w h hn (H w h)
  · exact short_ext w h (by omega)

theorem scaled_insertion (H : ∀ w : List (Fin 4), (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w → (fun (w : List (Fin 4)) => ∀ B : Nat, 1 ≤ B → 5*B-1 ≤ w.length → ∃ p q : Nat × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧ (∀ l : Nat, l ≤ 2*B → ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p l) ∧ (∀ l : Nat, l ≤ 2*B → ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w q l)) w) :
    ∀ w : List (Fin 4), (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w →
      ∃ u v : List (Fin 4), ∃ a : Fin 4, w = u ++ v ∧ (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) (u ++ a :: v) := by
  intro w hw
  obtain ⟨p,hp,he⟩ := scaled_complete_all H w hw
  refine ⟨w.take p.1,w.drop p.1,p.2,(List.take_append_drop _ _).symm,?_⟩
  intro i l hl hi hs
  have hlen : (w.take p.1 ++ p.2 :: w.drop p.1).length = w.length+1 := by
    simp [hp]; omega
  rw [hlen] at hi
  apply he l
  refine ⟨i,hl,hi,fun t ht => ?_⟩
  have hh := hs (i+t) (by omega) (by omega)
  simpa only [show i+t+l=i+l+t by omega] using hh
lemma sq_iff {α : Type} (v : List α) (i l : ℕ) :
    (v.drop i).take l = (v.drop (i + l)).take l ↔ ∀ t, t < l → v[i + t]? = v[i + l + t]? := by
  constructor
  · intro h t ht
    have := congrArg (fun x : List α => x[t]?) h
    simpa [List.getElem?_take, List.getElem?_drop, ht] using this
  · intro h
    apply List.ext_getElem?
    intro t
    by_cases ht : t < l
    · simpa [List.getElem?_take, List.getElem?_drop, ht] using h t ht
    · simp [ht]
theorem sf_iff (w : List (Fin 4)) : SquareFree w ↔ (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w := by
  constructor
  · intro h i l hl hi hs
    refine h i (Finset.mem_range.2 (by omega)) l (Finset.mem_Icc.2 ⟨hl, by omega⟩) hi ((sq_iff w i l).2 ?_)
    intro t ht
    have he := hs (i+t) (by omega) (by omega)
    simpa only [show i+t+l=i+l+t by omega] using he
  · intro h i hi l hl hil he
    have hs := (sq_iff w i l).1 he
    refine h i l (Finset.mem_Icc.1 hl).1 hil ?_
    intro j hj hj'
    have ht := hs (j-i) (by omega)
    simpa only [show i+(j-i)=j by omega,show i+l+(j-i)=j+l by omega] using ht
/-- Reduction to two short-safe insertion choices in a proportional prefix. -/
theorem completeIfScaled
    (H : ∀ B : ℕ, 1 ≤ B → ∀ w : List (Fin 4), SquareFree w →
      5*B-1 ≤ w.length →
      ∃ p q : ℕ × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧
        (∀ i l : ℕ, 1 ≤ l → l ≤ 2*B → i+2*l ≤ w.length+1 →
          ¬ ∀ t, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
            (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) ∧
        (∀ i l : ℕ, 1 ≤ l → l ≤ 2*B → i+2*l ≤ w.length+1 →
          ¬ ∀ t, t<l → (w.take q.1 ++ q.2 :: w.drop q.1)[i+t]? =
            (w.take q.1 ++ q.2 :: w.drop q.1)[i+l+t]?)) :
    ∀ w : List (Fin 4), SquareFree w →
      ∃ u v : List (Fin 4), ∃ a : Fin 4, w = u ++ v ∧ SquareFree (u ++ a :: v) := by
  have H' : ∀ w : List (Fin 4), (fun (w : List (Fin 4)) => ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?) w → (fun (w : List (Fin 4)) => ∀ B : Nat, 1 ≤ B → 5*B-1 ≤ w.length → ∃ p q : Nat × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧ (∀ l : Nat, l ≤ 2*B → ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w p l) ∧ (∀ l : Nat, l ≤ 2*B → ¬ (fun (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) => ∃ i : Nat, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t : Nat, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) w q l)) w := by
    intro w hw B hB hn
    obtain ⟨p,q,hpq,hp,hq,hs,ht⟩ := H B hB w ((sf_iff w).2 hw) hn
    refine ⟨p,q,hpq,hp,hq,?_,?_⟩
    · intro l hl ⟨i,hl1,hi,he⟩
      exact hs i l hl1 hl hi he
    · intro l hl ⟨i,hl1,hi,he⟩
      exact ht i l hl1 hl hi he
  intro w hw
  obtain ⟨u,v,a,h,he⟩ := scaled_insertion H' w ((sf_iff w).1 hw)
  exact ⟨u,v,a,h,(sf_iff _).2 he⟩

theorem main : H1 → H2 → type_of% @OMA.S_extremal_square_free_four_letters.main := by
  intro h1 h2
  apply completeIfScaled
  intro B hb w hw hn
  by_cases h : w[0]? = w[2]?
  · exact h2 B hb w hw h hn
  · exact h1 B hb w hw h hn
end OMA.R_extremal_square_free_four_letters_R2
