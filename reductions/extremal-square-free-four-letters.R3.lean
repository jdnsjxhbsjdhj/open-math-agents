import OMAStatements.S_extremal_square_free_four_letters

/-!
# Reduction to two boundary conditions for oriented insertion obstructions

In a square-free word, a non-adjacent obstruction with the new letter
in the first copy of a square is exactly A | B A c B, with B nonempty.
Fix a right boundary b. Count c once at gap g if the marked pattern
occurs with the matching c at index at most b. The two questions concern
only the capacity of an interval immediately after g.

H1 asks whether a completely filled interval prevents any preceding charge.
H2 asks whether two preceding charges with one slot left over force the
short pattern x y x at the preceding gap. These are local questions about
one orientation and do not involve testing arbitrary insertions.
For m = b−a it suffices to check a ≤ m and word length at most b+m+1,
hence words of length at most 3m+1. The proof of this trimming is included.

The proof below uses no assumption about the number of short obstructions.
It shows the two conditions force a sharp interval bound by right-to-left
induction. It then applies this estimate to the word and its reversal.

Source: https://arxiv.org/abs/1910.06226 (original question).
Credit: @Cameron-Lyons, project note 3122097, for interval packing of
positive occurrences. See also @SirMacke, note 3139412, for the count
sufficient per orientation. The pointwise square test is credited below.
The two boundary conditions and their reduction are by @djinyus.
-/
namespace OMA.R_extremal_square_free_four_letters_R3
open OMA.S_extremal_square_free_four_letters (SquareFree)
open Classical

def H1 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → ∀ a b : ℕ, 1 ≤ a → a+1 < b → b+2 ≤ w.length →
    a ≤ b-a → w.length ≤ b+(b-a)+1 →
    let C : ℕ → ℕ := fun g =>
      ((Finset.univ : Finset (Fin 4)).filter (fun c =>
        ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
          (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    (∑ i ∈ Finset.Ico (a+1) b, C i) + a + 1 = b → C a = 0

def H2 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → ∀ a b : ℕ, 1 ≤ a → a+1 < b → b+2 ≤ w.length →
    a ≤ b-a → w.length ≤ b+(b-a)+1 →
    let C : ℕ → ℕ := fun g =>
      ((Finset.univ : Finset (Fin 4)).filter (fun c =>
        ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
          (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    (∑ i ∈ Finset.Ico (a+1) b, C i) + a + 2 = b → C a = 2 → w[a]? = w[a+2]?

variable {α : Type} {w u v s t : List α} {c : α}

theorem square_iff : ¬ SquareFree w ↔
    ∃ p a q : List α, a ≠ [] ∧ w = p ++ a ++ a ++ q := by
  constructor
  · intro hn
    by_contra nh
    apply hn
    intro i hi l hl h eq
    rw [Finset.mem_Icc] at hl
    have len : ((w.drop i).take l).length = l := by
      simp only [List.length_take, List.length_drop]
      omega
    refine nh ⟨w.take i, (w.drop i).take l, (w.drop (i+l)).drop l, ?_, ?_⟩
    · intro he
      rw [he, List.length_nil] at len
      omega
    · rw [List.append_assoc, List.append_assoc]
      have h' : (w.drop i).take l ++ (w.drop (i+l)).drop l = w.drop (i+l) := by
        rw [eq, List.take_append_drop]
      rw [h', ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · rintro ⟨p, a, q, ha, rfl⟩ h
    have pos : 0 < a.length := List.length_pos_iff.mpr ha
    have k := h p.length (by simp) a.length (by simp; omega)
      (by simp; omega)
    rw [List.append_assoc, List.append_assoc, List.drop_append_length,
      ← List.drop_drop, List.drop_append_length, List.drop_append_length,
      List.take_append_length, List.take_append_length] at k
    exact k rfl

-- Source: the getElem? proof of sq_iff in extremal-square-free-four-letters.R1
-- Credit: @nlhoahiep (pointwise square criterion)
theorem no_equal_shift (hw : SquareFree w) (i p : ℕ) (hp : 0 < p)
    (hi : i + 2*p ≤ w.length) (h : ∀ t < p, w[i+t]? = w[i+p+t]?) : False := by
  apply hw i (by simp; omega) p (by simp; omega) hi
  apply List.ext_getElem?
  intro t
  by_cases ht : t < p
  · simpa [List.getElem?_take, List.getElem?_drop, ht] using h t ht
  · simp [ht]

theorem common_block {α : Type} {s t u v X w : List α} {i j : ℕ}
    (h : w = s ++ X ++ t) (h' : w = u ++ X ++ v)
    (l : s.length ≤ i) (r : i < s.length + X.length)
    (off : j+s.length = i+u.length) : w[i]? = w[j]? := by
  have get (a b : List α) (m : ℕ) (g : w = a ++ X ++ b) (h1 : a.length ≤ m)
      (h2 : m < a.length + X.length) : w[m]? = X[m-a.length]? := by
    rw [g,List.getElem?_append_left (by simpa using h2),List.getElem?_append_right h1]
  rw [get s t i h l r,get u v j h' (by omega) (by omega)]
  rw [show i-s.length = j-u.length by omega]

/-- Removing surrounding letters preserves freeness. -/
theorem factor_free (hw : SquareFree (u ++ w ++ v)) : SquareFree w := by
  by_contra hn
  obtain ⟨p,A,q,hA,e⟩ := square_iff.mp hn
  exact square_iff.mpr ⟨u++p,A,q++v,hA,by simp [e,List.append_assoc]⟩ hw

theorem trim_block {s t X : List α} (e : u ++ w ++ v = s ++ X ++ t)
    (hu : u.length ≤ s.length) (hv : v.length ≤ t.length) :
    ∃ r h, w = r ++ X ++ h ∧ r.length + u.length = s.length := by
  have E := congrArg (List.drop u.length) e
  rw [List.append_assoc,List.drop_append_length,List.append_assoc s X t,
    List.drop_append_of_le_length hu,← List.append_assoc] at E
  let r := s.drop u.length
  have hr : r.length + u.length = s.length := by simp [r,Nat.sub_add_cancel hu]
  change w ++ v = r ++ X ++ t at E
  have he := congrArg List.length E
  simp only [List.length_append] at he
  refine ⟨r,t.take (w.length-(r++X).length),?_,hr⟩
  have le : (r++X).length ≤ w.length := by simp only [List.length_append]; omega
  have id' : (r++X) ++ t = (r++X) ++ t.take (w.length-(r++X).length) ++
      t.drop (w.length-(r++X).length) := by
    rw [List.append_assoc (r++X) (t.take _) (t.drop _),List.take_append_drop]
  have len : ((r++X) ++ t.take (w.length-(r++X).length)).length = w.length := by
    simp only [List.length_append,List.length_take] at *
    omega
  rw [id'] at E
  exact List.append_inj_left E len.symm

/-- All the factors used by a gap lie between g−(b−g) and b+(b−g)+1.
The initial context and the final context may be shorter at the ends. -/
theorem trim_degree (u x v w : List (Fin 4)) (e : w = u ++ x ++ v)
    (i j : ℕ) (hl : u.length = 0 ∨ j ≤ 2*i)
    (hr : v.length = 0 ∨ j+(j-i)+1 ≤ x.length) :
    ((Finset.univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ i + u.length = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ j + u.length ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card =
    ((Finset.univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ j ∧ x = s ++ A ++ B ++ A ++ c :: B ++ t)).card := by
  apply congrArg Finset.card
  ext c
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨s,A,B,t,hB,hg,hp,he⟩
    have hu := List.length_pos_iff.mpr hB
    have E : u ++ x ++ v = s ++ (A ++ B ++ A ++ c :: B) ++ t := by
      rw [← e,he]; simp [List.append_assoc]
    have hn := congrArg List.length E
    simp only [List.length_append,List.length_cons] at hn hg hp
    obtain ⟨r,h,hx,hr'⟩ := trim_block E (by omega) (by omega)
    exact ⟨r,A,B,h,hB,by simp only [List.length_append]; omega,
      by simp only [List.length_append]; omega,by simpa only [List.append_assoc] using hx⟩
  · rintro ⟨s,A,B,t,hB,hg,hp,he⟩
    refine ⟨u++s,A,B,t++v,hB,?_,?_,?_⟩
    · simp only [List.length_append] at hg ⊢
      omega
    · simp only [List.length_append] at hp ⊢
      omega
    · simp [e,he,List.append_assoc]

/-- Enlarge the two local boundary statements to arbitrary surrounding words. -/
theorem boundary (h₁ : H1) (h₂ : H2) {w : List (Fin 4)} (hw : SquareFree w)
    (a b : ℕ) (ha : 1 ≤ a) (hlt : a+1 < b) (hb : b+2 ≤ w.length) :
    let C : ℕ → ℕ := fun g => ((Finset.univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    ((∑ i ∈ Finset.Ico (a+1) b, C i) + a + 1 = b → C a = 0) ∧
    ((∑ i ∈ Finset.Ico (a+1) b, C i) + a + 2 = b → C a = 2 → w[a]? = w[a+2]?) := by
  let m := b-a
  let u := w.take (a-m)
  let A := a-u.length
  let B := b-u.length
  let x := (w.drop u.length).take (B+m+1)
  let v := (w.drop u.length).drop (B+m+1)
  have hl : u.length = a-m := by
    simp only [u,List.length_take]
    omega
  have hn : x.length = min (B+m+1) (w.length-u.length) := by
    simp only [x,List.length_take,List.length_drop]
  have hv : v.length = w.length-u.length-(B+m+1) := by
    simp only [v,List.length_drop]
  have e : w = u ++ x ++ v := by
    unfold x v
    rw [List.append_assoc,List.take_append_drop,hl]
    exact (List.take_append_drop _ _).symm
  have hs : SquareFree x := factor_free (u:=u) (v:=v) (by rwa [← e])
  have hsizes : A+u.length = a ∧ B+u.length = b ∧ A+1 < B ∧
      1 ≤ A ∧ A ≤ B-A ∧ B+2 ≤ x.length ∧ x.length ≤ B+(B-A)+1 ∧
      (u.length = 0 ∨ B ≤ 2*A) ∧ (v.length = 0 ∨ B+(B-A)+1 ≤ x.length) := by
    dsimp only [A,B,m] at hn hl hv ⊢
    omega
  obtain ⟨ea,eb,ha',ha0,ha1,hb0,hb1,hu',hv'⟩ := hsizes
  let C : ℕ → ℕ := fun g => ((Finset.univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
  let F : ℕ → ℕ := fun g => ((Finset.univ : Finset (Fin 4)).filter (fun c =>
      ∃ s X Y t : List (Fin 4), Y ≠ [] ∧ g = (s ++ X).length ∧
        (s ++ X ++ Y ++ X).length ≤ B ∧ x = s ++ X ++ Y ++ X ++ c :: Y ++ t)).card
  have ht (i : ℕ) (hi : A ≤ i) : C (i+u.length) = F i := by
    have H := trim_degree u x v w e i B (by omega) (by omega)
    rw [eb] at H
    exact H
  have s : ∑ i ∈ Finset.Ico (a+1) b, C i = ∑ i ∈ Finset.Ico (A+1) B, F i := by
    rw [show a+1 = A+1+u.length by omega,← eb,← Finset.sum_Ico_add']
    exact Finset.sum_congr rfl (fun i hi => ht i (by have := Finset.mem_Ico.mp hi; omega))
  have hg : C a = F A := by simpa only [ea] using ht A le_rfl
  have hx (i : ℕ) (h : i < x.length) : w[i+u.length]? = x[i]? := by
    rw [e,List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_right (by omega),Nat.add_sub_cancel]
  change ((∑ i ∈ Finset.Ico (a+1) b, C i) + a + 1 = b → C a = 0) ∧
    ((∑ i ∈ Finset.Ico (a+1) b, C i) + a + 2 = b → C a = 2 → w[a]? = w[a+2]?)
  rw [hg,s]
  constructor
  · intro h
    apply h₁ x hs A B ha0 ha' hb0 ha1 hb1
    change (∑ i ∈ Finset.Ico (A+1) B, F i) + A + 1 = B
    omega
  · intro h h2
    have h' : (∑ i ∈ Finset.Ico (A+1) B, F i) + A + 2 = B := by omega
    have g := h₂ x hs A B ha0 ha' hb0 ha1 hb1 h' h2
    rw [show a+2 = A+2+u.length by omega,← ea,hx _ (by omega),hx _ (by omega)]
    exact g

theorem adjacent_diff (hw : SquareFree w) (i : ℕ) (hi : i+2 ≤ w.length) :
    w[i]? ≠ w[i+1]? := by
  intro h
  apply no_equal_shift hw i 1 (by decide) hi
  intro j hj
  obtain rfl : j = 0 := by omega
  exact h

theorem neighbors {w : List (Fin 4)} (hw : SquareFree w) (g b : ℕ) (hg : 1 ≤ g)
    (c : Fin 4) (h : ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t) :
    w[g-1]? ≠ some c ∧ w[g]? ≠ some c := by
  obtain ⟨s,A,B,t,hb,eg,_,e⟩ := h
  let p := (s ++ A ++ B ++ A).length
  have hp : w[p]? = some c := by
    rw [e,List.append_assoc _ (c::B) t,List.getElem?_append_right (le_refl p)]
    change ((c :: B) ++ t)[p-p]? = some c
    simp
  have hB := List.length_pos_iff.mpr hb
  have hd : p = g+B.length+A.length := by simp only [p,List.length_append,eg]
  have hn : p+1+B.length ≤ w.length := by
    rw [e]
    simp only [p,List.length_append,List.length_cons]
    omega
  have hR (i : ℕ) (hi : i < B.length) : w[g+i]? = w[p+1+i]? := by
    apply common_block (s:=s++A) (u:=s++A++B++A++[c]) (X:=B)
      (t:=A ++ c::B ++ t) (v:=t)
    all_goals first | (simp [e,List.append_assoc]; done) | (simp [p,eg] <;> omega)
  constructor
  · intro hprev
    by_cases hA : 0 < A.length
    · have hL : w[g-1]? = w[p-1]? := by
        apply common_block (s:=s) (u:=s++A++B) (X:=A)
          (t:=B ++ A ++ c::B ++ t) (v:=c::B ++ t)
        all_goals first | (simp [e,List.append_assoc]; done) |
          (simp only [p,eg,List.length_append]; omega)
      apply adjacent_diff hw (p-1) (by omega)
      rw [show p-1+1 = p by omega,←hL,hprev,hp]
    · apply no_equal_shift hw (g-1) (B.length+1) (by omega) (by omega)
      intro i hi
      cases i with
      | zero =>
        rw [show g-1+(B.length+1)+0 = p by omega]
        exact hprev.trans hp.symm
      | succ i =>
        rw [show g-1+(B.length+1)+(i+1) = p+1+i by omega,show g-1+(i+1) = g+i by omega]
        exact hR _ (by omega)
  · intro hr
    apply adjacent_diff hw p (by omega)
    rw [hp,← hr]
    exact hR 0 hB

theorem capacity {w : List (Fin 4)} (hw : SquareFree w) (g b : ℕ)
    (hg : 1 ≤ g) (ht : g < b) (hb : b+2 ≤ w.length) :
    ((Finset.univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card ≤ 2 := by
  let L := w[g-1]'(by omega)
  let R := w[g]'(by omega)
  have hl : w[g-1]? = some L := List.getElem?_eq_getElem (by omega)
  have hr : w[g]? = some R := List.getElem?_eq_getElem (by omega)
  have ne : R ≠ L := by
    intro he
    apply adjacent_diff hw (g-1) (by omega)
    rw [show g-1+1 = g by omega,hl,hr,he]
  refine le_trans (Finset.card_le_card (t:=(Finset.univ.erase L).erase R) ?_) ?_
  · intro c hc
    obtain ⟨h1,h2⟩ := neighbors hw g b hg c (Finset.mem_filter.mp hc).2
    exact Finset.mem_erase.mpr ⟨fun h => h2 (h.symm ▸ hr),
      Finset.mem_erase.mpr ⟨fun h => h1 (h.symm ▸ hl),Finset.mem_univ _⟩⟩
  · rw [Finset.card_erase_of_mem (by simp [ne]),Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

theorem final_slot (w : List (Fin 4)) (g b : ℕ) (h : b=g+1) :
    let C := ((Finset.univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    C ≤ 1 ∧ (C = 1 → w[g]? = w[g+2]?) := by
  let S := (Finset.univ : Finset (Fin 4)).filter (fun c =>
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)
  have one (c : Fin 4) (hc : c ∈ S) : w[g+1]? = some c ∧ w[g]? = w[g+2]? := by
    obtain ⟨s,A,B,t,hb,eg,hp,e⟩ := (Finset.mem_filter.mp hc).2
    have hB := List.length_pos_iff.mpr hb
    simp only [List.length_append] at eg hp
    have eA : A = [] := List.length_eq_zero_iff.mp (by omega)
    have lB : B.length = 1 := by omega
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp lB
    subst A
    have eg' : g = s.length := by simpa using eg
    rw [e,eg']
    simp
  change S.card ≤ 1 ∧ (S.card = 1 → w[g]? = w[g+2]?)
  constructor
  · apply Finset.card_le_one.mpr
    intro c hc d hd
    exact Option.some.inj ((one c hc).1.symm.trans (one d hd).1)
  · intro hs
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact (one c hc).2

/-- The arithmetic induction only sees the number of available charges.
In the equality case it recovers a two-step repetition at the left endpoint. -/
theorem fill (w : List (Fin 4)) (b : ℕ) (C : ℕ → ℕ)
    (cap : ∀ a, 1 ≤ a → a < b → C a ≤ 2)
    (base : ∀ a, b = a+1 → C a ≤ 1 ∧ (C a = 1 → w[a]? = w[a+2]?))
    (barrier : ∀ a, 1 ≤ a → a+1 < b →
      (∑ i ∈ Finset.Ico (a+1) b, C i) + a + 1 = b → C a = 0)
    (pair : ∀ a, 1 ≤ a → a+1 < b →
      (∑ i ∈ Finset.Ico (a+1) b, C i) + a + 2 = b → C a = 2 → w[a]? = w[a+2]?)
    (a : ℕ) (ha : 1 ≤ a) (lt : a < b) :
    (∑ i ∈ Finset.Ico a b, C i) + a ≤ b ∧
    ((∑ i ∈ Finset.Ico a b, C i) + a = b → w[a]? = w[a+2]?) := by
  rw [Finset.sum_eq_sum_Ico_succ_bot lt]
  by_cases h : a+1 < b
  · obtain ⟨h0,h1⟩ := fill w b C cap base barrier pair (a+1) (by omega) h
    have h2 := cap a ha lt
    by_cases h3 : (∑ i ∈ Finset.Ico (a+1) b, C i) + a + 1 = b
    · have h4 := barrier a ha h h3
      constructor
      · omega
      · intro hh; omega
    · constructor
      · omega
      · intro hh
        exact pair a ha h (by omega) (by omega)
  · have ee : b = a+1 := by omega
    obtain ⟨hh,h'⟩ := base a ee
    rw [ee]
    simp only [Finset.Ico_self,Finset.sum_empty,add_zero]
    exact ⟨by omega,fun he => h' (by omega)⟩
termination_by b-a

theorem sharp (h₁ : H1) (h₂ : H2) {w : List (Fin 4)} (hw : SquareFree w)
    (a b : ℕ) (ha : 1 ≤ a) (hlt : a < b) (hb : b+2 ≤ w.length) :
    let C : ℕ → ℕ := fun g => ((Finset.univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    (∑ i ∈ Finset.Ico a b, C i) + a ≤ b ∧
    ((∑ i ∈ Finset.Ico a b, C i) + a = b → w[a]? = w[a+2]?) :=
  fill w b _ (fun g hg h => capacity hw g b hg h hb)
    (fun g => final_slot w g b) (fun g hg h => (boundary h₁ h₂ hw g b hg h hb).1)
      (fun g hg h => (boundary h₁ h₂ hw g b hg h hb).2) a ha hlt

theorem reverse_sf (hw : SquareFree w) : SquareFree w.reverse := by
  by_contra hn
  obtain ⟨p,a,q,ha,h⟩ := square_iff.mp hn
  apply square_iff.mpr _ hw
  refine ⟨q.reverse, a.reverse, p.reverse, by simpa, ?_⟩
  simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse h

theorem locate (h : u ++ c :: v = s ++ t) :
    (∃ a, s = u ++ c :: a ∧ v = a ++ t) ∨ ∃ a, u = s ++ a ∧ t = a ++ c :: v := by
  rcases List.append_eq_append_iff.mp h with ⟨a,hs,hv⟩ | ⟨a,hu,ht⟩
  · cases a with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hs hv
      exact Or.inr ⟨[], by simp [hs], by simp [hv]⟩
    | cons b a =>
      simp only [List.cons_append, List.cons.injEq] at hv
      exact Or.inl ⟨a, by rw [hs, hv.1], hv.2⟩
  · exact Or.inr ⟨a,hu,ht⟩

theorem blocked_cases (hw : SquareFree (u ++ v)) (hn : ¬ SquareFree (u ++ c :: v)) :
    (∃ s A B t : List α, u = s ++ A ∧ v = B ++ A ++ c :: B ++ t) ∨
    (∃ s A B t : List α, v.reverse = s ++ A ∧ u.reverse = B ++ A ++ c :: B ++ t) := by
  obtain ⟨p,a,q,ha,h⟩ := square_iff.mp hn
  simp only [List.append_assoc] at h
  rcases locate h with ⟨r,_,hv⟩ | ⟨r,hu,hr⟩
  · exact (square_iff.mpr ⟨u ++ r,a,q,ha,by simp [hv,List.append_assoc]⟩ hw).elim
  rcases locate hr.symm with ⟨B,hA,hv⟩ | ⟨A,hA,hv⟩
  · exact Or.inl ⟨p,r,B,q,hu,by simp [hv,hA,List.append_assoc]⟩
  rcases locate hv.symm with ⟨B,ha',hb⟩ | ⟨t,ht,_⟩
  · have u' : u = p ++ A ++ c :: B ++ A := by simp [hu,hA,ha',List.append_assoc]
    exact Or.inr ⟨q.reverse,B.reverse,A.reverse,p.reverse,by simp [hb],
      by simp [u',List.append_assoc]⟩
  · exact (square_iff.mpr ⟨p,a,t ++ v,ha,by simp [hu,hA,ht,List.append_assoc]⟩ hw).elim

/-- When B is empty an oriented obstruction can only be the immediate neighbour. -/
theorem right_normal (hw : SquareFree (u ++ v))
    (h : ∃ s A B t : List α, u = s ++ A ∧ v = B ++ A ++ c :: B ++ t) :
    (∃ t, v = c :: t) ∨
    ∃ s A B t : List α, B ≠ [] ∧ u = s ++ A ∧ v = B ++ A ++ c :: B ++ t := by
  obtain ⟨s,A,B,t,rfl,rfl⟩ := h
  by_cases hb : B = []
  · subst B
    by_cases ha : A = []
    · exact Or.inl ⟨t, by simp [ha]⟩
    exact (square_iff.mpr ⟨s,A,c :: t,ha,by simp [List.append_assoc]⟩ hw).elim
  · exact Or.inr ⟨s,A,B,t,hb,rfl,rfl⟩

/-- Cover all insertions making a square in the first orientation.
Adjacent letters cost at most n. The interior intervals cost at most n−3
when n ≥ 3. At the initial gap even the trivial bound of four suffices. -/
theorem right_cover (h₁ : H1) (h₂ : H2) (w : List (Fin 4)) (hw : SquareFree w) :
    ∃ T : Finset (ℕ × Fin 4), T.card ≤ 2*w.length+1 ∧
      ∀ (u v : List (Fin 4)) (c : Fin 4), w = u ++ v →
      (∃ s A B t, u = s ++ A ∧ v = B ++ A ++ c :: B ++ t) → (u.length,c) ∈ T := by
  let b := w.length-2
  let S : ℕ → Finset (Fin 4) := fun g => Finset.univ.filter (fun c =>
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)
  let V := (Finset.Ico 0 b).biUnion (fun g => (S g).image (Prod.mk g))
  let N := (Finset.range w.length).image (fun i => (i,w[i]?.getD 0))
  refine ⟨N ∪ V,?_,?_⟩
  · have eN : N.card ≤ w.length := Finset.card_image_le.trans (Finset.card_range _).le
    have eV : V.card ≤ ∑ g ∈ Finset.Ico 0 b, (S g).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
    have ev' : V.card ≤ w.length+1 := by
      by_cases h : 0 < b
      · rw [Finset.sum_eq_sum_Ico_succ_bot h, Nat.zero_add] at eV
        have h0 : (S 0).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
        have hlen : b+2 = w.length := by have : 0 < w.length-2 := h; unfold b; omega
        by_cases hb : 1 < b
        · have hh : (∑ g ∈ Finset.Ico 1 b, (S g).card) + 1 ≤ b :=
            (sharp h₁ h₂ hw 1 b (by decide) hb hlen.le).1
          omega
        · have hb' : b = 1 := by omega
          rw [hb', Finset.Ico_self, Finset.sum_empty] at eV
          omega
      · have hb' : b = 0 := by omega
        rw [hb', Finset.Ico_self, Finset.sum_empty] at eV
        omega
    exact (Finset.card_union_le N V).trans (by omega)
  · intro u v c he h
    rcases right_normal (show SquareFree (u++v) by rwa [← he]) h with
      ⟨t,rfl⟩ | ⟨s,A,B,t,hb,rfl,rfl⟩
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_image.mpr
      exact ⟨u.length,by simp [he],by simp [he]⟩
    · have hB := List.length_pos_iff.mpr hb
      have hwlen := congrArg List.length he
      simp only [List.length_append,List.length_cons] at hwlen
      apply Finset.mem_union.mpr
      right
      refine Finset.mem_biUnion.mpr ⟨(s++A).length,Finset.mem_Ico.mpr ⟨Nat.zero_le _,?_⟩,
        Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,A,B,t,hb,rfl,?_,?_⟩,
          rfl⟩⟩
      · unfold b; simp only [List.length_append]; omega
      · unfold b; simp only [List.length_append]; omega
      · simpa only [List.append_assoc] using he

theorem main : H1 → H2 → type_of% @OMA.S_extremal_square_free_four_letters.main := by
  intro h₁ h₂ w hw
  obtain ⟨T,ht,t⟩ := right_cover h₁ h₂ w hw
  obtain ⟨U,hu,r⟩ := right_cover h₁ h₂ _ (reverse_sf hw)
  rw [List.length_reverse] at hu
  let back : ℕ × Fin 4 → ℕ × Fin 4 := fun p => (w.length-p.1,p.2)
  by_contra hn
  have all : Finset.range (w.length+1) ×ˢ (Finset.univ : Finset (Fin 4)) ⊆ T ∪ U.image back := by
    rintro ⟨i,c⟩ hi
    have hi' : i ≤ w.length := Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_product.mp hi).1)
    have he : w = w.take i ++ w.drop i := (List.take_append_drop _ _).symm
    have bad : ¬ SquareFree (w.take i ++ c :: w.drop i) := fun h =>
      hn ⟨w.take i,w.drop i,c,he,h⟩
    apply Finset.mem_union.mpr
    rcases blocked_cases (show SquareFree (w.take i ++ w.drop i) by simpa) bad with h|h
    · left
      simpa [List.length_take,min_eq_left hi'] using t _ _ _ he h
    · right
      have hr : w.reverse = (w.drop i).reverse ++ (w.take i).reverse := by
        simp [← List.reverse_append]
      exact Finset.mem_image.mpr ⟨_,r _ _ _ hr h,by simp [back,Nat.sub_sub_self hi']⟩
  have hh := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  simp only [Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_fin] at hh
  have hc : (U.image back).card ≤ U.card := Finset.card_image_le
  omega

end OMA.R_extremal_square_free_four_letters_R3
