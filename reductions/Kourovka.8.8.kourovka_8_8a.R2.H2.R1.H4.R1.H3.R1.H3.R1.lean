import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
import Mathlib

/-! Separate peripheral overlap geometry from cyclic word re-rooting. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H3_R1
open Monoid.Coprod
private def TF (G : Type) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1

private def word {W A : Type} [Group W] (letter : A → W) (l : List (A × Bool)) : W :=
  (l.map fun (s, b) => cond b (letter s) (letter s)⁻¹).prod

private def area {W G A : Type} [Group W] [Group G] (p : W →* G) (letter : A → W) : Prop :=
  ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
    ∀ l : List (A × Bool), p (word letter l) = 1 →
      ∃ L : List (W × W), L.length ≤ C * l.length ∧
        (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
        word letter l = (L.map fun (u, r) => u * r * u⁻¹).prod

private abbrev W (m : ℕ) {G : Type} [Group G] (H : Subgroup G) :=
  Monoid.Coprod (FreeGroup (Fin m)) H

private def baseLetter (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (s : Fin m ⊕ H) : W m H :=
  s.elim (fun i => inl (FreeGroup.of i)) inr
private abbrev W₂ (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x : G) :=
  Monoid.Coprod (W m H) (Subgroup.zpowers x)

private abbrev W₃ (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G) :=
  Monoid.Coprod (W₂ m H x) (Subgroup.zpowers y)

private def tripleLetter (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (s : ((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y) : W₃ m H x y :=
  s.elim (fun z => inl (z.elim (fun a => inl (baseLetter m H a)) inr)) inr

private def CyclicDisjoint {G : Type} [Group G] (x y : G) : Prop :=
  ∀ u ∈ Subgroup.zpowers x, u ∈ Subgroup.zpowers y → u = 1

private def TailDistinct {G : Type} [Group G] (x : G) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < n → j < n →
    (x ^ (n + i) = x ^ (n + j) → i = j) ∧ x ^ (n + i) ≠ (x ^ (n + j))⁻¹

private def CleanTail {G : Type} [Group G] (x y : G) (F : Set G) (n : ℕ) : Prop :=
  (∀ j < n, x ^ (n + j) ∉ F ∧ y ^ (n + j) ∉ F) ∧
    0 < n ∧ TailDistinct x n ∧ TailDistinct y n


private abbrev Letters (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G) :=
  ((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y

private abbrev SignedWord (A : Type) := List (A × Bool)

private def presentation {m : ℕ} {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (X : Fin m → G) : W₃ m H x y →* G :=
  lift (lift (lift (FreeGroup.lift X) H.subtype) (Subgroup.zpowers x).subtype)
    (Subgroup.zpowers y).subtype

private def invWord {A : Type} (w : SignedWord A) : SignedWord A :=
  w.reverse.map fun a => (a.1, !a.2)

private def cyclicWords {A : Type} (r : SignedWord A) : Set (SignedWord A) :=
  {s | ∃ u v, (u ++ v = r ∨ u ++ v = invWord r) ∧ s = v ++ u}

private def SmallPieces {G A : Type} [Group G] (eval : SignedWord A → G)
    (k ε : ℕ) (r : SignedWord A) : Prop :=
  ∀ s ∈ cyclicWords r, ∀ s' ∈ cyclicWords r,
    ∀ u v u' v' a b, s = u ++ v → s' = u' ++ v' →
      a.length ≤ ε → b.length ≤ ε →
      eval u' = eval a * eval u * eval b →
      eval a * eval s * (eval a)⁻¹ ≠ eval s' →
      (k + 1) * max u.length u'.length < s.length

private theorem cyclicWords_length {A : Type} {r s : SignedWord A}
    (hs : s ∈ cyclicWords r) : s.length = r.length := by
  obtain ⟨u, v, hr | hr, rfl⟩ := hs
  · rw [← hr, List.length_append, List.length_append, Nat.add_comm]
  · have he := congrArg List.length hr
    simp [invWord] at he
    simpa [List.length_append, Nat.add_comm] using he

private def tailRelator {G : Type} [Group G] {m : ℕ}
    (H : Subgroup G) (x y : G) (j : Fin m) (n : ℕ) : SignedWord (Letters m H x y) :=
  (Sum.inl (Sum.inl (Sum.inl j)), true) ::
    ((List.range n).flatMap fun i =>
      [(Sum.inl (Sum.inr ⟨x ^ (n + i),
        (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) _⟩), true),
       (Sum.inr ⟨y ^ (n + i),
        (Subgroup.zpowers y).pow_mem (Subgroup.mem_zpowers y) _⟩, true)])

private theorem tailRelator_length {G : Type} [Group G] {m : ℕ}
    (H : Subgroup G) (x y : G) (j : Fin m) (n : ℕ) :
    (tailRelator H x y j n).length = 2 * n + 1 := by
  simp [tailRelator, List.length_flatMap, List.sum_replicate, Nat.mul_comm]

private def Eval {G : Type} [Group G] (H : Subgroup G) (x y : G) {m : ℕ}
    (X : Fin m → G) (w : SignedWord (Letters m H x y)) : G :=
  presentation H x y X (word (tripleLetter m H x y) w)

private theorem eval_append {G : Type} [Group G] (H : Subgroup G) (x y : G) {m : ℕ}
    (X : Fin m → G) (u v : SignedWord (Letters m H x y)) :
    Eval H x y X (u ++ v) = Eval H x y X u * Eval H x y X v := by
  simp [Eval, word, List.prod_append]

private theorem tail_nodup {G : Type} [Group G] (H : Subgroup G) (x y : G) {m : ℕ}
    (j : Fin m) {n : ℕ} (hx : TailDistinct x n) (hy : TailDistinct y n) :
    (tailRelator H x y j n).Nodup := by
  unfold tailRelator
  rw [List.nodup_cons, List.nodup_flatMap]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro i hi
    simp
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i k hi hk hne
    apply List.disjoint_left.mpr
    intro a ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> simp at hb
    · exact hne ((hx i k (List.mem_range.mp hi) (List.mem_range.mp hk)).1 hb)
    · exact hne ((hy i k (List.mem_range.mp hi) (List.mem_range.mp hk)).1 hb)

private theorem tail_sign {G : Type} [Group G] (H : Subgroup G) (x y : G) {m : ℕ}
    (j : Fin m) (n : ℕ) {e : Letters m H x y × Bool} (he : e ∈ tailRelator H x y j n) :
    e.2 = true := by
  simp only [tailRelator, List.mem_cons, List.mem_flatMap] at he
  rcases he with he | ⟨i, _, hi | hi⟩ <;> simp_all

private def colour {G : Type} [Group G] {H : Subgroup G} {x y : G} {m : ℕ}
    (e : Letters m H x y × Bool) : Option Bool :=
  match e.1 with
  | .inl (.inr _) => some true
  | .inr _ => some false
  | _ => none

private def gen {G : Type} [Group G] (x y : G) (c : Bool) : G :=
  if c then x else y

private theorem coset_step {G : Type} [Group G] (S : Subgroup G)
    {g g' z z' : G} (h : g⁻¹ * g' ∈ S) (hz : z ∈ S) (hz' : z' ∈ S) :
    (g * z)⁻¹ * (g' * z') ∈ S := by
  have hi := S.mul_mem (S.mul_mem (S.inv_mem hz) h) hz'
  rwa [show (g * z)⁻¹ * (g' * z') = z⁻¹ * (g⁻¹ * g') * z' by group]

private theorem colour_mem {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (e : Letters m H x y × Bool) (c : Bool)
    (hc : colour e = some c) : Eval H x y X [e] ∈ Subgroup.zpowers (gen x y c) := by
  rcases e with ⟨((j | h) | a) | b, s⟩ <;> cases c <;> cases s <;>
    simp_all [colour, gen, Eval, presentation, tripleLetter, word,
      Subgroup.inv_mem_iff]

private theorem colour_same_sign {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (e e' : Letters m H x y × Bool) (c : Bool)
    (hc : colour e = some c) (hc' : colour e' = some c) (hs : e.2 = e'.2)
    (he : Eval H x y X [e] = Eval H x y X [e']) : e = e' := by
  rcases e with ⟨((j | h) | a) | b, s⟩ <;> rcases e' with ⟨((j' | h') | a') | b', s'⟩ <;>
    cases c <;> cases s <;> cases s' <;> simp_all [colour, Eval, presentation, tripleLetter, word]

private theorem cyclic_letter_base {A : Type} {r s : SignedWord A} (hs : s ∈ cyclicWords r)
    {e : A × Bool} (he : e ∈ s) : ∃ z ∈ r, z.1 = e.1 := by
  obtain ⟨u, v, hr | hr, rfl⟩ := hs
  · exact ⟨e, hr ▸ ((List.perm_append_comm : (v ++ u).Perm (u ++ v)).mem_iff.mp he), rfl⟩
  · have h : e ∈ invWord r :=
      hr ▸ ((List.perm_append_comm : (v ++ u).Perm (u ++ v)).mem_iff.mp he)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact ⟨z, List.mem_reverse.mp hz, rfl⟩

private theorem tail_colour_power {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (j : Fin m) (n : ℕ) (c : Bool)
    {e : Letters m H x y × Bool} {s : SignedWord (Letters m H x y)}
    (hs : s ∈ cyclicWords (tailRelator H x y j n)) (he : e ∈ s)
    (hc : colour e = some c) :
    ∃ i < n, Eval H x y X [(e.1, true)] = (gen x y c) ^ (n + i) := by
  obtain ⟨z, hz, hze⟩ := cyclic_letter_base hs he
  have hzc : colour z = some c := by
    unfold colour at hc ⊢
    simpa [hze] using hc
  rw [← hze]
  simp only [tailRelator, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | ⟨i, hi, rfl | rfl⟩
  · simp [colour] at hzc
  · obtain rfl : c = true := by simpa [colour] using hzc.symm
    exact ⟨i, List.mem_range.mp hi, by simp [gen, Eval, word, tripleLetter, presentation]⟩
  · obtain rfl : c = false := by simpa [colour] using hzc.symm
    exact ⟨i, List.mem_range.mp hi, by simp [gen, Eval, word, tripleLetter, presentation]⟩

private theorem eval_signed_letter {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (e : Letters m H x y × Bool) :
    Eval H x y X [e] =
      if e.2 then Eval H x y X [(e.1, true)] else (Eval H x y X [(e.1, true)])⁻¹ := by
  rcases e with ⟨e, b⟩
  cases b <;> simp [Eval, word]

private theorem cyclic_colour_injective {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (j : Fin m) {n : ℕ} (c : Bool)
    {e e' : Letters m H x y × Bool} {s s' : SignedWord (Letters m H x y)}
    (hs : s ∈ cyclicWords (tailRelator H x y j n))
    (hs' : s' ∈ cyclicWords (tailRelator H x y j n)) (h : e ∈ s) (h' : e' ∈ s')
    (hx : TailDistinct x n) (hy : TailDistinct y n)
    (hc : colour e = some c) (hc' : colour e' = some c)
    (he : Eval H x y X [e] = Eval H x y X [e']) : e = e' := by
  apply colour_same_sign H x y X e e' c hc hc' _ he
  have hd : TailDistinct (gen x y c) n := by cases c <;> assumption
  obtain ⟨i, hi, hei⟩ := tail_colour_power H x y X j n c hs h hc
  obtain ⟨i', hi', hei'⟩ := tail_colour_power H x y X j n c hs' h' hc'
  rw [eval_signed_letter H x y X e, eval_signed_letter H x y X e', hei, hei'] at he
  cases he₁ : e.2 <;> cases he₂ : e'.2 <;> simp_all
  · exact False.elim ((hd i' i hi' hi).2 he.symm)
  · exact False.elim ((hd i i' hi hi').2 he)

private theorem coset_intersection {G : Type} [Group G] {x y : G}
    (hd : CyclicDisjoint x y) (c : Bool) {u v : G}
    (h : u⁻¹ * v ∈ Subgroup.zpowers (gen x y c))
    (h' : u⁻¹ * v ∈ Subgroup.zpowers (gen x y (!c))) : v = u := by
  have hz : u⁻¹ * v = 1 := by cases c <;> first | exact hd _ h h' | exact hd _ h' h
  calc
    v = u * (u⁻¹ * v) := by group
    _ = u := by simp [hz]

private def ConnectedTriple {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (g : G) (u u' : SignedWord (Letters m H x y)) : Prop :=
  ∃ p q p' q' e₁ e₂ e₃ e₁' e₂' e₃', ∃ c : Bool,
    u = p ++ [e₁, e₂, e₃] ++ q ∧ u' = p' ++ [e₁', e₂', e₃'] ++ q' ∧
    colour e₁ = some c ∧ colour e₁' = some c ∧
    colour e₂ = some (!c) ∧ colour e₂' = some (!c) ∧
    colour e₃ = some c ∧ colour e₃' = some c ∧
    let E := Eval H x y X
    ((g * E p)⁻¹ * E p') ∈ Subgroup.zpowers (gen x y c) ∧
    ((g * E (p ++ [e₁]))⁻¹ * E (p' ++ [e₁'])) ∈ Subgroup.zpowers (gen x y (!c)) ∧
    ((g * E (p ++ [e₁, e₂]))⁻¹ * E (p' ++ [e₁', e₂'])) ∈ Subgroup.zpowers (gen x y c)

private theorem connectedTriple_edge {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (j : Fin m) {n : ℕ} {g : G}
    {s s' u v u' v' : SignedWord (Letters m H x y)}
    (hs : s ∈ cyclicWords (tailRelator H x y j n))
    (hs' : s' ∈ cyclicWords (tailRelator H x y j n))
    (hu : s = u ++ v) (hu' : s' = u' ++ v')
    (hd : CyclicDisjoint x y) (hx : TailDistinct x n) (hy : TailDistinct y n)
    (ht : ConnectedTriple H x y X g u u') :
    ∃ p q p' q' e, u = p ++ e :: q ∧ u' = p' ++ e :: q' ∧
      Eval H x y X p' = g * Eval H x y X p := by
  obtain ⟨p, q, p', q', e₁, e₂, e₃, e₁', e₂', e₃', c, huv, huv',
    h₁, h₁', h₂, h₂', _, _, hcos₀, hcos₁, hcos₂⟩ := ht
  let E := Eval H x y X
  have happ (a b) : E (a ++ b) = E a * E b := eval_append H x y X a b
  change (g * E p)⁻¹ * E p' ∈ _ at hcos₀
  change (g * E (p ++ [e₁]))⁻¹ * E (p' ++ [e₁']) ∈ _ at hcos₁
  change (g * E (p ++ [e₁, e₂]))⁻¹ * E (p' ++ [e₁', e₂']) ∈ _ at hcos₂
  have hstep (a a') (e e') (d : Bool) (ha : (g * E a)⁻¹ * E a' ∈ Subgroup.zpowers (gen x y d))
      (he : colour e = some d) (he' : colour e' = some d) :
      (g * E (a ++ [e]))⁻¹ * E (a' ++ [e']) ∈ Subgroup.zpowers (gen x y d) := by
    rw [happ a [e], happ a' [e']]
    simpa only [mul_assoc] using coset_step _ ha (colour_mem H x y X e d he) (colour_mem H x y X e' d he')
  have h1 : E (p' ++ [e₁']) = g * E (p ++ [e₁]) :=
    coset_intersection hd c (hstep p p' e₁ e₁' c hcos₀ h₁ h₁') hcos₁
  have heq₂ : E ((p' ++ [e₁']) ++ [e₂']) = g * E ((p ++ [e₁]) ++ [e₂]) := by
    apply coset_intersection hd (!c) (hstep _ _ e₂ e₂' (!c) hcos₁ h₂ h₂')
    simpa [List.append_assoc] using hcos₂
  rw [happ (p' ++ [e₁']) [e₂'], happ (p ++ [e₁]) [e₂], h1, mul_assoc] at heq₂
  have hvalue : E [e₂] = E [e₂'] := (mul_left_cancel (mul_left_cancel heq₂)).symm
  have hmem : e₂ ∈ s := by simp [hu, huv]
  have hmem' : e₂' ∈ s' := by simp [hu', huv']
  have hlabel := cyclic_colour_injective H x y X j (!c) hs hs' hmem hmem' hx hy h₂ h₂' hvalue
  refine ⟨p ++ [e₁], e₃ :: q, p' ++ [e₁'], e₃' :: q', e₂, ?_, ?_, h1⟩
  · simp [huv, List.append_assoc]
  · simp [huv', ← hlabel, List.append_assoc]

/-- Three consecutive alternating peripheral edges on each long side
have corresponding left cosets after translating by the connector. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (x y : G) (m : ℕ) (X : Fin m → G)
    (j : Fin m), TF G → x ≠ 1 → y ≠ 1 → CyclicDisjoint x y →
    area (presentation H x y X) (tripleLetter m H x y) →
    ∀ ε : ℕ, ∃ (L : ℕ) (F : Set G), F.Finite ∧ ∀ n, CleanTail x y F n →
      let r := tailRelator H x y j n
      let E := Eval H x y X
      ∀ s ∈ cyclicWords r, ∀ s' ∈ cyclicWords r,
        ∀ u v u' v' a b, s = u ++ v → s' = u' ++ v' →
          a.length ≤ ε → b.length ≤ ε → E u' = E a * E u * E b →
          L ≤ max u.length u'.length →
          ConnectedTriple H x y X (E a) u u'

/-- Re-rooting at a shared signed letter gives the same cyclic word. -/
def H2 : Prop :=
  ∀ (A : Type) (r s s' p p' q q' : SignedWord A) (e : A × Bool),
    r.Nodup → (∀ a ∈ r, a.2 = true) →
    s ∈ cyclicWords r → s' ∈ cyclicWords r →
    s = p ++ e :: q → s' = p' ++ e :: q' → q ++ p = q' ++ p'

theorem main : H1 → H2 → OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1.H3 := by
  intro h₁ h₂ G inst H x y m X j ht hx hy hd ha k ε
  obtain ⟨L, F, hF, hgeom⟩ := h₁ G H x y m X j ht hx hy hd ha ε
  refine ⟨(k + 1) * L, F, hF, fun n hn hc => ?_⟩
  change SmallPieces (Eval H x y X) k ε (tailRelator H x y j n)
  intro s hs s' hs' u v u' v' a b hsplit hsplit' ha hb hpaths hneq
  have hlen : s.length = 2 * n + 1 :=
    (cyclicWords_length hs).trans (tailRelator_length H x y j n)
  by_contra hbad
  have hlong : L ≤ max u.length u'.length := by
    by_contra hshort
    have hmul := Nat.mul_le_mul_left (k + 1) (show max u.length u'.length ≤ L by omega)
    omega
  have htriple := hgeom n hc s hs s' hs' u v u' v' a b hsplit hsplit' ha hb hpaths hlong
  obtain ⟨p, q, p', q', e, hu, hu', hstart⟩ :=
    connectedTriple_edge H x y X j hs hs' hsplit hsplit' hd hc.2.2.1 hc.2.2.2 htriple
  have he : s = p ++ e :: (q ++ v) := by rw [hsplit, hu, List.append_assoc, List.cons_append]
  have he' : s' = p' ++ e :: (q' ++ v') := by
    rw [hsplit', hu', List.append_assoc, List.cons_append]
  have hrest := h₂ _ _ _ _ _ _ _ _ e (tail_nodup H x y j hc.2.2.1 hc.2.2.2)
    (fun _ => tail_sign H x y j n) hs hs' he he'
  have heval := congrArg (Eval H x y X) hrest
  rw [eval_append H x y X (q ++ v) p, eval_append H x y X (q' ++ v') p'] at heval
  apply hneq
  rw [he, he', eval_append, eval_append, hstart]
  change Eval H x y X a * (Eval H x y X p * Eval H x y X ([e] ++ (q ++ v))) *
      (Eval H x y X a)⁻¹ =
    (Eval H x y X a * Eval H x y X p) * Eval H x y X ([e] ++ (q' ++ v'))
  rw [eval_append _ _ _ _ [e], eval_append _ _ _ _ [e]]
  have hq : Eval H x y X (q ++ v) * (Eval H x y X a)⁻¹ = Eval H x y X (q' ++ v') := by
    calc
      _ = (Eval H x y X (q ++ v) * Eval H x y X p) *
          (Eval H x y X a * Eval H x y X p)⁻¹ := by group
      _ = _ := by
        rw [heval, hstart]
        group
  calc
    _ = (Eval H x y X a * Eval H x y X p) * Eval H x y X [e] *
        (Eval H x y X (q ++ v) * (Eval H x y X a)⁻¹) := by group
    _ = _ := by rw [hq]; group

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H3_R1
