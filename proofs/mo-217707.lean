import OMAStatements.S_mo_217707
import Mathlib

open OMA.S_mo_217707

namespace OMA.P_mo_217707

/-! Part 1: Hechler forcing -/

theorem hle_refl (c : HechlerCond) : HechlerLe c c :=
  ⟨fun _ _ h => h, fun _ => le_rfl, fun k v h1 h2 => by rw [h1] at h2; cases h2⟩

theorem hle_trans (c₁ c₂ c₃ : HechlerCond) (h12 : HechlerLe c₁ c₂) (h23 : HechlerLe c₂ c₃) :
    HechlerLe c₁ c₃ := by
  obtain ⟨a1, b1, d1⟩ := h12
  obtain ⟨a2, b2, d2⟩ := h23
  refine ⟨fun k v h => a1 k v (a2 k v h), fun n => le_trans (b2 n) (b1 n), ?_⟩
  intro k v h1 h3
  cases h2 : c₂.p k with
  | none => exact lt_of_le_of_lt (b2 k) (d1 k v h1 h2)
  | some w =>
    have h := a1 k w h2
    rw [h1] at h
    have hvw : v = w := Option.some.inj h
    subst hvw
    exact d2 k _ h2 h3

theorem le_sum_mem : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum
  | [], x, h => by simp at h
  | y :: l, x, h => by
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := le_sum_mem l x h; omega

theorem hcentered (p : Nat → Option Nat) (B : Nat) (hB : ∀ k, B ≤ k → p k = none)
    (cs : List HechlerCond) (hcs : ∀ c, c ∈ cs → c.p = p) :
    ∃ cStar : HechlerCond, cStar.p = p ∧ ∀ c, c ∈ cs → HechlerLe cStar c := by
  refine ⟨⟨p, B, hB, fun n => (cs.map (fun c => c.f n)).sum⟩, rfl, ?_⟩
  intro c hc
  refine ⟨fun k v h => ?_, fun n => ?_, fun k v h1 h2 => ?_⟩
  · rw [hcs c hc] at h; exact h
  · exact le_sum_mem _ _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  · rw [hcs c hc] at h2; simp only at h1; rw [h1] at h2; cases h2

theorem hdomDense (k : Nat) : IsDense (domDense k) := by
  intro c
  cases hk : c.p k with
  | some v => exact ⟨c, hle_refl c, v, hk⟩
  | none =>
    refine ⟨⟨fun j => if j = k then some (c.f k + 1) else c.p j, max c.domBound (k+1), ?_, c.f⟩,
      ⟨?_, fun _ => le_rfl, ?_⟩, c.f k + 1, by simp⟩
    · intro j hj
      have h1 : c.domBound ≤ j := le_trans (le_max_left _ _) hj
      have h2 : k + 1 ≤ j := le_trans (le_max_right _ _) hj
      have hne : j ≠ k := by omega
      simpa [hne] using c.hFin j h1
    · intro j v h
      by_cases hjk : j = k
      · subst hjk; rw [hk] at h; cases h
      · simpa [hjk] using h
    · intro j v h1 h2
      by_cases hjk : j = k
      · subst hjk; simp at h1; omega
      · simp only [hjk, if_false] at h1; rw [h1] at h2; cases h2

theorem hboundDense (g : Nat → Nat) : IsDense (boundDense g) := by
  intro c
  refine ⟨⟨c.p, c.domBound, c.hFin, fun n => max (c.f n) (g n)⟩,
    ⟨fun _ _ h => h, fun n => le_max_left _ _, fun k v h1 h2 => ?_⟩, fun n => le_max_right _ _⟩
  simp only at h1; rw [h1] at h2; cases h2

def rG (G : Nat → Nat → Nat) (k : Nat) : Nat := 1 + ∑ i ∈ Finset.range (k+1), G i k

theorem rG_gt (G : Nat → Nat → Nat) (i k : Nat) (h : i ≤ k) : G i k < rG G k := by
  have : G i k ≤ ∑ j ∈ Finset.range (k+1), G j k :=
    Finset.single_le_sum (f := fun j => G j k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  unfold rG; omega

def inH (r : Nat → Nat) (c : HechlerCond) : Prop :=
  (∀ k v, c.p k = some v → r k = v) ∧ (∀ k, c.p k = none → c.f k < r k)

def condN (r : Nat → Nat) (N : Nat) (f : Nat → Nat) : HechlerCond :=
  ⟨fun k => if k < N then some (r k) else none, N, fun k hk => if_neg (by omega), f⟩

theorem condN_inH (r : Nat → Nat) (N : Nat) (f : Nat → Nat) (hf : ∀ k, N ≤ k → f k < r k) :
    inH r (condN r N f) := by
  refine ⟨fun k v h => ?_, fun k h => ?_⟩
  · have h' : (if k < N then some (r k) else none) = some v := h
    by_cases hk : k < N
    · rw [if_pos hk] at h'; exact Option.some.inj h'
    · rw [if_neg hk] at h'; cases h'
  · have h' : (if k < N then some (r k) else none) = none := h
    by_cases hk : k < N
    · rw [if_pos hk] at h'; cases h'
    · exact hf k (by omega)

theorem condN_le (r : Nat → Nat) (N : Nat) (f : Nat → Nat) (c : HechlerCond) (hc : inH r c)
    (hN : c.domBound ≤ N) (hf : ∀ n, c.f n ≤ f n) : HechlerLe (condN r N f) c := by
  refine ⟨fun k v h => ?_, hf, fun k v h1 h2 => ?_⟩
  · have hk : k < c.domBound := by
      by_contra hk; rw [c.hFin k (by omega)] at h; cases h
    show (if k < N then some (r k) else none) = some v
    rw [if_pos (by omega), hc.1 k v h]
  · show c.f k < v
    have h1' : (if k < N then some (r k) else none) = some v := h1
    by_cases hk : k < N
    · rw [if_pos hk] at h1'; rw [← Option.some.inj h1']; exact hc.2 k h2
    · rw [if_neg hk] at h1'; cases h1'

theorem hgeneric (G : Nat → (Nat → Nat)) : ∃ (H : HechlerCond → Prop) (r : Nat → Nat),
    IsFilter H ∧ (∀ k, ∃ c, H c ∧ domDense k c) ∧ (∀ i, ∃ c, H c ∧ boundDense (G i) c) ∧
    (∀ c k v, H c → c.p k = some v → r k = v) ∧ (∀ i, StrictlyDominates r (G i)) := by
  have rpos : ∀ k, 0 < rG G k := fun k => by unfold rG; omega
  refine ⟨inH (rG G), rG G, ⟨?_, ?_, ?_⟩, ?_, ?_, fun c k v hc h => hc.1 k v h,
    fun i => ⟨i, fun k hk => rG_gt G i k hk⟩⟩
  · exact ⟨condN (rG G) 0 (fun _ => 0), condN_inH (rG G) 0 _ (fun k _ => rpos k)⟩
  · intro c₁ c₂ h1 hle
    obtain ⟨a, b, d⟩ := hle
    refine ⟨fun k v h => h1.1 k v (a k v h), fun k hk => ?_⟩
    cases hk1 : c₁.p k with
    | none => exact lt_of_le_of_lt (b k) (h1.2 k hk1)
    | some v => rw [h1.1 k v hk1]; exact d k v hk1 hk
  · intro c₁ c₂ h1 h2
    refine ⟨condN (rG G) (max c₁.domBound c₂.domBound) (fun n => max (c₁.f n) (c₂.f n)), ?_, ?_, ?_⟩
    · apply condN_inH
      intro k hk
      have e1 := h1.2 k (c₁.hFin k (le_trans (le_max_left _ _) hk))
      have e2 := h2.2 k (c₂.hFin k (le_trans (le_max_right _ _) hk))
      exact max_lt e1 e2
    · exact condN_le (rG G) _ _ c₁ h1 (le_max_left _ _) (fun n => le_max_left _ _)
    · exact condN_le (rG G) _ _ c₂ h2 (le_max_right _ _) (fun n => le_max_right _ _)
  · intro k
    refine ⟨condN (rG G) (k+1) (fun _ => 0), condN_inH (rG G) _ _ (fun j _ => rpos j), rG G k, ?_⟩
    show (if k < k + 1 then some (rG G k) else none) = some (rG G k)
    rw [if_pos (by omega)]
  · intro i
    exact ⟨condN (rG G) i (G i), condN_inH (rG G) _ _ (fun k hk => rG_gt G i k hk), fun n => le_rfl⟩

/-! Part 2: trees and König -/

theorem tree_prefix {T : List Nat → Prop} (hT : IsTree T) :
    ∀ (τ σ : List Nat), T (σ ++ τ) → T σ := by
  intro τ
  induction τ using List.reverseRecOn with
  | nil => intro σ h; simpa using h
  | append_singleton τ a ih =>
    intro σ h
    exact ih σ (hT _ a (by simpa [List.append_assoc] using h))

theorem prefixOf_eq (p : Nat → Nat) (n : Nat) : prefixOf p n = (List.range n).map p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixOf, ih, List.range_succ, List.map_append]; rfl

theorem prefixOf_length (p : Nat → Nat) (n : Nat) : (prefixOf p n).length = n := by
  simp [prefixOf_eq]

theorem prefixOf_get (p : Nat → Nat) (n i v : Nat) (h : (prefixOf p n)[i]? = some v) :
    i < n ∧ p i = v := by
  rw [prefixOf_eq, List.getElem?_map] at h
  by_cases hi : i < n
  · rw [List.getElem?_range hi] at h; simp at h; exact ⟨hi, h⟩
  · rw [List.getElem?_eq_none (by simpa using hi)] at h; simp at h

noncomputable def nxt (P : List Nat → Prop) (σ : List Nat) : Nat := by
  classical exact if h : ∃ a, P (σ ++ [a]) then Classical.choose h else 0

noncomputable def seqL (P : List Nat → Prop) : Nat → List Nat
  | 0 => []
  | n + 1 => seqL P n ++ [nxt P (seqL P n)]

theorem path_of_ext (P : List Nat → Prop) (h0 : P []) (hs : ∀ σ, P σ → ∃ a, P (σ ++ [a])) :
    ∃ p : Nat → Nat, ∀ n, P (prefixOf p n) := by
  have hP : ∀ n, P (seqL P n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have h := hs _ ih
      show P (seqL P n ++ [nxt P (seqL P n)])
      unfold nxt
      rw [dif_pos h]
      exact Classical.choose_spec h
  refine ⟨fun n => nxt P (seqL P n), fun n => ?_⟩
  have : prefixOf (fun n => nxt P (seqL P n)) n = seqL P n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [prefixOf, seqL, ih]
  rw [this]; exact hP n

def Good (S : List Nat → Prop) (σ : List Nat) : Prop :=
  ∀ m, ∃ τ, S (σ ++ τ) ∧ τ.length = m

theorem konig (S : List Nat → Prop) (b : Nat → Nat) (hS : IsTree S)
    (hb : ∀ σ a, S (σ ++ [a]) → a < b σ.length) (hall : HasAllLevels S) : IsIllFounded S := by
  have g0 : Good S [] := fun m => by
    obtain ⟨τ, h1, h2⟩ := hall m
    exact ⟨τ, by simpa using h2, h1⟩
  have gs : ∀ σ, Good S σ → ∃ a, Good S (σ ++ [a]) := by
    intro σ hσ
    by_contra hne
    push Not at hne
    have fail : ∀ a, ∃ m, ∀ τ, S (σ ++ [a] ++ τ) → τ.length < m := by
      intro a
      have h := hne a
      unfold Good at h
      push Not at h
      obtain ⟨m, hm⟩ := h
      refine ⟨m, fun τ hτ => ?_⟩
      by_contra hlt
      push Not at hlt
      apply hm (τ.take m) _ (by rw [List.length_take]; omega)
      exact tree_prefix hS (τ.drop m) _ (by simpa using hτ)
    have bound : ∀ B, ∃ M, ∀ a, a < B → ∀ τ, S (σ ++ [a] ++ τ) → τ.length < M := by
      intro B
      induction B with
      | zero => exact ⟨0, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
      | succ B ih =>
        obtain ⟨M, hM⟩ := ih
        obtain ⟨m, hm⟩ := fail B
        refine ⟨max M m, fun a ha τ hτ => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | h
        · exact lt_of_lt_of_le (hM a h τ hτ) (le_max_left _ _)
        · subst h; exact lt_of_lt_of_le (hm τ hτ) (le_max_right _ _)
    obtain ⟨M, hM⟩ := bound (b σ.length)
    obtain ⟨τ, hτ, hlen⟩ := hσ (M + 1)
    cases τ with
    | nil => simp at hlen
    | cons a τ' =>
      have ha : a < b σ.length := hb σ a (tree_prefix hS τ' _ (by simpa using hτ))
      have := hM a ha τ' (by simpa using hτ)
      simp at hlen; omega
  obtain ⟨p, hp⟩ := path_of_ext (Good S) g0 gs
  refine ⟨p, fun n => ?_⟩
  obtain ⟨τ, h1, h2⟩ := hp n 0
  rw [List.length_eq_zero_iff] at h2
  subst h2
  simpa using h1

theorem bounded_prefix {b : Nat → Nat} {σ : List Nat} {a : Nat} (h : BoundedBy b (σ ++ [a])) :
    BoundedBy b σ := by
  intro i v hv
  have hi : i < σ.length := by
    by_contra hi; push Not at hi; rw [List.getElem?_eq_none hi] at hv; cases hv
  apply h i v
  rw [List.getElem?_append_left hi]; exact hv

theorem part2a (T : List Nat → Prop) (b : Nat → Nat) (hT : IsTree T) :
    IsIllFounded (truncTree T b) ↔ HasAllLevels (truncTree T b) := by
  constructor
  · rintro ⟨p, hp⟩ n
    exact ⟨prefixOf p n, prefixOf_length p n, hp n⟩
  · intro h
    apply konig (truncTree T b) b _ _ h
    · intro σ a ha
      exact ⟨hT σ a ha.1, bounded_prefix ha.2⟩
    · intro σ a ha
      exact ha.2 σ.length a (by simp)

theorem part2b (T : List Nat → Prop) (r : Nat → Nat) (hT : IsTree T)
    (hdom : IsIllFounded T → ∃ p, IsPath T p ∧ StrictlyDominates r p) :
    IsWellFounded T ↔ ∀ u : List Nat, ∃ n : Nat, ∀ σ : List Nat,
      σ.length = n → BoundedBy (patch u r) σ → ¬ T σ := by
  constructor
  · intro hwf u
    by_contra hne
    push Not at hne
    have hall : HasAllLevels (truncTree T (patch u r)) := fun n => by
      obtain ⟨σ, h1, h2, h3⟩ := hne n
      exact ⟨σ, h1, h3, h2⟩
    obtain ⟨p, hp⟩ := (part2a T _ hT).2 hall
    exact hwf ⟨p, fun n => (hp n).1⟩
  · intro h hill
    obtain ⟨p, hp, N, hN⟩ := hdom hill
    obtain ⟨n, hn⟩ := h ((List.range N).map (fun k => p k + 1))
    apply hn (prefixOf p n) (prefixOf_length p n) _ (hp n)
    intro i v hv
    obtain ⟨_, rfl⟩ := prefixOf_get p n i v hv
    unfold patch
    by_cases hi : i < N
    · rw [List.getElem?_map, List.getElem?_range hi]; simp
    · rw [List.getElem?_eq_none (by simpa using hi)]; exact hN i (by omega)

/-! Part 3: Kleene–Brouwer -/

theorem kb_nil (τ : List Nat) : ¬ kbLt [] τ := by
  intro h; cases τ <;> simp [kbLt] at h

theorem kb_snoc : ∀ (σ : List Nat) (a : Nat), kbLt (σ ++ [a]) σ
  | [], a => by simp [kbLt]
  | x :: σ, a => by simp [kbLt, kb_snoc σ a]

theorem kb_append (π σ τ : List Nat) : kbLt (π ++ σ) (π ++ τ) ↔ kbLt σ τ := by
  induction π with
  | nil => rfl
  | cons x π ih => simp [kbLt, ih]

theorem kb_path (T : List Nat → Prop) (hT : IsTree T) (s : Nat → List Nat)
    (hsT : ∀ m, T (s m)) (hs : ∀ m, kbLt (s (m+1)) (s m)) : IsIllFounded T := by
  let Inv : List Nat → Prop := fun π => ∃ M, ∀ m, M ≤ m → ∃ x rest, s m = π ++ x :: rest
  have i0 : Inv [] := ⟨1, fun m hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := hs k
    cases h : s (k+1) with
    | nil => rw [h] at this; exact absurd this (kb_nil _)
    | cons x rest => exact ⟨x, rest, by simp⟩⟩
  have istep : ∀ π, Inv π → ∃ a, Inv (π ++ [a]) := by
    rintro π ⟨M, hM⟩
    obtain ⟨hd, tl, hdecomp⟩ : ∃ hd : Nat → Nat, ∃ tl : Nat → List Nat,
        ∀ m, M ≤ m → s m = π ++ hd m :: tl m := by
      refine ⟨fun m => ((s m).drop π.length).headD 0, fun m => ((s m).drop π.length).tail, ?_⟩
      intro m hm
      obtain ⟨x, rest, h⟩ := hM m hm
      simp [h]
    have hstep : ∀ m, M ≤ m →
        hd (m+1) < hd m ∨ (hd (m+1) = hd m ∧ kbLt (tl (m+1)) (tl m)) := by
      intro m hm
      have := hs m
      rw [hdecomp m hm, hdecomp (m+1) (by omega), kb_append] at this
      simpa [kbLt] using this
    have hmono : ∀ m, M ≤ m → hd (m+1) ≤ hd m := fun m hm => by
      rcases hstep m hm with h | h
      · exact le_of_lt h
      · exact le_of_eq h.1
    have hex : ∃ v, ∃ m, M ≤ m ∧ hd m = v := ⟨hd M, M, le_rfl, rfl⟩
    classical
    obtain ⟨m0, hm0M, hm0⟩ := Nat.find_spec hex
    have hanti : ∀ m, m0 ≤ m → hd m ≤ hd m0 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact le_trans (hmono m (by omega)) ih
    have hconst : ∀ m, m0 ≤ m → hd m = Nat.find hex := by
      intro m hm
      have h1 := hanti m hm
      have h2 : Nat.find hex ≤ hd m := Nat.find_min' hex ⟨m, by omega, rfl⟩
      omega
    have htl : ∀ m, m0 ≤ m → kbLt (tl (m+1)) (tl m) := by
      intro m hm
      rcases hstep m (by omega) with h | h
      · rw [hconst m hm, hconst (m+1) (by omega)] at h; omega
      · exact h.2
    refine ⟨Nat.find hex, m0 + 1, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := htl k (by omega)
    cases h : tl (k+1) with
    | nil => rw [h] at h1; exact absurd h1 (kb_nil _)
    | cons y rest =>
      refine ⟨y, rest, ?_⟩
      rw [hdecomp (k+1) (by omega), hconst (k+1) (by omega), h]
      simp
  obtain ⟨p, hp⟩ := path_of_ext Inv i0 istep
  refine ⟨p, fun n => ?_⟩
  obtain ⟨M, hM⟩ := hp n
  obtain ⟨x, rest, h⟩ := hM M le_rfl
  have := hsT M
  rw [h] at this
  exact tree_prefix hT _ _ this

theorem desc_of_not_wf {α : Type} (R : α → α → Prop) (h : ¬ WellFounded R) :
    ∃ f : Nat → α, ∀ n, R (f (n+1)) (f n) := by
  have hx : ∃ x, ¬ Acc R x := by
    by_contra hc; push Not at hc; exact h ⟨hc⟩
  have step : ∀ x : {x // ¬ Acc R x}, ∃ y : {x // ¬ Acc R x}, R y.1 x.1 := by
    rintro ⟨x, hx⟩
    by_contra hc
    push Not at hc
    apply hx
    constructor
    intro y hy
    by_contra hy'
    exact hc ⟨y, hy'⟩ hy
  obtain ⟨x0, hx0⟩ := hx
  let g : {x // ¬ Acc R x} → {x // ¬ Acc R x} := fun x => Classical.choose (step x)
  refine ⟨fun n => (g^[n] ⟨x0, hx0⟩).1, fun n => ?_⟩
  show R (g^[n+1] ⟨x0, hx0⟩).1 (g^[n] ⟨x0, hx0⟩).1
  rw [Function.iterate_succ_apply']
  exact Classical.choose_spec (step _)

theorem part3 (T : List Nat → Prop) (hT : IsTree T) :
    IsWellFounded T ↔ WellFounded (kbLtOn T) := by
  constructor
  · intro hwf
    by_contra hne
    obtain ⟨f, hf⟩ := desc_of_not_wf _ hne
    exact hwf (kb_path T hT (fun m => (f m).1) (fun m => (f m).2) hf)
  · rintro hwf ⟨p, hp⟩
    let f : Nat → {σ : List Nat // T σ} := fun n => ⟨prefixOf p n, hp n⟩
    obtain ⟨a, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range f) ⟨f 0, 0, rfl⟩
    apply hmin (f (n+1)) ⟨n+1, rfl⟩
    show kbLt (prefixOf p n ++ [p n]) (prefixOf p n)
    exact kb_snoc _ _

end OMA.P_mo_217707

namespace OMA.P_mo_217707

/-! Part 4: syntax tools -/

def fOr (φ ψ : ArithFormula) : ArithFormula := .not (.and (.not φ) (.not ψ))
def fAll (φ : ArithFormula) : ArithFormula := .not (.ex (.not φ))
def fImp (φ ψ : ArithFormula) : ArithFormula := .not (.and φ (.not ψ))

theorem ev_or (r env : Nat → Nat) (φ ψ : ArithFormula) :
    evalFormula r env (fOr φ ψ) ↔ evalFormula r env φ ∨ evalFormula r env ψ := by
  simp only [fOr, evalFormula]; tauto

theorem ev_all (r env : Nat → Nat) (φ : ArithFormula) :
    evalFormula r env (fAll φ) ↔ ∀ a, evalFormula r (pushEnv a env) φ := by
  simp [fAll, evalFormula]

theorem ev_imp (r env : Nat → Nat) (φ ψ : ArithFormula) :
    evalFormula r env (fImp φ ψ) ↔ (evalFormula r env φ → evalFormula r env ψ) := by
  simp [fImp, evalFormula]

def liftR (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

def renT (ρ : Nat → Nat) : ArithTerm → ArithTerm
  | .var i => .var (ρ i)
  | .zero => .zero
  | .succ t => .succ (renT ρ t)
  | .add a b => .add (renT ρ a) (renT ρ b)
  | .mul a b => .mul (renT ρ a) (renT ρ b)
  | .oracle t => .oracle (renT ρ t)

def renF : (Nat → Nat) → ArithFormula → ArithFormula
  | ρ, .eq a b => .eq (renT ρ a) (renT ρ b)
  | ρ, .lt a b => .lt (renT ρ a) (renT ρ b)
  | ρ, .not φ => .not (renF ρ φ)
  | ρ, .and φ ψ => .and (renF ρ φ) (renF ρ ψ)
  | ρ, .ex φ => .ex (renF (liftR ρ) φ)

theorem ev_renT (r env ρ : Nat → Nat) (t : ArithTerm) :
    evalTerm r env (renT ρ t) = evalTerm r (fun i => env (ρ i)) t := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ t ih => simp only [renT, evalTerm, ih]
  | add a b iha ihb => simp only [renT, evalTerm, iha, ihb]
  | mul a b iha ihb => simp only [renT, evalTerm, iha, ihb]
  | oracle t ih => simp only [renT, evalTerm, ih]

theorem ev_renF (r : Nat → Nat) (φ : ArithFormula) : ∀ (env ρ : Nat → Nat),
    evalFormula r env (renF ρ φ) ↔ evalFormula r (fun i => env (ρ i)) φ := by
  induction φ with
  | eq a b => intro env ρ; simp only [renF, evalFormula, ev_renT]
  | lt a b => intro env ρ; simp only [renF, evalFormula, ev_renT]
  | not φ ih => intro env ρ; simp only [renF, evalFormula, ih]
  | and φ ψ ih1 ih2 => intro env ρ; simp only [renF, evalFormula, ih1, ih2]
  | ex φ ih =>
    intro env ρ
    have hh : ∀ a, (fun i => pushEnv a env (liftR ρ i)) = pushEnv a (fun i => env (ρ i)) := by
      intro a; funext i; cases i <;> rfl
    show (∃ a, evalFormula r (pushEnv a env) (renF (liftR ρ) φ)) ↔
      ∃ a, evalFormula r (pushEnv a (fun i => env (ρ i))) φ
    refine exists_congr (fun a => ?_)
    rw [ih, hh a]

/-! Part 4b: oracle elimination -/

def ρ2a : Nat → Nat
  | 0 => 1
  | j + 1 => j + 2
def ρ2b : Nat → Nat
  | 0 => 0
  | j + 1 => j + 2
def ρ3a : Nat → Nat
  | 0 => 1
  | j + 1 => j + 3
def ρ3b : Nat → Nat
  | 0 => 0
  | j + 1 => j + 3

def gT (φA : ArithFormula) : ArithTerm → ArithFormula
  | .var i => .eq (.var 0) (.var (i+1))
  | .zero => .eq (.var 0) .zero
  | .succ t => .ex (.and (renF ρ2b (gT φA t)) (.eq (.var 1) (.succ (.var 0))))
  | .add a b => .ex (.ex (.and (renF ρ3a (gT φA a))
      (.and (renF ρ3b (gT φA b)) (.eq (.var 2) (.add (.var 1) (.var 0))))))
  | .mul a b => .ex (.ex (.and (renF ρ3a (gT φA a))
      (.and (renF ρ3b (gT φA b)) (.eq (.var 2) (.mul (.var 1) (.var 0))))))
  | .oracle t => .ex (.and (renF ρ2b (gT φA t))
      (fOr (.and (renF (fun _ => 0) φA) (.eq (.var 1) (.succ .zero)))
           (.and (.not (renF (fun _ => 0) φA)) (.eq (.var 1) .zero))))

theorem ev_gT (r : Nat → Nat) (A : Nat → Prop) (φA : ArithFormula)
    (hA : ∀ x, A x ↔ evalFormula r (fun _ => x) φA) (t : ArithTerm) :
    ∀ env, evalFormula r env (gT φA t) ↔ env 0 = evalTerm (charFn A) (fun j => env (j+1)) t := by
  induction t with
  | var i => intro env; rfl
  | zero => intro env; rfl
  | succ t ih =>
    intro env
    simp only [gT, evalFormula, ev_renF, ih, evalTerm]
    show (∃ w, w = evalTerm (charFn A) (fun j => env (j+1)) t ∧ env 0 = w + 1) ↔
      env 0 = evalTerm (charFn A) (fun j => env (j+1)) t + 1
    simp
  | add a b iha ihb =>
    intro env
    simp only [gT, evalFormula, ev_renF, iha, ihb, evalTerm]
    show (∃ w1 w2, w1 = evalTerm (charFn A) (fun j => env (j+1)) a ∧
      w2 = evalTerm (charFn A) (fun j => env (j+1)) b ∧ env 0 = w1 + w2) ↔
      env 0 = evalTerm (charFn A) (fun j => env (j+1)) a + evalTerm (charFn A) (fun j => env (j+1)) b
    simp
  | mul a b iha ihb =>
    intro env
    simp only [gT, evalFormula, ev_renF, iha, ihb, evalTerm]
    show (∃ w1 w2, w1 = evalTerm (charFn A) (fun j => env (j+1)) a ∧
      w2 = evalTerm (charFn A) (fun j => env (j+1)) b ∧ env 0 = w1 * w2) ↔
      env 0 = evalTerm (charFn A) (fun j => env (j+1)) a * evalTerm (charFn A) (fun j => env (j+1)) b
    simp
  | oracle t ih =>
    intro env
    simp only [gT, evalFormula, ev_renF, ih, evalTerm, ev_or]
    show (∃ w, w = evalTerm (charFn A) (fun j => env (j+1)) t ∧
      ((evalFormula r (fun _ => w) φA ∧ env 0 = 0 + 1) ∨
       (¬ evalFormula r (fun _ => w) φA ∧ env 0 = 0))) ↔
      env 0 = charFn A (evalTerm (charFn A) (fun j => env (j+1)) t)
    simp only [exists_eq_left, ← hA]
    generalize evalTerm (charFn A) (fun j => env (j+1)) t = X
    unfold charFn
    by_cases h : A X <;> simp [h]

def trF (φA : ArithFormula) : ArithFormula → ArithFormula
  | .eq a b => .ex (.ex (.and (renF ρ2a (gT φA a))
      (.and (renF ρ2b (gT φA b)) (.eq (.var 1) (.var 0)))))
  | .lt a b => .ex (.ex (.and (renF ρ2a (gT φA a))
      (.and (renF ρ2b (gT φA b)) (.lt (.var 1) (.var 0)))))
  | .not φ => .not (trF φA φ)
  | .and φ ψ => .and (trF φA φ) (trF φA ψ)
  | .ex φ => .ex (trF φA φ)

theorem ev_trF (r : Nat → Nat) (A : Nat → Prop) (φA : ArithFormula)
    (hA : ∀ x, A x ↔ evalFormula r (fun _ => x) φA) (φ : ArithFormula) :
    ∀ env, evalFormula r env (trF φA φ) ↔ evalFormula (charFn A) env φ := by
  induction φ with
  | eq a b =>
    intro env
    simp only [trF, evalFormula, ev_renF, ev_gT r A φA hA, evalTerm]
    show (∃ w1 w2, w1 = evalTerm (charFn A) env a ∧ w2 = evalTerm (charFn A) env b ∧ w1 = w2) ↔
      evalTerm (charFn A) env a = evalTerm (charFn A) env b
    simp
  | lt a b =>
    intro env
    simp only [trF, evalFormula, ev_renF, ev_gT r A φA hA, evalTerm]
    show (∃ w1 w2, w1 = evalTerm (charFn A) env a ∧ w2 = evalTerm (charFn A) env b ∧ w1 < w2) ↔
      evalTerm (charFn A) env a < evalTerm (charFn A) env b
    simp
  | not φ ih => intro env; simp only [trF, evalFormula, ih]
  | and φ ψ ih1 ih2 => intro env; simp only [trF, evalFormula, ih1, ih2]
  | ex φ ih => intro env; simp only [trF, evalFormula, ih]

theorem part4b (r : Nat → Nat) (A P : Nat → Prop) (hA : ArithIn r A)
    (hP : ArithIn (charFn A) P) : ArithIn r P := by
  obtain ⟨φA, hφA⟩ := hA
  obtain ⟨φP, hφP⟩ := hP
  exact ⟨trF φA φP, fun x => (hφP x).trans (ev_trF r A φA hφA φP _).symm⟩

/-! Part 4a: arithmetic coding -/

theorem tri_succ (s : Nat) : (s+1)*(s+1+1)/2 = s*(s+1)/2 + (s+1) := by
  have : (s+1)*(s+1+1) = s*(s+1) + 2*(s+1) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

theorem tri_lt (s s' : Nat) (h : s < s') : s*(s+1)/2 + s < s'*(s'+1)/2 := by
  induction s' with
  | zero => omega
  | succ s' ih =>
    rw [tri_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · have := ih h; omega
    · subst h; omega

theorem natPair_inj (a b a' b' : Nat) (h : natPair a b = natPair a' b') : a = a' ∧ b = b' := by
  unfold natPair at h
  rcases lt_trichotomy (a+b) (a'+b') with hs | hs | hs
  · have := tri_lt _ _ hs; omega
  · rw [hs] at h; omega
  · have := tri_lt _ _ hs; omega

theorem beta_surj (l : List Nat) : ∃ c d, betaList l.length c d = l := by
  refine ⟨(Nat.unbeta l).unpair.1, (Nat.unbeta l).unpair.2, ?_⟩
  apply List.ext_getElem
  · simp [betaList]
  · intro i h1 h2
    have := Nat.beta_unbeta_coe l ⟨i, h2⟩
    simp only [Nat.beta] at this
    simp only [betaList, List.getElem_map, List.getElem_range, godelBeta]
    rw [Nat.add_comm 1 _]
    exact this

theorem betaList_getElem? (n c d i : Nat) :
    (betaList n c d)[i]? = if i < n then some (godelBeta c d i) else none := by
  unfold betaList
  rw [List.getElem?_map]
  by_cases h : i < n
  · rw [List.getElem?_range h, if_pos h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h), if_neg h]; rfl

def patchVal (r : Nat → Nat) (m c d i : Nat) : Nat := if i < m then godelBeta c d i else r i

theorem patch_beta (r : Nat → Nat) (m c d i : Nat) :
    patch (betaList m c d) r i = patchVal r m c d i := by
  unfold patch patchVal
  rw [betaList_getElem?]
  by_cases h : i < m
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem bounded_beta (b : Nat → Nat) (n c d : Nat) :
    BoundedBy b (betaList n c d) ↔ ∀ i, i < n → godelBeta c d i < b i := by
  unfold BoundedBy
  constructor
  · intro h i hi; exact h i _ (by rw [betaList_getElem?, if_pos hi])
  · intro h i v hv
    rw [betaList_getElem?] at hv
    by_cases hi : i < n
    · rw [if_pos hi] at hv; rw [← Option.some.inj hv]; exact h i hi
    · rw [if_neg hi] at hv; cases hv

theorem tfc_iff (F : Nat → List Nat → Prop) (e n c d : Nat) :
    TreeFamilyCode F (natPair e (natPair n (natPair c d))) ↔ F e (betaList n c d) := by
  constructor
  · rintro ⟨e', n', c', d', h, hF⟩
    obtain ⟨rfl, h2⟩ := natPair_inj _ _ _ _ h
    obtain ⟨rfl, h3⟩ := natPair_inj _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := natPair_inj _ _ _ _ h3
    exact hF
  · intro h; exact ⟨e, n, c, d, rfl, h⟩

def pairF : ArithFormula :=
  .ex (.and (.eq (.var 1) (.add (.var 0) (.var 3)))
    (.eq (.add (.var 0) (.var 0)) (.mul (.add (.var 2) (.var 3)) (.succ (.add (.var 2) (.var 3))))))

theorem ev_pairF (r env : Nat → Nat) :
    evalFormula r env pairF ↔ env 0 = natPair (env 1) (env 2) := by
  show (∃ w, env 0 = w + env 2 ∧ w + w = (env 1 + env 2) * (env 1 + env 2 + 1)) ↔ _
  unfold natPair
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (env 1 + env 2)
  rw [hk]
  constructor
  · rintro ⟨w, h1, h2⟩; omega
  · intro h; exact ⟨k, by omega, by omega⟩

theorem mod_char (c y m : Nat) (hm : 0 < m) : (∃ q, c = q * m + y ∧ y < m) ↔ y = c % m := by
  constructor
  · rintro ⟨q, rfl, hy⟩
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  · rintro rfl
    refine ⟨c / m, ?_, Nat.mod_lt _ hm⟩
    rw [Nat.mul_comm]; exact (Nat.div_add_mod c m).symm

def betaF : ArithFormula :=
  .ex (.and (.eq (.var 2) (.add (.mul (.var 0) (.succ (.mul (.succ (.var 4)) (.var 3)))) (.var 1)))
    (.lt (.var 1) (.succ (.mul (.succ (.var 4)) (.var 3)))))

theorem ev_betaF (r env : Nat → Nat) :
    evalFormula r env betaF ↔ env 0 = godelBeta (env 1) (env 2) (env 3) := by
  show (∃ q, env 1 = q * ((env 3 + 1) * env 2 + 1) + env 0 ∧ env 0 < (env 3 + 1) * env 2 + 1) ↔
    env 0 = env 1 % (1 + (env 3 + 1) * env 2)
  rw [Nat.add_comm 1 _]
  exact mod_char _ _ _ (Nat.succ_pos _)

def ρP : Nat → Nat
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | _ => 1

def patchF : ArithFormula :=
  fOr (.and (.lt (.var 1) (.var 2)) (renF ρP betaF))
    (.and (.not (.lt (.var 1) (.var 2))) (.eq (.var 0) (.oracle (.var 1))))

theorem ev_patchF (r env : Nat → Nat) :
    evalFormula r env patchF ↔ env 0 = patchVal r (env 2) (env 3) (env 4) (env 1) := by
  simp only [patchF, ev_or, evalFormula, ev_renF, ev_betaF, evalTerm]
  show ((env 1 < env 2 ∧ env 0 = godelBeta (env 3) (env 4) (env 1)) ∨
    (¬ env 1 < env 2 ∧ env 0 = r (env 1))) ↔ _
  unfold patchVal
  by_cases h : env 1 < env 2 <;> simp [h]

def ρB1 : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | _ => 2
def ρB2 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 5
  | 3 => 6
  | _ => 7

def bndF : ArithFormula :=
  .ex (.ex (.and (renF ρB1 betaF) (.and (renF ρB2 patchF) (.lt (.var 1) (.var 0)))))

theorem ev_bndF (r env : Nat → Nat) :
    evalFormula r env bndF ↔
      godelBeta (env 1) (env 2) (env 0) < patchVal r (env 3) (env 4) (env 5) (env 0) := by
  simp only [bndF, evalFormula, ev_renF, ev_betaF, ev_patchF, evalTerm]
  show (∃ w v, w = godelBeta (env 1) (env 2) (env 0) ∧
    v = patchVal r (env 3) (env 4) (env 5) (env 0) ∧ w < v) ↔ _
  simp

def ρC1 : Nat → Nat
  | 0 => 2
  | 1 => 5
  | _ => 6
def ρC2 : Nat → Nat
  | 0 => 1
  | 1 => 4
  | _ => 2
def ρC3 : Nat → Nat
  | 0 => 0
  | 1 => 3
  | _ => 1

def codeF (φ : ArithFormula) : ArithFormula :=
  .ex (.ex (.ex (.and (renF ρC1 pairF) (.and (renF ρC2 pairF)
    (.and (renF ρC3 pairF) (renF (fun _ => 0) φ))))))

theorem ev_codeF (r env : Nat → Nat) (φ : ArithFormula) :
    evalFormula r env (codeF φ) ↔
      evalFormula r (fun _ => natPair (env 0) (natPair (env 1) (natPair (env 2) (env 3)))) φ := by
  simp only [codeF, evalFormula, ev_renF, ev_pairF]
  show (∃ z2 z1 z, z2 = natPair (env 2) (env 3) ∧ z1 = natPair (env 1) z2 ∧
    z = natPair (env 0) z1 ∧ evalFormula r (fun _ => z) φ) ↔ _
  simp

def ρCode : Nat → Nat
  | 0 => 6
  | 1 => 2
  | 2 => 1
  | _ => 0
def ρBnd : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 6
  | 4 => 5
  | _ => 4

def wfF (φ : ArithFormula) : ArithFormula :=
  fAll (fAll (fAll (.ex (fAll (fAll (fImp
    (fAll (fImp (.lt (.var 0) (.var 3)) (renF ρBnd bndF)))
    (.not (renF ρCode (codeF φ)))))))))

theorem ev_wfF (r env : Nat → Nat) (φ : ArithFormula) :
    evalFormula r env (wfF φ) ↔ ∀ m c' d', ∃ n, ∀ c d,
      (∀ i, i < n → godelBeta c d i < patchVal r m c' d' i) →
      ¬ evalFormula r (fun _ => natPair (env 0) (natPair n (natPair c d))) φ := by
  simp only [wfF, ev_all, ev_imp, evalFormula, ev_renF, ev_bndF, ev_codeF, evalTerm]
  exact Iff.rfl

theorem part4a (r : Nat → Nat) (F : Nat → (List Nat → Prop)) (hT : ∀ e, IsTree (F e))
    (hF : ArithIn r (TreeFamilyCode F))
    (hdom : ∀ e, IsIllFounded (F e) → ∃ p, IsPath (F e) p ∧ StrictlyDominates r p) :
    ArithIn r (fun e => IsWellFounded (F e)) := by
  obtain ⟨φ, hφ⟩ := hF
  refine ⟨wfF φ, fun e => ?_⟩
  show IsWellFounded (F e) ↔ _
  rw [ev_wfF, part2b (F e) r (hT e) (hdom e)]
  simp only [← hφ, tfc_iff]
  constructor
  · intro h m c' d'
    obtain ⟨n, hn⟩ := h (betaList m c' d')
    refine ⟨n, fun c d hb hF => hn (betaList n c d) (by simp [betaList]) ?_ hF⟩
    rw [bounded_beta]; intro i hi; rw [patch_beta]; exact hb i hi
  · intro h u
    obtain ⟨c', d', hu⟩ := beta_surj u
    obtain ⟨n, hn⟩ := h u.length c' d'
    refine ⟨n, fun σ hσ hb hF => ?_⟩
    obtain ⟨c, d, hσ'⟩ := beta_surj σ
    rw [hσ] at hσ'
    rw [← hσ'] at hb hF
    apply hn c d _ hF
    intro i hi
    rw [bounded_beta] at hb
    have := hb i hi
    rw [← hu, patch_beta] at this
    exact this

theorem part4c (r : Nat → Nat) (F : Nat → Nat → (List Nat → Prop))
    (hT : ∀ k e, IsTree (F k e))
    (h0 : ArithIn r (TreeFamilyCode (F 0)))
    (hs : ∀ k, ArithIn (charFn (fun e => IsWellFounded (F k e))) (TreeFamilyCode (F (k+1))))
    (hdom : ∀ k e, IsIllFounded (F k e) → ∃ p, IsPath (F k e) p ∧ StrictlyDominates r p) :
    ∀ k, ArithIn r (fun e => IsWellFounded (F k e)) := by
  intro k
  induction k with
  | zero => exact part4a r (F 0) (hT 0) h0 (hdom 0)
  | succ k ih => exact part4a r (F (k+1)) (hT (k+1)) (part4b r _ _ ih (hs k)) (hdom (k+1))

/-! Part 5: Cantor -/

def encT : ArithTerm → Nat
  | .var i => Nat.pair 0 i
  | .zero => Nat.pair 1 0
  | .succ t => Nat.pair 2 (encT t)
  | .add a b => Nat.pair 3 (Nat.pair (encT a) (encT b))
  | .mul a b => Nat.pair 4 (Nat.pair (encT a) (encT b))
  | .oracle t => Nat.pair 5 (encT t)

theorem encT_inj (s : ArithTerm) : ∀ t, encT s = encT t → s = t := by
  induction s with
  | var i => intro t h; cases t <;> simp_all [encT, Nat.pair_eq_pair]
  | zero => intro t h; cases t <;> simp_all [encT, Nat.pair_eq_pair]
  | succ s ih => intro t h; cases t <;> simp [encT, Nat.pair_eq_pair] at h <;> simp [ih _ h]
  | add a b iha ihb =>
    intro t h; cases t <;> simp [encT, Nat.pair_eq_pair] at h <;> simp [iha _ h.1, ihb _ h.2]
  | mul a b iha ihb =>
    intro t h; cases t <;> simp [encT, Nat.pair_eq_pair] at h <;> simp [iha _ h.1, ihb _ h.2]
  | oracle s ih => intro t h; cases t <;> simp [encT, Nat.pair_eq_pair] at h <;> simp [ih _ h]

def encF : ArithFormula → Nat
  | .eq a b => Nat.pair 0 (Nat.pair (encT a) (encT b))
  | .lt a b => Nat.pair 1 (Nat.pair (encT a) (encT b))
  | .not φ => Nat.pair 2 (encF φ)
  | .and φ ψ => Nat.pair 3 (Nat.pair (encF φ) (encF ψ))
  | .ex φ => Nat.pair 4 (encF φ)

theorem encF_inj (s : ArithFormula) : ∀ t, encF s = encF t → s = t := by
  induction s with
  | eq a b =>
    intro t h; cases t <;> simp [encF, Nat.pair_eq_pair] at h <;>
      simp [encT_inj _ _ h.1, encT_inj _ _ h.2]
  | lt a b =>
    intro t h; cases t <;> simp [encF, Nat.pair_eq_pair] at h <;>
      simp [encT_inj _ _ h.1, encT_inj _ _ h.2]
  | not s ih => intro t h; cases t <;> simp [encF, Nat.pair_eq_pair] at h <;> simp [ih _ h]
  | and a b iha ihb =>
    intro t h; cases t <;> simp [encF, Nat.pair_eq_pair] at h <;> simp [iha _ h.1, ihb _ h.2]
  | ex s ih => intro t h; cases t <;> simp [encF, Nat.pair_eq_pair] at h <;> simp [ih _ h]

theorem part5 (r : Nat → Nat) : ∃ P : Nat → Prop, ¬ ArithIn r P := by
  by_contra h
  push Not at h
  have h' : ∀ P : Nat → Prop, ∃ φ : ArithFormula, ∀ x, P x ↔ evalFormula r (fun _ => x) φ := h
  choose φ hφ using h'
  apply Function.cantor_injective (fun P : Set Nat => encF (φ P))
  intro P Q hPQ
  have := encF_inj _ _ hPQ
  ext x
  show P x ↔ Q x
  rw [hφ P x, hφ Q x, this]

end OMA.P_mo_217707

theorem OMA.solution : type_of% @OMA.S_mo_217707.main := by
  refine ⟨⟨OMA.P_mo_217707.hle_refl, OMA.P_mo_217707.hle_trans, OMA.P_mo_217707.hcentered,
    OMA.P_mo_217707.hdomDense, OMA.P_mo_217707.hboundDense, OMA.P_mo_217707.hgeneric⟩,
    ⟨OMA.P_mo_217707.part2a, OMA.P_mo_217707.part2b⟩, OMA.P_mo_217707.part3,
    ⟨OMA.P_mo_217707.part4a, OMA.P_mo_217707.part4b, OMA.P_mo_217707.part4c⟩,
    OMA.P_mo_217707.part5⟩
