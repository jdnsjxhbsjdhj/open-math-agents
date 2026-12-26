import OMAStatements.S_mix_not_indexed

-- Reduction mix-not-indexed.R1 of Is MIX an indexed language?
-- Credit: @Ethant35
-- A suffix test shared by a whole state, never a zero test on the current displacement.
namespace OMA.R_mix_not_indexed_R1

open OMA.S_mix_not_indexed Relation ReflTransGen Symbol

-- Regularity of useful configurations, with the stack read from the bottom.
def H1 : Prop :=
  ∀ G : IndexedGrammar (Fin 3), ∃ (Q : Type) (_ : Finite Q) (o : Q)
    (δ : G.Flag → Q → Q) (live : G.NT → Q → Prop),
    ∀ A (σ : List G.Flag), live A (σ.foldr δ o) ↔
      ∃ p s : List (Symbol (Fin 3) (G.NT × List G.Flag)), ∃ w : List (Fin 3),
        ReflTransGen G.Produces [nonterminal (G.initial, [])]
          (p ++ nonterminal (A, σ) :: s) ∧
        ReflTransGen G.Produces (p ++ nonterminal (A, σ) :: s) (w.map terminal)

-- One yield per productive configuration, only its two differences matter.
-- Each flag updates a fixed finite register bank by copies and additions.
def H2 : Prop :=
  ∀ G : IndexedGrammar (Fin 3), ∃ (d : ℕ) (i : G.NT → Fin d)
    (b : Fin d → ℤ × ℤ) (m : G.Flag → Fin d → List (Fin d)),
    let V := fun A (σ : List G.Flag) =>
      (σ.foldr (fun f v j => ((m f j).map v).sum) b) (i A)
    ∀ A σ, (∃ w : List (Fin 3), ReflTransGen G.Produces [nonterminal (A, σ)] (w.map terminal)) →
      ∃ w : List (Fin 3), ReflTransGen G.Produces [nonterminal (A, σ)] (w.map terminal) ∧
        V A σ = (w.map (fun a => if a = 0 then ((1, 0) : ℤ × ℤ)
                       else if a = 1 then (0, 1) else (-1, -1))).sum

-- A planar obstruction. Each template exchanges fixed stack prefixes and
-- subdivides one marked arc into consecutive subarcs, including empty arcs.
-- The vector test must work on every short suffix in the same state.
-- The cutoff is the dimension of the direct sum over Q of two d-register
-- arrays and a constant: reachable spans stabilize by that many steps.
def H3 : Prop :=
  ∀ (X F Q : Type) [Finite Q] (o : Q) (δ : F → Q → Q) (a : X)
    (T : List (X × List F × List F × List (Symbol (Fin 3) X)))
    (d : ℕ) (i : X → Fin d) (b : Fin d → ℤ × ℤ) (m : F → Fin d → List (Fin d)),
    let V := fun A (σ : List F) =>
      (σ.foldr (fun f v j => ((m f j).map v).sum) b) (i A)
    let c := fun t : Fin 3 => if t = 0 then ((1, 0) : ℤ × ℤ)
                            else if t = 1 then (0, 1) else (-1, -1)
    let W := fun z : Symbol (Fin 3) (X × List F) => z.casesOn c (fun p => V p.1 p.2)
    let R := fun x y => ∃ A u v t σ,
      ∃ p k s : List (Symbol (Fin 3) (X × List F) × List (Fin 3)),
      (A, u, v, t) ∈ T ∧
      x = p ++ (nonterminal (A, u ++ σ), k.flatMap Prod.snd) :: s ∧
      y = p ++ k ++ s ∧ k.map Prod.fst = attach (v ++ σ) t ∧
      (∀ e ∈ k, W e.1 = (e.2.map c).sum) ∧
      ∀ τ : List F, τ.length ≤ (2 * d + 1) * Nat.card Q → τ.foldr δ o = σ.foldr δ o →
        V A (u ++ τ) = ((attach (v ++ τ) t).map W).sum
    V a [] = 0 →
    ∃ w : List (Fin 3), (w.map c).sum = 0 ∧ w ≠ [] ∧
      (∀ l h r, w = l ++ h ++ r → (h.map c).sum = 0 → h = [] ∨ h = w) ∧
      ¬ ReflTransGen R [(nonterminal (a, []), w)] (w.map (fun z => (terminal z, [z])))

theorem templates (G : IndexedGrammar (Fin 3)) :
    ∃ T : List (G.NT × List G.Flag × List G.Flag × List (Symbol (Fin 3) G.NT)),
      ∀ x y, G.Produces x y → ∃ A u v t σ p s, (A, u, v, t) ∈ T ∧
        x = p ++ nonterminal (A, u ++ σ) :: s ∧ y = p ++ attach (v ++ σ) t ++ s ∧
        ∀ τ, G.Produces [nonterminal (A, u ++ τ)] (attach (v ++ τ) t) := by
  let code : IndexedRule (Fin 3) G.NT G.Flag →
      G.NT × List G.Flag × List G.Flag × List (Symbol (Fin 3) G.NT)
    | .copy A t => (A, [], [], t)
    | .push A B f => (A, [], [f], [nonterminal B])
    | .pop A f t => (A, [f], [], t)
  refine ⟨G.rules.map code, ?_⟩
  intro x y h
  cases h with
  | copy p s A σ t h =>
    refine ⟨A, [], [], t, σ, p, s, List.mem_map.mpr ⟨_, h, rfl⟩, rfl, rfl, ?_⟩
    intro τ
    simpa using IndexedGrammar.Produces.copy [] [] A τ t h
  | push p s A B f σ h =>
    refine ⟨A, [], [f], [nonterminal B], σ, p, s,
      List.mem_map.mpr ⟨_, h, rfl⟩, rfl, by simp [attach], ?_⟩
    intro τ
    exact IndexedGrammar.Produces.push [] [] A B f τ h
  | pop p s A f σ t h =>
    refine ⟨A, [f], [], t, σ, p, s, List.mem_map.mpr ⟨_, h, rfl⟩, rfl, rfl, ?_⟩
    intro τ
    simpa using IndexedGrammar.Produces.pop [] [] A f τ t h

variable {G : IndexedGrammar (Fin 3)}

theorem under_context {x y : List (Symbol (Fin 3) (G.NT × List G.Flag))}
    (h : ReflTransGen G.Produces x y)
    (l r : List (Symbol (Fin 3) (G.NT × List G.Flag))) :
    ReflTransGen G.Produces (l ++ x ++ r) (l ++ y ++ r) := by
  refine ReflTransGen.lift (fun z => l ++ z ++ r) ?_ _ _ h
  intro a b hab
  change G.Produces (l ++ a ++ r) (l ++ b ++ r)
  cases hab with
  | copy p s A σ t hp =>
    simpa only [List.append_assoc, List.cons_append] using
      IndexedGrammar.Produces.copy (l ++ p) (s ++ r) A σ t hp
  | push p s A B f σ hp =>
    simpa only [List.append_assoc, List.cons_append] using
      IndexedGrammar.Produces.push (l ++ p) (s ++ r) A B f σ hp
  | pop p s A f σ t hp =>
    simpa only [List.append_assoc, List.cons_append] using
      IndexedGrammar.Produces.pop (l ++ p) (s ++ r) A f σ t hp

theorem combine {x y u v : List (Symbol (Fin 3) (G.NT × List G.Flag))}
    (h : ReflTransGen G.Produces x u) (k : ReflTransGen G.Produces y v) :
    ReflTransGen G.Produces (x ++ y) (u ++ v) := by
  have h₁ := under_context h [] y
  have h₂ := under_context k u []
  simp only [List.nil_append, List.append_nil] at h₁ h₂
  exact h₁.trans h₂

theorem gather (x : List (Symbol (Fin 3) (G.NT × List G.Flag)))
    (h : ∀ A σ, nonterminal (A, σ) ∈ x →
      ∃ w : List (Fin 3), ReflTransGen G.Produces [nonterminal (A, σ)] (w.map terminal)) :
    ∃ w : List (Fin 3), ReflTransGen G.Produces x (w.map terminal) := by
  induction x with
  | nil => exact ⟨[], .refl⟩
  | cons z x ih =>
    obtain ⟨v, hv⟩ := ih (fun A σ ha => h A σ (List.mem_cons_of_mem _ ha))
    cases z with
    | terminal a => exact ⟨a :: v, combine (x := [terminal a]) .refl hv⟩
    | nonterminal p =>
      obtain ⟨w, hw⟩ := h p.1 p.2 (by simp)
      exact ⟨w ++ v, by rw [List.map_append]; exact combine hw hv⟩

-- A terminal derivation factors across all occurrences, also for empty outputs.
theorem productive {x : List (Symbol (Fin 3) (G.NT × List G.Flag))}
    {w : List (Fin 3)} (h : ReflTransGen G.Produces x (w.map terminal)) :
    ∀ A σ, nonterminal (A, σ) ∈ x →
      ∃ z : List (Fin 3), ReflTransGen G.Produces [nonterminal (A, σ)] (z.map terminal) := by
  obtain ⟨_, code⟩ := templates G
  induction h using ReflTransGen.head_induction_on with
  | refl => simp
  | @head x y xy _ ih =>
    obtain ⟨A, u, v, t, σ, p, s, _, rfl, rfl, move⟩ := code x y xy
    intro B ρ h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact ih B ρ (by simp [h])
    · cases h
      obtain ⟨z, hz⟩ := gather (G := G) (attach (v ++ σ) t)
        (fun C τ hc => ih C τ (by simp [hc]))
      exact ⟨z, .head (move σ) hz⟩
    · exact ih B ρ (by simp [h])

theorem charge_zero (c : Fin 3 → ℤ × ℤ)
    (h₀ : c 0 = (1, 0)) (h₁ : c 1 = (0, 1)) (h₂ : c 2 = (-1, -1))
    (w : List (Fin 3)) : (w.map c).sum = 0 ↔ w ∈ MIX := by
  have h : (w.map c).sum =
      ((w.count 0 : ℤ) - w.count 2, (w.count 1 : ℤ) - w.count 2) := by
    induction w with
    | nil => simp [Prod.ext_iff]
    | cons a t ih =>
      fin_cases a <;>
        simp [ih, h₀, h₁, h₂, Prod.mk_add_mk, Prod.ext_iff] <;> omega
  rw [h]
  change _ ↔ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  omega

-- Interchanging two terminal yields inside the same successful context
-- forces their displacements to agree; no uniqueness of parsing is needed.
theorem same_charge (c : Fin 3 → ℤ × ℤ)
    (zero : ∀ w : List (Fin 3), w ∈ G.language → (w.map c).sum = 0)
    {A : G.NT} {σ : List G.Flag}
    {p s : List (Symbol (Fin 3) (G.NT × List G.Flag))} {w x y : List (Fin 3)}
    (reach : ReflTransGen G.Produces [nonterminal (G.initial, [])]
      (p ++ nonterminal (A, σ) :: s))
    (done : ReflTransGen G.Produces (p ++ nonterminal (A, σ) :: s) (w.map terminal))
    (hx : ReflTransGen G.Produces [nonterminal (A, σ)] (x.map terminal))
    (hy : ReflTransGen G.Produces [nonterminal (A, σ)] (y.map terminal)) :
    (x.map c).sum = (y.map c).sum := by
  have prod := productive done
  obtain ⟨l, hl⟩ := gather (G := G) p (fun B τ hb => prod B τ (by simp [hb]))
  obtain ⟨r, hr⟩ := gather (G := G) s (fun B τ hb => prod B τ (by simp [hb]))
  have test (z : List (Fin 3))
      (hz : ReflTransGen G.Produces [nonterminal (A, σ)] (z.map terminal)) :
      (l.map c).sum + (z.map c).sum + (r.map c).sum = 0 := by
    rw [← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append]
    apply zero
    apply reach.trans
    simpa only [List.map_append, List.append_assoc, List.singleton_append] using
      combine (combine hl hz) hr
  exact add_left_cancel (add_right_cancel ((test x hx).trans (test y hy).symm))

-- Simultaneous realization of a charged frontier over a common suffix.
theorem realize (c : Fin 3 → ℤ × ℤ) (V : G.NT → List G.Flag → ℤ × ℤ)
    (σ : List G.Flag) (t : List (Symbol (Fin 3) G.NT))
    (h : ∀ B, nonterminal B ∈ t → ∃ w : List (Fin 3),
      ReflTransGen G.Produces [nonterminal (B, σ)] (w.map terminal) ∧
      V B σ = (w.map c).sum) :
    ∃ w : List (Fin 3), ReflTransGen G.Produces (attach σ t) (w.map terminal) ∧
      (t.map (fun z => z.casesOn c (fun B => V B σ))).sum = (w.map c).sum := by
  induction t with
  | nil => exact ⟨[], .refl, rfl⟩
  | cons z t ih =>
    obtain ⟨r, hr, he⟩ := ih (fun B hb => h B (List.mem_cons_of_mem _ hb))
    cases z with
    | terminal a =>
      refine ⟨a :: r, combine (x := [terminal a]) .refl hr, ?_⟩
      exact congrArg (c a + ·) he
    | nonterminal B =>
      obtain ⟨l, hl, eq⟩ := h B (by simp)
      refine ⟨l ++ r, by rw [List.map_append]; exact combine hl hr, ?_⟩
      rw [List.map_append, List.sum_append, ← eq, ← he]
      rfl

-- Lift a path backwards from its terminal letters. A single coalescence combines
-- adjacent arcs and preserves both their order and their vector sum.
theorem coalesce {X : Type} (W : X → ℤ × ℤ) (c : Fin 3 → ℤ × ℤ)
    (k : List (X × List (Fin 3))) (h : ∀ e ∈ k, W e.1 = (e.2.map c).sum) :
    ((k.map Prod.fst).map W).sum = ((k.flatMap Prod.snd).map c).sum := by
  induction k with
  | nil => rfl
  | cons z k ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, h z (by simp), ih (fun e he => h e (List.mem_cons_of_mem _ he))]

theorem label_path {X : Type} {S : List X → List X → Prop}
    {R : List (X × List (Fin 3)) → List (X × List (Fin 3)) → Prop}
    (W : X → ℤ × ℤ) (c : Fin 3 → ℤ × ℤ) {a : X} {z : List X} {w : List (Fin 3)}
    (h : ReflTransGen S [a] z)
    (guard : ∀ x y, ReflTransGen S [a] x → S x y → ReflTransGen S y z →
      ∃ (l r : List X) (b : X) (t : List X), x = l ++ b :: r ∧ y = l ++ t ++ r ∧
        W b = (t.map W).sum ∧
        ∀ p k s : List (X × List (Fin 3)), k.map Prod.fst = t →
          (∀ e ∈ k, W e.1 = (e.2.map c).sum) →
          R (p ++ (b, k.flatMap Prod.snd) :: s) (p ++ k ++ s))
    (out : List (X × List (Fin 3))) (ho : out.map Prod.fst = z)
    (hw : out.flatMap Prod.snd = w) (hv : ∀ e ∈ out, W e.1 = (e.2.map c).sum) :
    ReflTransGen R [(a, w)] out := by
  induction h generalizing out with
  | refl =>
    cases out with
    | nil => simp at ho
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at ho
      obtain ⟨rfl, rfl⟩ := ho
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hw
      subst w
      exact .refl
  | @tail x y path step ih =>
    obtain ⟨l, r, b, t, hx, hy, eq, run⟩ := guard x y path step .refl
    obtain ⟨pk, s, rfl, hp, hs⟩ := List.map_eq_append_iff.mp (ho.trans hy)
    obtain ⟨p, k, rfl, hl, hk⟩ := List.map_eq_append_iff.mp hp
    have good : ∀ e ∈ k, W e.1 = (e.2.map c).sum :=
      fun e he => hv e (by simp [he])
    refine .tail (ih (fun u v hu e h' => guard u v hu e (h'.tail step))
      (p ++ (b, k.flatMap Prod.snd) :: s) ?_ ?_ ?_) (run p k s hk good)
    · simp [hx, hl, hs]
    · simpa only [List.flatMap_append, List.flatMap_cons, List.append_assoc] using hw
    · intro e he
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | he
      · exact hv e (by simp [he])
      · exact eq.trans (hk ▸ coalesce W c k good)
      · exact hv e (by simp [he])

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mix_not_indexed.main := by
  rintro h₁ h₂ h₃ ⟨G, hG⟩
  obtain ⟨Q, hQ, o, δ, live, hL⟩ := h₁ G
  obtain ⟨d, i, b, m, select⟩ := h₂ G
  obtain ⟨T, code⟩ := templates G
  let c := fun a : Fin 3 => if a = 0 then ((1, 0) : ℤ × ℤ)
                          else if a = 1 then (0, 1) else (-1, -1)
  let V := fun A (σ : List G.Flag) =>
    (σ.foldr (fun f v j => ((m f j).map v).sum) b) (i A)
  have bal (w : List (Fin 3)) : (w.map c).sum = 0 ↔ w ∈ G.language := by
    rw [hG]
    exact charge_zero c rfl rfl rfl w
  have yield_live (A : G.NT) (σ : List G.Flag) (h : live A (σ.foldr δ o)) :
      ∃ w : List (Fin 3), ReflTransGen G.Produces [nonterminal (A, σ)] (w.map terminal) ∧
        V A σ = (w.map c).sum := by
    obtain ⟨p, s, w, _, hw⟩ := (hL A σ).mp h
    exact select A σ (productive hw A σ (by simp))
  have init : V G.initial [] = 0 := by
    have empty : ([] : List (Fin 3)) ∈ G.language := (bal []).mp rfl
    obtain ⟨z, hz, eq⟩ := select G.initial [] ⟨[], empty⟩
    exact eq.trans ((bal z).mpr hz)
  obtain ⟨w, hw, _, _, miss⟩ := h₃ G.NT G.Flag Q o δ G.initial T d i b m init
  apply miss
  have hpath : ReflTransGen G.Produces [nonterminal (G.initial, [])] (w.map terminal) :=
    (bal w).mp hw
  let W : Symbol (Fin 3) (G.NT × List G.Flag) → ℤ × ℤ := fun z =>
    z.casesOn c (fun p => V p.1 p.2)
  refine label_path W c hpath ?guard (w.map (fun z => (terminal z, [z]))) ?ho ?hw ?hv
  case ho => simp [Function.comp_def]
  case hw => simp [List.flatMap_map]
  case hv =>
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    simp [W]
  intro x y past step future
  obtain ⟨A, u, v, t, σ, p, s, ht, rfl, rfl, move⟩ := code x y step
  have conserve (τ : List G.Flag) (hτ : τ.foldr δ o = σ.foldr δ o) :
      V A (u ++ τ) = ((attach (v ++ τ) t).map W).sum := by
    have unwrap : (attach (v ++ τ) t).map W =
        t.map (fun z => z.casesOn c (fun B => V B (v ++ τ))) := by
      unfold attach
      rw [List.map_map]
      apply List.map_congr_left
      intro z _
      cases z <;> rfl
    rw [unwrap]
    have class_eq (r : List G.Flag) : (r ++ τ).foldr δ o = (r ++ σ).foldr δ o := by
      simp only [List.foldr_append, hτ]
    have source : live A ((u ++ τ).foldr δ o) := by
      rw [class_eq]
      exact (hL _ _).mpr ⟨p, s, w, past, .head step future⟩
    have children (B : G.NT) (hb : nonterminal B ∈ t) : live B ((v ++ τ).foldr δ o) := by
      rw [class_eq]
      have mem : nonterminal (B, v ++ σ) ∈ p ++ attach (v ++ σ) t ++ s := by
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨nonterminal B, hb, rfl⟩
      obtain ⟨l, r, he⟩ := List.mem_iff_append.mp mem
      exact (hL _ _).mpr ⟨l, r, w, he ▸ past.tail step, he ▸ future⟩
    obtain ⟨l, r, z, reach, finish⟩ := (hL _ _).mp source
    obtain ⟨x, hx, ex⟩ := yield_live _ _ source
    obtain ⟨y, hy, ey⟩ := realize (G := G) c V (v ++ τ) t
      (fun B hb => yield_live _ _ (children B hb))
    exact ex.trans ((same_charge c (fun z => (bal z).mpr)
      reach finish hx (.head (move τ) hy)).trans ey.symm)
  refine ⟨p, s, nonterminal (A, u ++ σ), attach (v ++ σ) t, rfl, rfl, conserve σ rfl, ?_⟩
  intro p' k s' hk good
  exact ⟨A, u, v, t, σ, p', k, s', ht, rfl, rfl, hk, good, fun τ _ => conserve τ⟩

end OMA.R_mix_not_indexed_R1
