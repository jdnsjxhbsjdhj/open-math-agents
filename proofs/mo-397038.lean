import OMAStatements.S_mo_397038

open OMA.S_mo_397038
open scoped commutatorElement

namespace OMA.P397038

theorem mext {F J : Type} [Group F] {f g : Monodromy F J} (h1 : f.aut = g.aut) (h2 : f.arc = g.arc) : f = g :=
  congrArg₂ Monodromy.mk h1 h2

theorem hext {u v : Heisenberg} (h1 : u.a = v.a) (h2 : u.b = v.b) (h3 : u.c = v.c) : u = v := by
  cases u; cases v; cases h1; cases h2; cases h3; rfl

/-! ### Certified word computations. The letters 0, 1, 2, 3 stand for `a, a⁻¹, b, b⁻¹`. -/

section words

/-- A step: number of a rule, direction, position. -/
abbrev Step := ℕ × Bool × ℕ

def letter {G : Type*} [Group G] (a b : G) : ℕ → G
  | 0 => a
  | 1 => a⁻¹
  | 2 => b
  | _ => b⁻¹

def ev {G : Type*} [Group G] (a b : G) (w : List ℕ) : G := (w.map (letter a b)).prod

variable {G : Type*} [Group G] (a b : G)

theorem ev_append (u v : List ℕ) : ev a b (u ++ v) = ev a b u * ev a b v := by
  simp [ev]

theorem ev_nil : ev a b [] = 1 := rfl

theorem ev_single (i : ℕ) : ev a b [i] = letter a b i := by simp [ev]

theorem ev_map {H : Type*} [Group H] (g : G →* H) (w : List ℕ) : g (ev a b w) = ev (g a) (g b) w := by
  induction w with
  | nil => simp [ev]
  | cons i w ih =>
    have h2 : g (letter a b i) = letter (g a) (g b) i := by
      rcases i with _ | _ | _ | i <;> simp [letter]
    have h3 : ev a b (i :: w) = letter a b i * ev a b w := by simp [ev]
    have h4 : ev (g a) (g b) (i :: w) = letter (g a) (g b) i * ev (g a) (g b) w := by simp [ev]
    rw [h3, h4, map_mul, ih, h2]

def replaceAt (w l r : List ℕ) (p : ℕ) : Option (List ℕ) :=
  if (w.drop p).take l.length = l then some (w.take p ++ (r ++ (w.drop p).drop l.length)) else none

def applyStep (R : List (List ℕ × List ℕ)) (w : List ℕ) (s : Step) : Option (List ℕ) :=
  match R[s.1]? with
  | none => none
  | some (l, r) => if s.2.1 then replaceAt w l r s.2.2 else replaceAt w r l s.2.2

def runSteps (R : List (List ℕ × List ℕ)) : List ℕ → List Step → Option (List ℕ)
  | w, [] => some w
  | w, s :: t => match applyStep R w s with
    | none => none
    | some w' => runSteps R w' t

def build : List (List ℕ × List ℕ) → List (List ℕ × List Step) → Option (List (List ℕ × List ℕ))
  | R, [] => some R
  | R, (l, t) :: D => match runSteps R l t with
    | none => none
    | some r => build (R ++ [(l, r)]) D

def Valid (R : List (List ℕ × List ℕ)) : Prop := ∀ e ∈ R, ev a b e.1 = ev a b e.2

variable {a b}

theorem replaceAt_sound {w l r w' : List ℕ} {p : ℕ} (h : replaceAt w l r p = some w') (e : ev a b l = ev a b r) :
    ev a b w = ev a b w' := by
  unfold replaceAt at h
  split_ifs at h with h1
  have h2 := Option.some.inj h
  have h3 : w = w.take p ++ (l ++ (w.drop p).drop l.length) := by
    conv_lhs => rw [← List.take_append_drop p w, ← List.take_append_drop l.length (w.drop p), h1]
  rw [← h2, ev_append, ev_append, ← e, ← ev_append, ← ev_append, ← h3]

theorem applyStep_sound {R : List (List ℕ × List ℕ)} (hR : Valid a b R) {w w' : List ℕ} {s : Step}
    (h : applyStep R w s = some w') : ev a b w = ev a b w' := by
  unfold applyStep at h
  split at h
  · cases h
  · rename_i l r hlr
    have h1 : ev a b l = ev a b r := hR (l, r) (List.mem_of_getElem? hlr)
    split_ifs at h
    · exact replaceAt_sound h h1
    · exact replaceAt_sound h h1.symm

theorem runSteps_sound {R : List (List ℕ × List ℕ)} (hR : Valid a b R) (t : List Step) :
    ∀ {w w' : List ℕ}, runSteps R w t = some w' → ev a b w = ev a b w' := by
  induction t with
  | nil => intro w w' h; rw [Option.some.inj h]
  | cons s t ih =>
    intro w w' h
    unfold runSteps at h
    split at h
    · cases h
    · rename_i v hv
      exact (applyStep_sound hR hv).trans (ih h)

theorem build_sound (D : List (List ℕ × List Step)) :
    ∀ {R R' : List (List ℕ × List ℕ)}, Valid a b R → build R D = some R' → Valid a b R' := by
  induction D with
  | nil => intro R R' hR h; rwa [← Option.some.inj h]
  | cons d D ih =>
    obtain ⟨l, t⟩ := d
    intro R R' hR h
    unfold build at h
    split at h
    · cases h
    · rename_i r hr
      refine ih ?_ h
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hR e he
      · rw [List.mem_singleton.1 he]
        exact runSteps_sound hR t hr

end words

/-! ### The torus with one hole -/

abbrev Phi : Monodromy (FreeGroup (Fin 2)) Empty := twistX * twistY

abbrev Bk (n : ℕ) : Type := (Phi ^ n).bookGroup

abbrev mk (n : ℕ) : FreeGroup (Fin 2) →* Bk n := QuotientGroup.mk' _

theorem twistX_x : twistX.aut x = x := by
  change FreeGroup.lift ![x, y * x] x = x
  simp

theorem twistX_y : twistX.aut y = y * x := by
  change FreeGroup.lift ![x, y * x] y = y * x
  simp

theorem twistY_x : twistY.aut x = x * y⁻¹ := by
  change FreeGroup.lift ![x * y⁻¹, y] x = x * y⁻¹
  simp

theorem twistY_y : twistY.aut y = y := by
  change FreeGroup.lift ![x * y⁻¹, y] y = y
  simp

theorem mul_aut {F J : Type} [Group F] (f g : Monodromy F J) (w : F) : (f * g).aut w = f.aut (g.aut w) := rfl

theorem Phi_x : Phi.aut x = y⁻¹ := by
  rw [mul_aut, twistY_x, map_mul, map_inv, twistX_x, twistX_y]; group

theorem Phi_y : Phi.aut y = y * x := by
  rw [mul_aut, twistY_y, twistX_y]

/-- The images of `x` under the powers of the monodromy. -/
def orb (k : ℕ) : FreeGroup (Fin 2) := (Phi ^ k).aut x

theorem orb_zero : orb 0 = x := rfl

theorem aut_y (k : ℕ) : (Phi ^ k).aut y = (orb (k + 1))⁻¹ := by
  rw [orb, pow_succ, mul_aut, Phi_x, map_inv, inv_inv]

theorem orb_one : orb 1 = y⁻¹ := by rw [orb, pow_one, Phi_x]

theorem orb_add_two (k : ℕ) : orb (k + 2) = (orb k)⁻¹ * orb (k + 1) := by
  have h : orb (k + 2) = (Phi ^ (k + 1)).aut (Phi.aut x) := by rw [orb, pow_succ, mul_aut]
  rw [h, Phi_x, map_inv, pow_succ, mul_aut, Phi_y, map_mul, aut_y, mul_inv_rev, inv_inv]
  rfl

theorem seq_six {G : Type*} [Group G] (o : ℕ → G) (h : ∀ k, o (k + 2) = (o k)⁻¹ * o (k + 1)) :
    o 6 = ⁅(o 1)⁻¹, o 0⁆ * o 0 * ⁅(o 1)⁻¹, o 0⁆⁻¹ ∧ (o 7)⁻¹ = ⁅(o 1)⁻¹, o 0⁆ * (o 1)⁻¹ * ⁅(o 1)⁻¹, o 0⁆⁻¹ := by
  have h2 : o 2 = (o 0)⁻¹ * o 1 := h 0
  have h3 : o 3 = (o 1)⁻¹ * o 2 := h 1
  have h4 : o 4 = (o 2)⁻¹ * o 3 := h 2
  have h5 : o 5 = (o 3)⁻¹ * o 4 := h 3
  have h6 : o 6 = (o 4)⁻¹ * o 5 := h 4
  have h7 : o 7 = (o 5)⁻¹ * o 6 := h 5
  constructor
  · rw [h6, h5, h4, h3, h2, commutatorElement_def]; group
  · rw [h7, h6, h5, h4, h3, h2, commutatorElement_def]; group

/-- The words for `orb`. -/
def orbWord : ℕ → List ℕ
  | 0 => [0]
  | 1 => [3]
  | k + 2 => (orbWord k).reverse.map (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) ++ orbWord (k + 1)

theorem ev_invWord {G : Type*} [Group G] (a b : G) (w : List ℕ) :
    ev a b (w.reverse.map (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2)) = (ev a b w)⁻¹ := by
  induction w with
  | nil => simp [ev]
  | cons i w ih =>
    rw [List.reverse_cons, List.map_append, ev_append, ih, ← List.singleton_append (x := i) (l := w), ev_append, mul_inv_rev]
    congr 1
    rcases i with _ | _ | _ | i <;> simp [ev, letter]

theorem ev_orbWord : ∀ k, ev x y (orbWord k) = orb k
  | 0 => by simp [orbWord, ev, letter, orb_zero]
  | 1 => by simp [orbWord, ev, letter, orb_one]
  | k + 2 => by rw [orbWord, ev_append, ev_invWord, ev_orbWord k, ev_orbWord (k + 1), orb_add_two]

theorem mk_aut (n : ℕ) (w : FreeGroup (Fin 2)) : mk n ((Phi ^ n).aut w) = mk n w := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Or.inl ⟨w, rfl⟩))

theorem rel0 (n : ℕ) : mk n (orb n) = mk n x := mk_aut n x

theorem rel1 (n : ℕ) : mk n (orb (n + 1)) = mk n y⁻¹ := by
  rw [← mk_aut n y⁻¹, map_inv (Phi ^ n).aut, aut_y, inv_inv]

theorem exists_lift {T : Type*} [Group T] (n : ℕ) (g : FreeGroup (Fin 2) →* T) (h0 : g (orb n) = g x)
    (h1 : g (orb (n + 1)) = g y⁻¹) : ∃ gb : Bk n →* T, ∀ w, gb (mk n w) = g w := by
  have h : g.comp (Phi ^ n).aut.toMonoidHom = g := by
    ext i
    fin_cases i
    · exact h0
    · change g ((Phi ^ n).aut y) = g y
      rw [aut_y, map_inv, h1, map_inv, inv_inv]
  refine ⟨QuotientGroup.lift _ g ?_, fun w => rfl⟩
  intro z hz
  have h2 : Subgroup.normalClosure (Phi ^ n).relators ≤ g.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (⟨w, rfl⟩ | ⟨j, _⟩)
    · change g ((Phi ^ n).aut w * w⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact DFunLike.congr_fun h w
    · exact j.elim
  exact h2 hz

theorem iso_of_section {T : Type*} [Group T] (n : ℕ) (g : FreeGroup (Fin 2) →* T) (h0 : g (orb n) = g x)
    (h1 : g (orb (n + 1)) = g y⁻¹) (σ : T → Bk n) (s1 : σ 1 = 1) (sx : ∀ t, σ t * mk n x = σ (t * g x))
    (sy : ∀ t, σ t * mk n y = σ (t * g y)) (gs : ∀ gb : Bk n →* T, (∀ w, gb (mk n w) = g w) → ∀ t, gb (σ t) = t) :
    Nonempty (Bk n ≃* T) := by
  obtain ⟨gb, hgb⟩ := exists_lift n g h0 h1
  have hs := gs gb hgb
  have key : ∀ w : FreeGroup (Fin 2), ∀ t, σ t * mk n w = σ (t * g w) := by
    intro w
    have hof : ∀ i : Fin 2, ∀ t, σ t * mk n (FreeGroup.of i) = σ (t * g (FreeGroup.of i)) := by
      intro i
      fin_cases i
      · exact sx
      · exact sy
    induction w using FreeGroup.induction_on with
    | C1 => intro t; rw [map_one, map_one, mul_one, mul_one]
    | of i => exact hof i
    | inv_of i _ =>
      intro t
      rw [map_inv, map_inv, mul_inv_eq_iff_eq_mul, hof i, inv_mul_cancel_right]
    | mul u v hu hv => intro t; rw [map_mul, map_mul, ← mul_assoc, hu, hv, mul_assoc]
  have key' : ∀ q : Bk n, q = σ (gb q) := by
    intro q
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ q
    have := key w 1
    rw [s1, one_mul, one_mul] at this
    rw [hgb]; exact this
  refine ⟨MulEquiv.ofBijective gb ⟨fun p q hpq => ?_, fun t => ⟨σ t, hs t⟩⟩⟩
  rw [key' p, key' q, hpq]

/-- The six rules which hold by definition. -/
def baseRules (n : ℕ) : List (List ℕ × List ℕ) :=
  [([0, 1], []), ([1, 0], []), ([2, 3], []), ([3, 2], []), (orbWord n, [0]), (orbWord (n + 1), [3])]

theorem base_valid (n : ℕ) : Valid (mk n x) (mk n y) (baseRules n) := by
  intro e he
  simp only [baseRules, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [ev, letter]
  · simp [ev, letter]
  · simp [ev, letter]
  · simp [ev, letter]
  · change ev (mk n x) (mk n y) (orbWord n) = ev (mk n x) (mk n y) [0]
    rw [← ev_map, ev_orbWord, rel0, ev_single]; rfl
  · change ev (mk n x) (mk n y) (orbWord (n + 1)) = ev (mk n x) (mk n y) [3]
    rw [← ev_map, ev_orbWord, rel1, ev_single, map_inv]; rfl

theorem iso_of_cert {T : Type*} [Group T] (n : ℕ) (A B : T) (hA : ev A B (orbWord n) = A)
    (hB : ev A B (orbWord (n + 1)) = B⁻¹) (D : List (List ℕ × List Step)) (R : List (List ℕ × List ℕ))
    (hR : build (baseRules n) D = some R) (s : T → List ℕ) (s1 : s 1 = [])
    (sa : ∀ t, ∃ tr, runSteps R (s t ++ [0]) tr = some (s (t * A)))
    (sb : ∀ t, ∃ tr, runSteps R (s t ++ [2]) tr = some (s (t * B))) (hs : ∀ t, ev A B (s t) = t) :
    Nonempty (Bk n ≃* T) := by
  have hV := build_sound D (base_valid n) hR
  have gx : FreeGroup.lift ![A, B] x = A := by simp
  have gy : FreeGroup.lift ![A, B] y = B := by simp
  refine iso_of_section n (FreeGroup.lift ![A, B]) ?_ ?_ (fun t => ev (mk n x) (mk n y) (s t)) ?_ ?_ ?_ ?_
  · rw [← ev_orbWord, ev_map, gx, gy, hA]
  · rw [← ev_orbWord, ev_map, map_inv, gx, gy, hB]
  · change ev _ _ (s 1) = 1
    rw [s1, ev_nil]
  · intro t
    obtain ⟨tr, h⟩ := sa t
    have := runSteps_sound hV tr h
    rw [ev_append, ev_single] at this
    rw [gx]; exact this
  · intro t
    obtain ⟨tr, h⟩ := sb t
    have := runSteps_sound hV tr h
    rw [ev_append, ev_single] at this
    rw [gy]; exact this
  · intro gb hgb t
    rw [ev_map, hgb, hgb, gx, gy, hs]

def row (tab : List (ℕ × List ℕ × List Step × List Step)) (c : ℕ) : List ℕ × List Step × List Step :=
  match tab with
  | [] => ([], [], [])
  | e :: tab => if e.1 = c then e.2 else row tab c

def data2 : List (List ℕ × List Step) := [
  ([1,3], [(4,true,0)]), ([2,0], [(6,false,1),(5,true,0)]), ([0,0], [(6,false,1),(0,true,0)]), ([3,3], [(7,false,1),(3,true,0)]),
  ([0,2], [(6,false,0),(3,true,1)]), ([1,1], [(10,false,1),(1,true,0)]), ([0,3], [(6,false,0),(9,true,1),(1,true,0)]),
  ([3], [(1,false,0),(12,true,1)]), ([2], [(11,false,0),(13,false,1),(6,true,0)])]

def rules2 : List (List ℕ × List ℕ) := [
  ([0,1], []), ([1,0], []), ([2,3], []), ([3,2], []), ([1,3], [0]), ([2,1,3], [3]), ([1,3], [0]), ([2,0], [3]), ([0,0], [3]), ([3,3], [0]),
  ([0,2], [1]), ([1,1], [2]), ([0,3], []), ([3], [1]), ([2], [0])]

def tab2 : List (ℕ × List ℕ × List Step × List Step) := [
  (0, [], [], [(14,true,0)]), (1, [0], [(8,true,0),(13,true,0)], [(14,true,1),(8,true,0),(13,true,0)]),
  (2, [1], [(1,true,0)], [(14,true,1),(1,true,0)])]

def data3 : List (List ℕ × List Step) := [
  ([2,1,3], [(4,true,0)]), ([2,0,0], [(6,false,2),(5,true,0)]), ([3,0], [(6,false,1),(3,true,0)]), ([1,3,1], [(8,false,0),(0,true,1)]),
  ([3,1], [(0,false,0),(9,true,1)]), ([3,3], [(7,false,1),(3,true,0)]), ([0,0,2], [(11,false,0),(3,true,1)]),
  ([1,1,3], [(8,false,1),(8,false,0),(11,false,1),(11,true,0)]), ([1,3], [(12,false,1),(1,true,0)]),
  ([0,0,3], [(13,false,0),(14,true,1),(1,true,0)]), ([0,2,2], [(14,false,0),(8,false,0),(14,false,1),(10,true,0),(11,true,1)]),
  ([0,0,0], [(16,false,0),(14,false,0),(3,true,1)]), ([0,2,0], [(14,false,0),(8,true,1),(14,true,1),(1,true,0)]), ([1,2], [(15,false,1),(1,true,0)]),
  ([2,2], [(1,false,0),(16,true,1),(1,true,0)]), ([2,0], [(1,false,0),(18,true,1),(19,true,0)])]

def rules3 : List (List ℕ × List ℕ) := [
  ([0,1], []), ([1,0], []), ([2,3], []), ([3,2], []), ([2,1,3], [0]), ([2,0,2,1,3], [3]), ([2,1,3], [0]), ([2,0,0], [3]), ([3,0], [1,3]),
  ([1,3,1], [3]), ([3,1], [0,3]), ([3,3], [0,0]), ([0,0,2], [3]), ([1,1,3], [0,0,3]), ([1,3], [0,2]), ([0,0,3], [2]), ([0,2,2], [0,0,0]),
  ([0,0,0], [1]), ([0,2,0], [2]), ([1,2], [0,3]), ([2,2], [0,0]), ([2,0], [0,3])]

def tab3 : List (ℕ × List ℕ × List Step × List Step) := [
  (0, [], [], []), (1, [0], [], []), (2, [0,0], [(17,true,0)], [(12,true,0)]), (3, [1], [(1,true,0)], [(19,true,0)]),
  (4, [2], [(21,true,0)], [(20,true,0)]), (5, [0,3], [(8,true,1),(0,true,0)], [(3,true,1)]), (6, [3], [(8,true,0),(14,true,0)], [(3,true,0)]),
  (7, [0,2], [(21,true,1),(15,true,0)], [(20,true,1),(17,true,0)])]

def data4 : List (List ℕ × List Step) := [
  ([2,0,2,1,3], [(4,true,0)]), ([2,0,0,2,1,3], [(3,false,2),(5,true,0)]), ([0,2,1,3], [(3,false,0),(6,true,1)]),
  ([2,0,3,0], [(8,false,2),(7,true,0)]), ([2,1,3], [(1,false,0),(8,true,1)]), ([1,3,0,2], [(10,false,0),(3,true,2)]),
  ([3,0,2], [(0,false,0),(11,true,1)]), ([2,0,2,1], [(12,false,1),(2,true,0)]), ([0,3,0], [(3,false,0),(9,true,1)]),
  ([1,3,3], [(14,false,1),(1,true,0)]), ([3,3,1], [(14,false,0),(0,true,2)]), ([2,0,3], [(16,false,1),(2,true,0)]),
  ([0,2,1], [(12,false,0),(15,false,0),(3,true,2)]), ([1,3,0], [(10,false,0),(18,false,1),(13,true,0)]), ([0,0,2], [(19,false,1),(0,true,0)]),
  ([1,1,3], [(18,false,1),(1,true,0)]), ([3,1,2], [(17,false,0),(3,true,2)]), ([2,2,0], [(22,false,1),(2,true,0)]),
  ([3,0,3], [(20,false,0),(2,true,2)]), ([2,0,0], [(24,false,1),(2,true,0)]), ([2,1,2], [(21,false,0),(3,true,2)]),
  ([3,1,1], [(26,false,1),(3,true,0)]), ([1,2,1], [(23,false,0),(0,true,2)]), ([0,2,2], [(28,false,1),(0,true,0)]),
  ([0,3,1], [(25,false,0),(0,true,2)]), ([1,2,0], [(30,false,1),(1,true,0)]), ([0,2,0,2], [(19,false,0),(10,false,0),(12,true,2),(1,true,1)]),
  ([2,0,2], [(19,false,1),(10,true,0),(19,true,0)]), ([3,0,0], [(20,false,0),(33,false,1),(32,true,0)]), ([2,2,1,1], [(34,false,0),(0,true,2)]),
  ([3,3,0], [(35,false,1),(3,true,0)]), ([2,1,1,1], [(36,false,0),(0,true,2)]), ([3,3,3], [(37,false,1),(3,true,0)]),
  ([1,1,1,2], [(38,false,0),(3,true,2)]), ([1,1,2], [(0,false,0),(39,true,1)]),
  ([3,1,3], [(17,false,0),(40,false,1),(27,false,2),(10,true,0),(19,true,0),(18,true,0)]),
  ([1,1,1,1], [(26,false,0),(36,false,2),(10,true,0),(19,true,0),(2,true,1)]), ([1,1,1], [(0,false,0),(42,true,1)]),
  ([0,0,0,0], [(43,false,1),(0,true,0)]), ([1,2,2], [(27,false,0),(17,false,0),(22,true,2),(33,true,0),(25,true,1)]),
  ([2,2,2], [(28,false,1),(26,true,0),(43,true,0)])]

def rules4 : List (List ℕ × List ℕ) := [
  ([0,1], []), ([1,0], []), ([2,3], []), ([3,2], []), ([2,0,2,1,3], [0]), ([2,0,3,2,0,2,1,3], [3]), ([2,0,2,1,3], [0]), ([2,0,0,2,1,3], [3]),
  ([0,2,1,3], [3,0]), ([2,0,3,0], [3]), ([2,1,3], [1,3,0]), ([1,3,0,2], [2,1]), ([3,0,2], [0,2,1]), ([2,0,2,1], [0,2]), ([0,3,0], [3,3]),
  ([1,3,3], [3,0]), ([3,3,1], [0,3]), ([2,0,3], [3,1]), ([0,2,1], [1,3]), ([1,3,0], [0,2]), ([0,0,2], [3,0]), ([1,1,3], [2,1]), ([3,1,2], [2,0]),
  ([2,2,0], [1,2]), ([3,0,3], [0,0]), ([2,0,0], [0,3]), ([2,1,2], [1,1]), ([3,1,1], [1,2]), ([1,2,1], [2,2]), ([0,2,2], [2,1]), ([0,3,1], [2,0]),
  ([1,2,0], [3,1]), ([0,2,0,2], [2,2,1]), ([2,0,2], [0,2,0]), ([3,0,0], [2,2,1]), ([2,2,1,1], [3,0]), ([3,3,0], [2,1,1]), ([2,1,1,1], [3,3]),
  ([3,3,3], [1,1,1]), ([1,1,1,2], [3,3]), ([1,1,2], [0,3,3]), ([3,1,3], [1,3,1]), ([1,1,1,1], [0,0]), ([1,1,1], [0,0,0]), ([0,0,0,0], [1,1]),
  ([1,2,2], [0,0,3]), ([2,2,2], [0,0,0])]

def tab4 : List (ℕ × List ℕ × List Step × List Step) := [
  (15, [1,3,1], [(1,true,2)], [(22,true,1),(31,true,0)]), (16, [0], [], []), (17, [2,2], [(23,true,0)], [(46,true,0)]),
  (21, [0,2,0], [(25,true,1)], [(33,true,1),(20,true,0),(34,true,0)]), (22, [3], [], [(3,true,0)]), (23, [1,1], [(1,true,1)], [(40,true,0)]),
  (28, [], [], []), (31, [2,2,1], [(1,true,2)], [(26,true,1)]), (34, [0,3,3], [(36,true,1),(18,true,0)], [(3,true,2)]),
  (37, [2,1,1], [(1,true,2)], [(40,true,1),(17,true,0),(41,true,0)]), (41, [0,3], [(14,true,0)], [(3,true,1)]), (42, [2], [], []),
  (46, [0,0,3], [(14,true,1)], [(3,true,2)]), (48, [1], [(1,true,0)], []), (53, [3,0], [(34,true,0)], [(12,true,0),(18,true,0)]),
  (56, [0,0,0], [(44,true,0)], [(20,true,1),(14,true,0)]), (59, [0,2], [], [(29,true,0)]), (62, [3,1], [(1,true,1)], [(22,true,0)]),
  (65, [1,3], [(19,true,0)], [(3,true,1)]), (67, [1,2], [(31,true,0)], [(45,true,0)]), (69, [0,0], [], [(20,true,0)]),
  (74, [2,0], [(25,true,0)], [(33,true,0)]), (75, [3,3], [(36,true,0)], [(3,true,1)]), (79, [2,1], [(1,true,1)], [(26,true,0)])]

def data5 : List (List ℕ × List Step) := [
  ([2,0,0,2,1,3], [(3,false,2),(4,true,0)]), ([2,0,3,0,2,1,3], [(3,false,3),(1,false,3),(3,false,4),(5,true,0)]),
  ([0,0,2,1,3], [(3,false,0),(6,true,1)]), ([0,2,1,3], [(1,false,0),(8,true,1)]), ([2,0,3,1,3,0], [(9,false,3),(7,true,0)]),
  ([1,1,3,0], [(9,false,1),(1,true,0)]), ([1,3,0,2], [(9,false,0),(3,true,3)]), ([0,0,2,1], [(12,false,1),(0,true,0)]),
  ([2,1,3,1], [(11,false,0),(0,true,3)]), ([3,1,1,3], [(14,false,1),(3,true,0)]), ([3,0,2,0], [(13,false,0),(1,true,3)]),
  ([2,0,0,2], [(16,false,1),(2,true,0)]), ([1,3,1,2], [(15,false,0),(3,true,3)]), ([0,3,1,1], [(18,false,1),(0,true,0)]),
  ([0,2,0,3], [(17,false,0),(2,true,3)]), ([1,2,0,0], [(20,false,1),(1,true,0)]), ([3,1,2,0], [(19,false,0),(1,true,3)]),
  ([2,0,3,1], [(22,false,1),(2,true,0)]), ([1,2,0,3,0], [(23,false,0),(10,true,0)]), ([2,0,3,0], [(0,false,0),(24,true,1)]),
  ([3,0,3], [(25,false,1),(3,true,0)]), ([0,3,0,2], [(26,false,0),(3,true,2)]), ([3,0,2], [(1,false,0),(27,true,1)]),
  ([2,1,3], [(11,false,0),(28,false,1),(12,true,0)]), ([0,2,1,1], [(29,false,0),(14,true,0)]), ([1,3,0,0], [(28,false,0),(16,true,0)]),
  ([0,2,1,2], [(29,false,0),(3,true,2)]), ([0,0,0,2], [(31,false,1),(0,true,0)]), ([1,1,1,3], [(30,false,1),(1,true,0)]),
  ([2,1,2], [(1,false,0),(32,true,1)]), ([2,0,3], [(0,false,3),(25,true,0)]), ([0,0,3,1], [(36,false,1),(20,true,0)]),
  ([3,1,2], [(19,false,0),(36,false,0),(23,true,0)]), ([1,1,2,0], [(38,false,1),(18,true,0)]), ([0,3,0,0,2], [(26,false,0),(28,true,2),(0,true,1)]),
  ([3,1,3,0], [(28,false,1),(13,false,1),(29,false,2),(28,true,0),(0,true,2)]),
  ([2,0,2,1], [(29,false,1),(11,false,1),(28,false,2),(29,true,0),(1,true,2)]), ([3,0,0,3], [(33,false,0),(2,true,3)]),
  ([2,0,0,0], [(43,false,1),(2,true,0)]), ([2,1,1,2], [(34,false,0),(3,true,3)]), ([3,1,1,1], [(45,false,1),(3,true,0)]),
  ([1,2,1,1,3], [(35,false,0),(29,true,2),(1,true,1)]), ([1,2,0,2], [(38,false,0),(19,false,0),(36,false,0),(38,true,2),(0,true,1)]),
  ([0,2,2,0], [(48,false,1),(0,true,0)]), ([0,3,1,3], [(36,false,0),(21,false,0),(38,false,0),(36,true,2),(1,true,1)]),
  ([1,3,3,1], [(50,false,1),(1,true,0)]), ([2,1,1,3], [(0,false,0),(47,true,1)]), ([3,0,0,2], [(1,false,0),(40,true,1)]),
  ([1,3,1,1,2], [(15,false,0),(38,true,3),(46,true,0)]), ([3,1,1,2], [(0,false,0),(54,true,1),(0,true,0)]),
  ([0,2,0,0,3], [(17,false,0),(36,true,3),(44,true,0)]), ([2,0,0,3], [(1,false,0),(56,true,1),(1,true,0)]),
  ([0,3,3,0], [(0,false,2),(26,false,0),(41,true,2),(0,true,1)]), ([1,3,3,3], [(58,false,1),(1,true,0)]), ([3,3,3,1], [(58,false,0),(0,true,3)]),
  ([0,0,3,0,0], [(26,false,1),(26,false,0),(58,true,1)]), ([1,3,3,0,0], [(53,false,0),(17,false,2),(28,true,0),(31,true,0)]),
  ([0,0,2,2,1], [(31,false,0),(28,false,0),(42,true,2),(53,true,0),(28,true,2),(41,true,1)]), ([3,0,0,0,3], [(44,false,2),(28,true,0),(31,true,0)]),
  ([1,1,3,1,3], [(30,false,0),(29,false,0),(15,true,2),(52,true,0)]),
  ([1,1,3,3,0], [(30,false,0),(29,false,0),(41,true,2),(52,true,0),(29,true,2),(42,true,1)]), ([2,1,1,1,2], [(46,false,2),(29,true,0),(30,true,0)]),
  ([1,2,2,1], [(1,false,2),(35,false,0),(42,true,2),(1,true,1)]), ([0,2,2,2], [(68,false,1),(0,true,0)]), ([2,2,2,0], [(68,false,0),(1,true,3)]),
  ([1,1,2,1,1], [(35,false,1),(35,false,0),(68,true,1)]), ([2,2,0,2,0], [(48,false,0),(38,false,0),(70,true,2),(55,true,0)]),
  ([3,1,3,1,3], [(51,false,2),(15,true,0)]), ([1,1,2,2,0,0], [(55,false,1),(38,false,3),(73,false,0),(3,true,4)]),
  ([1,2,2,0,0], [(0,false,0),(74,true,1),(50,true,0)]), ([3,1,3,3,0], [(59,false,2),(15,true,0)]), ([2,0,2,0,2], [(49,false,2),(17,true,0)]),
  ([2,0,2,2,1], [(69,false,2),(17,true,0)]), ([0,3,0,0,0,0,3], [(26,false,0),(64,true,2),(33,true,1)]),
  ([3,3,1,3,3], [(0,false,1),(76,false,2),(26,true,0),(0,true,2)]), ([2,0,2,0,0], [(1,false,1),(64,false,2),(29,true,0),(1,true,2),(57,true,1)]),
  ([3,0,0,0,0,0], [(33,false,0),(44,true,3)]), ([3,3,3,3,3], [(61,false,0),(44,false,0),(82,false,1),(2,true,0)]),
  ([0,0,0,0,3,3,1], [(57,false,3),(33,true,0)]), ([2,1,1,1,1,1], [(34,false,0),(46,true,3)]),
  ([2,2,2,2,2], [(71,false,0),(46,false,0),(85,false,1),(3,true,0)]), ([1,1,1,1,2,2,0], [(55,false,3),(34,true,0)]),
  ([1,2,1,1,1,1,2], [(35,false,0),(67,true,2),(34,true,1)]), ([2,2,0,2,2], [(1,false,1),(78,false,2),(35,true,0),(1,true,2)]),
  ([1,1,1,2,2,2,1], [(89,false,2),(72,false,1),(55,false,0),(72,false,2),(38,true,0),(48,true,0),(17,true,1),(81,true,0)]),
  ([3,0,0,0,0,3,0], [(26,false,4),(64,true,0),(44,true,2)]), ([1,1,2,2,2,1], [(0,false,0),(90,true,1)]),
  ([3,0,0,0,0,3], [(84,false,0),(92,false,1),(0,true,0)]), ([3,3,0,0,0,0], [(79,false,0),(93,true,1),(0,true,0)]),
  ([0,0,0,0,3,3], [(91,false,0),(93,true,0),(1,true,4)]), ([1,1,2,2,2], [(95,false,1),(1,true,0)]), ([0,0,0,3,3,3], [(96,false,0),(2,true,4)]),
  ([1,1,1,2,2], [(97,false,1),(1,true,0)]), ([2,1,1,1,1,2], [(87,false,0),(98,true,1),(1,true,0)]),
  ([2,2,1,1,1,1], [(88,false,0),(99,true,1),(1,true,0)]), ([0,0,3,3,3,3], [(98,false,0),(2,true,4)]), ([1,1,1,1,2], [(101,false,1),(1,true,0)]),
  ([0,0,0,0,0,0], [(83,false,1),(102,false,0),(2,true,4)]), ([1,1,1,1,1], [(103,false,1),(1,true,0)]),
  ([1,2,2,2,2], [(71,false,1),(35,false,2),(35,false,1),(35,false,0),(93,false,1),(2,true,0)]), ([3,0,0,0,0], [(2,false,0),(94,true,1)]),
  ([2,2,2,2,1,1], [(106,false,0),(0,true,4)]), ([3,3,3,3,0], [(100,false,1),(3,true,0)]), ([3,3,0,0,0], [(107,false,1),(3,true,0)]),
  ([2,2,2,1,1,1], [(109,false,0),(0,true,4)]), ([3,3,3,0,0], [(110,false,1),(3,true,0)]),
  ([1,2,1,1,1,1], [(35,false,0),(35,false,1),(35,false,2),(69,false,1),(106,false,2),(36,true,0),(1,true,2)]),
  ([0,0,0,3,3,1,3], [(96,false,0),(29,true,4),(42,true,3),(39,true,0),(55,true,0)]),
  ([0,0,0,0,3,0], [(26,false,3),(26,false,2),(26,false,1),(60,false,2),(102,false,0),(29,true,4),(1,true,3)]),
  ([1,1,2,2,0,2], [(113,false,1),(1,true,0)])]

def rules5 : List (List ℕ × List ℕ) := [
  ([0,1], []), ([1,0], []), ([2,3], []), ([3,2], []), ([2,0,3,2,0,2,1,3], [0]), ([2,0,3,1,3,2,0,3,2,0,2,1,3], [3]), ([2,0,0,2,1,3], [0]),
  ([2,0,3,0,2,1,3], [3]), ([0,0,2,1,3], [3,0]), ([0,2,1,3], [1,3,0]), ([2,0,3,1,3,0], [3]), ([1,1,3,0], [2,1,3]), ([1,3,0,2], [0,2,1]),
  ([0,0,2,1], [3,0,2]), ([2,1,3,1], [1,1,3]), ([3,1,1,3], [1,3,1]), ([3,0,2,0], [0,0,2]), ([2,0,0,2], [0,2,0]), ([1,3,1,2], [3,1,1]),
  ([0,3,1,1], [3,1,2]), ([0,2,0,3], [2,0,0]), ([1,2,0,0], [2,0,3]), ([3,1,2,0], [0,3,1]), ([2,0,3,1], [1,2,0]), ([1,2,0,3,0], [3]),
  ([2,0,3,0], [0,3]), ([3,0,3], [0,3,0]), ([0,3,0,2], [3,0]), ([3,0,2], [1,3,0]), ([2,1,3], [0,2,1]), ([0,2,1,1], [1,1,3]), ([1,3,0,0], [0,0,2]),
  ([0,2,1,2], [2,1]), ([0,0,0,2], [3,0,0]), ([1,1,1,3], [2,1,1]), ([2,1,2], [1,2,1]), ([2,0,3], [0,3,1]), ([0,0,3,1], [2,0,0]), ([3,1,2], [1,2,0]),
  ([1,1,2,0], [3,1,1]), ([0,3,0,0,2], [3,3,0]), ([3,1,3,0], [1,3,3]), ([2,0,2,1], [0,2,2]), ([3,0,0,3], [0,0,0]), ([2,0,0,0], [0,0,3]),
  ([2,1,1,2], [1,1,1]), ([3,1,1,1], [1,1,2]), ([1,2,1,1,3], [2,2,1]), ([1,2,0,2], [2,2,0]), ([0,2,2,0], [2,0,2]), ([0,3,1,3], [3,3,1]),
  ([1,3,3,1], [3,1,3]), ([2,1,1,3], [0,2,2,1]), ([3,0,0,2], [1,3,3,0]), ([1,3,1,1,2], [1,1,2,2,0]), ([3,1,1,2], [1,2,2,0]),
  ([0,2,0,0,3], [0,0,3,3,1]), ([2,0,0,3], [0,3,3,1]), ([0,3,3,0], [3,3,3]), ([1,3,3,3], [3,3,0]), ([3,3,3,1], [0,3,3]), ([0,0,3,0,0], [3,3,3,3]),
  ([1,3,3,0,0], [0,0,2,0,2]), ([0,0,2,2,1], [1,1,3,3]), ([3,0,0,0,3], [0,0,2,0,0]), ([1,1,3,1,3], [0,2,2,1,1]), ([1,1,3,3,0], [0,0,2,2]),
  ([2,1,1,1,2], [1,1,3,1,1]), ([1,2,2,1], [2,2,2]), ([0,2,2,2], [2,2,1]), ([2,2,2,0], [1,2,2]), ([1,1,2,1,1], [2,2,2,2]), ([2,2,0,2,0], [1,2,2,0,2]),
  ([3,1,3,1,3], [1,3,1,3,1]), ([1,1,2,2,0,0], [3,1,3,1]), ([1,2,2,0,0], [3,3,1,1]), ([3,1,3,3,0], [1,3,1,3,3]), ([2,0,2,0,2], [0,2,0,2,0]),
  ([2,0,2,2,1], [0,2,0,2,2]), ([0,3,0,0,0,0,3], [3,3,0,0,0,0]), ([3,3,1,3,3], [0,3,3,3,0]), ([2,0,2,0,0], [0,0,3,3,1]),
  ([3,0,0,0,0,0], [0,0,0,0,0,3]), ([3,3,3,3,3], [0,0,0,0,0]), ([0,0,0,0,3,3,1], [3,0,0,0,0,3]), ([2,1,1,1,1,1], [1,1,1,1,1,2]),
  ([2,2,2,2,2], [1,1,1,1,1]), ([1,1,1,1,2,2,0], [2,1,1,1,1,2]), ([1,2,1,1,1,1,2], [2,2,1,1,1,1]), ([2,2,0,2,2], [1,2,2,2,1]),
  ([1,1,1,2,2,2,1], [0,0,3,3,1]), ([3,0,0,0,0,3,0], [0,0,0,0,3,3]), ([1,1,2,2,2,1], [0,0,0,3,3,1]), ([3,0,0,0,0,3], [1,2,2,2,1]),
  ([3,3,0,0,0,0], [2,2,2,1]), ([0,0,0,0,3,3], [1,2,2,2]), ([1,1,2,2,2], [0,0,0,3,3]), ([0,0,0,3,3,3], [1,1,2,2]), ([1,1,1,2,2], [0,0,3,3,3]),
  ([2,1,1,1,1,2], [0,3,3,3,0]), ([2,2,1,1,1,1], [3,3,3,0]), ([0,0,3,3,3,3], [1,1,1,2]), ([1,1,1,1,2], [0,3,3,3,3]), ([0,0,0,0,0,0], [1,1,1,1]),
  ([1,1,1,1,1], [0,0,0,0,0]), ([1,2,2,2,2], [0,0,0,0,3]), ([3,0,0,0,0], [2,2,2,2,1]), ([2,2,2,2,1,1], [3,0,0,0]), ([3,3,3,3,0], [2,1,1,1,1]),
  ([3,3,0,0,0], [2,2,2,1,1]), ([2,2,2,1,1,1], [3,3,0,0]), ([3,3,3,0,0], [2,2,1,1,1]), ([1,2,1,1,1,1], [0,3,0,0,0]), ([0,0,0,3,3,1,3], [1,2,2,0,2]),
  ([0,0,0,0,3,0], [1,1,1,2,1]), ([1,1,2,2,0,2], [0,0,3,3,1,3])]

def tab5 : List (ℕ × List ℕ × List Step × List Step) := [
  (45, [0,0,3,3,1], [(1,true,4)], [(38,true,3),(37,true,0),(17,true,0)]), (46, [1,1,3,3], [(66,true,0)], [(3,true,3)]),
  (47, [1,1,1,2,1], [(1,true,4)], [(35,true,3),(102,true,0),(60,true,2),(26,true,1),(26,true,2)]), (48, [0], [], []),
  (49, [2,1,1,1], [(1,true,3)], [(67,true,0)]), (60, [2,0,2,2], [(49,true,1)], [(69,true,1)]), (61, [1,2], [], []),
  (62, [3,1,3,1], [(1,true,3)], [(38,true,2),(55,true,0),(75,true,0)]), (63, [3,3,3], [], [(3,true,2)]),
  (64, [3,0,0,0], [(106,true,0)], [(33,true,1)]), (90, [3,3,1,3], [(41,true,1)], [(3,true,3)]), (91, [3,1,1], [(1,true,2)], [(55,true,0)]),
  (92, [2,2], [], []), (93, [0,0,2,0,2,0], [(81,true,2),(95,true,0)], [(77,true,2),(33,true,0),(33,true,1),(109,true,0)]),
  (94, [0,3,0,0], [], [(53,true,1),(0,true,0)]), (105, [0,2,2,1,1], [(1,true,4)], [(45,true,2),(30,true,0)]),
  (106, [2,0,0], [(44,true,0)], [(17,true,0)]), (107, [1,1,1,1], [(1,true,3)], [(102,true,0)]),
  (108, [1,3,0], [(31,true,0)], [(28,true,1),(11,true,0),(29,true,0)]), (109, [0,0,0,3,3], [(58,true,2)], [(3,true,4)]), (126, [], [], []),
  (131, [2,1,1,1,1], [(1,true,4)], [(102,true,1),(36,true,0),(50,true,0),(80,true,0)]), (136, [2,0,2,0], [(81,true,0)], [(77,true,0)]),
  (141, [1,3,1,3], [(41,true,1)], [(3,true,3)]), (146, [0,0,0,0,3], [(114,true,0)], [(3,true,4)]),
  (151, [0,0,0,3,0], [(61,true,1)], [(28,true,3),(0,true,2)]), (157, [0,2], [], []), (163, [1,1,3,1,1], [(1,true,4)], [(55,true,2),(98,true,0)]),
  (169, [0,2,0,0], [(44,true,1)], [(17,true,1)]), (170, [1,1,3], [(11,true,0),(29,true,0)], [(3,true,2)]),
  (176, [0,2,2,1], [(1,true,3)], [(35,true,2),(35,true,1),(0,true,0)]), (183, [0,0,3,3,3], [], [(3,true,4)]), (185, [0,0,2], [], []),
  (192, [1,1,1], [(1,true,2)], []), (199, [0,0,3], [], [(3,true,2)]), (201, [0,3,3,1], [(1,true,3)], [(38,true,2),(38,true,1),(0,true,0)]),
  (209, [0,0,2,0,2,2], [(49,true,3),(49,true,1)], [(69,true,3),(69,true,1)]), (212, [1,1,2,2], [], [(96,true,0)]), (215, [3,0], [], [(28,true,0)]),
  (223, [1,2,1,1], [(1,true,3)], [(45,true,1)]), (226, [1,2,1,1,1], [(1,true,4)], [(67,true,1),(34,true,0)]),
  (230, [2,2,0,0], [(44,true,1),(57,true,0)], [(17,true,1)]), (239, [1,3,1,3,3], [(76,true,1),(65,true,0),(52,true,2),(78,true,1)], [(3,true,4)]),
  (243, [1,2,2,2], [(70,true,1)], [(105,true,0)]), (247, [3], [], [(3,true,0)]), (253, [3,0,0], [], [(53,true,0)]),
  (258, [0,2,0,2,2], [(49,true,2),(49,true,0)], [(69,true,2),(69,true,0)]), (263, [1,2,1], [(1,true,2)], [(35,true,1)]),
  (268, [1,1,2,2,0], [(75,true,1),(51,true,0)], [(115,true,0)]), (273, [0,3,3], [(58,true,0)], [(3,true,2)]),
  (278, [0,2,0,2,0], [(81,true,1)], [(77,true,1)]), (281, [2], [], []), (289, [1,3,1], [(1,true,2)], [(38,true,1),(39,true,0)]),
  (292, [0,3,3,3,0], [(111,true,1)], [(28,true,3),(41,true,2),(50,true,0)]), (295, [0,0,0,0], [], [(33,true,1)]), (303, [1,2,2], [], []),
  (309, [3,3,1,1], [(1,true,3)], [(55,true,1),(38,true,0),(48,true,0)]), (310, [3,3], [], [(3,true,1)]),
  (316, [3,3,0,0], [(109,true,0)], [(53,true,1),(76,true,0)]), (322, [2,2,2,1], [(1,true,3)], [(35,true,2),(35,true,1),(35,true,0)]),
  (328, [1,3,1,1], [(1,true,3)], [(55,true,1)]), (332, [0,3,3,3], [], [(3,true,3)]), (336, [0,0,0], [], [(33,true,0)]), (340, [0,2,0,2], [], []),
  (349, [2,1], [(1,true,1)], [(35,true,0)]), (353, [3,1,3,3], [(76,true,0)], [(3,true,3)]),
  (355, [0,3,0,0,0], [(106,true,1),(69,true,0),(35,true,1),(35,true,0)], [(33,true,2),(58,true,0)]),
  (362, [1,2,2,2,1], [(1,true,4)], [(35,true,3),(68,true,0)]), (369, [2,2,0], [], []), (371, [3,1], [(1,true,1)], [(38,true,0)]),
  (377, [1,1,2], [(39,true,0)], []), (382, [2,2,1], [(1,true,2)], [(35,true,1),(35,true,0)]), (387, [0,0,2,0,2], [], []),
  (392, [0,3,0], [], [(28,true,1),(0,true,0)]), (397, [0,3,3,1,3], [(41,true,2),(50,true,0)], [(3,true,4)]),
  (402, [2,2,0,2], [(72,true,0)], [(89,true,0)]), (409, [2,2,2,2,1], [(1,true,4)], [(35,true,3),(35,true,2),(35,true,1),(35,true,0),(112,true,0)]),
  (411, [3,3,3,0], [(111,true,0)], [(28,true,2),(41,true,1)]), (418, [3,1,3], [(41,true,0)], [(3,true,2)]),
  (420, [1,2,0], [(21,true,0),(36,true,0)], [(48,true,0)]), (427, [0,0,2,0], [], []), (431, [0,0,3,0], [(61,true,0)], [(28,true,2),(0,true,1)]),
  (435, [0,0,3,3,3,0], [(111,true,2),(63,true,0),(51,true,1)], [(28,true,4),(41,true,3),(37,true,0),(57,true,0)]), (444, [1,1], [(1,true,1)], []),
  (448, [0,2,2], [(49,true,0)], [(69,true,0)]), (452, [3,3,0], [], [(28,true,1),(41,true,0)]),
  (458, [3,3,1], [(1,true,2)], [(38,true,1),(38,true,0),(21,true,0),(36,true,0)]), (464, [1,2,2,0], [(75,true,0)], []),
  (465, [2,2,2], [(70,true,0)], []), (471, [2,2,2,1,1], [(1,true,4)], [(45,true,2)]),
  (477, [1,3,1,3,1], [(1,true,4)], [(38,true,3),(55,true,1),(75,true,1),(51,true,0)]), (480, [1], [(1,true,0)], []), (488, [2,0,2], [], []),
  (491, [0,0,2,0,0], [(44,true,2)], [(17,true,2),(33,true,0)]), (499, [3,3,3,3], [(108,true,0)], [(3,true,3)]),
  (504, [0,0,0,0,0], [(103,true,0)], [(33,true,2),(61,true,0)]), (509, [1,3], [], [(3,true,1)]),
  (514, [0,0,0,3,3,1], [(1,true,5)], [(38,true,4),(37,true,1),(17,true,1)]),
  (519, [0,2,2,1,1,1], [(1,true,5)], [(67,true,2),(30,true,0),(51,true,1)]), (524, [2,0], [], []),
  (529, [0,3,1], [(1,true,2)], [(38,true,1),(0,true,0)]), (533, [2,2,2,2], [(70,true,1),(35,true,0),(35,true,1)], [(86,true,0),(104,true,0)]),
  (537, [1,3,3], [], [(3,true,2)]), (541, [1,2,2,0,2], [(72,true,1),(115,true,0)], [(89,true,1),(96,true,0)]),
  (545, [2,2,1,1,1], [(1,true,4)], [(67,true,1),(52,true,0)]), (554, [2,2,1,1], [(1,true,3)], [(45,true,1)]), (557, [0,3], [], [(3,true,1)]),
  (560, [1,1,2,1], [(1,true,3)], [(35,true,2)]), (568, [1,3,3,0], [(62,true,0)], [(28,true,2),(41,true,1)]),
  (571, [0,0,3,3,1,3], [(41,true,3),(37,true,0),(57,true,0)], [(3,true,5)]), (579, [0,0,3,3], [(58,true,1)], [(3,true,3)]),
  (581, [2,1,1], [(1,true,2)], [(45,true,0)]), (588, [0,0], [], []), (590, [1,1,1,2], [(39,true,1)], [(98,true,0)]),
  (597, [0,0,2,2], [(49,true,1)], [(69,true,1)]), (604, [0,2,1], [(1,true,2)], [(35,true,1),(0,true,0)]), (605, [0,0,0,3], [], [(3,true,3)]),
  (611, [1,1,3,1], [(1,true,3)], [(38,true,2),(39,true,1)]), (617, [0,2,0], [], []), (623, [0,3,3,3,3], [(108,true,1),(30,true,0)], [(3,true,4)])]

/-! ### The finite groups -/

theorem iso1 : Nonempty (Bk 1 ≃* Unit) := by
  have h1 := rel0 1
  have h2 := rel1 1
  rw [orb_one, map_inv] at h1
  rw [show (1 + 1) = 0 + 2 from rfl, orb_add_two, zero_add, orb_zero, orb_one, map_mul, map_inv, mul_eq_right] at h2
  have hx : mk 1 x = 1 := inv_eq_one.1 h2
  have hy : mk 1 y = 1 := by rw [hx] at h1; exact inv_eq_one.1 h1
  refine iso_of_section 1 1 rfl rfl (fun _ => 1) rfl (fun t => ?_) (fun t => ?_) (fun _ _ _ => rfl)
  · rw [hx, mul_one]
  · rw [hy, mul_one]

def cd3 (t : Multiplicative (ZMod 3)) : ℕ := (Multiplicative.toAdd t).val

theorem iso2 : Nonempty (Bk 2 ≃* Multiplicative (ZMod 3)) := by
  refine iso_of_cert 2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (by decide +kernel) (by decide +kernel) data2 rules2
    (by decide +kernel) (fun t => (row tab2 (cd3 t)).1) (by decide +kernel) (fun t => ⟨(row tab2 (cd3 t)).2.1, ?_⟩)
    (fun t => ⟨(row tab2 (cd3 t)).2.2, ?_⟩) (by decide +kernel)
  · revert t; decide +kernel
  · revert t; decide +kernel

def cdQ : QuaternionGroup 2 → ℕ
  | .a i => i.val
  | .xa i => 4 + i.val

theorem iso3 : Nonempty (Bk 3 ≃* QuaternionGroup 2) := by
  refine iso_of_cert 3 (QuaternionGroup.a 1) (QuaternionGroup.xa 0) (by decide +kernel) (by decide +kernel) data3 rules3
    (by decide +kernel) (fun t => (row tab3 (cdQ t)).1) (by decide +kernel) (fun t => ⟨(row tab3 (cdQ t)).2.1, ?_⟩)
    (fun t => ⟨(row tab3 (cdQ t)).2.2, ?_⟩) (by decide +kernel)
  · revert t; decide +kernel
  · revert t; decide +kernel

section sl

variable {p : ℕ}

abbrev Q (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

def mulQ (u v : Q p) : Q p :=
  (u.1 * v.1 + u.2.1 * v.2.2.1, u.1 * v.2.1 + u.2.1 * v.2.2.2, u.2.2.1 * v.1 + u.2.2.2 * v.2.2.1,
    u.2.2.1 * v.2.1 + u.2.2.2 * v.2.2.2)

def invQ (u : Q p) : Q p := (u.2.2.2, -u.2.1, -u.2.2.1, u.1)

def tq (t : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : Q p := (t.1 0 0, t.1 0 1, t.1 1 0, t.1 1 1)

theorem tq_inj {t u : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)} (h : tq t = tq u) : t = u := by
  simp only [tq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem tq_mul (t u : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : tq (t * u) = mulQ (tq t) (tq u) := by
  simp [tq, mulQ, Matrix.mul_apply, Fin.sum_univ_two]

theorem tq_one : tq (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = (1, 0, 0, 1) := by
  simp [tq]

theorem tq_inv (t : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : tq t⁻¹ = invQ (tq t) := by
  simp [tq, invQ, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

def letterQ (α β : Q p) : ℕ → Q p
  | 0 => α
  | 1 => invQ α
  | 2 => β
  | _ => invQ β

def evQ (α β : Q p) : List ℕ → Q p
  | [] => (1, 0, 0, 1)
  | i :: w => mulQ (letterQ α β i) (evQ α β w)

theorem tq_ev (A B : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (w : List ℕ) :
    tq (ev A B w) = evQ (tq A) (tq B) w := by
  induction w with
  | nil => exact tq_one
  | cons i w ih =>
    have h : ev A B (i :: w) = letter A B i * ev A B w := by simp [ev]
    rw [h, tq_mul, ih, evQ]
    congr 1
    rcases i with _ | _ | _ | i <;> simp [letter, letterQ, tq_inv]

def cdS (u : Q p) : ℕ := ((u.1.val * p + u.2.1.val) * p + u.2.2.1.val) * p + u.2.2.2.val

theorem isoSL (n : ℕ) (A B : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (α β : Q p) (hα : tq A = α) (hβ : tq B = β)
    (hA : evQ α β (orbWord n) = α) (hB : evQ α β (orbWord (n + 1)) = invQ β) (D : List (List ℕ × List Step))
    (R : List (List ℕ × List ℕ)) (hR : build (baseRules n) D = some R)
    (tab : List (ℕ × List ℕ × List Step × List Step)) (s1 : (row tab (cdS ((1, 0, 0, 1) : Q p))).1 = [])
    (hall : ∀ a b c d : ZMod p, a * d - b * c = 1 →
      runSteps R ((row tab (cdS (a, b, c, d))).1 ++ [0]) (row tab (cdS (a, b, c, d))).2.1 =
        some (row tab (cdS (mulQ (a, b, c, d) α))).1 ∧
      runSteps R ((row tab (cdS (a, b, c, d))).1 ++ [2]) (row tab (cdS (a, b, c, d))).2.2 =
        some (row tab (cdS (mulQ (a, b, c, d) β))).1 ∧
      evQ α β (row tab (cdS (a, b, c, d))).1 = (a, b, c, d)) :
    Nonempty (Bk n ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) := by
  have hall' := fun t : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
    hall (t.1 0 0) (t.1 0 1) (t.1 1 0) (t.1 1 1) (by rw [← Matrix.det_fin_two]; exact t.2)
  refine iso_of_cert n A B (tq_inj ?_) (tq_inj ?_) D R hR (fun t => (row tab (cdS (tq t))).1) ?_
    (fun t => ⟨(row tab (cdS (tq t))).2.1, ?_⟩) (fun t => ⟨(row tab (cdS (tq t))).2.2, ?_⟩) (fun t => tq_inj ?_)
  · rw [tq_ev, hα, hβ, hA]
  · rw [tq_ev, tq_inv, hα, hβ, hB]
  · change (row tab (cdS (tq 1))).1 = []
    rw [tq_one]; exact s1
  · change _ = some (row tab (cdS (tq (t * A)))).1
    rw [tq_mul, hα]; exact (hall' t).1
  · change _ = some (row tab (cdS (tq (t * B)))).1
    rw [tq_mul, hβ]; exact (hall' t).2.1
  · rw [tq_ev, hα, hβ]; exact (hall' t).2.2

end sl

theorem iso4 : Nonempty (Bk 4 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  isoSL 4 ⟨!![0, 1; 2, 1], by decide +kernel⟩ ⟨!![1, 1; 2, 0], by decide +kernel⟩ (0, 1, 2, 1) (1, 1, 2, 0) rfl rfl
    (by decide +kernel) (by decide +kernel) data4 rules4 (by decide +kernel) tab4 (by decide +kernel) (by decide +kernel)

theorem iso5 : Nonempty (Bk 5 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) :=
  isoSL 5 ⟨!![0, 1; 4, 3], by decide +kernel⟩ ⟨!![2, 1; 1, 1], by decide +kernel⟩ (0, 1, 4, 3) (2, 1, 1, 1) rfl rfl
    (by decide +kernel) (by decide +kernel) data5 rules5 (by decide +kernel) tab5 (by decide +kernel) (by decide +kernel)

/-! ### The sixth power and the Heisenberg group -/

theorem aut_ext {e e' : MulAut (FreeGroup (Fin 2))} (hx : e x = e' x) (hy : e y = e' y) : e = e' := by
  have h : e.toMonoidHom = e'.toMonoidHom := by
    ext i
    fin_cases i
    · exact hx
    · exact hy
  exact MulEquiv.ext fun w => DFunLike.congr_fun h w

theorem aut_six : (Phi ^ 6).aut = MulAut.conj ⁅y, x⁆ := by
  apply aut_ext
  · have h := (seq_six orb orb_add_two).1
    rw [orb_one, orb_zero, inv_inv, orb] at h
    rw [MulAut.conj_apply]; exact h
  · have h := (seq_six orb orb_add_two).2
    rw [orb_one, orb_zero, inv_inv] at h
    rw [MulAut.conj_apply, aut_y]; exact h

theorem heis_mul (u v : Heisenberg) : u * v = ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩ := rfl

theorem heis_inv (u : Heisenberg) : u⁻¹ = ⟨-u.a, -u.b, -u.c + u.a * u.b⟩ := rfl

theorem heis_one : (1 : Heisenberg) = ⟨0, 0, 0⟩ := rfl

def gH : FreeGroup (Fin 2) →* Heisenberg := FreeGroup.lift ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩]

theorem gH_x : gH x = ⟨1, 0, 0⟩ := by simp [gH]

theorem gH_y : gH y = ⟨0, 1, 0⟩ := by simp [gH]

theorem heis_zpow_a (k : ℤ) : (⟨1, 0, 0⟩ : Heisenberg) ^ k = ⟨k, 0, 0⟩ := by
  let f : Multiplicative ℤ →* Heisenberg :=
    { toFun := fun m => ⟨m.toAdd, 0, 0⟩, map_one' := rfl, map_mul' := fun u v => by simp [heis_mul] }
  have := map_zpow f (Multiplicative.ofAdd 1) k
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at this
  exact this.symm

theorem heis_zpow_b (k : ℤ) : (⟨0, 1, 0⟩ : Heisenberg) ^ k = ⟨0, k, 0⟩ := by
  let f : Multiplicative ℤ →* Heisenberg :=
    { toFun := fun m => ⟨0, m.toAdd, 0⟩, map_one' := rfl, map_mul' := fun u v => by simp [heis_mul] }
  have := map_zpow f (Multiplicative.ofAdd 1) k
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at this
  exact this.symm

theorem heis_zpow_c (k : ℤ) : (⟨0, 0, 1⟩ : Heisenberg) ^ k = ⟨0, 0, k⟩ := by
  let f : Multiplicative ℤ →* Heisenberg :=
    { toFun := fun m => ⟨0, 0, m.toAdd⟩, map_one' := rfl, map_mul' := fun u v => by simp [heis_mul] }
  have := map_zpow f (Multiplicative.ofAdd 1) k
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at this
  exact this.symm

theorem gH_comm : gH ⁅x, y⁆ = ⟨0, 0, 1⟩ := by
  rw [commutatorElement_def]
  simp only [map_mul, map_inv, gH_x, gH_y, heis_mul, heis_inv]
  refine hext ?_ ?_ ?_ <;> norm_num

theorem gH_comm' : gH ⁅y, x⁆ = ⟨0, 0, -1⟩ := by
  rw [commutatorElement_def]
  simp only [map_mul, map_inv, gH_x, gH_y, heis_mul, heis_inv]
  refine hext ?_ ?_ ?_ <;> norm_num

theorem gH_conj (w : FreeGroup (Fin 2)) : gH ((Phi ^ 6).aut w) = gH w := by
  rw [aut_six, MulAut.conj_apply, map_mul, map_mul, map_inv, gH_comm']
  refine hext ?_ ?_ ?_ <;> simp [heis_mul, heis_inv]

theorem central (w : FreeGroup (Fin 2)) : Commute (mk 6 ⁅x, y⁆) (mk 6 w) := by
  have h := mk_aut 6 w
  rw [aut_six, MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h
  have h2 : Commute (mk 6 ⁅y, x⁆) (mk 6 w) := h
  rw [← commutatorElement_inv, map_inv]
  exact h2.inv_left

theorem h6x : gH (orb 6) = gH x := by
  rw [orb]; exact gH_conj x

theorem h6y : gH (orb (6 + 1)) = gH y⁻¹ := by
  rw [← gH_conj y⁻¹, map_inv (Phi ^ 6).aut, aut_y, inv_inv]

theorem iso6 : Nonempty (Bk 6 ≃* Heisenberg) := by
  refine iso_of_section 6 gH h6x h6y
    (fun t => mk 6 ⁅x, y⁆ ^ t.c * mk 6 y ^ t.b * mk 6 x ^ t.a) ?_ ?_ ?_ ?_
  · change mk 6 ⁅x, y⁆ ^ (0 : ℤ) * mk 6 y ^ (0 : ℤ) * mk 6 x ^ (0 : ℤ) = 1
    simp
  · intro t
    rw [gH_x, heis_mul]
    simp only [mul_zero, add_zero, zpow_add_one, mul_assoc]
  · intro t
    rw [gH_y, heis_mul]
    simp only [mul_one, add_zero]
    set X := mk 6 x with hX
    set Y := mk 6 y with hY
    set Z := mk 6 ⁅x, y⁆ with hZ
    have cX : Commute Z X := central x
    have cY : Commute Z Y := central y
    have e1 : X * Y = Z * Y * X := by
      rw [hZ, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, ← hX, ← hY]; group
    have e2 : Y⁻¹ * X * Y = Z * X := by
      rw [mul_assoc, e1, cY.eq]; group
    have e3 : Y⁻¹ * X ^ t.a * Y = Z ^ t.a * X ^ t.a := by
      have : (Y⁻¹ * X * Y) ^ t.a = Y⁻¹ * X ^ t.a * Y := by
        have := conj_zpow (i := t.a) (a := Y⁻¹) (b := X)
        rwa [inv_inv] at this
      rw [← this, e2, cX.mul_zpow]
    have e4 : X ^ t.a * Y = Y * (Z ^ t.a * X ^ t.a) := by rw [← e3]; group
    have c5 : Y ^ (t.b + 1) * Z ^ t.a = Z ^ t.a * Y ^ (t.b + 1) := ((cY.zpow_zpow _ _).eq).symm
    calc Z ^ t.c * Y ^ t.b * X ^ t.a * Y = Z ^ t.c * Y ^ t.b * (X ^ t.a * Y) := by group
      _ = Z ^ t.c * (Y ^ (t.b + 1) * Z ^ t.a) * X ^ t.a := by rw [e4, zpow_add_one]; simp only [mul_assoc]
      _ = Z ^ (t.c + t.a) * Y ^ (t.b + 1) * X ^ t.a := by rw [c5, zpow_add Z]; simp only [mul_assoc]
  · intro gb hgb t
    change gb (mk 6 ⁅x, y⁆ ^ t.c * mk 6 y ^ t.b * mk 6 x ^ t.a) = t
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, hgb, hgb, hgb, gH_comm, gH_x, gH_y, heis_zpow_a, heis_zpow_b,
      heis_zpow_c]
    refine hext ?_ ?_ ?_ <;> simp [heis_mul]

/-! ### Infinite groups -/

theorem infinite_of {T : Type*} [Group T] {n : ℕ} (g : FreeGroup (Fin 2) →* T) (h0 : g (orb n) = g x)
    (h1 : g (orb (n + 1)) = g y⁻¹) (h : ∀ k : ℕ, 0 < k → g x ^ k ≠ 1) : ¬ Finite (Bk n) := by
  intro hf
  obtain ⟨gb, hgb⟩ := exists_lift n g h0 h1
  obtain ⟨k, hk, h2⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (mk n x))
  refine h k hk ?_
  rw [← hgb, ← map_pow, h2, map_one]

theorem gH_order (k : ℕ) (hk : 0 < k) : gH x ^ k ≠ 1 := by
  intro h
  have h1 := heis_zpow_a k
  rw [zpow_natCast, ← gH_x, h] at h1
  have h2 : (0 : ℤ) = k := congrArg Heisenberg.a h1
  omega

theorem infinite_zero : ¬ Finite (Bk 0) :=
  infinite_of gH rfl (by rw [zero_add, orb_one]) gH_order

theorem infinite_six : ¬ Finite (Bk 6) := infinite_of gH h6x h6y gH_order

section big

open Complex

/-- A matrix of determinant one with real trace larger than two has infinite order. -/
theorem trace_order (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (t : ℝ) (ht : 2 < t) (hM : M.1 0 0 + M.1 1 1 = t) (k : ℕ)
    (hk : 0 < k) : M ^ k ≠ 1 := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
  have hsq : M.1 * M.1 = (t : ℂ) • M.1 - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← hM] <;>
      first | ring1 | linear_combination -hdet
  have key : ∀ k : ℕ, ∃ u v : ℝ, (M.1 ^ k).trace = u ∧ (M.1 ^ (k + 1)).trace = v ∧ 2 ≤ u ∧ u < v := by
    intro k
    induction k with
    | zero =>
      refine ⟨2, t, by simp, ?_, le_refl _, ht⟩
      rw [zero_add, pow_one, Matrix.trace_fin_two, hM]
    | succ k ih =>
      obtain ⟨u, v, hu, hv, h2, h3⟩ := ih
      refine ⟨v, t * v - u, hv, ?_, by linarith, by nlinarith⟩
      have : M.1 ^ (k + 1 + 1) = (t : ℂ) • M.1 ^ (k + 1) - M.1 ^ k := by
        rw [pow_succ, pow_succ, mul_assoc, hsq, mul_sub, mul_one, mul_smul_comm]
      rw [this, Matrix.trace_sub, Matrix.trace_smul, hu, hv, smul_eq_mul]
      push_cast; ring
  intro h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨u, v, -, hv, h2, h3⟩ := key j
  have h4 : M.1 ^ (j + 1) = 1 := by
    have := congrArg Subtype.val h
    simpa using this
  rw [h4, Matrix.trace_one, Fintype.card_fin] at hv
  have : (2 : ℝ) = v := by exact_mod_cast hv
  linarith

variable (W : ℂ)

/-- The representation of the orbit of `x`, where `W` is a root of unity. -/
noncomputable def rep (h0 : W ≠ 0) (h1 : W ≠ 1) (k : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1 / (W * (1 - W)), W ^ k; (-W / (1 - W) ^ 2 - 1) * (W⁻¹) ^ k, -W ^ 2 / (1 - W)], by
    have h2 : 1 - W ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have h3 : W ^ k * (W⁻¹) ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
    rw [Matrix.det_fin_two_of]
    have h4 : 1 / (W * (1 - W)) * (-W ^ 2 / (1 - W)) = -W / (1 - W) ^ 2 := by field_simp
    linear_combination h4 - (-W / (1 - W) ^ 2 - 1) * h3⟩

theorem rep_rel (h0 : W ≠ 0) (h1 : W ≠ 1) (k : ℕ) : rep W h0 h1 k * rep W h0 h1 (k + 2) = rep W h0 h1 (k + 1) := by
  have h2 : 1 - W ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h3 : W ^ k * (W⁻¹) ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  generalize hu : W ^ k = u at h3
  generalize hv : (W⁻¹) ^ k = v at h3
  fin_cases i <;> fin_cases j <;>
    simp only [rep, Matrix.mul_apply, Fin.sum_univ_two, pow_add, hu, hv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, pow_one]
  · have : 1 / (W * (1 - W)) * (1 / (W * (1 - W))) + (-W / (1 - W) ^ 2 - 1) * W⁻¹ ^ 2 = 1 / (W * (1 - W)) := by
      field_simp; ring
    linear_combination this + (-W / (1 - W) ^ 2 - 1) * W⁻¹ ^ 2 * h3
  · have : 1 / (W * (1 - W)) * W ^ 2 + -W ^ 2 / (1 - W) = W := by field_simp; ring
    linear_combination u * this
  · have : 1 / (W * (1 - W)) + -W ^ 2 / (1 - W) * W⁻¹ ^ 2 = W⁻¹ := by field_simp; ring
    linear_combination (-W / (1 - W) ^ 2 - 1) * v * this
  · have : (-W / (1 - W) ^ 2 - 1) * W ^ 2 + -W ^ 2 / (1 - W) * (-W ^ 2 / (1 - W)) = -W ^ 2 / (1 - W) := by
      field_simp; ring
    linear_combination this + (-W / (1 - W) ^ 2 - 1) * W ^ 2 * h3

theorem infinite_big (n : ℕ) (hn : 7 ≤ n) : ¬ Finite (Bk n) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hprim := Complex.isPrimitiveRoot_exp n (by omega)
  set W : ℂ := Complex.exp (2 * Real.pi * I / n) with hW
  have hWn : W ^ n = 1 := hprim.pow_eq_one
  have h0 : W ≠ 0 := Complex.exp_ne_zero _
  have h1 : W ≠ 1 := hprim.ne_one (by omega)
  have h2 : 1 - W ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  let g : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    FreeGroup.lift ![rep W h0 h1 0, (rep W h0 h1 1)⁻¹]
  have gx : g x = rep W h0 h1 0 := by simp [g]
  have gy : g y = (rep W h0 h1 1)⁻¹ := by simp [g]
  have horb : ∀ k, g (orb k) = rep W h0 h1 k ∧ g (orb (k + 1)) = rep W h0 h1 (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨gx, by rw [zero_add, orb_one, map_inv, gy, inv_inv]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [orb_add_two, map_mul, map_inv, ih.1, ih.2, inv_mul_eq_iff_eq_mul]
      exact (rep_rel W h0 h1 k).symm
  have hper : ∀ k, rep W h0 h1 (n + k) = rep W h0 h1 k := by
    intro k
    apply Subtype.ext
    simp only [rep, pow_add, inv_pow, hWn, inv_one, one_mul]
  refine infinite_of g ?_ ?_ ?_
  · rw [(horb n).1, gx]; exact hper 0
  · rw [(horb n).2, map_inv, gy, inv_inv]; exact hper 1
  · rw [gx]
    refine trace_order _ (1 + 2 * Real.cos (2 * Real.pi / n)) ?_ ?_
    · have hlt : 2 * Real.pi / n < Real.pi / 3 := by
        have : (7 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [Real.pi_pos]
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * Real.pi / n) (y := Real.pi / 3) (by positivity)
        (by linarith [Real.pi_pos]) hlt
      rw [Real.cos_pi_div_three] at this
      linarith
    · change 1 / (W * (1 - W)) + -W ^ 2 / (1 - W) = _
      have e1 : 1 / (W * (1 - W)) + -W ^ 2 / (1 - W) = 1 + (W + W⁻¹) := by field_simp; ring
      have e2 : W + W⁻¹ = 2 * Complex.cos (2 * Real.pi / n) := by
        rw [Complex.two_cos, hW, ← Complex.exp_neg]
        congr 2 <;> ring
      rw [e1, e2]
      push_cast; ring

end big

theorem finite_iff (n : ℕ) : Finite (Bk n) ↔ 1 ≤ n ∧ n ≤ 5 := by
  constructor
  · intro h
    by_contra hc
    have : n = 0 ∨ n = 6 ∨ 7 ≤ n := by omega
    rcases this with rfl | rfl | h7
    · exact infinite_zero h
    · exact infinite_six h
    · exact infinite_big n h7 h
  · rintro ⟨h1, h2⟩
    interval_cases n
    · obtain ⟨e⟩ := iso1; exact Finite.of_equiv _ e.symm.toEquiv
    · obtain ⟨e⟩ := iso2; exact Finite.of_equiv _ e.symm.toEquiv
    · obtain ⟨e⟩ := iso3; exact Finite.of_equiv _ e.symm.toEquiv
    · obtain ⟨e⟩ := iso4; exact Finite.of_equiv _ e.symm.toEquiv
    · obtain ⟨e⟩ := iso5; exact Finite.of_equiv _ e.symm.toEquiv

theorem ext_aut {f g : Monodromy (FreeGroup (Fin 2)) Empty} (hx : f.aut x = g.aut x) (hy : f.aut y = g.aut y) : f = g := by
  have h : f.aut.toMonoidHom = g.aut.toMonoidHom := by
    ext i
    fin_cases i
    · exact hx
    · exact hy
  exact mext (MulEquiv.ext fun w => DFunLike.congr_fun h w) (funext fun j => j.elim)

theorem checks : twistX.aut ⁅x, y⁆ = ⁅x, y⁆ ∧ twistY.aut ⁅x, y⁆ = ⁅x, y⁆ ∧
    twistX * twistY * twistX = twistY * twistX * twistY ∧ ((twistX * twistY) ^ 6).aut = MulAut.conj ⁅y, x⁆ := by
  refine ⟨?_, ?_, ext_aut ?_ ?_, aut_six⟩
  · simp only [commutatorElement_def, map_mul, map_inv, twistX_x, twistX_y]; group
  · simp only [commutatorElement_def, map_mul, map_inv, twistY_x, twistY_y]; group
  · simp only [mul_aut, map_mul, map_inv, twistX_x, twistX_y, twistY_x, twistY_y]; group
  · simp only [mul_aut, map_mul, map_inv, twistX_x, twistX_y, twistY_x, twistY_y]; group

/-! ### The disc with holes -/

theorem hole_zpow {k : ℕ} (i : Fin k) (m : ℤ) :
    holeTwist i ^ m = ⟨1, fun j => if j = i then FreeGroup.of i ^ m else 1⟩ := by
  let f : Multiplicative ℤ →* Monodromy (FreeGroup (Fin k)) (Fin k) :=
    { toFun := fun m => ⟨1, fun j => if j = i then FreeGroup.of i ^ m.toAdd else 1⟩
      map_one' := mext rfl (funext fun j => by simp; rfl)
      map_mul' := fun u v => mext (mul_one 1).symm (funext fun j => by
        change (if j = i then FreeGroup.of i ^ (u.toAdd + v.toAdd) else 1) =
          (if j = i then FreeGroup.of i ^ v.toAdd else 1) * (if j = i then FreeGroup.of i ^ u.toAdd else 1)
        split_ifs
        · rw [add_comm, zpow_add]
        · rw [mul_one]) }
  have h := map_zpow f (Multiplicative.ofAdd 1) m
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at h
  have h1 : f (Multiplicative.ofAdd 1) = holeTwist i :=
    mext rfl (funext fun j => by
      change (if j = i then FreeGroup.of i ^ (1 : ℤ) else 1) = if j = i then FreeGroup.of i else 1
      rw [zpow_one])
  rw [← h1, ← h]; rfl

theorem outer_zpow (k : ℕ) (m : ℤ) :
    outerTwist k ^ m = ⟨MulAut.conj (outerLoop k ^ m), fun _ => outerLoop k ^ m⟩ := by
  let f : Multiplicative ℤ →* Monodromy (FreeGroup (Fin k)) (Fin k) :=
    { toFun := fun m => ⟨MulAut.conj (outerLoop k ^ m.toAdd), fun _ => outerLoop k ^ m.toAdd⟩
      map_one' := mext (by
        change MulAut.conj (outerLoop k ^ (0 : ℤ)) = 1
        rw [zpow_zero, map_one]) rfl
      map_mul' := fun u v => mext (by
        change MulAut.conj (outerLoop k ^ (u.toAdd + v.toAdd)) =
          MulAut.conj (outerLoop k ^ u.toAdd) * MulAut.conj (outerLoop k ^ v.toAdd)
        rw [zpow_add, map_mul]) (funext fun j => by
        change outerLoop k ^ (u.toAdd + v.toAdd) =
          outerLoop k ^ u.toAdd * outerLoop k ^ v.toAdd * (outerLoop k ^ u.toAdd)⁻¹ * outerLoop k ^ u.toAdd
        rw [inv_mul_cancel_right, zpow_add]) }
  have h := map_zpow f (Multiplicative.ofAdd 1) m
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at h
  have h1 : f (Multiplicative.ofAdd 1) = outerTwist k :=
    mext (by
      change MulAut.conj (outerLoop k ^ (1 : ℤ)) = MulAut.conj (outerLoop k)
      rw [zpow_one]) (funext fun j => zpow_one _)
  rw [← h1, ← h]; rfl

theorem holes_prod {k : ℕ} (p : Fin k → ℤ) (l : List (Fin k)) (hl : l.Nodup) :
    (l.map fun i => holeTwist i ^ p i).prod = ⟨1, fun j => if j ∈ l then FreeGroup.of j ^ p j else 1⟩ := by
  induction l with
  | nil => exact mext rfl (funext fun j => by simp; rfl)
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih hl.of_cons, hole_zpow]
    refine mext (mul_one 1) (funext fun j => ?_)
    change (if j ∈ l then FreeGroup.of j ^ p j else 1) * (if j = i then FreeGroup.of i ^ p i else 1) =
      if j ∈ i :: l then FreeGroup.of j ^ p j else 1
    have hi : i ∉ l := (List.nodup_cons.1 hl).1
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]

theorem multiTwist_eq {k : ℕ} (p : Fin k → ℤ) (r : ℤ) :
    multiTwist p r = ⟨MulAut.conj (outerLoop k ^ r), fun j => outerLoop k ^ r * FreeGroup.of j ^ p j⟩ := by
  rw [multiTwist, List.ofFn_eq_map, holes_prod p _ (List.nodup_finRange k), outer_zpow]
  refine mext (one_mul _) (funext fun j => ?_)
  change outerLoop k ^ r * (if j ∈ List.finRange k then FreeGroup.of j ^ p j else 1) = _
  rw [if_pos (List.mem_finRange j)]

theorem seifert (k : ℕ) (p : Fin k → ℤ) (r : ℤ) :
    Nonempty ((multiTwist p r).bookGroup ≃*
      PresentedGroup (seifertRelators (Fin.snoc p r : Fin (k + 1) → ℤ) fun _ => 1)) := by
  rw [multiTwist_eq]
  set M : Monodromy (FreeGroup (Fin k)) (Fin k) :=
    ⟨MulAut.conj (outerLoop k ^ r), fun j => outerLoop k ^ r * FreeGroup.of j ^ p j⟩ with hM
  set S := seifertRelators (Fin.snoc p r : Fin (k + 1) → ℤ) fun _ => 1 with hS
  let π : FreeGroup (Fin k) →* M.bookGroup := QuotientGroup.mk' _
  let q : Fin (k + 1) → PresentedGroup S := fun i => PresentedGroup.of (some i)
  let h : PresentedGroup S := PresentedGroup.of none
  -- relations on the left
  have L1 : ∀ w, Commute (π (outerLoop k ^ r)) (π w) := by
    intro w
    have : π (outerLoop k ^ r * w * (outerLoop k ^ r)⁻¹ * w⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Or.inl ⟨w, rfl⟩))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this
  have L2 : ∀ j, π (outerLoop k ^ r) * π (FreeGroup.of j) ^ p j = 1 := by
    intro j
    rw [← map_zpow, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Or.inr ⟨j, rfl⟩))
  -- relations on the right
  have R0 : ∀ y ∈ S, PresentedGroup.mk S y = 1 := fun y hy => PresentedGroup.one_of_mem hy
  have R1 : ∀ i, Commute (q i) h := by
    intro i
    have := R0 _ (Or.inl ⟨i, rfl⟩)
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at this
    exact this
  have R2 : ∀ i, q i ^ (Fin.snoc p r : Fin (k + 1) → ℤ) i * h = 1 := by
    intro i
    have := R0 _ (Or.inr (Or.inl ⟨i, rfl⟩))
    rw [map_mul, map_zpow, map_zpow, zpow_one] at this
    exact this
  have R3 : (List.ofFn fun i : Fin k => q i.castSucc).prod * q (Fin.last k) = 1 := by
    have := R0 _ (Or.inr (Or.inr rfl))
    rw [map_list_prod, List.map_ofFn, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at this
    exact this
  -- the map to the right
  let f0 : FreeGroup (Fin k) →* PresentedGroup S := FreeGroup.lift fun i => q i.castSucc
  have f0of : ∀ i, f0 (FreeGroup.of i) = q i.castSucc := fun i => FreeGroup.lift_apply_of
  have f0z : f0 (outerLoop k) = (q (Fin.last k))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← R3, outerLoop, map_list_prod, List.map_ofFn]
    congr 3
  have f0h : f0 (outerLoop k ^ r) = h := by
    have := R2 (Fin.last k)
    rw [Fin.snoc_last] at this
    rw [map_zpow, f0z, inv_zpow, inv_eq_iff_mul_eq_one]
    exact this
  have hc : ∀ w, Commute h (f0 w) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact Commute.one_right _
    | of i => rw [f0of]; exact (R1 _).symm
    | inv_of i hi => rw [map_inv]; exact hi.inv_right
    | mul u v hu hv => rw [map_mul]; exact hu.mul_right hv
  have hker : Subgroup.normalClosure M.relators ≤ f0.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (⟨w, rfl⟩ | ⟨j, rfl⟩)
    · change f0 (outerLoop k ^ r * w * (outerLoop k ^ r)⁻¹ * w⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, f0h, (hc w).eq]; group
    · change f0 (outerLoop k ^ r * FreeGroup.of j ^ p j) = 1
      have := R2 j.castSucc
      rw [Fin.snoc_castSucc] at this
      rw [map_mul, f0h, map_zpow, f0of, (((R1 j.castSucc).symm).zpow_right _).eq]
      exact this
  let f : M.bookGroup →* PresentedGroup S := QuotientGroup.lift _ f0 fun z hz => hker hz
  have fπ : ∀ w, f (π w) = f0 w := fun w => rfl
  -- the map to the left
  let g0 : Option (Fin (k + 1)) → M.bookGroup := fun o =>
    match o with
    | none => π (outerLoop k ^ r)
    | some i => (Fin.snoc (fun j => π (FreeGroup.of j)) (π (outerLoop k))⁻¹ : Fin (k + 1) → M.bookGroup) i
  have g0c : ∀ j : Fin k, g0 (some j.castSucc) = π (FreeGroup.of j) := fun j =>
    Fin.snoc_castSucc (α := fun _ => M.bookGroup) _ _ _
  have g0l : g0 (some (Fin.last k)) = (π (outerLoop k))⁻¹ := Fin.snoc_last (α := fun _ => M.bookGroup) _ _
  have g0n : g0 none = π (outerLoop k ^ r) := rfl
  have hg : ∀ y ∈ S, FreeGroup.lift g0 y = 1 := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl)
    · rw [map_commutatorElement, commutatorElement_eq_one_iff_commute, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, g0n]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [g0l]; exact (L1 _).symm.inv_left
      · rw [g0c]; exact (L1 _).symm
    · rw [map_mul, map_zpow, map_zpow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, g0n, zpow_one]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [g0l, Fin.snoc_last, map_zpow, inv_zpow, inv_mul_cancel]
      · rw [g0c, Fin.snoc_castSucc, ← ((L1 (FreeGroup.of j)).zpow_right _).eq]; exact L2 j
    · rw [map_list_prod, List.map_ofFn, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      have e1 : (FreeGroup.lift g0 ∘ fun i : Fin (k + 1) => FreeGroup.of (some i)) (Fin.last k) = (π (outerLoop k))⁻¹ := by
        rw [Function.comp_apply, FreeGroup.lift_apply_of, g0l]
      have e2 : (fun i : Fin k => (FreeGroup.lift g0 ∘ fun i : Fin (k + 1) => FreeGroup.of (some i)) i.castSucc) =
          fun i => π (FreeGroup.of i) := by
        funext i
        rw [Function.comp_apply, FreeGroup.lift_apply_of, g0c]
      rw [e1, e2, mul_inv_eq_one, outerLoop, map_list_prod, List.map_ofFn]
      rfl
  let g : PresentedGroup S →* M.bookGroup := PresentedGroup.toGroup hg
  have gof : ∀ o, g (PresentedGroup.of o) = g0 o := fun o => PresentedGroup.toGroup.of hg
  refine ⟨MonoidHom.toMulEquiv f g ?_ ?_⟩
  · refine QuotientGroup.monoidHom_ext _ (FreeGroup.ext_hom _ _ fun i => ?_)
    change g (f (π (FreeGroup.of i))) = π (FreeGroup.of i)
    rw [fπ, f0of]
    exact (gof _).trans (g0c i)
  · refine PresentedGroup.ext fun o => ?_
    change f (g (PresentedGroup.of o)) = PresentedGroup.of o
    rw [gof]
    rcases o with _ | i
    · rw [g0n, fπ, f0h]
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [g0l, map_inv, fπ, f0z, inv_inv]
      · rw [g0c, fπ, f0of]

/-! ### The annulus -/

theorem annulus (n : ℕ) : Nonempty ((holeTwist (0 : Fin 1) ^ n).bookGroup ≃* Multiplicative (ZMod n)) := by
  have hz := hole_zpow (0 : Fin 1) n
  rw [zpow_natCast] at hz
  rw [hz]
  set M : Monodromy (FreeGroup (Fin 1)) (Fin 1) :=
    ⟨1, fun j => if j = 0 then FreeGroup.of 0 ^ (n : ℤ) else 1⟩ with hM
  let c : FreeGroup (Fin 1) := FreeGroup.of 0
  have hc : ∀ w : FreeGroup (Fin 1), ∃ m : ℤ, w = c ^ m := by
    intro w
    have h1 : ∀ i : Fin 1, FreeGroup.of i = c := fun i => by rw [Subsingleton.elim i 0]
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, (zpow_zero _).symm⟩
    | of i => exact ⟨1, by rw [h1, zpow_one]⟩
    | inv_of i _ => exact ⟨-1, by rw [h1, zpow_neg_one]⟩
    | mul u v hu hv =>
      obtain ⟨m, rfl⟩ := hu
      obtain ⟨m', rfl⟩ := hv
      exact ⟨m + m', (zpow_add _ _ _).symm⟩
  let f0 : FreeGroup (Fin 1) →* Multiplicative (ZMod n) := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have f0c : ∀ m : ℤ, f0 (c ^ m) = Multiplicative.ofAdd (m : ZMod n) := by
    intro m
    have : f0 c = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of
    rw [map_zpow, this, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]
  have hker : Subgroup.normalClosure M.relators = f0.ker := by
    apply le_antisymm
    · refine Subgroup.normalClosure_le_normal ?_
      rintro _ (⟨w, rfl⟩ | ⟨j, rfl⟩)
      · change f0 (w * w⁻¹) = 1
        rw [mul_inv_cancel, map_one]
      · change f0 (if j = 0 then c ^ (n : ℤ) else 1) = 1
        rw [if_pos (Subsingleton.elim _ _), f0c]
        simp
    · intro w hw
      obtain ⟨m, rfl⟩ := hc w
      have h1 : Multiplicative.ofAdd (m : ZMod n) = 1 := by rw [← f0c]; exact hw
      have h2 : (m : ZMod n) = 0 := h1
      obtain ⟨d, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m n).1 h2
      rw [zpow_mul]
      have hmem : c ^ (n : ℤ) ∈ M.relators := Or.inr ⟨0, by
        change c ^ (n : ℤ) = if (0 : Fin 1) = 0 then c ^ (n : ℤ) else 1
        rw [if_pos rfl]⟩
      exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure hmem) _
  have hsurj : Function.Surjective f0 := by
    intro t
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective t.toAdd
    exact ⟨c ^ m, by rw [f0c, hm]; rfl⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans (QuotientGroup.quotientKerEquivOfSurjective f0 hsurj)⟩

end OMA.P397038

open OMA.P397038 in
theorem OMA.solution : type_of% @OMA.S_mo_397038.main :=
  ⟨annulus, seifert, checks, iso1, iso2, iso3, iso4, iso5, iso6, finite_iff⟩
