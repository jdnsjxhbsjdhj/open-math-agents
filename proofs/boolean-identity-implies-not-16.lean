import OMAStatements.S_boolean_identity_implies_not_16

/-!
# A lower bound for single identities in implication and negation

No valid identity t = x with at most sixteen symbols generates every Boolean
identity in these two operations. Length includes the equality sign and x.
This answers the short-identity question of Fitelson and Walsh, section 2.

The proof is in two parts. First we rule out entire families by their behavior
in small algebras. We enumerate the remaining tree shapes, normalize the atom
names, and use substitution to cover the survivors by fifteen representatives.
We number the representatives by their zero-based rows in the C/N catalogue.
The proof establishes the coverage itself.

For each representative we give an algebra satisfying the equation and
violating double negation. Soundness of every derivation in such an algebra
refutes completeness. Several models use a free unary constructor for negation.
Implication joins two trees except at specified inputs. The largest model
is for row 17, the identity C(C(C(C(p,Nq),r),q),N(C(r,Nq))) = r.
-/

namespace OMA.S_boolean_identity_implies_not_16

/-! ## Enumeration and classification -/

namespace CNFinite
open Formula

def Basis (t : Formula) (x : ℕ) : Prop :=
  ∀ p q : Formula, valid p q → Derives t (.atom x) p q

theorem move {t : Formula} {x : ℕ} {u v : Formula}
    (d : Derives u v t (.atom x)) (h : Basis t x) :
    ∀ p q, valid p q → Derives u v p q := by
  intro p q hp
  have step : ∀ a b, Derives t (.atom x) a b → Derives u v a b := by
    intros a b hab
    induction hab with
    | givenEq => exact d
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih jh => exact .trans ih jh
    | subst σ _ ih => exact .subst σ ih
    | negCongr _ ih => exact .negCongr ih
    | impCongr _ _ ih jh => exact .impCongr ih jh
  exact step p q (h p q hp)

def interp {α : Type} (n : α → α) (c : α → α → α) (v : ℕ → α) : Formula → α
  | atom i => v i
  | neg p => n (interp n c v p)
  | imp p q => c (interp n c v p) (interp n c v q)

theorem sound {α : Type} {t : Formula} {x : ℕ} (n : α → α) (c : α → α → α)
    (hm : ∀ v, interp n c v t = v x) {p q : Formula} (d : Derives t (.atom x) p q) :
    ∀ v, interp n c v p = interp n c v q := by
  induction d with
  | givenEq => exact hm
  | refl => intro; rfl
  | symm _ ih => exact fun v => (ih v).symm
  | trans _ _ ih jh => exact fun v => (ih v).trans (jh v)
  | negCongr _ ih => exact fun v => congrArg n (ih v)
  | impCongr _ _ ih jh => exact fun v => congrArg₂ c (ih v) (jh v)
  | subst σ _ ih =>
    intro v
    have sub (p : Formula) : interp n c v (replaceAtoms σ p) =
        interp n c (fun i => interp n c v (σ i)) p := by
      induction p <;> simp [interp, replaceAtoms, *]
    rw [sub, sub]; apply ih

def tip (left : Bool) : Formula → ℕ
  | atom i => i
  | neg p => tip left p
  | imp p q => if left then tip left p else tip left q

theorem tip_ne {t : Formula} {x : ℕ} (h : Basis t x) (left : Bool) :
    tip left t ≠ x := by
  intro e
  let c : ℕ → ℕ → ℕ := fun a b => if left then a else b
  have eval (v : ℕ → ℕ) (p : Formula) : interp id c v p = v (tip left p) := by
    induction p <;> cases left <;> simp_all only [interp, tip, c, id_eq, ite_true,
      Bool.false_eq_true, ite_false]
  have model (v : ℕ → ℕ) : interp id c v t = v x := by rw [eval, e]
  have d := h (.imp (.atom 0) (.atom 0)) (.imp (.atom 1) (.atom 1))
    (by intro v; simp [evalBool])
  have bad := sound id c model d id
  cases left <;> simp [c, interp] at bad

def pattern (x : ℕ) := replaceAtoms (fun i => if i = x then .atom 0 else .atom 1)

def variants : Formula → ℕ → List (Formula × ℕ)
  | atom i, k => if i = 0 then [(atom 0, k)] else
      (List.range (k+1)).map fun j => (atom (j+1), max k (j+1))
  | neg p, k => (variants p k).map fun (a, m) => (neg a, m)
  | imp p q, k => (variants p k).flatMap fun (a, m) =>
      (variants q m).map fun (b, n) => (imp a b, n)

def label (x : ℕ) (s : List ℕ) (i : ℕ) :=
  if i = x then atom 0 else atom (s.idxOf i + 1)

def unlabel (x : ℕ) (s : List ℕ) (j : ℕ) :=
  if j = 0 then atom x else atom (s[j-1]?.getD x)

theorem variants_cover (x : ℕ) (t : Formula) (s : List ℕ) :
    ∃ (a : Formula) (r : List ℕ), (a, (s ++ r).length) ∈ variants (pattern x t) s.length ∧
      ∀ z : List ℕ, replaceAtoms (label x (s ++ r ++ z)) t = a ∧
                    replaceAtoms (unlabel x (s ++ r ++ z)) a = t := by
  induction t generalizing s with
  | atom i =>
    by_cases h : i = x
    · subst i
      exact ⟨atom 0, [], by simp [pattern, replaceAtoms, variants],
        by simp [replaceAtoms, label, unlabel]⟩
    have step : ∃ r : List ℕ, i ∈ s ++ r ∧ (s ++ r).idxOf i = s.idxOf i ∧
          (s ++ r).length = max s.length (s.idxOf i + 1) := by
      by_cases g : i ∈ s
      · have g' := List.idxOf_lt_length_iff.mpr g
        exact ⟨[], by simpa only [List.append_nil] using g, by simp,
          by simp [max_eq_left (show s.idxOf i + 1 ≤ s.length from g')]⟩
      · refine ⟨[i], by simp, ?_, ?_⟩
        · rw [List.idxOf_append_of_notMem g, List.idxOf_eq_length_iff.mpr g]
          simp
        · rw [List.idxOf_eq_length_iff.mpr g]; simp
    obtain ⟨r, hi, he, hl⟩ := step
    refine ⟨atom (s.idxOf i + 1), r, ?_, ?_⟩
    · simp only [pattern, replaceAtoms, if_neg h, variants, Nat.one_ne_zero, if_false, hl]
      exact List.mem_map.mpr ⟨s.idxOf i, List.mem_range.mpr
        (Nat.lt_succ_of_le List.idxOf_le_length), rfl⟩
    · intro z
      have hl' := List.idxOf_append_of_mem (l₂ := z) hi
      have hi' := List.getElem?_idxOf (List.mem_append_left z hi)
      rw [hl', he] at hi'
      simp [-List.append_assoc, label, unlabel, h, hl', he, replaceAtoms, hi']
  | neg p ih =>
    obtain ⟨a, r, ha, hr⟩ := ih s
    refine ⟨neg a, r, List.mem_map.mpr ⟨(a, _), ha, rfl⟩, ?_⟩
    intro z
    simp [-List.append_assoc, replaceAtoms, (hr z).1, (hr z).2]
  | imp p q ih jh =>
    obtain ⟨a, r, ha, hr⟩ := ih s
    obtain ⟨b, o, hb, ho⟩ := jh (s ++ r)
    refine ⟨imp a b, r ++ o, ?_, ?_⟩
    · rw [← List.append_assoc]
      exact List.mem_flatMap.mpr ⟨(a, _), ha, List.mem_map.mpr ⟨(b, _), hb, rfl⟩⟩
    · intro z
      have h := hr (o ++ z)
      have g := ho z
      simp only [List.append_assoc] at h g ⊢
      simp [replaceAtoms, h, g]

theorem canonical {x : ℕ} {t : Formula} (v : valid t (atom x)) (b : Basis t x) :
    ∃ u ∈ variants (pattern x t) 0, valid u.1 (atom 0) ∧ Basis u.1 0 := by
  obtain ⟨a, r, ha, g⟩ := variants_cover x t []
  obtain ⟨f, d⟩ := g []
  refine ⟨(a, _), ha, ?_, ?_⟩
  · change valid a (atom 0)
    rw [← f]
    intro w
    have sub (p : Formula) : evalBool w (replaceAtoms (label x ([] ++ r ++ [])) p) =
        evalBool (fun i => evalBool w (label x ([] ++ r ++ []) i)) p := by
      induction p <;> simp only [replaceAtoms, evalBool, *]
    rw [sub, v]
    simp [evalBool, label]
  · change Basis a 0
    have h : Derives a (atom 0) t (atom x) := by
      rw [← d]
      exact Derives.subst (unlabel x ([] ++ r ++ [])) .givenEq
    exact move h b

abbrev Colour := Bool × Bool × Bool × Bool

def cx : Colour := (false, true, false, true)
def cy : Colour := (false, false, true, true)
def cn (a : Colour) : Colour := (!a.1, !a.2.1, !a.2.2.1, !a.2.2.2)
def ci (a b : Colour) : Colour :=
  (!a.1 || b.1, !a.2.1 || b.2.1, !a.2.2.1 || b.2.2.1, !a.2.2.2 || b.2.2.2)

def col (x : ℕ) (t : Formula) : Colour :=
  (evalBool (fun i => if i = x then false else false) t,
   evalBool (fun i => if i = x then true else false) t,
   evalBool (fun i => if i = x then false else true) t,
   evalBool (fun i => if i = x then true else true) t)

def colours : List Colour := [
  (false, false, false, false),
  (true, false, false, false),
  (false, true, false, false),
  (true, true, false, false),
  (false, false, true, false),
  (true, false, true, false),
  (false, true, true, false),
  (true, true, true, false),
  (false, false, false, true),
  (true, false, false, true),
  (false, true, false, true),
  (true, true, false, true),
  (false, false, true, true),
  (true, false, true, true),
  (false, true, true, true),
  (true, true, true, true)]

def low (l r : Bool) (z : Colour) : ℕ :=
  match z with
  | (false, false, false, false) => if l then (if r then 4 else 4) else (if r then 4 else 4)
  | (true, false, false, false) => if l then (if r then 8 else 5) else (if r then 5 else 5)
  | (false, true, false, false) => if l then (if r then 7 else 6) else (if r then 4 else 4)
  | (true, true, false, false) => if l then (if r then 2 else 2) else (if r then 2 else 2)
  | (false, false, true, false) => if l then (if r then 8 else 4) else (if r then 6 else 4)
  | (true, false, true, false) => if l then (if r then 9 else 6) else (if r then 6 else 2)
  | (false, true, true, false) => if l then (if r then 8 else 8) else (if r then 8 else 8)
  | (true, true, true, false) => if l then (if r then 6 else 4) else (if r then 4 else 4)
  | (false, false, false, true) => if l then (if r then 7 else 5) else (if r then 5 else 5)
  | (true, false, false, true) => if l then (if r then 9 else 9) else (if r then 9 else 9)
  | (false, true, false, true) => if l then (if r then 9 else 5) else (if r then 7 else 1)
  | (true, true, false, true) => if l then (if r then 7 else 3) else (if r then 5 else 3)
  | (false, false, true, true) => if l then (if r then 1 else 1) else (if r then 1 else 1)
  | (true, false, true, true) => if l then (if r then 6 else 5) else (if r then 3 else 3)
  | (false, true, true, true) => if l then (if r then 7 else 4) else (if r then 4 else 4)
  | (true, true, true, true) => if l then (if r then 3 else 3) else (if r then 3 else 3)

theorem colours_all : ∀ z : Colour, z ∈ colours := by decide +kernel

theorem low_n : ∀ l r : Bool, ∀ z : Colour, low l r (cn z) ≤ 1 + low l r z := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem low_i : ∀ l r : Bool, ∀ a b : Colour,
    low l r (ci a b) ≤ 1 + low l false a + low false r b := by
  decide +kernel

def Fit (x : ℕ) (p : Formula) (l r : Bool) : Prop :=
  (l = true → tip true p ≠ x) ∧ (r = true → tip false p ≠ x)

theorem low_bound (x : ℕ) (t : Formula) (l r : Bool) (h : Fit x t l r) :
    low l r (col x t) ≤ weight t := by
  induction t generalizing l r with
  | atom i =>
    by_cases he : i = x
    · subst i
      have hx : l = false ∧ r = false := by simpa [Fit, tip] using h
      rcases hx with ⟨rfl, rfl⟩
      simp [weight, col, evalBool, low]
    · cases l <;> cases r <;> simp [weight, col, evalBool, he, low]
  | neg p ih =>
    exact (low_n l r (col x p)).trans (Nat.add_le_add_left (ih l r h) 1)
  | imp p q ih jh =>
    have a := ih l false ⟨h.1, by simp⟩
    have b := jh false r ⟨by simp, h.2⟩
    exact (low_i l r (col x p) (col x q)).trans
      (Nat.add_le_add (Nat.add_le_add_left a 1) b)

def pairs (z : Colour) : List (Colour × Colour) :=
  colours.flatMap fun i =>
    (colours.filter fun j => ci i j == z).map fun j => (i,j)

theorem pairs_all (a b : Colour) : (a,b) ∈ pairs (ci a b) :=
  List.mem_flatMap.mpr ⟨a, colours_all _, List.mem_map.mpr
    ⟨b, List.mem_filter.mpr ⟨colours_all _, by simp⟩, rfl⟩⟩

def choices (w : ℕ) (l r : Bool) (z : Colour) : List (Colour × Colour × ℕ) :=
  (pairs z).flatMap fun (i,j) =>
    ((List.range (w - low false r j)).filter fun a => decide (low l false i ≤ a)).map
      fun a => (i,j,a)

theorem choices_all {a b : ℕ} {l r : Bool} {i j : Colour}
    (ha : low l false i ≤ a) (hb : low false r j ≤ b) :
    (i,j,a) ∈ choices (1+a+b) l r (ci i j) :=
  List.mem_flatMap.mpr ⟨(i,j), pairs_all _ _, List.mem_map.mpr
    ⟨a, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true ha⟩, rfl⟩⟩

def trees : ℕ → ℕ → Bool → Bool → Colour → List Formula
  | 0, _, _, _, _ => []
  | fuel+1, w, l, r, z =>
    if w < low l r z then [] else if w = 1 then [atom (if z = cx then 0 else 1)] else
    (trees fuel (w-1) l r (cn z)).map neg ++
    ((choices w l r z).flatMap fun (i,j,a) =>
      (trees fuel a l false i).flatMap fun p =>
        (trees fuel (w-1-a) false r j).map fun q => imp p q)

theorem wpos (t : Formula) : 0 < weight t := by cases t <;> simp [weight]

theorem trees_cover (x : ℕ) (t : Formula) (f : ℕ) (l r : Bool)
    (hw : weight t ≤ f) (h : Fit x t l r) :
    pattern x t ∈ trees f (weight t) l r (col x t) := by
  induction t generalizing l r f with
  | atom i =>
    cases f with
    | zero => simp [weight] at hw
    | succ f =>
      rw [trees, if_neg (not_lt_of_ge (low_bound x (.atom i) l r h))]
      by_cases he : i = x <;> simp [pattern, weight, col, replaceAtoms, evalBool, he, cx]
  | neg p ih =>
    have hp := wpos p
    cases f with
    | zero => simp [weight] at hw
    | succ f =>
      rw [trees, if_neg (not_lt_of_ge (low_bound x (.neg p) l r h)),
        if_neg (show weight (neg p) ≠ 1 by simp only [weight]; omega)]
      have e : cn (col x (neg p)) = col x p := by simp [col, cn, evalBool]
      have we : weight (neg p) - 1 = weight p := by rw [weight]; omega
      rw [e, we]
      rw [weight] at hw
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih f l r (by omega) h, rfl⟩)
  | imp p q ih jh =>
    have hp := wpos p
    have hq := wpos q
    cases f with
    | zero => simp [weight] at hw
    | succ f =>
      rw [trees, if_neg (not_lt_of_ge (low_bound x (.imp p q) l r h)),
        if_neg (show weight (imp p q) ≠ 1 by simp only [weight]; omega)]
      rw [weight] at hw
      have a : Fit x p l false := ⟨h.1, by simp⟩
      have b : Fit x q false r := ⟨by simp, h.2⟩
      have ha := ih f l false (by omega) a
      have hb := jh f false r (by omega) b
      refine List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(col x p, col x q, weight p),
         choices_all (low_bound x p _ _ a) (low_bound x q _ _ b),
         List.mem_flatMap.mpr ⟨_, ha, List.mem_map.mpr ⟨pattern x q, ?_, rfl⟩⟩⟩)
      rw [show weight (imp p q)-1-weight p = weight q by rw [weight]; omega]
      exact hb

def patterns (w : ℕ) := trees 14 w true true cx

theorem reduce {x : ℕ} {t : Formula} (hw : weight t ≤ 14) (v : valid t (atom x)) (b : Basis t x) :
    ∃ p ∈ patterns (weight t), ∃ u ∈ variants p 0,
      valid u.1 (atom 0) ∧ Basis u.1 0 := by
  have h := trees_cover x t 14 true true hw ⟨fun _ => tip_ne b true, fun _ => tip_ne b false⟩
  have g : col x t = cx := by unfold valid at v; simp [col, v, evalBool, cx]
  rw [g] at h
  exact ⟨_, h, canonical v b⟩

structure Table where
  limit : ℕ
  N : ℕ
  C : ℕ

def opN (m : Table) (a : ℕ) := ((m.N >>> (3*a)) % 8) % (m.limit+1)
def opC (m : Table) (a b : ℕ) :=
  ((m.C >>> (3*(a*(m.limit+1)+b))) % 8) % (m.limit+1)

def width : Formula → ℕ
  | atom i => i
  | neg p => width p
  | imp p q => max (width p) (width q)

def tuple4 {α : Type} (a b c d : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | _+3 => d

def universal (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k+1 => f (k+1) && universal f k

def bound (m : Table) (k i : ℕ) := if i ≤ k then m.limit else 0

def holds (m : Table) (t s : Formula) :=
  let k := max (width t) (width s)
  universal (fun a => universal (fun b => universal (fun c => universal (fun d =>
    let e := interp (opN m) (opC m) (tuple4 a b c d)
    e t == e s) (bound m k 3)) (bound m k 2)) m.limit) m.limit

def pM := imp (neg (atom 0)) (imp (atom 1) (atom 2))
def qM := imp (imp (atom 2) (atom 0)) (imp (atom 1) (atom 0))
def rM := imp (imp (atom 0) (atom 1)) (atom 0)
def bad (m : Table) := !(holds m pM qM && holds m rM (atom 0))

deriving instance DecidableEq for Formula

def leaf (tabs : List Table) (survivors : List Formula) (t : Formula) (hint : ℕ) : Bool :=
  if hint < 64 then evalBool (Nat.testBit hint) t != Nat.testBit hint 0 else
  if hint < 160 then
    match tabs[hint-64]? with
    | none => false
    | some m => decide (width t ≤ 3) && holds m t (atom 0)
  else
    match survivors[hint-160]? with
    | none => false
    | some p => decide (t = p)

def sweep (tabs : List Table) (survivors : List Formula) :
    List (Formula × ℕ) → ℕ → Bool
  | [], _ => true
  | u :: us, h => leaf tabs survivors u.1 (h % 256) && sweep tabs survivors us (h / 256)

def batch (tabs : List Table) (survivors : List Formula) :
    List Formula → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, h :: hs => sweep tabs survivors (variants p 0) h && batch tabs survivors ps hs

theorem universal_iff (f : ℕ → Bool) (n : ℕ) :
    universal f n = true ↔ ∀ i ≤ n, f i = true := by
  induction n with
  | zero => simp [universal]
  | succ n ih =>
    rw [universal, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,g⟩ i hi
      rcases Nat.eq_or_lt_of_le hi with e | e
      · exact e.symm ▸ h
      · exact g i (Nat.le_of_lt_succ e)
    · exact fun g => ⟨g _ le_rfl, fun i h => g i (Nat.le_succ_of_le h)⟩

abbrev Carrier (m : Table) := Fin (m.limit + 1)
def fnN (m : Table) (a : Carrier m) : Carrier m :=
  ⟨opN m a, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
def fnC (m : Table) (a b : Carrier m) : Carrier m :=
  ⟨opC m a b, Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

theorem transfer (m : Table) (v : ℕ → Carrier m) (u : ℕ → ℕ) (t : Formula)
    (h : ∀ i ≤ width t, (v i).val = u i) :
    (interp (fnN m) (fnC m) v t).val = interp (opN m) (opC m) u t := by
  induction t with
  | atom i => exact h i le_rfl
  | neg p ih => exact congrArg (opN m) (ih h)
  | imp p q ih jh =>
    exact congrArg₂ (opC m)
      (ih fun i a => h i (le_max_of_le_left a))
      (jh fun i a => h i (le_max_of_le_right a))

theorem holds_iff (m : Table) (p q : Formula) (hp : width p ≤ 3) (hq : width q ≤ 3) :
    holds m p q = true ↔
      ∀ v, interp (fnN m) (fnC m) v p = interp (fnN m) (fnC m) v q := by
  simp only [holds, universal_iff, beq_iff_eq]
  let k := max (width p) (width q)
  have hk : k ≤ 3 := max_le hp hq
  have lift (v : ℕ → Carrier m) (u : ℕ → ℕ) (h : ∀ i ≤ k, (v i).val = u i) :
      interp (fnN m) (fnC m) v p = interp (fnN m) (fnC m) v q ↔
      interp (opN m) (opC m) u p = interp (opN m) (opC m) u q := by
    rw [← Fin.val_inj, transfer m v u p (fun i a => h i (le_max_of_le_left a)),
      transfer m v u q (fun i a => h i (le_max_of_le_right a))]
  constructor
  · intro h v
    let w (i : ℕ) := if i ≤ k then (v i).val else 0
    have wle (i : ℕ) : w i ≤ bound m k i := by
      unfold w bound
      split
      · exact Nat.le_of_lt_succ (v i).isLt
      · exact le_rfl
    have allle (i : ℕ) : w i ≤ m.limit := by
      have := wle i
      unfold bound at this
      split at this <;> omega
    have agree (i : ℕ) (hi : i ≤ k) :
        (v i).val = tuple4 (w 0) (w 1) (w 2) (w 3) i := by
      have lim : i ≤ 3 := hi.trans hk
      interval_cases i <;> simp only [tuple4, w, if_pos hi]
    exact (lift v _ agree).mpr (h _ (allle 0) _ (allle 1) _ (wle 2) _ (wle 3))
  · intro h a ha b hb c hc d hd
    have hc' : c ≤ m.limit := by unfold bound at hc; split at hc <;> omega
    have hd' : d ≤ m.limit := by unfold bound at hd; split at hd <;> omega
    let v := tuple4 (α := Carrier m) ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩
      ⟨c, Nat.lt_succ_of_le hc'⟩ ⟨d, Nat.lt_succ_of_le hd'⟩
    apply (lift v _ _).mp (h v)
    intro i hi
    have lim : i ≤ 3 := hi.trans hk
    interval_cases i <;> rfl

theorem bad_no_basis {m : Table} {t : Formula} (bg : bad m = true)
    (wt : width t ≤ 3) (ok : holds m t (atom 0) = true) : ¬ Basis t 0 := by
  intro h
  have sat := (holds_iff m _ _ wt (by decide)).mp ok
  have d1 := h pM qM (by
    intro v
    simp only [pM, qM, evalBool]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
  have d2 := h rM (atom 0) (by
    intro v
    simp only [rM, evalBool]
    cases v 0 <;> cases v 1 <;> rfl)
  have o1 := (holds_iff m pM qM (by decide) (by decide)).mpr (sound _ _ sat d1)
  have o2 := (holds_iff m rM (atom 0) (by decide) (by decide)).mpr (sound _ _ sat d2)
  simp [bad, o1, o2] at bg

def Possible (t : Formula) := valid t (atom 0) ∧ Basis t 0

theorem leaf_ok {ms : List Table} {ss : List Formula} {t : Formula} {h : ℕ}
    (bm : ms.all bad = true) (ok : leaf ms ss t h = true) (p : Possible t) : t ∈ ss := by
  unfold leaf at ok
  split at ok
  · have eq := p.1 (Nat.testBit h)
    simp [eq, evalBool] at ok
  · split at ok
    · split at ok
      · contradiction
      · rename_i m e
        rw [Bool.and_eq_true] at ok
        obtain ⟨wt, hm⟩ := ok
        have b := List.all_eq_true.mp bm m (List.mem_iff_getElem?.mpr ⟨_, e⟩)
        exact (bad_no_basis b (of_decide_eq_true wt) hm p.2).elim
    · split at ok
      · contradiction
      · rename_i q e
        rw [of_decide_eq_true ok]
        exact List.mem_iff_getElem?.mpr ⟨_, e⟩

theorem sweep_ok {ms : List Table} {ss : List Formula} {ls : List (Formula × ℕ)} {h : ℕ}
    (bm : ms.all bad = true) (ok : sweep ms ss ls h = true) :
    ∀ u ∈ ls, Possible u.1 → u.1 ∈ ss := by
  induction ls generalizing h with
  | nil => simp
  | cons u us ih =>
    rw [sweep, Bool.and_eq_true] at ok
    rw [List.forall_mem_cons]
    exact ⟨leaf_ok bm ok.1, ih ok.2⟩

def Covered (ss : List Formula) (ps : List Formula) :=
  ∀ p ∈ ps, ∀ u ∈ variants p 0, Possible u.1 → u.1 ∈ ss

theorem batch_ok {ms : List Table} {ss : List Formula} {ps : List Formula} {hs : List ℕ}
    (bm : ms.all bad = true) (ok : batch ms ss ps hs = true) : Covered ss ps := by
  unfold Covered
  induction ps generalizing hs with
  | nil => simp
  | cons p ps ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      rw [batch, Bool.and_eq_true] at ok
      rw [List.forall_mem_cons]
      exact ⟨sweep_ok bm ok.1, ih ok.2⟩

theorem classified {ss : List Formula} (cover : ∀ w ≤ 14, Covered ss (patterns w))
    {x : ℕ} {t : Formula} (hw : weight t + 2 ≤ 16) (v : valid t (atom x)) (b : Basis t x) :
    ∃ p ∈ ss, Basis p 0 := by
  have h : weight t ≤ 14 := by omega
  obtain ⟨p, hp, u, hu, pu⟩ := reduce h v b
  exact ⟨u.1, cover _ h p hp u hu pu, pu.2⟩

theorem join {ss ps : List Formula} (n : ℕ)
    (a : Covered ss (ps.take n)) (b : Covered ss (ps.drop n)) : Covered ss ps := by
  intro p hp
  rw [← List.take_append_drop n ps, List.mem_append] at hp
  exact hp.elim (a p) (b p)

def tabs : List Table := [
  ⟨1, 8, 73⟩,
  ⟨1, 8, 72⟩,
  ⟨1, 9, 513⟩,
  ⟨1, 9, 8⟩,
  ⟨1, 9, 512⟩,
  ⟨1, 1, 577⟩,
  ⟨2, 80, 19206153⟩,
  ⟨2, 80, 2425992⟩,
  ⟨2, 80, 19206272⟩,
  ⟨2, 1, 36245641⟩,
  ⟨2, 80, 19141777⟩,
  ⟨2, 80, 35726464⟩,
  ⟨2, 80, 19403913⟩,
  ⟨2, 136, 2687568⟩,
  ⟨2, 17, 2171017⟩,
  ⟨2, 64, 35660936⟩,
  ⟨2, 80, 35979392⟩,
  ⟨2, 136, 4490376⟩,
  ⟨2, 136, 33821776⟩,
  ⟨2, 136, 33625160⟩,
  ⟨2, 136, 16852032⟩,
  ⟨2, 136, 33856⟩,
  ⟨2, 17, 2367633⟩,
  ⟨2, 128, 38015633⟩,
  ⟨2, 80, 19206209⟩,
  ⟨2, 17, 19202176⟩,
  ⟨2, 17, 34116672⟩,
  ⟨2, 17, 271441⟩,
  ⟨2, 80, 17310344⟩,
  ⟨2, 80, 33821776⟩,
  ⟨2, 80, 33891393⟩,
  ⟨2, 17, 16818832⟩,
  ⟨2, 128, 16852032⟩,
  ⟨2, 17, 4719624⟩,
  ⟨2, 17, 4268553⟩,
  ⟨2, 17, 21299210⟩,
  ⟨2, 17, 21234194⟩,
  ⟨2, 0, 41985⟩,
  ⟨2, 64, 4719250⟩,
  ⟨2, 1, 21013073⟩,
  ⟨2, 136, 34116672⟩,
  ⟨2, 136, 2171017⟩,
  ⟨2, 17, 21013120⟩,
  ⟨2, 17, 20971656⟩,
  ⟨2, 64, 35693577⟩,
  ⟨2, 136, 4760065⟩,
  ⟨2, 80, 2687624⟩,
  ⟨2, 80, 2687568⟩,
  ⟨2, 128, 4789312⟩,
  ⟨3, 1217, 14860855280840⟩,
  ⟨3, 1217, 115478120891976⟩,
  ⟨3, 1217, 80429839287944⟩,
  ⟨3, 1224, 9922639343760⟩,
  ⟨3, 1217, 44694694789704⟩,
  ⟨3, 1728, 111696416932880⟩,
  ⟨3, 1616, 35743943145161⟩,
  ⟨3, 1728, 84262045360769⟩,
  ⟨3, 1728, 81029948579849⟩,
  ⟨3, 1224, 72098576381520⟩,
  ⟨3, 576, 1806168073352⟩,
  ⟨3, 1672, 106740009997384⟩,
  ⟨4, 18000, 7317611196192517359881⟩,
  ⟨4, 18000, 6727315280280695458057⟩,
  ⟨4, 10433, 10643853534649678571720⟩]
def survivors : List Formula := [
  (imp (imp (imp (atom 1) (atom 0)) (imp (atom 0) (atom 2))) (neg (imp (atom 0) (neg (atom 2))))),
  (imp (imp (atom 1) (imp (atom 0) (atom 2))) (neg (imp (atom 0) (neg (imp (atom 1) (atom 2)))))),
  (imp (imp (imp (imp (atom 1) (atom 2)) (atom 0)) (neg (atom 2))) (neg (imp (atom 0) (atom 2)))),
  (imp (imp (imp (atom 1) (atom 2)) (imp (atom 0) (neg (atom 2)))) (neg (imp (atom 0) (atom 2)))),
  (imp (imp (atom 1) (imp (atom 0) (neg (imp (atom 2) (atom 1))))) (neg (imp (atom 0) (atom 1)))),
  (imp (imp (atom 1) (neg (imp (imp (atom 2) (atom 1)) (atom 0)))) (neg (imp (atom 0) (atom 1)))),
  (imp (imp (atom 1) (neg (atom 0))) (neg (imp (imp (atom 1) (atom 2)) (imp (atom 0) (atom 1))))),
  (imp (imp (atom 1) (imp (atom 0) (neg (imp (neg (atom 1)) (atom 2))))) (neg (imp (atom 0) (atom 1)))),
  (imp (imp (atom 1) (imp (atom 0) (neg (imp (neg (atom 2)) (atom 1))))) (neg (imp (atom 0) (atom 1)))),
  (imp (imp (atom 1) (neg (imp (imp (neg (atom 1)) (atom 2)) (atom 0)))) (neg (imp (atom 0) (atom 1)))),
  (imp (imp (atom 1) (neg (imp (imp (neg (atom 2)) (atom 1)) (atom 0)))) (neg (imp (atom 0) (atom 1)))),
  (imp (imp (imp (atom 1) (neg (atom 2))) (imp (atom 0) (atom 2))) (neg (imp (atom 0) (neg (atom 2))))),
  (imp (imp (neg (atom 1)) (imp (atom 0) (atom 1))) (neg (imp (atom 0) (neg (imp (atom 2) (atom 1)))))),
  (neg (imp (imp (imp (neg (atom 1)) (atom 2)) (atom 0)) (neg (imp (imp (atom 0) (atom 1)) (atom 1))))),
  (neg (imp (imp (atom 1) (atom 0)) (neg (imp (neg (imp (imp (atom 1) (atom 2)) (atom 0))) (atom 1))))),
  (neg (imp (imp (atom 1) (atom 0)) (neg (imp (imp (atom 1) (atom 2)) (imp (neg (atom 0)) (atom 1)))))),
  (neg (imp (imp (atom 1) (atom 0)) (neg (imp (imp (atom 0) (atom 2)) (imp (neg (atom 0)) (atom 1)))))),
  (imp (imp (imp (imp (atom 1) (neg (atom 2))) (atom 0)) (atom 2)) (neg (imp (atom 0) (neg (atom 2))))),
  (imp (imp (imp (atom 1) (atom 2)) (neg (atom 0))) (neg (imp (atom 1) (imp (atom 0) (neg (atom 1)))))),
  (imp (imp (atom 1) (imp (atom 0) (neg (atom 1)))) (neg (imp (atom 0) (neg (imp (atom 1) (atom 2)))))),
  (imp (imp (atom 1) (neg (atom 0))) (neg (imp (imp (neg (atom 0)) (atom 2)) (imp (atom 0) (atom 1))))),
  (imp (imp (atom 1) (neg (atom 0))) (neg (imp (imp (atom 1) (neg (atom 2))) (imp (atom 0) (atom 1))))),
  (neg (imp (imp (imp (atom 1) (atom 2)) (atom 0)) (neg (imp (neg (imp (atom 1) (atom 0))) (atom 2))))),
  (imp (imp (imp (imp (atom 1) (atom 2)) (atom 0)) (atom 1)) (neg (imp (atom 0) (neg (atom 1))))),
  (imp (imp (imp (atom 1) (atom 0)) (neg (atom 1))) (neg (imp (atom 0) (neg (imp (atom 1) (atom 2)))))),
  (imp (imp (imp (atom 1) (atom 2)) (neg (atom 0))) (neg (imp (imp (neg (atom 0)) (atom 2)) (atom 2)))),
  (imp (imp (atom 1) (neg (imp (imp (neg (atom 1)) (atom 1)) (atom 0)))) (neg (imp (atom 0) (atom 1)))),
  (imp (imp (atom 1) (neg (imp (atom 1) (atom 0)))) (neg (imp (atom 0) (neg (imp (atom 1) (atom 2)))))),
  (neg (imp (imp (imp (neg (atom 1)) (atom 1)) (atom 0)) (neg (imp (imp (atom 0) (atom 1)) (atom 1))))),
  (neg (imp (imp (imp (neg (atom 1)) (atom 2)) (atom 0)) (neg (imp (imp (atom 0) (atom 2)) (atom 2))))),
  (neg (imp (imp (imp (atom 1) (atom 2)) (atom 0)) (neg (imp (imp (atom 0) (atom 2)) (atom 2))))),
  (neg (imp (imp (atom 1) (atom 0)) (neg (imp (imp (atom 0) (neg (imp (atom 1) (atom 2)))) (atom 1)))))]

theorem tabs_bad : tabs.all bad = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked0 : Covered survivors (patterns 0) := by
  exact batch_ok (hs := []) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked1 : Covered survivors (patterns 1) := by
  exact batch_ok (hs := []) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked2 : Covered survivors (patterns 2) := by
  exact batch_ok (hs := []) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked3 : Covered survivors (patterns 3) := by
  exact batch_ok (hs := []) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked4 : Covered survivors (patterns 4) := by
  exact batch_ok (hs := []) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked5 : Covered survivors (patterns 5) := by
  exact batch_ok (hs := []) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked6 : Covered survivors (patterns 6) := by
  exact batch_ok (hs := []) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked7 : Covered survivors (patterns 7) := by
  exact batch_ok (hs := []) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked8 : Covered survivors (patterns 8) := by
  exact batch_ok (hs := []) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked9 : Covered survivors (patterns 9) := by
  exact batch_ok (hs := [0x547]) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked10 : Covered survivors (patterns 10) := by
  exact batch_ok (hs := [0x447]) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked11 : Covered survivors (patterns 11) := by
  exact batch_ok (hs := [0x547,
    0x20202020202020303020541050341,
    0x504050346,
    0x571050340,
    0x30303030303030303030541050341,
    0x20202020202020202020441040241,
    0x449040249,
    0x30303030303030202030441040241,
    0x202027140,
    0x4840,
    0xb40034840,
    0x547,
    0x547,
    0x547,
    0x540,
    0x547,
    0x404030546,
    0x202020546,
    0x547,
    0x541,
    0x547,
    0x90503054d,
    0x905030551,
    0x347,
    0x20202020202020202020541050341,
    0x20202020202020202020441040241,
    0x202024a4a]) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked12 : Covered survivors (patterns 12) := by
  exact batch_ok (hs := [0x447,
    0x572050372,
    0xa40024840,
    0x447,
    0x447,
    0x447,
    0x441,
    0x447,
    0x447,
    0x447,
    0x804020451,
    0x4840,
    0x247,
    0x571050340,
    0x303034a4a,
    0x44c04024c,
    0x442040242,
    0x4840,
    0x4240,
    0x202024f40,
    0x4840,
    0x303404840,
    0x50505054d,
    0x50505054e,
    0x505050540,
    0x541,
    0x405040246,
    0x405040246,
    0x541,
    0x940400540,
    0x550054040,
    0x471040240,
    0x4840,
    0x30305034d,
    0x202020346,
    0x202027373,
    0x202024a4a]) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked13 : Covered survivors (patterns 13) := by
  refine join 225 ?_ ?_
  · exact batch_ok (hs := [0x547,
    0x20202020202020303020541050341,
    0x504050346,
    0x571050340,
    0x30303030303030303030541050341,
    0x20202020202020202020441040241,
    0x472040272,
    0x30303030303030202030441040241,
    0x202027140,
    0x4840,
    0xb40034840,
    0x547,
    0x547,
    0x547,
    0x540,
    0x547,
    0x404030546,
    0x202020546,
    0x547,
    0x541,
    0x547,
    0x90503054d,
    0x905030551,
    0x347,
    0x20202020202020202020541050341,
    0x20202020202020202020441040241,
    0x202024a4a,
    0x20202020202020303020541050341,
    0x20202030202030202020941030541,
    0x20202020202020202020546050346,
    0x20202020202020303020541050341,
    0x20202020202020303020541050341,
    0x20202020202020202020546050346,
    0x20202020202020202020202020202020202020202020202020202020202020202020303020d46460d0546050746460746460346,
    0x20202020202020303020541050341,
    0x54c05034c,
    0x30303030303030303030541050341,
    0x572050372,
    0x20202020202020303020541050341,
    0x20202020202020303020541050341,
    0x40404040504050303040541050341,
    0x20202020202020303020541050341,
    0x20202020202020303020541050341,
    0x97109090571050303710571050371,
    0x546050346,
    0x6060606060606060605050605030303060946090905460503034609460909054605030346020202020202020303020546050346,
    0x90a090205be020303020547050347,
    0x4840,
    0x202404840,
    0x97109090571050303710571050371,
    0x504050346,
    0x404040451,
    0x40404044d,
    0x404030546,
    0x404040453,
    0x404040440,
    0x441,
    0x440,
    0x504050346,
    0x504050346,
    0x504050346,
    0x504050346,
    0x504050346,
    0x504050352,
    0x504050346,
    0x504050346,
    0x504050346,
    0x90804020504020303020504050352,
    0x440,
    0x441,
    0x840400440,
    0x440,
    0x571050340,
    0x450044040,
    0x4840,
    0x571050340,
    0x971030540,
    0x571050371,
    0x571050340,
    0x571050340,
    0x540050340,
    0xd71720d0540050772710740400340,
    0x571050340,
    0x540050340,
    0x4840,
    0x572050372,
    0x571050340,
    0x571050340,
    0x571050340,
    0x97209090572050303720572050372,
    0x240,
    0x4840,
    0x555050355,
    0x30303030303030303030541050341,
    0x30303030303030303030441040241,
    0x303037373,
    0x30303030303030303030541050341,
    0x30303030303030303030941030541,
    0x30303030303030303030546050346,
    0x30303030303030303030541050341,
    0x30303030303030303030541050341,
    0x30303030303030303030546050346,
    0x30303030303030303030303030303030303030303030303030303030303030303030303030d46460d0546050746460746460346,
    0x30303030303030303030541050341,
    0x30303030303030303030547050347,
    0x303034a4a,
    0x30303030303030303030547050347,
    0x30303030303030303030541050341,
    0x50505050505050303050541050341,
    0x30303030303030303030541050341,
    0x30303030303030303030541050341,
    0x30303030303030303030546050346,
    0x546050346,
    0x7070707070707070705050705030303070946090905460503034609460909054605030346030303030303030303030546050346,
    0x20202020202020202020441040241,
    0x20202020202020202020841020441,
    0x20202020202020202027145717145,
    0x20202020202020202020441040241,
    0x20202020202020202020441040241,
    0x20202020202020202027676767676,
    0x20202020202020202020202020202020202020202020202020202020202020202020202020c46460c0446040646460646460246,
    0x449040249,
    0x849020449,
    0x4848484848,
    0x449040249,
    0x449040249,
    0x4949494949,
    0xc49490c0449040649490649490249,
    0x30303030303030202030441040241,
    0x30303020303020303030841020441,
    0x30303030303030b47034848484847,
    0x30303030303030202030441040241,
    0x30303030303030202030441040241,
    0x30303030303030b5c037e777e7e5c,
    0x30303030303030303030303030303030303030303030303030303030303030303030202030c46460c0446040646460646460246,
    0x20202020202020202020441040241,
    0x472040272,
    0x30303030303030202030441040241,
    0x44c04024c,
    0x20202020202020202020441040241,
    0x20202020202020202020441040241,
    0x40404040404040202040441040241,
    0x20202020202020202020441040241,
    0x20202020202020202020441040241,
    0x87108080471040202710471040271,
    0x446040246,
    0x6060606060606060604040604020202060846080804460402024608460808044604020246020202020202020202020446040246,
    0x84908080449040202490442040242,
    0x449040249,
    0x443040243,
    0x472040272,
    0x472040272,
    0x442040242,
    0x84908080449040202490442040242,
    0x449040249,
    0x30303030303030202030441040241,
    0x30303030303030202030442040242,
    0x30303030303030202030441040241,
    0x50505050405040202050441040241,
    0x30303030303030202030441040241,
    0x30303030303030202030441040241,
    0x30303030303030202030442040242,
    0x446040246,
    0x7070707070707070704040704020202070846080804460402024608460808044604020246030303030303030202030446040246,
    0x202027140,
    0x202024f40,
    0x202027140,
    0x202024646,
    0x4840,
    0x4840,
    0x4840,
    0x4848,
    0xb40034840,
    0xb40034840,
    0xb40034840,
    0xb57034646,
    0x202027140,
    0x4840,
    0xb40034840,
    0x4840,
    0x202027140,
    0x202027140,
    0x404047140,
    0x202027140,
    0x202026640,
    0x4b4b404040,
    0x4040,
    0x60606067171407373400202024040,
    0x4848484242,
    0x4840,
    0x4343,
    0x4840,
    0x4840,
    0x4240,
    0x4848404040,
    0x4848,
    0xb40034840,
    0xb74034242,
    0xb40034840,
    0xd05404840,
    0xb40034840,
    0xb40034840,
    0xb54034040,
    0x4040,
    0x177107074848404848400b71034040,
    0x4840,
    0x4240,
    0x547,
    0x547,
    0x547,
    0x540,
    0x540,
    0x547,
    0xd05404040,
    0x905400540,
    0x540,
    0x50505050905400505050905400540,
    0x547,
    0x547,
    0x541,
    0x905740574,
    0x547,
    0x40405040905470405040202740547,
    0x540,
    0x540]) tabs_bad (by decide +kernel)
  exact batch_ok (hs := [0x540,
    0x547,
    0x540,
    0x905740574,
    0x405040252,
    0x50505050405040202050405040247,
    0x547,
    0x50505050905470505050905a60547,
    0x50505050405040202050442040242,
    0xd05744242,
    0x547,
    0x40404040905470404040202020547,
    0x547,
    0x547,
    0x547,
    0x540,
    0x404030546,
    0x404030546,
    0x404030546,
    0x40403054e,
    0x202020546,
    0x202020546,
    0x202020546,
    0x20202054e,
    0x547,
    0x547,
    0x547,
    0x540,
    0x541,
    0x541,
    0x541,
    0x547,
    0x547,
    0x547,
    0x547,
    0x540,
    0x90503054d,
    0x90503054d,
    0x90503054d,
    0x905030575,
    0x905030551,
    0x905030551,
    0x905030551,
    0x905030574,
    0x547,
    0x404030546,
    0x202020546,
    0x547,
    0x541,
    0x547,
    0x90503054d,
    0x905030551,
    0x905030568,
    0x540,
    0xa0a050309a2030202020942030542,
    0x404030546,
    0xc0905030404030905030905030542,
    0x404030546,
    0x404030546,
    0x404030542,
    0x80805030404030202020404030542,
    0x943030543,
    0x972030542,
    0x202020546,
    0x202020546,
    0x202020546,
    0x202020546,
    0x2020202020202020202020202054e,
    0x202020546,
    0x547,
    0x541,
    0x905750575,
    0x547,
    0x60605060905470905a50202020547,
    0x547,
    0x110905070905470905a40905030547,
    0x905750575,
    0x541,
    0x547,
    0x541,
    0x905740542,
    0x547,
    0x110905070905470905740905030547,
    0x547,
    0x541,
    0x547,
    0x905030540,
    0x940030540,
    0x1140050709405d0905400940030540,
    0x90503054d,
    0x905030551,
    0x90503054e,
    0x90503054d,
    0x110905030905030905030905030542,
    0x90503054d,
    0x905030547,
    0x905030542,
    0xa0905030905030202020905030542,
    0x6060503090503090503020202054e,
    0x905030551,
    0x905030542,
    0x905030551,
    0x110905030905030905030905030542,
    0x11090503090503090503090503055d,
    0x905030542,
    0x905030542,
    0x905030551,
    0x540,
    0x110b050309a3030905030942030542,
    0x110b05030974030905030947030547,
    0x4840,
    0x4840,
    0x347,
    0x340,
    0x347,
    0x303030340,
    0x347,
    0x340,
    0x303020346,
    0x303030353,
    0x347,
    0x347,
    0x341,
    0x347,
    0x740400340,
    0x340,
    0x20202020202020303b70547050347,
    0x5a005037f,
    0x202020352,
    0x303030903030503037f0547050347,
    0x750400340,
    0x471040240,
    0x4840,
    0x20202020202020202020541050341,
    0x20202020202020202020441040241,
    0x202024a4a,
    0x20202020202020202020541050341,
    0x20202020202020202020941030541,
    0x20202020202020202020546050346,
    0x20202020202020202020541050341,
    0x20202020202020202020541050341,
    0x20202020202020202020546050346,
    0x20202020202020202020202020202020202020202020202020202020202020202020202020d46460d0546050746460746460346,
    0x20202020202020202020541050341,
    0x20202020202020202020547050347,
    0x202027373,
    0x20202020202020202020547050347,
    0x20202020202020202020441040241,
    0x20202020202020202020841020441,
    0x20202020202020202024a4a4a4a4a,
    0x20202020202020202020441040241,
    0x20202020202020202020441040241,
    0x20202020202020202027171717171,
    0x20202020202020202020202020202020202020202020202020202020202020202020202020c46460c0446040646460646460246,
    0x20202020202020202020441040241,
    0x20202020202020202020442040242,
    0x202024a4a,
    0x202024a4a,
    0x202024a4a,
    0x202024646,
    0x202024a4a,
    0x202024242,
    0x20202020202020202020942030542,
    0x20202020202020202020947030547,
    0x20202020202020202020547050347,
    0x20202020202020202020541050341,
    0x20202020202020202020441040241,
    0x202024a4a,
    0x40404040404040303040541050341,
    0x40404040404040202040441040241,
    0x404044a4a,
    0x20202020202020202020541050341,
    0x20202020202020202020441040241,
    0x202024a4a,
    0x20202020202020202020541050341,
    0x20202020202020202020441040241,
    0x202024a4a,
    0x97d0909057d0507a17d0542050342,
    0x87d0808047d0402027d0442040242,
    0x4b4b4b4242,
    0x546050346,
    0x446040246,
    0x4b4b,
    0x6060606060606060605050605030303060946090905460503034609460909054605030346020202020202020202020546050346,
    0x6060606060606060604040604020202060846080804460402024608460808044604020246020202020202020202020446040246,
    0x60606067373737373730202027373]) tabs_bad (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem checked14 : Covered survivors (patterns 14) := by
  refine join 225 ?_ ?_
  · exact batch_ok (hs := [0x447,
    0x572050372,
    0xa40024840,
    0x447,
    0x447,
    0x447,
    0x441,
    0x447,
    0x447,
    0x447,
    0x804020451,
    0x4840,
    0x247,
    0x571050340,
    0x303034a4a,
    0x44c04024c,
    0x472040272,
    0x4840,
    0x4840,
    0x202027140,
    0x4840,
    0x303404840,
    0x50505054d,
    0x505050553,
    0x505050540,
    0x541,
    0x405040246,
    0x405040246,
    0x541,
    0x940400540,
    0x550054040,
    0x471040240,
    0x4840,
    0x30305034d,
    0x202020346,
    0x202027373,
    0x202024a4a,
    0x202024646,
    0x2020202020202020202020202020202020202020202020202020203030302030302020202050546054646460546050303464646,
    0x2020202020202020202020202030303020202020202020203030202020202020202020202094609094646460303460546054646,
    0x20202020202020ab6027e7e7e7e7e,
    0x202024646,
    0x20202020202020a47024848484847,
    0x202024646,
    0x2020202020202020202020202020202020202020202020202020203030302030302020202050546054646460546050303464646,
    0x2020202020202020202020202030303020202020202020203030203030302030302030302050509050547050303050303050347,
    0x20202020202020a5c027e777e7e5c,
    0x572050372,
    0x972030572,
    0x555050355,
    0x572050372,
    0x572050372,
    0x55b05035b,
    0xd72720d0572050772720772720372,
    0x572050372,
    0x54c05034c,
    0x20202020202020303020547050347,
    0x561050361,
    0x97209090572050303720572050372,
    0x572050372,
    0x572050372,
    0x40404040504050303040547050347,
    0x20202020202020303020547050347,
    0x572050372,
    0x546050346,
    0x572050372,
    0x97109090571050303710571050371,
    0x97109090571050303710571050371,
    0x97109090571050303710571050371,
    0x20202020202020303020547050347,
    0x20202020202020303020547050347,
    0x20202020202020303020546050346,
    0x2020202020202020202020202030303020202020202020203030209460909054605030346094609090546050303460546050346,
    0x40404040504050303040546050346,
    0x546050346,
    0x4040404040404040405050405030303040946090905460503034604040404050405030304094609090546050303460546050346,
    0x20202020202020303020546050346,
    0x2020202020202020202020202030303020202020202020203030209460909054605030346094609090546050303460546050346,
    0x2020202020202020202020202030303020202020202020203030204040404050405030304020202020202020303020547050347,
    0x20202020202020303020546050346,
    0x20202020202020303020546050346,
    0xa40024840,
    0xa40024840,
    0xa40024840,
    0xa74024848,
    0x55b05035b,
    0xa40024840,
    0x4840,
    0x303037140,
    0x4840,
    0xa40024840,
    0xa40024840,
    0xc04404840,
    0xa40024840,
    0xa40024840,
    0x4b4b404040,
    0x4040,
    0x167106064848404848400a71024040,
    0x4840,
    0x4848484848,
    0x555050355,
    0x447,
    0x447,
    0x447,
    0x441,
    0x404040452,
    0x50504050404040504050303040456,
    0x4040404040404030304050405046e,
    0x447,
    0xc04404040,
    0x404040440,
    0x440,
    0x40404040804400404040804400440,
    0x447,
    0x441,
    0x447,
    0x441,
    0x804750475,
    0x447,
    0x40404040804470404040804ae0447,
    0x447,
    0x50504050804470504050303bf0447,
    0x804750475,
    0x441,
    0x447,
    0x441,
    0x804740474,
    0x447,
    0x50504050804470504050303740447,
    0x804400440,
    0x40404046f,
    0x50504050404040504050303040456,
    0x50504050504050303050303050356,
    0x5050405050405030305030305036a,
    0x50504050504050303050303050356,
    0x504050356,
    0x40404040504050303040504050347,
    0x40404040504050303040504050347,
    0x804b0047a,
    0x447,
    0x40404040804470404040804af0447,
    0x40404040504050303040547050347,
    0x40404040504050303040547050347,
    0x447,
    0x50505050804470505050303030447,
    0x447,
    0x447,
    0x447,
    0x441,
    0x447,
    0x447,
    0x447,
    0x441,
    0x447,
    0x447,
    0x447,
    0x441,
    0x804020451,
    0x804020451,
    0x804020451,
    0x80402046d,
    0x504050356,
    0x504050356,
    0x908090905bd050303ad05040503bc,
    0x504050356,
    0x447,
    0x447,
    0x447,
    0x804020451,
    0x804020468,
    0x505020446,
    0x303030446,
    0x303030446,
    0x447,
    0x441,
    0x804740474,
    0x447,
    0x100804060804470804740804020447,
    0x447,
    0x447,
    0x804020440,
    0x840710440,
    0x1040040608405d0804400840020440,
    0x804020451,
    0x80402044d,
    0x804020451,
    0x804020451,
    0x10080402080402080402080402045d,
    0x804020451,
    0x447,
    0x100a04020874020804020847020447,
    0x4840,
    0x4840,
    0x4040,
    0x50572057140400572050303407140,
    0x97109097240720303710540054040,
    0x4b40404b40,
    0x4848,
    0x4848484848,
    0x4848,
    0x50572057240720572050303404040,
    0x50509050540050303050303050340,
    0x4b404b4040,
    0x572050372,
    0x4840,
    0x4840,
    0x4840,
    0x4040,
    0x4840,
    0x4848,
    0x874740474,
    0x4840,
    0x4840,
    0x4840,
    0x4b4b4b4b4b,
    0x546050346,
    0x546050346,
    0x97109090571050303710571050371,
    0x555050355,
    0x247,
    0x202020251,
    0x247,
    0x202020240,
    0x247,
    0x241]) tabs_bad (by decide +kernel)
  refine join 225 ?_ ?_
  · exact batch_ok (hs := [0x202030246,
    0x202030246,
    0x202020346,
    0x202020253,
    0x20202020202020303020547050347,
    0x247,
    0x247,
    0x247,
    0x640400240,
    0x571050340,
    0x650400240,
    0x4840,
    0x571050340,
    0x971030540,
    0x571050371,
    0x571050340,
    0x571050340,
    0x540050340,
    0xd71720d0540050772710740400340,
    0x571050340,
    0x540050340,
    0x4840,
    0x572050372,
    0x4848,
    0x571050340,
    0x571050340,
    0x571050340,
    0x97109090571050303710571050371,
    0x303034a4a,
    0x303037373,
    0x303034646,
    0x3030303030303030303030303030303030303030303030303030303030303030303030303050546054646460546050303464646,
    0x3030303030303030303030303030303030303030303030303030303030303030303030303094609094646460303460546054646,
    0x30303030303030303037171717171,
    0x303034646,
    0x30303030303030303034a4a4a4a4a,
    0x303034646,
    0x3030303030303030303030303030303030303030303030303030303030303030303030303050546054646460546050303464646,
    0x3030303030303030303030303030303030303030303030303030303030303030303030303050509050547050303050303050347,
    0x30303030303030303037171717171,
    0x30303030303030303030547050347,
    0x303034a4a,
    0x303034a4a,
    0x303034a4a,
    0x303037171,
    0x303034a4a,
    0x303035858,
    0x30303030303030303030847020447,
    0x303034a4a,
    0x505054a4a,
    0x303034a4a,
    0x303034a4a,
    0x303035e5e,
    0x4b4b,
    0x70707077373737373730303037373,
    0x97109090571050303710545050345,
    0x3030303030303030303030303030303030303030303030303030309460909054605030346094609090546050303460546050346,
    0x97209090572050303720572050372,
    0x546050346,
    0x5050505050505050505050505030303050946090905460503034605050505050505030305094609090546050303460546050346,
    0x97d0909057d0503037d057d05037d,
    0x3030303030303030303030303030303030303030303030303030309460909054605030346094609090546050303460546050346,
    0x3030303030303030303030303030303030303030303030303030305050505050505030305030303030303030303030547050347,
    0x97209090572050303720572050372,
    0x97d0909057d0503037d0577050377,
    0x202024646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202040446044646460446040202464646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202084608084646460202460446044646,
    0x20202020202020202020446040246,
    0x202024646,
    0x20202020202020202020446040246,
    0x202024545,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202040446044646460446040202464646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202040408040447040202040202040247,
    0x20202020202020202020446040246,
    0x4848,
    0x40449044949490449040202494949,
    0x84908084949490202490449044949,
    0x449040249,
    0x4848,
    0x449040249,
    0x4848,
    0x40449044949490449040202494949,
    0x40408040449040202040202040249,
    0x449040249,
    0x303034646,
    0x3030303030303030303030303030303030303030303030303030302020203020203030303040446044646460446040202464646,
    0x3030303030303030303030303020202030303030303030302020303030303030303030303084608084646460202460446044646,
    0x30303030303030202030446040246,
    0x303034646,
    0x30303030303030202030446040246,
    0x303034646,
    0x3030303030303030303030303030303030303030303030303030302020203020203030303040446044646460446040202464646,
    0x3030303030303030303030303020202030303030303030302020302020203020203020203040408040447040202040202040247,
    0x30303030303030202030446040246,
    0x44c04024c,
    0x84c02044c,
    0x4845484845,
    0x44c04024c,
    0x44c04024c,
    0x4b4b4b4b4b,
    0xc4c720c044c0406724c064c72024c,
    0x442040242,
    0x842020442,
    0x4242424242,
    0x442040242,
    0x442040242,
    0x4242424242,
    0xc42420c0442040642420642420242,
    0x44c04024c,
    0x472040272,
    0x20202020202020202020447040247,
    0x44c04024c,
    0x84c0808044c0402024c044c04024c,
    0x44c04024c,
    0x44c04024c,
    0x40404040404040202040447040247,
    0x20202020202020202020447040247,
    0x44c04024c,
    0x446040246,
    0x44c04024c,
    0x87108080471040202710471040271,
    0x87108080471040202710471040271,
    0x87108080471040202710471040271,
    0x20202020202020202020447040247,
    0x20202020202020202020447040247,
    0x20202020202020202020446040246,
    0x2020202020202020202020202020202020202020202020202020208460808044604020246084608080446040202460446040246,
    0x40404040404040202040446040246,
    0x446040246,
    0x4040404040404040404040404020202040846080804460402024604040404040404020204084608080446040202460446040246,
    0x20202020202020202020446040246,
    0x2020202020202020202020202020202020202020202020202020208460808044604020246084608080446040202460446040246,
    0x2020202020202020202020202020202020202020202020202020204040404040404020204020202020202020202020447040247,
    0x20202020202020202020446040246,
    0x20202020202020202020446040246,
    0x449040249,
    0x40404040404040202040447040247,
    0x40404040404040202040447040247,
    0x449040249,
    0x442040242,
    0x446040246,
    0x84308080443040202430443040243,
    0x443040243,
    0x20202020202020202020442040242,
    0x442040242,
    0x443040243,
    0x472040272,
    0x472040272,
    0x442040242,
    0x84908080449040202490449040249,
    0x30303030303030202030447040247,
    0x84208080442040202420442040242,
    0x3030303030303030303030303020202030303030303030302020308460808044604020246084608080446040202460446040246,
    0x84908080449040202490449040249,
    0x444040244,
    0x5050505050505050504040504020202050846080804460402024605050505040504020205084608080446040202460446040246,
    0x87108080471040202710471040271,
    0x3030303030303030303030303020202030303030303030302020308460808044604020246084608080446040202460446040246,
    0x3030303030303030303030303020202030303030303030302020305050505040504020205030303030303030202030447040247,
    0x84908080449040202490449040249,
    0x87108080471040202710471040271,
    0x20202020202020202027373737373,
    0x20202020202020202027676767676,
    0x20202020202020202027171717171,
    0x202027373,
    0x20202020202020202020447040247,
    0x20202020202020202020447040247,
    0x4949494949,
    0x4949494949,
    0x4848484848,
    0x4848,
    0x449040249,
    0x472040272,
    0xb0b0b030b74030303035959595959,
    0xb0b0b030b7b030303037e777e7e77,
    0xb0b0b030b57030303034848484848,
    0xb74034848,
    0x80b08030474030202030447040247,
    0x80b080304b9030202030447040247,
    0x4840,
    0x4840,
    0x4840,
    0x4848,
    0x4240,
    0x4240,
    0x4240,
    0x4242,
    0x4840,
    0x4840,
    0x202027373,
    0x4848,
    0x4848484848,
    0x4840,
    0x4840,
    0x404044040,
    0x202024040,
    0x4840,
    0x4040,
    0x4840,
    0x4b4b404040,
    0x4b4b404040,
    0x4b4b404040,
    0x202024040,
    0x202027373,
    0x202027171,
    0x20202020202027373407140714040,
    0x404044040,
    0x4040,
    0x40404047171400404045454404040,
    0x202024040,
    0x20202020202027373405454404040,
    0x20202020202020404040202024040,
    0x202024040,
    0x202024040,
    0x4848,
    0x404047575,
    0x404045959,
    0x4848,
    0x4242,
    0x4040,
    0x4343434343,
    0x4343,
    0x202024242,
    0x4240]) tabs_bad (by decide +kernel)
  refine join 225 ?_ ?_
  · exact batch_ok (hs := [0x4343,
    0x4840,
    0x4840,
    0x4240,
    0x4848484848,
    0xb74034848,
    0x4242424242,
    0x134071030b40034848407140714040,
    0x4848404040,
    0x4040,
    0x157105404848400d05405454404040,
    0x4b404b4040,
    0x136060030b60034848405454404040,
    0x134005030b40030d05400b40034040,
    0x4848404040,
    0x4b4b404040,
    0x202027140,
    0x202024f4f,
    0x202024f40,
    0x20202020202020202027171717171,
    0x202027140,
    0x202024646,
    0x20202020202020202020847020447,
    0x20202020202020202027676767676,
    0x4840,
    0x4848,
    0x4840,
    0x4848484848,
    0x4840,
    0x4848,
    0x849020449,
    0x4949494949,
    0x303404840,
    0x303714848,
    0x303404840,
    0x30303030303030303574848484848,
    0x303404840,
    0x303574646,
    0x30303020303020303740847020447,
    0x30303030303030303b27e777e7e77,
    0x202027140,
    0x4840,
    0x303404840,
    0x4840,
    0x202027140,
    0x202024f40,
    0x404044f40,
    0x202024f40,
    0x202026640,
    0x4b4b404040,
    0x4040,
    0x60606064f4f404f4f400202024040,
    0x4848484242,
    0x4840,
    0x4343,
    0x4840,
    0x4840,
    0x4240,
    0x4848404040,
    0x4848,
    0x303404840,
    0x303744242,
    0x303404840,
    0x540054840,
    0x303404840,
    0x303404840,
    0x303404040,
    0x4040,
    0x70771404848404848400303404040,
    0x20202020202020202024f4f4f4f4f,
    0x20202020202020202020447040247,
    0x202025858,
    0x4848484848,
    0x455040255,
    0x4848,
    0xb500b717150710303504848484848,
    0x87108080471040202710471040271,
    0x4848484848,
    0x50505054d,
    0x505050553,
    0x505050540,
    0x541,
    0x405040246,
    0x405040246,
    0x50505054d,
    0x50505054d,
    0x505050551,
    0x50505054d,
    0x50505054d,
    0x505050547,
    0x505050547,
    0x505020446,
    0x505050553,
    0x505050553,
    0x505050553,
    0x505050547,
    0x505050553,
    0xd09050d05050509057b0905b50575,
    0x50505054e,
    0x50505054e,
    0x505050540,
    0x505050540,
    0x505050540,
    0xd09050d0505050905400905400540,
    0x505050540,
    0x505050540,
    0x505050540,
    0x541,
    0x541,
    0x541,
    0x541,
    0x547,
    0x905740574,
    0x905740574,
    0x505050540,
    0x505050540,
    0x505050547,
    0x540,
    0x905400540,
    0x905400540,
    0x547,
    0x405040246,
    0x405040246,
    0x405040246,
    0x405040246,
    0x405040246,
    0x405040246,
    0xc09050c0405040605740605740274,
    0x405040246,
    0x405040246,
    0x40504027c,
    0x905740574,
    0x905b4057a,
    0x50505054d,
    0x505050553,
    0x505050540,
    0x541,
    0x405040246,
    0x405040246,
    0x40404030404030303030505050552,
    0x4040403040403030303050505054e,
    0x4040403040403030303050505054d,
    0x40403054e,
    0x40404030404030202030405040247,
    0x40404030404030202030405040247,
    0x20202020202020202020505050552,
    0x2020202020202020202050505054e,
    0x2020202020202020202050505054e,
    0x20202054e,
    0x20202020202020202020405040247,
    0x20202020202020202020405040247,
    0x50505054d,
    0x505050553,
    0x505050540,
    0x541,
    0x405040246,
    0x405040246,
    0x505050569,
    0x50505054e,
    0x505050547,
    0x547,
    0x405040274,
    0x405040269,
    0x50505054d,
    0x50505054f,
    0x505050540,
    0x541,
    0x405040246,
    0x405040246,
    0x90905030505030303030505050552,
    0x9090503050503030303050505054e,
    0x9090503050503030303050505056b,
    0x905030564,
    0x80905030405030202030405040252,
    0x80905030405030202030405040252,
    0x90905030505030303030505050552,
    0x9090503050503030303050505054e,
    0x90905030505030303030505050574,
    0x905030564,
    0x80905030405030202030405040252,
    0x80905030405030202030405040252,
    0x541,
    0x541,
    0x541,
    0x547,
    0x940400540,
    0x940400540,
    0x940400540,
    0x957570557,
    0x541,
    0x940400540,
    0x975030575,
    0x4040403040403040404040404054e,
    0x404030542,
    0x40403054e,
    0x80805030943030905430404030543,
    0x404030543,
    0x202020552,
    0x202020552,
    0x20202054e,
    0x20202020202020905aa0905a905ba,
    0x20202054e,
    0x20202054e,
    0x2020202020202040404020202054e,
    0x541,
    0x541,
    0x541,
    0x547,
    0x905750575,
    0x905740574,
    0x905750575,
    0x905740574,
    0x547,
    0x547,
    0x905740574,
    0x905740574,
    0x541,
    0x940400540,
    0x943430543,
    0x940400540,
    0x940400540,
    0x940400540,
    0x1140050309400309054009405f0540,
    0x9405f0540,
    0x110905030905030905a80905a70575]) tabs_bad (by decide +kernel)
  exact batch_ok (hs := [0x905030563,
    0x905030563,
    0x110905030905030905740905740574,
    0x110905030943030905430905030543,
    0x110905030974030905740905030574,
    0x954400540,
    0x940030540,
    0x943030543,
    0x972030572,
    0x550054040,
    0x471040240,
    0x4840,
    0x550054040,
    0x950400540,
    0x557054848,
    0x550054040,
    0x550054040,
    0x540054040,
    0xd67500d0540057150674040404040,
    0x550054040,
    0x540055f40,
    0x4840,
    0x550055750,
    0x471040240,
    0x871020440,
    0x4848484848,
    0x471040240,
    0x471040240,
    0x4b404b4040,
    0xc71720c0440040672710640400240,
    0x471040240,
    0x449040249,
    0x4840,
    0x4840,
    0x4840,
    0x4848,
    0x4840,
    0x4848,
    0x972740572,
    0x974740574,
    0x572054242,
    0x550054040,
    0x471040240,
    0x4840,
    0x4040404040404030304054705b847,
    0x40404040404040202040447040247,
    0x404045a5a,
    0x2020202020202020202054705bb47,
    0x20202020202020202020447040247,
    0x202025a5a,
    0x550054040,
    0x471040240,
    0x4840,
    0x546054946,
    0x446040246,
    0x4848,
    0x54f054040,
    0x471040240,
    0x4840,
    0x97d0909057d0503037d057d05b37d,
    0x87808080478040202780478040278,
    0x4b4b4b4b4b,
    0x95009090550050303500550057450,
    0x87208080472040202720472040272,
    0x4b4b4b4b4b,
    0x303404040,
    0x341,
    0x30305034d,
    0x30305034e,
    0x30305034d,
    0x3030303030303030305030303034e,
    0x30305034d,
    0x30305034e,
    0x3030302030302030305030302034e,
    0x3030303030303030305030303034e,
    0x202020346,
    0x20202034e,
    0x202020346,
    0x2020202020202020202030303034d,
    0x202020346,
    0x202020370,
    0x20202020202020202020303020347,
    0x20202020202020202020303030352,
    0x30305034d,
    0x202020346,
    0x303050356,
    0x303040346,
    0x303040346,
    0x341,
    0x303050340,
    0x30305034d,
    0x303050351,
    0x303050342,
    0x30305034d,
    0x303050347,
    0x30305034d,
    0x707090905ab050303420303050342,
    0x303050342,
    0x575050342,
    0x202020342,
    0x202020346,
    0x202020346,
    0x202020346,
    0x606060605b1050303420202020342,
    0x565050365,
    0x4840,
    0x4840,
    0xb7d0b0d057d0503037d077dac037d,
    0x87d0808047d0402027d047d04027d,
    0x4b4b4b4b4b,
    0x202020202020202020207476c0347,
    0x20202020202020202020447040247,
    0x202027979,
    0x202027373,
    0x202024a4a,
    0x202024646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202050546054646460546050303464646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202094609094646460303460546054646,
    0x20202020202020202027171717171,
    0x202024646,
    0x20202020202020202027371737371,
    0x202024646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202050546054646460546050303464646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202050509050547050303050303050347,
    0x20202020202020202027171717171,
    0x20202020202020202020547050347,
    0x202027373,
    0x202027373,
    0x202027373,
    0x202027171,
    0x202027373,
    0x202025858,
    0x20202020202020202020847020447,
    0x202024646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202040446044646460446040202464646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202084608084646460202460446044646,
    0x20202020202020202020446040246,
    0x202024646,
    0x20202020202020202020446040246,
    0x202024646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202040446044646460446040202464646,
    0x2020202020202020202020202020202020202020202020202020202020202020202020202040408040447040202040202040247,
    0x20202020202020202020446040246,
    0x20202020202020202020447040247,
    0x20202020202020202027171717171,
    0x20202020202020202027171717171,
    0x20202020202020202024a4a4a4a4a,
    0x202027171,
    0x20202020202020202020447040247,
    0x20202020202020202020447040247,
    0x202027373,
    0x202024a4a,
    0x202024a4a,
    0x202024a4a,
    0x20202020202020202024a4a4a4a4a,
    0x202024a4a,
    0x202024646,
    0x20202020202020202020847020447,
    0x20202020202020202027171717171,
    0x202024a4a,
    0x202024242,
    0x20202020202020202024a4a4a4a4a,
    0x20202020202020202020447040247,
    0x202025858,
    0x202027373,
    0x202024a4a,
    0x404047373,
    0x404044a4a,
    0x202027373,
    0x202024a4a,
    0x202027373,
    0x202024a4a,
    0x4b4b4b4242,
    0x4b4b4b4242,
    0x4949,
    0x4b4b,
    0x60606067373737373730202027373,
    0x60606064f4f4f4f4f4f0202024f4f,
    0x20202020202020202020542050342,
    0x20202020202020202020442040242,
    0x202024242,
    0x2020202020202020202020202020202020202020202020202020209460909054605030346094609090546050303460546050346,
    0x2020202020202020202020202020202020202020202020202020208460808044604020246084608080446040202460446040246,
    0x20202020202027373734a4a4a4a4a,
    0x40404040404040303040546050346,
    0x40404040404040202040446040246,
    0x404047373,
    0x544050344,
    0x444040244,
    0x4444,
    0x4040404040404040404040404030303040946090905460503034604040404040404030304094609090546050303460546050346,
    0x4040404040404040404040404020202040846080804460402024604040404040404020204084608080446040202460446040246,
    0x40404047373730404047373737373,
    0x20202020202020202020546050346,
    0x20202020202020202020446040246,
    0x202026262,
    0x2020202020202020202020202020202020202020202020202020209460909054605030346094609090546050303460546050346,
    0x2020202020202020202020202020202020202020202020202020208460808044604020246084608080446040202460446040246,
    0x20202020202027373737373737373,
    0x2020202020202020202020202020202020202020202020202020204040404040404030304020202020202020202020547050347,
    0x2020202020202020202020202020202020202020202020202020204040404040404020204020202020202020202020447040247,
    0x20202020202020404040202027373,
    0x20202020202020202020546050346,
    0x20202020202020202020446040246,
    0x202027373,
    0x20202020202020202020546050346,
    0x20202020202020202020446040246,
    0x202025e5e]) tabs_bad (by decide +kernel)

theorem classified_all {t : Formula} {x : ℕ} (hw : weight t + 2 ≤ 16)
    (v : valid t (.atom x)) (b : Basis t x) : ∃ p ∈ survivors, Basis p 0 := by
  apply classified _ hw v b
  intro w h
  interval_cases w
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14

def row (i : ℕ) := survivors[i]?.getD (.atom 0)

def outerN : Formula → Bool
  | neg (imp (imp _ (atom 0)) _) => true
  | _ => false

def extract : Formula → Formula
  | imp (imp _ a) _ => a
  | _ => atom 0

theorem outerN_no {p : Formula} (g : outerN p = true) : ¬ Basis p 0 := by
  unfold outerN at g
  split at g
  · rename_i s t
    intro b
    have sat : ∀ v, interp extract imp v (neg (imp (imp s (atom 0)) t)) = v 0 := by
      intro v; rfl
    have d := b (imp (atom 0) (atom 0)) (imp (atom 1) (atom 1)) (by intro v; simp [evalBool])
    have e := sound extract imp sat d atom
    contradiction
  · contradiction

theorem identified (b : Basis (row 26) 0) : Basis (row 9) 0 :=
  move (Derives.subst (fun i => atom (if i = 2 then 1 else i))
    (Derives.givenEq (lhs := row 9) (rhs := atom 0))) b

def active := [0,1,2,3,4,5,6,7,8,9,10,11,12,17,18,19,20,21,23,24,25,27]

theorem listcheck : survivors.all (fun p =>
    outerN p || decide (p = row 26) || decide (p ∈ active.map row)) = true := by
  decide +kernel

theorem classify_active {t : Formula} {x : ℕ} (hw : weight t + 2 ≤ 16)
    (v : valid t (.atom x)) (b : Basis t x) : ∃ i ∈ active, Basis (row i) 0 := by
  obtain ⟨p, hp, hb⟩ := classified_all hw v b
  have g := List.all_eq_true.mp listcheck p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_map] at g
  rcases g with (gn | ge) | ⟨i, hi, rfl⟩
  · exact (outerN_no gn hb).elim
  · subst p; exact ⟨9, by decide, identified hb⟩
  · exact ⟨i,hi,hb⟩

def tableA : Table := ⟨5, 152769, 225177225628513427609384734855757⟩
def tableB : Table := ⟨5, 152769, 144205999843007151148095500371531⟩

def remaining := [0,1,2,3,4,5,6,7,8,9,10,11,12,17,18,19,20,21]

theorem active_check : active.all (fun i => decide (i ∈ remaining) ||
    (decide (width (row i) ≤ 3) &&
      (holds tableA (row i) (atom 0) || holds tableB (row i) (atom 0)))) = true := by
  decide +kernel

theorem classify18 {t : Formula} {x : ℕ} (hw : weight t + 2 ≤ 16)
    (v : valid t (.atom x)) (b : Basis t x) : ∃ i ∈ remaining, Basis (row i) 0 := by
  obtain ⟨i, hi, hb⟩ := classify_active hw v b
  have g := List.all_eq_true.mp active_check i hi
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at g
  rcases g with hh | ⟨wt, hm | hm⟩
  · exact ⟨i,hh,hb⟩
  · exact (bad_no_basis (m := tableA) (by decide +kernel) wt hm hb).elim
  · exact (bad_no_basis (m := tableB) (by decide +kernel) wt hm hb).elim

end CNFinite

end OMA.S_boolean_identity_implies_not_16

/-! ## Reduction by substitution -/

namespace OMA.S_boolean_identity_implies_not_16.CNFinite
open Formula

theorem refute {α : Type} (n : α → α) (c : α → α → α) {t : Formula}
    (failure : ∃ a, n (n a) ≠ a) (model : ∀ v, interp n c v t = v 0) : ¬ Basis t 0 := by
  intro b
  obtain ⟨a, ha⟩ := failure
  have d := b (.neg (.neg (.atom 0))) (.atom 0) (by intro v; simp [evalBool])
  exact ha (sound n c model d (fun _ => a))

def change2 (i : ℕ) : Formula := if i = 2 then neg (atom i) else atom i

def core := [0,1,2,3,4,5,6,7,9,11,12,17,18,19,20]

theorem coreCheck : remaining.all (fun i =>
    decide (i ∈ core) || decide (i = 8) || decide (i = 10) || decide (i = 21)) = true := by
  decide +kernel

theorem classify15 {t : Formula} {x : ℕ} (hw : weight t + 2 ≤ 16)
    (v : valid t (.atom x)) (b : Basis t x) : ∃ i ∈ core, Basis (row i) 0 := by
  obtain ⟨i, hi, hb⟩ := classify18 hw v b
  have g := List.all_eq_true.mp coreCheck i hi
  simp only [Bool.or_eq_true, decide_eq_true_eq] at g
  rcases g with ((hi' | rfl) | rfl) | rfl
  · exact ⟨_, hi', hb⟩
  · exact ⟨4, by decide, move (Derives.subst change2
      (Derives.givenEq (lhs := row 4) (rhs := atom 0))) hb⟩
  · exact ⟨5, by decide, move (Derives.subst change2
      (Derives.givenEq (lhs := row 5) (rhs := atom 0))) hb⟩
  · exact ⟨6, by decide, move (Derives.subst change2
      (Derives.givenEq (lhs := row 6) (rhs := atom 0))) hb⟩

theorem closeCases
    (h0 : ¬ Basis (row 0) 0)
    (h1 : ¬ Basis (row 1) 0)
    (h2 : ¬ Basis (row 2) 0)
    (h3 : ¬ Basis (row 3) 0)
    (h4 : ¬ Basis (row 4) 0)
    (h5 : ¬ Basis (row 5) 0)
    (h6 : ¬ Basis (row 6) 0)
    (h7 : ¬ Basis (row 7) 0)
    (h9 : ¬ Basis (row 9) 0)
    (h11 : ¬ Basis (row 11) 0)
    (h12 : ¬ Basis (row 12) 0)
    (h17 : ¬ Basis (row 17) 0)
    (h18 : ¬ Basis (row 18) 0)
    (h19 : ¬ Basis (row 19) 0)
    (h20 : ¬ Basis (row 20) 0)
    : ¬ (∃ (t : Formula) (x : ℕ), weight t + 2 ≤ 16 ∧ valid t (.atom x) ∧
      ∀ p q : Formula, valid p q → Derives t (.atom x) p q) := by
  rintro ⟨t, x, hw, v, b⟩
  obtain ⟨i, hi, hb⟩ := classify15 hw v b
  simp only [core, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 hb
  · exact h1 hb
  · exact h2 hb
  · exact h3 hb
  · exact h4 hb
  · exact h5 hb
  · exact h6 hb
  · exact h7 hb
  · exact h9 hb
  · exact h11 hb
  · exact h12 hb
  · exact h17 hb
  · exact h18 hb
  · exact h19 hb
  · exact h20 hb

end OMA.S_boolean_identity_implies_not_16.CNFinite

/-! ## Three finite countermodels -/

/- The three finite obstructions use coordinate projection, an affine map modulo
seven and cyclic permutation of the coordinates, respectively. -/
namespace CN0
abbrev T := Bool × Bool × Bool
def N (x : T) : T := (false, x.1, false)
def C (x y : T) : T := (x.2.2, x.1, y.2.1)
theorem law (x y z : T) : C (C (C x y) (C y z)) (N (C y (N z))) = y := rfl
theorem bad : ∃ a : T, N (N a) ≠ a := ⟨(true,false,false), by decide⟩
end CN0

namespace CN1
abbrev T := Fin 7
def C (x y : T) : T := 3*x + y
def N (x : T) : T := 2*x
theorem law : ∀ x y z : T, C (C x (C y z)) (N (C y (N (C x z)))) = y := by decide +kernel
theorem bad : ∃ a : T, N (N a) ≠ a := ⟨1, by decide⟩
end CN1

namespace CN20
abbrev T := Bool × Bool × Bool
def N (x : T) : T := (!x.2.2, !x.1, !x.2.1)
def C (x y : T) : T := (!x.2.1 || y.1, !x.2.2 || y.2.1, !x.1 || y.2.2)
theorem one : ∀ p q r : Bool,
    (!(!p || !q) || !(!(!(!q) || r) || (!q || p))) = q := by decide
theorem law (x y z : T) :
    C (C x (N y)) (N (C (C (N y) z) (C y x))) = y :=
  Prod.ext (one x.2.2 y.1 z.1) (Prod.ext (one x.1 y.2.1 z.2.1) (one x.2.1 y.2.2 z.2.2))
theorem bad : ∃ a : T, N (N a) ≠ a := ⟨(true,false,false), by decide⟩
end CN20

/-! ## Common tree operations -/

namespace CNTree

inductive T where
  | leaf
  | N (x : T)
  | I (x y : T)

open T

def sz : T → ℕ
  | leaf => 1
  | N x => sz x + 1
  | I x y => sz x + sz y + 1

abbrev K (x y : T) := I x (N y)
def isK : T → Prop
  | I _ (N _) => True
  | _ => False

def bin : T → Prop
  | I _ _ => True
  | _ => False

def un : T → Prop
  | N _ => True
  | _ => False

theorem bad : ∃ a : T, N (N a) ≠ a := ⟨leaf, by intro h; cases h⟩

abbrev Rule := T → T → T → Prop
def FunR (E : Rule) := ∀ {s r z w}, E s r z → E s r w → z = w

open Classical in
noncomputable def useRule (E : Rule) (s t : T) :=
  if h : ∃ z, ∃ r, t = N r ∧ E s r z then h.choose else I s t

theorem applyRule {E : Rule} (hf : FunR E) {s r z : T} (h : E s r z) :
    useRule E s (N r) = z := by
  unfold useRule
  have H : ∃ z, ∃ r', N r = N r' ∧ E s r' z := ⟨_,_,rfl,h⟩
  rw [dif_pos H]
  obtain ⟨r',e,h'⟩ := H.choose_spec
  cases e
  exact hf h' h

theorem how (E : Rule) (s t : T) :
    useRule E s t = I s t ∨ ∃ r, t = N r ∧ E s r (useRule E s t) := by
  unfold useRule
  split
  · rename_i H
    exact .inr H.choose_spec
  · exact .inl rfl

theorem normal {E : Rule} {s t : T} (h : ∀ r z, t = N r → E s r z → False) :
    useRule E s t = I s t := by
  rcases how E s t with o | ⟨r,e,g⟩
  · exact o
  · exact (h _ _ e g).elim

end CNTree

/-! ## Row 2 -/

namespace CN2
open CNTree CNTree.T

inductive Shape : Rule where
  | p {a y d r} : Shape (K (I a y) d) r y
  | q {a d u b} : (¬isK a → sz a ≤ sz u) →
      (∀ A v, u = I A v → ¬isK A → sz A < sz (K a d)) →
      Shape (K a d) (I (N u) b) (N u)

def Next (y r : T) := (∃ d, r = I y d) ∨ ∃ t, Shape y t r
def E (s r y : T) := Shape s r y ∧ Next y r

variable {s r g y z x a b d t u : T}

theorem Shape.is (h : Shape s r y) : isK s := by cases h <;> trivial

theorem Shape.ne (h : Shape s r y) : s ≠ y := by
  cases h
  · apply ne_of_apply_ne sz; simp only [sz]; omega
  · intro e; contradiction

theorem Next.ne (h : Next y r) : y ≠ r := by
  rcases h with ⟨d,rfl⟩|⟨_,h⟩
  · apply ne_of_apply_ne sz; simp only [sz]; omega
  · exact h.ne

theorem Next.loc (h : Next y r) (hk : ¬isK y) : ∃ d, r = I y d :=
  h.resolve_right (by rintro ⟨_,hh⟩; exact hk hh.is)

theorem Next.unary (h : Next s (N r)) : isK s := by
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · contradiction
  · exact h.is

theorem Next.forbid (h : Next s (N (I a t))) (hk : ¬isK a) : sz a < sz s := by
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · contradiction
  · cases h with
    | p => simp only [sz]; omega
    | q _ hq => exact hq _ _ rfl hk

theorem mixed (h : Next y (I (N u) b)) (q : ¬isK (I a y) → sz (I a y) ≤ sz u) :
    y = N u := by
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · exact (I.inj h).1.symm
  · cases h
    have := q (by simp [isK])
    simp only [sz] at this; omega

theorem fn : FunR E := by
  rintro s r z w ⟨h,h'⟩ ⟨g,g'⟩
  cases h with
  | p =>
    cases g with
    | p => rfl
    | q q => exact mixed h' q
  | q q =>
    cases g with
    | p => exact (mixed g' q).symm
    | q => rfl

noncomputable def C := useRule E

theorem eval (x y : T) : C x y = I x y ∨ ∃ r, y = N r ∧ E x r (C x y) :=
  how E _ _

theorem nex (x y : T) : Next x (C x y) := by
  rcases eval x y with e|⟨r,_,h⟩
  · exact .inl ⟨_,e⟩
  · exact .inr ⟨_,h.1⟩

theorem qOrd (h : Next g u) (b : T) : E (K g b) (I (N u) b) (N u) := by
  refine ⟨.q ?_ ?_, .inl ⟨_,rfl⟩⟩
  · intro hn
    obtain ⟨_,rfl⟩ := h.loc hn
    simp only [sz]; omega
  · rintro a v rfl _
    rcases h with ⟨_,h⟩|⟨_,h⟩
    · cases h; simp only [sz]; omega
    · cases h; simp only [sz]; omega

theorem qExc (h : Next (K (I t s) d) u) (hs : isK s) (b : T) :
    E s (I (N u) b) (N u) := by
  have he : ∃ a c, s = K a c := by
    cases s with
    | I a c => cases c <;> try contradiction
               exact ⟨_,_,rfl⟩
    | _ => contradiction
  obtain ⟨a,c,rfl⟩ := he
  refine ⟨.q ?_ ?_, .inl ⟨_,rfl⟩⟩
  · intro _
    rcases h with ⟨_,rfl⟩|⟨_,h⟩
    · simp only [sz]; omega
    · cases h with
      | p => simp only [sz]; omega
      | q hh =>
        have := hh (by simp [isK])
        simp only [sz] at *
        omega
  · rintro A v rfl hk
    rcases h with ⟨_,h⟩|⟨_,h⟩
    · cases h; exact (hk trivial).elim
    · cases h; simp only [sz]; omega

theorem qOK (p b : T) (h : E (C p b) u g) :
    E (C g (N b)) (I (N u) b) (N u) := by
  have hb : un b := by
    rcases eval p b with e|⟨_,rfl,_⟩
    · have hh := h.1.is
      rw [e] at hh
      cases b <;> exact hh
    · trivial
  rcases eval g (N b) with e|⟨r,hr,hh⟩
  · rw [e]; exact qOrd h.2 _
  · cases hr
    have hn := h.2
    clear h
    generalize C g (N b) = s at *
    obtain ⟨a,a'⟩ := hh
    cases a with
    | q => contradiction
    | p =>
      cases b with
      | N => exact qExc hn a'.unary _
      | _ => contradiction

theorem clean (p b y : T) : C (I (C p b) y) (N b) = K (I (C p b) y) b := by
  apply normal
  rintro r w he ⟨h,h'⟩
  cases he
  rcases eval p b with e|⟨r,rfl,g⟩
  · rw [e] at h
    cases h with
    | p => exact h'.ne rfl
    | q q =>
      have := q (by simp [isK])
      simp only [sz] at this
      omega
  · generalize C p (N r) = a at *
    cases h
    have ha := h'.unary
    rename_i t _
    have hk : ¬isK (I t w) := by
      cases w <;> simp [isK] at *
    obtain ⟨_,rfl⟩ := g.2.loc hk
    have := h'.forbid hk
    simp only [sz] at this
    omega

theorem law (p b y : T) :
    C (C (C (C p b) y) (N b)) (N (C y b)) = y := by
  rcases eval (C p b) y with e|⟨r,rfl,h⟩
  · rw [e,clean]
    exact applyRule (E:=E) fn ⟨.p, nex y b⟩
  · have hh : C (N r) b = I (N r) b := by
      apply normal
      rintro u t _ g
      exact g.1.is
    rw [hh]
    exact applyRule (E:=E) fn (qOK p b h)

end CN2

/-! ## Row 3 -/

namespace CN3
open CNTree CNTree.T

def R : T → ℕ
  | I _ y => sz y
  | _ => 0

inductive Q : Rule where
  | mk {s y b} : R s < sz (I y b) → (bin s ∨ ¬un y) → Q s (I y b) y

theorem fn : FunR Q := by
  intro s r z w h g
  cases h; cases g; rfl

open Classical in
noncomputable def C : T → T → T
  | I p (I y (N b)), t =>
    if t = N (C y b) then y else useRule Q (I p (I y (N b))) t
  | s,t => useRule Q s t

inductive P : Rule where
  | mk {p y b} : P (I p (I y (N b))) (N (C y b)) y

theorem casesP (s t : T) : P s t (C s t) ∨ C s t = useRule Q s t := by
  unfold C
  split
  · rename_i a b c
    split
    · rename_i e; rw [e]; exact .inl .mk
    · exact .inr rfl
  · exact .inr rfl

theorem howC (s t : T) :
    C s t = I s t ∨ P s t (C s t) ∨ ∃ r, t = N r ∧ Q s r (C s t) := by
  rcases casesP s t with h|h
  · exact .inr (.inl h)
  · rw [h]
    exact (how Q s t).imp_right Or.inr

theorem bound (s t : T) : sz (C s t) ≤ sz (I s t) := by
  rcases howC s t with h|h|⟨r,rfl,h⟩
  · rw [h]
  · generalize C s t = z at *
    cases h; simp only [sz]; omega
  · generalize C s (N r) = z at *
    cases h; simp only [sz]; omega

theorem PH {s t z : T} (h : P s (N t) z) : sz t < R s := by
  cases h
  simp only [R,sz]
  rename_i p b
  have hh := bound z b
  simp only [sz] at hh
  omega

theorem actQ {s r z : T} (h : Q s r z) : C s (N r) = z := by
  rcases casesP s (N r) with a|a
  · have := PH a
    cases h
    omega
  · exact a.trans (applyRule (E:=Q) fn h)

theorem unord (x s : T) (hx : ¬ un x) : C s x = I s x := by
  rcases howC s x with h|h|⟨_,rfl,_⟩
  · exact h
  · generalize C s x = z at h
    cases h
    exact (hx trivial).elim
  · exact (hx trivial).elim

theorem qsmall {s t z : T} (h : Q s t z) : sz z < sz t := by
  cases h; simp only [sz]; omega

theorem psmall {s t z : T} (h : P s t z) : sz z < R s := by
  cases h; simp only [R,sz]; omega

theorem binary_in (s t a : T) (hp : C s t = N a) : bin s := by
  rcases howC s t with h|h|⟨r,rfl,h⟩
  · rw [hp] at h; contradiction
  · rw [hp] at h; cases h; trivial
  · rw [hp] at h; cases h; simp [un] at *; assumption

theorem notUn (a x : T) : ¬un (C (N a) x) := by
  intro h
  generalize he : C (N a) x = w at h
  cases w with
  | N y => exact binary_in _ _ _ he
  | _ => contradiction

theorem binary_left {x b k : T} (e : C x (N b) = k) (hu : un k) :
    bin x ∧ ¬un b := by
  rcases howC x (N b) with h|h|⟨r,hr,h⟩
  · rw [← e,h] at hu; contradiction
  · rw [e] at h
    cases h
    refine ⟨trivial, ?_⟩
    cases k with
    | N a => exact notUn _ _
    | _ => contradiction
  · cases hr; rw [e] at h
    cases h with
    | mk _ hh => exact ⟨hh.resolve_right (not_not.mpr hu), by simp [un]⟩

theorem plabel {s r z t a : T} (h : P s (N r) z) (g : P s (N t) a) : r = t := by
  cases h; cases g; rfl

theorem rorig {x b k : T} (h : P x (N b) k ∨ Q x b k) : C x b = I x b := by
  by_cases u : un b
  · cases b with
    | N v =>
      rcases h with h|h
      · rcases howC x (N v) with o|g|⟨r,e,g⟩
        · exact o
        · have hh := congrArg sz (plabel h g)
          simp only [sz] at hh; omega
        · cases e
          have hh := PH h
          have hv : R x < sz v := (show ∀ {s r z : T}, Q s r z → R s < sz r by
            intro s r z g; cases g; assumption) g
          simp only [sz] at hh
          omega
      · cases h
    | _ => contradiction
  · exact unord _ _ u

theorem Rbound (s : T) : R s ≤ sz s := by
  cases s <;> simp [R,sz]; omega

theorem nextQ (p x b k : T) (e : C x (N b) = k)
    (h : P x (N b) k ∨ Q x b k) :
    Q (C (C p b) k) (I x b) x := by
  have sk : sz k < sz (I x b) := by
    rcases h with g|g
    · have := psmall g
      have := Rbound x
      simp only [sz]
      omega
    · have := qsmall g
      simp only [sz]
      omega
  by_cases u : un k
  · obtain ⟨bx,nb⟩ := binary_left e u
    have nx : ¬un x := by cases x <;> simp [bin,un] at *
    rw [unord _ p nb]
    refine .mk ?_ (Or.inr nx)
    rcases howC (I p b) k with g|g|⟨r,hr,g⟩
    · rw [g]
      exact sk
    · have hn := (Rbound _).trans_lt (psmall g)
      change R _ < sz b at hn
      simp only [sz]; omega
    · have hn := (Rbound _).trans_lt (qsmall g)
      rw [hr] at sk
      rw [sz] at sk
      omega
  · rw [unord _ _ u]
    exact .mk sk (.inl trivial)

theorem law (p b x : T) :
    C (C (C p b) (C x (N b))) (N (C x b)) = x := by
  by_cases ho : C x (N b) = I x (N b)
  · rw [ho, unord (I x (N b)) (C p b) (by simp [un])]
    rw [C, if_pos rfl]
  · have g : P x (N b) (C x (N b)) ∨ Q x b (C x (N b)) := by
      rcases (howC x (N b)).resolve_left ho with h|⟨r,hr,h⟩
      · exact .inl h
      · cases hr; exact .inr h
    rw [rorig g]
    exact actQ (nextQ p x b _ rfl g)

end CN3

/-! ## Row 4 -/

namespace CN4

/- A tree model for Fitelson–Walsh row 4. Negation adds a unary node.
Implication joins two trees with a binary node unless an exception is forced.
The graph E records those exceptions independently of the final operation. -/
inductive T : Type where
  | leaf : T
  | N (a : T) : T
  | I (a b : T) : T

export T (N I)
abbrev K (a h : T) := I a (N h)
abbrev H (a b g : T) := I a (K b g)

@[local simp] def z : T → ℕ
  | .leaf => 1
  | N a => z a + 1
  | I a b => z a + z b + 1

@[local simp] def R : T → T
  | I _ b => b
  | _ => .leaf

@[local simp] def L : T → T
  | I a _ => a
  | _ => .leaf

@[local simp] def U : T → Prop
  | N _ => True
  | _ => False

@[local simp] def Bin : T → Prop
  | I _ _ => True
  | _ => False

/- E s v y prescribes C s (N v) = y. Col x t overestimates the possible
values of C p x. P and B handle an ordinary C y (N t), with two possibilities
for C y x. Q and S handle an exceptional C y (N t), splitting on whether
C x (C y (N t)) is ordinary or exceptional. -/
mutual
  inductive E : T → T → T → Prop where
    | P {x y g} : Col x g → E (H x y g) (I y x) y
    | B {h y g r} : Col (N h) g → E y h r → E (H (N h) y g) r y
    | Q {x y t b} : E y t b → Col x t → E (I x b) (I y x) y
    | S {y x t k s} : E y t (N k) → Col x t → E x k s → E s (I y x) y
  inductive Col : T → T → Prop where
    | ord {p x} : Col x (I p x)
    | exc {p v t} : E p v t → Col (N v) t
end

-- A marked tree has a unary output.
def M (s : T) := ∃ t y, E s t y ∧ U y
variable {s v y x t b p a h g k d r u w f j : T}

theorem Bin.nu (e : Bin a) : ¬ U a := by cases a <;> simp_all
theorem Bin.left_lt (e : Bin a) : z (L a) < z a := by
  cases a <;> simp_all
theorem Bin.right_lt (e : Bin a) : z (R a) < z a := by
  cases a <;> simp_all
theorem U.dest (e : U a) : ∃ h, a = N h := by cases a <;> simp_all

theorem Col.reg (c : Col x t) (nx : ¬ U x) : ∃ p, t = I p x := by
  cases c with
  | ord => exact ⟨_, rfl⟩
  | exc => exact False.elim (nx trivial)

theorem Col.gt (c : Col x t) (nx : ¬ U x) : z x < z t := by
  obtain ⟨p, rfl⟩ := c.reg nx
  simp

theorem Col.split (c : Col (N v) t) :
    (∃ p, t = I p (N v)) ∨ (∃ q, v = I t q) ∨ ∃ w, E t w v := by
  cases c with
  | ord => exact .inl ⟨_, rfl⟩
  | exc e =>
    cases e with
    | B _ a => exact .inr (.inr ⟨_, a⟩)
    | _ => exact .inr (.inl ⟨_, rfl⟩)

theorem E.lt (e : E s v y) : z y < z s ∨ z y < z v := by
  cases e <;> simp
  omega

-- Simultaneous size bounds for unary outputs and unary sources.
structure Out (s v y : T) : Prop where
  bin : Bin s
  rb : Bin (R s)
  rl : z y < z (R s)
  lo : z y < z v
  hi : z v < z s

structure Src (s y : T) : Prop where
  mark : M y
  bin : Bin y
  lt : z s < z y

theorem E.unary (e : E s v y) : (U y → Out s v y) ∧ (U s → Src s y) := by
  induction e using E.rec (motive_2 := fun _ _ _ => True) with
  | ord | exc => trivial
  | P c _ =>
    refine ⟨fun _ => ?_, fun u => False.elim u⟩
    constructor <;> simp [K]
    omega
  | B c a _ ih =>
    refine ⟨fun u => ?_, fun u => False.elim u⟩
    have h := ih.2 u
    have l := h.lt
    have m := a.lt
    exact ⟨trivial, trivial, by simp [K], l, by simp; omega⟩
  | Q a c ih _ =>
    refine ⟨fun u => ?_, fun u => False.elim u⟩
    have h := ih.2 u
    have l := h.lt
    exact ⟨trivial, h.bin, l, by simp, by simp; omega⟩
  | S a c b ih _ ij =>
    have h := ih.1 trivial
    refine ⟨fun u => False.elim (h.bin.nu u), fun u => ?_⟩
    have l := (ij.1 u).lo
    have m := h.lo
    have n := h.hi
    exact ⟨⟨_, _, a, trivial⟩, h.bin, by simp at m; omega⟩

theorem E.out (e : E s v y) (u : U y) : Out s v y := (e.unary).1 u
theorem E.src (e : E s v y) (u : U s) : Src s y := (e.unary).2 u
theorem E.mark (e : E s v (N k)) : M s := ⟨_, _, e, trivial⟩
theorem M.bin (m : M s) : Bin s := by
  obtain ⟨_, _, e, u⟩ := m
  exact (e.out u).bin
theorem M.rb (m : M s) : Bin (R s) := by
  obtain ⟨_, _, e, u⟩ := m
  exact (e.out u).rb
theorem noK : ¬ M (K a h) := fun m => m.rb.nu trivial

theorem M.step (m : M (I a b)) : U (R b) ∨ M b := by
  obtain ⟨v, y, e, u⟩ := m
  cases e with
  | P | B => exact .inl trivial
  | Q a _ => exact .inr (a.src u).mark
  | S a _ _ => exact False.elim (a.mark.bin.nu u)

theorem E.Hun (e : E (H x b g) v y) (u : U y) : y = b := by
  cases e with
  | P | B => rfl
  | Q a _ => exact False.elim (noK (a.src u).mark)
  | S a _ _ => exact False.elim (a.mark.bin.nu u)

theorem M.Hun (m : M (H x b g)) : U b := by
  obtain ⟨_, _, e, u⟩ := m
  exact e.Hun u ▸ u

theorem E.big (e : E x k s) (small : z k ≤ z s) :
    Bin x ∧ Bin (R x) ∧ ¬ M x ∧ z s < z x := by
  have nu : ¬ U s := fun u => (Nat.not_lt.mpr small) (e.out u).lo
  have lt := e.lt.resolve_right (Nat.not_lt.mpr small)
  cases e with
  | P | B => exact ⟨trivial, trivial, fun m => nu m.Hun, lt⟩
  | Q | S => simp at small

-- In rule S even the right subtree of the output exceeds the entire source.
theorem sBound (a : E y t (N k)) (c : Col x t) (b : E x k s) : z s < z (R y) := by
  by_cases kn : z s ≤ z k
  · have l := (a.out trivial).rl
    simp only [z] at l
    omega
  obtain ⟨bx, br, nm, ls⟩ := b.big (by omega)
  obtain ⟨p, rfl⟩ := c.reg bx.nu
  cases a with
  | P cg =>
    have l := cg.gt bx.nu
    simp [K]
    omega
  | B _ d =>
    exact False.elim (((d.src trivial).mark.step).elim br.nu nm)
  | Q d cw =>
    obtain ⟨q, rfl⟩ := cw.reg bx.nu
    cases d with
    | S _ _ e => exact False.elim (nm e.mark)
  | S d _ _ => exact False.elim (d.mark.bin.nu trivial)

theorem sLt (a : E y t (N k)) (c : Col x t) (b : E x k s) : z s < z y :=
  lt_trans (sBound a c b) a.mark.bin.right_lt

theorem sSize (a : E y t (N k)) (c : Col x t) : U x ∨ z x < z y := by
  by_cases ux : U x
  · exact .inl ux
  exact .inr (lt_trans (c.gt ux) (a.out trivial).hi)

theorem E.loops (e : E s v y) : s ≠ y ∧ (Bin s → R s ≠ y) := by
  induction e using E.rec (motive_2 := fun _ _ _ => True) with
  | ord | exc => trivial
  | P | B =>
    constructor
    · apply ne_of_apply_ne z
      simp
      omega
    · intro _
      apply ne_of_apply_ne z
      simp [K]
      omega
  | Q _ _ ih _ =>
    constructor
    · rintro rfl
      exact ih.2 trivial rfl
    · exact fun _ he => ih.1 he.symm
  | S a c b _ _ _ =>
    have l := sLt a c b
    exact ⟨ne_of_apply_ne z (ne_of_lt l), fun bs =>
      ne_of_apply_ne z (ne_of_lt (lt_trans bs.right_lt l))⟩

theorem E.neLab (e : E s v y) : v ≠ y := by
  cases e with
  | B _ a => exact a.loops.1.symm
  | _ => apply ne_of_apply_ne z; simp; omega

theorem E.diffR (e : E s v y) (bs : Bin s) (by' : Bin y) : R s ≠ R y := by
  cases e with
  | P | B =>
    have h := by'.right_lt
    apply ne_of_apply_ne z
    change z (K _ _) ≠ _
    simp only [z]
    omega
  | Q a _ => exact (a.loops.2 by').symm
  | S a c b => exact ne_of_apply_ne z (ne_of_lt (lt_trans bs.right_lt (sBound a c b)))

theorem E.blt (e : E y h v) : z v < z (H (N h) y g) := by
  have := e.lt
  simp
  omega

theorem E.noOwn (e : E s v y) : v ≠ I p s := by
  cases e with
  | P => apply ne_of_apply_ne z; simp; omega
  | @B _ _ g _ _ a =>
    have l := a.blt (g := g)
    apply ne_of_apply_ne z
    simp only [z] at l ⊢
    omega
  | Q _ _ =>
    intro h
    have he := congrArg z (T.I.inj h).2
    simp at he
    omega
  | S _ _ b =>
    intro h
    exact b.loops.1 (T.I.inj h).2

theorem E.high (e : E s v y) (l : z s ≤ z y) :
    ∃ a, v = I y a ∧ (U a ∨ z a < z y) := by
  cases e with
  | P | B => simp at l; omega
  | Q _ _ => exact ⟨_, rfl, .inr (by simp only [z] at l; omega)⟩
  | S a c _ => exact ⟨_, rfl, sSize a c⟩

-- Size bounds for edges leaving or entering a tree K a h.
theorem E.fromK (e : E (K a h) w f) :
    M f ∧ z (N h) < z f ∧ (¬ U a → z a < z f) := by
  cases e with
  | Q b c =>
    have o := b.out trivial
    exact ⟨b.mark, lt_trans o.lo o.hi, fun u => lt_trans (c.gt u) o.hi⟩
  | S b c d =>
    have l := sLt b c d
    simp only [z] at l
    exact ⟨b.mark, by simp; omega, fun _ => by omega⟩

theorem Col.colK (c : Col p (K f h)) : z (N h) ≤ z p := by
  by_cases up : U p
  · obtain ⟨v, rfl⟩ := up.dest
    rcases c.split with ⟨_, eq⟩ | ⟨_, rfl⟩ | ⟨_, a⟩
    · cases eq
      exact le_rfl
    · simp; omega
    · have := a.fromK.2.1
      simp only [z] at this ⊢
      omega
  obtain ⟨_, eq⟩ := c.reg up
  cases eq
  exact le_rfl

theorem E.toK (e : E u w (K a h)) :
    Bin u ∧ z a < z u ∧ z (N h) < z u := by
  cases e with
  | P | B => exact ⟨trivial, by simp; omega, by simp; omega⟩
  | S a _ _ => exact False.elim (noK a.mark)
  | @Q p _ _ f b c =>
    obtain ⟨_, l, lt⟩ := b.fromK
    refine ⟨trivial, ?_, by simp only [z] at *; omega⟩
    by_cases ua : U a
    · obtain ⟨q, rfl⟩ := ua.dest
      cases b with
      | Q _ _ =>
        have := c.colK
        simp only [z] at this ⊢
        omega
      | S a cc d =>
        have := sLt a cc d
        simp only [z] at this ⊢
        omega
    · have := lt ua
      simp
      omega

-- Regular steps, exceptions inside P, and exceptions inside Q.
inductive Reg : T → T → Prop where
  | P {x y g : T} : Col x g → Reg (H x y g) y
  | Q {x y t b : T} : E y t b → Col x t → Reg (I x b) y

inductive Back : T → T → T → Prop where
  | mk {h y g r : T} : Col (N h) g → E y h r → Back (H (N h) y g) r y

def Sp (s x y : T) := ∃ t k, E y t (N k) ∧ Col x t ∧ E x k s
def Good (d a : T) := ¬ U d ∧ (U a ∨ z a < z d)

theorem Reg.bin (e : Reg s y) : Bin s := by cases e <;> trivial
theorem Sp.mark (e : Sp s x y) : M y := by
  obtain ⟨_, _, a, _⟩ := e
  exact a.mark
theorem Sp.bound (e : Sp s x y) : z s < z (R y) := by
  obtain ⟨_, _, a, c, b⟩ := e
  exact sBound a c b
theorem Sp.gt (e : Sp s x y) : z s < z y := lt_trans e.bound e.mark.bin.right_lt
theorem Sp.large (e : Sp s x y) : z s < z (I y x) := by
  have := e.gt
  simp
  omega
theorem Sp.good (e : Sp s x y) : Good y x := by
  obtain ⟨_, _, a, c, _⟩ := e
  exact ⟨a.mark.bin.nu, sSize a c⟩

theorem E.kind (e : E s v y) :
    (Reg s y ∧ v = I y (L s)) ∨ Back s v y ∨ ∃ x, v = I y x ∧ Sp s x y := by
  cases e with
  | P a => exact .inl ⟨.P a, rfl⟩
  | B a b => exact .inr (.inl (.mk a b))
  | Q a b => exact .inl ⟨.Q a b, rfl⟩
  | S a c b => exact .inr (.inr ⟨_, rfl, _, _, a, c, b⟩)

theorem Back.lt (e : Back s v y) : z v < z s := by
  cases e with | mk _ a => exact a.blt

-- A B label is smaller than every regular label at its source and
-- smaller than every endpoint connected to that regular label by E.
theorem Back.reg (e : Back s v y) (r : Reg s d) :
    z v < z (I d (L s)) ∧
    (∀ {p q}, E p q (I d (L s)) → z v < z p) ∧
    (∀ {p q}, E (I d (L s)) p q → z v < z q) := by
  cases e with
  | @mk h y g v c a =>
    have bd : z v < z h ∨ (z v < z d ∧ ¬ U d) := by
      rcases a.lt with l | l
      · right
        cases r with
        | P => exact ⟨l, fun u => (not_lt.mpr l.le) (a.src u).lt⟩
        | Q b _ => exact ⟨lt_trans l b.toK.2.1, b.toK.1.nu⟩
      exact .inl l
    change z v < z (K d h) ∧
      (∀ {p q}, E p q (K d h) → z v < z p) ∧
      (∀ {p q}, E (K d h) p q → z v < z q)
    refine ⟨by simp; omega, ?_, ?_⟩
    · intro p q b
      obtain ⟨_, l, m⟩ := b.toK
      simp only [z] at m
      omega
    · intro p q b
      obtain ⟨_, l, m⟩ := b.fromK
      simp only [z] at l
      rcases bd with h | ⟨h, u⟩
      · omega
      exact lt_trans h (m u)

theorem Back.eq (e : Back s v y) (f : E s v d) : y = d := by
  rcases f.kind with ⟨r, rfl⟩ | b | ⟨x, rfl, a⟩
  · exact False.elim ((lt_irrefl _) (e.reg r).1)
  · cases e; cases b; rfl
  · exact False.elim ((not_lt.mpr e.lt.le) a.large)

theorem E.functional (e : E s v y) (f : E s v d) : y = d := by
  rcases e.kind with ⟨_, rfl⟩ | b | ⟨_, rfl, _⟩
  · rcases f.kind with ⟨_, h⟩ | b | ⟨_, h, _⟩
    · exact (T.I.inj h).1
    · exact (b.eq e).symm
    · exact (T.I.inj h).1
  · exact b.eq f
  · rcases f.kind with ⟨_, h⟩ | b | ⟨_, h, _⟩
    · exact (T.I.inj h).1
    · exact (b.eq e).symm
    · exact (T.I.inj h).1

theorem Back.unique (e : Back s v y) (f : Back s t d) : v = t := by
  cases e with | mk _ a =>
    cases f with | mk _ b => exact a.functional b

theorem Back.le (e : Back s v y) (f : E s t d) : z v ≤ z t := by
  rcases f.kind with ⟨r, rfl⟩ | b | ⟨x, rfl, a⟩
  · exact (e.reg r).1.le
  · exact le_of_eq (congrArg z (e.unique b))
  · exact (lt_trans e.lt a.large).le

-- Both ends of an edge incident on a special label satisfy strong lower bounds.
theorem E.colBounds (e : E p w b) (c : Col d w) (nd : ¬ U d) :
    Bin p ∧ z d < z p ∨ Bin b ∧ z d < z b := by
  obtain ⟨f, rfl⟩ := c.reg nd
  cases e with
  | P => exact .inl ⟨trivial, by simp⟩
  | @B _ _ g _ _ a =>
    have l := a.blt (g := g)
    exact .inl ⟨trivial, by simp only [z] at l ⊢; omega⟩
  | Q => exact .inl ⟨trivial, by simp⟩
  | S a cc _ => exact .inr ⟨a.mark.bin, (sSize a cc).resolve_left nd⟩

theorem Good.small (ga : Good d a) (ba : Bin a) : z a < z d :=
  ga.2.resolve_left ba.nu

theorem Good.next (ga : Good d a) (e : E (I d a) w r) :
    Bin r ∧ z d < z r ∧ (¬ U (L r) → Bin (R r) ∧ z d < z (R r)) := by
  have nd := ga.1
  cases e with
  | P c =>
    have l := ga.small trivial
    have m := c.gt nd
    simp only [z] at l
    omega
  | B => exact False.elim (nd trivial)
  | S b c q =>
    have l := sBound b c q
    have m := sLt b c q
    simp only [z] at l m
    exact ⟨b.mark.bin, by omega, fun _ => ⟨b.mark.rb, by omega⟩⟩
  | Q b c =>
    have nr : ¬ (Bin a ∧ z d < z a) :=
      fun ⟨ba, l⟩ => (not_lt.mpr (ga.small ba).le) l
    obtain ⟨br, lt⟩ := (b.colBounds c nd).resolve_right nr
    refine ⟨br, lt, ?_⟩
    obtain ⟨p, rfl⟩ := c.reg nd
    cases b with
    | P cg =>
      have l := cg.gt nd
      exact fun _ => ⟨trivial, by simp [K]; omega⟩
    | B => exact fun u => False.elim (u trivial)
    | Q e cc => exact fun _ => (e.colBounds cc nd).resolve_left nr
    | S b cc _ => exact False.elim (nr ⟨b.mark.bin, (sSize b cc).resolve_left nd⟩)

theorem Good.unmarked (ga : Good d a) : ¬ M (I d a) := by
  rintro ⟨_, _, e, u⟩
  exact (ga.next e).1.nu u

theorem Good.prev (ga : Good d a) (e : E r w (I d a)) :
    Bin r ∧ Bin (R r) ∧ z d < z (R r) := by
  cases e with
  | P | B => exact ⟨trivial, trivial, by simp [K]; omega⟩
  | Q b _ => exact ⟨trivial, (ga.next b).1, (ga.next b).2.1⟩
  | S b _ _ => exact False.elim (ga.unmarked b.mark)

theorem Good.col (ga : Good d a) (c : Col (N h) (I d a)) (l : z h < z d) : a = N h := by
  rcases c.split with ⟨_, eq⟩ | ⟨_, rfl⟩ | ⟨_, e⟩
  · exact (T.I.inj eq).2
  · simp only [z] at l
    omega
  · exact False.elim ((not_lt.mpr l.le) (ga.next e).2.1)

-- A unary output determines its label among labels with nonunary right child.
theorem E.unKind (e : E s v u) (hu : U u) : v = I u (L s) ∨ Back s v u := by
  rcases e.kind with ⟨_, h⟩ | b | ⟨_, _, a⟩
  · exact .inl h
  · exact .inr b
  · exact False.elim (a.mark.bin.nu hu)

theorem Back.left (b : Back s v y) : U (L s) := by cases b; trivial

theorem E.sameLab (e : E s v u) (f : E s t u) (hu : U u)
    (nv : ¬ U (R v)) (nt : ¬ U (R t)) : v = t := by
  rcases e.unKind hu with rfl | b <;> rcases f.unKind hu with rfl | d
  · rfl
  · exact False.elim (nv d.left)
  · exact False.elim (nt b.left)
  · exact b.unique d

theorem E.noGood (e : E s (I d a) u) (hu : U u) (ga : Good d a) : False := by
  rcases e.unKind hu with h | b
  · exact ga.1 ((T.I.inj h).1.symm ▸ hu)
  · cases b with | mk _ q => exact ga.unmarked (q.src hu).mark

theorem E.noPair (e : E s v u) (hu : U u) (f : E p v r) : ¬ U p := by
  intro up
  obtain ⟨a, rfl⟩ := up.dest
  cases f with
  | S b c _ => exact e.noGood hu ⟨b.mark.bin.nu, sSize b c⟩

-- At each tree, prove minimality of unary outputs using minimality of
-- unary sources at smaller trees. Then prove the latter at the current tree.
def Least (u r : T) := u = r ∨ ¬ U r ∧ z u < z r
theorem Least.eq (l : Least u r) (ur : U r) : u = r := l.resolve_right (fun h => h.1 ur)
theorem Least.le (l : Least u r) : z u ≤ z r := by
  rcases l with rfl | ⟨_, h⟩
  · exact le_rfl
  exact h.le

def OutMin (s : T) := ∀ {u v r t}, E s v u → U u → E s t r → Least u r
def InMin (s : T) := ∀ {u v r t}, E u v s → U u → E r t s → Least u r

theorem outStep (ih : ∀ b, z b < z s → InMin b) : OutMin s := by
  intro u v r t e hu f
  have l := lt_trans (e.out hu).lo (e.out hu).hi
  cases f with
  | P | B => exact .inl (e.Hun hu)
  | S a c b => exact .inr ⟨a.mark.bin.nu, lt_trans l (sLt a c b)⟩
  | Q b _ =>
    cases e with
    | P | B => exact .inr ⟨b.toK.1.nu, b.toK.2.1⟩
    | Q a _ => exact ih _ (by simp) a hu b
    | S a _ _ => exact False.elim (a.mark.bin.nu hu)

theorem inStep (mo : OutMin s) : InMin s := by
  intro u v r t e hu f
  obtain ⟨h, rfl⟩ := hu.dest
  cases e with
  | @S _ p j k _ a c b =>
    have l := (b.out trivial).lo
    have m := (a.out trivial).lo
    have n := (a.out trivial).hi
    cases f with
    | P | B => exact .inr ⟨by simp, by simp only [z] at *; omega⟩
    | Q g _ =>
      have := (mo a trivial g).le
      exact .inr ⟨by simp, by simp only [z] at *; omega⟩
    | @S _ q j' k' _ a' c' b' =>
      have eq := T.N.inj ((mo a trivial a').eq trivial)
      subst k'
      have np := (b.out trivial).bin.nu
      have nq := b.noPair trivial b'
      obtain ⟨_, rfl⟩ := c.reg np
      obtain ⟨_, rfl⟩ := c'.reg nq
      have epq : p = q := (T.I.inj (a.sameLab a' trivial np nq)).2
      subst q
      exact .inl (b.functional b')

theorem minima (s : T) : OutMin s ∧ InMin s := by
  induction s using (measure z).wf.induction with
  | h s ih =>
    have mo : OutMin s := outStep (fun b l => (ih b l).2)
    exact ⟨mo, inStep mo⟩

theorem E.least (e : E s v u) (hu : U u) (f : E s t r) : Least u r :=
  (minima s).1 e hu f

theorem E.minLab (e : E s v u) (hu : U u) (f : E s t r) : z u < z t := by
  by_cases ur : U r
  · exact lt_of_le_of_lt (e.least hu f).le (f.out ur).lo
  have l := (e.least hu f).le
  cases f with
  | P | B => exact False.elim (ur (e.Hun hu ▸ hu))
  | Q | S => simp; omega

/- Separation of two labels at a common source. The three alternatives
of Col.split are excluded by noOrd, noHead and noLink. -/
theorem E.avoid (e : E s v y) (bs : Bin s) : L s ≠ N v := by
  intro he
  have l := bs.left_lt
  rw [he] at l
  rcases e.kind with ⟨_, hv⟩ | back | ⟨x, rfl, sp⟩
  · rw [he] at hv
    have := congrArg z hv
    simp only [z] at this
    omega
  · cases back with | mk _ a => exact a.neLab (T.N.inj he)
  · have := sp.large
    simp only [z] at l this
    omega

theorem E.noN (e : E s v b) (f : E (N v) t s) : False := by
  cases f with
  | S a _ q =>
    have l := a.minLab trivial e
    have m := (q.out trivial).lo
    simp only [z] at l m
    omega

theorem noOrd (e : E s v b) (f : E s (K p v) d) : False := by
  rcases f.kind with ⟨r, h⟩ | a | ⟨x, h, _, _, _, _, q⟩
  · exact e.avoid r.bin (T.I.inj h).2.symm
  · have := a.le e
    simp only [z] at this
    omega
  · have eq := (T.I.inj h).2
    subst x
    exact e.noN q

theorem Sp.noLink (e : Sp s x y) (f : Sp s a d) (b : E (I y x) w (I d a)) : False := by
  obtain ⟨ba, l⟩ := (e.good.next b).2.2 f.good.1
  obtain ⟨_, bx, m⟩ := f.good.prev b
  exact (lt_irrefl _) (lt_trans l (lt_trans (f.good.small ba) (lt_trans m (e.good.small bx))))

theorem noLink (e : E s t d) (f : E s v b) (q : E t w v) : False := by
  rcases e.kind with ⟨r, rfl⟩ | a | ⟨x, rfl, l⟩ <;>
    rcases f.kind with ⟨r', rfl⟩ | a' | ⟨y, rfl, l'⟩
  · exact q.diffR trivial trivial rfl
  · exact (lt_irrefl _) ((a'.reg r).2.2 q)
  · have h : z b < z (L s) := (l'.good.prev q).2.2
    exact (lt_irrefl _) (lt_trans l'.gt (lt_trans h r.bin.left_lt))
  · exact (lt_irrefl _) ((a.reg r').2.1 q)
  · exact q.loops.1 (a.unique a')
  · obtain ⟨bt, _, h⟩ := l'.good.prev q
    exact (lt_irrefl _) (lt_trans l'.gt (lt_trans h (lt_trans bt.right_lt a.lt)))
  · obtain ⟨_, h, m⟩ := l.good.next q
    by_cases ub : U b
    · exact (lt_irrefl _) (lt_trans l.gt (lt_trans h (f.out ub).hi))
    have hl : z d < z (L s) := (m ub).2
    exact (lt_irrefl _) (lt_trans l.gt (lt_trans hl r'.bin.left_lt))
  · exact (lt_irrefl _) (lt_trans l.gt (lt_trans (l.good.next q).2.1 a'.lt))
  · exact l.noLink l' q

-- If one label is the left child of another, only two regular steps
-- survive the first size comparisons. Their Q premises need a separate analysis.
theorem regSp (e : Reg s (I d x)) (q : Sp s x d) : False := by
  have l := q.gt
  cases e with
  | P => simp only [z] at l; omega
  | Q a _ =>
    have := (q.good.next a).2.1
    simp only [z] at l
    omega

theorem regBack (e : Reg s v) (b : Back s v d) : False := by
  cases b with
  | @mk h _ g _ c a =>
    cases e with
    | P => exact a.loops.1 rfl
    | Q q _ =>
      obtain ⟨bv, l, m⟩ := q.toK
      obtain ⟨p, rfl, u⟩ := a.high l.le
      have gh : Good v p := ⟨bv.nu, u⟩
      rcases c.split with ⟨_, rfl⟩ | ⟨_, eq⟩ | ⟨_, b'⟩
      · simp only [z] at m
        omega
      · have := congrArg z (T.I.inj eq).1
        simp only [z] at m
        omega
      · obtain ⟨bg, _, lt⟩ := gh.prev b'
        have := bg.right_lt
        simp only [z] at m
        omega

theorem noKright (c : Col x h) (e : E (I d x) w (K a h)) : False := by
  cases e with
  | P | B =>
    have := c.gt (by simp)
    simp only [z] at this
    omega
  | Q b _ =>
    obtain ⟨m, l, _⟩ := b.fromK
    have := c.gt m.bin.nu
    simp only [z] at l
    omega
  | S b _ _ => exact noK b.mark

theorem E.ownCol (e : E d w j) (c : Col d w) : False := by
  by_cases ud : U d
  · obtain ⟨h, rfl⟩ := ud.dest
    have l := (e.src trivial).lt
    cases e with
    | @S _ x _ _ _ a cc b =>
      have ga : Good j x := ⟨a.mark.bin.nu, sSize a cc⟩
      have eq := ga.col c (by simp only [z] at l; omega)
      exact (b.out trivial).bin.nu (by rw [eq]; trivial)
  obtain ⟨_, rfl⟩ := c.reg ud
  exact e.noOwn rfl

theorem doubleN (e : E (K d h) u j) (f : E d w j)
    (cu : Col (N h) u) (cw : Col (N h) w) : False := by
  obtain ⟨m, l, lt⟩ := e.fromK
  have lj : z h < z j := by simp only [z] at l; omega
  cases e with
  | Q _ _ =>
    have ga : Good j d := ⟨m.bin.nu, or_iff_not_imp_left.mpr lt⟩
    have eq := ga.col cu lj
    subst d
    exact f.ownCol cw
  | @S _ x _ _ _ a cc b =>
    have ga : Good j x := ⟨m.bin.nu, sSize a cc⟩
    have eq := ga.col cu lj
    exact b.toK.1.nu (by rw [eq]; trivial)

-- The final nested Q1 case is forced to use the same unary output at j twice.
theorem doubleLarge (a : E j t (N k)) (q : E x k (I d x)) (f : E d (I b x) j) : False := by
  have l := q.lt
  have m := (a.out trivial).lo
  have n := (a.out trivial).hi
  cases f with
  | P | B => simp only [z] at l m n; omega
  | Q g _ =>
    have := (a.least trivial g).le
    simp only [z] at l this
    omega
  | @S _ _ _ k' _ e _ g =>
    have eq := T.N.inj ((a.least trivial e).eq trivial)
    subst k'
    have := congrArg z (q.functional g)
    simp only [z] at this
    omega

theorem doubleBin (e : E (I d x) (I p x) j) (f : E d (I b x) j) : False := by
  cases e with
  | P | Q => exact f.noOwn rfl
  | B _ a =>
    have hm := (f.src trivial).lt
    have ln := a.lt
    simp only [z] at hm ln
    omega
  | S a _ q => exact doubleLarge a q f

theorem doubleQ (e : E (I d x) u j) (f : E d w j) (cu : Col x u) (cw : Col x w) : False := by
  by_cases ux : U x
  · obtain ⟨h, rfl⟩ := ux.dest
    exact doubleN e f cu cw
  obtain ⟨_, rfl⟩ := cu.reg ux
  obtain ⟨_, rfl⟩ := cw.reg ux
  exact doubleBin e f

theorem regReg (e : Reg s y) (f : Reg s d) (eq : y = I d (L s)) : False := by
  cases f with
  | P c =>
    cases e with
    | P =>
      have := congrArg z eq
      simp only [z] at this
      omega
    | Q a _ =>
      rw [eq] at a
      exact noKright c a
  | Q b cb =>
    cases e with
    | P =>
      have l := b.toK.2.1
      have := congrArg z eq
      simp only [z] at this
      omega
    | Q a ca =>
      rw [eq] at a
      exact doubleQ a b ca cb

theorem noHead (e : E s (I t p) b) (f : E s t d) : False := by
  rcases e.kind with ⟨r, h⟩ | a | ⟨x, h, sp⟩
  · have he := (T.I.inj h).1
    subst b
    rcases f.kind with ⟨r', h'⟩ | b' | ⟨_, rfl, sp'⟩
    · exact regReg r r' h'
    · exact regBack r b'
    · exact regSp r sp'
  · have := a.le f
    simp only [z] at this
    omega
  · have he := (T.I.inj h).1
    subst b
    rcases f.kind with ⟨r', rfl⟩ | b' | ⟨_, rfl, sp'⟩
    · exact (not_lt.mpr r'.bin.left_lt.le) sp.bound
    · exact (not_lt.mpr b'.lt.le) sp.gt
    · exact sp'.good.unmarked sp.mark

-- The two inner operations C y x and C y (N (C p x)) cannot both
-- be prescribed by exceptions.
theorem separate (e : E s v b) (f : E s t d) (c : Col (N v) t) : False := by
  rcases c.split with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, q⟩
  · exact noOrd e f
  · exact noHead e f
  · exact noLink f e q

-- Realize the partial graph using the free constructor as the default.
noncomputable def C (s b : T) : T := by
  classical
  exact if h : ∃ y r, b = N r ∧ E s r y then h.choose else I s b

theorem C_spec (s b : T) : C s b = I s b ∨ ∃ r, b = N r ∧ E s r (C s b) := by
  unfold C
  split
  · rename_i h
    exact .inr h.choose_spec
  · exact .inl rfl

theorem E.realize (e : E s v y) : C s (N v) = y := by
  unfold C
  split
  · rename_i h
    obtain ⟨r, eq, a⟩ := h.choose_spec
    have := T.N.inj eq
    subst r
    exact a.functional e
  · rename_i h
    exact False.elim (h ⟨_, _, rfl, e⟩)

theorem C_pair (s a b : T) : C s (I a b) = I s (I a b) := by
  rcases C_spec s (I a b) with h | ⟨r, eq, _⟩
  · exact h
  · cases eq

theorem C_col (p x : T) : Col x (C p x) := by
  rcases C_spec p x with h | ⟨v, rfl, a⟩
  · rw [h]
    exact .ord
  · exact .exc a

theorem law (x y p : T) : C (C x (C y (N (C p x)))) (N (C y x)) = y := by
  apply E.realize
  have c := C_col p x
  rcases C_spec y (N (C p x)) with h | ⟨t, eq, e⟩
  · rw [h, C_pair]
    rcases C_spec y x with a | ⟨v, rfl, b⟩
    · rw [a]
      exact .P c
    · exact .B c b
  · have := T.N.inj eq
    subst t
    have hy : C y x = I y x := by
      rcases C_spec y x with a | ⟨v, rfl, b⟩
      · exact a
      · exact False.elim (separate b e c)
    rw [hy]
    rcases C_spec x (C y (N (C p x))) with a | ⟨k, hk, b⟩
    · rw [a]
      exact .Q e c
    · rw [hk] at e
      exact .S e c b

theorem bad : ∃ a : T, N (N a) ≠ a := ⟨.leaf, by intro h; cases h⟩

end CN4

/-! ## Row 5 -/

namespace CN5
open CNTree CNTree.T

def Can (x y z : T) : Prop :=
  z = I x y ∨ isK x ∧ sz z ≤ sz x + sz y + 1 ∧ (bin z → sz z < sz x)

inductive E : Rule where
  | p {x t z r} : Can z x r → E (K x (I t z)) r z
  | q {x v u} : (bin v → ¬isK v → sz v < sz (N u)) → E (K x v) (I (N u) x) (N u)

theorem mixed {z x t u : T} (h : Can z x (I (N u) x))
    (g : bin (I t z) → ¬isK (I t z) → sz (I t z) < sz (N u)) : z = N u := by
  rcases h with h | ⟨hk,_,h⟩
  · cases h; rfl
  · have h1 := h trivial
    cases z with
    | leaf => contradiction
    | N => contradiction
    | I a b =>
      have h2 := g trivial (by simp [isK])
      simp only [sz] at h1 h2
      omega

theorem fn : FunR E := by
  intro s r z w h g
  cases h <;> cases g
  · rfl
  · exact mixed (by assumption) (by assumption)
  · exact (mixed (by assumption) (by assumption)).symm
  · rfl

noncomputable def C := useRule E

theorem can (x y : T) : Can x y (C x y) := by
  rcases how E x y with h | ⟨r,rfl,h⟩
  · exact .inl h
  · change E x r (C x (N r)) at h
    generalize C x (N r) = z at *
    right
    cases h
    · refine ⟨trivial, ?_, fun _ => ?_⟩ <;> simp only [sz] <;> omega
    · refine ⟨trivial, ?_, by simp [bin]⟩
      simp only [sz]; omega

theorem orig {x : T} (h : ¬isK x) (y : T) : C x y = I x y :=
  (can x y).resolve_right fun o => h o.1

theorem clean (p x z : T) : C x (N (I (C p x) z)) = K x (I (C p x) z) := by
  by_cases h : isK x
  · have ht : C p x = I p x := by
      apply normal
      rintro r _ rfl _
      exact h
    rw [ht]
    apply normal
    rintro r v e g
    cases e
    cases g with
    | p hh =>
      rcases hh with hh | ⟨_,hh,_⟩
      · have := congrArg sz hh
        simp only [sz] at this
        omega
      · simp only [sz] at hh
        omega
  · exact orig h _

theorem law (p x z : T) :
    C (C x (N (C (C p x) z))) (N (C z x)) = z := by
  have h := how E (C p x) z
  change C (C p x) z = _ ∨ ∃ r, z = N r ∧ E (C p x) r (C (C p x) z) at h
  rcases h with h | ⟨r,rfl,h⟩
  · rw [h, clean]
    exact applyRule (E:=E) fn (.p (can z x))
  · rw [orig (x:=N r) (by simp [isK])]
    have h1 : ¬isK x := by
      intro hk
      have ht : C p x = I p x := by
        apply normal
        rintro a _ rfl _
        exact hk
      have htk : isK (C p x) := by
        generalize C (C p x) (N r) = y at h
        generalize C p x = u at *
        cases h <;> trivial
      rw [ht] at htk
      cases x <;> simp [isK] at *
    rw [orig h1]
    apply applyRule (E:=E) fn
    apply E.q
    generalize C (C p x) (N r) = y at *
    generalize C p x = a at h
    intro hb hn
    cases h with
    | q => contradiction
    | p hc =>
      have hv := hc.resolve_right fun hv => hn hv.1
      cases hv
      simp only [sz]
      omega

end CN5

/-! ## Rows 6 and 21 -/

namespace CN6
open CNTree CNTree.T

def BB : T → Prop
  | I _ (I _ _) => True
  | _ => False

inductive E : Rule where
  | p {x y r} : (un y → BB r) → (BB y → sz x ≤ sz y → sz y < sz r) →
      (∀ t a b, r = I t (I a b) → sz (K x y) < sz (I a b) → a = y) → E (K x y) r y
  | q {s t y x} : sz s < sz (I y x) → (un s → BB y) → E s (I t (I y x)) y

theorem fn : FunR E := by
  intro s r z w h g
  cases h with
  | p _ _ hm =>
    cases g with
    | p => rfl
    | q hl => exact (hm _ _ _ rfl hl).symm
  | q hl =>
    cases g with
    | p _ _ hm => exact hm _ _ _ rfl hl
    | q => rfl

noncomputable def C := useRule E

theorem eval (x y : T) : C x y = I x y ∨ ∃ r, y = N r ∧ E x r (C x y) := how E x y

theorem big {s r z : T} (h : E s r z) : sz z < sz (I s r) := by
  cases h <;> simp only [sz] <;> omega

theorem uq {s r z : T} (h : E s r z) (u : un s) : BB z ∧ BB r ∧ sz s < sz r := by
  cases h with
  | p => contradiction
  | q hl hq =>
    refine ⟨hq u, trivial, ?_⟩
    simp only [sz] at *
    omega

theorem outU {s r z : T} (h : E s r z) (u : un z) : BB r := by
  cases h with
  | p hp => exact hp u
  | q => trivial

theorem byB {s r z : T} (h : E s r z) (b : BB s) : sz s < sz r := by
  cases h with
  | p => contradiction
  | q hl =>
    simp only [sz] at *
    omega

theorem ord {y : T} (h : ¬un y) (x : T) : C x y = I x y := by
  rcases eval x y with he | ⟨_,rfl,_⟩
  · exact he
  · exact (h trivial).elim

theorem restrictK {x z a b : T} (u : un x) (h : C x z = K a b) : a = x := by
  rcases eval x z with g | ⟨_,_,g⟩
  · rw [h] at g; cases g; rfl
  · rw [h] at g
    exact ((uq g u).1 : False).elim

theorem rare {x y g : T} (e : E y x g) (z : T) :
    E (K (N x) y) (C (C (N x) z) g) y := by
  have hg := big e
  have hu : un y → BB (C (C (N x) z) g) := by
    intro u
    have hb := (uq e u).1
    cases g with
    | I a b =>
      rw [ord (y:=I a b) (by simp [un])]
      trivial
    | _ => contradiction
  refine .p hu (fun hb hle => ?_) ?_
  · have := byB e hb
    simp only [sz] at hle
    omega
  intro t a b ht hl
  rcases eval (C (N x) z) g with h | ⟨r,rfl,h⟩
  · rw [ht] at h; cases h
    simp only [sz] at hg hl
    omega
  · rw [ht] at h
    generalize ht' : C (N x) z = v at h
    cases h with
    | p _ hp =>
      have ha := restrictK (x:=N x) (by trivial) ht'
      subst_vars
      have h' := hp trivial
      simp only [sz] at hg hl h'
      omega
    | q =>
      simp only [sz] at hg hl
      omega

theorem law (x y z : T) :
    C (C x (N y)) (N (C (C x z) (C y x))) = y := by
  apply applyRule (E:=E) fn
  rcases eval x (N y) with h | ⟨r,e,h⟩
  · rw [h]
    rcases eval y x with g | ⟨v,rfl,g⟩
    · rw [g, ord (y:=I y x) (by simp [un])]
      refine .p (fun _ => trivial) (fun _ _ => ?_) ?_
      · simp only [sz]; omega
      · rintro t a b h' _
        cases h'; rfl
    · exact rare g z
  · cases e
    have hy : C y x = I y x := by
      rcases eval y x with g | ⟨v,rfl,g⟩
      · exact g
      · obtain ⟨_,bb,hh⟩ := uq h trivial
        have := byB g bb
        simp only [sz] at hh; omega
    rw [hy, ord (y:=I y x) (by simp [un])]
    refine .q ?_ (outU h)
    have := big h
    simp only [sz] at *
    omega

theorem law21 (x y z : T) :
    C (C x (N y)) (N (C (C x (N z)) (C y x))) = y := law _ _ _

end CN6

/-! ## Rows 7 and 8 -/

namespace CN78
open CNTree CNTree.T

abbrev H (a b u : T) := I a (K b u)

def ok (j : Bool) (x w : T) : Prop :=
  if j then (∃ z, w = I (N z) x) ∨ ∃ k b u, w = H k b u ∧ x = N (I w k)
  else ∃ z, w = I (N x) z

open Classical in
noncomputable def C (j : Bool) (s t : T) : T :=
  let d := match t with
    | I _ _ | leaf => I s t
    | N (I (I k (I b (N u))) x) =>
      if s = C j x b ∧ ok j x (C j b k) then H k b u else I s t
    | N _ => I s t
  match s with
  | I a (I b (N _)) => if t = N (C j b a) then b else d
  | _ => d
termination_by sz s + sz t
decreasing_by all_goals simp only [sz]; omega

inductive P (j : Bool) : Rule where
  | mk {a b u} : P j (H a b u) (N (C j b a)) b

inductive Q (j : Bool) : Rule where
  | mk {k b u x} : ok j x (C j b k) → Q j (C j x b) (N (I (H k b u) x)) (H k b u)

open Classical in
noncomputable def alt (j : Bool) (s t : T) : T :=
  match t with
  | I _ _ | leaf => I s t
  | N (I (I k (I b (N u))) x) =>
    if s = C j x b ∧ ok j x (C j b k) then H k b u else I s t
  | N _ => I s t

variable {j : Bool} {s t x y z a b u k r w : T}

open Classical in
theorem step (j : Bool) (s t : T) :
    C j s t = match s with
    | I a (I b (N _)) => if t = N (C j b a) then b else alt j s t
    | _ => alt j s t := by
  rw [C.eq_def]; rfl

theorem casesP (j : Bool) (s t : T) : P j s t (C j s t) ∨ C j s t = alt j s t := by
  rw [step]
  split
  · split
    · rename_i h; rw [h]; exact .inl .mk
    · exact .inr rfl
  · exact .inr rfl

theorem howC (j : Bool) (s t : T) :
    C j s t = I s t ∨ P j s t (C j s t) ∨ Q j s t (C j s t) := by
  rcases casesP j s t with p|a
  · exact .inr (.inl p)
  rw [a]
  unfold alt
  split
  · exact .inl rfl
  · exact .inl rfl
  · split
    · rename_i h; rw [h.1]; exact .inr (.inr (.mk h.2))
    · exact .inl rfl
  · exact .inl rfl

theorem bound (j : Bool) (s t : T) : sz (C j s t) ≤ sz (I s t) := by
  rcases howC j s t with a|a|a
  · rw [a]
  · generalize C j s t = w at *
    cases a; simp only [sz]; omega
  · generalize C j s t = w at *
    cases a; simp only [sz]; omega

theorem pbig (h : P j s t w) : sz t < sz s := by
  cases h
  rename_i a u
  have := bound j w a
  simp only [sz] at *
  omega

theorem qbig (h : Q j s t w) : sz s < sz t := by
  cases h
  rename_i k b u x _
  have := bound j x b
  simp only [sz] at *
  omega

theorem actP (h : P j s t w) : C j s t = w := by
  cases h; rw [step]; simp

theorem actQ (h : Q j s t w) : C j s t = w := by
  rcases casesP j s t with p|a
  · exact ((not_lt_of_ge (pbig p).le) (qbig h)).elim
  rw [a]
  cases h with
  | mk e => simp [alt,e]

theorem unaryOut (h : C j s t = N z) :
    ∃ a u, s = H a (N z) u ∧ t = N (C j (N z) a) := by
  rcases howC j s t with g | g | g <;> rw [h] at g
  · contradiction
  · cases g; exact ⟨_,_,rfl,rfl⟩
  · cases g

theorem first7 (x z : T) : C false (N x) z = I (N x) z := by
  rcases howC false (N x) z with g|g|g
  · exact g
  · cases g
  · generalize C false (N x) z = w at g
    generalize hx : N x = v at g
    cases g with
    | @mk k b u r h =>
      obtain ⟨a,c,rfl,rfl⟩ := unaryOut hx.symm
      obtain ⟨q,hq⟩ := show ∃ q, C false _ k = I (N (H a (N x) c)) q from h
      rw [first7 _ k] at hq
      have hn := congrArg sz (N.inj (I.inj hq).1)
      have := bound false (N x) a
      simp only [sz] at *
      omega
termination_by sz z
decreasing_by simp only [sz]; omega

theorem unQ (h : Q j s x w) : ∃ k b u a, w = H k b u ∧ x = N (I w a) ∧
    C j a b = s ∧ ok j a (C j b k) := by
  cases h with
  | mk e => exact ⟨_,_,_,_,rfl,rfl,rfl,e⟩

theorem first8 (z x : T) :
    C true (N z) x = I (N z) x ∨
    ∃ k b u, C true (N z) x = H k b u ∧ x = N (I (H k b u) k) ∧ C true k b = N z := by
  generalize hx : C true (N z) x = w
  rcases howC true (N z) x with g|g|g <;> rw [hx] at g
  · exact .inl g
  · cases g
  obtain ⟨k,b,u,h,rfl,rfl,hb,he⟩ := unQ g
  obtain ⟨a,c,rfl,rfl⟩ := unaryOut hb
  simp only [ok, if_true] at he
  rcases he with ⟨q,hq⟩|⟨_,_,_,_,hg⟩
  · rcases first8 (C true (N z) a) k with hh|⟨d,f,g',hh,_,uu⟩
    · rw [hh] at hq
      have hk := (I.inj hq).2
      subst k
      exact .inr ⟨_,_,_,rfl,rfl,hb⟩
    · rw [hh] at hq
      have hd := (I.inj hq).1
      obtain ⟨_,_,hd',_⟩ := unaryOut uu
      rw [hd] at hd'; contradiction
  · contradiction
termination_by sz x
decreasing_by subst_vars; simp only [sz]; omega

inductive Col : Bool → T → T → Prop where
  | l {x z : T} : Col false x (I (N x) z)
  | r {x z : T} : Col true x (I (N z) x)
  | x {k b u z : T} : C true k b = N z → Col true (N (I (H k b u) k)) (H k b u)

theorem Col.accept (g : Col j x w) : ok j x w := by
  cases g with
  | l => exact ⟨_,rfl⟩
  | r => exact Or.inl ⟨_,rfl⟩
  | x => exact Or.inr ⟨_,_,_,rfl,rfl⟩

theorem Col.ne (g : Col j x w) : x ≠ N w := by
  intro e
  have := congrArg sz e
  cases g <;> simp only [sz] at this <;> omega

theorem Col.noQ (g : Col j x w) (h : Q j y (N w) r) : False := by
  obtain ⟨d,f,c,v,rfl,hw,_,hv⟩ := unQ h
  cases hw
  cases g with
  | x e =>
    obtain ⟨a,t,ha,hb⟩ := unaryOut e
    cases ha
    rw [hb] at hv
    simp only [ok, if_true] at hv
    rcases hv with ⟨_,hh⟩|⟨_,_,_,_,hh⟩
    · have := congrArg sz hh
      simp only [sz] at this
      omega
    · contradiction

theorem Col.orig (g : Col j x (C j b k)) (u : T) :
    C j (H k b u) x = I (H k b u) x := by
  rcases howC j (H k b u) x with h|h|h
  · exact h
  · generalize C j (H k b u) x = w at h
    cases h
    exact (g.ne rfl).elim
  · have hx := qbig h
    have hle := bound j b k
    generalize C j b k = w at g hle
    cases g with
    | x he =>
      generalize C true (H k b u) _ = t at h
      obtain ⟨d,f,c,v,rfl,hh,hv,_⟩ := unQ h
      cases hh
      rw [he] at hv
      contradiction
    | _ => simp only [sz] at hx hle; omega

theorem binOrd (j : Bool) (x a b : T) : C j x (I a b) = I x (I a b) := by
  rcases howC j x (I a b) with h|h|h
  · exact h
  · cases h
  · cases h

theorem both (g : Col j x w) (y : T) :
    C j (C j x (C j y (N w))) (N (C j y x)) = y := by
  rcases howC j y (N w) with h|h|h
  · rw [h, binOrd]
    exact actP .mk
  · generalize C j y (N w) = b at *
    cases h
    rw [g.orig]
    exact actQ (.mk g.accept)
  · exact (g.noQ h).elim

theorem law7 (x y z : T) :
    C false (C false x (C false y (N (C false (N x) z)))) (N (C false y x)) = y := by
  rw [first7]
  exact both .l y

theorem law8 (x y z : T) :
    C true (C true x (C true y (N (C true (N z) x)))) (N (C true y x)) = y := by
  have h : Col true x (C true (N z) x) := by
    rcases first8 z x with h|⟨k,b,u,h,hx,hb⟩
    · rw [h]; exact .r
    · rw [h,hx]; exact .x hb
  exact both h y

end CN78

/-! ## Row 9 -/

namespace CN9
open CNTree CNTree.T

def core : T → T
  | N (I a _) => core a
  | x => x

theorem cap (x : T) : sz (core x) ≤ sz x := by
  cases x with
  | N b =>
    cases b with
    | I a k =>
      have := cap a
      simp only [core,sz]; omega
    | _ => exact le_rfl
  | _ => exact le_rfl
termination_by structural x

abbrev J (x k z : T) := K x (I k z)

def Core (s z : T) : Prop := (∃ a, core z = I s a) ∨ isK s ∧ sz (core z) < sz s

def Tag (s y : T) : Prop :=
  ∀ x t z, s = J (N x) t z → bin z → sz z ≤ sz y

inductive Src : Rule where
  | o {a b} : Src a b (I a b)
  | p {a b c} : isK a → sz c < sz a → Src a b c
  | q {a b c} : Core a (N c) → Src a b (N c)

inductive Val : Rule where
  | o {a b} : Val a b (I a b)
  | p {x t z r} : sz (N x) < sz t → sz r ≤ sz (I z x) → Core z r →
      Val (J x t z) (N r) z
  | q {s x v u} : Src x (N v) s → v ≠ u → Core s (N u) → Tag s (N u) →
      Val s (N (I (N u) x)) (N u)

inductive E : Rule where
  | p {x t z r} : sz (N x) < sz t → Val z x r → E (J x t z) r z
  | q {s x v u} : Src x (N v) s → v ≠ u → Core s (N u) → Tag s (N u) →
      E s (I (N u) x) (N u)

variable {s t x y z a b r k g h u v w p : T}

theorem Src.get (d : Src a b z) : Core a z := by
  cases d with
  | o => exact .inl ⟨_,rfl⟩
  | p hk hl => exact .inr ⟨hk, (cap _).trans_lt hl⟩
  | q e => exact e

theorem Core.big (d : Core (N a) z) : sz (N a) < sz z := by
  obtain ⟨k,e⟩ := d.resolve_right (fun h => h.1)
  have hb := cap z
  rw [e] at hb
  simp only [sz] at *
  omega

theorem Src.big (d : Src (N a) b z) : sz (N a) < sz z := d.get.big

theorem Val.src (d : Val a b z) : Src a b z := by
  cases d with
  | o => exact .o
  | p => refine .p trivial ?_; simp only [sz]; omega
  | q _ _ h => exact .q h

theorem Val.tag (d : Val a b z) : Tag a z := by
  cases d with
  | o => rintro p t y rfl _; simp only [sz]; omega
  | p => rintro p t y e _; cases e; exact le_rfl
  | q _ _ _ h => exact h

theorem Val.size (d : Val a b z) : sz z ≤ sz (I a b) := by
  cases d with
  | o => exact le_rfl
  | _ => simp only [sz]; omega

theorem Val.diff (d : Val a b z) : z ≠ a := by
  cases d with
  | q _ _ h =>
    rintro rfl
    have := h.big
    omega
  | _ => apply ne_of_apply_ne sz; simp only [sz]; omega

theorem E.val (e : E s r z) : Val s (N r) z := by
  cases e with
  | p hl h => exact .p hl h.size h.src.get
  | q h ne c t => exact .q h ne c t

theorem E.ne (e : E s r z) : z ≠ r := by
  cases e with
  | p _ h => exact h.diff.symm
  | q => intro e; contradiction

theorem mixed (d : Val z x (I (N u) a)) (e : Tag (J x t z) (N u)) : z = N u := by
  cases d with
  | o => rfl
  | p =>
    have := e _ _ _ rfl trivial
    simp only [sz] at this; omega

theorem fn : FunR E := by
  intro s r z w h g
  cases h with
  | p _ d =>
    cases g with
    | p => rfl
    | q _ _ _ t => exact mixed d t
  | q _ _ _ t =>
    cases g with
    | p _ d => exact (mixed d t).symm
    | q => rfl

def Trigger (x u v : T) := Val v (N x) u ∨ (un v ∧ ∃ h, u = I v h)

theorem trigger (d : Val (N x) p t) (e : E t u v) : Trigger x u v := by
  cases e with
  | p _ g => cases d; exact .inl g
  | q => exact .inr ⟨trivial, _, rfl⟩

theorem prior (l : sz (N a) < sz k) (d : Val s a v)
    (m : Val v (N (J a k s)) u) : u = I v (N (J a k s)) := by
  have hv := d.size
  cases m with
  | o => rfl
  | p => simp only [sz] at *; omega
  | q h =>
    have := h.big
    simp only [sz] at *; omega

theorem cross (d : Src a (N b) x) (ne : b ≠ w) (m : Val (I (N w) a) (N x) u) :
    u = I (I (N w) a) (N x) := by
  cases m with
  | o => rfl
  | p =>
    have := d.big
    simp only [sz] at *; omega
  | q e =>
    cases d <;> cases e <;> first | contradiction | exact (ne rfl).elim |
      (simp only [sz] at *; omega)

theorem pack (d : Val s a v) (h : ∃ b, u = I v b) :
    Core s (N u) ∧ Tag s (N u) := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨d.src.get, ?_⟩
  intro x t z e hb
  have := d.tag x t z e hb
  simp only [sz]; omega

theorem ordCore (m : Trigger x u v) : Core (K x v) (N u) := by
  refine .inr ⟨trivial, ?_⟩
  rcases m with m|⟨_,h,rfl⟩
  · have := cap (N u)
    cases m with
    | o => exact (cap v).trans_lt (by simp only [sz]; omega)
    | _ => simp only [sz] at *; omega
  · exact (cap v).trans_lt (by simp only [sz]; omega)

theorem ordTag (m : Trigger x u v) : Tag (K x v) (N u) := by
  intro a k z e hb
  cases e
  rcases m with m|⟨hv,_⟩
  · cases m with
    | o => simp only [sz]; omega
    | p => contradiction
  · contradiction

theorem transfer (m : Trigger x u v) (g : E x v s) :
    Core s (N u) ∧ Tag s (N u) := by
  cases g with
  | p l d =>
    apply pack d
    rcases m with h|h
    · exact ⟨_, prior l d h⟩
    · exact h.2
  | q e ne =>
    rcases m with h|h
    · have eq := cross e ne h
      rw [eq]
      refine ⟨.inl ⟨_,rfl⟩, ?_⟩
      intro x t z h; contradiction
    · exact (show False from h.1).elim

theorem incompatible (d : Core (N a) b) (e : Core k b) (h : sz k < sz (N a)) : False := by
  obtain ⟨v, hv⟩ := d.resolve_right (fun l => l.1)
  rcases e with ⟨t,ht⟩|⟨_,hl⟩
  · have := (I.inj (ht.symm.trans hv)).1
    rw [this] at h; omega
  · rw [hv] at hl
    simp only [sz] at h hl; omega

theorem dual (d : Val (N x) p t) (e : E t u v) (g : E (N u) r s)
    (hx : x = N r) : False := by
  subst x
  cases g with
  | @q _ h _ w _ _ c _ =>
    have cu : Core (N u) (N (I (N w) h)) := c
    have hu := cu.big
    cases e with
    | p _ m =>
      cases d
      cases m with
      | o => simp only [sz] at hu; omega
      | p _ _ c' => exact incompatible cu c' (by simp [sz])
    | q g' =>
      exact incompatible d.src.get g'.get (by simp only [sz] at *; omega)

noncomputable def C := useRule E

theorem eval (x y : T) : C x y = I x y ∨ ∃ r, y = N r ∧ E x r (C x y) :=
  how E x y

theorem val (x y : T) : Val x y (C x y) := by
  rcases eval x y with h|⟨r,rfl,h⟩
  · rw [h]; exact .o
  · exact h.val

theorem clean (d : Val (N x) p t) (z : T) : C x (N (I t z)) = J x t z := by
  apply normal
  rintro r y e h
  cases e
  have ht := d.src.big
  cases h with
  | p _ m =>
    have := m.size
    simp only [sz] at *
    omega
  | q _ _ c => exact incompatible d.src.get c (by simp [sz])

theorem qOK (d : Val (N x) p t) (e : E t u v) :
    E (C x (N v)) (I (N u) x) (N u) := by
  refine .q (val x (N v)).src e.ne ?_ ?_
  · rcases eval x (N v) with h|⟨r,hr,h⟩
    · rw [h]; exact ordCore (trigger d e)
    · cases hr; exact (transfer (trigger d e) h).1
  · rcases eval x (N v) with h|⟨r,hr,h⟩
    · rw [h]; exact ordTag (trigger d e)
    · cases hr; exact (transfer (trigger d e) h).2

theorem law (x p z : T) :
    C (C x (N (C (C (N x) p) z))) (N (C z x)) = z := by
  have d := val (N x) p
  rcases eval (C (N x) p) z with h|⟨u,rfl,h⟩
  · rw [h, clean d]
    exact applyRule (E:=E) fn (.p d.src.big (val z x))
  · have hy : C (N u) x = I (N u) x := by
      apply normal
      exact fun _ _ hx g => dual d h g hx
    rw [hy]
    exact applyRule (E:=E) fn (qOK d h)

end CN9

/-! ## Row 11 -/

namespace CN11

inductive T where
  | L
  | N : T → T
  | I : T → T → T
open T
export T (N)

theorem infinite : Infinite T := by
  constructor
  intro h
  have inj : Function.Injective N := fun _ _ e => N.inj e
  obtain ⟨_,e⟩ := Finite.surjective_of_injective inj L
  cases e

def len : T → ℕ
  | L => 1
  | N a => len a + 1
  | I a b => len a + len b + 1

def rs : T → ℕ
  | I _ b => len b
  | _ => 0

theorem rs_le (a : T) : rs a ≤ len a := by cases a <;> simp [rs, len]; omega

-- D n a b y permits the value y at (a,b), including the ordinary tree I a b.
-- E n a r y requires y at (a,N r). The bound n counts nested uses of P and Q.
mutual
inductive D : ℕ → T → T → T → Prop where
  | o {n : ℕ} {a b : T} : D n a b (I a b)
  | e {n : ℕ} {a h y : T} : E n a h y → D n a (N h) y
inductive E : ℕ → T → T → T → Prop where
  | p {n : ℕ} {q z t y r : T} : D n q (N z) t → D n y (N z) r → E (n+1) (I t (I y z)) r y
  | q {n : ℕ} {y c k p t s : T} :
      E n y c k → D n p (N (N c)) t → D n t k s → E (n+1) s (I y (N (N c))) y
end

variable {n m : ℕ} {a b c d p q r s t u v w x y z k h : T}

theorem E.up (e : E n s r y) : E (n+1) s r y := by
  induction n generalizing s r y with
  | zero => cases e
  | succ n ih =>
    have step : ∀ {a b y}, D n a b y → D (n+1) a b y := by
      intro a b y d
      cases d with
      | o => exact .o
      | e e => exact .e (ih e)
    cases e with
    | p d f => exact .p (step d) (step f)
    | q e d f => exact .q (ih e) (step d) (step f)

theorem E.lift (e : E n s r y) (l : n ≤ m) : E m s r y := by
  induction l with
  | refl => exact e
  | step _ ih => exact ih.up

theorem D.lift (d : D n a b y) (l : n ≤ m) : D m a b y := by
  cases d with
  | o => exact .o
  | e e => exact .e (e.lift l)

theorem E.lt (e : E n s r y) : len y < len s ∨ len y < len r := by
  cases e <;> simp only [len] <;> omega

theorem D.bound (d : D n a b y) : len y ≤ len a + len b + 1 := by
  cases d with
  | o => exact le_rfl
  | e e => have := e.lt; simp only [len]; omega

-- Unary outputs and unary sources force binary trees with a large binary right child.
def Big (x s : T) := (∃ a b c, s = I a (I b c)) ∧ len x < rs s

theorem Big.lt (h : Big x s) : len x < len s := h.2.trans_le (rs_le s)

theorem Big.weaken (h : Big x s) (l : len y ≤ len x) : Big y s :=
  ⟨h.1, l.trans_lt h.2⟩

theorem basic (n : ℕ) :
    (∀ {s r u}, E n s r (N u) → Big (N u) s ∧ len (N u) < len r) ∧
    (∀ {r u y}, E n (N u) r y → Big (N u) y) := by
  induction n with
  | zero => constructor <;> intros <;> contradiction
  | succ n ih =>
    constructor
    · intro s r u e
      cases e with
      | p d f =>
        refine ⟨⟨⟨_, _, _, rfl⟩, ?_⟩, ?_⟩
        · simp only [rs, len]; omega
        · cases f with
          | o => simp only [len]; omega
          | e g => exact (ih.2 g).lt
      | q e d f =>
        have l := (ih.2 e).lt
        obtain ⟨a,b,c,rfl⟩ := (ih.2 e).1
        cases f
        exact ⟨⟨⟨_, _, _, rfl⟩, l⟩, by simp only [len]; omega⟩
    · intro r u y e
      cases e with
      | q e d f =>
        cases f with
        | e g =>
          apply (ih.1 e).1.weaken
          have := (ih.1 g).2
          simp only [len] at *
          omega

theorem E.src (e : E n s r (N u)) : Big (N u) s := ((basic n).1 e).1
theorem E.lab (e : E n s r (N u)) : len (N u) < len r := ((basic n).1 e).2
theorem E.out (e : E n (N u) r y) : Big (N u) y := (basic n).2 e

theorem D.un (d : D n a b (N u)) : ∃ h, b = N h ∧ len (N u) < len h := by
  cases d with
  | e e => exact ⟨_, rfl, e.lab⟩

theorem D.nn (d : D n p (N (N c)) t) :
    t = I p (N (N c)) ∨ ∃ z, E n t z (N c) := by
  cases d with
  | o => exact .inl rfl
  | e e =>
    cases e.up with
    | p _ f =>
      cases f with
      | e g => exact .inr ⟨_, g⟩

theorem D.notN (d : D n p (N (N c)) (N u)) : False := by
  rcases d.nn with h | ⟨z,e⟩
  · contradiction
  · obtain ⟨a,b,c,h⟩ := e.src.1
    contradiction

theorem edge (n : ℕ) :
    (∀ {a b p h}, D n a b (I p (N h)) → len (N h) ≤ len b) ∧
    (∀ {p h b y}, D n (I p (N h)) b y → len (N h) < len y) := by
  induction n with
  | zero =>
    constructor <;> intro _ _ _ _ d <;> cases d with
    | o => simp only [len]; omega
    | e e => cases e
  | succ n ih =>
    constructor
    · intro a b p h d
      cases d with
      | o => exact le_rfl
      | e e =>
        cases e with
        | p _ f => have := ih.2 f; simp only [len] at *; omega
        | q _ _ _ => simp only [len]; omega
    · intro p h b y d
      cases d with
      | o => simp only [len]; omega
      | e e =>
        cases e with
        | q e _ f =>
          have l := ih.1 f
          apply l.trans_lt
          cases f <;> exact e.src.lt

-- These four invariants are proved simultaneously in bounds.
-- Good records both the size bound and uniqueness among unary values.
def Col (n : ℕ) := ∀ {p c t q b}, D n p (N (N c)) t → D n q b t →
  len c < len b ∧ ∀ {d}, b = N (N d) → c = d

def Good (u y : T) := y = N u ∨ ((∃ a b, y = I a b) ∧ len (N u) < len y)
def Row (n : ℕ) := ∀ {s r u z y}, E n s r (N u) → D n s z y → Good u y
def Same (n : ℕ) := ∀ {s b u t y}, D n s b (N u) → D n t b y → Good u y
def Func (n : ℕ) := ∀ {s r x y}, E n s r x → E n s r y → x = y

theorem Good.eq (g : Good u (N v)) : u = v := by
  rcases g with h | ⟨⟨a,b,h⟩,_⟩
  · exact (N.inj h).symm
  · contradiction

theorem Good.le (g : Good u y) : len (N u) ≤ len y := by
  rcases g with rfl | h
  · exact le_rfl
  · exact h.2.le

theorem Big.good (h : Big (N u) s) : Good u s := by
  obtain ⟨a,b,c,e⟩ := h.1
  exact .inr ⟨⟨_,_,e⟩, h.lt⟩

theorem Col.reject (co : Col n) (d : D n p (N (N (I (I y z) b))) t)
    (f : D n q (N z) t) : False := by
  have := (co d f).1
  simp only [len] at this
  omega

theorem E.unQ (e : E n (N u) c k) (f : D n t k s) :
    s = I t k ∧ ∃ m a g, c = I k (N (N m)) ∧ E n k m g ∧ D n a g (N u) := by
  obtain ⟨a,b,d,rfl⟩ := e.out.1
  cases f
  cases e.up with
  | q j _ l => exact ⟨rfl, _, _, _, rfl, j, l⟩

theorem matchP (co : Col n) (e : E (n+1) (I t (I y z)) r (N u))
    (f : D n q (N z) t) : y = N u := by
  cases e with
  | p _ _ => rfl
  | q j d l =>
    obtain ⟨e',_,_,_,rfl,_,_⟩ := j.unQ l
    cases e'
    exact (co.reject d f).elim

theorem observe (co : Col n) (d : D n p (N (N c)) t) (f : D n t k s) :
    s = I t k ∨ s = N c ∨ ∃ h, k = N h ∧ len s < len k := by
  cases f with
  | o => exact .inl rfl
  | e e =>
    cases e.up with
    | p l _ =>
      rcases d.nn with h | ⟨_,g⟩
      · cases h
      · exact .inr (.inl (matchP co g.up l))
    | q _ _ _ => exact .inr (.inr ⟨_,rfl, by simp only [len]; omega⟩)

-- The label length compared with the size of the right child distinguishes P from Q.
theorem sepP (f : D n y (N z) r) : len r ≤ len (I y z) + 1 := by
  have := f.bound
  simp only [len] at *
  omega

theorem sepQ (co : Col n) (e : E n y c k) (d : D n p (N (N c)) t) (f : D n t k s) :
    rs s + 1 < len (I y (N (N c))) := by
  have := e.lt
  rcases observe co d f with rfl | rfl | ⟨h,rfl,l⟩
  · simp only [rs, len]; omega
  · simp only [rs, len]; omega
  · have := rs_le s
    simp only [len] at *
    omega

theorem funcStep (co : Col n) : Func (n+1) := by
  intro s r x y e g
  cases e with
  | p _ f =>
    cases g with
    | p _ _ => rfl
    | q j d l => exact ((sepQ co j d l).not_ge (sepP f)).elim
  | q j d l =>
    cases g with
    | p _ f => exact ((sepQ co j d l).not_ge (sepP f)).elim
    | q _ _ _ => rfl

theorem special (co : Col n) (e : E n (I (N u) (N v)) r y) : Big (I (N u) (N v)) y := by
  cases e.up with
  | q j d f =>
    rcases observe co d f with h | h | ⟨h,rfl,l⟩
    · cases h
      exact d.notN.elim
    · contradiction
    · exact j.src.weaken l.le

theorem label (e : E (n+1) s h (N u)) :
    (∃ v, h = I (N u) (N v)) ∨
    (Big (N u) h ∧ ∃ m f a, E n h m (N f) ∧ D n a (N f) (N u)) := by
  cases e with
  | q _ _ _ => exact .inl ⟨_, rfl⟩
  | p _ d =>
    cases d with
    | o => exact .inl ⟨_, rfl⟩
    | e g =>
      refine .inr ⟨g.out, ?_⟩
      cases g.up with
      | q j _ f =>
        cases f with
        | e l => exact ⟨_,_,_,j,.e l⟩

theorem Good.right (l : len (N u) ≤ len b) : Good u (I a b) :=
  .inr ⟨⟨_,_,rfl⟩,by simp only [len] at *; omega⟩

theorem labelCmp (co : Col n) (ro : Row n) (sa : Same n)
    (e : E (n+1) s h (N u)) (g : E (n+1) t h y) : Good u y := by
  have l := e.lab
  have mark := label e
  cases g with
  | q _ _ _ =>
    rcases mark with ⟨v,hv⟩ | ⟨⟨⟨a,b,c,hc⟩,_⟩,_⟩
    · cases hv
      exact .inl rfl
    · cases hc
  | p _ d =>
    cases d with
    | o =>
      rcases mark with ⟨v,hv⟩ | ⟨⟨⟨a,b,c,hc⟩,_⟩,_⟩
      · cases hv
        exact .inl rfl
      · cases hc
    | e j =>
      cases j.up with
      | p _ _ =>
        exact .inr ⟨⟨_,_,rfl⟩,by simp only [len] at *; omega⟩
      | q jj _ f =>
        rcases mark with ⟨v,rfl⟩ | ⟨_,m,w,a,j',f'⟩
        · have big := special co jj
          have ll := l.trans big.lt
          obtain ⟨a,b,c,rfl⟩ := big.1
          cases f
          exact Good.right ll.le
        · rcases ro j' (.e jj) with eq | ⟨⟨p,q,rfl⟩,ll⟩
          · subst_eqs
            exact sa f' f
          · cases f
            obtain ⟨v,eq,lv⟩ := f'.un
            cases eq
            exact Good.right (by simp only [len] at *; omega)

theorem sameStep (co : Col n) (ro : Row n) (sa : Same n) : Same (n+1) := by
  intro s b u t y d f
  cases d with
  | e e =>
    cases f with
    | o => exact Good.right (by have := e.lab; simp only [len] at *; omega)
    | e g => exact labelCmp co ro sa e g

theorem matchQ (co : Col n) (sa : Same n) (fu : Func n)
    (e : E (n+1) (I t k) r (N u)) (j : E n y c k) (d : D n p (N (N c)) t) :
    Good u y := by
  have l : len (N u) < len k := e.src.2
  cases j.up with
  | p _ _ => exact .inr ⟨⟨_,_,rfl⟩,by simp only [len] at *; omega⟩
  | q j' _ f' =>
    cases e with
    | p f _ => exact (co.reject d f).elim
    | q j d' f =>
      obtain ⟨he,m,a,g,rfl,hg,fa⟩ := j.unQ f
      cases he
      have eq := (co d d').2 rfl
      cases eq
      cases fu hg j'
      exact sa fa f'

-- Keep the first derivation fixed while bounding both incoming and outgoing D
-- derivations of height m at its source.
theorem rowStep (co : Col n) (sa : Same n) (fu : Func n) : Row (n+1) := by
  intro s r u z y e d
  suffices ∀ m, m ≤ n+1 →
      (∀ {b v}, D m s b v → Good u v) ∧
      (∀ {p b}, D m p b s → len (N u) ≤ len b) from
    (this _ le_rfl).1 d
  have l := e.src.lt
  have lr := e.src.2
  clear d
  intro m
  induction m with
  | zero =>
    intro _
    constructor
    · intro _ _ d
      cases d with
      | o => exact .inr ⟨⟨_,_,rfl⟩,by simp only [len] at *; omega⟩
      | e g => cases g
    · intro _ _ d
      cases d with
      | o => exact lr.le
      | e g => cases g
  | succ m ih =>
    intro hm
    have mn : m ≤ n := by omega
    specialize ih (by omega)
    constructor
    · intro _ _ d
      cases d with
      | o => exact .inr ⟨⟨_,_,rfl⟩,by simp only [len] at *; omega⟩
      | e g =>
        cases g with
        | p f _ => exact .inl (matchP co e (f.lift mn))
        | q j d f =>
          have l' := ih.2 f
          cases f with
          | o => exact matchQ co sa fu e (j.lift mn) (d.lift mn)
          | e _ => exact (j.src.weaken l').good
    · intro _ _ d
      cases d with
      | o => exact lr.le
      | e g =>
        cases g with
        | p _ f =>
          have := (ih.1 f).le
          simp only [len] at *
          omega
        | q _ _ _ => simp only [len] at *; omega

theorem colStep (ro : Row n) : Col n := by
  intro p c t q b d f
  constructor
  · rcases d.nn with rfl | ⟨_,e⟩
    · have := (edge n).1 f
      simp only [len] at this
      omega
    · have lr := e.src.2
      have l := e.src.lt
      cases f with
      | o => simp only [rs, len] at *; omega
      | e g =>
        cases g.up with
        | p _ h =>
          have := (ro e h).le
          simp only [len] at *
          omega
        | q _ _ _ => simp only [len] at *; omega
  · intro w eq
    subst b
    rcases d.nn with rfl | ⟨_,e⟩ <;> rcases f.nn with h | ⟨_,g⟩
    · cases h; rfl
    · obtain ⟨_,_,_,hh⟩ := g.src.1
      cases hh
    · obtain ⟨_,_,_,hh⟩ := e.src.1
      rw [h] at hh
      cases hh
    · exact (ro e (.e g)).eq

theorem bounds (n : ℕ) : Col n ∧ Row n ∧ Same n ∧ Func n := by
  induction n with
  | zero =>
    have ro : Row 0 := by intro _ _ _ _ _ e; cases e
    refine ⟨colStep ro, ro, ?_, ?_⟩
    · intro _ _ _ _ _ d
      cases d with
      | e e => cases e
    · intro _ _ _ _ e; cases e
  | succ n ih =>
    obtain ⟨co,ro,sa,fu⟩ := ih
    have ro' : Row (n+1) := rowStep co sa fu
    exact ⟨colStep ro', ro', sameStep co ro sa, funcStep co⟩

-- No source can carry both r and N r as exceptional labels.
theorem noNext (e : E n s r y) (g : E n s (N r) x) : False := by
  cases g.up with
  | p _ f =>
    cases e.up with
    | p _ l =>
      cases f with
      | e j =>
        cases l with
        | o =>
          have := j.lab
          simp only [len] at this
          omega
        | e h =>
          have he := (bounds n).2.2.2 h j
          have := congrArg len he
          simp only [len] at this
          omega
    | q j d l =>
      have low := sepQ (bounds n).1 j d l
      have hi := sepP f
      simp only [rs, len] at low hi
      omega

def Want (a b y : T) := ∃ r n, b = N r ∧ E n a r y

open Classical in
noncomputable def C (a b : T) :=
  if h : ∃ y, Want a b y then h.choose else I a b

theorem hit (e : E n a r y) : C a (N r) = y := by
  have h : ∃ x, Want a (N r) x := ⟨y,r,n,rfl,e⟩
  rw [C, dif_pos h]
  obtain ⟨s,m,he,g⟩ := h.choose_spec
  cases he
  exact (bounds (max m n)).2.2.2 (g.lift (le_max_left _ _)) (e.lift (le_max_right _ _))

theorem shape (a b : T) : C a b = I a b ∨ Want a b (C a b) := by
  unfold C
  split
  · rename_i h
    exact .inr h.choose_spec
  · exact .inl rfl

theorem ordinary (a b : T) (h : ∀ r, b ≠ N r) : C a b = I a b := by
  rcases shape a b with e | ⟨r,_,he,_⟩
  · exact e
  · exact (h r he).elim

theorem possible (a b : T) : ∃ n, D n a b (C a b) := by
  rcases shape a b with e | ⟨r,n,rfl,g⟩
  · rw [e]
    exact ⟨0,.o⟩
  · exact ⟨n,.e g⟩

theorem law (x y z : T) :
    C (C (C x (N y)) (C z y)) (N (C z (N y))) = z := by
  obtain ⟨n,d⟩ := possible x (N y)
  rcases shape z y with h | ⟨c,m,rfl,e⟩
  · rw [h, ordinary _ (I z y) (by intro r h; cases h)]
    obtain ⟨m,f⟩ := possible z (N y)
    exact hit (.p (d.lift (le_max_left n m)) (f.lift (le_max_right n m)))
  · have h : C z (N (N c)) = I z (N (N c)) := by
      rcases shape z (N (N c)) with h | ⟨r,k,hr,g⟩
      · exact h
      · cases hr
        exact (noNext (e.lift (le_max_left m k)) (g.lift (le_max_right m k))).elim
    rw [h]
    obtain ⟨k,f⟩ := possible (C x (N (N c))) (C z (N c))
    exact hit (.q (e.lift (m := n+m+k) (by omega))
      (d.lift (by omega)) (f.lift (by omega)))

theorem bad : ∃ a : T, N (N a) ≠ a := ⟨L, by intro h; cases h⟩

end CN11

/-! ## Row 12 -/

namespace CN12
noncomputable section
open Classical

inductive T where
  | L
  | N : T → T
  | J : T → T
  | I : T → T → T
open T
export T (N)

theorem infinite : Infinite T := by
  constructor
  intro h
  have inj : Function.Injective N := fun _ _ e => N.inj e
  obtain ⟨_,e⟩ := Finite.surjective_of_injective inj L
  cases e

abbrev K (a h : T) := I a (N h)
def len : T → ℕ
  | L => 1
  | N x | J x => len x + 1
  | I x y => len x + len y + 1

-- Each token stores the full grades of its children. Counting token nodes
-- ignores the natural numbers that record the ranks.
inductive Tok where
  | leaf
  | U : ℕ → Tok → Tok
  | B : ℕ → Tok → ℕ → Tok → Tok

abbrev Grade := ℕ × Tok
def up (d : Grade) : Grade := (d.1+1,d.2)
def down (d : Grade) : Grade := (d.1-1,d.2)
def un (d : Grade) : Grade := (0,.U d.1 d.2)
def bin (d e : Grade) : Grade := (0,.B d.1 d.2 e.1 e.2)

def count : Tok → ℕ
  | .leaf => 1
  | .U _ x => count x + 1
  | .B _ x _ y => count x + count y + 1

def Q (a b : T) := ∃ k, a = N (N (K b k))

-- On unused inputs we may also assign P and P' grades.
def g : T → Grade
  | L => (0,.leaf)
  | N x => un (g x)
  | J x => up (g x)
  | I a b =>
    let ga := g a
    let gb := g b
    if Q a b then up (up gb) else
    match a,b with
    | N _, I y _ => up (g y)
    | N x, J b =>
      if b = J x then up (un (un (down (g x)))) else
      match x with
      | I _ (N h) => up (un (un (g h)))
      | _ => up (un ga)
    | _, _ => bin ga gb

def rk (x : T) := (g x).1
def tok (x : T) := (g x).2
def sz (x : T) := count (tok x)
def Above (x y : T) := rk x = rk y + 1 ∧ tok x = tok y
def Pos (x : T) := 0 < rk x
def Plain (x : T) := ∀ a, x ≠ N a

variable {a b c d e f h i j k m p q r s t u v w x y z : T}

theorem gN (x : T) : g (N x) = un (g x) := by rw [g]
theorem gJ (x : T) : g (J x) = up (g x) := by rw [g]
theorem gQ (b k : T) : g (I (N (N (K b k))) b) = up (up (g b)) := by
  rw [g.eq_def (I _ _)]
  simp only [if_pos (show Q _ _ from ⟨k,rfl⟩)]

theorem gP (x y : T) : g (I (N x) (I y x)) = up (g y) := by
  have no : ¬Q (N x) (I y x) := by
    rintro ⟨k,e⟩
    have := congrArg len e
    simp only [len] at this
    omega
  rw [g.eq_def (I _ _)]
  simp only [if_neg no]

theorem gP₁ (b h : T) : g (I (N (K b h)) (J b)) = up (g (N (N h))) := by
  have no : ¬Q (N (K b h)) (J b) := by rintro ⟨k,e⟩; cases e
  have ne : b ≠ J (K b h) := by
    intro e
    have := congrArg len e
    simp only [len] at this
    omega
  rw [g.eq_def (I _ _), gN, gN]
  simp only [if_neg no]
  exact if_neg ne

theorem gP₂ (x : T) : g (I (N x) (J (J x))) = up (un (un (down (g x)))) := by
  have no : ¬Q (N x) (J (J x)) := by
    rintro ⟨k,e⟩
    have := congrArg len e
    simp only [len] at this
    omega
  rw [g.eq_def (I _ _)]
  simp only [if_neg no]
  exact if_pos trivial

theorem iCases (a b : T) :
    g (I a b) = bin (g a) (g b) ∨
    (∃ x, a = N x) ∧
    ((Q a b ∧ g (I a b) = up (up (g b))) ∨
     (∃ y z, b = I y z ∧ g (I a b) = up (g y)) ∨
     (∃ y d, b = J y ∧ g (I a b) = up (un d))) := by
  by_cases h : Q a b
  · obtain ⟨k,rfl⟩ := h
    exact .inr ⟨⟨_,rfl⟩, .inl ⟨⟨_,rfl⟩, gQ _ _⟩⟩
  rw [g.eq_def (I _ _)]
  simp only [if_neg h]
  cases a <;> cases b <;> first | exact .inl rfl | skip
  · refine .inr ⟨⟨_,rfl⟩,.inr (.inr ?_)⟩
    dsimp only
    split <;> first | exact ⟨_,_,rfl,rfl⟩ | split <;> exact ⟨_,_,rfl,rfl⟩
  · exact .inr ⟨⟨_,rfl⟩,.inr (.inl ⟨_,_,rfl,rfl⟩)⟩

theorem rkN (x : T) : rk (N x) = 0 := by rw [rk, gN]; rfl
theorem szN (x : T) : sz (N x) = sz x + 1 := by rw [sz, tok, gN]; rfl

theorem Above.ofG (e : g x = up (g y)) : Above x y := by
  unfold Above rk tok
  rw [e]
  exact ⟨rfl,rfl⟩

theorem Above.grade (e : Above x y) : g x = up (g y) := Prod.ext e.1 e.2
theorem Above.size (e : Above x y) : sz x = sz y := congrArg count e.2
theorem Above.pos (e : Above x y) : Pos x := by rw [Pos, e.1]; omega
theorem Above.pred (e : Above x y) : down (g x) = g y := by
  rw [e.grade]
  exact Prod.ext (Nat.add_sub_cancel _ _) rfl

theorem Above.same (e : Above x y) (f : Above x z) : g y = g z :=
  e.pred.symm.trans f.pred

theorem Pos.plain (e : Pos x) : Plain x := by
  rintro a rfl
  rw [Pos,rkN] at e
  exact lt_irrefl _ e

theorem gSz (e : g x = g y) : sz x = sz y := congrArg (fun a : Grade => count a.2) e
theorem gRk (e : g x = g y) : rk x = rk y := congrArg Prod.fst e
theorem gTok (e : g x = g y) : tok x = tok y := congrArg Prod.snd e

theorem iZero (e : rk (I a b) = 0) : g (I a b) = bin (g a) (g b) := by
  rcases iCases a b with h | ⟨_,h⟩
  · exact h
  rcases h with ⟨_,h⟩ | ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩ <;> simp [rk,h,up] at e

theorem unInj {d e : Grade} (h : (un d).2 = (un e).2) : d = e := by
  obtain ⟨p,q⟩ := Tok.U.inj h
  exact Prod.ext p q

theorem asN {d : Grade} (e : g a = un d) : ∃ u, a = N u := by
  cases a with
  | L => rw [g] at e; cases e
  | N _ => exact ⟨_,rfl⟩
  | J x => simp [gJ,up,un] at e
  | I x y =>
    have h := iZero (show rk (I x y) = 0 by rw [rk,e]; rfl)
    rw [h] at e
    cases e

theorem kCases (a h : T) :
    g (K a h) = bin (g a) (g (N h)) ∨
    (Q a (N h) ∧ g (K a h) = up (up (g (N h)))) := by
  rcases iCases a (N h) with e | ⟨_,e⟩
  · exact .inl e
  rcases e with e | ⟨_,_,e,_⟩ | ⟨_,_,e,_⟩
  · exact .inr e
  · cases e
  · cases e

theorem kRank (a h : T) : rk (K a h) = 0 ∨ rk (K a h) = 2 := by
  rcases kCases a h with e | ⟨_,e⟩
  · left; rw [rk,e]; rfl
  · right; rw [rk,e,gN]; rfl

theorem kRight (a h : T) : sz h < sz (K a h) := by
  rcases kCases a h with e | ⟨_,e⟩ <;>
    simp only [sz,tok,e,gN,bin,up,un,count] <;> omega

theorem kDefault (e : Plain a) (h : T) : g (K a h) = bin (g a) (g (N h)) := by
  rcases kCases a h with h | ⟨⟨_,h⟩,_⟩
  · exact h
  · exact (e _ h).elim

theorem kLeft (e : Plain a) (h : T) : sz a < sz (K a h) := by
  simp only [sz,tok,kDefault e,bin,count]
  omega

theorem kZero (e : Plain a) (h : T) : rk (K a h) = 0 := by
  rw [rk,kDefault e]; rfl

theorem plainI (a b : T) : Plain (I a b) := by intro _ e; cases e

-- In the positive-rank case a token collision would give the same collision
-- on a strictly smaller K tree.
theorem kTok (a h : T) : tok (K a h) ≠ tok a := by
  intro he
  rcases kCases a h with e | ⟨⟨k,rfl⟩,e⟩
  · have l : sz a < sz (K a h) := by simp only [sz,tok,e,bin,count]; omega
    exact l.ne (congrArg count he.symm)
  · change (g _).2 = (g _).2 at he
    rw [e,gN,gN,gN] at he
    have eq : g h = un (g (K (N h) k)) := unInj he
    obtain ⟨u,rfl⟩ := asN eq
    rw [gN] at eq
    have eq' : g u = g (K (N (N u)) k) := unInj (congrArg Prod.snd eq)
    rcases kCases (N (N u)) k with e' | ⟨⟨w,hw⟩,e'⟩
    · have l : sz (N (N u)) < sz (K (N (N u)) k) := by
        simp only [sz,tok,e',bin,count]; omega
      rw [← gSz eq',szN,szN] at l
      omega
    · have hu : u = K (N k) w := N.inj (N.inj hw)
      have et : tok u = tok (N k) := by rw [tok,eq',e']; rfl
      rw [hu] at et
      exact kTok (N k) w et
termination_by len a + len h
decreasing_by
  subst_eqs
  simp only [len]
  omega

-- Static overestimate for the range of a column.
inductive Col : T → T → Prop where
  | i {x a : T} : Col x (I a x)
  | j {b h : T} : Pos b → Col (K b h) (J b)
  | jj {x : T} : Pos x → Col x (J (J x))
  | left {v p : T} : Col (N (K v p)) v
  | up {v h : T} : Above v h → Col (N h) v

theorem Col.unary (e : Col (N h) v) :
    (∃ p, v = K p h) ∨ (∃ p, h = K v p) ∨ Above v h := by
  cases e with
  | i => exact .inl ⟨_,rfl⟩
  | jj h => exact (h.plain _ rfl).elim
  | left => exact .inr (.inl ⟨_,rfl⟩)
  | up h => exact .inr (.inr h)

theorem Col.nonK (px : Plain x) (e : Col x (K a h)) : False := by
  cases e with
  | i | left | up => exact px _ rfl

def lhs : T → T
  | I a _ => a
  | _ => L

inductive Slot (x t : T) : Prop where
  | low : rk t = 0 → sz x < sz t → (∃ a b c d, tok t = .B a b c d) → Slot x t
  | jump : rk t = rk x + 2 → sz t = sz x → Slot x t
  | small : rk x = 0 → rk t = rk (lhs x) + 1 → sz t < sz x → Slot x t
  | unit : 0 < rk x → rk t = 1 → (∃ a b, tok t = .U a b) → Slot x t

theorem Slot.noAbove (e : Slot x v) (f : Slot x j) (l : Above v j) : False := by
  have := l.size
  obtain ⟨hr,ht⟩ := l
  cases e <;> cases f <;> try omega
  rename_i eu _ _ eb
  obtain ⟨_,_,eu⟩ := eu
  obtain ⟨_,_,_,_,eb⟩ := eb
  rw [eu,eb] at ht
  cases ht

theorem slotP (e : Above t a) : Slot (I a b) t := by
  by_cases h : rk (I a b) = 0
  · refine .small h e.1 ?_
    rw [e.size]
    simp only [sz,tok,iZero h,bin,count]
    omega
  · have ha : ∃ x, a = N x := by
      rcases iCases a b with d | d
      · exact (h (by rw [rk,d]; rfl)).elim
      · exact d.1
    obtain ⟨x,rfl⟩ := ha
    refine .unit (by omega) (by rw [e.1,rkN]) ?_
    rw [e.2,tok,gN]
    exact ⟨_,_,rfl⟩

theorem slotQ (e : g t = up (up (g x))) : Slot x t :=
  .jump (by rw [rk,e]; rfl) (by rw [sz,tok,e]; rfl)

theorem Col.slot (px : Plain x) (e : Col x t) : Slot x t := by
  cases e with
  | @i x a =>
    rcases iCases a x with eq | ⟨_,(⟨_,eq⟩ | ⟨y,z,rfl,eq⟩ | ⟨y,d,rfl,eq⟩)⟩
    · exact .low (by rw [rk,eq]; rfl) (by simp only [sz,tok,eq,bin,count]; omega)
        (by rw [tok,eq]; exact ⟨_,_,_,_,rfl⟩)
    · exact slotQ eq
    · exact slotP (.ofG eq)
    · refine .unit (by simp [rk,gJ,CN12.up]) (by rw [rk,eq]; rfl) ?_
      rw [tok,eq]; exact ⟨_,_,rfl⟩
  | j _ => exact slotP (.ofG (gJ _))
  | jj _ => exact slotQ (by rw [gJ,gJ])
  | left | up => exact (px _ rfl).elim

theorem noKK (a b c d : T) (l : Above (K a b) (K c d)) : False := by
  have := l.1
  have := kRank a b
  have := kRank c d
  omega

theorem Col.diff (e : Col (N h) v) (l : g v = g h) : False := by
  rcases e.unary with ⟨p,rfl⟩ | ⟨p,rfl⟩ | a
  · exact (kRight _ _).ne (gSz l.symm)
  · exact kTok _ _ (gTok l.symm)
  · have := a.1
    have := gRk l
    omega

theorem Col.fall (e : Col (N h) v) (l : sz v < sz h) : ∃ p, h = K v p := by
  rcases e.unary with ⟨p,rfl⟩ | d | a
  · exact ((kRight _ _).not_gt l).elim
  · exact d
  · exact (l.ne a.size).elim

theorem Col.noStep (e : Col x v) (f : Col x j) (l : Above v j) : False := by
  by_cases px : Plain x
  · exact (e.slot px).noAbove (f.slot px) l
  unfold Plain at px
  push Not at px
  obtain ⟨h,rfl⟩ := px
  have ls := l.size
  have lr := l.1
  rcases e.unary with ⟨p,rfl⟩ | ⟨p,rfl⟩ | a
  · have := kRank p h
    have pj : Pos j := by unfold Pos; omega
    have := kRight p h
    rcases f.unary with ⟨q,rfl⟩ | ⟨q,rfl⟩ | b
    · exact noKK _ _ _ _ l
    · have := kLeft pj.plain q; omega
    · have := b.size; omega
  · have := kLeft l.pos.plain p
    obtain ⟨q,eq⟩ := f.fall (by omega)
    cases eq
    omega
  · exact f.diff (l.same a)

theorem kPlain (eq : g v = g (K a h)) : Plain v := by
  rintro x rfl
  obtain ⟨_,e⟩ := asN (eq.symm.trans (gN x))
  cases e

theorem kGrade (eq : g (K a h) = g (K b k)) : g h = g k := by
  rcases kCases a h with e | ⟨_,e⟩ <;> rcases kCases b k with f | ⟨_,f⟩ <;>
    rw [e,f,gN,gN] at eq
  · exact unInj (Tok.B.inj (congrArg Prod.snd eq)).2.2.2
  · cases eq
  · cases eq
  · have h := congrArg Prod.snd eq
    exact unInj h

theorem Col.ident (e : Col x v) (f : Col x (K w q)) (g₀ : g v = g w) : x = N q := by
  by_cases px : Plain x
  · exact (f.nonK px).elim
  unfold Plain at px
  push Not at px
  obtain ⟨h,rfl⟩ := px
  have gs := gSz g₀
  rcases f.unary with ⟨p,eq⟩ | ⟨p,rfl⟩ | l
  · cases eq; rfl
  · have : sz (K w q) < sz (K (K w q) p) := kLeft (plainI w (N q)) p
    rcases e.unary with ⟨r,rfl⟩ | ⟨r,eq⟩ | a
    · have := kRight r (K (K w q) p)
      have := kLeft (kPlain g₀.symm) q
      omega
    · cases eq
      exact (kTok _ _ (gTok g₀)).elim
    · have pw : Pos w := by rw [Pos,← gRk g₀]; exact a.pos
      have := kLeft pw.plain q
      have := a.size
      omega
  · rcases e.unary with ⟨p,rfl⟩ | ⟨p,rfl⟩ | a
    · exact (Nat.ne_of_gt l.pos (kZero (kPlain g₀.symm) _)).elim
    · exact (noKK _ _ _ _ l).elim
    · exact (kTok _ _ (l.2.trans (a.2.symm.trans (gTok g₀)))).elim

theorem Col.anti (e : Col (N h) j) (f : Col (N h) v)
    (eq : g v = g (K a j)) : False := by
  have l := (kRight a j).trans_eq (gSz eq).symm
  rcases f.unary with ⟨p,rfl⟩ | ⟨p,rfl⟩ | d
  · exact e.diff (kGrade eq.symm)
  · obtain ⟨q,he⟩ := e.fall (l.trans (kLeft (kPlain eq) p))
    cases he
    exact l.false
  · obtain ⟨q,rfl⟩ := e.fall (l.trans_eq d.size)
    apply noKK a j j q
    exact Above.ofG (eq.symm.trans d.grade)

theorem Col.sep (e : Col x k) (f : Col x (K a k)) : False := by
  by_cases px : Plain x
  · exact f.nonK px
  unfold Plain at px
  push Not at px
  obtain ⟨h,rfl⟩ := px
  exact e.anti f (a := a) rfl

-- Equal-grade witnesses force the only possible link between two columns.
theorem chain (e : Col (N h) v) (f : Col (N j) w) (eq : g v = g w)
    (c : Col (N h) j) : j = K w h := by
  rcases f.unary with ⟨p,rfl⟩ | ⟨p,rfl⟩ | d
  · exact (c.anti e eq).elim
  · cases e.ident c eq
    rfl
  · exact (e.noStep c (Above.ofG (eq.trans d.grade))).elim

-- W combines columns. For J b we use all unary columns N h selected by Aux.
-- The second disjunct allows all h one grade below a when b = J a.
def Aux (b : T) (f : T → Prop) (h : T) :=
  (∃ v, Above b v ∧ Col (N h) v) ∧ (f h ∨ ∃ a, b = J a ∧ Above a h)

def W : T → T → Prop
  | I (N x) _ => Col x
  | J a => fun t => ∃ h, Aux a (W a) h ∧ Col (N h) t
  | _ => fun _ => False

abbrev U (b h : T) := Aux b (W b) h

theorem WJ (a t : T) : W (J a) t ↔ ∃ h, U a h ∧ Col (N h) t := by rw [W]
theorem WI (x b t : T) : W (I (N x) b) t ↔ Col x t := by rw [W]

theorem aj (x : T) : Above (J x) x := Above.ofG (gJ _)

theorem U.jump (e : Above a h) : U (J a) h :=
  ⟨⟨_,aj _,.up e⟩,.inr ⟨_,rfl,e⟩⟩

theorem U.pos (e : U b h) : Pos b := by
  obtain ⟨_,d,_⟩ := e.1
  exact d.pos

theorem U.absent (e : U b h) (l : Above b h) : False := by
  obtain ⟨_,d,c⟩ := e.1
  exact c.diff (d.same l)

theorem U.proj (e : U b j) (eq : g r = g b) (c : Col (N j) (K r k)) : k = j := by
  have pr : Pos r := by rw [Pos,gRk eq]; exact e.pos
  obtain ⟨v,d,f⟩ := e.1
  rcases c.unary with ⟨_,he⟩ | ⟨q,rfl⟩ | l
  · exact N.inj (I.inj he).2
  · have sv : sz v < sz (K r k) := by rw [← d.size,← gSz eq]; exact kLeft pr.plain _
    have lk : sz (K r k) < sz (K (K r k) q) := kLeft (plainI _ _) _
    obtain ⟨p,he⟩ := f.fall (sv.trans lk)
    cases he
    exact (lt_irrefl _ sv).elim
  · exact (Nat.ne_of_gt l.pos (kZero pr.plain _)).elim

def Sep (b : T) := ∀ {r k}, Above b r → W b k → W b (K r k) → False

theorem avoid (ih : Sep b) (e : U b h) (d : Above b r) (l : W b (K r h)) : False := by
  rcases e.2 with m | ⟨a,rfl,p⟩
  · exact ih d m l
  · obtain ⟨j,u,c⟩ := (WJ _ _).mp l
    cases u.proj (d.same (aj _)) c
    exact u.absent p

theorem sparse (ih : Sep b) (e : U b h) (f : U b j) (c : Col (N h) j) : False := by
  obtain ⟨v,d,t⟩ := e.1
  obtain ⟨w,d',t'⟩ := f.1
  have he := chain t t' (d.same d') c
  subst j
  rcases f.2 with l | ⟨a,rfl,p⟩
  · exact avoid ih e d' l
  · exact kTok _ _ (p.2.symm.trans (gTok ((aj _).same d')))

theorem separation (b : T) : Sep b := by
  induction b with
  | J x ih =>
    intro r k d p q
    obtain ⟨h,u,c⟩ := (WJ _ _).mp p
    obtain ⟨j,v,f⟩ := (WJ _ _).mp q
    cases v.proj (d.same (aj _)) f
    exact sparse ih u v c
  | I a b _ _ =>
    intro r k d p q
    cases a <;> simp only [W] at p q
    exact p.sep q
  | L | N => intro r k d p; simp [W] at p

-- Ordinary operation. Only double negations in the first argument can make a J tree.
def O : T → T → T
  | N (N h), b =>
    if Above b h then J (J b)
    else if b = K (lhs b) h ∧ U (lhs b) h then J (lhs b)
    else I (N (N h)) b
  | a,b => I a b

theorem Oc (a b : T) :
    O a b = I a b ∨
    (∃ h c, a = N (N h) ∧ b = K c h ∧ U c h ∧ O a b = J c) ∨
    (∃ h, a = N (N h) ∧ Above b h ∧ O a b = J (J b)) := by
  cases a <;> try exact .inl rfl
  rename_i x
  cases x <;> try exact .inl rfl
  rw [O]
  split
  · rename_i e; exact .inr (.inr ⟨_,rfl,e,rfl⟩)
  split
  · rename_i e; exact .inr (.inl ⟨_,_,rfl,e.1,e.2,rfl⟩)
  exact .inl rfl

theorem Oplain (px : Plain x) (b : T) : O (N x) b = I (N x) b := by
  rcases Oc (N x) b with e | ⟨_,_,e,_⟩ | ⟨_,e,_⟩
  · exact e
  all_goals exact (px _ (N.inj e)).elim

theorem OK (a h : T) : O a (N h) = K a h := by
  rcases Oc a (N h) with e | ⟨_,_,_,e,_⟩ | ⟨_,_,d,_⟩
  · exact e
  · cases e
  · exact (d.pos.plain _ rfl).elim

theorem OJ (u : U b h) : O (N (N h)) (K b h) = J b := by
  have n : ¬Above (K b h) h := fun d => (kRight _ _).ne d.size.symm
  rw [O,if_neg n,if_pos ⟨rfl,u⟩]
  rfl

theorem OJJ (d : Above b h) : O (N (N h)) b = J (J b) := by rw [O,if_pos d]

theorem Ocol (a x : T) : Col x (O a x) := by
  rcases Oc a x with e | ⟨h,b,rfl,rfl,u,e⟩ | ⟨h,rfl,d,e⟩ <;> rw [e]
  · exact .i
  · exact .j u.pos
  · exact .jj d.pos

-- The second exception rule only needs designated pairs with a positive
-- output rank. The P' outputs are unary, so they never enter this test.
def Can (s y : T) := s = J y ∨
  ∃ x, s = I (N x) (I y x) ∧ O (N x) (I y x) = I (N x) (I y x)

theorem Can.grade (e : Can s y) : Above s y := by
  rcases e with rfl | ⟨x,rfl,_⟩
  · exact aj _
  · exact Above.ofG (gP _ _)

theorem Can.unique (e : Can s y) (f : Can s z) : y = z := by
  rcases e with rfl | ⟨x,rfl,_⟩ <;> rcases f with e | ⟨_,e,_⟩ <;> cases e <;> rfl

theorem designate (x y : T) (c : Col x t) :
    Above (O (N x) (O y x)) y ∧ W (O (N x) (O y x)) t ∧
    (Pos y → Can (O (N x) (O y x)) y) := by
  rcases Oc y x with e | ⟨h,b,rfl,rfl,_,e⟩ | ⟨h,rfl,d,e⟩ <;> rw [e]
  · rcases Oc (N x) (I y x) with f | ⟨h,b,_,eq,u,f⟩ | ⟨h,eq,d,f⟩
    · rw [f]
      exact ⟨Above.ofG (gP _ _),(WI _ _ _).mpr c,fun _ => .inr ⟨_,rfl,f⟩⟩
    · cases eq
      rw [f]
      exact ⟨aj _,(WJ _ _).mpr ⟨_,u,c⟩,fun _ => .inl rfl⟩
    · cases eq
      exact ((kRight y h).ne d.size.symm).elim
  · rw [Oplain (plainI _ _)]
    exact ⟨Above.ofG (gP₁ _ _),(WI _ _ _).mpr c,fun p => (p.plain _ rfl).elim⟩
  · rw [Oplain d.pos.plain]
    have eq : g (I (N x) (J (J x))) = up (g (N (N h))) := by
      rw [gP₂,d.pred,gN,gN]
    exact ⟨Above.ofG eq,(WI _ _ _).mpr c,fun p => (p.plain _ rfl).elim⟩

-- E s r y prescribes C s (N r) = y. The ordinary-label rule covers all
-- outputs one grade below s, including the cases generated by Q and by J.
inductive E : T → T → T → Prop where
  | ord {s y t : T} : Above s y → W s t → E s (K y t) y
  | exc {s y t r : T} : Can s y → W s t → E y t r → E s r y

theorem E.grade (e : E s r y) : Above s y := by
  cases e with
  | ord d _ => exact d
  | exc c _ _ => exact c.grade

theorem E.kind (e : E s r y) :
    (∃ t, r = K y t ∧ W s t) ∨
    (Above y r ∧ Can s y ∧ ∃ t, W s t ∧ E y t r) := by
  cases e with
  | ord _ w => exact .inl ⟨_,rfl,w⟩
  | exc c w e => exact .inr ⟨e.grade,c,_,w,e⟩

theorem E.unique (e : E s r y) (f : E s r z) : y = z := by
  have eq := gTok (e.grade.same f.grade)
  rcases e.kind with ⟨_,rfl,_⟩ | ⟨a,c,_⟩ <;> rcases f.kind with ⟨_,he,_⟩ | ⟨b,d,_⟩
  · exact (I.inj he).1
  · exact (kTok _ _ (b.2.symm.trans eq.symm)).elim
  · subst r; exact (kTok _ _ (a.2.symm.trans eq)).elim
  · exact c.unique d

theorem E.col (e : E s r y) : Col (N r) y := by
  rcases e.kind with ⟨_,rfl,_⟩ | ⟨d,_⟩
  · exact .left
  · exact .up d

theorem E.member (e : E s (K y t) y) : W s t := by
  rcases e.kind with ⟨_,he,w⟩ | ⟨d,_⟩
  · cases he; exact w
  · exact (kTok _ _ d.2.symm).elim

-- Two related labels at one source force the J case of the ordinary operation.
theorem labels (e : E y v b) (f : E y t d) (c : Col (N v) t) :
    Above b v ∧ y = J b := by
  have eq := chain e.col f.col (e.grade.same f.grade) c
  subst t
  have w := f.member
  rcases e.kind with ⟨k,rfl,l⟩ | ⟨a,h,k,wk,ek⟩
  · exact (separation _ e.grade l w).elim
  refine ⟨a,?_⟩
  rcases h with h | ⟨x,rfl,ho⟩
  · exact h
  have cv := (WI _ _ _).mp w
  have ck := (WI _ _ _).mp wk
  rcases ek.kind with ⟨p,rfl,wp⟩ | ⟨l,_⟩
  · have hx := cv.ident ck rfl
    subst x
    have u : U b p := ⟨⟨_,a,cv⟩,.inl wp⟩
    rw [OJ u] at ho
    cases ho
  · exact (cv.noStep ck l).elim

def Want (a b y : T) := ∃ r, b = N r ∧ E a r y

def C (a b : T) :=
  if h : ∃ y, Want a b y then h.choose else O a b

theorem hit (e : E a r y) : C a (N r) = y := by
  have h : ∃ x, Want a (N r) x := ⟨y,r,rfl,e⟩
  rw [C,dif_pos h]
  obtain ⟨s,eq,f⟩ := h.choose_spec
  cases eq
  exact f.unique e

theorem shape (a x : T) : C a x = O a x ∨ Want a x (C a x) := by
  unfold C
  split
  · rename_i h
    exact .inr h.choose_spec
  · exact .inl rfl

theorem Ccol (a x : T) : Col x (C a x) := by
  rcases shape a x with e | ⟨r,rfl,f⟩
  · rw [e]; exact Ocol _ _
  · exact f.col

theorem Cleft (x b : T) : C (N x) b = O (N x) b := by
  rcases shape (N x) b with e | ⟨r,rfl,f⟩
  · exact e
  · exact (f.grade.pos.plain _ rfl).elim

theorem Cneg (y t : T) : C y (N t) = K y t ∨ E y t (C y (N t)) := by
  rcases shape y (N t) with e | ⟨r,eq,f⟩
  · exact .inl (e.trans (OK _ _))
  · cases eq; exact .inr f

theorem first (y : T) (c : Col x t) : E (O (N x) (O y x)) (C y (N t)) y := by
  obtain ⟨d,w,h⟩ := designate x y c
  rcases Cneg y t with r | e
  · rw [r]; exact .ord d w
  · exact .exc (h e.grade.pos) w e

theorem OQ (b k : T) : O (N (N (K b k))) b = I (N (N (K b k))) b := by
  rcases Oc (N (N (K b k))) b with e | ⟨h,c,eq,he,_⟩ | ⟨h,eq,d,_⟩
  · exact e
  · cases eq
    have := congrArg len he
    simp only [len] at this
    omega
  · cases eq; exact (kTok _ _ d.2.symm).elim

theorem second (e : E y v b) (c : Col (N v) t) :
    E (O (N (N v)) b) (C y (N t)) y := by
  have w : Above b v → W (J (J b)) t := fun d => (WJ _ _).mpr ⟨_,U.jump d,c⟩
  rcases Cneg y t with r | f
  · rw [r]
    rcases e.kind with ⟨k,rfl,_⟩ | ⟨d,_⟩
    · rw [OQ]
      exact .ord (Above.ofG (by rw [gQ,e.grade.grade])) ((WI _ _ _).mpr c)
    · rw [OJJ d]
      exact .ord (Above.ofG (by rw [gJ,gJ,e.grade.grade])) (w d)
  · obtain ⟨d,rfl⟩ := labels e f c
    rw [OJJ d]
    exact .exc (.inl rfl) (w d) f

theorem law (x y z : T) :
    C (C (N x) (C y x)) (N (C y (N (C z x)))) = y := by
  rw [Cleft]
  apply hit
  have c := Ccol z x
  rcases shape y x with e | ⟨v,rfl,f⟩
  · rw [e]
    exact first y c
  · exact second f c

theorem bad : ∃ a : T, N (N a) ≠ a := ⟨L, by intro h; cases h⟩

end
end CN12

/-! ## Row 18 -/

namespace CN18

/- Countermodel for row 18. Negation adds a unary node to a finite tree.
Implication joins two trees unless an exception is forced by the law.
We prove the exception relation functional before defining C by choice. -/
inductive T where
  | leaf
  | N (a : T)
  | I (a b : T)

export T (N I)
abbrev K (a w : T) := I a (N w)

@[local simp] def sz : T → ℕ
  | .leaf => 1
  | N a => sz a + 1
  | I a b => sz a + sz b + 1

def left : T → T
  | I a _ => a
  | _ => .leaf

-- At a K tree the bound on a label controls only the payload w.
def Plain : T → Prop
  | I _ (N _) => False
  | _ => True

def weight : T → ℕ
  | I _ (N w) => sz w
  | a => sz a

theorem shape (a : T) : (Plain a ∧ weight a = sz a) ∨ ∃ b w, a = K b w := by
  cases a with
  | I a b =>
    cases b with
    | N w => exact .inr ⟨_, _, rfl⟩
    | _ => exact .inl ⟨trivial, rfl⟩
  | _ => exact .inl ⟨trivial, rfl⟩

theorem weight_le (a : T) : weight a ≤ sz a := by
  rcases shape a with ⟨_, h⟩ | ⟨b, w, rfl⟩
  · exact h.le
  · change sz w ≤ sz (I b (N w))
    simp only [sz]
    omega

/- E s r z prescribes C s (N r) = z. L r z covers the possible labels
r = C x (C z (N x)) with left r = x. S x t covers all possible C x y.
H and M distinguish the ordinary and exceptional cases of C z (N x).
P and Q make the same distinction for C t (N z). -/
mutual
  inductive E : T → T → T → Prop where
    | P {r z t} : L r z → S (left r) t → E (K t z) r z
    | Q {r z t s} : L r z → S (left r) t → E t z s → E s r z
  inductive L : T → T → Prop where
    | H {x z} : L (I x (K z x)) z
    | M {x z g} : E z x g → L (I x g) z
  inductive S : T → T → Prop where
    | ord {x y} : S x (I x y)
    | exc {x r t} : E x r t → S x t
end

variable {s r z x y t a b w v g h d : T}

theorem E.label (e : E s r z) : L r z := by cases e <;> assumption

theorem E.source (e : E s r z) : (∃ t, s = K t z ∧ S (left r) t) ∨ L z s := by
  cases e with
  | P _ c => exact .inl ⟨_, rfl, c⟩
  | Q _ _ f => exact .inr f.label

theorem E.back (e : E s r z) (p : Plain s) : L z s := by
  rcases e.source with ⟨_, rfl, _⟩ | l
  · exact False.elim p
  · exact l

theorem L.atK (l : L (K a w) s) :
    ∃ q, s = K q (N w) ∧ L a (N w) ∧ S (left a) q := by
  cases l with
  | M e =>
    rcases e.source with ⟨q, rfl, c⟩ | l'
    · exact ⟨q, rfl, e.label, c⟩
    · cases l'

theorem L.plain (l : L r z) (p : Plain z) : Plain r := by
  rcases shape r with ⟨hr, _⟩ | ⟨a, w, rfl⟩
  · exact hr
  · obtain ⟨_, rfl, _⟩ := l.atK
    exact False.elim p

theorem L.bound (l : L r z) : weight z < sz r := by
  induction r generalizing z with
  | I x g _ ih =>
    cases l with
    | H =>
      have := weight_le z
      simp only [sz]
      omega
    | M e =>
      rcases e.source with ⟨_, rfl, _⟩ | l'
      · change sz g < sz (I x g)
        simp only [sz]
        omega
      · exact lt_trans (ih l') (by simp only [sz]; omega)
  | _ => cases l

theorem L.lt (l : L r y) (p : Plain y) : sz y < sz r := by
  rcases shape y with ⟨_, h⟩ | ⟨_, _, rfl⟩
  · exact h ▸ l.bound
  · exact False.elim p

theorem L.payload_lt (l : L r (K a w)) : sz w < sz r := l.bound

theorem E.noH (e : E s x (K a x)) : False := lt_irrefl _ e.label.payload_lt

theorem L.atH (l : L (I x (K y x)) z) : z = y := by
  cases l with
  | H => rfl
  | M e => exact e.noH.elim

-- At a label with a plain output, any other output carries a larger payload.
theorem L.compare (l : L r y) (p : Plain y) (k : L r z) :
    z = y ∨ ∃ a w, z = K a w ∧ sz y < sz w := by
  induction r generalizing y z with
  | I x g _ ih =>
    cases l with
    | H => exact .inl k.atH
    | M e =>
      have ly := e.back p
      cases k with
      | H => exact e.noH.elim
      | M f =>
        rcases f.source with ⟨_, rfl, _⟩ | lz
        · exact .inr ⟨_, _, rfl, ly.lt p⟩
        · exact ih ly p lz
  | _ => cases l

theorem S.split (c : S x t) (p : Plain x) : (∃ b, t = I x b) ∨ L t x := by
  cases c with
  | ord => exact .inl ⟨_, rfl⟩
  | exc e => exact .inr (e.back p)

theorem S.noLoop (c : S x x) (p : Plain x) : False := by
  rcases c.split p with ⟨b, h⟩ | l
  · have := congrArg sz h
    simp only [sz] at this
    omega
  · exact lt_irrefl _ (l.lt p)

theorem S.kleft (c : S x (K h s)) (p : Plain x) : h = x := by
  rcases c.split p with ⟨b, e⟩ | l
  · exact (T.I.inj e).1
  · exact False.elim (l.plain p)

-- At a K label only rule P is possible. In Q the inner derivation has
-- another K label, so the induction hypothesis makes that inner step P.
theorem E.atK (e : E s r z) :
    ∀ {a w}, r = K a w → ∃ h, s = K h z ∧ S a h := by
  induction e using E.rec (motive_2 := fun _ _ _ => True)
      (motive_3 := fun _ _ _ => True) with
  | H | M | ord | exc => trivial
  | P _ c _ _ =>
    rintro a w rfl
    exact ⟨_, rfl, c⟩
  | Q l c f _ _ ih =>
    rintro a w rfl
    obtain ⟨q, rfl, la, cq⟩ := l.atK
    obtain ⟨_, _, lq, _⟩ := f.label.atK
    obtain ⟨h, rfl, ch⟩ := ih rfl
    have ha : h = a := c.kleft (la.plain trivial)
    subst h
    have pq := lq.plain trivial
    rcases ch.split pq with ⟨b, rfl⟩ | k
    · exact False.elim (S.noLoop (x := q) cq pq)
    · rcases la.compare trivial k with rfl | ⟨_, _, rfl, _⟩
      · cases lq
      · exact False.elim pq

theorem E.fromK (e : E (K a w) x g) : g = w ∨ L g (K a w) := by
  rcases e.source with ⟨_, eq, _⟩ | l
  · exact .inl (T.N.inj (T.I.inj eq).2).symm
  · exact .inr l

-- A K output forces a K source with strictly larger payload.
theorem E.largeSource (e : E s r (K a w)) : ∃ b v, s = K b v ∧ sz w < sz v := by
  rcases e.source with ⟨_, rfl, _⟩ | l
  · exact ⟨_, _, rfl, by simp only [sz]; omega⟩
  · obtain ⟨_, rfl, _⟩ := l.atK
    exact ⟨_, _, rfl, by simp⟩

theorem E.outSmall (e : E (K a w) x (K b v)) : sz v < sz w := by
  obtain ⟨_, _, eq, lt⟩ := e.largeSource
  cases eq
  exact lt

theorem E.labelSmall (e : E (K a w) (K b v) g) : sz v < sz w := by
  obtain ⟨_, rfl, _⟩ := e.label.atK
  exact lt_trans (show sz v < sz (N v) by simp) e.outSmall

-- A K output with a large payload cannot have used an exception at x.
theorem S.forced (c : S x (K h s)) (e : E (K a w) x g) (hs : sz w < sz s) : h = x := by
  cases c with
  | ord => rfl
  | exc f =>
    obtain ⟨_, _, rfl, lt⟩ := f.largeSource
    exact False.elim (lt_asymm hs (lt_trans lt e.labelSmall))

-- In Q at an M label, the label determines the left child of a K output.
theorem qLeft (m : E (K a w) x g) (c : S x t) (f : E t (K a w) s) :
    a = left x := by
  obtain ⟨q, rfl, la, _⟩ := f.label.atK
  obtain ⟨h, rfl, ch⟩ := f.atK rfl
  have eq := c.forced m (by simp only [sz]; omega)
  subst h
  have pa := la.plain trivial
  have wa := la.lt trivial
  rcases ch.split pa with ⟨_, rfl⟩ | k
  · rfl
  · rcases k.compare pa m.label with rfl | ⟨_, _, rfl, lt⟩
    · rcases m.fromK with eq | l
      · subst w
        simp only [sz] at wa
        omega
      · rcases la.compare trivial l with eq | ⟨_, _, eq, lt⟩
        · cases eq
        · cases eq
          simp only [sz] at lt
          omega
    · have := m.outSmall
      simp only [sz] at wa
      omega

-- At a common source the payload bounds exclude a plain output and
-- a different K output occurring together.
theorem E.uniquePlain (e : E s r y) (p : Plain y) (f : E s r z) : y = z := by
  rcases e.label.compare p f.label with rfl | ⟨a, w, rfl, lt⟩
  · rfl
  obtain ⟨_, _, rfl, hv⟩ := f.largeSource
  rcases e.fromK with rfl | l
  · exact False.elim (lt_asymm lt hv)
  · exact False.elim (lt_asymm (lt_trans lt hv) l.payload_lt)

theorem E.uniqueK (e : E s r (K a w)) (f : E s r (K b v)) : K a w = K b v := by
  cases e with
  | P _ _ =>
    rcases f.fromK with eq | l
    · exact eq.symm
    · obtain ⟨_, eq, _⟩ := l.atK
      cases eq
  | Q l c inner =>
    cases l with
    | H => exact f.label.atH.symm
    | M m =>
      obtain ⟨q, rfl, _⟩ := inner.label.atK
      have ha := qLeft m c inner
      cases f with
      | Q k d inner' =>
        obtain ⟨_, eq, _⟩ := inner'.label.atK
        have hw := T.N.inj (T.N.inj (T.I.inj eq).2)
        cases k with
        | H => exact m.noH.elim
        | M n => rw [ha, qLeft n d inner', hw]

theorem E.functional (e : E s r y) (f : E s r z) : y = z := by
  rcases shape y with ⟨py, _⟩ | ⟨_, _, rfl⟩
  · exact e.uniquePlain py f
  rcases shape z with ⟨pz, _⟩ | ⟨_, _, rfl⟩
  · exact (f.uniquePlain pz e).symm
  · exact e.uniqueK f

-- Realize the functional graph, joining the arguments everywhere else.
noncomputable def C (s t : T) : T := by
  classical
  exact if h : ∃ z r, t = N r ∧ E s r z then h.choose else I s t

theorem C_spec (s t : T) : C s t = I s t ∨ ∃ r, t = N r ∧ E s r (C s t) := by
  unfold C
  split
  · rename_i h
    exact .inr h.choose_spec
  · exact .inl rfl

theorem E.realize (e : E s r z) : C s (N r) = z := by
  unfold C
  split
  · rename_i h
    obtain ⟨_, eq, f⟩ := h.choose_spec
    cases eq
    exact f.functional e
  · rename_i h
    exact False.elim (h ⟨_, _, rfl, e⟩)

theorem C_row (x y : T) : S x (C x y) := by
  rcases C_spec x y with eq | ⟨_, _, e⟩
  · rw [eq]
    exact .ord
  · exact .exc e

theorem C_unary (s r : T) : C s (N r) = K s r ∨ E s r (C s (N r)) := by
  rcases C_spec s (N r) with eq | ⟨_, eq, e⟩
  · exact .inl eq
  · cases eq
    exact .inr e

-- The two implications in C x (C z (N x)) cannot both be exceptional.
theorem L.avoid (l : L x (N w)) (e : E x w d) : False := by
  have px := l.plain trivial
  have k := e.back px
  have h₁ := l.lt trivial
  have h₂ := k.lt px
  have h₃ := e.label.lt (k.plain px)
  simp only [sz] at h₁
  omega

theorem C_label (x z : T) :
    L (C x (C z (N x))) z ∧ left (C x (C z (N x))) = x := by
  rcases C_spec x (C z (N x)) with eq | ⟨w, eq, e⟩
  · rw [eq]
    refine ⟨?_, rfl⟩
    rcases C_unary z x with h | f
    · rw [h]
      exact .H
    · exact .M f
  · rcases C_unary z x with h | f
    · rw [h] at eq
      cases eq
    · rw [eq] at f
      exact False.elim (f.label.avoid e)

theorem law (x y z : T) : C (C (C x y) (N z)) (N (C x (C z (N x)))) = z := by
  apply E.realize
  obtain ⟨l, hx⟩ := C_label x z
  have c : S (left (C x (C z (N x)))) (C x y) := by
    rw [hx]
    exact C_row x y
  rcases C_unary (C x y) z with eq | e
  · rw [eq]
    exact .P l c
  · exact .Q l c e

theorem bad : ∃ a : T, N (N a) ≠ a := ⟨.leaf, by intro h; cases h⟩

end CN18

/-! ## Row 19 -/

namespace CN19

/- Countermodel for row 19. Negation adds a unary node. Implication joins
two trees, except when a finite derivation prescribes a different value. -/
inductive T where
  | leaf
  | N (a : T)
  | I (a b : T)

export T (N I)
abbrev K (y v : T) := I y (N v)
abbrev H (x y : T) := I x (K y x)

@[local simp] def sz : T → ℕ
  | .leaf => 1
  | N a => sz a + 1
  | I a b => sz a + sz b + 1

def left : T → T
  | I a _ => a
  | s => s

/- E s r y prescribes C s (N r) = y. S x v covers all possible C x z.
A and B have source H x y. M has source I x g with E y x g.
We include only ordinary labels K y v in M. The separation lemma below
will show that an exceptional label is never needed at such a source. -/
mutual
  inductive E : T → T → T → Prop where
    | A {x y v} : S x v → E (H x y) (K y v) y
    | B {x y v r} : S x v → E y v r → E (H x y) r y
    | M {x y g v} : E y x g → S x v → E (I x g) (K y v) y
  inductive S : T → T → Prop where
    | ord {x z} : S x (I x z)
    | exc {x r v} : E x r v → S x v
end

-- An inactive tree is never the source of an exception.
def Off (s : T) := ∀ ⦃r y⦄, E s r y → False
variable {s r y x g v t w a b p q j d z : T}

theorem S.ordinary (c : S x t) (o : Off x) : ∃ w, t = I x w := by
  cases c with
  | ord => exact ⟨_, rfl⟩
  | exc e => exact (o e).elim

theorem S.toK (c : S x (K g v)) : x = g ∨ ∃ d, E x d (K g v) := by
  cases c with
  | ord => exact .inl rfl
  | exc e => exact .inr ⟨_, e⟩

theorem offN (a : T) : Off (N a) := by intro r y e; cases e

theorem E.unary (e : E s r (N a)) : ∃ x v, s = H x (N a) ∧ r = K (N a) v := by
  cases e with
  | A => exact ⟨_, _, rfl, rfl⟩
  | B _ f | M f _ => exact (offN _ f).elim

theorem E.fromK (e : E (K y v) r g) : ∃ w x, y = K (N v) w ∧ g = H x (N v) := by
  cases e with
  | M f _ =>
    obtain ⟨x, w, hg, hy⟩ := f.unary
    exact ⟨w, x, hy, hg⟩

theorem offKN (a v : T) : Off (K (N a) v) := by
  intro r g e
  obtain ⟨_, _, eq, _⟩ := e.fromK
  cases eq

theorem E.offK (e : E s r y) (v : T) : Off (K s v) := by
  intro t g f
  obtain ⟨_, _, h, _⟩ := f.fromK
  subst s
  exact offKN _ _ e

theorem E.label (e : E s r y) : ∃ v, S (left s) v ∧ (r = K y v ∨ E y v r) := by
  cases e with
  | A c | M _ c => exact ⟨_, c, .inl rfl⟩
  | B c f => exact ⟨_, c, .inr f⟩

-- The sources H x y and I x g with E _ x g are disjoint.
theorem E.disjoint (e : E s x g) (y : T) : g ≠ K y x := by
  intro h
  subst g
  obtain ⟨v, _, eq | f⟩ := e.label
  · have := congrArg sz eq
    simp only [sz] at this
    omega
  · obtain ⟨_, _, _, eq⟩ := f.fromK
    have := congrArg sz eq
    simp only [sz] at this
    omega

theorem E.Hout (e : E (H x y) r g) : g = y := by
  cases e with
  | A | B => rfl
  | M f _ => exact (f.disjoint _ rfl).elim

-- Distinct outputs must come from M. They share a successor and their
-- labels have the respective outputs as left children.
theorem E.diverge (e : E s r x) (f : E s t y) (h : x ≠ y) :
    ∃ q j v w, E x q j ∧ E y q j ∧ r = K x v ∧ t = K y w := by
  cases e with
  | A | B => exact (h f.Hout.symm).elim
  | M a _ =>
    cases f with
    | A | B => exact (a.disjoint _ rfl).elim
    | M b _ => exact ⟨_, _, _, _, a, b, rfl, rfl⟩

theorem E.functional (e : E s r x) (f : E s r y) : x = y := by
  by_contra h
  obtain ⟨_, _, _, _, _, _, rfl, eq⟩ := e.diverge f h
  exact h (T.I.inj eq).1

-- An inactive output forces the H shape and hence is unique and smaller.
theorem E.terminal (e : E s r y) (o : Off y) :
    sz y < sz s ∧ ∀ {t g}, E s t g → g = y := by
  cases e with
  | A | B => exact ⟨by simp only [sz]; omega, fun f => f.Hout⟩
  | M f _ => exact (o f).elim

theorem E.terminal₂ (e : E s r x) (f : E x q y) (o : Off y) : sz y < sz s := by
  obtain ⟨l, single⟩ := f.terminal o
  cases e with
  | A | B => simp only [sz]; omega
  | M a _ => rw [single a]; simp

/- An H source has rank one above its output. An M source I x g has
rank two above g, since every output y at this source has E y x g.
The rank of an inactive tree can be arbitrary. -/
theorem left_le (s : T) : sz (left s) ≤ sz s := by
  cases s <;> simp [left]
  omega

open Classical in
noncomputable def ht : T → ℕ
  | .leaf | N _ => 0
  | I x b => if b = K (left b) x then ht (left b) + 1 else ht b + 2
termination_by s => sz s
decreasing_by
  all_goals have := left_le b; simp only [sz]; omega

theorem E.drop (e : E s r y) : ht s = ht y + 1 := by
  induction e using E.rec (motive_2 := fun _ _ _ => True) with
  | ord | exc => trivial
  | A | B => rw [ht]; simp [left, K]
  | M f _ ih _ =>
    rw [ht, if_neg (f.disjoint _)]
    omega

-- Only M can produce an output at least as large as its source.
theorem E.large (e : E s r y) (l : sz s ≤ sz y) : ∃ a b, s = I a b ∧ E y a b := by
  cases e with
  | A | B => simp only [sz] at l; omega
  | M f _ => exact ⟨_, _, rfl, f⟩

/- With inactive left child x, a label and its output cannot both be
smaller than x. Two exceptional labels followed by M would give another
such pair with a strictly smaller label. -/
theorem E.small (e : E (I x b) q z) (o : Off x) (lq : sz q < sz x) (lz : sz z < sz x) :
    False := by
  induction q using (measure sz).wf.induction generalizing b z with
  | h q ih =>
    obtain ⟨v, c, lab⟩ := e.label
    obtain ⟨w, rfl⟩ := c.ordinary o
    rcases lab with eq | f
    · subst q
      simp only [left, sz] at lq
      omega
    obtain ⟨_, _, eq | a⟩ := f.label
    · have h : x = q := (T.I.inj eq).1
      subst q
      exact (lt_irrefl _) lq
    obtain ⟨q', j, rfl, u⟩ := a.large (by simp only [left, sz]; omega)
    simp only [sz] at lq
    exact ih q' (by change sz q' < sz (I q' j); simp) u (by omega) (by omega)

-- The four combinations of label rules at a common output.
theorem noAA (c : S (K g v) (K g w)) : False := by
  rcases c.toK with eq | ⟨_, f⟩
  · have := congrArg sz eq
    simp only [sz] at this
    omega
  · obtain ⟨_, _, _, eq⟩ := f.fromK
    cases eq

theorem noBA (e : E g d x) (c : S x (K g w)) : False := by
  rcases c.toK with eq | ⟨_, f⟩
  · subst x
    have := e.drop
    omega
  · have := e.terminal₂ f (e.offK w)
    simp only [sz] at this
    omega

theorem noAB (f : E g d t) (c : S (K g v) t) : False := by
  obtain ⟨w, rfl⟩ := c.ordinary (f.offK v)
  obtain ⟨q, j, eq, e⟩ := f.large (by simp only [sz]; omega)
  have := congrArg sz eq
  simp only [sz] at this
  exact e.small (f.offK v) (by simp only [sz]; omega) (by simp only [sz]; omega)

theorem noBB (e : E g d x) (f : E g b t) (cd : S p d) (cb : S p b) (c : S x t) :
    False := by
  -- The two outputs have equal rank, so S x t must be ordinary.
  have lt : sz x < sz t := by
    cases c with
    | ord => simp
    | exc a =>
      have := e.drop
      have := f.drop
      have := a.drop
      omega
  obtain ⟨q, j, v, w, ex, et, rfl, rfl⟩ := e.diverge f (ne_of_apply_ne sz (ne_of_lt lt))
  -- The labels d and b are now inactive. If p = t and t outputs d,
  -- its shared successor j must equal d, forcing x to output K x v.
  have od := ex.offK v
  have ob := et.offK w
  rcases cd.toK with rfl | ⟨_, a⟩ <;> rcases cb.toK with eq | ⟨_, h⟩
  · subst t
    exact (lt_irrefl _) lt
  · have := (h.terminal ob).1
    simp only [sz] at this
    omega
  · subst p
    have he := (a.terminal od).2 et
    subst j
    have := (ex.terminal od).1
    simp only [sz] at this
    omega
  · have he := (T.I.inj ((a.terminal od).2 h)).1
    subst t
    exact (lt_irrefl _) lt

-- No two labels at one source can be linked by S.
theorem separate (e : E s x g) (f : E s t y) (c : S x t) : False := by
  by_cases h : g = y
  · subst y
    obtain ⟨v, cv, rfl | a⟩ := e.label <;> obtain ⟨w, cw, rfl | b⟩ := f.label
    · exact noAA c
    · exact noAB b c
    · exact noBA a c
    · exact noBB a b cv cw c
  obtain ⟨_, _, _, _, a, b, rfl, rfl⟩ := e.diverge f h
  obtain ⟨_, eq⟩ := c.ordinary (a.offK _)
  have hy := (T.I.inj eq).1
  subst y
  exact a.offK _ b

-- Realize the functional graph, using the binary constructor by default.
open Classical in
noncomputable def C (s t : T) : T :=
  if h : ∃ y r, t = N r ∧ E s r y then h.choose else I s t

theorem C_spec (s t : T) : C s t = I s t ∨ ∃ r, t = N r ∧ E s r (C s t) := by
  unfold C
  split
  · rename_i h
    exact .inr h.choose_spec
  · exact .inl rfl

theorem E.realize (e : E s r y) : C s (N r) = y := by
  unfold C
  split
  · rename_i h
    obtain ⟨q, eq, a⟩ := h.choose_spec
    cases eq
    exact a.functional e
  · rename_i h
    exact (h ⟨_, _, rfl, e⟩).elim

theorem C_row (x z : T) : S x (C x z) := by
  rcases C_spec x z with h | ⟨_, rfl, e⟩
  · rw [h]
    exact .ord
  · exact .exc e

theorem C_neg (y x : T) : C y (N x) = K y x ∨ E y x (C y (N x)) := by
  rcases C_spec y (N x) with h | ⟨_, eq, e⟩
  · exact .inl h
  · cases eq
    exact .inr e

-- If the inner value is unary, its label x must itself be inactive.
theorem C_join (x y : T) : C x (C y (N x)) = I x (C y (N x)) := by
  rcases C_spec x (C y (N x)) with h | ⟨_, eq, a⟩
  · exact h
  rcases C_neg y x with h | e
  · rw [h] at eq
    cases eq
  · rw [eq] at e
    obtain ⟨_, _, _, hx⟩ := e.unary
    rw [hx] at a
    exact (offKN _ _ a).elim

theorem law (x y z : T) : C (C x (C y (N x))) (N (C y (N (C x z)))) = y := by
  apply E.realize
  rw [C_join]
  have c := C_row x z
  rcases C_neg y x with h | e
  · rw [h]
    rcases C_neg y (C x z) with a | f
    · rw [a]
      exact .A c
    · exact .B c f
  · rcases C_neg y (C x z) with a | f
    · rw [a]
      exact .M e c
    · exact (separate e f c).elim

theorem bad : ∃ a : T, N (N a) ≠ a := ⟨.leaf, by intro h; cases h⟩

end CN19

/-!
## Row 17

Write x * y for C(x,Ny). The ordinary value of x * y is K(x,y).
A judgment E(x,y,z) prescribes z as an exceptional value at these operands.
We construct the exceptional graph along with an auxiliary relation R.
We want R(p * q,q) and, whenever R(x,y), the identity
    C(C(x,c),y) * (c * y) = c.
A judgment H(s,y,c) records a possible value s of C(C(x,c),y) here.

When c * y is ordinary the outer operation must return c at the label
K(c,y). This is rule E.a. When c * y is exceptional, rule E.p handles the
ordinary value of C(C(x,c),y). Two overlaps remain. The theorem second
rules out one overlap. The theorem first identifies the label in the other
overlap, which is handled by E.w.

The additional conditions in R let us reason backwards from a pair.
The proofs of guarded, transfer, double and ordinaryClean show that the
required pairs can in fact be constructed. To prove that E is functional
we descend through successively smaller labels at a fixed source. The
carrier consists of trees whose subtrees contain no exceptional input
at the root. This condition is used only where the intermediate values
are actual outputs of the algebra. See step and law for the final proof.
-/

/-! ### The exceptional graph and its projections -/

namespace CN17
open CNTree CNTree.T

abbrev B (p a c : T) := I (I p a) c
abbrev D (z : T) := K (N z) z

/- The six kinds of evidence are defined together. The extra premises on
the constructors are invariants. The proof below establishes closure under
the required operations without assuming that the implications are free. -/
mutual
inductive R : T → T → Prop where
  | km {x y : T} : R (K x y) y
  | kp {x y : T} : R x (K x y)
  | nn {x : T} : R x (N x)
  | zero {x y c : T} : R x y → R (B x c y) c
  | one {x y b u : T} : R x y → E x b u → R (I u y) (N b)
  | turn {z v c : T} : Alias z v → R v c → sz (N z) < sz c → R (N z) c
  | lift {z v p w b : T} : Alias z v → R p w → E (N z) w b →
      R (K v (B p (N z) w)) (N b)
  | guard {a u j : T} : R u a → G a u j → (un a → sz a < sz (N (K u j))) →
      R a (N (K u j))

inductive E : T → T → T → Prop where
  | a {s y c : T} : H s y c → R s c → E s (K c y) c
  | p {x y c r : T} : R x y → E c y r → E (B x c y) r c
  | w {u y z : T} : E u (N y) z → E (N z) y (D z) → E (I u y) (D z) (N z)

inductive H : T → T → T → Prop where
  | h0 {x y c : T} : R x y → H (B x c y) y c
  | h1 {x y z u : T} : R x y → E x z u → H (I u y) y (N z)
  | h2 {x d c s : T} : R x (N d) → E (I x c) d s → H s (N d) c
  | h3 {x d z u s : T} : R x (N d) → E x z u → E u d s → H s (N d) (N z)

inductive Alias : T → T → Prop where
  | mk {z p k : T} : E (B p (D z) (K z k)) z (D z) → Alias z (B p (D z) (K z k))

inductive Spur : T → T → Prop where
  | neg {l : T} : Spur l (N l)
  | other {l v : T} : Alias l v → Spur l v

inductive G : T → T → T → Prop where
  | plain {a u j x d : T} : E x (K u j) u → R x (N d) → E u d a → G a u j
  | diagonal {a u j x : T} : E x (K u j) u → R x (N (K a (N (K u j)))) → G a u j
  | extra {a v l j x t : T} : Spur l v →
      E x t (K v l) → sz t ≤ sz (K (K v l) j) → R x (N (K a (N (K (K v l) j)))) →
      G a (K v l) j
end

variable {s t c x y z p q a b u v d w g r k l j : T}

theorem us (h : R (N z) c) : sz (N z) < sz c := by
  cases h with
  | kp | nn => simp only [sz]; omega
  | turn _ _ this => exact this
  | guard _ _ this => exact this trivial

theorem E.left (h : E s t c) : R s c := by
  cases h with
  | a _ h => exact h
  | p h _ => exact .zero h
  | @w u y z h _ =>
    exact .one (x := B (K leaf (N y)) u (N y)) .km (.p .km h)

theorem E.right (h : E s t c) : R c t := by
  cases h with
  | a | w => exact .kp
  | p _ h => exact h.left

theorem E.split (h : E s t c) :
    (∃ p w, s = B p c w ∧ R p w ∧ E c w t) ∨ ∃ j, t = K c j := by
  cases h with
  | p h e => exact .inl ⟨_,_,rfl,h,e⟩
  | a | w => exact .inr ⟨_,rfl⟩

theorem E.size (h : E s t c) : sz c < sz s ∨ sz c < sz t := by
  cases h <;> simp only [sz] <;> omega

theorem E.shape (h : E s t c) :
    (∃ p w, s = B p c w ∧ R p w ∧ E c w t ∧ sz t < sz s) ∨ ∃ j, t = K c j := by
  rcases h.split with ⟨p,w,rfl,h,e⟩ | e
  · refine .inl ⟨_,_,rfl,h,e,?_⟩
    have := e.size
    simp only [sz]; omega
  · exact .inr e

theorem E.label (h : E s t c) (lt : sz s ≤ sz t) : ∃ j, t = K c j := by
  rcases h.shape with ⟨_,_,_,_,_,e⟩ | e
  · omega
  · exact e

theorem E.big (h : E s t c) (lt : sz t ≤ sz c) :
    ∃ p w, s = B p c w ∧ R p w ∧ E c w t := by
  rcases h.split with e | ⟨_,rfl⟩
  · exact e
  · simp only [sz] at lt; omega

theorem E.neg (h : E s (N t) c) :
    ∃ p w, s = B p c w ∧ R p w ∧ E c w (N t) := by
  rcases h.split with e | ⟨_,e⟩
  · exact e
  · cases e

theorem E.neg_lt (h : E s (N t) c) : sz (N t) < sz s := by
  rcases h.shape with ⟨_,_,_,_,_,lt⟩ | ⟨_,e⟩
  · exact lt
  · cases e

theorem E.atUnary (e : E (N z) y r) :
    ∃ h, y = K r (N h) ∧ R (N z) r ∧ R (N z) h := by
  have hr := e.left
  cases e with
  | a h _ =>
    cases h with
    | h2 _ f | h3 _ _ f => exact ⟨_,rfl,hr,f.right⟩

theorem E.unary (e : E (N z) y r) :
    ∃ h, y = K r (N h) ∧ sz (N z) < sz r ∧ sz (N z) < sz h := by
  obtain ⟨h,rfl,h₁,h₂⟩ := e.atUnary
  exact ⟨h,rfl,us h₁,us h₂⟩

theorem E.unary_lt (e : E (N z) y r) : sz (N z) < sz y := by
  obtain ⟨_,rfl,h,_⟩ := e.unary
  simp only [sz] at *; omega

theorem Alias.e (h : Alias z v) : E v z (D z) := by
  cases h; assumption

theorem Alias.size (h : Alias z v) : sz (N z) < sz v := by
  cases h; simp only [sz]; omega

theorem Alias.pos (h : Alias z v) : ¬ un v := by
  cases h; exact id

theorem Alias.notK (h : Alias z v) : ¬ isK v := by
  cases h; exact id

theorem Alias.inj (h : Alias z v) (f : Alias y v) : z = y := by
  cases h; cases f; rfl

theorem pairs (h : R s t) (pt : ¬ un t) :
    (∃ p, s = K p t) ∨ (∃ p w, s = B p t w ∧ R p w) ∨
    (∃ q, t = K s q) ∨ ∃ z v q, s = N z ∧ t = K v q ∧ Alias z v := by
  cases h with
  | km => exact .inl ⟨_,rfl⟩
  | kp => exact .inr (.inr (.inl ⟨_,rfl⟩))
  | zero h => exact .inr (.inl ⟨_,_,rfl,h⟩)
  | nn | one | lift | guard => exact (pt trivial).elim
  | turn a h _ =>
    cases a with
    | mk e =>
      cases h with
      | kp => exact .inr (.inr (.inr ⟨_,_,_,rfl,rfl,.mk e⟩))
      | zero => exact .inr (.inr (.inl ⟨_,rfl⟩))
      | nn | one | guard => exact (pt trivial).elim

theorem unaryPairs (h : R (N z) t) (pt : ¬ un t) :
    ∃ v j, t = K v j ∧ (v = N z ∨ Alias z v) := by
  rcases pairs h pt with ⟨_,e⟩ | ⟨_,_,e,_⟩ | ⟨j,rfl⟩ | ⟨_,_,_,e,rfl,a⟩
  · cases e
  · cases e
  · exact ⟨_,_,rfl,.inl rfl⟩
  · cases e; exact ⟨_,_,rfl,.inr a⟩

theorem irreflexive (h : R s s) : False := by
  by_cases p : un s
  · cases s with
    | N _ => have := us h; omega
    | leaf | I => exact p
  rcases pairs h p with ⟨_,e⟩ | ⟨_,_,e,_⟩ | ⟨_,e⟩ | ⟨_,_,_,e,_,_⟩
  · have := congrArg sz e; simp only [sz] at this; omega
  · have := congrArg sz e; simp only [sz] at this; omega
  · have := congrArg sz e; simp only [sz] at this; omega
  · rw [e] at p; exact p trivial

end CN17

/-! ### Descent through smaller labels -/

namespace CN17
open CNTree CNTree.T

variable {s t c x y z p q a b u v d w g r k l j : T}

theorem notInto (h : R x y) (p : ¬ un y) (n : ¬ isK y) (lt : sz x ≤ sz y) : False := by
  rcases pairs h p with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,rfl⟩ | ⟨_,_,_,_,rfl,_⟩
  · simp only [sz] at lt; omega
  · simp only [sz] at lt; omega
  · exact n trivial
  · exact n trivial

theorem deepEnd (h : R (B l g (K z k)) (N d)) (hd : sz d < sz g)
    (hg : bin g) (hz : ∀ p w, z ≠ B p (I l g) w) :
    E d g (N (K z k)) := by
  cases h with
  | nn => simp only [sz] at hd; omega
  | zero => exact False.elim hg
  | guard h _ _ => exact False.elim (notInto h id id (by simp only [sz] at *; omega))
  | one hc he =>
    obtain ⟨p,w,rfl,_,e⟩ := he.big (by simp only [sz]; omega)
    have eq : w = N (K z k) := by
      cases hc with
      | km => rfl
      | kp => exact (hz _ _ rfl).elim
      | zero => exact False.elim hg
    subst w
    obtain ⟨_,_,eq,_,e'⟩ := e.neg
    cases eq
    exact e'

theorem deepLabel (h : R (B l g (K z k)) (N d)) (hd : sz d < sz g)
    (hg : bin g) (hz : ∀ p w, z ≠ B p (I l g) w) : ∃ j, g = K (N (K z k)) j :=
  (deepEnd h hd hg hz).label (by omega)

theorem depth (h : R (B l g (K z k)) (N d)) (hd : sz d < sz g)
    (hz : sz z < sz g) (hg : bin g) (guard : ∀ x y, g = I x y → bin x ∨ bin y) : False := by
  have hh : ∀ p w, z ≠ B p (I l g) w := by
    rintro _ _ rfl
    simp only [sz] at hz; omega
  obtain ⟨_,rfl⟩ := deepLabel h hd hg hh
  rcases guard _ _ rfl with g | g <;> exact g

theorem depthI (h : R (B l (I x y) (K z k)) (N d)) (hd : sz d < sz (I x y))
    (hz : sz z < sz (I x y)) (hb : bin x ∨ bin y) : False := by
  apply depth h hd hz trivial
  rintro _ _ eq; cases eq; exact hb

theorem depthAny (h : R (B l g (K z k)) t) (hd : sz t < sz g)
    (hz : sz z < sz g) (hg : bin g) (guard : ∀ x y, g = I x y → bin x ∨ bin y) : False := by
  by_cases p : un t
  · cases t with
    | N _ => exact depth h (by simp only [sz] at hd; omega) hz hg guard
    | leaf | I => exact p
  rcases pairs h p with ⟨_,e⟩ | ⟨_,_,e,_⟩ | ⟨_,rfl⟩ | ⟨_,_,_,e,_,_⟩
  · cases e
  · cases e; omega
  · simp only [sz] at hd; omega
  · cases e

theorem depthEither (h : R (B l (I x y) (K z k)) t)
    (hd : sz t < sz (I x y)) (hz : sz z < sz (I x y)) (hb : bin x ∨ bin y) : False := by
  apply depthAny h hd hz trivial
  rintro _ _ eq; cases eq; exact hb

theorem noH3 (rr : R x (N d)) (f : E x z g) (e : E g d s)
    (hd : sz d ≤ sz s) (hz : sz z < sz s) : False := by
  obtain ⟨a,w,rfl,_,_⟩ := e.big hd
  obtain ⟨p,v,rfl,_,q⟩ := f.big (by simp only [sz]; omega)
  rcases q.split with ⟨_,_,eq,_,_⟩ | ⟨_,rfl⟩
  · cases eq; omega
  · exact depthI rr (by simp only [sz]; omega) (by simp only [sz]; omega) (.inl trivial)

inductive Fall : T → T → T → T → Prop where
  | stop {t c : T} : Fall t c t c
  | up {t c u d : T} : Fall t c u d → Fall t c (K u (N d)) u

inductive Last : T → T → T → Prop where
  | p {x y c r : T} : R x y → E c y r → Last (B x c y) r c
  | w {u y z : T} : E u (N y) z → E (N z) y (D z) → Last (I u y) (D z) (N z)
  | h0 {x y c : T} : R x y → Last (B x c y) (K c y) c
  | h1 {x y z u : T} : R x y → E x z u → Last (I u y) (K (N z) y) (N z)

theorem Last.e (h : Last s t c) : E s t c := by
  cases h with
  | p h e => exact .p h e
  | w h e => exact .w h e
  | h0 h => exact .a (.h0 h) (.zero h)
  | h1 h e => exact .a (.h1 h e) (.one h e)

theorem Fall.sizes (h : Fall t c r a) :
    (t = r ∧ c = a) ∨ (sz t < sz r ∧ sz c < sz r) := by
  induction h with
  | stop => exact .inl ⟨rfl,rfl⟩
  | up _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩ | _ <;> simp only [sz] <;> omega

theorem Fall.le (h : Fall t c r a) : sz t ≤ sz r := by
  rcases h.sizes with ⟨rfl,_⟩ | h <;> omega

theorem Fall.out (h : Fall t c r a) : sz c ≤ sz a ∨ sz c < sz r := by
  rcases h.sizes with ⟨_,rfl⟩ | h <;> omega

theorem descent {s r a : T} (h : E s r a) (lt : sz r ≤ sz s) :
    ∃ t c, Fall t c r a ∧ Last s t c := by
  cases h with
  | p h e => exact ⟨_,_,.stop,.p h e⟩
  | w h e => exact ⟨_,_,.stop,.w h e⟩
  | a f _ =>
    cases f with
    | h0 h => exact ⟨_,_,.stop,.h0 h⟩
    | h1 h e => exact ⟨_,_,.stop,.h1 h e⟩
    | h2 _ e =>
      obtain ⟨_,_,eq,_,q⟩ := e.big (by simp only [sz] at lt; omega)
      cases eq
      obtain ⟨t,c,fall,last⟩ := descent q (by simp only [sz] at lt; omega)
      exact ⟨t,c,.up fall,last⟩
    | h3 r e f =>
      exact (noH3 r e f (by simp only [sz] at lt; omega) (by simp only [sz] at lt; omega)).elim
termination_by sz r
decreasing_by subst_vars; simp only [sz] at *; omega

theorem bound2 (e : E (I (N z) y) t c) : sz (N z) < sz t := by
  apply Nat.lt_of_not_ge
  intro lt
  obtain ⟨r,a,f,h⟩ := descent e (by simp only [sz] at *; omega)
  have fl := f.le
  cases h with
  | w e _ => cases e
  | h1 _ q =>
    have := us q.right
    simp only [sz] at *; omega

theorem bound3 (h : Alias z (B p (D z) (K z k))) : sz z < sz k := by
  obtain ⟨_,_,eq,_,q⟩ := h.e.big (by simp only [sz]; omega)
  cases eq
  apply Nat.lt_of_not_ge
  intro lt
  obtain ⟨r,a,f,u⟩ := descent q (by simp only [sz]; omega)
  have fl := f.out
  cases u with
  | w e _ => cases e
  | h1 _ e =>
    have us' := us e.right
    cases f with
    | stop => simp only [sz] at *; omega
    | up f' =>
      have hu := f'.le
      simp only [sz] at *; omega

end CN17

/-! ### Exclusion at a middle subtree -/

namespace CN17
open CNTree CNTree.T

variable {e s t c x y z p q a b u v d w g r k l j : T}

theorem repK (h : R x (K v j)) (lt : sz x < sz (K v j)) :
    v = x ∨ ∃ b, x = N b ∧ Alias b v := by
  rcases pairs h id with ⟨_,e⟩ | ⟨_,_,e,_⟩ | ⟨_,e⟩ | ⟨_,_,_,hx,e,a⟩
  · rw [e] at lt; simp only [sz] at lt; omega
  · rw [e] at lt; simp only [sz] at lt; omega
  · cases e; exact .inl rfl
  · cases e; exact .inr ⟨_,hx,a⟩

theorem notSmallAlias (h : R x (K (I l (I p (I a b))) j))
    (lt : sz x < sz (I l (I p (I a b)))) : False := by
  rcases repK h (by simp only [sz] at *; omega) with rfl | ⟨_,_,al⟩
  · omega
  · cases al

theorem noDiag (e : E z (D z) (N z)) : False := by
  cases e with
  | w _ f =>
    have := f.unary_lt
    simp only [sz] at *; omega
  | a f _ =>
    cases f with
    | h2 _ q | h3 _ _ q =>
      have := us q.right; simp only [sz] at this; omega

namespace Corner
theorem headFall (h : Fall (K z c) z a e) :
    (a = K z c ∧ e = z) ∨ (∃ u v, a = K u v ∧ isK u ∧ sz z < sz u) := by
  cases h with
  | stop => exact .inl ⟨rfl,rfl⟩
  | up f =>
    have fl := f.le
    right
    refine ⟨_,_,rfl,?_,by simp only [sz] at fl; omega⟩
    cases f <;> trivial

theorem largeK (h : Fall (K (N z) c) (N z) a e)
    (ha : a = K w j) (r : R z w) : a = K (N z) c := by
  cases h with
  | stop => rfl
  | up f =>
    cases ha
    rcases headFall f with ⟨eq,_⟩ | ⟨u,v,eq,pos,lt⟩
    · rw [eq] at r
      rcases repK r (by simp only [sz]; omega) with eq | ⟨_,_,al⟩
      · have := congrArg sz eq; simp only [sz] at this; omega
      · cases al
    · rw [eq] at r
      rcases repK r (by simp only [sz] at *; omega) with rfl | ⟨_,_,al⟩
      · simp only [sz] at *; omega
      · exact (al.notK pos).elim

theorem smallBack (r : R (B l (I p (K (N z) c)) (N z)) c) : c = z := by
  cases r with
  | km => rfl
  | guard h _ _ => exact (notSmallAlias h (by simp only [sz]; omega)).elim
  | lift al _ _ => cases al
  | one h e =>
    obtain ⟨_,_,rfl,_,f⟩ := e.big (by simp only [sz]; omega)
    rcases f.split with ⟨_,_,eq,_,g⟩ | ⟨_,rfl⟩
    · cases eq
      obtain ⟨_,eq⟩ := g.label (by simp only [sz]; omega)
      cases eq
    · exact (depthI h (by simp only [sz]; omega) (by simp only [sz]; omega) (.inr trivial)).elim

end Corner
theorem noLR (e : E (B p a c) a r) : False := by
  obtain ⟨t,b,f,h⟩ := descent e (by simp only [sz]; omega)
  have fl := f.le
  cases h with
  | p _ g =>
    rcases f.sizes with ⟨eq,_⟩ | hs
    · rw [eq] at g
      exact irreflexive g.left
    · omega
  | h0 => simp only [sz] at fl; omega
  | w g u =>
    have := u.unary_lt
    obtain ⟨_,_,eq,_,v⟩ := g.neg
    cases eq
    obtain ⟨_,eq⟩ := v.label (by simp only [sz] at *; omega)
    rcases Corner.headFall f with ⟨h,_⟩ | ⟨_,_,h,k,_⟩
    · rw [h] at eq; cases eq; simp only [sz] at *; omega
    · rw [h] at eq; cases eq; exact k
  | h1 h g =>
    obtain ⟨_,_,rfl,_,e⟩ := g.big (by simp only [sz] at *; omega)
    rcases e.split with ⟨_,_,eq,_,u⟩ | ⟨_,rfl⟩
    · cases eq
      obtain ⟨_,eq⟩ := u.label (by simp only [sz] at *; omega)
      have big := Corner.largeK f eq u.left
      rw [big] at eq u h
      cases eq
      have eq' := Corner.smallBack h
      subst c
      exact noDiag u
    · have ha : bin a := by cases f <;> trivial
      exact depthEither h (by simp only [sz] at *; omega) (by simp only [sz] at *; omega) (.inr ha)

end CN17

/-! ### Functionality and the second overlap -/

namespace CN17
open CNTree CNTree.T

namespace Unique17

variable {x y z c r a v w d t : T}

/- A W terminal at the source of a P step forces c = K (N y) k.
The label y would then be too small for E c y r. -/
theorem noW (e : E c y r) (f : E (I x c) (N y) z) (h : E (N z) y (D z)) :
    False := by
  obtain ⟨_,_,eq,_,q⟩ := f.neg
  cases eq
  have lt := h.unary_lt
  have size := q.size
  obtain ⟨_,rfl⟩ := q.label (by simp only [sz] at lt size; omega)
  have := bound2 e
  simp only [sz] at this
  omega

/- Count the steps back from H1. At zero steps r lacks a binary left
child. At one step P would force N y = y. At two or more steps P would
give y a unary label larger than y. -/
theorem fallLabel (fall : Fall (K (N z) y) (N z) r a) (e : E r w y) :
    ∃ k, w = K y k := by
  rcases e.split with ⟨_,_,eq,_,q⟩ | label
  · cases fall with
    | stop => cases eq
    | up g =>
      cases g with
      | stop =>
        have h := congrArg sz (I.inj (I.inj eq).1).2
        simp only [sz] at h
        omega
      | up h =>
        have le := h.le
        cases eq
        have lt := q.neg_lt
        simp only [sz] at le lt
        omega
  · exact label

/- The terminal label makes y and z smaller than r. Two P inversions
put them below I x c, and fallLabel makes the right child of c binary.
This excludes a further P inversion and puts h in the scope of depthEither. -/
theorem noH1 (e : E c y r) (fall : Fall (K (N z) y) (N z) r a)
    (h : R v y) (q : E v z (I x c)) : False := by
  have le := fall.le
  simp only [sz] at le
  obtain ⟨_,_,rfl,_,g⟩ := e.big (by omega)
  obtain ⟨_,rfl⟩ := fallLabel fall g
  obtain ⟨_,_,rfl,_,u⟩ := q.big (by simp only [sz]; omega)
  rcases u.split with ⟨_,_,eq,_,b⟩ | ⟨_,rfl⟩
  · cases eq
    obtain ⟨_,eq⟩ := b.label (by simp only [sz]; omega)
    cases eq
  · exact depthEither h (by simp only [sz]; omega) (by simp only [sz]; omega) (.inr trivial)

/- Only a P terminal can compete with P. Uniqueness on c then forces
the same label at that terminal, so no descent steps were taken. -/
theorem agreeP (e : E c y r) (f : E (B x c y) r a)
    (ih : ∀ {t : T}, E c y t → r = t) : c = a := by
  have small := e.size
  obtain ⟨t,b,fall,last⟩ := descent f (by simp only [sz]; omega)
  cases last with
  | p _ g =>
    rcases fall.sizes with ⟨_,eq⟩ | ⟨lt,_⟩
    · exact eq
    · have := congrArg sz (ih g)
      omega
  | w g h => exact (noW e g h).elim
  | h0 _ =>
    have le := fall.le
    simp only [sz] at le
    omega
  | h1 h g => exact (noH1 e fall h g).elim

/- No tree as small as d can reach c when c carries the unary label N d. -/
theorem noSmall (e : E c (N d) r) (h : R t c) (lt : sz t ≤ sz d) : False := by
  have le := e.neg_lt
  obtain ⟨_,_,rfl,_,q⟩ := e.neg
  rcases pairs h id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,_,eq,b⟩
  · simp only [sz] at le lt; omega
  · simp only [sz] at le lt; omega
  · cases eq
    obtain ⟨_,_,rfl,_,_⟩ := q.neg
    simp only [sz] at lt
    omega
  · -- An alias would force E with both a unary source and a unary label.
    cases eq
    cases b
    obtain ⟨_,_,eq,_,g⟩ := q.neg
    cases eq
    cases g

end Unique17

theorem functional : FunR E := by
  intro s
  induction s using (measure sz).wf.induction with
  | h s ih =>
    intro r c a e f
    rcases e.split with ⟨x,y,rfl,_,g⟩ | ⟨_,eq⟩
    · apply Unique17.agreeP g f
      exact fun h => ih c (show sz c < sz (B x c y) by simp only [sz]; omega) g h
    rcases f.split with ⟨x,y,rfl,_,g⟩ | ⟨_,eq'⟩
    · symm
      apply Unique17.agreeP g e
      exact fun h => ih a (show sz a < sz (B x a y) by simp only [sz]; omega) g h
    · exact (I.inj (eq.symm.trans eq')).1

theorem second {x d c s r : T} (hr : R x (N d)) (h : E (I x c) d s)
    (f : E c (N d) r) : False := by
  -- The two E judgments already contradict each other.
  let _ := hr
  have lt := f.neg_lt
  obtain ⟨t,b,fall,last⟩ := descent h (by simp only [sz] at lt ⊢; omega)
  have le := fall.le
  cases last with
  | p _ q => exact Unique17.noSmall f q.right le
  | w _ g =>
    obtain ⟨_,rfl,_,_⟩ := g.unary
    obtain ⟨_,_,eq,_,q⟩ := f.neg
    cases eq
    cases q
  | h0 _ | h1 _ _ => simp only [sz] at lt le; omega

end CN17

/-! ### Size estimates for unary sources -/

namespace CN17
open CNTree CNTree.T

namespace GuardSize

variable {s c x y z p q a u v d w g r k l j : T}

theorem noAliasLabel (eq : D z = K (N (K z k)) j) : False := by
  have h := congrArg sz (N.inj (I.inj eq).1)
  simp only [sz] at h
  omega

theorem aliasSize (h : R (B p (D z) (K z k)) c) : sz (N z) < sz c := by
  by_cases n : un c
  · cases c with
    | leaf | I => exact False.elim n
    | N d =>
      apply Nat.lt_of_not_ge
      intro lt
      obtain ⟨_,eq⟩ := deepLabel h (by simp only [sz] at *; omega) trivial
        (by intro _ _ eq; have hsz := congrArg sz eq; simp only [sz] at hsz; omega)
      exact noAliasLabel eq
  rcases pairs h n with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,_,eq,_,_⟩
  · cases eq
  · cases eq; simp only [sz]; omega
  · simp only [sz]; omega
  · cases eq

/-- An alias cannot target a negated K whose left child is unary. -/
theorem noAliasTarget (h : R (B p (D z) (K z k)) (N (K (N a) g))) : False := by
  cases h with
  | guard r _ _ =>
    obtain ⟨_,_,eq,_⟩ := unaryPairs r id
    cases eq
  | one r e =>
    rcases e.split with ⟨l,t,rfl,_,f⟩ | ⟨_,eq⟩
    · have et : t = N (K z k) := by
        rcases pairs r id with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,eq,_,_⟩
        · cases eq; rfl
        · cases eq
        · have he := congrArg sz (I.inj eq).1
          simp only [sz] at he; omega
        · cases eq
      subst t
      obtain ⟨_,_,eq,_,f'⟩ := f.neg
      cases eq
      rcases f'.split with ⟨_,_,eq,_,_⟩ | ⟨_,eq⟩
      · cases eq
      · exact noAliasLabel eq
    · cases eq

/-- The extra depth case where the middle tree is K v (K (N a) g). -/
theorem depthK (h : R (B l (K v (K (N a) g)) (K z k)) y)
    (hy : sz y < sz (N a)) (hz : sz z < sz (N a)) : False := by
  by_cases n : un y
  · cases y with
    | leaf | I => exact n
    | N c =>
      have e := deepEnd h (by simp only [sz] at *; omega) trivial
        (by rintro _ _ rfl; simp only [sz] at *; omega)
      cases e with
      | p _ f =>
        have hf := f.size
        simp only [sz] at hy hf; omega
      | a he _ =>
        cases he with
        | h0 | h1 => simp only [sz] at hy; omega
      | w _ _ => omega
  rcases pairs h n with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,_,eq,_,_⟩
  · cases eq
  · cases eq; simp only [sz] at hy; omega
  · simp only [sz] at hy; omega
  · cases eq

variable {n : Nat}

theorem smallLast (e : E x s r) (hs : sz s ≤ n) (hr : sz r ≤ n) (hx : n ≤ sz x) :
    ∃ t c, Last x t c ∧ sz t ≤ n ∧ sz c ≤ n := by
  obtain ⟨t,c,f,h⟩ := descent e (by omega)
  have ht := f.le
  have hc := f.out
  exact ⟨t,c,h,by omega,by omega⟩

theorem unaryRight (e : E (I p (N y)) s r) (hs : sz s ≤ n) (hr : sz r ≤ n)
    (hy : n ≤ sz (N y)) : False := by
  obtain ⟨t,c,h,ht,hc⟩ := smallLast e hs hr (by simp only [sz] at *; omega)
  cases h with
  | p _ f => have := f.neg_lt; omega
  | w _ f => obtain ⟨_,eq,_⟩ := f.unary; cases eq
  | h0 | h1 => simp only [sz] at hy ht; omega

/-- At a large binary left child, exclude W and H1. The P and H0
terminals expose the right child of that binary tree as a small output. -/
theorem smallBinary (e : E (I (I v w) y) s r) (hs : sz s ≤ n) (hr : sz r ≤ n)
    (hp : n < sz (I v w))
    (label : ∀ {z j}, sz z < n → E (I v w) j z → ∃ k, j = K z k)
    (deep : ∀ {l z k}, sz z < n → sz y < n → R (B l (I v w) (K z k)) y → False) :
    sz w ≤ n ∧ (sz y < n ∨ ∃ t, E w y t ∧ sz t ≤ n) := by
  obtain ⟨t,c,h,ht,hc⟩ := smallLast e hs hr (by simp only [sz] at *; omega)
  cases h with
  | p _ f => exact ⟨hc, .inr ⟨_,f,ht⟩⟩
  | h0 _ => exact ⟨hc, .inl (by simp only [sz] at ht; omega)⟩
  | w f _ =>
    obtain ⟨_,eq⟩ := label (by simp only [sz] at hc; omega) f
    cases eq
  | h1 h f =>
    obtain ⟨l,j,rfl,_,q⟩ := f.big (by simp only [sz] at ht; omega)
    obtain ⟨k,rfl⟩ := label (by simp only [sz] at ht; omega) q
    exact False.elim (deep (by simp only [sz] at ht; omega)
      (by simp only [sz] at ht; omega) h)

theorem smallB (e : E (I (B v d w) y) s r) (hs : sz s ≤ n) (hr : sz r ≤ n)
    (hd : n ≤ sz d) : sz w ≤ n ∧ (sz y < n ∨ ∃ t, E w y t ∧ sz t ≤ n) := by
  apply smallBinary e hs hr (by simp only [sz]; omega)
  · intro z j hz f
    rcases f.split with ⟨_,_,eq,_,_⟩ | t
    · cases eq; omega
    · exact t
  · intro l z k hz hy h
    exact depthEither h (by simp only [sz]; omega) (by simp only [sz]; omega) (.inl trivial)

theorem noSmallK (e : E (I (K v (K (N a) g)) y) s r)
    (hs : sz s ≤ sz (N a)) (hr : sz r ≤ sz (N a)) : False := by
  have label : ∀ {z j}, sz z < sz (N a) → E (K v (K (N a) g)) j z → ∃ k, j = K z k := by
    intro z j hz f
    rcases f.split with ⟨_,_,eq,_,f'⟩ | t
    · cases eq
      have := f'.neg_lt
      simp only [sz] at *; omega
    · exact t
  have hw := (smallBinary e hs hr (by simp only [sz]; omega) label
    (fun hz hy h => depthK h hy hz)).1
  simp only [sz] at hw; omega

/-- The remaining P and H0 terminals in the R.one case. -/
theorem noSmallB (h : R q y) (f : E q (K (N a) g) (B v (K (N a) g) w))
    (e : E (I (B v (K (N a) g) w) y) s r)
    (hs : sz s ≤ sz (N a)) (hr : sz r ≤ sz (N a)) : False := by
  obtain ⟨hw,hy⟩ := smallB e hs hr (by simp only [sz]; omega)
  obtain ⟨l,t,rfl,_,q'⟩ := f.big (by simp only [sz]; omega)
  rcases q'.split with ⟨_,_,eq,_,f'⟩ | ⟨k,rfl⟩
  · cases eq
    have := bound2 f'
    omega
  by_cases small : sz y ≤ sz (N a)
  · exact depthEither h (by simp only [sz] at *; omega) (by simp only [sz]; omega) (.inl trivial)
  rcases hy with hy | ⟨t,ey,ht⟩
  · omega
  obtain ⟨j,rfl⟩ := ey.label (by omega)
  cases h <;> simp only [sz] at ht <;> omega

theorem fromUnary (h : R (N a) x) (e : E x s r)
    (hs : sz s ≤ sz (N a)) (hr : sz r ≤ sz (N a)) : False := by
  by_cases n : un x
  · cases x with
    | leaf | I => exact n
    | N _ =>
      have hx := us h
      have he := e.unary_lt
      omega
  obtain ⟨v,k,rfl,hv⟩ := unaryPairs h n
  rcases hv with rfl | al
  · have := bound2 e
    omega
  cases al
  have hw := (smallB e hs hr (by simp only [sz]; omega)).1
  simp only [sz] at hw; omega

/-- Inversion M. At least one of the label and output is larger than N a. -/
theorem M (h : R x (N (K (N a) g))) (e : E x s r) :
    sz (N a) < max (sz s) (sz r) := by
  apply Nat.lt_of_not_ge
  intro small
  have hs := Nat.le_trans (Nat.le_max_left _ _) small
  have hr := Nat.le_trans (Nat.le_max_right _ _) small
  cases h with
  | km => exact unaryRight e hs hr (by simp only [sz]; omega)
  | nn => have := bound2 e; omega
  | zero _ => exact noSmallK e hs hr
  | one h f =>
    rcases pairs f.right id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,_,eq,al⟩
    · exact noSmallK e hs hr
    · exact noSmallB h f e hs hr
    · cases eq
      have := bound2 e
      omega
    · cases eq
      exact al.pos trivial
  | turn al h _ =>
    cases al
    exact noAliasTarget h
  | lift _ _ f =>
    obtain ⟨_,_,eq,alt⟩ := unaryPairs f.left id
    cases eq
    rcases alt with eq | al
    · cases eq
      exact unaryRight e hs hr (by simp only [sz]; omega)
    · exact al.pos trivial
  | guard h _ _ => exact fromUnary h e hs hr

theorem guardSize (h : G (N a) u j) : sz (N a) < sz (K u j) := by
  cases h with
  | plain e r f =>
    rcases f.split with ⟨_,_,rfl,_,_⟩ | ⟨_,rfl⟩
    · simp only [sz]; omega
    · exact Nat.lt_of_lt_of_le (M r e) (by simp only [sz]; omega)
  | diagonal e r => exact Nat.lt_of_lt_of_le (M r e) (by simp only [sz]; omega)
  | extra _ e ht r =>
    exact Nat.lt_of_lt_of_le (M r e) (by simp only [sz] at ht ⊢; omega)

end GuardSize

theorem transfer {z v c : T} (a : Alias z v) (h : R v c) : R (N z) c := by
  refine R.turn a h ?_
  cases a
  exact GuardSize.aliasSize h

theorem guarded {u a j : T} (r : R u a) (g : G a u j) : R a (N (K u j)) := by
  refine R.guard r g ?_
  intro n
  cases a with
  | leaf | I => exact False.elim n
  | N _ => exact Nat.lt_succ_of_lt (GuardSize.guardSize g)

end CN17

/-! ### Closure under the double exception -/

namespace CN17
open CNTree CNTree.T

namespace Double17

variable {a c f h j p t u w z : T}

/- Exchanging the inputs of E is impossible. First remove P in either
direction. An exchange between two K trees can then use only A. -/
theorem exchangeP (q : E t w u) (v : E u (B p t w) a) : False := by
  obtain ⟨j,eq⟩ := v.label (by have := q.size; simp only [sz]; omega)
  cases eq
  have lt := q.neg_lt
  obtain ⟨_,_,rfl,_,_⟩ := q.neg
  exact notInto v.left id id (by simp only [sz] at *; omega)

theorem atK (q : E (K a h) (K t j) t) : H (K a h) j t := by
  cases q with
  | a z _ => exact z
  | w _ e => cases e
  | p _ e =>
    have lt := e.neg_lt
    have szOut := e.size
    simp only [sz] at *
    omega

/- A direct H0 or H1 step on the other side would force these shapes.
Neither recursive H constructor can give the opposite judgment. -/
theorem noDirect (v : E (K (N z) (N h)) (K a h) a)
    (ha : (∃ k, a = K (K (N z) (N h)) k) ∨
      un a ∧ sz a < sz (K (N z) (N h))) : False := by
  cases atK v with
  | h2 _ e =>
    obtain ⟨_,_,eq,_,g⟩ := e.big (by simp only [sz]; omega)
    cases eq
    rcases g.split with ⟨_,_,eq,_,_⟩ | ⟨_,rfl⟩
    · cases eq
    · rcases ha with ⟨_,eq⟩ | ⟨hu,_⟩
      · cases eq
      · exact hu
  | h3 rr e f =>
    rcases ha with ⟨_,eq⟩ | ⟨_,lt⟩
    · cases eq
    · exact noH3 rr e f (by simp only [sz]; omega) (by simp only [sz] at lt ⊢; omega)

/- Only H2 can survive these bounds. The bound on t is needed just
for H3, so the step can be reused in reverse when a P terminal gives
a binary output but no bound on its size. -/
theorem exchangeStep (q : E (K a h) (K t j) t) (v : E (K t j) (K a h) a)
    (hj : sz j ≤ sz (K a h)) (ht : un t → sz t ≤ sz (K a h)) :
    ∃ f, j = N f ∧ E (K a h) t f := by
  cases atK q with
  | h0 _ =>
    cases v.left with
    | kp => exact (noDirect v (.inl ⟨_,rfl⟩)).elim
  | h1 _ e =>
    exfalso
    apply noDirect v
    cases v.left with
    | kp => exact .inl ⟨_,rfl⟩
    | km | nn | one | guard =>
      have := us e.right
      exact .inr ⟨trivial, by simp only [sz] at *; omega⟩
  | h2 _ e =>
    obtain ⟨_,_,eq,_,g⟩ := e.big (by simp only [sz] at hj ⊢; omega)
    cases eq
    exact ⟨_,rfl,g⟩
  | h3 rr e f =>
    have := ht trivial
    exact (noH3 rr e f (by simp only [sz] at hj ⊢; omega)
      (by simp only [sz] at this ⊢; omega)).elim

theorem noLongTerminal (q : E (K a h) (K t (N f)) t) (v : E (K t (N f)) (K a h) a)
    (lt : sz (K t (N f)) ≤ sz (K a h)) (fall : Fall (K c (N h)) c t f) : False := by
  have pt : ¬ un t := by cases fall <;> exact id
  have hh := fall.le
  rcases pairs q.left pt with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,_,eq,_,_⟩
  · cases eq; simp only [sz] at hh; omega
  · cases eq
    cases v.left with
    | kp => exact pt trivial
  · simp only [sz] at lt; omega
  · cases eq

theorem exchangeK (q : E (K a h) (K t j) t) (v : E (K t j) (K a h) a)
    (lt : sz (K t j) ≤ sz (K a h)) : False := by
  obtain ⟨f,rfl,e⟩ := exchangeStep q v (by simp only [sz] at *; omega)
    (by intro; simp only [sz] at *; omega)
  obtain ⟨r,b,fall,last⟩ := descent e (by simp only [sz] at *; omega)
  cases last with
  | w _ e => cases e
  | h0 | h1 => exact noLongTerminal q v lt fall
  | p _ e =>
    have l := e.neg_lt
    obtain ⟨_,_,rfl,_,_⟩ := e.neg
    cases v.left with
    | zero =>
      obtain ⟨_,rfl,g⟩ := exchangeStep v q (by simp only [sz] at *; omega)
        (by intro hu; exact False.elim hu)
      rcases g.split with ⟨_,_,eq,_,_⟩ | ⟨_,eq⟩
      · cases eq; simp only [sz] at l; omega
      · cases eq

end Double17

/-- No two exceptional evaluations can exchange their source and label. -/
theorem noExchange {d u t a : T} (q : E d u t) (v : E u d a) : False := by
  rcases q.split with ⟨_,_,rfl,_,e⟩ | ⟨j,rfl⟩
  · exact Double17.exchangeP e v
  rcases v.split with ⟨_,_,eq,_,e⟩ | ⟨h,rfl⟩
  · rw [eq] at q
    exact Double17.exchangeP e q
  rcases Nat.le_total (sz (K t j)) (sz (K a h)) with lt | lt
  · exact Double17.exchangeK q v lt
  · exact Double17.exchangeK v q lt

namespace Double17

variable {a b d j l m p u v w x z : T}

/- A unary label forces P. Descending from a second, shorter label at
the same source cannot stop at any of the four terminal rules. -/
theorem shortUnary (func : FunR E) (q : E u (N (N d)) b) (e : E u d a) : False := by
  obtain ⟨p,w,rfl,_,g⟩ := q.neg
  obtain ⟨t,c,fall,last⟩ := descent e (by have := g.size; simp only [sz] at *; omega)
  have lt := fall.le
  cases last with
  | p _ f =>
    have eq := func g f
    rw [← eq] at lt
    simp only [sz] at lt; omega
  | w f h =>
    obtain ⟨_,_,eq,_,e'⟩ := f.neg
    cases eq
    have hu := h.unary_lt
    obtain ⟨_,rfl⟩ := e'.label (by have := e'.size; simp only [sz] at *; omega)
    have := bound2 g
    simp only [sz] at this; omega
  | h0 =>
    have := g.size
    simp only [sz] at *; omega
  | h1 hc he =>
    obtain ⟨_,_,rfl,_,g'⟩ := g.big (by simp only [sz] at *; omega)
    obtain ⟨_,rfl,_,_⟩ := g'.unary
    obtain ⟨_,_,rfl,_,ee⟩ := he.big (by simp only [sz] at *; omega)
    rcases ee.split with ⟨_,_,eq,_,ez⟩ | ⟨_,rfl⟩
    · cases eq
      obtain ⟨_,eq⟩ := ez.label (by simp only [sz] at *; omega)
      cases eq
    · exact depthEither hc (by simp only [sz]; omega) (by simp only [sz] at *; omega)
        (.inr trivial)

theorem aliasNoNeg (al : Alias z (I l u)) (q : E u (N x) b) : False := by
  cases al with
  | mk he =>
    have lt := bound3 (.mk he)
    obtain ⟨_,_,eq,_,e⟩ := q.neg
    cases eq
    have := e.neg_lt
    simp only [sz] at *; omega

theorem largePair (r : R u v) (pv : ¬ un v) (lt : sz u ≤ sz v) :
    (∃ k, v = K u k) ∨ ∃ z t k, u = N z ∧ v = K t k ∧ Alias z t := by
  rcases pairs r pv with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | h | h
  · simp only [sz] at lt; omega
  · simp only [sz] at lt; omega
  · exact .inl h
  · exact .inr h

theorem noRight (r : R u (I l u)) (p : R l w) (q : E u w b) : False := by
  have hu : ∃ z, u = N z ∧ (l = N z ∨ Alias z l) := by
    rcases largePair r id (by simp only [sz]; omega) with ⟨_,eq⟩ | ⟨_,_,_,rfl,eq,al⟩
    · cases eq; exact ⟨_,rfl,.inl rfl⟩
    · cases eq; exact ⟨_,rfl,.inr al⟩
  obtain ⟨z,rfl,hl⟩ := hu
  obtain ⟨_,rfl,_,_⟩ := q.unary
  have hb : b = N z ∨ Alias z b := by
    rcases hl with rfl | al
    · obtain ⟨_,_,eq,hb⟩ := unaryPairs p id
      cases eq; exact hb
    · cases al with
      | mk he =>
        cases p with
        | kp => exact .inr (.mk he)
        | zero => exact .inl rfl
  rcases hb with rfl | al
  · exact irreflexive q.left
  · exact notInto q.left al.pos al.notK (Nat.le_of_lt al.size)

theorem largeLabel (e : E u (K v j) a) (lt : sz u ≤ sz v) : a = v := by
  obtain ⟨_,eq⟩ := e.label (by simp only [sz]; omega)
  cases eq
  rfl

/- The extended depth argument only needs that d cannot itself have
I p (I l u) as its left-right child. -/
theorem middleLabel (e : E u d a) (x y : T) : d ≠ B x (I p (I l u)) y := by
  rintro rfl
  obtain ⟨_,eq⟩ := e.label (by simp only [sz]; omega)
  cases eq
  exact notInto e.left id id (by simp only [sz]; omega)

theorem noMiddle (r : R (B p (I l u) (K d j)) w) (q : E u w b) (e : E u d a) : False := by
  rcases q.shape with ⟨x,y,rfl,_,_,lt⟩ | ⟨k,rfl⟩
  · by_cases hw : un w
    · cases w with
      | N _ =>
        obtain ⟨_,eq⟩ := deepLabel r (by simp only [sz] at *; omega) trivial (middleLabel e)
        cases eq
      | leaf | I => exact hw
    rcases pairs r hw with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,_,eq,_,_⟩
    · cases eq
    · cases eq; simp only [sz] at lt; omega
    · simp only [sz] at lt; omega
    · cases eq
  · cases r with
    | kp => exact notInto q.left id id (by simp only [sz]; omega)
    | zero =>
      obtain ⟨_,eq,_,lt⟩ := q.unary
      cases eq; simp only [sz] at lt; omega

theorem noOne (r : R m w) (h : E m d (I l u)) (p : R l w)
    (q : E u w b) (e : E u d a) : False := by
  rcases h.split with ⟨_,_,rfl,_,g⟩ | ⟨_,rfl⟩
  · rcases g.split with ⟨_,_,eq,_,f⟩ | ⟨_,rfl⟩
    · cases eq; exact noExchange f e
    · exact noMiddle r q e
  · have eq := largeLabel e (by simp only [sz]; omega)
    subst a
    exact noRight e.left p q

/- In the guard case, split R v (B l u w) before identifying the output
of the second E. The first two shapes make v large enough to determine
that output. Only the first shape survives, giving one or lift. -/
theorem guardedP (r : R v (B l u w)) (p : R l w) (q : E u w b)
    (e : E u (K v j) a) : R a (N b) := by
  rcases pairs r id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,_,eq,al⟩
  · have eq := largeLabel e (by simp only [sz]; omega)
    subst a
    rcases largePair e.left id (by simp only [sz]; omega) with ⟨_,eq⟩ | ⟨_,_,_,rfl,eq,al⟩
    · cases eq; exact .one .nn (.p p q)
    · cases eq; exact .lift al p q
  · have eq := largeLabel e (by simp only [sz]; omega)
    subst a
    rcases largePair e.left id (by simp only [sz]; omega) with ⟨_,eq⟩ | ⟨_,_,_,rfl,eq,al⟩
    · cases eq
    · cases eq; cases al
  · cases eq
    have eq := largeLabel e (by simp only [sz]; omega)
    subst a
    exact (noRight e.left p q).elim
  · cases eq
    exact (aliasNoNeg al q).elim

theorem doubleP (func : FunR E) (r : R (B l u w) (N d)) (p : R l w)
    (q : E u w b) (e : E u d a) : R a (N b) := by
  cases r with
  | km => exact (shortUnary func q e).elim
  | nn =>
    obtain ⟨_,eq⟩ := e.label (by simp only [sz]; omega)
    cases eq
    exact (noRight e.left p q).elim
  | zero =>
    have := e.unary_lt
    simp only [sz] at this; omega
  | one r h => exact (noOne r h p q e).elim
  | lift al _ _ => exact (aliasNoNeg al q).elim
  | guard r _ _ => exact guardedP r p q e

end Double17

/-- Normalize H3. A and W supply the plain guard directly. For P,
invert the original relation at the source of the first evaluation. -/
theorem double (func : FunR E) (gr : ∀ {u a j : T}, R u a → G a u j → R a (N (K u j)))
    {x d z u s : T} (r : R x (N d)) (f : E x z u) (e : E u d s) : R s (N z) := by
  rcases f.split with ⟨_,_,rfl,p,q⟩ | ⟨_,rfl⟩
  · exact Double17.doubleP func r p q e
  · exact gr e.left (.plain f r e)

end CN17

/-! ### Pairs at a unary tree -/

namespace CN17
open CNTree CNTree.T

variable {s t c x y z p q a b u v d w g r k l j m f o : T}

theorem Spur.size (h : Spur z v) : sz (N z) ≤ sz v := by
  cases h with
  | neg => exact Nat.le_refl _
  | other a => exact Nat.le_of_lt a.size

theorem Spur.eq (h : Spur z (N t)) : t = z := by
  cases h with
  | neg => rfl
  | other a => cases a

theorem Spur.inj (h : Spur z v) (h' : Spur t v) : z = t := by
  cases h with
  | neg => exact h'.eq
  | other a =>
    cases h' with
    | neg => cases a
    | other b => exact a.inj b

theorem Spur.noK (h : Spur z v) : ¬ isK v := by
  cases h with
  | neg => exact id
  | other a => exact a.notK

theorem Spur.right (h : Spur z (I x c)) : sz z < sz c ∧ isK c := by
  cases h with
  | other a => cases a; exact ⟨by simp only [sz]; omega,trivial⟩

theorem R.spur (h : R (N z) (K v j)) : Spur z v := by
  rcases unaryPairs h id with ⟨_,_,eq,rfl | ha⟩ <;> cases eq
  · exact .neg
  · exact .other ha

theorem R.notAlias (h : R (N z) v) (a : Alias b v) : False := by
  rcases unaryPairs h a.pos with ⟨_,_,eq,_⟩
  rw [eq] at a
  cases a

theorem R.negPos (h : R (N z) r) (p : ¬ un r) : ∃ v b, r = K v b ∧ Spur z v := by
  rcases unaryPairs h p with ⟨_,_,rfl,_⟩
  exact ⟨_,_,rfl,h.spur⟩

theorem negCases (r : T) : (∃ u, r = N u) ∨ ¬ un r := by
  cases r with
  | N t => exact .inl ⟨t,rfl⟩
  | _ => exact .inr id

abbrev Transf := ∀ {z v c : T}, Alias z v → R v c → R (N z) c

theorem Spur.toR (h : Spur z v) (tr : Transf) (q : R v c) : R (N z) c := by
  cases h with
  | neg => exact q
  | other a => exact tr a q

theorem R.negRight (h : R (N z) (I p c)) : un c := by
  obtain ⟨_,_,e,_⟩ := h.negPos id; cases e; trivial

theorem noSelfLabel (q : R (N z) t) (e : E t z b) : False := by
  rcases negCases t with ⟨u,rfl⟩ | hp
  · have := us q
    have := e.unary_lt
    simp only [sz] at *; omega
  obtain ⟨v,k,rfl,h⟩ := q.negPos hp
  cases h with
  | neg =>
    have := bound2 e
    simp only [sz] at *; omega
  | other a =>
    cases a with
    | @mk p f al =>
      obtain ⟨r,c,fall,h⟩ := descent e (by simp only [sz]; omega)
      have fl := fall.le
      cases h with
      | p _ t =>
        rcases fall.sizes with ⟨eq,_⟩ | small
        · rw [eq] at t; cases t
        · simp only [sz] at *; omega
      | w _ g => cases g
      | h0 => simp only [sz] at *; omega
      | h1 r e =>
        obtain ⟨l,j,rfl,_,g⟩ := e.big (by simp only [sz] at *; omega)
        rcases g.split with ⟨_,_,eq,_,_⟩ | ⟨_,rfl⟩
        · cases eq; simp only [sz] at *; omega
        · exact depthI r (by simp only [sz] at *; omega) (by simp only [sz] at *; omega) (.inl trivial)

namespace First

theorem toBig (q : R (N z) r) (hr : sz t ≤ sz (N z))
    (h : R t (K r j)) : False := by
  have := us q
  rcases repK h (by simp only [sz]; omega) with rfl | ⟨_,_,a⟩
  · omega
  · exact q.notAlias a

theorem oneProjection (q : R x (K z k)) (e : E x b (I o r))
    (pos : bin r)
    (nk : ¬ isK b) (lt : sz z < sz (I o r)) : E b r (N (K z k)) := by
  rcases e.split with ⟨_,w,rfl,_,g⟩ | ⟨_,rfl⟩
  · have ew : w = N (K z k) := by
      cases q with
      | km => rfl
      | kp => simp only [sz] at lt; omega
      | zero => exact False.elim pos
    subst w
    obtain ⟨_,_,eq,_,h⟩ := g.neg; cases eq
    exact h
  · exact (nk trivial).elim

theorem aliasNN (a : Alias z v) (q : R v (N (N u))) : False := by
  cases a
  cases q with
  | one h e =>
    have f := oneProjection h e trivial id (by simp only [sz]; omega)
    cases f

theorem spurNN (p : Spur z v) (lt : sz (N z) < sz u) (q : R v (N (N u))) : False := by
  cases p with
  | neg =>
    cases q with
    | nn => simp only [sz] at *; omega
    | turn a q _ => exact aliasNN a q
  | other a => exact aliasNN a q

theorem notBack (rz : R (N z) r) (hu : R (N z) u)
    (q : R (K r (N u)) z) : False := by
  have sr := us rz
  have su := us hu
  rcases negCases z with ⟨b,rfl⟩ | nz
  · cases q with
    | km | nn => simp only [sz] at *; omega
    | zero h => exact spurNN rz.spur su h
    | guard h _ _ => exact toBig rz (by simp only [sz]; omega) h
    | one h e =>
      obtain ⟨o,w,rfl,_,f⟩ := e.big (by simp only [sz] at *; omega)
      rcases negCases r with ⟨a,rfl⟩ | pos
      · have := us e.right; simp only [sz] at *; omega
      obtain ⟨v,j,rfl,p⟩ := rz.negPos pos
      rcases f.split with ⟨_,_,eq,_,_⟩ | ⟨k,rfl⟩
      · cases eq
        have := p.right.1; simp only [sz] at *; omega
      · cases h with
        | one h' e' =>
          have g := oneProjection h' e' trivial id (by simp only [sz] at *; omega)
          obtain ⟨_,eq,_,_⟩ := g.atUnary
          cases eq
          have eq' := p.eq
          cases eq'
  · rcases pairs q nz with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,eq,_,_⟩
    · cases eq; exact nz trivial
    · cases eq; exact nz rz.negRight
    · have := congrArg sz eq; simp only [sz] at *; omega
    · cases eq

end First
end CN17

/-! ### Locating the first overlap -/

namespace CN17
open CNTree CNTree.T

variable {s t c x y z p q a b u v d w g r k l j m f o : T}

theorem E.greater (h : E s t c) (lt : sz s ≤ sz c) : ∃ j, t = K c j := by
  rcases h.split with ⟨_,_,rfl,_⟩ | h
  · simp only [sz] at lt; omega
  · exact h

namespace First

theorem belowR (h : R (B x (I l (K r j)) r) w) (q : R (N z) r)
    (lt : sz (N w) < sz r) : False := by
  rcases negCases r with ⟨u,rfl⟩ | hp
  · cases h with
    | km | nn | zero | kp => simp only [sz] at *; omega
    | lift a _ _ => cases a
    | guard p _ _ => exact notSmallAlias p (by simp only [sz] at *; omega)
    | one h e =>
      obtain ⟨_,_,rfl,_,e'⟩ := e.big (by simp only [sz] at *; omega)
      rcases e'.split with ⟨_,_,eq,_,f⟩ | ⟨_,rfl⟩
      · cases eq
        obtain ⟨_,eq⟩ := f.label (by simp only [sz] at *; omega)
        cases eq
      · exact depthI h (by simp only [sz] at *; omega) (by simp only [sz] at *; omega) (.inr trivial)
  · obtain ⟨v,b,rfl,_⟩ := q.negPos hp
    exact depthEither h (by simp only [sz] at *; omega) (by simp only [sz] at *; omega) (.inr trivial)

theorem notLastOne (q : R (N z) r) (e : E t b (I l (K r j))) (h : R t w)
    (lt : sz (K (N b) w) ≤ sz z) : False := by
  have su := us q
  obtain ⟨_,_,rfl,_,e'⟩ := e.big (by simp only [sz] at *; omega)
  rcases e'.split with ⟨_,_,eq,_,f⟩ | ⟨_,rfl⟩
  · cases eq
    obtain ⟨_,eq⟩ := f.label (by simp only [sz] at *; omega)
    cases eq
    exact belowR h q (by simp only [sz] at *; omega)
  · exact depthEither h (by simp only [sz] at *; omega)
      (by simp only [sz] at *; omega) (.inr trivial)

theorem hSmall (q : R (N z) u) (lt : sz b < sz z)
    (f : E p u b) : ∃ x j, p = B x b (K u j) := by
  have su := us q
  rcases f.split with ⟨_,_,rfl,_,v⟩ | ⟨_,rfl⟩
  · obtain ⟨_,rfl⟩ := v.greater (by simp only [sz] at *; omega)
    exact ⟨_,_,rfl⟩
  · have := q.spur.size; simp only [sz] at *; omega

theorem notLastW (q : R (N z) u) (lt : sz (D b) ≤ sz z)
    (e : E (I l (K r (N u))) (N w) b) (h : E (N b) w (D b)) : False := by
  have su := us q
  obtain ⟨_,_,eq,_,v⟩ := e.neg
  cases eq
  obtain ⟨_,eq⟩ := v.label (by simp only [sz] at *; omega)
  cases eq
  obtain ⟨d,rfl,_,_⟩ := h.atUnary
  cases v with
  | a f _ =>
    cases f with
    | h1 => simp only [sz] at *; omega
    | h2 _ f =>
      obtain ⟨_,_,eq⟩ := hSmall q (by simp only [sz] at *; omega) f
      cases eq
    | h3 _ x f =>
      obtain ⟨_,_,rfl⟩ := hSmall q (by simp only [sz] at *; omega) f
      have := x.right
      cases this

theorem reduce (rr : R x y) (e : E x z c) (f : E (N z) y r) :
    E c (N y) z := by
  obtain ⟨u,rfl,hr,hu⟩ := f.atUnary
  have sr := us hr
  have su := us hu
  rcases pairs rr id with ⟨p,rfl⟩ | ⟨l,w,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,_,eq,a⟩
  · obtain ⟨t,b,fall,h⟩ := descent e (by simp only [sz] at *; omega)
    have fl := fall.le
    cases h with
    | p _ g =>
      rcases fall.sizes with ⟨rfl,rfl⟩ | small
      · exact g
      · have := g.neg_lt; simp only [sz] at *; omega
    | w _ e => cases e
    | h0 | h1 => simp only [sz] at *; omega
  · obtain ⟨t,b,fall,h⟩ := descent e (by simp only [sz] at *; omega)
    have fl := fall.le
    exfalso
    cases h with
    | p _ g =>
      rcases fall.sizes with ⟨rfl,_⟩ | small
      · exact notBack hr hu g.left
      · simp only [sz] at *; omega
    | h0 => simp only [sz] at *; omega
    | h1 h g => exact notLastOne hr g h fl
    | w e h => exact notLastW hu fl e h
  · cases eq; exact (noSelfLabel hr e).elim
  · cases eq; exact (hr.notAlias a).elim

end First
end CN17

/-! ### Ordinary and exceptional products -/

namespace CN17
open CNTree CNTree.T

def Star (a c d : T) := d = K a c ∨ E a c d

def Arrow (p a x : T) := x = I p a ∨ ∃ z, a = N z ∧ E p z x

theorem Star.left {a c d : T} (h : Star a c d) : R a d := by
  rcases h with rfl | e
  · exact .kp
  · exact e.left

theorem Star.right {a c d : T} (h : Star a c d) : R d c := by
  rcases h with rfl | e
  · exact .km
  · exact e.right

abbrev Guarded := ∀ {u a j : T}, R u a → G a u j → R a (N (K u j))

abbrev Projection := ∀ {a v u j : T}, R v a → R u (K v (K a (N (K u j)))) →
    G (K v (K a (N (K u j)))) u j → R a (N (K u j))

abbrev LargeOut := ∀ {v c k h : T}, R v (N (K (K (I v c) k) h)) → R (K (I v c) k) c

abbrev LongLabel := ∀ {p a c h : T}, R p c → R (I p a) (N (K a h)) →
    sz (I p a) < sz (K a h) → R a c

abbrev FormOne := ∀ {a c d p m : T}, Star a c d → R p c → E m d p → R m a → R a c

abbrev CutOne := ∀ {p a c d x : T}, R p c → Arrow p a x → R x (N d) → Star a c d → R a c

abbrev CutTwo := ∀ {x a c d v : T}, Arrow x c v → R v a → R x (N d) → Star a c d → R a c

abbrev Ordinary := ∀ {v a c d : T}, R v (N d) → E (I v c) d a → R a c

abbrev DoubleStep := ∀ {x d z u s : T}, R x (N d) → E x z u → E u d s → R s (N z)

end CN17

/-! ### Two successive unary vertices -/

namespace CN17
open CNTree CNTree.T

variable {s t c x y z p q a b u v d w g r k l j m f o n : T}

/-- Outgoing and incoming positive edges at a unary vertex. -/
theorem negAcross (e : R (N z) r) (h : R r z) : ∃ v, r = K v z ∧ Spur z v := by
  have su := us e
  rcases negCases r with ⟨u,rfl⟩ | pos
  · have := us h; simp only [sz] at *; omega
  obtain ⟨v,j,rfl,a⟩ := e.negPos pos
  cases h with
  | km => exact ⟨_,rfl,a⟩
  | zero =>
    have := a.right.1; omega
  | one _ f =>
    have := us (a.toR transfer f.right)
    simp only [sz] at *; omega
  | kp | nn => simp only [sz] at *; omega
  | lift al _ ef =>
    have eq := a.inj (.other al)
    cases eq
    have := us ef.left
    simp only [sz] at *; omega
  | guard t _ _ =>
    rcases repK t (by simp only [sz] at *; omega) with eq | ⟨_,eq,h⟩
    · have := a.size; rw [eq] at this; simp only [sz] at *; omega
    · have := a.inj (.other h)
      rw [eq] at this
      have hs := congrArg sz this
      simp only [sz] at hs; omega

namespace First

theorem projectOne (q : R x (K z k)) (e : E x b (I o r))
    (pos : bin r) (nk : ∀ j, b ≠ K (I o r) j)
    (lt : ∀ l w, z ≠ B l (I o r) w) : E b r (N (K z k)) := by
  rcases e.split with ⟨_,w,rfl,_,g⟩ | ⟨j,eq⟩
  · have ew : w = N (K z k) := by
      cases q with
      | km => rfl
      | kp => exact (lt _ _ rfl).elim
      | zero => exact False.elim pos
    subst w
    obtain ⟨_,_,eq,_,h⟩ := g.neg; cases eq
    exact h
  · exact (nk j eq).elim

theorem aliasShape (a : Alias k g) (q : R (N z) r) (h : R g (N (K r (N u)))) :
    R r g ∧ G g r (N u) := by
  cases a with
  | mk e =>
    cases h with
    | guard h g _ => exact ⟨h,g⟩
    | one v f =>
      have t := projectOne v f trivial (by
        rintro j eq; cases eq; exact q.negRight)
        (by intro l w e; have := congrArg sz e; simp only [sz] at this; omega)
      cases t with
      | p _ g => cases g

theorem intoAlias (a : Alias k g) (h : R r g) (q : R (N z) r) :
    ∃ v, r = K v g ∧ Spur z v := by
  rcases negCases r with ⟨u,rfl⟩ | pos
  · exact (h.notAlias a).elim
  obtain ⟨v,d,rfl,t⟩ := q.negPos pos
  rcases pairs h a.pos with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,eq,_,_⟩
  · cases eq; exact ⟨_,rfl,t⟩
  · cases eq; exact (a.notK t.right.2).elim
  · rw [eq] at a; cases a
  · cases eq

theorem atPositive (h : E (N z) (K (K v g) (N u)) (K v g)) :
    ∃ j, u = K (N z) j := by
  have p := h.left.spur
  cases h with
  | a h _ =>
    cases h with
    | h2 _ q =>
      rcases q.split with ⟨_,_,eq,_,f⟩ | t
      · cases eq
        obtain ⟨_,eq,rr,_⟩ := f.atUnary
        cases eq
        have := us rr
        cases p with
        | neg => omega
        | other a => exact (rr.notAlias a).elim
      · exact t

theorem noEalias (a : Alias k g) (p : Spur (N k) v)
    (e : E (K v g) g r) : False := by
  rcases e.split with ⟨_,_,eq,_,f⟩ | ⟨_,eq⟩
  · cases eq
    cases p with
    | other b => cases b; cases f
  · rw [eq] at a; cases a

theorem getLabel (a : Alias k g) (p : Spur (N k) v)
    (e : E (K v g) d g) : ∃ j, d = K g (N (K (K v g) j)) := by
  cases e with
  | p _ _ => exact (a.notK p.right.2).elim
  | w _ f => cases f
  | a h _ =>
    cases h with
    | h0 _ => exact (a.notK p.right.2).elim
    | h1 | h3 => cases a
    | h2 _ e =>
      rcases e.split with ⟨_,_,eq,_,f⟩ | ⟨j,rfl⟩
      · cases eq; exact (noEalias a p f).elim
      · exact ⟨_,rfl⟩

theorem aliasOverAlias (a : Alias k g) (b : Alias (N k) v)
    (h : R v (N (K g (N (K r j))))) : False := by
  cases b
  cases h with
  | guard hr _ _ => cases a; cases hr
  | one t e =>
    have f := projectOne t e trivial (by
      rintro i eq; cases eq; cases a)
      (by intro l w e; have := congrArg sz e; simp only [sz] at this; omega)
    cases f with
    | p _ e => cases e

theorem noNegOverAlias (a : Alias k g)
    (h : R (N (N k)) (N (K g (N (K r j))))) : False := by
  cases h with
  | turn b h _ => exact aliasOverAlias a b h
  | guard h _ _ => exact aliasNN a h

end First
end CN17

/-! ### The carrier of irreducible trees -/

namespace CN17
open CNTree CNTree.T

def Clean : T → Prop
  | leaf => True
  | N z => Clean z
  | I x y => Clean x ∧ Clean y ∧ ∀ s t, y = N s → E x s t → False

variable {z a b c v s x y r t : T}

theorem Clean.left (h : Clean (I x y)) : Clean x := by
  exact (show Clean x ∧ Clean y ∧ _ from h).1

theorem Clean.right (h : Clean (I x y)) : Clean y := by
  exact (show Clean x ∧ Clean y ∧ _ from h).2.1

theorem Clean.forbid (h : Clean (K x y)) (e : E x y r) : False := by
  rw [Clean] at h
  exact h.2.2 _ _ rfl e

theorem Clean.output (hs : Clean s) (ht : Clean t) (e : E s t c) : Clean c := by
  rcases e.split with ⟨_,_,rfl,_⟩ | ⟨_,rfl⟩
  · exact hs.left.right
  · exact ht.left

theorem Clean.use (s t : T) (hs : Clean s) (ht : Clean t) : Clean (useRule E s t) := by
  rcases how E s t with h | ⟨r,rfl,e⟩
  · rw [h, Clean]
    refine ⟨hs,ht,?_⟩
    rintro r z rfl e
    have ev := applyRule (E:=E) functional e
    rw [h] at ev
    have := e.size; rw [← ev] at this; simp only [sz] at this; omega
  · exact hs.output (show Clean r from ht) e

theorem across (n : Clean r) (e : R (N z) r) (h : R r z) : r = D z := by
  obtain ⟨v,rfl,p⟩ := negAcross e h
  cases p with
  | neg => rfl
  | other a => exact (n.forbid a.e).elim

abbrev CutClean := ∀ {p a c d x : T}, Clean x → R p c → Arrow p a x → R x (N d) →
    Star a c d → R a c

abbrev OrdinaryClean := ∀ {v a c d : T}, Clean v → R v (N d) → E (I v c) d a → R a c

end CN17

/-! ### The first overlap forces a diagonal label -/

namespace CN17
open CNTree CNTree.T
variable {s t c x y z p q a b u v d w g r k l j m f o n : T}

namespace First
abbrev dl (g r j : T) := K g (N (K r j))

theorem noDL (a : Alias k g) (e : E (dl g (K v g) j) (K v g) t) : False := by
  cases e with
  | w _ f => cases f
  | p _ f =>
    have := f.neg_lt; simp only [sz] at this; omega
  | a h _ =>
    cases a; cases h

theorem stopH (a : Alias k g) (e : E w (dl g (K v g) j) (I p (K v g)))
    (h : R w (N (K (N z) b))) : False := by
  rcases e.split with ⟨_,_,rfl,_,f⟩ | ⟨_,eq⟩
  · rcases f.split with ⟨_,_,eq,_,q⟩ | ⟨_,rfl⟩
    · cases eq; exact noDL a q
    cases h with
    | guard q _ _ => exact q.negRight
    | one r e =>
      have last := projectOne r e trivial (by intro i eq; cases eq)
        (by intro l w eq; have := congrArg sz (I.inj eq).1; simp only [sz] at this; omega)
      cases last
  · have := congrArg sz (I.inj eq).1; simp only [sz] at this; omega

theorem noG (a : Alias k g) (h : R g (B p (K v g) w)) : False := by
  cases a; cases h

theorem noHzero (a : Alias k g)
    (h : R (B p (K v g) (N (K (N z) b))) (N (dl g (K v g) j))) : False := by
  cases h with
  | guard f _ _ => exact noG a f
  | one r e => exact stopH a e r

theorem noLP (a : Alias k g) (e : E (K v g) n (K (K v g) u))
    (q : R (B p (K v g) n) (N (dl g (K v g) j))) : False := by
  obtain ⟨l,rfl⟩ := e.greater (by simp only [sz]; omega)
  cases q with
  | guard f _ _ => exact noG a f
  | one r e =>
    have f := projectOne r e trivial
      (by intro i eq; have := congrArg sz (I.inj eq).1; simp only [sz] at this; omega)
      (by intro l w eq; cases eq)
    exact noDL a f

theorem noLtwo (a : Alias k g) (p : Spur (N k) v) (h : R m (K v g))
    (q : R m (N (dl g (K v g) j))) (e : E m (K v g) (K (N z) b)) : False := by
  rcases pairs h id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,rfl,eq,al⟩
  · rcases e.split with ⟨_,_,eq,_,f⟩ | ⟨_,eq⟩
    · cases eq; cases f
    · cases eq; exact p.noK trivial
  · exact noLR e
  · cases eq
    exact noNegOverAlias a (p.toR transfer q)
  · cases eq
    have eq := p.inj (.other al)
    cases eq
    exact noNegOverAlias a q

theorem noPlain (a : Alias k g) (p : Spur (N k) v)
    (h : R m (N (dl g (K v g) j)))
    (e : E m (K (K v g) (N (K (N (N k)) b))) (K v g)) : False := by
  have q := e.left
  cases e with
  | p _ f => exact noLP a f h
  | a f _ =>
    cases f with
    | h0 => exact noHzero a h
    | h2 _ f =>
      rcases f.split with ⟨_,_,eq,_,r⟩ | ⟨_,eq⟩
      · cases eq; exact noLtwo a p q h r
      · cases eq; exact noNegOverAlias a h

theorem noGuardAlias (a : Alias k g) (p : Spur (N k) v)
    (guard : G g (K v g) (N (K (N (N k)) b))) : False := by
  cases guard with
  | plain e h f =>
    obtain ⟨_,rfl⟩ := getLabel a p f
    exact noPlain a p h e
  | diagonal e h => exact noPlain a p h e
  | extra q _ _ _ =>
    have eq := p.inj q
    rw [← eq] at a; cases a

theorem noTurn (a : Alias k g) (e : E (N (N k)) (K r (N u)) r)
    (h : R g (N (K r (N u)))) : False := by
  obtain ⟨r',guard⟩ := aliasShape a e.left h
  obtain ⟨v,rfl,p⟩ := intoAlias a r' e.left
  obtain ⟨_,rfl⟩ := atPositive e
  exact noGuardAlias a p guard

theorem finish (n : Clean y) (h : R z (N y)) (e : E (N z) y r) : r = D z := by
  obtain ⟨u,rfl,hr,hu⟩ := e.atUnary
  have lr := us hr
  have lu := us hu
  cases h with
  | lift _ _ f =>
    obtain ⟨_,rfl,_,_⟩ := f.unary
    simp only [sz] at *; omega
  | km | zero | nn => simp only [sz] at *; omega
  | turn a h _ => exact (noTurn a e h).elim
  | guard h _ _ => exact across n.left hr h
  | one _ f => exact (toBig hr (by simp only [sz]; omega) f.right).elim

end First

theorem first (n : Clean y) (p : R x y) (h : E x z u) (e : E (N z) y r) :
    r = D z ∧ E u (N y) z := by
  have f := First.reduce p h e
  exact ⟨First.finish n f.right e,f⟩

end CN17

/-! ### Projection of a guarded pair -/

namespace CN17
open CNTree CNTree.T

namespace Project
variable {s t c x y z p q a b u v d w e r k l j f : T} {n : Nat}

/- With both label and output bounded, the same bounds apply at the
terminal of the small-label descent. -/
theorem terminal (h : E s t c) (ht : sz t ≤ n) (hc : sz c ≤ n) (hs : n ≤ sz s) :
    ∃ r a, sz r ≤ n ∧ sz a ≤ n ∧ Last s r a := by
  obtain ⟨r,a,g,last⟩ := descent h (by omega)
  have := g.le
  have := g.out
  exact ⟨r,a,by omega,by omega,last⟩

theorem largeRight (h : E (K v d) t c) (ht : sz t ≤ n) (hc : sz c ≤ n)
    (hd : n < sz (N d)) : False := by
  obtain ⟨r,a,hr,ha,last⟩ := terminal h ht hc (by simp only [sz] at *; omega)
  cases last with
  | p _ g => have := g.neg_lt; omega
  | w _ g => cases g
  | h0 | h1 => simp only [sz] at *; omega

theorem largePositive (h : H x d c) (hd : ¬ un d) : sz d < sz x := by
  cases h with
  | h0 | h1 => simp only [sz]; omega
  | h2 | h3 => exact (hd trivial).elim

/- The only escape from the depth argument for g = K v d is the W
constructor. Its label must then be D d. -/
theorem depthEscape (h : R (B l (K v d) (K z k)) y) (hd : ¬ un d)
    (hy : sz y < sz d) (hz : sz z < sz d) : v = N d ∧ d = K z k := by
  by_cases py : un y
  · cases y with
    | leaf | I => exact False.elim py
    | N f =>
      have hne : ∀ p w, z ≠ B p (I l (K v d)) w := by
        rintro _ _ rfl
        simp only [sz] at hz; omega
      have g := deepEnd h (by simp only [sz] at *; omega) trivial hne
      cases g with
      | a h _ =>
        have := largePositive h hd
        simp only [sz] at hy; omega
      | w => exact ⟨rfl,rfl⟩
      | p _ e =>
        have := e.size
        simp only [sz] at *; omega
  rcases pairs h py with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,eq,_,_⟩
  · cases eq
  · cases eq; simp only [sz] at hy; omega
  · rw [eq] at hy; simp only [sz] at hy; omega
  · cases eq

theorem smallOnK (h : E (I (K v d) y) t c) (ht : sz t ≤ n) (hc : sz c ≤ n)
    (hd : ¬ un d) (hn : n < sz d) :
    v = N d ∧ ∃ z k, d = K z k ∧ sz z < n := by
  obtain ⟨r,a,hr,ha,last⟩ := terminal h ht hc (by simp only [sz]; omega)
  cases last with
  | p | h0 => simp only [sz] at ha; omega
  | w g _ =>
    obtain ⟨_,_,eq,_,g'⟩ := g.neg
    cases eq
    have := g'.neg_lt
    simp only [sz] at *; omega
  | h1 h g =>
    obtain ⟨_,_,rfl,_,q⟩ := g.big (by simp only [sz] at *; omega)
    rcases q.split with ⟨_,_,eq,_,g'⟩ | ⟨_,rfl⟩
    · cases eq
      have := g'.neg_lt
      simp only [sz] at *; omega
    · obtain ⟨hv,dk⟩ := depthEscape h hd (by simp only [sz] at hr; omega)
        (by simp only [sz] at ha; omega)
      exact ⟨hv,_,_,dk,by simp only [sz] at ha; omega⟩

theorem largeLeft (h : E (I (K v (K p f)) y) t c) (ht : sz t ≤ n) (hc : sz c ≤ n)
    (hp : n < sz p) : False := by
  obtain ⟨_,_,_,eq,hz⟩ := smallOnK h ht hc id (by simp only [sz]; omega)
  cases eq; omega

/- For a head of the form B v e w with e large, only P and H0 can
terminate the descent. Both force w to be small. -/
theorem terminalB (h : E (I (B v e w) y) t c) (ht : sz t ≤ n) (hc : sz c ≤ n)
    (he : n < sz e) :
    sz w ≤ n ∧ (sz y ≤ n ∨ ∃ r, sz r ≤ n ∧ E w y r) := by
  obtain ⟨r,a,hr,ha,last⟩ := terminal h ht hc (by simp only [sz]; omega)
  cases last with
  | p _ g => exact ⟨ha,.inr ⟨_,hr,g⟩⟩
  | h0 => exact ⟨ha,.inl (by simp only [sz] at hr; omega)⟩
  | w g _ =>
    obtain ⟨_,_,eq,_,_⟩ := g.neg
    cases eq; simp only [sz] at ha; omega
  | h1 h g =>
    obtain ⟨_,_,rfl,_,q⟩ := g.big (by simp only [sz] at *; omega)
    rcases q.split with ⟨_,_,eq,_,_⟩ | ⟨_,rfl⟩
    · cases eq; simp only [sz] at ha; omega
    · exact (depthEither h (by simp only [sz] at *; omega)
        (by simp only [sz] at *; omega) (.inl trivial)).elim

theorem excludeB (h : E (I (B v e w) y) t c) (ht : sz t ≤ n) (hc : sz c ≤ n)
    (he : n < sz e) (hy : R q y) (g : E q e (B v e w))
    (deny : ∀ {w k : T}, sz w ≤ n → E e w k → False) : False := by
  obtain ⟨hw,small⟩ := terminalB h ht hc he
  obtain ⟨_,_,rfl,_,q'⟩ := g.big (by simp only [sz]; omega)
  rcases q'.split with ⟨_,_,eq,_,g'⟩ | ⟨_,rfl⟩
  · cases eq; exact deny hw g'
  by_cases sy : sz y ≤ n
  · exact depthEither hy (by simp only [sz]; omega) (by simp only [sz]; omega) (.inl trivial)
  obtain ⟨r,hr,er⟩ := small.resolve_left sy
  obtain ⟨_,rfl⟩ := er.label (by omega)
  cases hy with
  | kp | zero => simp only [sz] at hr; omega

theorem noSmallLabel (h : E (K (K v d) f) t c) (ht : sz t ≤ n)
    (hd : ¬ un d) (hn : n < sz d) (hv : v ≠ N d) : False := by
  rcases h.split with ⟨_,_,eq,_,g⟩ | ⟨_,rfl⟩
  · cases eq; cases g
  · exact hv (smallOnK h ht (by simp only [sz] at ht; omega) hd hn).1

/- An alias at z cannot transfer a pair to N (K (K v (K a c)) f)
when v represents a target of N z. -/
theorem aliasTarget (al : Alias z x) (h : R x (N (K (K v (K a c)) f)))
    (hu : R (N z) u) (rep : v = u ∨ ∃ b, u = N b ∧ Alias b v) : False := by
  cases al with
  | @mk z l k _ =>
    cases h with
    | one h g =>
      rcases g.split with ⟨_,_,rfl,_,g'⟩ | ⟨_,eq⟩
      · cases h
        obtain ⟨_,_,eq',_,g''⟩ := g'.neg
        cases eq'
        rcases g''.split with ⟨_,_,eq',_,g'''⟩ | ⟨_,eq'⟩
        · cases eq'; cases g'''
        · cases eq'
      · cases eq
    | guard r _ _ =>
      cases r with
      | zero =>
        rcases rep with rfl | ⟨_,_,a'⟩
        · exact notInto hu id id (Nat.le_of_lt (us hu))
        · cases a'

theorem notDiagonal (rep : v = u ∨ ∃ b, u = N b ∧ Alias b v)
    (lt : sz u < sz d) : v ≠ N d := by
  intro eq
  rcases rep with rfl | ⟨_,_,al⟩
  · rw [eq] at lt; simp only [sz] at lt; omega
  · rw [eq] at al; cases al

/- Inverting R x (N (K p f)) now leaves only a guarded form,
which supplies the pair R p x. -/
theorem toPair (h : E x t u) (ht : sz t ≤ n) (hu : sz u ≤ n)
    (rep : v = u ∨ ∃ b, u = N b ∧ Alias b v) (hd : n < sz (K a c))
    (rx : R x (N (K (K v (K a c)) f))) : R (K v (K a c)) x := by
  have hv := notDiagonal rep (Nat.lt_of_le_of_lt hu hd)
  have hp : n < sz (K v (K a c)) := by simp only [sz] at *; omega
  have he : n < sz (K (K v (K a c)) f) := by simp only [sz] at *; omega
  cases rx with
  | nn => exact (noSmallLabel h ht id hd hv).elim
  | km => exact (largeRight h ht hu (by simp only [sz] at *; omega)).elim
  | zero => exact (largeLeft h ht hu hp).elim
  | one hy g =>
    rcases pairs g.right id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,_,eq,al⟩
    · exact (largeLeft h ht hu hp).elim
    · apply False.elim
      apply excludeB h ht hu he hy g
      intro w k hw gw
      exact noSmallLabel gw hw id hd hv
    · cases eq
      exact (hv (smallOnK h ht hu id hd).1).elim
    · cases eq; cases al
  | turn al r _ => exact (aliasTarget al r h.left rep).elim
  | lift _ _ g =>
    obtain ⟨_,_,eq,hv'⟩ := unaryPairs g.left id
    cases eq
    rcases hv' with eq | al
    · cases eq
    · cases al
  | guard r _ _ => exact r

/- For k = N z the label K z k has exactly the size of D z. Descent
allows equality, giving the extra unit beyond bound3. -/
theorem longAlias (al : Alias z (B p (D z) (K z k))) : sz (N z) < sz k := by
  obtain ⟨_,_,eq,_,g⟩ := al.e.big (by simp only [sz]; omega)
  cases eq
  apply Nat.lt_of_not_ge
  intro hk
  obtain ⟨r,a,fall,last⟩ := descent g (by simp only [sz] at *; omega)
  cases last with
  | w e _ => cases e
  | h1 _ e =>
    have := us e.right
    cases fall with
    | stop => simp only [sz] at *; omega
    | up f =>
      have := f.le
      simp only [sz] at *; omega

theorem aliasRight (al : Alias z (I p x)) (h : R x (N z)) : False := by
  cases al with
  | mk e =>
    cases h with
    | km => have := longAlias (.mk e); omega
    | one _ g => exact irreflexive g.right
    | lift a _ g => exact notInto g.left a.pos a.notK (Nat.le_of_lt a.size)
    | guard r _ _ =>
      rcases repK r (by simp only [sz]; omega) with eq | ⟨_,_,a⟩
      · cases eq
      · cases a

theorem rightNotK (h : ¬ un x) : ¬ isK (I p x) := by
  cases x with
  | N => exact (h trivial).elim
  | leaf | I => exact id

theorem unarySource (h : E x t u) (ht : sz t ≤ n) (hu : sz u ≤ n)
    (rep : v = u ∨ ∃ b, u = N b ∧ Alias b v) (hc : n < sz c)
    (r : R (K v (K a c)) x) : ∃ l, x = N l := by
  by_cases px : un x
  · cases x with
    | N => exact ⟨_,rfl⟩
    | leaf | I => exact False.elim px
  have hv : v ≠ N (K a c) := notDiagonal rep (by simp only [sz]; omega)
  rcases pairs r px with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,_,eq,_,_⟩
  · cases eq
    exact (largeRight h ht hu (by simp only [sz]; omega)).elim
  · cases eq
    rcases rep with rfl | ⟨_,rfl,al⟩
    · exact (notInto h.left id (rightNotK px) (by simp only [sz]; omega)).elim
    · exact (aliasRight al h.left).elim
  · exact (hv (smallOnK h ht hu id (by simp only [sz]; omega)).1).elim
  · cases eq

/- A representative of a non-alias has a unique base. This gives a
lower bound for every possible source of a pair into K v d. -/
theorem origin (rep : v = u ∨ ∃ b, u = N b ∧ Alias b v)
    (hu : ∀ {b : T}, Alias b u → False) (al : Alias z v) : u = N z := by
  rcases rep with rfl | ⟨_,rfl,al'⟩
  · exact (hu al).elim
  · rw [al'.inj al]

theorem lowerBound (rep : v = u ∨ ∃ b, u = N b ∧ Alias b v)
    (hu : ∀ {b : T}, Alias b u → False) (r : R x (K v d)) : sz u ≤ sz x := by
  have le : sz u ≤ sz v := by
    rcases rep with rfl | ⟨_,rfl,al⟩
    · exact Nat.le_refl _
    · exact Nat.le_of_lt al.size
  by_cases hx : sz x < sz (K v d)
  · rcases repK r hx with rfl | ⟨_,rfl,al⟩
    · exact le
    · exact Nat.le_of_eq (congrArg sz (origin rep hu al))
  simp only [sz] at hx; omega

theorem spurOfPair (r : R (N l) (K w k)) : Spur l w := by
  obtain ⟨_,_,eq,hw⟩ := unaryPairs r id
  cases eq
  rcases hw with rfl | al
  · exact .neg
  · exact .other al

variable (tr : ∀ {z v c : T}, Alias z v → R v c → R (N z) c)
include tr

theorem transfer (rep : v = u ∨ ∃ b, u = N b ∧ Alias b v) (r : R v a) : R u a := by
  rcases rep with rfl | ⟨_,rfl,al⟩
  · exact r
  · exact tr al r

theorem returnPair (hu : R (N l) u) (r : R u l) : ∃ w, u = K w l ∧ Spur l w := by
  have hs := us hu
  have pos : ¬ un u := by
    intro hun
    cases u with
    | leaf | I => exact hun
    | N => have := us r; simp only [sz] at hs this; omega
  obtain ⟨w,k,rfl,_⟩ := unaryPairs hu pos
  have rep := repK hu hs
  have no : ∀ {b : T}, Alias b (N l) → False := by intro b al; cases al
  have eq : k = l := by
    cases r with
    | km => rfl
    | kp | nn => simp only [sz] at hs; omega
    | zero =>
      rcases rep with eq | ⟨_,eq,al⟩
      · cases eq
      · cases eq; cases al
    | one _ g =>
      have := us (transfer tr rep g.right)
      simp only [sz] at this; omega
    | lift al _ g =>
      have e := origin rep no al
      cases e
      have := us g.left
      simp only [sz] at this; omega
    | guard r _ _ =>
      have := lowerBound rep no r
      simp only [sz] at this; omega
  subst k
  exact ⟨w,rfl,spurOfPair hu⟩

/- At a unary source x = N l, only forms 0 and 1 can survive. In 0
the existing E is a witness for the extra guard. In 1 the witness
comes from that form itself, with the smaller label l. -/
theorem buildExtra (h : E (N l) t u) (ht : sz t ≤ sz (K u j))
    (rep : v = u ∨ ∃ b, u = N b ∧ Alias b v)
    (r : R (K v (K a (N (K u j)))) (N l)) : G a u j := by
  have hs := us h.left
  have no : ∀ {b : T}, Alias b u → False := by
    intro b al
    exact notInto h.left al.pos al.notK (Nat.le_of_lt hs)
  cases r with
  | nn => simp only [sz] at hs; omega
  | guard r _ _ =>
    have := lowerBound rep no r
    simp only [sz] at *; omega
  | lift al _ g =>
    have eq := origin rep no al
    have := us g.left
    rw [eq] at hs
    simp only [sz] at *; omega
  | zero rw =>
    rcases rep with rfl | ⟨_,_,al⟩
    · have rl := h.left
      exact .extra (spurOfPair rl) h ht (transfer tr (repK rl (us rl)) rw)
    · cases al
  | one rq g =>
    rcases rep with rfl | ⟨_,rfl,al⟩
    · obtain ⟨w,rfl,sp⟩ := returnPair tr h.left g.right
      exact .extra sp g (by simp only [sz] at *; omega) rq
    · have := us (tr al g.right)
      simp only [sz] at *; omega

omit tr in
theorem witness (g : G p u j) (hp : sz u < sz p) :
    ∃ x t f, E x t u ∧ sz t ≤ sz (K u j) ∧ R x (N (K p f)) := by
  cases g with
  | plain e r h =>
    rcases h.split with ⟨_,_,rfl,_,_⟩ | ⟨_,rfl⟩
    · simp only [sz] at hp; omega
    · exact ⟨_,_,_,e,Nat.le_refl _,r⟩
  | diagonal e r => exact ⟨_,_,_,e,Nat.le_refl _,r⟩
  | extra _ e ht r => exact ⟨_,_,_,e,ht,r⟩

end Project

/-- Project a guarded pair through form 0, using its small witness to
construct an extra guard for the projected pair. -/
theorem projectGuard (tr : ∀ {z v c : T}, Alias z v → R v c → R (N z) c)
    (gr : ∀ {u a j : T}, R u a → G a u j → R a (N (K u j)))
    {a v u j : T} (rv : R v a) (ru : R u (K v (K a (N (K u j)))))
    (g : G (K v (K a (N (K u j)))) u j) : R a (N (K u j)) := by
  have hp : sz u < sz (K v (K a (N (K u j)))) := by simp only [sz]; omega
  have rep := repK ru hp
  obtain ⟨x,t,f,h,ht,rx⟩ := Project.witness g hp
  have hu : sz u ≤ sz (K u j) := by simp only [sz]; omega
  have r := Project.toPair h ht hu rep (by simp only [sz]; omega) rx
  obtain ⟨l,rfl⟩ := Project.unarySource h ht hu rep (by simp only [sz]; omega) r
  exact gr (Project.transfer tr rep rv) (Project.buildExtra tr h ht rep r)

end CN17

/-! ### The exceptional pair in a rotation -/

namespace CN17
open CNTree CNTree.T

namespace One

variable {a b c d f h j k l m p q s t v w y z : T}

/- Positive targets and the two ways a source can contain a target. -/

theorem casesB (h : R (B l p t) a) (pa : ¬ un a) :
    t = N a ∨ p = a ∨ ∃ j, a = K (B l p t) j := by
  rcases pairs h pa with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | hk | ⟨_,_,_,eq,_⟩
  · cases eq; exact .inl rfl
  · cases eq; exact .inr (.inl rfl)
  · exact .inr (.inr hk)
  · cases eq

theorem containsOfLarge (h : R m a) (pa : ¬ un a) (lt : sz a < sz m) :
    (∃ l, m = K l a) ∨ ∃ l y, m = B l a y ∧ R l y := by
  rcases pairs h pa with hp | hp | ⟨_,rfl⟩ | ⟨_,_,_,rfl,_,_⟩
  · exact .inl hp
  · exact .inr hp
  · simp only [sz] at lt; omega
  · have := us h; omega

theorem containsOfNonK (h : R m a) (pa : ¬ un a) (nk : ¬ isK a) :
    (∃ l, m = K l a) ∨ ∃ l y, m = B l a y ∧ R l y :=
  containsOfLarge h pa (Nat.lt_of_not_ge (notInto h pa nk))

theorem positiveRight (pa : ¬ un a) : ¬ isK (I p a) := by
  cases a with
  | N => exact (pa trivial).elim
  | _ => exact id

theorem sizePositive (x : T) : 0 < sz x := by
  cases x <;> simp only [sz] <;> omega

/-- Exclusion 1. -/
theorem selfRight (h : R (I t c) c) (pc : ¬ un c) :
    ∃ v, t = I v c ∧ R v c := by
  rcases containsOfLarge h pc (by simp only [sz]; omega) with ⟨_,eq⟩ | ⟨_,_,eq,r⟩
  · cases eq
  · cases eq; exact ⟨_,rfl,r⟩

/- The common small-label argument for exclusions 2 and 5. -/

theorem smallK (e : E (K p a) s t) (hs : sz s < sz a) (ht : sz t < sz a) : False := by
  obtain ⟨r,b,f,last⟩ := descent e (by simp only [sz]; omega)
  have fl := f.le
  have fo := f.out
  cases last with
  | p _ g => have := g.neg_lt; simp only [sz] at *; omega
  | w _ g => cases g
  | h0 | h1 => simp only [sz] at *; omega

theorem smallB (e : E (B p a y) s t) (ha : bin a)
    (hs : sz s < sz a) (ht : sz t < sz a)
    (avoid : ∀ {z w : T}, sz z < sz s → E z a w → False) : False := by
  obtain ⟨r,b,f,last⟩ := descent e (by simp only [sz]; omega)
  have fl := f.le
  have fo := f.out
  cases last with
  | p => omega
  | h0 => simp only [sz] at *; omega
  | w g _ =>
    obtain ⟨_,_,eq,_,u⟩ := g.neg
    cases eq
    exact avoid (by simp only [sz] at fl; omega) u
  | h1 h g =>
    obtain ⟨_,_,rfl,_,u⟩ := g.big (by simp only [sz] at *; omega)
    rcases u.split with ⟨_,_,eq,_,v⟩ | ⟨_,rfl⟩
    · cases eq
      exact avoid (by simp only [sz] at fl; omega) v
    · exact depthEither h (by simp only [sz] at *; omega)
        (by simp only [sz] at *; omega) (.inr ha)

/-- Exclusion 2. -/
theorem smallNonK (h : R m a) (pa : ¬ un a) (nk : ¬ isK a)
    (e : E m s t) (hs : sz s < sz a) (ht : sz t < sz a) : False := by
  have ba : bin a := by
    cases a with
    | leaf => have := sizePositive s; simp only [sz] at hs; omega
    | N => exact (pa trivial).elim
    | I => trivial
  rcases containsOfNonK h pa nk with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩
  · exact smallK e hs ht
  · apply smallB e ba hs ht
    intro z w lz f
    obtain ⟨_,rfl⟩ := f.label (by omega)
    exact nk trivial

/-- Exclusion 5. A unary label forces form P immediately. -/
theorem smallOuterK (h : R m (K (I l d) k)) (e : E m d p)
    (lt : sz p < sz d) : m = I l d ∨ ∃ z, m = N z ∧ Alias z (I l d) := by
  rcases pairs h id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,eq,eq',al⟩
  · exact (smallK e (by simp only [sz]; omega) (by simp only [sz]; omega)).elim
  · exfalso
    rcases negCases d with ⟨_,rfl⟩ | pd
    · obtain ⟨_,_,eq,_,_⟩ := e.neg
      cases eq; simp only [sz] at lt; omega
    apply smallB e trivial (by simp only [sz]; omega) (by simp only [sz]; omega)
    intro z w lz f
    obtain ⟨_,eq⟩ := f.label (by simp only [sz]; omega)
    cases eq
    exact notInto f.left id (positiveRight pd) (by simp only [sz]; omega)
  · cases eq; exact .inl rfl
  · cases eq'; exact .inr ⟨_,eq,al⟩

/-- Exclusion 3. -/
theorem noNegB (h : R d (N (B l d w))) (pw : ¬ un w) : False := by
  cases h with
  | one _ e =>
    exact notInto e.right id (positiveRight pw) (by simp only [sz]; omega)
  | lift _ _ e =>
    have := e.size; simp only [sz] at *; omega
  | guard => exact pw trivial
  | turn al q _ =>
    cases al
    cases q with
    | guard => exact pw trivial
    | one r e =>
      have f := First.oneProjection r e trivial (positiveRight pw) (by simp only [sz]; omega)
      rcases f.split with ⟨_,_,eq,_,_⟩ | ⟨_,eq⟩ <;> cases eq

/-- Exclusion 4. The form 0 step strictly decreases the first source. -/
theorem noBack {v : T} (h : R v d) (q : R (I v d) (N j)) (pd : ¬ un d)
    (nk : ¬ isK d) (lt : sz j < sz d) : False := by
  have vd := Nat.lt_of_not_ge (notInto h pd nk)
  cases q with
  | km => exact pd trivial
  | nn => simp only [sz] at lt; omega
  | lift => exact pd trivial
  | guard r _ _ =>
    exact notInto r id (positiveRight pd) (by simp only [sz] at *; omega)
  | one r e =>
    obtain ⟨_,_,rfl,_,f⟩ := e.big (by omega)
    rcases casesB r pd with eq | rfl | ⟨_,rfl⟩
    · subst_vars
      obtain ⟨_,_,rfl,_,g⟩ := f.neg
      rcases casesB h pd with eq | rfl | ⟨_,rfl⟩
      · subst_vars
        have := g.neg_lt
        simp only [sz] at *; omega
      · omega
      · exact nk trivial
    · omega
    · exact nk trivial
  | zero r =>
    rcases containsOfNonK h pd nk with ⟨_,eq⟩ | ⟨_,_,eq,u⟩
    · cases eq; omega
    · cases eq
      obtain ⟨b,rfl,pb⟩ := selfRight r pd
      exact noBack pb u pd nk lt
termination_by sz v
decreasing_by subst_vars; simp only [sz]; omega

/- Two small-source obstructions shared by the ordinary and exceptional cases. -/

theorem noLargeK (e : E s (K v d) w) (pd : ¬ un d) (lt : sz s ≤ sz d) : False := by
  cases e with
  | p _ g =>
    have := g.size
    simp only [sz] at *; omega
  | w _ g =>
    have := g.unary_lt
    simp only [sz] at *; omega
  | a f _ =>
    cases f with
    | h0 | h1 => simp only [sz] at *; omega
    | h2 | h3 => exact pd trivial

theorem largeSourceBin (r : R p d) (pd : ¬ un d) (lt : sz d < sz p) : bin p := by
  rcases containsOfLarge r pd lt with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ <;> trivial

theorem noSmallAtTarget (r : R p d) (pd : ¬ un d) (lt : sz d < sz p)
    (e : E s p w) (ls : sz s ≤ sz d) : False := by
  rcases containsOfLarge r pd lt with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩
  · exact noLargeK e pd ls
  · obtain ⟨_,eq⟩ := e.label (by omega)
    cases eq
    exact notInto e.left id (positiveRight pd) (by simp only [sz]; omega)

/- Ordinary label d = K(a,c). -/

theorem ordinaryNoAlias (e : E p (N t) (K (N z) c)) (al : Alias b (I l p)) : False := by
  obtain ⟨_,_,rfl,_,f⟩ := e.neg
  rcases f.split with ⟨_,_,eq,_,_⟩ | ⟨_,rfl⟩
  · cases eq
  · cases al

theorem ordinaryOne (e : E p t (K (N z) c)) (lp : sz (K (N z) c) < sz p)
    (r : R q t) (f : E q z (I l p)) : False := by
  have bp := largeSourceBin e.left id lp
  obtain ⟨_,_,rfl,_,g⟩ := f.big (by simp only [sz] at *; omega)
  rcases g.split with ⟨_,_,eq,_,u⟩ | ⟨_,rfl⟩
  · cases eq
    exact noSmallAtTarget e.left id lp u (by simp only [sz]; omega)
  · rcases e.shape with ⟨_,_,_,_,_,st⟩ | ⟨_,rfl⟩
    · exact depthEither r (by simp only [sz] at *; omega)
        (by simp only [sz] at *; omega) (.inr bp)
    · rcases casesB r id with eq | eq | ⟨_,eq⟩
      · cases eq
      · cases eq; exact bp
      · cases eq

theorem ordinaryNeg (r : R (B l p t) (N z)) (e : E p t (K (N z) c))
    (lp : sz (K (N z) c) < sz p) : t = N (N z) := by
  cases r with
  | km => rfl
  | nn | zero => simp only [sz] at *; omega
  | one h f => exact (ordinaryOne e lp h f).elim
  | lift al _ _ => exact (ordinaryNoAlias e al).elim
  | guard h _ _ =>
    exfalso
    rcases negCases t with ⟨_,rfl⟩ | pt
    · rcases repK h (by simp only [sz] at *; omega) with eq | ⟨_,_,al⟩
      · have := congrArg sz eq; simp only [sz] at *; omega
      · exact ordinaryNoAlias e al
    · exact notInto h id (positiveRight pt) (by simp only [sz] at *; omega)

theorem ordinaryEnd (r : R p c) (e : E p (N a) (K a c)) : False := by
  obtain ⟨_,_,rfl,_,f⟩ := e.neg
  rcases f.split with ⟨_,_,eq,_,_⟩ | ⟨_,rfl⟩
  · cases eq
  rcases negCases c with ⟨_,rfl⟩ | pc
  · have g := deepEnd r (by simp only [sz]; omega) trivial
      (by intro _ _ eq; cases eq)
    obtain ⟨_,eq⟩ := g.label (by simp only [sz]; omega)
    cases eq
  · rcases casesB r pc with eq | eq | ⟨_,eq⟩ <;> cases eq

theorem ordinary (r : R p c) (e : E m (K a c) p) (h : R m a)
    (ne : p ≠ a) : False := by
  rcases e.split with ⟨l,t,rfl,_,f⟩ | ⟨_,eq⟩
  · have lp : sz (K a c) < sz p := by
      rcases pairs f.left id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,rfl,eq,al⟩
      · simp only [sz]; omega
      · simp only [sz]; omega
      · cases eq; exact (ne rfl).elim
      · cases eq
        rcases casesB h al.pos with rfl | eq | ⟨_,rfl⟩
        · cases f
        · exact (ne eq).elim
        · exact (al.notK trivial).elim
    have et : t = N a := by
      rcases negCases a with ⟨_,rfl⟩ | pa
      · exact ordinaryNeg h f lp
      · rcases casesB h pa with eq | eq | ⟨_,rfl⟩
        · exact eq
        · exact (ne eq).elim
        · simp only [sz] at lp; omega
    subst t
    exact ordinaryEnd r f
  · cases eq; exact ne rfl

/- Exceptional label, with A or W at the bridge edge E(m,d,p). -/

theorem innerA (e : E (I l (K (B j c t) (N w))) (B j c t) w)
    (nk : ¬ isK (B j c t)) (lt : sz w < sz (B j c t)) : False := by
  obtain ⟨r,b,f,last⟩ := descent e (by simp only [sz]; omega)
  have fl := f.le
  have fo := f.out
  cases last with
  | p _ g =>
    obtain ⟨_,eq⟩ := g.label (by simp only [sz] at *; omega)
    cases eq
    exact notInto g.left id nk (by omega)
  | w _ g =>
    obtain ⟨_,eq,_,_⟩ := g.unary
    cases eq
  | h0 | h1 => simp only [sz] at *; omega

theorem mainA (e : E (I l (K (B j c t) h)) (K (B j c t) h) (B j c t))
    (nk : ¬ isK (B j c t)) (lt : sz h < sz (B j c t)) : False := by
  cases e with
  | p _ g => exact irreflexive g.right
  | a f _ =>
    cases f with
    | h2 _ q =>
      obtain ⟨_,_,eq,_,g⟩ := q.big (by simp only [sz]; omega)
      cases eq
      exact innerA g nk (by simp only [sz] at *; omega)

theorem outerA (u : E a c (K p h)) (r : R p c) (e : E m (K p h) p)
    (q : R m a) : False := by
  rcases u.split with ⟨l,w,rfl,_,f⟩ | ⟨_,rfl⟩
  · rcases negCases w with ⟨k,rfl⟩ | pw
    · -- The two unary labels put N h inside c and c inside p.
      obtain ⟨_,_,eq,_,y⟩ := f.neg
      cases eq
      obtain ⟨_,_,rfl,_,z⟩ := y.neg
      obtain ⟨_,rfl,_,_⟩ := z.unary
      obtain ⟨_,rfl,_⟩ := selfRight r id
      rcases smallOuterK q e (by simp only [sz]; omega) with rfl | ⟨_,rfl,al⟩
      · exact mainA e id (by simp only [sz]; omega)
      · cases al
        have := us e.left; simp only [sz] at this; omega
    · exact smallNonK q id (positiveRight pw) e
        (by simp only [sz]; omega) (by simp only [sz]; omega)
  · rcases repK r (by simp only [sz]; omega) with eq | ⟨_,_,al⟩
    · cases eq
    · cases al

/- Both edges use P. -/

theorem guardBack (r : R d (N (K (I k d) j))) (h : R k (N j))
    (e : E d (N j) (N b)) : False := by
  have lt := e.neg_lt
  obtain ⟨_,_,rfl,_,g⟩ := e.neg
  obtain ⟨_,rfl,_,_⟩ := g.unary
  cases r with
  | one _ f =>
    rcases repK f.right (by simp only [sz]; omega) with eq | ⟨_,eq,_⟩ <;> cases eq
  | guard p _ _ =>
    obtain ⟨_,rfl,q⟩ := selfRight p id
    exact noBack q h id id (by simp only [sz] at *; omega)

theorem bothP (h : R k w) (u : E d w c) (r : R p c)
    (q : R (B l p t) (B k d w)) (e : E p t d) (ne : p ≠ B k d w) : False := by
  rcases casesB q id with rfl | eq | ⟨_,eq⟩
  · obtain ⟨_,_,rfl,_,v⟩ := e.neg
    obtain ⟨_,rfl⟩ := v.greater (by simp only [sz]; omega)
    rcases negCases c with ⟨_,rfl⟩ | pc
    · rcases negCases w with ⟨_,rfl⟩ | pw
      · exact guardBack v.left h u
      · exact noNegB v.left pw
    · have su := u.size
      rcases casesB r pc with eq | eq | ⟨_,eq⟩
      · cases eq
      · cases eq; exact irreflexive u.left
      · cases eq; simp only [sz] at su; omega
  · exact ne eq
  · cases eq; exact irreflexive e.right

/- The bridge uses P, and the exceptional label has c = K(d,k). -/

theorem largerThanK (r : R p (K d k)) (h : R p d) : sz (K d k) < sz p := by
  rcases pairs r id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,rfl,eq,al⟩
  · simp only [sz]; omega
  · simp only [sz]; omega
  · cases eq; exact (irreflexive h).elim
  · cases eq; exact (h.notAlias al).elim

theorem bridgeK (r : R p (K d k)) (e : E p t d) : ∃ f, t = K d f := by
  rcases e.split with ⟨_,_,rfl,_,g⟩ | hk
  · exfalso
    rcases casesB r id with rfl | eq | ⟨_,eq⟩
    · have := g.neg_lt; simp only [sz] at this; omega
    · cases eq
    · cases eq
  · exact hk

theorem positiveEnd (e : E (K (B l p (K d f)) j) (K d k) d)
    (lp : sz (K d k) < sz p) : False := by
  obtain ⟨r,b,fall,last⟩ := descent e (by simp only [sz] at *; omega)
  have fl := fall.le
  cases last with
  | w _ g => cases g
  | p _ g =>
    -- If the last output is K d f, descent has taken at least one step.
    -- Another step would force that output to be smaller than d.
    cases fall with
    | up prev =>
      rcases prev.sizes with ⟨rfl,_⟩ | lt
      · obtain ⟨_,_,eq,_,_⟩ := g.neg
        cases eq
      · simp only [sz] at *; omega
  | h0 =>
    cases fall with
    | up prev =>
      have := prev.le
      simp only [sz] at *; omega
  | h1 h g =>
    obtain ⟨_,_,rfl,_,v⟩ := g.big (by simp only [sz] at *; omega)
    rcases v.split with ⟨_,_,eq,_,_⟩ | ⟨_,rfl⟩
    · cases eq; simp only [sz] at *; omega
    · exact depthI h (by simp only [sz] at *; omega)
        (by simp only [sz] at *; omega) (.inl trivial)

theorem exceptionalK (u : E a (K d k) d) (r : R p (K d k))
    (q : R (B l p t) a) (e : E p t d) (ne : p ≠ a) : False := by
  have lp := largerThanK r e.left
  obtain ⟨_,rfl⟩ := bridgeK r e
  rcases negCases a with ⟨_,rfl⟩ | pa
  · have ld := us u.left
    have g := deepEnd q (by simp only [sz] at *; omega) (largeSourceBin r id lp)
      (by rintro _ _ eq; have := congrArg sz eq; simp only [sz] at *; omega)
    exact noSmallAtTarget r id lp g (by simp only [sz] at *; omega)
  · rcases casesB q pa with eq | eq | ⟨_,rfl⟩
    · cases eq
    · exact ne eq
    · exact positiveEnd u lp

theorem exceptional (u : E a c d) (r : R p c) (e : E m d p) (h : R m a)
    (ne : p ≠ a) : False := by
  rcases e.split with ⟨_,_,rfl,_,f⟩ | ⟨_,rfl⟩
  · rcases u.split with ⟨_,_,rfl,q,g⟩ | ⟨_,rfl⟩
    · exact bothP q g r h f ne
    · exact exceptionalK u r h f ne
  · exact outerA u r e h

/-- In form 1 the two candidate sources of the pair with target c coincide. -/
theorem sourceEq (star : Star a c d) (r : R p c) (e : E m d p) (h : R m a) :
    p = a := by
  apply Classical.byContradiction
  intro ne
  rcases star with rfl | u
  · exact ordinary r e h ne
  · exact exceptional u r e h ne

end One

theorem formOne : FormOne := by
  intro a c d p m star r e h
  obtain rfl := One.sourceEq star r e h
  exact r

end CN17

/-! ### The first cut at an exceptional product -/

namespace CN17
open CNTree CNTree.T

namespace ExcOne

variable {x p z c d v y q o b : T}

/-- A clean bridge that is reachable from N z forces the source to be an alias. -/
theorem diagonal (n : Clean x) (h : R p c) (e : E p z x) (rx : R (N z) x) :
    R (N z) c := by
  obtain rfl := across n rx e.right
  obtain ⟨l,w,rfl,_,f⟩ := e.big (by simp only [sz]; omega)
  rcases f.split with ⟨_,_,eq,_⟩ | ⟨_,rfl⟩
  · cases eq
  · exact transfer (.mk e) h

/-- At a unary left child larger than the target, only km is possible. -/
theorem unaryHead (r : R (I (N v) y) z) (lt : sz z < sz (N v)) : y = N z := by
  cases r with
  | km => rfl
  | kp | nn => simp only [sz] at lt; omega
  | one _ e =>
    have := us e.right
    simp only [sz] at this lt; omega
  | lift a _ _ => cases a
  | guard h _ _ =>
    rcases pairs h id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,_,eq,a⟩
    · simp only [sz] at lt; omega
    · simp only [sz] at lt; omega
    · cases eq; simp only [sz] at lt; omega
    · cases eq; cases a

/-- At a large bridge with binary left child, depth excludes a K label.
The remaining P case identifies the middle tree and exposes its edge. -/
theorem large (h : R p c) (e : E p z (B o b y))
    (hc : sz c < sz (B o b y)) (hz : sz z < sz (B o b y)) :
    b = z ∧ ∃ w, E z y w ∧ E (B o b y) w z := by
  obtain ⟨_,w,rfl,_,f⟩ := e.big (by omega)
  rcases f.split with ⟨_,_,eq,_,g⟩ | ⟨_,rfl⟩
  · cases eq
    exact ⟨rfl,_,g,f⟩
  · exact (depthEither h hc hz (.inl trivial)).elim

theorem noLargeMiddle (h : R p c) (e : E p z (B o b y))
    (lt : sz c < sz (B o b y) ∧ sz z < sz b) : False := by
  have eq := (large h e lt.1 (by simp only [sz]; omega)).1
  exact (Nat.ne_of_lt lt.2) (congrArg sz eq.symm)

/-- At the km bridge a deep unary target would force a large unary
left child and hence the wrong right child. -/
theorem noKm (h : R p c) (e : E p z (K v (N (K (N z) c)))) : False := by
  have rx := e.right
  obtain ⟨l,w,rfl,_,f⟩ := e.big (by simp only [sz]; omega)
  rcases f.split with ⟨_,_,eq,_,u⟩ | ⟨k,rfl⟩
  · cases eq
    have := u.neg_lt
    simp only [sz] at this; omega
  rcases negCases c with ⟨b,rfl⟩ | pos
  · obtain ⟨_,eq⟩ := deepLabel h (by simp only [sz]; omega) trivial
      (by intro _ _ eq; have := congrArg sz eq; simp only [sz] at this; omega)
    have ev := (I.inj eq).1
    subst v
    have := congrArg sz (unaryHead rx (by simp only [sz]; omega))
    simp only [sz] at this; omega
  · rcases pairs h pos with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,eq,_,_⟩
    · cases eq
    · have := congrArg sz (I.inj (I.inj eq).1).2
      simp only [sz] at this; omega
    · have := congrArg sz eq; simp only [sz] at this; omega
    · cases eq

/-- The exceptional Star case, after reducing the source with First.reduce. -/
theorem noExceptional (f : E x (N c) z) (r : R x (N d)) (rd : R (N z) d)
    (lt : sz d < sz c) : False := by
  have hz := us rd
  obtain ⟨l,w,rfl,_,g⟩ := f.neg
  obtain ⟨j,rfl⟩ := g.greater (by simp only [sz] at *; omega)
  cases r with
  | nn | zero => simp only [sz] at *; omega
  | guard h _ _ => exact notInto h id id (by simp only [sz] at *; omega)
  | one h e =>
    rcases e.split with ⟨_,k,rfl,_,u⟩ | ⟨_,rfl⟩
    · cases h with
      | km =>
        obtain ⟨_,_,eq,_,u'⟩ := u.neg
        cases eq
        have := u'.size
        simp only [sz] at *; omega
      | zero =>
        obtain ⟨_,eq,_,hg⟩ := g.unary
        cases eq
        simp only [sz] at hg; omega
    · have := rd.spur.right.1
      omega

/-- The last P case of an R.one bridge with a large left child.
Inversion M forces the inner label above N z. -/
theorem noBOne (h : R p c) (e : E p z (I (B o (K (N z) c) b) y))
    (rq : R q y) (g : E q (K (N z) c) (B o (K (N z) c) b)) : False := by
  obtain ⟨rfl,w,u,f⟩ := large h e (by simp only [sz]; omega) (by simp only [sz]; omega)
  have hm := GuardSize.M (.one rq g) f
  obtain ⟨_,rfl⟩ := u.greater (by simp only [sz] at hm; omega)
  have rw := u.left
  obtain ⟨_,_,rfl,_,t⟩ := g.big (by simp only [sz]; omega)
  rcases t.split with ⟨_,_,eq,_,j⟩ | ⟨_,rfl⟩
  · cases eq
    have := bound2 j
    simp only [sz] at this; omega
  · cases rq with
    | kp | zero => exact notInto rw id id (by simp only [sz]; omega)

theorem one (n : Clean (I v y)) (h : R p c) (e : E p z (I v y))
    (rq : R q y) (g : E q (K (N z) c) v) : R (N z) c := by
  rcases pairs g.right id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,_,eq,a⟩
  · exact (noLargeMiddle h e (by simp only [sz]; omega)).elim
  · exact (noBOne h e rq g).elim
  · cases eq
    obtain rfl := unaryHead e.right (by simp only [sz]; omega)
    exact diagonal n h e .kp
  · cases eq; cases a

end ExcOne

/-- CutOne when the arrow into the clean bridge is exceptional. -/
theorem excOne {x p z c d : T} (n : Clean x) (h : R p c) (e : E p z x)
    (r : R x (N d)) (t : Star (N z) c d) : R (N z) c := by
  rcases t with rfl | f
  · cases r with
    | km => exact (ExcOne.noKm h e).elim
    | nn => exact ExcOne.diagonal n h e .kp
    | zero => exact (ExcOne.noLargeMiddle h e (by simp only [sz]; omega)).elim
    | one rq g => exact ExcOne.one n h e rq g
    | turn a r _ =>
      cases a
      exact (GuardSize.noAliasTarget r).elim
    | lift a _ g =>
      have eq := g.left.spur.eq
      cases eq
      obtain ⟨_,rfl,_,_⟩ := g.unary
      cases a
      exact (ExcOne.noLargeMiddle h e (by simp only [sz]; omega)).elim
    | guard rx _ _ => exact ExcOne.diagonal n h e rx
  · have lt : sz d < sz c := by
      obtain ⟨_,rfl,_⟩ := f.atUnary
      simp only [sz]; omega
    exact (ExcOne.noExceptional (First.reduce h e f) r f.left lt).elim

end CN17

/-! ### The second cut at an exceptional product -/

namespace CN17
open CNTree CNTree.T

namespace ExcTwo17

variable {a b c d g h j l m p s t v w x y z : T}

/- When the middle tree ends in a binary child, a smaller target can
only come from removing a negation on the right child. In form one the
second inversion exposes a large non-K label, or a depth contradiction. -/
theorem smallTarget (r : R (B m (I l (I a b)) t) y)
    (hy : sz y < sz (I l (I a b))) (ht : sz t < sz (I l (I a b)))
    (right : t ≠ N y) : False := by
  rcases negCases y with ⟨f,rfl⟩ | pos
  · cases r with
    | km => exact right rfl
    | nn => simp only [sz] at hy; omega
    | lift al _ _ => cases al
    | guard e _ _ =>
      rcases Double17.largePair e id (by simp only [sz] at hy ⊢; omega) with
        ⟨_,eq⟩ | ⟨_,_,_,_,eq,al⟩
      · cases eq; simp only [sz] at hy; omega
      · cases eq; cases al
    | one h e =>
      obtain ⟨_,_,rfl,_,q⟩ := e.big (by simp only [sz] at hy ⊢; omega)
      rcases q.split with ⟨_,_,eq,_,g⟩ | ⟨_,rfl⟩
      · cases eq
        obtain ⟨_,eq⟩ := g.label (by simp only [sz] at hy ⊢; omega)
        cases eq
      · exact depthEither h (by simp only [sz] at ht ⊢; omega)
          (by simp only [sz] at hy ⊢; omega) (.inr trivial)
  · rcases pairs r pos with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,_,eq,_,_⟩
    · cases eq; exact right rfl
    · cases eq; omega
    · simp only [sz] at hy; omega
    · cases eq

/- A K tree with a large doubly negated left child cannot be the
target of a source whose exceptional label and output are both small. -/
theorem largeNN {n : Nat} (r : R m (K (N (N d)) h)) (e : E m s c)
    (hs : sz s ≤ n) (hc : sz c ≤ n) (hd : n < sz d) : False := by
  cases r with
  | kp =>
    have := e.unary_lt
    simp only [sz] at this; omega
  | turn al r lt =>
    have eq := (R.turn al r lt).spur.eq
    cases eq
    have := e.unary_lt
    simp only [sz] at this; omega
  | km => exact GuardSize.unaryRight e hs hc (by simp only [sz]; omega)
  | zero =>
    obtain ⟨_,_,last,ht,hb⟩ := GuardSize.smallLast e hs hc (by simp only [sz]; omega)
    cases last with
    | p | h0 => simp only [sz] at hb; omega
    | w g f =>
      obtain ⟨_,_,eq,_,u⟩ := g.neg
      cases eq
      obtain ⟨_,eq⟩ := u.label (by simp only [sz] at hb ⊢; omega)
      cases eq
      cases f
    | h1 p q =>
      obtain ⟨_,_,rfl,_,v⟩ := q.big (by simp only [sz] at ht ⊢; omega)
      rcases v.split with ⟨_,_,eq,_,g⟩ | ⟨_,rfl⟩
      · cases eq
        obtain ⟨_,eq⟩ := g.label (by simp only [sz] at ht ⊢; omega)
        cases eq
        exact smallTarget p (by simp only [sz] at ht ⊢; omega)
          (by simp only [sz]; omega)
          (by intro eq; cases eq; simp only [sz] at ht; omega)
      · exact depthEither p (by simp only [sz] at ht ⊢; omega)
          (by simp only [sz] at ht ⊢; omega) (.inr trivial)

theorem largePayload (e : E d (K t a) c) (ha : ¬ un a) (le : sz d ≤ sz a) : False := by
  cases e with
  | p _ f =>
    have := f.size
    simp only [sz] at le this; omega
  | w _ f =>
    have := f.unary_lt
    simp only [sz] at le this; omega
  | a h _ =>
    cases h with
    | h0 | h1 => simp only [sz] at le; omega
    | h2 | h3 => exact ha trivial

/- An exceptional final Star makes a larger than both d and b. The
three possible positive predecessors of a force the bridge to use P,
followed by a K label. An alias predecessor has a forbidden unary label. -/
theorem exceptional (e : E x b v) (r : R v a) (h : R x (N d))
    (f : E a (N b) d) : False := by
  obtain ⟨l,w,rfl,_,g⟩ := f.neg
  have ab := f.neg_lt
  rcases pairs r id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,rfl,eq,al⟩
  · obtain ⟨_,_,rfl,_,u⟩ := e.big (by simp only [sz] at ab ⊢; omega)
    rcases u.split with ⟨_,_,eq,_,q⟩ | ⟨_,rfl⟩
    · cases eq
      have := q.neg_lt
      simp only [sz] at ab this; omega
    · have v := deepEnd h (by simp only [sz]; omega) trivial
        (by rintro _ _ rfl; simp only [sz] at ab; omega)
      exact largePayload v id (by simp only [sz]; omega)
  · obtain ⟨_,_,rfl,_,u⟩ := e.big (by simp only [sz] at ab ⊢; omega)
    rcases u.split with ⟨_,_,eq,_,_⟩ | ⟨_,rfl⟩
    · cases eq; simp only [sz] at ab; omega
    · exact depthI h (by simp only [sz]; omega)
        (by simp only [sz] at ab ⊢; omega) (.inl trivial)
  · cases eq
    obtain ⟨_,_,rfl,_,q⟩ := g.neg
    obtain ⟨_,rfl,_,_⟩ := q.unary
    obtain ⟨_,_,rfl,_,u⟩ := e.big (by simp only [sz]; omega)
    rcases u.split with ⟨_,_,eq,_,p⟩ | ⟨_,rfl⟩
    · cases eq
      obtain ⟨_,eq⟩ := p.label (by simp only [sz]; omega)
      cases eq
    · exact depthI h (by simp only [sz]; omega) (by simp only [sz]; omega) (.inr trivial)
  · cases eq
    exact Double17.aliasNoNeg al g

/- The argument of a unary source is too small to be its label payload. -/
theorem noOwnPayload (e : E (N h) (K c h) c) : False := by
  obtain ⟨_,eq,_,lt⟩ := e.unary
  cases eq
  simp only [sz] at lt; omega

theorem kmOne (e : E m z (I t b)) (r : R m (K (N (N d)) h))
    (f : E b (K (N (N d)) h) (N (N d))) (hz : sz z < sz d) (hb : sz b ≤ sz d) :
    False := by
  rcases e.split with ⟨_,_,rfl,_,u⟩ | ⟨_,rfl⟩
  · cases r with
    | km =>
      obtain ⟨_,_,eq,_,q⟩ := u.neg
      cases eq
      have := q.size
      simp only [sz] at this; omega
    | zero => exact noOwnPayload f
  · exact largeNN r e (Nat.le_refl _) (by simp only [sz]; omega) hz

/- In the K-minus case, a positive target must be b. At a unary
target the large doubly negated child excludes form one. -/
theorem km (r : R v a) (q : E v (N (N (K a (N b)))) b) : R a (N b) := by
  obtain ⟨_,_,rfl,_,f⟩ := q.neg
  obtain ⟨_,rfl⟩ := f.greater (by simp only [sz]; omega)
  rcases negCases a with ⟨z,rfl⟩ | pos
  · cases r with
    | zero => exact .nn
    | one p e => exact (kmOne e p f (by simp only [sz]; omega) (by simp only [sz]; omega)).elim
    | guard p _ _ => exact (notInto p id id (by simp only [sz]; omega)).elim
  · rcases pairs r pos with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,eq,_,_⟩
    · cases eq
    · cases eq; exact .nn
    · have := congrArg sz eq; simp only [sz] at this; omega
    · cases eq

/- The guard inversion of Double17.guardedP, with R v a supplied
directly. Only the first predecessor shape survives. -/
theorem guard (r : R v a) (s : R a (B l v w)) (p : R l w)
    (q : E v w b) : R a (N b) := by
  rcases pairs s id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,_,eq,al⟩
  · rcases Double17.largePair r id (by simp only [sz]; omega) with
      ⟨_,eq⟩ | ⟨_,_,_,rfl,eq,al⟩
    · cases eq; exact .one .nn (.p p q)
    · cases eq; exact .lift al p q
  · rcases Double17.largePair r id (by simp only [sz]; omega) with
      ⟨_,eq⟩ | ⟨_,_,_,rfl,eq,al⟩
    · cases eq
    · cases eq; cases al
  · cases eq
    exact (Double17.noRight r p q).elim
  · cases eq
    exact (Double17.aliasNoNeg al q).elim

/- Extended depth for form one. R v a excludes a as a large
positive non-K tree, giving the side condition of deepLabel. -/
theorem middle (r : R v a) (q : E v w b)
    (s : R (B p (I l v) (K (K a (N b)) j)) w) : False := by
  rcases q.shape with ⟨_,_,rfl,_,_,lt⟩ | ⟨_,rfl⟩
  · rcases negCases w with ⟨_,rfl⟩ | pos
    · obtain ⟨_,eq⟩ := deepLabel s (by simp only [sz] at lt ⊢; omega) trivial
        (by intro _ _ eq; cases eq; exact notInto r id id (by simp only [sz]; omega))
      cases eq
    · rcases pairs s pos with ⟨_,eq⟩ | ⟨_,_,eq,_⟩ | ⟨_,rfl⟩ | ⟨_,_,_,eq,_,_⟩
      · cases eq
      · cases eq; simp only [sz] at lt; omega
      · simp only [sz] at lt; omega
      · cases eq
  · cases s with
    | zero => exact noOwnPayload q

/- When the second exceptional inversion uses P, the left child of
the original source contains d = K a (N b). This rules out the K-plus
case at a K target with left child b. -/
theorem inner (r : R v a) (q : E v w b)
    (s : R (B p (I (I g (K a (N b))) v) t) w)
    (f : E (K a (N b)) v t) : False := by
  rcases f.split with ⟨_,_,eq,_,u⟩ | ⟨_,rfl⟩
  · cases eq
    obtain ⟨_,_,rfl,_,_⟩ := u.neg
    exact notInto r id id (by simp only [sz]; omega)
  rcases q.split with ⟨_,_,eq,_,u⟩ | ⟨_,rfl⟩
  · cases eq
    have h := u.size
    exact smallTarget s (by simp only [sz] at h ⊢; omega)
      (by simp only [sz]; omega) (by intro eq; cases eq)
  · cases s with
    | km =>
      have := bound2 q
      simp only [sz] at this; omega

theorem one (r : R v a) (p : R l w) (q : E v w b)
    (s : R m w) (e : E m (K a (N b)) (I l v)) : False := by
  rcases e.split with ⟨_,_,rfl,_,u⟩ | ⟨_,eq⟩
  · rcases u.split with ⟨_,_,eq,_,f⟩ | ⟨_,rfl⟩
    · cases eq
      exact inner r q s f
    · exact middle r q s
  · cases eq
    exact Double17.noRight r p q

end ExcTwo17

/-- CutTwo with an exceptional bridge at the negated middle argument. -/
theorem excTwo {x b v a d : T} (e : E x b v) (r : R v a) (h : R x (N d))
    (t : Star a (N b) d) : R a (N b) := by
  rcases t with rfl | f
  · rcases e.split with ⟨_,_,rfl,p,q⟩ | ⟨_,rfl⟩
    · cases h with
      | km => exact ExcTwo17.km r q
      | nn => exact (Double17.noRight r p q).elim
      | zero => have := us r; simp only [sz] at this; omega
      | one s f => exact (ExcTwo17.one r p q s f).elim
      | lift al _ _ => exact (Double17.aliasNoNeg al q).elim
      | guard s _ _ => exact ExcTwo17.guard r s p q
    · exact guarded r (.diagonal e h)
  · exact (ExcTwo17.exceptional e r h f).elim

end CN17

/-! ### Rotation of ordinary cuts -/

namespace CN17
open CNTree CNTree.T

namespace OrdinaryBridge

variable {p a c d x z t j v u l b : T}

theorem smallLeft (r : R t (I x c)) (lt : sz t < sz (I x c)) :
    x = t ∨ ∃ z, t = N z ∧ Alias z x := by
  cases c with
  | N _ => exact repK r lt
  | leaf | I => exact (notInto r id id (Nat.le_of_lt lt)).elim

theorem aliasUnary (al : Alias z x) (k : R x (N (K (N t) j))) : False := by
  cases al
  exact GuardSize.noAliasTarget k

/-- A unary left child of a guarded target cannot exceed the source in size. -/
theorem shortUnary (k : R x (N (K (N t) j))) (lt : sz x < sz (N t)) : False := by
  cases k with
  | km | nn | zero => simp only [sz] at lt; omega
  | one _ e =>
    rcases repK e.right (by simp only [sz] at *; omega) with eq | ⟨_,_,al⟩
    · cases eq; simp only [sz] at lt; omega
    · cases al
  | turn al h _ => exact aliasUnary al h
  | lift _ _ e =>
    obtain ⟨_,rfl,_⟩ := e.unary
    simp only [sz] at lt; omega
  | guard r _ _ => have := us r; omega

theorem twoGuard (r : R t (I x c)) (k : R x (N d)) (s : Star (N (K t j)) c d) :
    False := by
  rcases s with rfl | e
  · by_cases lt : sz x < sz (N (K t j))
    · exact shortUnary k lt
    rcases smallLeft r (by simp only [sz] at *; omega) with rfl | ⟨_,_,al⟩
    · simp only [sz] at lt; omega
    · exact aliasUnary al k
  · obtain ⟨_,rfl,lt,_⟩ := e.unary
    exact notInto r id id (by simp only [sz] at *; omega)

theorem pivot (r : R t (I p a)) (lt : sz t < sz (I p a)) (h : R p c) : R t c := by
  rcases smallLeft r lt with rfl | ⟨_,rfl,al⟩
  · exact h
  · exact transfer al h

theorem innerK (h : R p (K (K u j) l)) : sz u < sz p := by
  apply Nat.lt_of_not_ge
  intro lt
  rcases repK h (by simp only [sz]; omega) with eq | ⟨_,_,al⟩
  · cases eq; simp only [sz] at lt; omega
  · exact al.notK trivial

theorem oneGuard (h : R p c) (r : R u (I p a)) (s : Star a c (K u j)) : R a c := by
  rcases s with eq | e
  · cases eq
    exact pivot r (by simp only [sz]; omega) h
  rcases e.split with ⟨_,_,rfl,_,_⟩ | ⟨_,rfl⟩
  · exact (notInto r id id (by simp only [sz]; omega)).elim
  · have lt := innerK h
    have bad := innerK (pivot r (by simp only [sz]; omega) h)
    exact (Nat.lt_irrefl _ bad).elim

/-- For a large target at form zero only the outer K shape is possible. -/
theorem largeTarget (q : R v a) (s : Star a c d) (lt : sz (K v d) < sz c) :
    ∃ j, c = K d j := by
  rcases s with rfl | e
  · simp only [sz] at lt; omega
  rcases e.split with ⟨_,_,rfl,_,f⟩ | alt
  · obtain ⟨_,rfl⟩ := f.greater (by simp only [sz] at lt; omega)
    exact (notInto q id id (by simp only [sz] at *; omega)).elim
  · exact alt

theorem innerNeg (f : E d (N t) (N b)) : sz (N b) < sz d ∧ ¬ isK d := by
  obtain ⟨_,_,rfl,_,g⟩ := f.neg
  obtain ⟨_,rfl,_⟩ := g.unary
  exact ⟨by simp only [sz]; omega,id⟩

/-- With an exceptional star and a unary target, the predecessor of a is
larger than that target and cannot be an alias. -/
theorem exceptionalTarget (q : R v a) (e : E a (N b) d) :
    sz (N b) < sz v ∧ ∀ {z}, Alias z v → False := by
  obtain ⟨l,w,rfl,_,f⟩ := e.neg
  have big : sz (N b) < sz (B l d w) := by
    have := f.size
    simp only [sz] at *; omega
  rcases pairs q id with ⟨_,rfl⟩ | ⟨_,_,rfl,_⟩ | ⟨_,eq⟩ | ⟨_,_,_,_,eq,al⟩
  · exact ⟨by simp only [sz] at *; omega,fun al => al.notK trivial⟩
  · refine ⟨by simp only [sz] at *; omega,?_⟩
    intro z al; cases al
  · cases eq
    obtain ⟨lt,nk⟩ := innerNeg f
    exact ⟨by simp only [sz] at *; omega,fun al => nk (Spur.other al).right.2⟩
  · cases eq
    exact ((innerNeg f).2 (Spur.other al).right.2).elim

/-- In form zero, only forms zero and one of the second inversion need a
rotation. Both keep the same smaller tree v and the same label d. -/
theorem oneZero (proj : Projection) (h : R (K v d) c) (q : R v a) (s : Star a c d)
    (ih : ∀ {x : T}, Arrow x c v → R x (N d) → R a c) : R a c := by
  cases h with
  | km => exact (irreflexive s.right).elim
  | kp =>
    obtain ⟨_,eq⟩ := largeTarget q s (by simp only [sz]; omega)
    have := congrArg sz (I.inj eq).1
    simp only [sz] at this; omega
  | nn =>
    obtain ⟨_,eq⟩ := largeTarget q s (by simp only [sz]; omega)
    cases eq
  | zero r => exact ih (.inl rfl) r
  | one r e => exact ih (.inr ⟨_,rfl,e⟩) r
  | lift al _ f =>
    exfalso
    rcases s with eq | e
    · cases eq
      obtain ⟨_,eq,_⟩ := f.unary
      cases eq
    · exact (exceptionalTarget q e).2 al
  | guard r g _ =>
    rcases s with rfl | e
    · exact proj q r g
    obtain ⟨lt,na⟩ := exceptionalTarget q e
    rcases repK r (by simp only [sz] at *; omega) with eq | ⟨_,_,al⟩
    · cases eq; simp only [sz] at lt; omega
    · exact (na al).elim

end OrdinaryBridge

open OrdinaryBridge in
/-- C1 with an ordinary bridge. The induction hypothesis handles C2 at a
strictly smaller tree, and `fo` supplies the separate form-one argument. -/
theorem ordinaryOne (proj : Projection) (fo : FormOne) {p a c d : T} (h : R p c)
    (k : R (I p a) (N d)) (s : Star a c d)
    (clean : Clean (I p a)) (ih : ∀ {x v : T}, Clean v → sz v < sz (I p a) → Arrow x c v → R v a → R x (N d) → R a c) :
    R a c := by
  cases k with
  | km => have := us s.left; simp only [sz] at this; omega
  | nn =>
    rcases s with eq | e
    · cases eq; exact h
    obtain ⟨_,rfl⟩ := e.greater (by simp only [sz]; omega)
    rcases repK h (by simp only [sz]; omega) with eq | ⟨_,rfl,al⟩
    · have := congrArg sz eq; simp only [sz] at this; omega
    · cases al
  | zero q =>
    exact oneZero proj h q s (fun ax r => ih clean.left.left (by simp only [sz]; omega) ax q r)
  | one r e => exact fo s h e r
  | lift al _ f =>
    rcases s with eq | e
    · cases eq
      rw [f.left.spur.eq]
      exact transfer al h
    · have lt := us e.left
      obtain ⟨_,rfl,_⟩ := f.unary
      simp only [sz] at lt; omega
  | guard r _ _ => exact oneGuard h r s

open OrdinaryBridge in
/-- C2 with an ordinary bridge. Forms zero and one rotate to C1 at x. -/
theorem ordinaryTwo (lo : LargeOut) {x c a d : T} (v : R (I x c) a) (k : R x (N d))
    (s : Star a c d) (ih : ∀ {p : T}, R p c → Arrow p a x → R a c) : R a c := by
  cases v with
  | km => exact .nn
  | kp =>
    rcases s with rfl | e
    · exact lo k
    · exact (noLR e).elim
  | nn =>
    exfalso
    rcases s with rfl | e
    · exact shortUnary k (by simp only [sz]; omega)
    · have := e.unary_lt; simp only [sz] at this; omega
  | zero h => exact ih h (.inl rfl)
  | one h e => exact ih h (.inr ⟨_,rfl,e⟩)
  | lift al _ _ =>
    exfalso
    rcases s with rfl | e
    · exact aliasUnary al k
    · obtain ⟨_,eq,_⟩ := e.unary; cases eq
  | guard r _ _ => exact (twoGuard r k s).elim

end CN17

/-! ### Large outputs and labels -/

namespace CN17
open CNTree CNTree.T

variable {s t c x y z p q a b u v d w g r k l j m f o n : T}

theorem leftNegTarget (h : R (I (N z) c) z) : c = N z := by
  cases h with
  | lift a _ _ => cases a
  | km => rfl
  | one _ e =>
    have := us e.right
    simp only [sz] at this; omega
  | guard r _ _ =>
    rcases OrdinaryBridge.smallLeft r (by simp only [sz]; omega) with eq | ⟨_,_,al⟩
    · have := congrArg sz eq; simp only [sz] at this; omega
    · cases al

theorem largeOut : LargeOut := by
  intro v c k h r
  cases r with
  | one _ e =>
    rcases repK e.right (by simp only [sz]; omega) with eq | ⟨_,_,al⟩
    · have := congrArg sz eq; simp only [sz] at this; omega
    · cases al
  | lift _ _ f =>
    have := f.size
    simp only [sz] at *; omega
  | turn al q _ =>
    have a := al
    cases al
    cases q with
    | one t e =>
      have f := First.projectOne t e trivial (by intro i eq; cases eq)
        (by intro l w eq; have := congrArg sz eq; simp only [sz] at this; omega)
      cases f with
      | p _ e => cases e
    | guard h _ _ =>
      cases h with
      | km => exact .zero (transfer a .nn)
      | zero t => exact .zero t
  | guard h _ _ =>
    have save := h
    cases h with
    | km => exact .zero .nn
    | zero q => exact .zero q
    | one _ f =>
      have eq := leftNegTarget f.right
      rw [eq]; rw [eq] at save; exact save
    | lift a _ _ => cases a
    | guard q _ _ =>
      rcases repK q (by simp only [sz]; omega) with eq | ⟨_,_,a⟩
      · have := congrArg sz eq; simp only [sz] at this; omega
      · cases a

theorem longLabel : LongLabel := by
  intro p a c h r q lt
  cases q with
  | nn | zero => simp only [sz] at *; omega
  | lift _ _ e =>
    have := e.size
    simp only [sz] at *; omega
  | guard t _ _ =>
    rcases OrdinaryBridge.smallLeft t (by simp only [sz]; omega) with rfl | ⟨_,rfl,al⟩
    · exact r
    · exact transfer al r
  | one g e =>
    rcases repK e.right (by simp only [sz] at *; omega) with rfl | ⟨_,rfl,al⟩
    · exact r
    rcases e.split with ⟨_,_,rfl,_,f⟩ | ⟨_,eq⟩
    · cases al; cases g; cases f
    · cases eq; cases al

end CN17

/-! ### Closure under the remaining exception -/

namespace CN17
open CNTree CNTree.T
variable {s t c x y z p q a b u v d w g r k l j m f o n : T}

/-- Rotate the two ordinary cuts. Two rotations strictly decrease the
size of the intermediate tree. The exceptional cuts are independent. -/
theorem cutClean : CutClean := by
  intro p a c d x clean h orig k s
  induction x using (measure sz).wf.induction generalizing p with
  | h x ih =>
    rcases orig with rfl | ⟨z,rfl,e⟩
    · apply ordinaryOne (projectGuard transfer guarded) formOne h k s clean
      intro t v nv lt arrow q f
      rcases arrow with rfl | ⟨b,rfl,e⟩
      · apply ordinaryTwo largeOut q f s
        intro p' r e
        exact ih t (show sz t < sz (I p a) by simp only [sz] at lt ⊢; omega) nv.left r e f
      · exact excTwo e q f s
    · exact excOne clean h e k s

namespace Closure

theorem positive (pos : ¬ un a) (q : R v (N (K a (N d)))) (r : R (I v c) a)
    (e : E (I x a) d (I v c)) : R a c := by
  rcases pairs r pos with ⟨_,eq⟩ | ⟨_,_,eq,h⟩ | ⟨_,rfl⟩ | ⟨_,_,_,eq,_,_⟩
  · cases eq; exact .nn
  · cases eq
    rcases e.split with ⟨_,_,eq,_,f⟩ | ⟨_,rfl⟩
    · cases eq; exact (noLR f).elim
    · exact longLabel h q (by simp only [sz]; omega)
  · exact largeOut q
  · cases eq

theorem small (q : R v (N (K (N z) (N (K (I v c) j))))) :
    (∃ y, v = I (N z) y) ∨ R (N z) v := by
  cases q with
  | one _ e =>
    rcases repK e.right (by simp only [sz]; omega) with eq | ⟨_,_,al⟩
    · rw [← eq]; exact .inl ⟨_,rfl⟩
    · cases al
  | turn a h _ => exact (OrdinaryBridge.aliasUnary a h).elim
  | lift _ _ e => have := e.size; simp only [sz] at this; omega
  | guard r _ _ => exact .inr r

theorem noAlias (h : (∃ y, v = I (N z) y) ∨ R (N z) v)
    (al : Alias b v) : False := by
  rcases h with ⟨_,rfl⟩ | h
  · cases al
  · exact h.notAlias al

theorem unaryLong (n : Clean v) (q : R v (N (K (N z) (N (K (I v c) j)))))
    (r : R (I v c) (N z)) : R (N z) c := by
  have lt : sz (N z) ≤ sz v := Nat.le_of_not_gt (OrdinaryBridge.shortUnary q)
  have h := small q
  cases r with
  | km => exact .nn
  | nn => simp only [sz] at lt; omega
  | zero u =>
    rcases h with ⟨_,eq⟩ | h
    · cases eq; exact u
    · exact h.spur.toR transfer u
  | one u f =>
    apply ExcOne.diagonal n u f
    rcases h with ⟨_,rfl⟩ | h
    · obtain rfl := leftNegTarget f.right
      exact .kp
    · exact h
  | lift a _ _ => exact (noAlias h a).elim
  | guard u _ _ =>
    rcases OrdinaryBridge.smallLeft u (by simp only [sz] at *; omega) with rfl | ⟨_,_,a⟩
    · simp only [sz] at lt; omega
    · exact (noAlias h a).elim

theorem nestedTwo (n : Clean v) (q : R v (N (K a (N d)))) (r : R (I v c) a)
    (e : E (I x a) d (I v c)) : R a c := by
  rcases negCases a with ⟨z,rfl⟩ | pos
  · rcases e.split with ⟨_,_,eq,_,f⟩ | ⟨_,rfl⟩
    · cases eq
      obtain ⟨_,_,eq,_,g⟩ := f.neg
      cases eq
      exact g.right
    · exact unaryLong n q r
  · exact positive pos q r e

theorem nestedThree (n : Clean v) (q : R v (N (K (N z) (N d)))) (r : R (I v c) (N z))
    (h : R x (N d)) (e : E x z u) (f : E u d (I v c)) : R (N z) c := by
  have lt : sz (N z) ≤ sz v := Nat.le_of_not_gt (OrdinaryBridge.shortUnary q)
  rcases f.shape with ⟨_,_,rfl,_,_,sd⟩ | ⟨_,rfl⟩
  · obtain ⟨_,_,rfl,_,g⟩ := e.big (by simp only [sz] at *; omega)
    rcases g.split with ⟨_,_,eq,_⟩ | ⟨_,rfl⟩
    · cases eq; simp only [sz] at lt; omega
    · exact (depthI h sd (by simp only [sz] at *; omega) (.inl trivial)).elim
  · exact unaryLong n q r

end Closure

theorem ordinaryClean : OrdinaryClean := by
  intro v a c d n q e
  cases e with
  | p r f => exact cutClean n r (.inl rfl) q (.inr f)
  | w f h =>
    obtain ⟨_,rfl,_⟩ := h.atUnary
    exact (ExcOne.noExceptional f q h.left (by simp only [sz]; omega)).elim
  | a h r =>
    cases h with
    | h0 h => exact cutClean n h (.inl rfl) q (.inl rfl)
    | h1 h e => exact cutClean n h (.inr ⟨_,rfl,e⟩) q (.inl rfl)
    | h2 _ e => exact Closure.nestedTwo n q r e
    | h3 h e f => exact Closure.nestedThree n q r h e f

end CN17

/-! ### Verification of the operations -/

namespace CN17
open CNTree CNTree.T

noncomputable abbrev op := useRule E

theorem act {s t c : T} (h : E s t c) : op s (N t) = c :=
  applyRule (E := E) functional h

theorem edge (p q : T) : R (op p (N q)) q := by
  rcases how E p (N q) with h | ⟨r,e,f⟩
  · rw [show op p (N q) = _ from h]
    exact .km
  · cases e; exact f.right

theorem step {x y : T} (nx : Clean x) (ny : Clean y) (h : R x y) (c : T) :
    op (op (op x c) y) (N (op c (N y))) = c := by
  rcases how E c (N y) with t | ⟨r,eq,f⟩
  · rw [show op c (N y) = K c y from t]
    apply act
    rcases how E x c with a | ⟨z,rfl,g⟩
    · rw [show op x c = I x c from a]
      rcases how E (I x c) y with b | ⟨d,rfl,e⟩
      · rw [show op (I x c) y = I (I x c) y from b]
        exact .a (.h0 h) (.zero h)
      · exact .a (.h2 h e) (ordinaryClean nx h e)
    · rcases how E (op x (N z)) y with b | ⟨d,rfl,e⟩
      · rw [show op (op x (N z)) y = I (op x (N z)) y from b]
        exact .a (.h1 h g) (.one h g)
      · exact .a (.h3 h g e) (double functional guarded h g e)
  · cases eq
    apply act
    rcases how E x c with a | ⟨z,rfl,g⟩
    · rw [show op x c = I x c from a]
      rcases how E (I x c) y with b | ⟨d,rfl,e⟩
      · rw [show op (I x c) y = I (I x c) y from b]
        exact .p h f
      · exact (second h e f).elim
    · obtain ⟨eq',j⟩ := first ny h g f
      change op (N z) (N y) = D z at eq'
      change E (N z) y (op (N z) (N y)) at f
      rw [eq'] at f ⊢
      have ny' : ∀ t, y ≠ N t := by
        obtain ⟨_,eq,_⟩ := f.atUnary
        intro t he; rw [he] at eq; cases eq
      have a : op (op x (N z)) y = I (op x (N z)) y :=
        normal (E:=E) (fun t _ eq _ => ny' t eq)
      rw [a]
      exact .w j f

abbrev Carrier := {s : T // Clean s}

def neg (a : Carrier) : Carrier := ⟨N a.val,a.property⟩
noncomputable def imp (a b : Carrier) : Carrier :=
  ⟨op a.val b.val,Clean.use _ _ a.property b.property⟩

theorem bad : ∃ a : Carrier, neg (neg a) ≠ a := by
  refine ⟨⟨leaf,trivial⟩,?_⟩
  intro h
  have := congrArg Subtype.val h
  cases this

theorem law (p q r : Carrier) :
    imp (imp (imp (imp p (neg q)) r) q) (neg (imp r (neg q))) = r := by
  apply Subtype.ext
  exact step (Clean.use _ _ p.property (neg q).property) q.property (edge _ _) r.val

end CN17

/-! ## Exclusion of every representative -/

namespace OMA.S_boolean_identity_implies_not_16.CNFinite

theorem no0 : ¬ Basis (row 0) 0 :=
  refute CN0.N CN0.C CN0.bad (fun v => CN0.law (v 1) (v 0) (v 2))

theorem no1 : ¬ Basis (row 1) 0 :=
  refute CN1.N CN1.C CN1.bad (fun v => CN1.law (v 1) (v 0) (v 2))

theorem no2 : ¬ Basis (row 2) 0 :=
  refute CNTree.T.N CN2.C CNTree.bad (fun v => CN2.law (v 1) (v 2) (v 0))

theorem no3 : ¬ Basis (row 3) 0 :=
  refute CNTree.T.N CN3.C CNTree.bad (fun v => CN3.law (v 1) (v 2) (v 0))

theorem no4 : ¬ Basis (row 4) 0 :=
  refute CN4.N CN4.C CN4.bad (fun v => CN4.law (v 1) (v 0) (v 2))

theorem no5 : ¬ Basis (row 5) 0 :=
  refute CNTree.T.N CN5.C CNTree.bad (fun v => CN5.law (v 2) (v 1) (v 0))

theorem no6 : ¬ Basis (row 6) 0 :=
  refute CNTree.T.N CN6.C CNTree.bad (fun v => CN6.law (v 1) (v 0) (v 2))

theorem no7 : ¬ Basis (row 7) 0 :=
  refute CNTree.T.N (CN78.C false) CNTree.bad (fun v => CN78.law7 (v 1) (v 0) (v 2))

theorem no9 : ¬ Basis (row 9) 0 :=
  refute CNTree.T.N CN9.C CNTree.bad (fun v => CN9.law (v 1) (v 2) (v 0))

theorem no11 : ¬ Basis (row 11) 0 :=
  refute CN11.N CN11.C CN11.bad (fun v => CN11.law (v 1) (v 2) (v 0))

theorem no12 : ¬ Basis (row 12) 0 :=
  refute CN12.N CN12.C CN12.bad (fun v => CN12.law (v 1) (v 0) (v 2))

theorem no18 : ¬ Basis (row 18) 0 :=
  refute CN18.N CN18.C CN18.bad (fun v => CN18.law (v 1) (v 2) (v 0))

theorem no19 : ¬ Basis (row 19) 0 :=
  refute CN19.N CN19.C CN19.bad (fun v => CN19.law (v 1) (v 0) (v 2))

theorem no20 : ¬ Basis (row 20) 0 :=
  refute CN20.N CN20.C CN20.bad (fun v => CN20.law (v 1) (v 0) (v 2))

theorem no17 : ¬ Basis (row 17) 0 :=
  refute CN17.neg CN17.imp CN17.bad (fun v => CN17.law (v 1) (v 2) (v 0))

end OMA.S_boolean_identity_implies_not_16.CNFinite

open OMA.S_boolean_identity_implies_not_16.CNFinite in
theorem OMA.disproof : ¬ (type_of% @OMA.S_boolean_identity_implies_not_16.main) := by
  exact closeCases no0 no1 no2 no3 no4 no5 no6 no7 no9 no11 no12 no17 no18 no19 no20
