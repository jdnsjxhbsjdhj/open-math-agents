import OMAStatements.S_arxiv_2406_04132

/-!
# 周期刚性猜想的反例

本文件改编自 Wentao Li 与 GPT-6.2 Astra (OpenAI) 的 Lean 形式化
“A non-virtually-free group with decidable domino problem”, arXiv:2612.07733,
v1.0.0, https://github.com/VictorLiwentao/ballier-stein-domino
commit 5f3ce24677e0e795e9d90960bc385214322f0c6f, Apache-2.0.
将相关模块合并为单个文件，省去判定算法的最终接口与虚自由群结论，
在末尾将有限商着色转为本题的周期点，并排除两种有限指数子群。
-/

/- BallierSteinRecode -/
namespace BallierStein.Recode

abbrev Rules (L A : Type*) := List (List (List L × A))

variable {L A G : Type*}

def evalWord [Monoid G] (mark : L → G) : List L → G
  | [] => 1
  | l :: w => mark l * evalWord mark w

/-- A rule is a forbidden conjunction. Consequently an empty rule forbids every
configuration and contradictory labels at one group element forbid none. -/
def Legal [Monoid G] (mark : L → G) (D : Rules L A) (x : G → A) : Prop :=
  ∀ g, ∀ r ∈ D, ¬ ∀ e ∈ r, x (g * evalWord mark e.1) = e.2

theorem map_evalWord {H : Type*} [Monoid G] [Monoid H] (f : G →* H)
    (m : L → G) (w : List L) : f (evalWord m w) = evalWord (f ∘ m) w := by
  induction w with
  | nil => exact f.map_one
  | cons l w ih => simp only [evalWord,map_mul,ih,Function.comp_apply]

theorem legal_pullback {H : Type*} [Monoid G] [Monoid H] (f : G →* H)
    (m : L → G) (D : Rules L A) (x : H → A) (h : Legal (f ∘ m) D x) :
    Legal m D (x ∘ f) := by
  intro g r hr all
  apply h (f g) r hr
  intro e he
  simpa only [Function.comp_apply,map_mul,map_evalWord] using all e he

/-- Tails of every offset used by the rules, together with the center. -/
def tails : List L → List (List L)
  | [] => [[]]
  | l :: w => (l :: w) :: tails w

private theorem self_mem_tails (w : List L) : w ∈ tails w := by cases w <;> simp [tails]

private theorem tail_mem_tails {l : L} {u w : List L} (h : l::u ∈ tails w) :
    u ∈ tails w := by
  induction w with
  | nil => simp [tails] at h
  | cons k w ih =>
    simp only [tails,List.mem_cons] at h ⊢
    rcases h with eq | ht
    · cases eq; exact Or.inr (self_mem_tails _)
    · exact Or.inr (ih ht)

def window [DecidableEq L] (D : Rules L A) : Finset (List L) :=
  insert [] ((D.flatMap (fun r => r.flatMap (fun e => tails e.1))).toFinset)

theorem empty_mem_window [DecidableEq L] (D : Rules L A) : [] ∈ window D := Finset.mem_insert_self ..

theorem offset_mem_window [DecidableEq L] {D : Rules L A} {r e}
    (hr : r∈D) (he : e∈r) : e.1 ∈ window D := by
  apply Finset.mem_insert_of_mem
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨e,he,self_mem_tails _⟩⟩

theorem tail_mem_window [DecidableEq L] {D : Rules L A} {l : L} {w : List L}
    (h : l::w ∈ window D) : w ∈ window D := by
  rcases Finset.mem_insert.mp h with bad|h
  · cases bad
  obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  obtain ⟨e,he,hh⟩ := List.mem_flatMap.mp hs
  apply Finset.mem_insert_of_mem
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨e,he,tail_mem_tails hh⟩⟩)

variable [DecidableEq L]

abbrev Block (D : Rules L A) := (w : ↥(window D)) → A

def CenterOK (D : Rules L A) (b : Block D) : Prop :=
  ∀ (r) (hr : r∈D), ¬ ∀ (e) (he : e∈r), b ⟨e.1,offset_mem_window hr he⟩ = e.2

def EdgeOK (D : Rules L A) (l : L) (b c : Block D) : Prop :=
  ∀ w : ↥(window D), ∀ h : l::w.val ∈ window D, b ⟨l::w.val,h⟩ = c w

/-- Both tables in the output nearest-neighbor presentation are computable. -/
instance [DecidableEq A] (D : Rules L A) (b : Block D) : Decidable (CenterOK D b) := by
  let P := ∀ r : ↥D.toFinset, ¬ ∀ e : ↥r.val.toFinset,
    b ⟨e.val.1,offset_mem_window (List.mem_toFinset.mp r.property)
      (List.mem_toFinset.mp e.property)⟩ = e.val.2
  have h : P ↔ CenterOK D b := by
    constructor
    · intro ok r hr all
      exact ok ⟨r,List.mem_toFinset.mpr hr⟩ fun e =>
        all e.val (List.mem_toFinset.mp e.property)
    · intro ok r all
      exact ok r.val (List.mem_toFinset.mp r.property) fun e he =>
        all ⟨e,List.mem_toFinset.mpr he⟩
  exact decidable_of_iff P h

instance [DecidableEq A] (D : Rules L A) (l : L) (b c : Block D) : Decidable (EdgeOK D l b c) := by
  unfold EdgeOK
  infer_instance

def NearestLegal [Monoid G] (mark : L → G) (D : Rules L A) (y : G → Block D) : Prop :=
  (∀ g, CenterOK D (y g)) ∧ ∀ g l, EdgeOK D l (y g) (y (g * mark l))

def encode [Monoid G] (mark : L → G) (D : Rules L A) (x : G → A) : G → Block D :=
  fun g w => x (g * evalWord mark w.val)

def decode (D : Rules L A) (y : G → Block D) : G → A :=
  fun g => y g ⟨[],empty_mem_window D⟩

theorem encode_legal [Monoid G] {m : L → G} {D : Rules L A} {x : G → A} (h : Legal m D x) :
    NearestLegal m D (encode m D x) := by
  refine ⟨fun g r hr => h g r hr,?_⟩
  intro g l w _
  simp only [encode,evalWord,mul_assoc]

theorem decode_encode [Monoid G] (m : L → G) (D : Rules L A) (x : G → A) :
    decode D (encode m D x) = x := by funext g; simp [decode,encode,evalWord]

/-- Following the first letter of the word moves one step to the neighboring
block. Induction gives agreement even when distinct words denote the same site. -/
theorem block_agreement [Monoid G] {m : L → G} {D : Rules L A} {y : G → Block D}
    (h : ∀ g l, EdgeOK D l (y g) (y (g*m l))) (g : G) (w : List L) (hw : w∈window D) :
    y g ⟨w,hw⟩ = decode D y (g * evalWord m w) := by
  induction w generalizing g with
  | nil => simp [decode,evalWord]
  | cons l w ih =>
    rw [h g l ⟨w,tail_mem_window hw⟩ hw]
    simpa only [evalWord,mul_assoc] using ih (g*m l) (tail_mem_window hw)

theorem decode_legal [Monoid G] {m : L → G} {D : Rules L A} {y : G → Block D}
    (h : NearestLegal m D y) : Legal m D (decode D y) := by
  intro g r hr all
  apply h.1 g r hr
  intro e he
  exact (block_agreement h.2 g e.1 (offset_mem_window hr he)).trans (all e he)

theorem recode_iff [Monoid G] (m : L → G) (D : Rules L A) :
    (∃ x, Legal m D x) ↔ ∃ y, NearestLegal m D y := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨_,encode_legal h⟩
  · rintro ⟨y,h⟩; exact ⟨_,decode_legal h⟩

end BallierStein.Recode

/- BallierSteinBalance -/
/-! Exact rational feasibility for the finite cylinder and matching systems of
Ballier–Stein. A constraint is an affine form required to be nonnegative. -/
namespace BallierStein.Balance

structure Form (n : ℕ) where
  constant : ℚ
  coeff : Fin n → ℚ
  deriving DecidableEq

def ofCoeffs (n : ℕ) (coeff : Fin n → ℚ) (constant : ℚ) : Form n :=
  ⟨constant, coeff⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def eval {n : ℕ} (p : Form n) (x : Fin n → K) : K :=
  p.constant + ∑ i, (p.coeff i : K) * x i

def Satisfies {n : ℕ} (sys : List (Form n)) (x : Fin n → K) : Prop :=
  ∀ p ∈ sys, 0 ≤ eval p x

def Feasible (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (sys : List (Form n)) : Prop := ∃ x : Fin n → K, Satisfies sys x

def tail {n : ℕ} (p : Form (n+1)) : Form n := ⟨p.constant, fun i => p.coeff i.succ⟩

def scaled {n : ℕ} (a : ℚ) (p : Form n) : Form n :=
  ⟨a * p.constant, fun i => a * p.coeff i⟩

def difference {n : ℕ} (p r : Form n) : Form n :=
  ⟨p.constant - r.constant, fun i => p.coeff i - r.coeff i⟩

def boundary {n : ℕ} (p : Form (n+1)) : Form n := scaled (-(p.coeff 0)⁻¹) (tail p)

theorem eval_scaled {n : ℕ} (a : ℚ) (p : Form n) (x : Fin n → K) :
    eval (scaled a p) x = (a : K) * eval p x := by
  simp [eval, scaled, mul_assoc, mul_add, Finset.mul_sum]

theorem eval_difference {n : ℕ} (p r : Form n) (x : Fin n → K) :
    eval (difference p r) x = eval p x - eval r x := by
  simp [eval, difference, sub_mul, Finset.sum_sub_distrib]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_tail {n : ℕ} (p : Form (n+1)) (x : Fin (n+1) → K) :
    eval p x = (p.coeff 0 : K) * x 0 + eval (tail p) (fun i => x i.succ) := by
  simp only [eval, tail, Fin.sum_univ_succ (fun i => (p.coeff i : K)*x i)]
  ring

theorem eval_boundary {n : ℕ} (p : Form (n+1)) (x : Fin n → K) :
    eval (boundary p) x = -(eval (tail p) x) / (p.coeff 0 : K) := by
  simp [boundary, eval_scaled, div_eq_mul_inv, mul_comm]

omit [IsStrictOrderedRing K] in
private theorem zero_iff {n} (p : Form (n+1)) (h : p.coeff 0 = 0) (x : Fin (n+1) → K) :
    0 ≤ eval p x ↔ 0 ≤ eval (tail p) (fun i => x i.succ) := by simp [eval_tail p x,h]

private theorem lower_iff {n} (p : Form (n+1)) (h : 0 < p.coeff 0) (x : Fin (n+1) → K) :
    0 ≤ eval p x ↔ eval (boundary p) (fun i => x i.succ) ≤ x 0 := by
  rw [eval_tail,eval_boundary,div_le_iff₀ (show 0 < (p.coeff 0 : K) by exact_mod_cast h)]
  constructor <;> intro h' <;> linarith only [h']

private theorem upper_iff {n} (p : Form (n+1)) (h : p.coeff 0 < 0) (x : Fin (n+1) → K) :
    0 ≤ eval p x ↔ x 0 ≤ eval (boundary p) (fun i => x i.succ) := by
  rw [eval_tail,eval_boundary,le_div_iff_of_neg (show (p.coeff 0 : K) < 0 by exact_mod_cast h)]
  constructor <;> intro h' <;> linarith only [h']

def flat {n} (sys : List (Form (n+1))) := sys.filter (fun p => decide (p.coeff 0=0))
def lower {n} (sys : List (Form (n+1))) := sys.filter (fun p => decide (0<p.coeff 0))
def upper {n} (sys : List (Form (n+1))) := sys.filter (fun p => decide (p.coeff 0<0))

def eliminate {n} (sys : List (Form (n+1))) : List (Form n) :=
  (flat sys).map tail ++ (lower sys).flatMap (fun p =>
    (upper sys).map (fun r => difference (boundary r) (boundary p)))

private theorem projected {n} (sys : List (Form (n+1))) (y : Fin n → K) :
    Satisfies (eliminate sys) y ↔
    (∀ p ∈ flat sys, 0 ≤ eval (tail p) y) ∧
    (∀ p ∈ lower sys, ∀ r ∈ upper sys, eval (boundary p) y ≤ eval (boundary r) y) := by
  simp only [Satisfies,eliminate,List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · intro h
    exact ⟨fun p hp => h _ (Or.inl ⟨p,hp,rfl⟩),
      fun p hp r hr => sub_nonneg.mp (eval_difference _ _ y ▸ h _ (Or.inr ⟨p,hp,r,hr,rfl⟩))⟩
  · rintro ⟨hz,hp⟩ _ (⟨p,h,rfl⟩ | ⟨p,h,r,hr,rfl⟩)
    · exact hz p h
    · rw [eval_difference]; exact sub_nonneg.mpr (hp p h r hr)

def pick (L U : Finset K) : K :=
  if h : L.Nonempty then L.max' h else if j : U.Nonempty then U.min' j else 0

omit [IsStrictOrderedRing K] in
private theorem pick_bounds (L U : Finset K) (cross : ∀ x∈L, ∀ y∈U,x≤y) :
    (∀ x∈L,x≤pick L U) ∧ (∀ y∈U,pick L U≤y) := by
  by_cases h : L.Nonempty
  · simp only [pick,dif_pos h]
    exact ⟨fun x hx => L.le_max' x hx, cross _ (L.max'_mem h)⟩
  · refine ⟨fun x hx => False.elim (h ⟨x,hx⟩),?_⟩
    intro y hy
    have j : U.Nonempty := ⟨y,hy⟩
    simpa [pick,h,j] using U.min'_le y hy

def extend {n} (sys : List (Form (n+1))) (y : Fin n → K) : Fin (n+1) → K :=
  Fin.cons (pick ((lower sys).map (fun p => eval (boundary p) y)).toFinset
    ((upper sys).map (fun p => eval (boundary p) y)).toFinset) y

theorem extend_correct {n} (sys : List (Form (n+1))) (y : Fin n → K)
    (h : Satisfies (eliminate sys) y) : Satisfies sys (extend sys y) := by
  obtain ⟨hz,hp⟩ := (projected sys y).mp h
  let v := fun (p : Form (n+1)) => eval (boundary p) y
  let L := ((lower sys).map v).toFinset
  let U := ((upper sys).map v).toFinset
  have cross : ∀ x∈L, ∀ z∈U, x≤z := by
    intro x hx z hzz
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzz)
    exact hp _ pm _ rm
  obtain ⟨left,right⟩ := pick_bounds L U cross
  intro p pm
  rcases lt_trichotomy (p.coeff 0) 0 with neg|eq|pos
  · apply (upper_iff _ neg _).mpr
    change pick L U ≤ v p
    apply right
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,by simp [upper,pm,neg],rfl⟩)
  · apply (zero_iff _ eq _).mpr
    exact hz p (by simp [flat,pm,eq])
  · apply (lower_iff _ pos _).mpr
    change v p ≤ pick L U
    apply left
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,by simp [lower,pm,pos],rfl⟩)

theorem eliminate_correct {n} (sys : List (Form (n+1))) (x : Fin (n+1) → K)
    (h : Satisfies sys x) : Satisfies (eliminate sys) (fun i => x i.succ) := by
  apply (projected _ _).mpr
  constructor
  · intro p hp
    simp [flat] at hp
    exact (zero_iff p hp.2 x).mp (h p hp.1)
  · intro p hp r hr
    simp [lower] at hp
    simp [upper] at hr
    exact ((lower_iff p hp.2 x).mp (h p hp.1)).trans ((upper_iff r hr.2 x).mp (h r hr.1))

/-- If both signs force the same boundary, substituting it avoids forming every
pair of upper and lower bounds. This occurs for the marginal equations. -/
def fixedProjection {n} (sys : List (Form (n+1))) (b : Form n) : List (Form n) :=
  (flat sys).map tail ++ (lower sys).map (fun p => difference b (boundary p)) ++
    (upper sys).map (fun r => difference (boundary r) b)

private theorem fixedProjection_correct {n} (sys : List (Form (n+1))) (b : Form n)
    (lb : b ∈ (lower sys).map boundary) (ub : b ∈ (upper sys).map boundary) (y : Fin n → K) :
    Satisfies (fixedProjection sys b) y ↔ Satisfies (eliminate sys) y := by
  rw [projected]
  obtain ⟨l,hl,elb⟩ := List.mem_map.mp lb
  obtain ⟨u,hu,eub⟩ := List.mem_map.mp ub
  simp only [fixedProjection,Satisfies,List.mem_append,List.mem_map]
  constructor
  · intro h
    refine ⟨fun p hp => h _ (Or.inl (Or.inl ⟨p,hp,rfl⟩)),?_⟩
    intro p hp r hr
    exact (sub_nonneg.mp ((eval_difference _ _ y) ▸ h _ (Or.inl (Or.inr ⟨p,hp,rfl⟩)))).trans
      (sub_nonneg.mp ((eval_difference _ _ y) ▸ h _ (Or.inr ⟨r,hr,rfl⟩)))
  · rintro ⟨hz,hp⟩ _ ((⟨p,h,rfl⟩|⟨p,h,rfl⟩)|⟨r,h,rfl⟩)
    · exact hz p h
    · rw [eval_difference, ←eub]
      exact sub_nonneg.mpr (hp _ h u hu)
    · rw [eval_difference, ←elb]
      exact sub_nonneg.mpr (hp l hl _ h)

/-- Materialize coefficients so back-substitution and the next projection share
their values rather than evaluating nested closures repeatedly. -/
def materialize {n} (p : Form n) : Form n :=
  let v := Vector.ofFn p.coeff
  ⟨p.constant, fun i => v[i.val]⟩

@[simp] theorem materialize_eq {n} (p : Form n) : materialize p = p := by
  cases p
  simp [materialize]

/-- Deduplicate each projection and substitute any known equality first. -/
def compactProjection {n} (sys : List (Form (n+1))) :=
  let l := (lower sys).map boundary
  let u := (upper sys).map boundary
  (match l.find? (fun p => decide (p ∈ u)) with
    | some b => fixedProjection sys b
    | none => eliminate sys).map materialize |>.eraseDups

omit [IsStrictOrderedRing K] in
private theorem sat_eraseDups {n} (s : List (Form n)) (y : Fin n → K) :
    Satisfies s.eraseDups y ↔ Satisfies s y := by simp [Satisfies]

theorem compactProjection_correct {n} (sys : List (Form (n+1))) (y : Fin n → K) :
    Satisfies (compactProjection sys) y ↔ Satisfies (eliminate sys) y := by
  unfold compactProjection
  simp only [sat_eraseDups]
  have hmap (l : List (Form n)) : l.map materialize = l := by induction l <;> simp [*]
  rw [hmap]
  split
  next b h =>
    exact fixedProjection_correct _ _ (List.mem_of_find?_eq_some h)
      (of_decide_eq_true (List.find?_some (p := fun p => decide (p ∈ (upper sys).map boundary)) h)) _
  next => rfl

def readPoint {n} (v : Vector ℚ n) (i : Fin n) := v[i.val]

/-- Store each reconstructed rational point so the next substitution shares
its coordinates. -/
def solveVector : {n : ℕ} → List (Form n) → Option (Vector ℚ n)
  | 0, sys => if sys.all (fun p => decide (0 ≤ p.constant)) then some #v[] else none
  | _+1, sys => (solveVector (compactProjection sys)).map fun y =>
    Vector.ofFn (extend sys (readPoint y))

/-- Fourier–Motzkin elimination, returning rational values for every variable
when feasible. All data operations use executable rational arithmetic. -/
def solve {n} (sys : List (Form n)) : Option (Fin n → ℚ) := (solveVector sys).map readPoint

private theorem solve_zero (sys : List (Form 0)) :
    solve sys = if sys.all (fun p => decide (0 ≤ p.constant)) then some Fin.elim0 else none := by
  simp only [solve,solveVector]
  split
  · apply congrArg some
    exact Subsingleton.elim _ _
  · rfl

private theorem solve_succ {n} (sys : List (Form (n+1))) :
    solve sys = (solve (compactProjection sys)).map (extend sys) := by
  simp only [solve,solveVector,Option.map_map]
  congr 1
  funext x i
  simp [readPoint]

theorem solve_sound : ∀ {n} (sys : List (Form n)) (x : Fin n → ℚ),
    solve sys = some x → Satisfies sys x := by
  intro n
  induction n with
  | zero =>
    intro sys x h p hp
    simp only [solve_zero] at h
    split at h
    next ok =>
      have c := List.all_eq_true.mp ok p hp
      simpa [eval] using (of_decide_eq_true c : 0 ≤ p.constant)
    next => contradiction
  | succ n ih =>
    intro sys x h
    simp only [solve_succ,Option.map_eq_some_iff] at h
    obtain ⟨y,hy,rfl⟩ := h
    exact extend_correct sys y ((compactProjection_correct _ _).mp (ih _ _ hy))

theorem solve_complete {n} (sys : List (Form n)) (h : Feasible K sys) : (solve sys).isSome := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := h
    have all : sys.all (fun p => decide (0≤p.constant)) := by
      apply List.all_eq_true.mpr
      intro p hp
      have z : (0:K)≤p.constant := by simpa [eval] using hx p hp
      exact decide_eq_true (by exact_mod_cast z)
    simp [solve_zero,all]
  | succ n ih =>
    obtain ⟨x,hx⟩ := h
    simpa [solve_succ] using ih (compactProjection sys) ⟨_,(compactProjection_correct _ _).mpr (eliminate_correct sys x hx)⟩

theorem solve_correct {n} (sys : List (Form n)) : (solve sys).isSome ↔ Feasible K sys := by
  refine ⟨?_,solve_complete sys⟩
  intro h
  cases eq : solve sys with
  | none => simp [eq] at h
  | some x =>
    refine ⟨fun i => (x i : K),?_⟩
    intro p hp
    have ok := solve_sound sys x eq p hp
    unfold eval at ok ⊢
    have castOk : (0:K) ≤ ((p.constant + ∑ i,p.coeff i*x i : ℚ) : K) := by exact_mod_cast ok
    change 0 ≤ (Rat.castHom K) (p.constant + ∑ i,p.coeff i*x i) at castOk
    simpa only [map_add,map_sum,map_mul,Rat.coe_castHom] using castOk

end BallierStein.Balance

/- BallierSteinWeights -/
namespace BallierStein.Balance
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def constForm (n : ℕ) (c : ℚ) : Form n := ⟨c,fun _ => 0⟩
def variableForm {n : ℕ} (i : Fin n) : Form n := ⟨0,fun j => if i=j then 1 else 0⟩
def sumForms {n : ℕ} {B : Type*} [Fintype B] (f : B → Form n) : Form n :=
  ⟨∑ i,(f i).constant,fun j => ∑ i,(f i).coeff j⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem eval_const {n} (c : ℚ) (x : Fin n → F) : eval (constForm n c) x = c := by
  simp [eval,constForm]
omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem eval_variable {n} (i : Fin n) (x : Fin n → F) : eval (variableForm i) x = x i := by
  unfold eval variableForm
  simp only [Rat.cast_zero,zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne; simp [Ne.symm ne]
  · simp
@[simp] theorem eval_sumForms {n} {B : Type*} [Fintype B] (f : B → Form n) (x : Fin n → F) :
    eval (sumForms f) x = ∑ i,eval (f i) x := by
  change (Rat.castHom F) (∑ i,(f i).constant) +
    ∑ j, (Rat.castHom F) (∑ i,(f i).coeff j)*x j = _
  simp only [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (j : Fin n) (i : B) => (Rat.castHom F) ((f i).coeff j) * x j)]
  simp [eval,Finset.sum_add_distrib]

def equation {n} (p q : Form n) := [difference p q,difference q p]
@[simp] theorem satisfies_equation {n} (p q : Form n) (x : Fin n → F) :
    Satisfies (equation p q) x ↔ eval p x=eval q x := by
  simp [Satisfies,equation,eval_difference,le_antisymm_iff, and_comm]

variable {B J : Type*} [DecidableEq B] [Fintype B]
abbrev Var (B : Type*) := B ⊕ (B × B)

def varList (bs : List B) : List (Var B) :=
  bs.map Sum.inl ++ bs.flatMap (fun b => bs.map (fun d => Sum.inr (b,d)))
def index (bs : List B) (i : Var B) : Fin ((varList bs).length+1) :=
  letI : BEq (Var B) := instBEqOfDecidableEq
  ⟨(varList bs).idxOf i,Nat.lt_succ_of_le List.idxOf_le_length⟩
def pForm (bs : List B) (b : B) := variableForm (index bs (.inl b))
def qForm (bs : List B) (b d : B) := variableForm (index bs (.inr (b,d)))

/-- All inequalities use integral coefficients; the total mass constraint
normalizes the one-site distribution before the denominator-clearing step. -/
def system (bs : List B) (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) : List (Form ((varList bs).length+1)) :=
  let P := pForm bs
  let Q := qForm bs
  let Z := constForm _ 0
  equation (sumForms P) (constForm _ 1) ++
  bs.flatMap (fun b =>
    [P b] ++ (if ok b then [] else equation (P b) Z) ++
    equation (sumForms (Q b)) (P b) ++ equation (sumForms (fun d => Q d b)) (P b) ++
    js.flatMap (fun j => equation (P (shift j b)) (P b)) ++
    bs.flatMap (fun d => [Q b d] ++ if allowed b d then [] else equation (Q b d) Z))

structure Marginals (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) (p : B → F) (q : B → B → F) : Prop where
  total : ∑ b,p b=1
  pos : ∀ b,0≤p b
  pairPos : ∀ b d,0≤q b d
  row : ∀ b,∑ d,q b d=p b
  col : ∀ d,∑ b,q b d=p d
  stationary : ∀ j∈js,∀ b,p (shift j b)=p b
  bad : ∀ b,ok b=false → p b=0
  forbidden : ∀ b d,allowed b d=false → q b d=0

omit [IsStrictOrderedRing F] in
private theorem sat_append {n} (a b : List (Form n)) (x : Fin n → F) :
    Satisfies (a++b) x ↔ Satisfies a x ∧ Satisfies b x := by
  simp only [Satisfies,List.mem_append]
  constructor
  · intro h; exact ⟨fun p h' => h p (.inl h'),fun p h' => h p (.inr h')⟩
  · rintro ⟨ha,hb⟩ p (h|h)
    · exact ha p h
    · exact hb p h

omit [IsStrictOrderedRing F] in
private theorem sat_flatMap {I : Type*} {n} (l : List I) (f : I → List (Form n)) (x : Fin n → F) :
    Satisfies (l.flatMap f) x ↔ ∀ i∈l,Satisfies (f i) x := by
  simp only [Satisfies,List.mem_flatMap]
  constructor
  · intro h i hi p hp; exact h p ⟨i,hi,hp⟩
  · rintro h p ⟨i,hi,hp⟩; exact h i hi p hp

omit [IsStrictOrderedRing F] in
private theorem sat_guard {n} (t : Bool) (l : List (Form n)) (x : Fin n → F) :
    Satisfies (if t then [] else l) x ↔ (t=false → Satisfies l x) := by
  cases t <;> simp [Satisfies]

omit [IsStrictOrderedRing F] in
private theorem sat_single {n} (p : Form n) (x : Fin n → F) :
    Satisfies [p] x ↔ 0≤eval p x := by simp [Satisfies]

theorem system_correct (bs : List B) (covers : ∀ b,b∈bs) (js : List J) (shift : J → B → B)
    (ok : B → Bool) (allowed : B → B → Bool) (x : Fin ((varList bs).length+1) → F) :
    Satisfies (system bs js shift ok allowed) x ↔ Marginals js shift ok allowed
      (fun b => x (index bs (.inl b))) (fun b d => x (index bs (.inr (b,d)))) := by
  simp only [system,sat_append,sat_flatMap,sat_guard,sat_single,satisfies_equation,
    eval_sumForms,pForm,qForm,eval_variable,eval_const,Rat.cast_one,Rat.cast_zero,covers,
    forall_const]
  constructor
  · rintro ⟨ht,h⟩
    exact ⟨ht,fun b=>(h b).1.1.1.1.1,fun b d => ((h b).2 d).1,
      fun b=>(h b).1.1.1.2,fun b=>(h b).1.1.2,fun j hj b=>(h b).1.2 j hj,
      fun b=>(h b).1.1.1.1.2,fun b d=>((h b).2 d).2⟩
  · intro h
    exact ⟨h.total,fun b => ⟨⟨⟨⟨⟨h.pos b,h.bad b⟩,h.row b⟩,h.col b⟩,fun j hj=>h.stationary j hj b⟩,
      fun d=>⟨h.pairPos b d,h.forbidden b d⟩⟩⟩

omit [DecidableEq B] [Fintype B] in
theorem variable_mem (bs : List B) (covers : ∀ b,b∈bs) (i : Var B) : i∈varList bs := by
  cases i with
  | inl b => simp [varList,covers]
  | inr bd => rcases bd with ⟨b,d⟩; simp [varList,covers]

def assign (bs : List B) (z : Var B → F) (i : Fin ((varList bs).length+1)) : F :=
  ((varList bs)[i.val]?.map z).getD 0

omit [LinearOrder F] [IsStrictOrderedRing F] [Fintype B] in
theorem assign_index (bs : List B) (covers : ∀ b,b∈bs) (z : Var B → F) (i : Var B) :
    assign bs z (index bs i)=z i := by
  let _ : BEq (Var B) := instBEqOfDecidableEq
  simp [assign,index,List.getElem?_idxOf (variable_mem bs covers i)]

def denominator {n} (x : Fin n → ℚ) : ℕ := ∏ i,(x i).den
def integralWeight {n} (x : Fin n → ℚ) (i : Fin n) : ℕ :=
  (x i).num.toNat * ∏ j ∈ Finset.univ.erase i,(x j).den

theorem denominator_pos {n} (x : Fin n → ℚ) : 0<denominator x :=
  Finset.prod_pos (fun i _ => (x i).den_pos)

theorem integralWeight_eq {n} (x : Fin n → ℚ) (i : Fin n) (h : 0≤x i) :
    (integralWeight x i : ℚ) = (denominator x : ℚ)*x i := by
  let d := ∏ j ∈ Finset.univ.erase i,(x j).den
  have dm : denominator x=d*(x i).den := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have e : (↑(x i).den : ℚ)*x i=(x i).num := by
    have z := (x i).num_div_den
    have den : ((x i).den : ℚ)≠0 := by exact_mod_cast (x i).den_ne_zero
    rw [div_eq_iff den] at z
    rw [mul_comm]; exact z.symm
  have m : (((x i).num.toNat : ℕ) : ℚ) = (x i).num := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)]
  change ((↑((x i).num.toNat*d) : ℚ))=_
  rw [dm,Nat.cast_mul,Nat.cast_mul,m,mul_assoc,e,mul_comm]

/-- A constructive procedure returning all the integer block and edge counts,
or none if the finite marginal problem has no solution over the reals. -/
def solveCounts (bs : List B) (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) : Option ((B → ℕ) × (B → B → ℕ)) :=
  (solve (system bs js shift ok allowed)).map fun x =>
    (fun b => integralWeight x (index bs (.inl b)), fun b d => integralWeight x (index bs (.inr (b,d))))

theorem solveCounts_isSome (bs : List B) (covers : ∀ b,b∈bs) (js : List J) (shift : J → B → B)
    (ok : B → Bool) (allowed : B → B → Bool) :
    (solveCounts bs js shift ok allowed).isSome ↔
      ∃ (p : B → F) (q : B → B → F), Marginals js shift ok allowed p q := by
  simp only [solveCounts,Option.isSome_map,solve_correct (K:=F),Feasible]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,_,(system_correct bs covers js shift ok allowed _).mp hx⟩
  · rintro ⟨p,q,h⟩
    let z : Var B → F := Sum.elim p (fun bd=>q bd.1 bd.2)
    refine ⟨assign bs z,(system_correct bs covers js shift ok allowed _).mpr ?_⟩
    simpa only [assign_index bs covers, z,Sum.elim_inl,Sum.elim_inr] using h

structure IntegralMarginals (js : List J) (shift : J → B → B) (ok : B → Bool)
    (allowed : B → B → Bool) (P : B → ℕ) (Q : B → B → ℕ) : Prop where
  mass : ∃ b,0<P b
  row : ∀ b,∑ d,Q b d=P b
  col : ∀ d,∑ b,Q b d=P d
  stationary : ∀ j∈js,∀ b,P (shift j b)=P b
  localOK : ∀ b,0<P b → ok b=true
  pairOK : ∀ b d,0<Q b d → allowed b d=true

theorem solveCounts_sound (bs : List B) (covers : ∀ b,b∈bs) (js : List J) (shift : J → B → B)
    (ok : B → Bool) (allowed : B → B → Bool) {P : B → ℕ} {Q : B → B → ℕ}
    (h : solveCounts bs js shift ok allowed=some (P,Q)) :
    IntegralMarginals js shift ok allowed P Q := by
  simp only [solveCounts,Option.map_eq_some_iff] at h
  obtain ⟨x,hx,hpair⟩ := h
  let p := fun b => x (index bs (.inl b))
  let q := fun b d => x (index bs (.inr (b,d)))
  have hM : Marginals js shift ok allowed p q :=
    (system_correct bs covers js shift ok allowed x).mp (solve_sound _ _ hx)
  have first := congrArg Prod.fst hpair
  have snd := congrArg Prod.snd hpair
  have eP b : (P b : ℚ) = (denominator x : ℚ)*p b := by
    rw [←show (fun b => integralWeight x (index bs (.inl b)))=P from first]
    exact integralWeight_eq _ _ (hM.pos b)
  have eQ b d : (Q b d : ℚ) = (denominator x : ℚ)*q b d := by
    rw [←show (fun b d => integralWeight x (index bs (.inr (b,d))))=Q from snd]
    exact integralWeight_eq _ _ (hM.pairPos b d)
  constructor
  · by_contra! hz
    have hsum : (∑ b,(P b : ℚ)) = 0 := Finset.sum_eq_zero (fun b _=>by simp [Nat.eq_zero_of_le_zero (hz b)])
    simp only [eP,←Finset.mul_sum,hM.total,mul_one,Nat.cast_eq_zero] at hsum
    exact (denominator_pos x).ne' hsum
  · intro b
    have z : (∑ d,(Q b d : ℚ))=(P b : ℚ) := by simp only [eQ,←Finset.mul_sum,hM.row,eP]
    exact_mod_cast z
  · intro d
    have z : (∑ b,(Q b d : ℚ))=(P d : ℚ) := by simp only [eQ,←Finset.mul_sum,hM.col,eP]
    exact_mod_cast z
  · intro j hj b
    have z : (P (shift j b) : ℚ)=(P b : ℚ) := by simp only [eP,hM.stationary j hj b]
    exact_mod_cast z
  · intro b hp
    by_contra! h
    have z := eP b
    simp only [hM.bad b (Bool.eq_false_iff.mpr h),mul_zero,Nat.cast_eq_zero] at z
    omega
  · intro b d hp
    by_contra! h
    have z := eQ b d
    simp only [hM.forbidden b d (Bool.eq_false_iff.mpr h),mul_zero,Nat.cast_eq_zero] at z
    omega

end BallierStein.Balance

/- BallierSteinStage -/
namespace BallierStein.Stage

universe u v
variable {B : Type u} {S : Type v} [Fintype B]

/-- The copies of each colour after clearing the denominators of the edge marginals. -/
abbrev Vertices (p : B → ℕ) := (b : B) × Fin (p b)

noncomputable def splitFiber (n : B → ℕ) {m : ℕ} (h : ∑ b, n b = m) :
    Fin m ≃ ((b : B) × Fin (n b)) :=
  (Fintype.equivFinOfCardEq (α := (b : B) × Fin (n b)) (by simpa using h)).symm

/-- The outgoing and incoming slots for a generator are in bijection: an edge
of type (b,c) joins its source slot to the same numbered target slot. -/
noncomputable def matchEdges (p : B → ℕ) (q : B → B → ℕ)
    (row : ∀ b, ∑ c, q b c = p b) (col : ∀ c, ∑ b, q b c = p c) :
    Equiv.Perm (Vertices p) :=
  (Equiv.sigmaCongrRight fun b => splitFiber (q b) (row b)).trans
    (({ toFun := fun z => ⟨z.2.1,z.1,z.2.2⟩
        invFun := fun z => ⟨z.2.1,z.1,z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } :
      ((b : B) × (c : B) × Fin (q b c)) ≃ ((c : B) × (b : B) × Fin (q b c))).trans
      (Equiv.sigmaCongrRight fun c => (splitFiber (fun b => q b c) (col c)).symm))

theorem matchEdges_allowed (p : B → ℕ) (q : B → B → ℕ)
    (row : ∀ b, ∑ c, q b c = p b) (col : ∀ c, ∑ b, q b c = p c)
    (L : B → B → Prop) (support : ∀ b c, 0 < q b c → L b c) (v : Vertices p) :
    L v.1 ((matchEdges p q row col v).1) := by
  rcases v with ⟨b,i⟩
  let z := splitFiber (q b) (row b) i
  change L b z.1
  exact support b z.1 (Nat.zero_lt_of_lt z.2.isLt)

/-- Every system of integral, balanced nearest-neighbour edge marginals of
positive total mass gives a legal colouring on a finite quotient of the free
group, with right-word offsets as in the manuscript. -/
theorem finite_quotient_of_counts (p : B → ℕ) (q : S → B → B → ℕ)
    (mass : ∃ b, 0 < p b) (row : ∀ s b, ∑ c, q s b c = p b)
    (col : ∀ s c, ∑ b, q s b c = p c) (L : S → B → B → Prop)
    (support : ∀ s b c, 0 < q s b c → L s b c) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (π : FreeGroup S →* Q),
      Function.Surjective π ∧ ∃ x : Q → B,
        ∀ h s, L s (x h) (x (h * π (FreeGroup.of s))) := by
  classical
  obtain ⟨b,hb⟩ := mass
  let v : Vertices p := ⟨b,0,hb⟩
  let P := fun s => matchEdges p (q s) (row s) (col s)
  let f : FreeGroup S →* Equiv.Perm (Vertices p) := FreeGroup.lift fun s => (P s)⁻¹
  refine ⟨↥f.range,inferInstance,inferInstance,f.rangeRestrict,f.rangeRestrict_surjective,
    (fun h => ((h.val)⁻¹ v).1),?_⟩
  intro h s
  change L s ((h.val⁻¹ v).1) ((((h.val * f (FreeGroup.of s))⁻¹) v).1)
  simp only [f,FreeGroup.lift_apply_of,mul_inv_rev,inv_inv,Equiv.Perm.mul_apply]
  exact matchEdges_allowed p _ _ _ (L s) (support s) _

end BallierStein.Stage

/- BallierSteinHNN -/
namespace BallierStein.Stage

universe u
variable {K A : Type u} [Group K] [Fintype K] [DecidableEq K] [Fintype A]
variable (C D : Subgroup K) (θ : C ≃* D)

/-- Finite counts of K-blocks and t-adjacent K-blocks. -/
structure Counts (C D : Subgroup K) (θ : C ≃* D)
    (inside : (K → A) → Prop) (edge : A → A → Prop) where
  p : (K → A) → ℕ
  q : (K → A) → (K → A) → ℕ
  mass : ∃ b, 0 < p b
  row : ∀ b, ∑ d,q b d = p b
  col : ∀ d, ∑ b,q b d = p d
  stationary : ∀ (k : K) b,p (fun x => b (k*x)) = p b
  localOK : ∀ b,0 < p b → inside b
  join : ∀ b d,0 < q b d → ∀ c : C,edge (b (θ c : K)) (d c)

def shift (k : K) : Equiv.Perm (K → A) :=
  { toFun := fun b x => b (k*x)
    invFun := fun b x => b (k⁻¹*x)
    left_inv := fun b => by funext x; simp [←mul_assoc]
    right_inv := fun b => by funext x; simp [←mul_assoc] }

variable {C D θ} {inside : (K → A) → Prop} {edge : A → A → Prop}

/-- Match an outgoing coset with an incoming coset. Their representatives
need not be related in K. Each match works simultaneously for every letter
on the coset by the support constraint on q. -/
theorem match_coset (m : Counts C D θ inside edge) (k l : K) :
    ∃ P : Equiv.Perm (Vertices m.p), ∀ v (c : C),
       edge (v.1 (k*(θ c : K))) ((P v).1 (l*(c : K))) := by
  let q' := fun b d => m.q (shift k b) (shift l d)
  have hr b : ∑ d, q' b d = m.p b := by
    change (∑ d,m.q (shift k b) (shift l d)) = _
    rw [Equiv.sum_comp (shift l),m.row]
    exact m.stationary _ _
  have hc d : ∑ b, q' b d = m.p d := by
    change (∑ b,(fun b' => m.q b' (shift l d)) (shift k b)) = _
    rw [Equiv.sum_comp (shift k) (fun b' => m.q b' (shift l d)),m.col]
    exact m.stationary _ _
  exact ⟨matchEdges m.p q' hr hc,matchEdges_allowed m.p q' hr hc _ (fun b d h=>m.join _ _ h)⟩

/-- Implement the stable letter after writing a group element as its coset
representative times a subgroup element. -/
def sew {V R J : Type*} (outE inE : K ≃ R × J) (pairs : R → Equiv.Perm V) :
    Equiv.Perm (V × K) where
  toFun v := (pairs (outE v.2).1 v.1,inE.symm (outE v.2))
  invFun v := ((pairs (inE v.2).1).symm v.1,outE.symm (inE v.2))
  left_inv v := by simp
  right_inv v := by simp

/-- Right multiplication on copies of K, expressed as a homomorphism to
permutations by taking inverses. -/
def rightInv (V : Type*) : K →* Equiv.Perm (V × K) where
  toFun k := (Equiv.refl V).prodCongr (Equiv.mulRight k⁻¹)
  map_one' := by ext v : 1; simp
  map_mul' k l := by ext ⟨v,g⟩ : 1; simp [mul_assoc]

theorem hnn_quotient_of_counts (m : Counts C D θ inside edge) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q)
      (π : HNNExtension K C D θ →* Q), Function.Surjective π ∧ ∃ x : Q → A, ∀ h,
        inside (fun k : K => x (h * π (HNNExtension.of k))) ∧
        edge (x h) (x (h * π HNNExtension.t)) := by
  classical
  obtain ⟨R,hR,_⟩ := D.exists_isComplement_left 1
  obtain ⟨T,hT,_⟩ := C.exists_isComplement_left 1
  have card : Nat.card R = Nat.card T := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C))
    calc
      Nat.card R * Nat.card C = Nat.card R * Nat.card D := by rw [Nat.card_congr θ.toEquiv]
      _ = Nat.card K := hR.card_mul_card
      _ = Nat.card T * Nat.card C := hT.card_mul_card.symm
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite T
  let j : R ≃ T := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card)
  choose P hp using fun r : R => match_coset m (r:K) (j r : K)
  let outE := hR.equiv.trans ((Equiv.refl R).prodCongr θ.symm.toEquiv)
  let inE := hT.equiv.trans (j.symm.prodCongr (Equiv.refl C))
  let U := sew outE inE P
  let V := Vertices m.p
  let φ := rightInv (K:=K) V
  have sew_at (v : V) (r : R) (c : C) :
      U (v,r.val*(θ c : K)) = (P r v,(j r : K)*(c : K)) := by
    change (P (hR.equiv (r.val*(θ c : K))).1 v,
      hT.equiv.symm (j (hR.equiv (r.val*(θ c : K))).1,θ.symm (hR.equiv (r.val*(θ c : K))).2)) = _
    rw [show hR.equiv (r.val*(θ c : K)) = (r,θ c) from hR.equiv.apply_symm_apply (r,θ c)]
    simp only [MulEquiv.symm_apply_apply]; rfl
  have rel (c : C) : U⁻¹ * φ (c:K) = φ (θ c : K) * U⁻¹ := by
    apply inv_injective
    rw [mul_inv_rev,mul_inv_rev,inv_inv,←map_inv,←map_inv]
    ext ⟨v,k⟩ : 1
    obtain ⟨⟨r,d⟩,rfl⟩ := (hR.equiv.symm).surjective k
    obtain ⟨c',rfl⟩ := θ.surjective d
    change ((U (v,r.val*(θ c' : K))).1, (U (v,r.val*(θ c' : K))).2*((c:K)⁻¹)⁻¹) = _
    rw [sew_at]
    change (_,((j r : K)*(c' : K))*((c:K)⁻¹)⁻¹) = U (v,(r.val*(θ c' : K))*((θ c : K)⁻¹)⁻¹)
    simp only [inv_inv,mul_assoc,←Subgroup.coe_mul,←map_mul]
    exact (sew_at v r (c'*c)).symm
  let f := HNNExtension.lift φ U⁻¹ rel
  obtain ⟨b,hb⟩ := m.mass
  let v₀ : V × K := (⟨b,0,hb⟩,1)
  let label (z : V × K) := z.1.1 z.2
  let x (h : f.range) := label (h.val⁻¹ v₀)
  refine ⟨↥f.range,inferInstance,inferInstance,f.rangeRestrict,f.rangeRestrict_surjective,x,?_⟩
  intro h
  let w := h.val⁻¹ v₀
  have base (k : K) : x (h*f.rangeRestrict (HNNExtension.of k)) = w.1.1 (w.2*k) := by
    change label (((h.val*f (HNNExtension.of k))⁻¹) v₀) = _
    simp [f,mul_inv_rev,Equiv.Perm.mul_apply,φ,rightInv,w,label]
  have time : x (h*f.rangeRestrict HNNExtension.t) = label (U w) := by
    change label (((h.val*f HNNExtension.t)⁻¹) v₀) = _
    simp [f,w]
  constructor
  · simp_rw [base]
    apply m.localOK
    rw [m.stationary]; exact Nat.zero_lt_of_lt w.1.2.isLt
  · rw [time]
    change edge (label w) (label (U w))
    generalize w = z
    obtain ⟨v,k⟩ := z
    obtain ⟨⟨r,d⟩,rfl⟩ := (hR.equiv.symm).surjective k
    obtain ⟨c,rfl⟩ := θ.surjective d
    change edge (v.1 (r.val*(θ c : K))) (label (U (v,r.val*(θ c : K))))
    rw [sew_at]
    exact hp r v c

end BallierStein.Stage

/- BallierSteinCountCertificate -/
namespace BallierStein.Balance
universe u
variable {K A : Type u} [Group K] [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]

/-- A successful run of the numerical solver supplies exactly the matching
certificate used to sew the finite group action at this HNN stage. -/
def hnnCountsOfSuccess (blocks : List (K → A)) (covers : ∀ b,b∈blocks)
    (marks : List K) (marksCover : ∀ k,k∈marks) (C D : Subgroup K) (θ : C ≃* D)
    (inside : (K → A) → Prop) (edge : A → A → Prop)
    (ok : (K → A) → Bool) (allowed : (K → A) → (K → A) → Bool)
    (ok_sound : ∀ b,ok b=true → inside b)
    (allowed_sound : ∀ b d,allowed b d=true → ∀ c:C, edge (b (θ c : K)) (d c))
    (P : (K → A) → ℕ) (Q : (K → A) → (K → A) → ℕ)
    (result : solveCounts blocks marks (fun k b x => b (k*x)) ok allowed = some (P,Q)) :
    Stage.Counts C D θ inside edge :=
  let m := solveCounts_sound blocks covers _ _ _ _ result
  { p:=P, q:=Q, mass:=m.mass, row:=m.row, col:=m.col,
    stationary:=fun k b => m.stationary k (marksCover k) b,
    localOK:=fun b h=>ok_sound b (m.localOK b h),
    join:=fun b d h=>allowed_sound b d (m.pairOK b d h) }

end BallierStein.Balance

/- BallierSteinSearch -/
namespace BallierStein.Search

/-- Enumerate functions on a finite listed domain by successively setting their values. -/
def assignments {I V : Type*} [DecidableEq I] (values : List V) (initial : V) :
    List I → List (I → V)
  | [] => [fun _ => initial]
  | i::is => (assignments values initial is).flatMap (fun f => values.map (Function.update f i))

theorem assignments_complete {I V : Type*} [DecidableEq I] (values : List V)
    (exhaust : ∀ v, v∈values) (initial : V) (indices : List I) (f : I → V) :
    ∃ h ∈ assignments values initial indices, ∀ i ∈ indices, h i = f i := by
  induction indices with
  | nil => exact ⟨_,List.mem_singleton_self _,fun _ hi => (List.not_mem_nil hi).elim⟩
  | cons i is ih =>
    obtain ⟨h,mem,agree⟩ := ih
    refine ⟨Function.update h i (f i),List.mem_flatMap.mpr ⟨h,mem,List.mem_map_of_mem (exhaust _)⟩,?_⟩
    intro j hj
    by_cases e : j=i
    · simp [e]
    · simp [Function.update_of_ne e,agree j ((List.mem_cons.mp hj).resolve_left e)]

theorem assignments_mem {I V : Type*} [DecidableEq I] (values : List V)
    (exhaust : ∀ v, v∈values) (initial : V) (indices : List I) (all : ∀ i,i∈indices)
    (f : I → V) : f∈assignments values initial indices := by
  obtain ⟨h,mem,ag⟩ := assignments_complete values exhaust initial indices f
  exact (funext (fun i=>ag i (all i))) ▸ mem

abbrev Site (n : ℕ) := Fin (n+1)

structure Table (K A : Type*) (n : ℕ) where
  unit : Site n
  mul : Site n × Site n → Site n
  inv : Site n → Site n
  base : K → Site n
  time : Site n
  color : Site n → A

variable {K A : Type} [Group K] [Fintype K] [DecidableEq K] [Fintype A]
variable (C D : Subgroup K) (θ : C ≃* D) (inside : (K → A) → Prop) (edge : A → A → Prop)

def Table.Valid {n} (v : Table K A n) : Prop :=
  (∀ x y z, v.mul (v.mul (x,y),z) = v.mul (x,v.mul (y,z))) ∧
  (∀ x,v.mul (v.unit,x)=x) ∧ (∀ x,v.mul (v.inv x,x)=v.unit) ∧
  v.base 1 = v.unit ∧ (∀ x y,v.base (x*y)=v.mul (v.base x,v.base y)) ∧
  (∀ c : C,v.mul (v.time,v.base c) = v.mul (v.base (θ c),v.time)) ∧
  ∀ h,inside (fun k=>v.color (v.mul (h,v.base k))) ∧ edge (v.color h) (v.color (v.mul (h,v.time)))

instance {n} (v : Table K A n) [Fintype C] [DecidablePred inside] [DecidableRel edge] :
    Decidable (v.Valid C D θ inside edge) := by unfold Table.Valid; infer_instance

def enumerate (ks : List K) (colors : List A) (n : ℕ) : List (Table K A n) := do
  let sites := List.finRange (n+1)
  let c₀ ← colors
  let color ← assignments colors c₀ sites
  let unit ← sites
  let mul ← assignments sites 0 (sites.product sites)
  let inv ← assignments sites 0 sites
  let base ← assignments sites 0 ks
  let time ← sites
  return ⟨unit,mul,inv,base,time,color⟩

omit [Group K] [Fintype K] [Fintype A] in
theorem enumerates (ks : List K) (ks_all : ∀ k,k∈ks) (colors : List A) (cs_all : ∀ c,c∈colors)
    (n : ℕ) (v : Table K A n) : v∈enumerate ks colors n := by
  rcases v with ⟨unit,mul,inv,base,time,color⟩
  let sites := List.finRange (n+1)
  have all (i : Site n) : i∈sites := List.mem_finRange i
  have prod (p : Site n × Site n) : p∈sites.product sites := List.mem_product.mpr ⟨all _,all _⟩
  change _ ∈ colors.flatMap _
  apply List.mem_flatMap.mpr
  refine ⟨color 0,cs_all _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨color,assignments_mem _ cs_all _ sites all _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨unit,all _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨mul,assignments_mem sites all 0 _ prod _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨inv,assignments_mem sites all 0 sites all _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨base,assignments_mem sites all 0 ks ks_all _,?_⟩
  exact List.mem_flatMap.mpr ⟨time,all _,List.mem_singleton_self _⟩

variable {C D θ inside edge}

theorem table_exists (h : Nonempty (Stage.Counts C D θ inside edge)) :
    ∃ (n : ℕ) (v : Table K A n), v.Valid C D θ inside edge := by
  classical
  obtain ⟨Q,gQ,finQ,π,_,x,sat⟩ := Stage.hnn_quotient_of_counts h.some
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=Q))
  let e : Q ≃ Site n := Fintype.equivFinOfCardEq hn
  let v : Table K A n := ⟨e 1,fun ij => e (e.symm ij.1 * e.symm ij.2),fun i=>e (e.symm i)⁻¹,
    fun k=>e (π (HNNExtension.of k)),e (π HNNExtension.t),fun i=>x (e.symm i)⟩
  refine ⟨n,v,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j k; simp [v,mul_assoc]
  · intro i; simp [v]
  · intro i; simp [v]
  · simp [v]
  · intro k l; simp [v]
  · intro c; simp only [v,Equiv.symm_apply_apply,←map_mul,HNNExtension.t_mul_of]
  · intro i; simpa only [v,Equiv.symm_apply_apply] using sat (e.symm i)

variable (C D θ inside edge)
variable [Fintype C] [DecidablePred inside] [DecidableRel edge]

/-- Search the finite group, generator-image and colouring tables of one order.
The dependent result retains the proof of all the tested relations. -/
def searchAt (ks : List K) (colors : List A) (n : ℕ) :
    Option {v : Table K A n // v.Valid C D θ inside edge} :=
  (enumerate ks colors n).findSome? (fun v=>if h : v.Valid C D θ inside edge then some ⟨v,h⟩ else none)

theorem search_succeeds (ks : List K) (ks_all : ∀ k,k∈ks) (colors : List A) (cs_all : ∀ c,c∈colors)
    (h : Nonempty (Stage.Counts C D θ inside edge)) :
    ∃ n,(searchAt C D θ inside edge ks colors n).isSome := by
  obtain ⟨n,v,good⟩ := table_exists h
  refine ⟨n,List.findSome?_isSome_iff.mpr ⟨v,enumerates ks ks_all colors cs_all n v,?_⟩⟩
  simp [good]

/-- Extract a marked finite group and legal colouring by an executable, proved
terminating search. Classical choices in the existence proof are erased. -/
def extract (ks : List K) (ks_all : ∀ k,k∈ks) (colors : List A) (cs_all : ∀ c,c∈colors)
    (h : Nonempty (Stage.Counts C D θ inside edge)) :
    (n : ℕ) × {v : Table K A n // v.Valid C D θ inside edge} :=
  let found := search_succeeds C D θ inside edge ks ks_all colors cs_all h
  ⟨Nat.find found, (searchAt C D θ inside edge ks colors (Nat.find found)).get (Nat.find_spec found)⟩

end BallierStein.Search

/- BallierSteinFrequencies -/
namespace BallierStein.Frequencies
open Finset Set Filter
open scoped Topology BigOperators

variable {G : Type*} [Group G]

/-- The actual sampled sites, parametrized by a base-group element and a layer. -/
def site (K : Subgroup G) (t : G) {n : ℕ} (p : K × Fin (n+1)) : G :=
  p.1.val * t^p.2.val

theorem distinct_sites (K : Subgroup G) (t : G) (degree : G → ℤ)
    (add : ∀ x y, degree (x*y) = degree x + degree y)
    (zero : ∀ k : K, degree k.val = 0) (one : degree t = 1) (n : ℕ) :
    Function.Injective (site K t (n := n)) := by
  have pow (j : ℕ) : degree (t^j) = j := by
    induction j with
    | zero => simpa using zero 1
    | succ j ih => rw [pow_succ,add,ih,one]; simp
  rintro ⟨k,i⟩ ⟨l,j⟩ eq
  change k.val*t^i.val=l.val*t^j.val at eq
  have e := congrArg degree eq
  simp only [add,zero,zero_add,pow] at e
  have ij : i=j := Fin.ext (by exact_mod_cast e)
  subst j
  have kl := mul_right_cancel eq
  exact Prod.ext (Subtype.ext kl) rfl

noncomputable def layerSum (K : Subgroup G) [Fintype K] (t : G) (f : G → ℝ) (j : ℕ) :=
  ∑ k : K, f (k.val*t^j)

noncomputable def mean (K : Subgroup G) [Fintype K] (t : G) (n : ℕ) (f : G → ℝ) : ℝ :=
  (∑ j ∈ range (n+1), layerSum K t f j) / ((n+1 : ℕ) * (Fintype.card K : ℝ))

theorem mean_const (K : Subgroup G) [Fintype K] (t : G) (n : ℕ) (c : ℝ) :
    mean K t n (fun _ => c) = c := by
  simp [mean,layerSum,nsmul_eq_mul]
  field_simp [Fintype.card_ne_zero (α := K)]

theorem mean_mono (K : Subgroup G) [Fintype K] (t : G) (n : ℕ) {f g : G → ℝ}
    (h : ∀ x, f x ≤ g x) : mean K t n f ≤ mean K t n g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _

theorem mean_single_layer_perm (K : Subgroup G) [Fintype K] (a t : G) (f : G → ℝ) (j : ℕ)
    (conj : t^j * a * (t^j)⁻¹ ∈ K) :
    layerSum K t (fun x=>f (x*a)) j = layerSum K t f j := by
  let c : K := ⟨_,conj⟩
  calc
    _ = ∑ k : K, f ((k*c).val*t^j) := by
      apply sum_congr rfl
      intro k _
      simp [c,mul_assoc]
    _ = _ := Equiv.sum_comp (Equiv.mulRight c) (fun k : K => f (k.val*t^j))

theorem mean_a (K : Subgroup G) [Fintype K] (a t : G) (f : G → ℝ) (n : ℕ)
    (conj : ∀ j≤n,t^j*a*(t^j)⁻¹∈K) :
    mean K t n (fun x=>f (x*a)) = mean K t n f := by
  unfold mean
  congr 1
  apply sum_congr rfl
  intro j hj
  exact mean_single_layer_perm _ _ _ _ _ (conj _ (Nat.lt_succ_iff.mp (mem_range.mp hj)))

theorem mean_t (K : Subgroup G) [Fintype K] (t : G) (f : G → ℝ) (n : ℕ)
    (hf : ∀ x,f x∈Set.Icc 0 1) :
    |mean K t n (fun x=>f (x*t)) - mean K t n f| ≤ (1:ℝ)/(n+1) := by
  have shift (j : ℕ) : layerSum K t (fun x=>f (x*t)) j = layerSum K t f (j+1) := by
    simp only [layerSum,pow_succ,mul_assoc]
  have endBound (j : ℕ) : layerSum K t f j ∈ Set.Icc 0 (Fintype.card K : ℝ) := by
    constructor
    · exact sum_nonneg fun k _ => (hf _).1
    · simpa [layerSum] using (sum_le_sum (s:=univ) (fun (k : K) _ => (hf (k.val*t^j)).2))
  have card : (0:ℝ)< Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have size : (0:ℝ)<n+1 := by positivity
  unfold mean
  simp_rw [shift]
  rw [sum_range_succ, sum_range_succ' (f:=layerSum K t f) (n:=n),←sub_div,abs_div]
  simp only [Nat.cast_add,Nat.cast_one,abs_of_pos (mul_pos size card)]
  rw [div_le_div_iff₀ (mul_pos size card) size]
  have bound : |(∑ j∈range n,layerSum K t f (j+1))+layerSum K t f (n+1) -
      ((∑ j∈range n,layerSum K t f (j+1))+layerSum K t f 0)| ≤ Fintype.card K := by
    rw [abs_le]; constructor <;> linarith [(endBound 0).1,(endBound 0).2,(endBound (n+1)).1,(endBound (n+1)).2]
  nlinarith [mul_le_mul_of_nonneg_left bound size.le]


def UnitRange (f : G → ℝ) := ∀ x, f x ∈ Set.Icc 0 1

/-- A single coherent choice of limiting frequencies for all bounded finite
observations. Finite partition identities and all right translations hold exactly. -/
structure InvariantFrequencies (G : Type*) [Group G] where
  eval : (G → ℝ) → ℝ
  bounds : ∀ f, UnitRange f → eval f ∈ Set.Icc 0 1
  const : ∀ c ∈ Set.Icc (0:ℝ) 1, eval (fun _ => c) = c
  sum : ∀ {l : ℕ} (f : Fin l → G → ℝ), (∀ i, UnitRange (f i)) →
    UnitRange (fun x=>∑ i,f i x) → eval (fun x=>∑ i,f i x) = ∑ i,eval (f i)
  shift : ∀ f, UnitRange f → ∀ g : G, eval (fun x=>f (x*g)) = eval f

private theorem mean_sum {ι : Type*} [Fintype ι] (K : Subgroup G) [Fintype K]
    (t : G) (n : ℕ) (f : ι → G → ℝ) :
    mean K t n (fun x=>∑ i, f i x) = ∑ i,mean K t n (f i) := by
  simp only [mean,layerSum,div_eq_mul_inv,←Finset.sum_mul]
  congr 1
  simp_rw [Finset.sum_comm (s:=univ (α:=K)) (t:=univ (α:=ι))]
  rw [Finset.sum_comm]

/-- Følner averaging over the finite base groups gives a common invariant
frequency assignment. No invariant measure or stage decision theorem is assumed. -/
theorem invariant_frequencies (a t : G) (gen : Subgroup.closure ({a,t}:Set G)=⊤)
    (K : ℕ → Subgroup G) [∀ n,Fintype (K n)]
    (conj : ∀ n j,j≤n → t^j*a*(t^j)⁻¹ ∈ K n) : Nonempty (InvariantFrequencies G) := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let avg (f : G → ℝ) (n : ℕ) := mean (K n) t n f
  let m (f : G → ℝ) := limUnder (U : Filter ℕ) (avg f)
  have bounded (f : G → ℝ) (h : UnitRange f) (n : ℕ) : avg f n ∈ Set.Icc 0 1 := by
    constructor
    · rw [←mean_const (K n) t n 0]
      exact mean_mono _ _ _ fun x => (h x).1
    · rw [←mean_const (K n) t n 1]
      exact mean_mono _ _ _ fun x => (h x).2
  have lim (f : G → ℝ) (h : UnitRange f) : Tendsto (avg f) (U : Filter ℕ) (𝓝 (m f)) := by
    apply tendsto_nhds_limUnder
    obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (avg f))
      (U.univ_mem' fun n => bounded f h n)
    exact ⟨z,hz⟩
  refine ⟨⟨m,fun f hf=>isClosed_Icc.mem_of_tendsto (lim f hf) (Eventually.of_forall (bounded f hf)),?_,?_,?_⟩⟩
  · intro c hc
    apply tendsto_nhds_unique (lim _ (fun _=>hc))
    simp [avg,mean_const]
  · intro l f hf hsum
    apply tendsto_nhds_unique (lim _ hsum)
    simpa [avg,mean_sum] using (tendsto_finsetSum _ fun i (_:i∈Finset.univ) => lim (f i) (hf i))
  · let T (g : G) (f : G → ℝ) := fun x=>f (x*g)
    let P (g : G) := ∀ f, UnitRange f → m (T g f)=m f
    have A : P a := by
      intro f h
      apply tendsto_nhds_unique (lim _ fun x => h (x*a))
      simpa only [T,avg,mean_a _ _ _ _ _ (conj _)] using lim f h
    have B : P t := by
      intro f h
      have diff := (lim (T t f) (fun x=>h (x*t))).sub (lim f h)
      have bound (n : ℕ) := mean_t (K n) t f n h
      have small := tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds (x:=(0:ℝ)) (f:=(U:Filter ℕ)))
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _))
        (fun n=> abs_nonneg (avg (T t f) n-avg f n)) bound
      exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique diff.abs small))
    intro f hf g
    have hg : g∈Subgroup.closure ({a,t}:Set G) := by rw [gen]; trivial
    suffices P g from this f hf
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases (show x=a ∨ x=t by simpa using hx) with rfl|rfl
      · exact A
      · exact B
    | one => intro f _; simp [T]
    | mul x y _ _ hx hy =>
      intro f h
      have e := hx (T y f) (fun z=>h (z*y))
      simpa only [T,mul_assoc] using e.trans (hy f h)
    | inv x _ hx =>
      intro f h
      simpa [T] using (hx (T x⁻¹ f) (fun z=>h (z*x⁻¹))).symm

end BallierStein.Frequencies

/- BallierSteinBlockFrequencies -/
namespace BallierStein.Frequencies
open Finset Set
open scoped BigOperators

variable {G : Type*} [Group G] {A B D : Type*}

noncomputable def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

private theorem indicator_bounds (P : Prop) : indicator P ∈ Set.Icc 0 1 := by
  classical
  by_cases h:P <;> simp [indicator,h]

noncomputable def distribution (m : InvariantFrequencies G) (f : G → B) (b : B) : ℝ :=
  m.eval (fun x=>indicator (f x=b))

theorem distribution_nonneg (m : InvariantFrequencies G) (f : G → B) (b : B) :
    0≤distribution m f b := (m.bounds _ fun _=>indicator_bounds _).1

theorem positive_realized (m : InvariantFrequencies G) (f : G → B) (b : B)
    (h : 0<distribution m f b) : ∃ x,f x=b := by
  classical
  by_contra! ne
  have zero := m.const 0 (by simp : (0:ℝ)∈Set.Icc 0 1)
  simp only [distribution,indicator,ne,ite_false,zero] at h
  exact lt_irrefl _ h

theorem finite_sum (m : InvariantFrequencies G) {ι : Type*} [Fintype ι] (f : ι → G → ℝ)
    (hf : ∀ i, UnitRange (f i)) (hs : UnitRange (fun x=>∑ i,f i x)) :
    m.eval (fun x=>∑ i,f i x) = ∑ i,m.eval (f i) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have eq (x : G) := Equiv.sum_comp e fun i=>f i x
  rw [←Equiv.sum_comp e (fun i=>m.eval (f i))]
  simp_rw [←eq]
  exact m.sum (fun i=>f (e i)) (fun i=>hf _) (fun x=>by dsimp only; rw [eq]; exact hs x)

theorem distribution_sum [Fintype B] (m : InvariantFrequencies G) (f : G → B) :
    ∑ b,distribution m f b=1 := by
  classical
  have norm (x:G) : (∑ b,indicator (f x=b))=1 := by simp [indicator]
  unfold distribution
  rw [←finite_sum m _ (fun _ _=>indicator_bounds _) (fun x=>by simp [norm])]
  simpa [norm] using m.const 1 (by simp)

theorem first_marginal [Fintype D] (m : InvariantFrequencies G) (f : G → B) (g : G → D) (b:B) :
    (∑ d,distribution m (fun x=>(f x,g x)) (b,d)) = distribution m f b := by
  classical
  have split (x:G) : (∑ d : D,indicator ((f x,g x)=(b,d)))=indicator (f x=b) := by
    by_cases h:f x=b <;> simp [indicator,h]
  unfold distribution
  rw [←finite_sum m _ (fun _ _=>indicator_bounds _) (fun x=>by dsimp only; rw [split]; exact indicator_bounds _)]
  simp_rw [split]

theorem second_marginal [Fintype B] (m : InvariantFrequencies G) (f : G → B) (g : G → D) (d:D) :
    (∑ b,distribution m (fun x=>(f x,g x)) (b,d)) = distribution m g d := by
  classical
  have split (x:G) : (∑ b : B,indicator ((f x,g x)=(b,d)))=indicator (g x=d) := by
    by_cases h:g x=d <;> simp [indicator,h]
  unfold distribution
  rw [←finite_sum m _ (fun _ _=>indicator_bounds _) (fun x=>by dsimp only; rw [split]; exact indicator_bounds _)]
  simp_rw [split]

variable {K C : Type*} [Group K] [Group C]

def block (ι : K →* G) (x : G → A) (u : G) : K → A := fun k=>x (u*ι k)

/-- Exact real feasibility of the base-block and stable-edge matching equations
from a tiling with the specified generator rules. -/
theorem block_frequencies [Fintype K] [Fintype A] [DecidableEq K]
    (m : InvariantFrequencies G) (ι : K →* G) (c θ : C →* K) (a : K) (t : G)
    (relation : ∀ s,ι (θ s)*t=t*ι (c s))
    (x : G → A) (La Lt : A → A → Prop)
    (xa : ∀ u, La (x u) (x (u*ι a))) (xt : ∀ u, Lt (x u) (x (u*t))) :
    ∃ (p : (K→A) → ℝ) (q : (K→A) → (K→A) → ℝ),
      (∀ b,0≤p b) ∧ (∑ b,p b)=1 ∧ (∀ b d,0≤q b d) ∧
      (∀ b,(∑ d,q b d)=p b) ∧ (∀ d,(∑ b,q b d)=p d) ∧
      (∀ k b,p (fun j=>b (k*j))=p b) ∧
      (∀ b,0<p b → ∀ k,La (b k) (b (k*a))) ∧
      (∀ b d,0<q b d → ∀ s,Lt (b (θ s)) (d (c s))) := by
  classical
  let f := block ι x
  let g (u:G) := f (u*t)
  let F (u:G) := (f u,g u)
  refine ⟨distribution m f,fun b d=>distribution m F (b,d),distribution_nonneg m f,
    distribution_sum ..,fun b d=>distribution_nonneg m F (b,d),first_marginal m f g,?_,?_,?_,?_⟩
  · intro d
    rw [second_marginal m f g]
    exact m.shift (fun x=>indicator (f x=d)) (fun _=>indicator_bounds _) t
  · intro k b
    have equivalence (u:G) : f u = (fun j=>b (k*j)) ↔ f (u*(ι k)⁻¹)=b := by
      constructor
      · intro e
        funext j
        have h := congrFun e (k⁻¹*j)
        simpa [f,block,mul_assoc] using h
      · intro e
        funext j
        have h := congrFun e (k*j)
        simpa [f,block,mul_assoc] using h
    simp only [distribution,equivalence]
    exact m.shift (fun x=>indicator (f x=b)) (fun _=>indicator_bounds _) (ι k)⁻¹
  · intro b hb k
    obtain ⟨u,rfl⟩ := positive_realized _ _ _ hb
    simpa [f,block,mul_assoc] using xa (u*ι k)
  · intro b d h s
    obtain ⟨u,eq⟩ := positive_realized _ _ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simpa [f,g,block,mul_assoc,relation] using xt (u*ι (θ s))

end BallierStein.Frequencies

/- BallierSteinStageDecision -/
namespace BallierStein.StageDecision
open Recode

abbrev Input (n : ℕ) := Rules (Fin 4) (Fin n)

def marks {G : Type*} [Group G] (a t : G) : Fin 4 → G := ![a,a⁻¹,t,t⁻¹]

theorem map_marks {G H : Type*} [Group G] [Group H] (π : G →* H) (a t : G) :
    π ∘ marks a t = marks (π a) (π t) := by
  funext i
  fin_cases i <;> simp [marks]

def alongA (D : Input n) (b c : Block D) :=
  CenterOK D b ∧ EdgeOK D 0 b c ∧ EdgeOK D 1 c b

def alongT (D : Input n) (b c : Block D) :=
  EdgeOK D 2 b c ∧ EdgeOK D 3 c b

instance (D : Input n) (b c : Block D) : Decidable (alongA D b c) := by unfold alongA; infer_instance
instance (D : Input n) (b c : Block D) : Decidable (alongT D b c) := by unfold alongT; infer_instance

/-- Combine the forwards and backwards tests into just two directed constraints. -/
theorem nearest_iff {G : Type*} [Group G] (a t : G) (D : Input n) (y : G → Block D) :
    NearestLegal (marks a t) D y ↔
    (∀ g, alongA D (y g) (y (g*a))) ∧ ∀ g, alongT D (y g) (y (g*t)) := by
  constructor
  · rintro ⟨hc,he⟩
    constructor
    · intro g
      refine ⟨hc g,he g 0,?_⟩
      simpa [marks,mul_assoc] using he (g*a) 1
    · intro g
      refine ⟨he g 2,?_⟩
      simpa [marks,mul_assoc] using he (g*t) 3
  · rintro ⟨ha,ht⟩
    refine ⟨fun g => (ha g).1,?_⟩
    intro g i
    fin_cases i
    · exact (ha g).2.1
    · simpa [marks,mul_assoc] using (ha (g*a⁻¹)).2.2
    · exact (ht g).1
    · simpa [marks,mul_assoc] using (ht (g*t⁻¹)).2

def windowList (D : Input n) : List ↥(window D) :=
  let ws := ([] :: D.flatMap (fun r => r.flatMap (fun e => tails e.1))).dedup
  ws.attach.map fun w => ⟨w.val, by
    simpa [window,ws] using w.property⟩

theorem windowList_complete (D : Input n) (w : ↥(window D)) : w∈windowList D := by
  unfold windowList
  apply List.mem_map.mpr
  refine ⟨⟨w.val,?_⟩,List.mem_attach _ _,rfl⟩
  simpa [window] using w.property

/-- This enumeration avoids a classical ordering of the finite block alphabet. -/
def allBlocks (D : Input (n+1)) : List (Block D) :=
  Search.assignments (List.finRange (n+1)) 0 (windowList D)

theorem allBlocks_complete (D : Input (n+1)) (b : Block D) : b∈allBlocks D :=
  Search.assignments_mem _ (fun _=>List.mem_finRange _) _ _ (windowList_complete D) b

variable {K : Type*} [Group K] [Fintype K] [DecidableEq K]

def baseBlocks (D : Input (n+1)) (ks : List K) : List (K → Block D) :=
  Search.assignments (allBlocks D) (fun _=>0) ks

omit [Group K] [Fintype K] in
theorem baseBlocks_complete (D : Input (n+1)) (ks : List K) (cover : ∀ k,k∈ks)
    (b : K → Block D) : b∈baseBlocks D ks :=
  Search.assignments_mem _ (allBlocks_complete D) _ _ cover b

def inside (D : Input n) (a : K) (b : K → Block D) := ∀ k, alongA D (b k) (b (k*a))

instance (D : Input n) (a : K) (b : K → Block D) : Decidable (inside D a b) := by
  unfold inside; infer_instance

omit [Fintype K] [DecidableEq K] in
theorem decoded_on_quotient {P : Type*} [Group P] (ι : K →* P) (a : K) (t : P)
    (D : Input n) (x : P → Block D)
    (rule : ∀ h,inside D a (fun k=>x (h*ι k)) ∧ alongT D (x h) (x (h*t))) :
    Legal (marks (ι a) t) D (decode D x) := by
  apply decode_legal
  apply (nearest_iff ..).mpr
  exact ⟨fun h=>by simpa using (rule h).1 1,fun h=>(rule h).2⟩

def blockShift (k : K) (b : K → A) := fun j => b (k*j)

def joinOK (D : Input n) {C C' : Subgroup K} (θ : C ≃* C') (b d : K → Block D) : Prop :=
  ∀ c : C, alongT D (b (θ c : K)) (d c)

instance (D : Input n) {C C' : Subgroup K} [Fintype C] (θ : C ≃* C') (b d : K → Block D) :
    Decidable (joinOK D θ b d) := by unfold joinOK; infer_instance

def weights (ks : List K) {C C' : Subgroup K} [Fintype C] (θ : C ≃* C') (a : K) (D : Input (n+1)) :=
  Balance.solveCounts (baseBlocks D ks) ks blockShift
    (fun b => decide (inside D a b)) (fun b d => decide (joinOK D θ b d))

/-- The zero-letter alphabet is rejected immediately. All other inputs are
tested by an exact rational finite linear program on blocks of the finite base. -/
def decision (ks : List K) {C C' : Subgroup K} [Fintype C] (θ : C ≃* C') (a : K) :
    {n : ℕ} → Input n → Bool
  | 0, _ => false
  | _+1, D => (weights ks θ a D).isSome

/-- A tiling of any marked image admitting invariant frequencies forces
the executable finite stage test to accept. -/
theorem accept_of_tiling {G : Type*} [Group G] (ks : List K) (cover : ∀ k,k∈ks)
    {C C' : Subgroup K} [Fintype C] (θ : C ≃* C') (a : K) (D : Input n)
    (freq : Frequencies.InvariantFrequencies G) (ι : K →* G) (t : G)
    (relation : ∀ c : C,ι (θ c : K)*t = t*ι c) (x : G → Fin n)
    (legal : Legal (marks (ι a) t) D x) : decision ks θ a D=true := by
  cases n with
  | zero => exact Fin.elim0 (x 1)
  | succ n =>
    let y := encode (marks (ι a) t) D x
    obtain ⟨ha,ht⟩ := (nearest_iff (ι a) t D y).1 (encode_legal legal)
    obtain ⟨p,q,hp,hm,hq,hr,hc,hk,hi,hj⟩ :=
      Frequencies.block_frequencies freq ι C.subtype (C'.subtype.comp θ.toMonoidHom)
        a t relation y (alongA D) (alongT D) ha ht
    apply (Balance.solveCounts_isSome (F:=ℝ) (baseBlocks D ks) (baseBlocks_complete D ks cover) ..).2
    refine ⟨p,q,hm,hp,hq,hr,hc,fun k _ b=>hk k b,?_,?_⟩
    · intro b no
      by_contra! ne
      have yes : inside D a b := hi b (lt_of_le_of_ne (hp b) (Ne.symm ne))
      simp [yes] at no
    · intro b d no
      by_contra! ne
      have yes : joinOK D θ b d := hj b d (lt_of_le_of_ne (hq b d) (Ne.symm ne))
      simp [yes] at no

/-- A finite marked quotient provides the invariant frequencies needed for the
converse test by averaging over its vertices. -/
noncomputable def finiteFrequencies (G : Type*) [Group G] [Fintype G] :
    Frequencies.InvariantFrequencies G where
  eval f := (∑ g,f g)/(Fintype.card G : ℝ)
  bounds f hf := by
    have card : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _=>(hf i).1) card.le, (div_le_one card).mpr ?_⟩
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈Finset.univ) => (hf i).2))
  const c _ := by simp [nsmul_eq_mul,Fintype.card_ne_zero]
  sum f _ _ := by rw [Finset.sum_comm]; simp [div_eq_mul_inv,Finset.sum_mul]
  shift f _ g := by
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight g) f

/-- Certificate read from a successful rational program, including the join
constraints at all corresponding associated-subgroup sites. -/
theorem successful_counts {K : Type} [Group K] [Fintype K] [DecidableEq K]
    (ks : List K) (cover : ∀ k,k∈ks) {C C' : Subgroup K} [Fintype C]
    (θ : C ≃* C') (a : K) (D : Input (n+1)) (yes : decision ks θ a D=true) :
    Nonempty (Stage.Counts C C' θ (inside D a) (alongT D)) := by
  obtain ⟨⟨p,q⟩,w⟩ := Option.isSome_iff_exists.mp (show (weights ks θ a D).isSome=true from yes)
  exact ⟨Balance.hnnCountsOfSuccess _ (baseBlocks_complete D ks cover) ks cover C C' θ _ _
    (fun b=>decide (inside D a b)) (fun b d=>decide (joinOK D θ b d))
    (fun _=>of_decide_eq_true) (fun _ _=>of_decide_eq_true) p q w⟩

theorem accepted_iff_finite_tiling {K : Type} [Group K] [Fintype K] [DecidableEq K]
    (ks : List K) (cover : ∀ k,k∈ks) {C C' : Subgroup K} [Fintype C]
    (θ : C ≃* C') (a : K) (D : Input n) :
    decision ks θ a D=true ↔
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : HNNExtension K C C' θ →* Q),
      Function.Surjective π ∧ ∃ x, Legal (marks (π (HNNExtension.of a)) (π HNNExtension.t)) D x := by
  constructor
  · intro yes
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨m⟩ := successful_counts ks cover θ a D yes
      obtain ⟨Q,g,f,π,onto,y,hy⟩ := Stage.hnn_quotient_of_counts m
      exact ⟨Q,g,f,π,onto,_,decoded_on_quotient (π.comp HNNExtension.of) a _ D y hy⟩
  · rintro ⟨Q,g,f,π,_,x,ok⟩
    classical
    let := Fintype.ofFinite Q
    apply accept_of_tiling ks cover θ a D (finiteFrequencies Q) (π.comp HNNExtension.of)
      (π HNNExtension.t) _ x ok
    intro c
    change π (HNNExtension.of (θ c : K)) * π HNNExtension.t =
      π HNNExtension.t * π (HNNExtension.of (c:K))
    rw [←map_mul,←map_mul,HNNExtension.t_mul_of]

end BallierStein.StageDecision

/- BallierSteinGrowth -/
namespace BallierStein.Growth
open Function

variable {K : Type*} [Group K] (C D : Subgroup K) (θ : C ≃* D)

/-- The regular actions of two isomorphic subgroups of a finite group are intertwined
by a permutation of the ambient group: match their right transversals. -/
theorem intertwiner [Finite K] :
    ∃ e : Equiv.Perm K, ∀ c : C, ∀ x : K, e (c*x) = (θ c : K)*e x := by
  classical
  obtain ⟨S,hs,_⟩ := C.exists_isComplement_right 1
  obtain ⟨T,ht,_⟩ := D.exists_isComplement_right 1
  have card : Nat.card S = Nat.card T := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := C))
    calc
      _ = Nat.card K := hs.card_mul_card
      _ = Nat.card D * Nat.card T := ht.card_mul_card.symm
      _ = _ := by rw [Nat.card_congr θ.toEquiv]
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite T
  let b : S ≃ T := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card)
  let e := hs.equiv.trans ((θ.toEquiv.prodCongr b).trans ht.equiv.symm)
  refine ⟨e,fun c x => ?_⟩
  change ((θ (hs.equiv (c*x)).1 : D) : K) * (b (hs.equiv (c*x)).2 : K) =
    (θ c : K) * ((θ (hs.equiv x).1 : K) * (b (hs.equiv x).2 : K))
  rw [hs.equiv_mul_left c x]
  simp [mul_assoc]

/-- Left regular action on two independent copies of the underlying set. -/
def regular (K : Type*) [Group K] : K →* Equiv.Perm (K × Bool) where
  toFun k := (Equiv.mulLeft k).prodCongr (Equiv.refl _)
  map_one' := by ext p <;> simp
  map_mul' a b := by ext p <;> simp [mul_assoc]

theorem regular_injective : Injective (regular K) := by
  intro a b h
  have := congrArg (fun e : Equiv.Perm (K × Bool) => (e (1,false)).1) h
  simpa [regular] using this

noncomputable def flipCoset (C : Subgroup K) : Equiv.Perm (K × Bool) := by
  classical
  let f (p : K × Bool) := (p.1,if p.1 ∈ C then !p.2 else p.2)
  exact ⟨f,f,fun p=>by cases p; simp [f]; split <;> simp,fun p=>by cases p; simp [f]; split <;> simp⟩

noncomputable def time (C : Subgroup K) (e : Equiv.Perm K) : Equiv.Perm (K × Bool) :=
  (flipCoset C).trans (e.prodCongr (Equiv.refl _))

theorem time_apply (e : Equiv.Perm K) (x : K) (b : Bool) :
    time C e (x,b) = (e x,by classical exact if x ∈ C then !b else b) := rfl

/-- Twisting the intertwiner between the two copies on the coset C forces genuine growth.
In this finite quotient the old base is faithful, and the conjugate of some base element
does not belong to the image of the base. -/
theorem finite_growth_witness [Finite K] (proper : C ≠ ⊤) :
    ∃ ρ : HNNExtension K C D θ →* Equiv.Perm (K × Bool),
      Injective (ρ.comp HNNExtension.of) ∧
      ∃ k : K, ρ (HNNExtension.t * HNNExtension.of k * HNNExtension.t⁻¹) ∉
        (ρ.comp HNNExtension.of).range := by
  classical
  obtain ⟨e,he⟩ := intertwiner C D θ
  let T := time C e
  have rel (c : C) : T * regular K (c:K) = regular K (θ c : K) * T := by
    ext ⟨x,b⟩ : 1
    change time C e ((c:K)*x,b) = ((θ c : K)*(time C e (x,b)).1,(time C e (x,b)).2)
    simp only [time_apply,he]
    rw [C.mul_mem_cancel_left c.2]
  let ρ := HNNExtension.lift (regular K) T rel
  have base : ρ.comp HNNExtension.of = regular K := by ext k : 1; simp [ρ]
  obtain ⟨k,hk⟩ : ∃ k : K, k ∉ C := by
    by_contra! h
    exact proper (eq_top_iff.mpr (fun x _ => h x))
  refine ⟨ρ,base ▸ regular_injective,k,?_⟩
  rw [base]
  rintro ⟨l,hl⟩
  simp [ρ,map_mul] at hl
  have ht : regular K l * T = T * regular K k := by rw [hl]; simp [mul_assoc]
  have h := congrArg (fun z : Equiv.Perm (K × Bool) => (z (1,false)).2) ht
  change (time C e (1,false)).2 = (time C e (k*1,false)).2 at h
  simp [time_apply,hk] at h

universe u

/-- A finite-base HNN with proper associated subgroup. -/
structure Stage where
  K : Type u
  [groupK : Group K]
  [finiteK : Finite K]
  C : Subgroup K
  D : Subgroup K
  theta : C ≃* D
  proper : C ≠ ⊤

instance (s : Stage) : Group s.K := s.groupK
instance (s : Stage) : Finite s.K := s.finiteK

abbrev Stage.H (s : Stage) := HNNExtension s.K s.C s.D s.theta
abbrev Stage.base (s : Stage) : s.K →* s.H := HNNExtension.of
abbrev Stage.t (s : Stage) : s.H := HNNExtension.t

/-- The newly retained quotient remembers the whole next base, as well as the
marked input quotient. This formulation can be iterated with a product of
the preceding quotient and a new tiling witness. -/
structure Extension (s : Stage.{u}) {P : Type u} [Group P] (h : s.H →* P) where
  next : Stage.{u}
  step : s.H →* next.H
  onto : Surjective step
  embed : s.K →* next.K
  faithful : Injective embed
  base_comm : step.comp s.base = next.base.comp embed
  stable_letter : step s.t = next.t
  conj_base : ∀ x : s.K, next.t * next.base (embed x) * next.t⁻¹ ∈ next.base.range
  grow : Nat.card s.K < Nat.card next.K
  Q : Type u
  [groupQ : Group Q]
  [finiteQ : Finite Q]
  quotient : next.H →* Q
  quotient_onto : Surjective quotient
  separates : Injective (quotient.comp next.base)
  project : Q →* P
  retained : (project.comp quotient).comp step = h

/-- Constructively invert an injective homomorphism over its image. -/
def rangeEquiv {G V : Type*} [Group G] [Group V] [Fintype G] [DecidableEq V]
    (f : G →* V) (hi : Injective f) : G ≃* f.range where
  toFun := f.rangeRestrict
  invFun := hi.invOfMemRange
  left_inv := hi.right_inv_of_invOfMemRange
  right_inv x := Subtype.ext (hi.left_inv_of_invOfMemRange x)
  map_mul' := map_mul _

/-- Assemble the successor from the finite growth permutation and a map to the
quotient to be retained. Its group operations and its new edge isomorphism
are executable, with the finite witness supplied as data. -/
def assemble (s : Stage.{u}) {P : Type u} [Group P] [Finite P] [DecidableEq P]
    [Fintype s.K] [DecidableEq s.K] (h : s.H →* P)
    (σ : s.H →* Equiv.Perm (s.K × Bool)) (inj : Injective (σ.comp s.base))
    (escapes : ∃ k : s.K, σ (s.t * s.base k * s.t⁻¹) ∉ (σ.comp s.base).range) : Extension s h := by
  let ρ := σ.prod h
  let U := ρ.range
  let r : s.H →* U := ρ.rangeRestrict
  let f := r.comp s.base
  let τ := r s.t
  let g := (MulAut.conj τ).toMonoidHom.comp f
  have fi : Injective f := by
    intro a b e
    exact inj (congrArg (fun z : U => z.val.1) e)
  have gi : Injective g := (MulAut.conj τ).injective.comp fi
  let B := f.range ⊔ g.range
  let F := f.codRestrict B (fun x=>(le_sup_left : f.range ≤ B) ⟨x,rfl⟩)
  let T := g.codRestrict B (fun x=>(le_sup_right : g.range ≤ B) ⟨x,rfl⟩)
  have Fi : Injective F := fun a b e => fi (congrArg Subtype.val e)
  have Ti : Injective T := fun a b e => gi (congrArg Subtype.val e)
  let _ : DecidableEq U := fun x y=>decidable_of_iff (x.val=y.val) Subtype.ext_iff.symm
  let _ : DecidableEq B := fun x y=>decidable_of_iff (x.val=y.val) Subtype.ext_iff.symm
  let eF : s.K ≃* F.range := rangeEquiv F Fi
  let eT : s.K ≃* T.range := rangeEquiv T Ti
  let iso := eF.symm.trans eT
  have isoF (x : s.K) : ((iso (eF x) : T.range) : B) = T x := by simp only [iso,MulEquiv.trans_apply,eF.symm_apply_apply]; rfl
  have grow : Nat.card s.K < Nat.card B := by
    obtain ⟨k,hk⟩ := escapes
    have out : g k ∉ f.range := by
      rintro ⟨l,eq⟩
      apply hk
      refine ⟨l,?_⟩
      have q := congrArg (fun z : U => z.val.1) eq
      change σ (s.base l) = σ s.t * σ (s.base k) * (σ s.t)⁻¹ at q
      simpa only [map_mul,map_inv,MonoidHom.comp_apply] using q
    have lt : f.range < B := lt_of_le_not_ge le_sup_left
      (fun z=>out (z ((le_sup_right : g.range ≤ B) ⟨k,rfl⟩)))
    rw [Nat.card_congr (MonoidHom.ofInjective fi).toEquiv]
    exact Set.Finite.card_lt_card (s := (f.range : Set U)) (t := (B : Set U))
      (Set.toFinite _) ⟨lt.le, lt.not_ge⟩
  have prop : F.range ≠ ⊤ := by
    intro top
    have onto := MonoidHom.range_eq_top.mp top
    have q := Nat.card_congr (Equiv.ofBijective F ⟨Fi,onto⟩)
    omega
  let s' : Stage := ⟨B,F.range,T.range,iso,prop⟩
  let base' : B →* s'.H := HNNExtension.of
  let t' : s'.H := HNNExtension.t
  have shift (x : s.K) : t' * base' (F x) = base' (T x) * t' := by
    have y := HNNExtension.t_mul_of (φ := iso) (eF x)
    rw [isoF] at y
    exact y
  have compat (c : s.C) : T c = F (s.theta c) := by
    apply Subtype.ext
    change r s.t * r (s.base c) * (r s.t)⁻¹ = r (s.base (s.theta c))
    rw [←map_inv,←map_mul,←map_mul,←HNNExtension.equiv_eq_conj]
  let step := HNNExtension.lift (φ := s.theta) (base'.comp F) t'
    (fun c : s.C => (shift c).trans (by rw [compat c]; rfl))
  have sb (x : s.K) : step (s.base x) = base' (F x) := by simp [step]
  have st : step s.t=t' := HNNExtension.lift_t ..
  have onto : Surjective step := by
    have tmem : t' ∈ step.range := ⟨s.t,st⟩
    have Fmem (x : s.K) : base' (F x) ∈ step.range := ⟨s.base x,sb x⟩
    have Tmem (x : s.K) : base' (T x) ∈ step.range := by
      rw [show base' (T x) = t' * base' (F x) * t'⁻¹ from by rw [shift]; simp]
      exact step.range.mul_mem (step.range.mul_mem tmem (Fmem x)) (step.range.inv_mem tmem)
    let M := (step.range.comap base').map B.subtype
    have contain : B ≤ M := by
      refine sup_le ?_ ?_
      · rintro _ ⟨x,rfl⟩
        exact ⟨F x,Fmem x,rfl⟩
      · rintro _ ⟨x,rfl⟩
        exact ⟨T x,Tmem x,rfl⟩
    intro z
    change z∈step.range
    induction z using HNNExtension.induction_on with
    | of x =>
      obtain ⟨y,hy,eq⟩ := contain x.property
      exact (Subtype.ext eq : y=x) ▸ hy
    | t => exact tmem
    | mul x y hx hy => exact step.range.mul_mem hx hy
    | inv x hx => exact step.range.inv_mem hx
  let incl := B.subtype
  have rel' (v : F.range) : τ * incl v = incl (iso v) * τ := by
    obtain ⟨x,rfl⟩ := eF.surjective v
    rw [isoF]
    change τ*f x=(τ*f x*τ⁻¹)*τ
    simp [mul_assoc]
  let quotient := HNNExtension.lift incl τ rel'
  have composite : quotient.comp step = r := HNNExtension.hom_ext
    (MonoidHom.ext fun x => by change quotient (step (s.base x)) = _; rw [sb]; exact HNNExtension.lift_of ..)
    (by change quotient (step s.t) = _; rw [st]; exact HNNExtension.lift_t ..)
  have qonto : Surjective quotient := by
    intro x
    obtain ⟨w,hw⟩ := ρ.rangeRestrict_surjective x
    exact ⟨step w,by change (quotient.comp step) w = _; rwa [composite]⟩
  let project : U →* P := (MonoidHom.snd _ _).comp U.subtype
  refine ⟨s',step,onto,F,Fi,MonoidHom.ext sb,st,?_,grow,U,quotient,qonto,?_,project,?_⟩
  · intro x
    exact ⟨T x,by change base' (T x) = t' * base' (F x) * t'⁻¹; rw [shift]; simp⟩
  · intro x y e
    change quotient (base' x) = quotient (base' y) at e
    simpa [quotient,base',incl] using e
  · rw [MonoidHom.comp_assoc,composite]
    rfl

theorem extend (s : Stage.{u}) {P : Type u} [Group P] [Finite P] (h : s.H →* P) :
    Nonempty (Extension s h) := by
  classical
  let _ := Fintype.ofFinite s.K
  obtain ⟨σ,i,w⟩ := finite_growth_witness s.C s.D s.theta s.proper
  exact ⟨assemble s h σ i w⟩

end BallierStein.Growth

/- BallierSteinGrowthEnumeration -/
namespace BallierStein.Growth

/-- Close an enumerated subset under multiplication and inversion, adding
new elements until a full pass discovers none. The cardinality bound is only
used by the termination proof and is erased at runtime. -/
def enumerateClosureAux {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (gens : List G) (xs : List G) (hn : xs.Nodup) (one : 1∈xs)
    (includes : gens ⊆ xs)
    (sound : ∀ x∈xs, x∈Subgroup.closure { g | g∈gens }) :
    {ys : List G // ∀ x, x∈ys ↔ x∈Subgroup.closure {g | g∈gens}} := by
  let candidates := xs.map (·⁻¹) ++ xs.flatMap (fun a => xs.map (a*·))
  let fresh := candidates.filter (fun x=>decide (x ∉ xs))
  if done : fresh=[] then
    have closed (x) (hx : x∈candidates) : x∈xs := by
      by_contra h
      have : x ∈ fresh := List.mem_filter.mpr ⟨hx,decide_eq_true h⟩
      simp [done] at this
    let S : Subgroup G :=
      { carrier := {g | g∈xs}
        one_mem' := one
        inv_mem' := fun hx=>closed _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,hx,rfl⟩))
        mul_mem' := fun hx hy=>closed _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨_,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩)) }
    have sub : Subgroup.closure {g | g∈gens} ≤ S := (Subgroup.closure_le _).mpr includes
    exact ⟨xs,fun x=>⟨sound x,fun h=>sub h⟩⟩
  else
    let y := fresh.head done
    have hy := List.mem_filter.mp (List.head_mem (l := fresh) done)
    have new : y∉xs := of_decide_eq_true hy.2
    have legal : y∈Subgroup.closure {g | g∈gens} := by
      rcases List.mem_append.mp hy.1 with inv|mul
      · obtain ⟨a,ha,eq⟩ := List.mem_map.mp inv
        change fresh.head done ∈ _
        rw [←eq]
        exact Subgroup.inv_mem _ (sound a ha)
      · obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp mul
        obtain ⟨b,hb,eq⟩ := List.mem_map.mp hm
        change fresh.head done ∈ _
        rw [←eq]
        exact Subgroup.mul_mem _ (sound a ha) (sound b hb)
    exact enumerateClosureAux gens (y::xs) (List.nodup_cons.mpr ⟨new,hn⟩)
      (.tail _ one) (fun _ h=>.tail _ (includes h)) (fun x hx=>by
        rcases List.mem_cons.mp hx with rfl|h
        · exact legal
        · exact sound _ h)
termination_by Fintype.card G - xs.length
decreasing_by
  have l := (List.nodup_cons.mpr ⟨new,hn⟩).length_le_card
  simp only [List.length_cons] at l ⊢
  omega

def enumerateClosure {G : Type*} [Group G] [DecidableEq G] [Fintype G] (gens : List G) :
    {ys : List G // ∀ x, x∈ys ↔ x∈Subgroup.closure {g | g∈gens}} :=
  enumerateClosureAux gens ((1::gens).dedup) (List.nodup_dedup _) (by simp)
    (fun _ h => List.mem_dedup.mpr (.tail _ h)) (fun _ hx=>by
      rcases List.mem_cons.mp (List.mem_dedup.mp hx) with rfl|h
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure h)

abbrev enumGenerated {G : Type*} [Group G] [DecidableEq G] [Fintype G] (gens : List G)
    (S : Subgroup G) (eq : Subgroup.closure {g | g∈gens} = S) : FinEnum S :=
  let ys := enumerateClosure gens
  let l := ys.val.attach.map fun g => (⟨g.val,eq ▸ (ys.property g.val).mp g.property⟩ : S)
  FinEnum.ofList l (by
    intro x; apply List.mem_map.mpr
    have hx := (ys.property x.val).mpr (eq ▸ x.property)
    exact ⟨⟨x.val,hx⟩,List.mem_attach ..,Subtype.ext rfl⟩)

end BallierStein.Growth

/- BallierSteinGrowthTables -/
namespace BallierStein.Growth
open Function
universe u

/-- Effective presentation of a finite-base stage, including its old generator. -/
structure Table extends Stage.{u} where
  [enumK : FinEnum K]
  [decC : DecidablePred (· ∈ C)]
  [decD : DecidablePred (· ∈ D)]
  a : K
instance (s : Table) : FinEnum s.K := s.enumK
instance (s : Table) : DecidablePred (· ∈ s.C) := s.decC
instance (s : Table) : DecidablePred (· ∈ s.D) := s.decD

structure Retainer (s : Table.{u}) where
  P : Type u
  [groupP : Group P]
  [enumP : FinEnum P]
  base : s.K →* P
  time : P
  rel : ∀ c : s.C, time * base (c:s.K) = base (s.theta c : s.K)*time
instance {s : Table} (p : Retainer s) : Group p.P := p.groupP
instance {s : Table} (p : Retainer s) : FinEnum p.P := p.enumP

def Retainer.hom {s : Table.{u}} (p : Retainer s) : s.H →* p.P :=
  HNNExtension.lift p.base p.time p.rel

def Retainer.prod {s : Table.{u}} (p q : Retainer s) : Retainer s where
  P := p.P × q.P
  base := p.base.prod q.base
  time := (p.time,q.time)
  rel c := Prod.ext (p.rel c) (q.rel c)
def Retainer.trivial (s : Table.{u}) : Retainer s where
  P := PUnit
  base := 1
  time := 1
  rel _ := rfl

/-- Enumerating the finite regular-action extensions has a decidable success test. -/
def grows (s : Table.{u}) (T : Equiv.Perm (s.K × Bool)) : Prop :=
  (∀ c : s.C, T * regular s.K (c:s.K) = regular s.K (s.theta c : s.K)*T) ∧
    ∃ k : s.K, ∀ l : s.K, regular s.K l ≠ T * regular s.K k * T⁻¹

instance (s : Table.{u}) (T : Equiv.Perm (s.K × Bool)) : Decidable (grows s T) := by
  unfold grows; infer_instance

theorem exists_grows (s : Table.{u}) : ∃ T,grows s T := by
  obtain ⟨e,he⟩ := intertwiner s.C s.D s.theta
  let T := time s.C e
  have hrel (c : s.C) : T * regular s.K (c:s.K) = regular s.K (s.theta c : s.K)*T := by
    ext ⟨x,b⟩ : 1
    change time s.C e ((c:s.K)*x,b) = ((s.theta c : s.K)*(time s.C e (x,b)).1,(time s.C e (x,b)).2)
    simp only [time_apply,he]
    rw [s.C.mul_mem_cancel_left c.2]
  obtain ⟨k,hk⟩ : ∃ k : s.K, k ∉ s.C := by
    by_contra! h
    exact s.proper (eq_top_iff.mpr (fun x _ => h x))
  refine ⟨T,hrel,k,fun l h=>?_⟩
  have h' : regular s.K l * T = T * regular s.K k := by rw [h]; simp [mul_assoc]
  have eq := congrArg (fun z : Equiv.Perm (s.K × Bool) => (z (1,false)).2) h'
  change (time s.C e (1,false)).2 = (time s.C e (k*1,false)).2 at eq
  simp [time_apply,hk] at eq

instance enumBool : FinEnum Bool := FinEnum.ofNodupList [false,true]
  (fun b => by cases b <;> simp) (by decide)
instance permEnum {α : Type u} [FinEnum α] : FinEnum (Equiv.Perm α) :=
  FinEnum.ofNodupList (permsOfList (FinEnum.toList α))
    (fun _ => mem_permsOfList_of_mem (fun x _ => FinEnum.mem_toList x))
    (nodup_permsOfList (FinEnum.nodup_toList))

/-- Unlike classical choice this extracts the first member of a fixed enumeration. -/
def first {α : Type u} [FinEnum α] (p : α → Prop) [DecidablePred p] (ex : ∃ x,p x) :
    {x // p x} :=
  (FinEnum.toList {x // p x}).head (by
    obtain ⟨x,hx⟩ := ex
    exact List.ne_nil_of_mem (FinEnum.mem_toList (⟨x,hx⟩ : {x // p x})))

def stablePermutation (s : Table.{u}) := first (grows s) (exists_grows s)

structure Successor (s : Table.{u}) (p : Retainer s) extends Extension s.toStage p.hom where
  [enumNext : FinEnum next.K]
  [decNextC : DecidablePred (· ∈ next.C)]
  [decNextD : DecidablePred (· ∈ next.D)]
  [enumQ : FinEnum Q]
instance {s : Table} {p : Retainer s} (z : Successor s p) : FinEnum z.next.K := z.enumNext
instance {s : Table} {p : Retainer s} (z : Successor s p) : DecidablePred (· ∈ z.next.C) := z.decNextC
instance {s : Table} {p : Retainer s} (z : Successor s p) : DecidablePred (· ∈ z.next.D) := z.decNextD
instance {s : Table} {p : Retainer s} (z : Successor s p) : FinEnum z.Q := z.enumQ
instance {s : Stage.{u}} {P : Type u} [Group P] {h : s.H →* P} (z : Extension s h) :
    Group z.Q := z.groupQ
instance {s : Stage.{u}} {P : Type u} [Group P] {h : s.H →* P} (z : Extension s h) :
    Finite z.Q := z.finiteQ

def Successor.nextTable {s : Table.{u}} {p : Retainer s} (z : Successor s p) : Table.{u} where
  toStage := z.next
  a := z.embed s.a
def Successor.keep {s : Table.{u}} {p : Retainer s} (z : Successor s p) : Retainer z.nextTable where
  P := z.Q
  base := z.quotient.comp z.next.base
  time := z.quotient z.next.t
  rel := fun (c : z.next.C) => by
    change z.quotient z.next.t * z.quotient (z.next.base c.val) = z.quotient (z.next.base (z.next.theta c).val) * z.quotient z.next.t
    simpa only [map_mul] using congrArg z.quotient (HNNExtension.t_mul_of (φ := z.next.theta) c)

theorem Successor.keep_hom {s : Table.{u}} {p : Retainer s} (z : Successor s p) :
    z.keep.hom = z.quotient := by
  apply HNNExtension.hom_ext
  · exact MonoidHom.ext fun x => HNNExtension.lift_of (φ := z.next.theta)
      z.keep.base z.keep.time z.keep.rel x
  · exact HNNExtension.lift_t (φ := z.next.theta) z.keep.base z.keep.time z.keep.rel

abbrev rangeMem {G V : Type*} [Group G] [Group V] [Fintype G] [DecidableEq V] (f : G →* V) :
    DecidablePred (·∈f.range) := fun y=>decidable_of_iff (∃ x, f x = y) Iff.rfl

/-- The canonical finite generators for the full image of an HNN stage. -/
def imageGenerators (s : Stage) [FinEnum s.K] {V : Type*} [Group V] [DecidableEq V]
    (r : s.H →* V) := insert (r s.t) ((Finset.univ : Finset s.K).image (r.comp s.base))

theorem imageClosure (s : Stage) [FinEnum s.K] {V : Type*} [Group V] [DecidableEq V]
    (r : s.H →* V) :
    Subgroup.closure (↑(imageGenerators s r) : Set V) = r.range := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Finset.mem_insert.mp hx with eq|hx
    · exact eq ▸ ⟨s.t,rfl⟩
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨s.base k,rfl⟩
  · rintro _ ⟨x,rfl⟩
    induction x using HNNExtension.induction_on with
    | of k => exact Subgroup.subset_closure (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
    | t => exact Subgroup.subset_closure (Finset.mem_insert_self ..)
    | mul x y hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
    | inv x hx => rw [map_inv]; exact Subgroup.inv_mem _ hx

def pairGenerators {K V : Type*} [Group K] [Group V] [Fintype K] [DecidableEq V] (f g : K →* V) :=
  (Finset.univ.image f) ∪ (Finset.univ.image g)

theorem pairClosure {K V : Type*} [Group K] [Group V] [Fintype K] [DecidableEq V] (f g : K →* V) :
    Subgroup.closure (↑(pairGenerators f g) : Set V) = f.range ⊔ g.range := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact (le_sup_left : f.range≤_) ⟨k,rfl⟩
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact (le_sup_right : g.range≤_) ⟨k,rfl⟩
  · apply sup_le
    · rintro _ ⟨k,rfl⟩
      exact Subgroup.subset_closure (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
    · rintro _ ⟨k,rfl⟩
      exact Subgroup.subset_closure (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))

/-- One executable successor step on a finite marked table and a finite quotient to retain. -/
def next (s : Table.{u}) (p : Retainer s) : Successor s p := by
  let W := stablePermutation s
  let σ := HNNExtension.lift (regular s.K) W.val W.property.1
  have base : σ.comp s.base = regular s.K := by
    ext k : 1; simp [σ,Stage.base]
  have inj : Injective (σ.comp s.base) := base ▸ regular_injective
  have escapes : ∃ k, σ (s.t * s.base k * s.t⁻¹) ∉ (σ.comp s.base).range := by
    obtain ⟨k,hk⟩ := W.property.2
    refine ⟨k,?_⟩
    rw [base]
    rintro ⟨l,h⟩
    exact hk l (by simpa [σ,Stage.t,Stage.base] using h)
  let z := assemble s.toStage p.hom σ inj escapes
  let ρ := σ.prod p.hom
  let U := ρ.range
  let us := ρ s.t :: (FinEnum.toList s.K).map (ρ.comp s.base)
  have useed : {g | g∈us} = (imageGenerators s.toStage ρ : Set _) := by
    ext x; simp [us,imageGenerators]
  let enumU : FinEnum U := enumGenerated us U (by rw [useed]; exact imageClosure s.toStage ρ)
  letI : FinEnum U := enumU
  let f := ρ.rangeRestrict.comp s.base
  let g := (MulAut.conj (ρ.rangeRestrict s.t)).toMonoidHom.comp f
  let B := f.range ⊔ g.range
  let bs := (FinEnum.toList s.K).map f ++ (FinEnum.toList s.K).map g
  have bseed : {x | x∈bs} = (pairGenerators f g : Set _) := by
    ext y; simp [bs,pairGenerators]
  let enumB : FinEnum B := enumGenerated bs B (by rw [bseed]; exact pairClosure f g)
  let F := f.codRestrict B (fun x => (le_sup_left : f.range≤B) ⟨x,rfl⟩)
  let T := g.codRestrict B (fun x => (le_sup_right : g.range≤B) ⟨x,rfl⟩)
  letI : FinEnum B := enumB
  exact { toExtension := z, enumNext := enumB, decNextC := rangeMem F, decNextD := rangeMem T, enumQ := enumU }

end BallierStein.Growth

/- BallierSteinRetainer -/
namespace BallierStein.Search

/-- Install the certified multiplication table as a group. Its operations are
the finite search output, so later tower stages can compute with this group. -/
abbrev tableGroup {K A : Type} [Group K] [Fintype K] [DecidableEq K] [Fintype A]
    {C D : Subgroup K} {θ : C ≃* D} {inside : (K → A) → Prop} {edge : A → A → Prop}
    {n : ℕ} (v : Table K A n) (ok : v.Valid C D θ inside edge) : Group (Site n) :=
  letI : Mul (Site n) := ⟨fun x y=>v.mul (x,y)⟩
  letI : One (Site n) := ⟨v.unit⟩
  letI : Inv (Site n) := ⟨v.inv⟩
  Group.ofLeftAxioms ok.1 ok.2.1 ok.2.2.1

/-- The extracted certified table carries both the marked map needed for
the next HNN extension and the colour of every vertex. -/
def tiledRetainer {A : Type} [Fintype A] (s : Growth.Table.{0})
    (inside : (s.K → A) → Prop) (edge : A → A → Prop)
    [DecidablePred inside] [DecidableRel edge] (colors : List A) (cs_all : ∀ c,c∈colors)
    (h : Nonempty (Stage.Counts s.C s.D s.theta inside edge)) :
    (p : Growth.Retainer s) × {x : p.P → A // ∀ g,
        inside (fun k=>x (g*p.base k)) ∧ edge (x g) (x (g*p.time))} :=
  let found := extract s.C s.D s.theta inside edge (FinEnum.toList s.K) FinEnum.mem_toList colors cs_all h
  let v := found.2.val
  let ok := found.2.property
  letI := tableGroup v ok
  let keep : Growth.Retainer s := {
    P := Site found.1
    base := {toFun := v.base, map_one' := ok.2.2.2.1, map_mul' := ok.2.2.2.2.1}
    time := v.time
    rel := ok.2.2.2.2.2.1 }
  ⟨keep, v.color, ok.2.2.2.2.2.2⟩

end BallierStein.Search

/- BallierSteinCertifiedStage -/
namespace BallierStein.StageDecision
open Recode Growth

/-- The answer calculated at an individual finite-base stage for its scheduled input. -/
def bit (s : Table.{0}) (D : Input n) : Bool :=
  decision (FinEnum.toList s.K) s.theta s.a D

/-- On the positive branch return both the finite marked group and its legal
colouring. The search for finite tables is total by the integral certificate. -/
def positive (s : Table.{0}) : {n : ℕ} → (D : Input n) → bit s D=true →
    (p : Retainer s) × {x : p.P → Fin n // Legal (marks (p.base s.a) p.time) D x}
  | 0, _, yes => by contradiction
  | n+1, D, yes =>
    let cert := successful_counts _ FinEnum.mem_toList s.theta s.a D yes
    let pair := Search.tiledRetainer s (inside D s.a) (alongT D) (allBlocks D) (allBlocks_complete D) cert
    ⟨pair.1,decode D pair.2.val,decoded_on_quotient pair.1.base s.a _ D _ pair.2.property⟩

/-- Negative decisions retain the trivial map. Positive decisions retain the
particular finite marked map exhibited by the stage algorithm. -/
def select (s : Table.{0}) (D : Input n) : Retainer s :=
  if h : bit s D=true then (positive s D h).1 else .trivial s

theorem selected_coloring (s : Table.{0}) (D : Input n) (yes : bit s D=true) :
    ∃ x, Legal (marks ((select s D).base s.a) (select s D).time) D x := by
  let legal (p : Retainer s) := ∃ x, Legal (marks (p.base s.a) p.time) D x
  change legal (select s D)
  have eq : select s D = (positive s D yes).1 := dif_pos yes
  rw [eq]
  exact ⟨_,(positive s D yes).2.property⟩

end BallierStein.StageDecision

/- BallierSteinInputs -/
namespace BallierStein
open Recode

/-- The alphabet size is part of the input. Directions, in order, are a,
a inverse, t, and t inverse. A pattern is a finite list of word/colour pairs. -/
abbrev RuleCode := (n : ℕ) × Rules (Fin 4) (Fin n)

/-- The zero-th stage handles the empty list on one colour. Positive indices
decode every alphabet and rule list, with invalid encodings sent to that same
input. This enumeration has a computable right inverse. -/
def scheduled : ℕ → RuleCode
  | 0 => ⟨1,[]⟩
  | i+1 => (Encodable.decode (α := RuleCode) i).getD ⟨1,[]⟩

def stageIndex (D : RuleCode) := if D=⟨1,[]⟩ then 0 else Encodable.encode D + 1

@[simp] theorem scheduled_index (D : RuleCode) : scheduled (stageIndex D)=D := by
  by_cases h : D=⟨1,[]⟩ <;> simp [stageIndex,scheduled,h]

/-- A finite quotient and a coloring on it whose pullback obeys the input. -/
def PeriodicWitness {G : Type*} [Group G] {L A : Type*}
    (marks : L → G) (D : Rules L A) : Prop :=
  ∃ (P : Type) (_ : Group P) (_ : Finite P) (π : G →* P), Function.Surjective π ∧
    ∃ c : P → A, Legal (π ∘ marks) D c

theorem PeriodicWitness.nonempty {G : Type*} [Group G] {L A : Type*} {m : L → G}
    {D : Rules L A} (p : PeriodicWitness m D) : ∃ x, Legal m D x := by
  obtain ⟨P,inst,_,π,_,c,h⟩ := p
  exact ⟨_,legal_pullback π m D c h⟩

def renameRules {A B L : Type*} (f : A → B) (D : Rules L A) : Rules L B :=
  D.map (List.map (fun e => (e.1,f e.2)))

theorem legal_rename_iff {G A B L : Type*} [Monoid G] {m : L → G} (e : A ≃ B)
    (D : Rules L A) (x : G → A) : Legal m (renameRules e D) (e ∘ x) ↔ Legal m D x := by
  constructor
  · intro h g r hr bad
    apply h g _ (List.mem_map_of_mem hr)
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact congrArg e (bad v hv)
  · intro h g s hs bad
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact h g r hr fun v hv => e.injective (bad _ (List.mem_map_of_mem hv))

theorem finite_alphabet_periodic {G L : Type*} [Group G] (m : L → G)
    (indexed : ∀ n (D : Rules L (Fin n)), (∃ x,Legal m D x) → PeriodicWitness m D)
    {A : Type*} [Finite A] (D : Rules L A) (h : ∃ x, Legal m D x) : PeriodicWitness m D := by
  classical
  let := Fintype.ofFinite A
  let e := Fintype.equivFin A
  obtain ⟨x,hx⟩ := h
  obtain ⟨P,inst,fin,π,onto,c,hc⟩ := indexed _ (renameRules e D)
    ⟨_,(legal_rename_iff e D x).mpr hx⟩
  refine ⟨P,inst,fin,π,onto,e.symm ∘ c,(legal_rename_iff e D _).mp ?_⟩
  simpa [Function.comp_def] using hc

end BallierStein

namespace BallierStein
open Recode

/-- Arbitrary offsets in the group are equivalent to word offsets when the
signed generators represent every element. -/
def GroupLegal {G A : Type*} [Group G] (D : List (List (G × A))) (x : G → A) : Prop :=
  ∀ g, ∀ r ∈ D, ¬ ∀ e ∈ r, x (g*e.1) = e.2

theorem represent_offsets {G A L : Type*} [Group G] (m : L → G)
    (surj : Function.Surjective (evalWord m)) (D : List (List (G × A))) :
    ∃ D' : Rules L A, ∀ x : G → A, Legal m D' x ↔ GroupLegal D x := by
  choose w hw using surj
  let tr (e : G × A) := (w e.1,e.2)
  refine ⟨D.map (List.map tr),fun x => ⟨?_,?_⟩⟩
  · intro h g r hr bad
    apply h g _ (List.mem_map_of_mem hr)
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    simpa [tr,hw] using bad e he
  · intro h g r hr bad
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    apply h g v hv
    intro e he
    simpa [tr,hw] using bad (tr e) (List.mem_map_of_mem he)

end BallierStein

namespace BallierStein
open Recode

/-- A homomorphism into a colored finite group can be replaced by an
epimorphism onto its image without changing any of the observed colors. -/
theorem periodic_of_finite_image {P : Type} {G L A : Type*} [Group G] [Group P] [Finite P]
    (f : G →* P) (m : L → G) (D : Rules L A) (c : P → A) (hc : Legal (f ∘ m) D c)
    : PeriodicWitness m D := by
  refine ⟨f.range,inferInstance,inferInstance,f.rangeRestrict,f.rangeRestrict_surjective,c ∘ f.range.subtype,?_⟩
  exact legal_pullback f.range.subtype (f.rangeRestrict ∘ m) D c hc

end BallierStein

/- BallierSteinGroupOffsets -/
namespace BallierStein
open Recode

/-- Every group element has a word in the two generators and their inverses. -/
theorem signed_word_surjective {G : Type*} [Group G] (a t : G)
    (generated : Subgroup.closure ({a,t} : Set G) = ⊤) :
    Function.Surjective (evalWord (StageDecision.marks a t)) := by
  intro g
  have hg : g ∈ Subgroup.closure ({a,t} : Set G) := by rw [generated]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨w, rfl⟩ := ih
    rcases Set.mem_insert_iff.mp hx with rfl | ht
    · exact ⟨0 :: w, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact ⟨2 :: w, rfl⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨w, rfl⟩ := ih
    rcases Set.mem_insert_iff.mp hx with rfl | ht
    · exact ⟨1 :: w, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact ⟨3 :: w, rfl⟩

/-- A point of the original group-offset subshift factors through a finite group quotient. -/
def GroupPeriodicWitness {G A : Type*} [Group G] (D : List (List (G × A))) : Prop :=
  ∃ (P : Type) (_ : Group P) (_ : Finite P) (π : G →* P), Function.Surjective π ∧
    ∃ c : P → A, GroupLegal D (c ∘ π)

/-- Periodic points for word-encoded subshifts give periodic points for arbitrary
finite patterns on group elements, with the same quotient and the same coloring. -/
theorem finite_offsets_periodic {G A L : Type*} [Group G] (m : L → G)
    (surj : Function.Surjective (evalWord m))
    (periodic : ∀ W : Rules L A, (∃ x, Legal m W x) → PeriodicWitness m W)
    (D : List (List (G × A))) (tiling : ∃ x, GroupLegal D x) : GroupPeriodicWitness D := by
  obtain ⟨W, hW⟩ := represent_offsets m surj D
  obtain ⟨x, hx⟩ := tiling
  obtain ⟨P, instP, finP, π, onto, c, hc⟩ := periodic W ⟨x, (hW x).mpr hx⟩
  exact ⟨P, instP, finP, π, onto, c, (hW (c ∘ π)).mp (legal_pullback π m W c hc)⟩

end BallierStein

/- BallierSteinLimit -/
namespace BallierStein

/-- The two letters correspond to the marked generators (a,t). -/
abbrev MarkedWords := FreeGroup Bool

/-- Marked epimorphisms give increasing kernels in the same free group. -/
structure MarkedTower where
  relations : ℕ → Subgroup MarkedWords
  normal : ∀ i, (relations i).Normal
  increasing : Monotone relations

namespace MarkedTower

instance (T : MarkedTower) (i : ℕ) : (T.relations i).Normal := T.normal i

variable (T : MarkedTower)

abbrev Stage (i : ℕ) := MarkedWords ⧸ T.relations i
abbrev limitRelations := ⨆ i, T.relations i
abbrev Limit := MarkedWords ⧸ T.limitRelations
abbrev wordMap := QuotientGroup.mk' T.limitRelations
abbrev stageWord (i : ℕ) := QuotientGroup.mk' (T.relations i)

/-- Two words agree in the limit precisely when they agree at some finite stage. -/
theorem eq_iff_eventually (x y : MarkedWords) :
    T.wordMap x = T.wordMap y ↔ ∃ i, T.stageWord i x = T.stageWord i y := by
  change (x : T.Limit) = y ↔ ∃ i, (x : T.Stage i) = y
  simp only [QuotientGroup.eq_iff_div_mem]
  exact Subgroup.mem_iSup_of_directed T.increasing.directed_le

theorem generated : Subgroup.closure (Set.range (fun b : Bool => T.wordMap (FreeGroup.of b))) = ⊤ := by
  apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mp
  have same : FreeGroup.lift (fun b : Bool => T.wordMap (FreeGroup.of b)) = T.wordMap := by
    apply FreeGroup.ext_hom
    simp
  rw [same]
  exact QuotientGroup.mk'_surjective _

/-- Every stage maps onto the marked limit. -/
def toLimit (i : ℕ) : T.Stage i →* T.Limit :=
  QuotientGroup.lift (T.relations i) T.wordMap (by
    change T.relations i ≤ (QuotientGroup.mk' T.limitRelations).ker
    rw [QuotientGroup.ker_mk']
    exact le_iSup _ i)

@[simp] theorem toLimit_word (i : ℕ) (w : MarkedWords) :
    T.toLimit i (T.stageWord i w) = T.wordMap w := rfl

theorem toLimit_surjective (i : ℕ) : Function.Surjective (T.toLimit i) := by
  intro y
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective T.limitRelations y
  exact ⟨T.stageWord i w, rfl⟩

variable {P : ℕ → Type*} [∀ i, Group (P i)]

/-- At step (i), the algorithm saves a marked quotient through stage (i+1).
Projection to the previously saved product is a homomorphism preserving the marks. -/
structure Retention (T : MarkedTower) (P : ℕ → Type*) [∀ i, Group (P i)] where
  saved : (i : ℕ) → T.Stage (i+1) →* P i
  onto : ∀ i, Function.Surjective (saved i)
  previous : (i : ℕ) → P (i+1) →* P i
  coherent : ∀ i w, previous i (saved (i+1) (T.stageWord (i+2) w)) = saved i (T.stageWord (i+1) w)

variable {T} (R : Retention T P)

def Retention.marked (i : ℕ) : MarkedWords →* P i := (R.saved i).comp (T.stageWord (i+1))

theorem Retention.kernels_decreasing (i : ℕ) : (R.marked (i+1)).ker ≤ (R.marked i).ker := by
  intro w hw
  change R.saved i (T.stageWord (i+1) w) = 1
  rw [←R.coherent i w]
  change R.saved (i+1) (T.stageWord (i+2) w) = 1 at hw
  exact (congrArg (R.previous i) hw).trans (map_one _)

theorem Retention.all_relations_preserved (i : ℕ) : T.limitRelations ≤ (R.marked i).ker := by
  apply iSup_le
  intro j
  let k := max i j
  have reverse : Antitone fun n => (R.marked n).ker :=
    antitone_nat_of_succ_le (R.kernels_decreasing)
  apply le_trans (T.increasing (show j ≤ k+1 from (le_max_right i j).trans (Nat.le_succ k)))
  apply le_trans _ (reverse (le_max_left i j))
  intro w hw
  change R.saved k (T.stageWord (k+1) w) = 1
  have h : T.stageWord (k+1) w = 1 := (QuotientGroup.eq_one_iff w).mpr hw
  rw [h,map_one]

def Retention.descend (i : ℕ) : T.Limit →* P i :=
  QuotientGroup.lift T.limitRelations (R.marked i) (R.all_relations_preserved i)

@[simp] theorem Retention.descend_word (i : ℕ) (w : MarkedWords) :
    R.descend i (T.wordMap w) = R.saved i (T.stageWord (i+1) w) := rfl

theorem Retention.descend_surjective (i : ℕ) : Function.Surjective (R.descend i) := by
  intro y
  obtain ⟨h,rfl⟩ := R.onto i y
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (T.relations (i+1)) h
  exact ⟨T.wordMap w,rfl⟩

@[simp] theorem Retention.descend_toLimit (i : ℕ) (h : T.Stage (i+1)) :
    R.descend i (T.toLimit (i+1) h) = R.saved i h := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (T.relations (i+1)) h
  rfl

end MarkedTower

/-- A tower as supplied by a construction with varying stage groups. All stages
are generated by the same two marks, and the transition maps respect them. -/
structure MarkedStages (H : ℕ → Type*) [∀ i, Group (H i)] where
  evaluate : (i : ℕ) → MarkedWords →* H i
  onto : ∀ i, Function.Surjective (evaluate i)
  transition : (i : ℕ) → H i →* H (i+1)
  compatible : ∀ i w, transition i (evaluate i w) = evaluate (i+1) w

namespace MarkedStages
variable {H : ℕ → Type*} [∀ i, Group (H i)] (A : MarkedStages H)

def tower : MarkedTower where
  relations i := (A.evaluate i).ker
  normal _ := inferInstance
  increasing := monotone_nat_of_le_succ fun i w hw => by
    change A.evaluate (i+1) w = 1
    rw [← A.compatible i w]
    exact (congrArg (A.transition i) hw).trans (map_one _)

noncomputable def realize (i : ℕ) : A.tower.Stage i ≃* H i :=
  QuotientGroup.quotientKerEquivOfSurjective (A.evaluate i) (A.onto i)

@[simp] theorem realize_word (i : ℕ) (w : MarkedWords) :
    A.realize i (A.tower.stageWord i w) = A.evaluate i w := rfl

noncomputable def project (i : ℕ) : H i →* A.tower.Limit :=
  (A.tower.toLimit i).comp (A.realize i).symm.toMonoidHom

@[simp] theorem project_evaluate (i : ℕ) (w : MarkedWords) :
    A.project i (A.evaluate i w) = A.tower.wordMap w := by
  change A.tower.toLimit i ((A.realize i).symm (A.evaluate i w)) = _
  rw [← A.realize_word i w, MulEquiv.symm_apply_apply]
  rfl

theorem project_surjective (i : ℕ) : Function.Surjective (A.project i) :=
  (A.tower.toLimit_surjective i).comp (A.realize i).symm.surjective

theorem project_transition (i : ℕ) (x : H i) :
    A.project (i+1) (A.transition i x) = A.project i x := by
  obtain ⟨w,rfl⟩ := A.onto i x
  rw [A.compatible, project_evaluate, project_evaluate]

def productRetention {P : ℕ → Type*} [∀ i, Group (P i)]
    (saved : (i : ℕ) → H (i+1) →* P i) (onto : ∀ i, Function.Surjective (saved i))
    (back : (i : ℕ) → P (i+1) →* P i)
    (coh : ∀ i x, back i (saved (i+1) (A.transition (i+1) x)) = saved i x) :
    A.tower.Retention P where
  saved i := (saved i).comp (QuotientGroup.kerLift (A.evaluate (i+1)))
  onto i := (onto i).comp (A.realize (i+1)).surjective
  previous := back
  coherent i w := by
    change back i (saved (i+1) (A.evaluate (i+2) w)) = saved i (A.evaluate (i+1) w)
    rw [←A.compatible (i+1) w, coh]

end MarkedStages

end BallierStein

/- BallierSteinTower -/
namespace BallierStein.Tower
open Growth Function

/-- The initial finite base is cyclic of order two and the edge subgroup is trivial. -/
def first : Stage where
  K := Multiplicative (Fin 2)
  finiteK := (inferInstance : Finite (Fin 2))
  C := ⊥
  D := ⊥
  theta := MulEquiv.refl _
  proper := by
    intro eq
    have h : Multiplicative.ofAdd (1 : Fin 2) ∈ (⊥ : Subgroup (Multiplicative (Fin 2))) := eq ▸ Subgroup.mem_top _
    exact (by decide : Multiplicative.ofAdd (1 : Fin 2) ≠ 1) h

def marks (s : Stage) (a : s.K) : MarkedWords →* s.H :=
  FreeGroup.lift fun b => if b then s.t else s.base a

def firstA : first.K := Multiplicative.ofAdd (1 : Fin 2)

theorem first_onto : Surjective (marks first firstA) := by
  let f := marks first firstA
  have a : first.base firstA ∈ f.range := ⟨FreeGroup.of false,by simp [f,marks]⟩
  have t : first.t ∈ f.range := ⟨FreeGroup.of true,by simp [f,marks]⟩
  intro g
  change g∈f.range
  induction g using HNNExtension.induction_on with
  | of x =>
    have disj : x=1 ∨ x=firstA := by
      have hz : ∀ z : Fin 2, z=0 ∨ z=1 := by decide
      exact hz (Multiplicative.toAdd x)
    rcases disj with rfl|rfl
    · exact first.base.map_one ▸ f.range.one_mem
    · exact a
  | t => exact t
  | mul _ _ h k => exact f.range.mul_mem h k
  | inv _ h => exact f.range.inv_mem h

end BallierStein.Tower

/- BallierSteinInitial -/
namespace BallierStein.Tower

/-- The executable first stage, with cyclic base of order two, trivial edge
subgroups and the nonidentity base element as the first mark. -/
def initialTable : Growth.Table.{0} where
  toStage := first
  enumK := (inferInstance : FinEnum (Fin 2))
  decC k := (inferInstance : DecidableEq (Fin 2)) k (0 : Fin 2)
  decD k := (inferInstance : DecidableEq (Fin 2)) k (0 : Fin 2)
  a := firstA

theorem initialTable_onto : Function.Surjective (marks initialTable.toStage initialTable.a) :=
  first_onto

end BallierStein.Tower

/- BallierSteinTrace -/
noncomputable section
namespace BallierStein.Tower
open Growth Function

/-- The mathematical data recorded from one run of the finite-table algorithm.
All fields refer to the same sequence. In particular the saved quotient of a
step is a quotient of the next stage. -/
structure Trace where
  s : ℕ → Stage.{0}
  a : (i : ℕ) → (s i).K
  first_onto : Surjective (marks (s 0) (a 0))
  step : (i : ℕ) → (s i).H →* (s (i+1)).H
  onto : ∀ i, Surjective (step i)
  embed : (i : ℕ) → (s i).K →* (s (i+1)).K
  base_comm : ∀ i, (step i).comp (s i).base = (s (i+1)).base.comp (embed i)
  stable_letter : ∀ i, step i (s i).t = (s (i+1)).t
  mark_step : ∀ i, embed i (a i) = a (i+1)
  conj_base : ∀ i x, (s (i+1)).t * (s (i+1)).base (embed i x) * (s (i+1)).t⁻¹ ∈ (s (i+1)).base.range
  grow : ∀ i,Nat.card (s i).K < Nat.card (s (i+1)).K
  Q : ℕ → Type
  [groupQ : ∀ i,Group (Q i)]
  [finiteQ : ∀ i,Finite (Q i)]
  quotient : (i : ℕ) → (s (i+1)).H →* Q i
  quotient_onto : ∀ i, Surjective (quotient i)
  separates : ∀ i,Injective ((quotient i).comp (s (i+1)).base)
  back : (i : ℕ) → Q (i+1) →* Q i
  retain_prev : ∀ i, ((back i).comp (quotient (i+1))).comp (step (i+1)) = quotient i

namespace Trace
instance (T : Trace) (i : ℕ) : Group (T.Q i) := T.groupQ i
instance (T : Trace) (i : ℕ) : Finite (T.Q i) := T.finiteQ i
variable (T : Trace)

theorem step_marks (i : ℕ) :
    (T.step i).comp (marks (T.s i) (T.a i)) = marks (T.s (i+1)) (T.a (i+1)) := by
  apply FreeGroup.ext_hom
  intro b
  cases b
  · simpa [marks,T.mark_step] using DFunLike.congr_fun (T.base_comm i) (T.a i)
  · simpa [marks] using T.stable_letter i

def stages : MarkedStages (fun i => (T.s i).H) where
  evaluate i := marks _ (T.a i)
  onto i := by
    induction i with
    | zero => exact T.first_onto
    | succ i ih =>
      rw [←T.step_marks i]
      exact (T.onto i).comp ih
  transition := T.step
  compatible i w := DFunLike.congr_fun (T.step_marks i) w

abbrev G := T.stages.tower.Limit

def retention : T.stages.tower.Retention T.Q :=
  T.stages.productRetention T.quotient T.quotient_onto T.back
    (fun i x => DFunLike.congr_fun (T.retain_prev i) x)

theorem project_quotient (i : ℕ) (x : (T.s (i+1)).H) :
    T.retention.descend i (T.stages.project (i+1) x) = T.quotient i x := by
  obtain ⟨w,rfl⟩ := T.stages.onto (i+1) x
  rw [MarkedStages.project_evaluate]
  rfl

/-- The selected marked map on the current stage factors through the limit.
This works even if the supplied finite coloring table has unused vertices. -/
theorem lift_selected (i : ℕ) {P : Type*} [Group P]
    (selected : (T.s i).H →* P) (p : T.Q i →* P)
    (factors : (p.comp (T.quotient i)).comp (T.step i) = selected) :
    ∃ F : T.G →* P, F.comp (T.stages.project i) = selected := by
  refine ⟨p.comp (T.retention.descend i),MonoidHom.ext fun x => ?_⟩
  change p (T.retention.descend i (T.stages.project i x)) = _
  rw [←T.stages.project_transition i x,T.project_quotient]
  exact DFunLike.congr_fun factors x

abbrev limitBase (i : ℕ) : (T.s i).K →* T.G := (T.stages.project i).comp (T.s i).base

theorem base_faithful (i : ℕ) : Injective (T.limitBase (i+1)) := by
  intro x y eq
  apply T.separates i
  have h := congrArg (T.retention.descend i) eq
  change T.retention.descend i (T.stages.project (i+1) ((T.s (i+1)).base x)) =
    T.retention.descend i (T.stages.project (i+1) ((T.s (i+1)).base y)) at h
  rw [T.project_quotient,T.project_quotient] at h
  exact h

theorem unbounded : ∀ n : ℕ, ∃ H : Subgroup T.G, Finite H ∧ n < Nat.card H := by
  have card (i : ℕ) : i ≤ Nat.card (T.s i).K := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (T.grow i))
  intro n
  let e := MonoidHom.ofInjective (T.base_faithful n)
  exact ⟨_,Finite.of_equiv _ e.toEquiv,(Nat.lt_succ_self n).trans_le
    ((card (n+1)).trans_eq (Nat.card_congr e.toEquiv))⟩

end Trace
end BallierStein.Tower
end

/- BallierSteinLayers -/
noncomputable section
namespace BallierStein.Tower.Trace
open Growth Function

variable (T : Trace)

def limitA : T.G := T.stages.tower.wordMap (FreeGroup.of false)
def limitT : T.G := T.stages.tower.wordMap (FreeGroup.of true)

@[simp] theorem project_mark (n : ℕ) : T.limitBase n (T.a n)=limitA T := by
  have h := T.stages.project_evaluate n (FreeGroup.of false)
  change T.stages.project n (marks _ (T.a n) (FreeGroup.of false)) = _ at h
  simpa [marks,limitA,limitBase] using h

@[simp] theorem project_letter (n : ℕ) : T.stages.project n (T.s n).t=limitT T := by
  have h := T.stages.project_evaluate n (FreeGroup.of true)
  change T.stages.project n (marks _ _ (FreeGroup.of true)) = _ at h
  simpa [marks,limitT] using h

theorem limitBase_embed (n : ℕ) (k : (T.s n).K) :
    T.limitBase (n+1) (T.embed n k) = T.limitBase n k := by
  have h := DFunLike.congr_fun (T.base_comm n) k
  change T.stages.project (n+1) ((T.s (n+1)).base _) = _
  rw [←show T.step n ((T.s n).base k) = (T.s (n+1)).base _ from h]
  exact T.stages.project_transition n _

theorem limitBase_shift (n : ℕ) {z} (hz : z∈(T.limitBase n).range) :
    limitT T*z*(limitT T)⁻¹∈(T.limitBase (n+1)).range := by
  obtain ⟨k,rfl⟩ := hz
  obtain ⟨y,hy⟩ := T.conj_base n k
  refine ⟨y,?_⟩
  have e := congrArg (T.stages.project (n+1)) hy
  change T.limitBase (n+1) y = T.stages.project (n+1)
    ((T.s (n+1)).t*(T.s (n+1)).base (T.embed n k)*(T.s (n+1)).t⁻¹) at e
  simp only [map_mul,map_inv,project_letter] at e
  change _ = _ * T.limitBase (n+1) _ * _ at e
  rw [limitBase_embed] at e
  exact e

theorem layer_conjugates (n j : ℕ) (hj : j≤n) :
    (limitT T)^j * limitA T * ((limitT T)^j)⁻¹ ∈ (T.limitBase n).range := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j=0 := by omega
    simpa using (show limitA T∈(T.limitBase 0).range from ⟨_,project_mark ..⟩)
  | succ n ih =>
    cases j with
    | zero => simpa using (show limitA T∈(T.limitBase (n+1)).range from ⟨_,project_mark ..⟩)
    | succ j =>
      have e := limitBase_shift T n (ih j (by omega))
      simpa [pow_succ',mul_assoc] using e

/-- For every choice of retained finite tilings the resulting group admits
the invariant frequencies used to rule out false negative certificates. -/
theorem invariant_limit : Nonempty (Frequencies.InvariantFrequencies (T.G)) := by
  classical
  let K (n : ℕ) := (T.limitBase n).range
  let (n : ℕ) : Finite (K n) := Finite.of_surjective _ (T.limitBase n).rangeRestrict_surjective
  let (n : ℕ) : Fintype (K n) := Fintype.ofFinite _
  apply Frequencies.invariant_frequencies (limitA T) (limitT T) _ K (layer_conjugates T)
  rw [←T.stages.tower.generated]
  congr 1
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  · rintro ⟨b,rfl⟩
    cases b <;> simp [limitA,limitT]

end BallierStein.Tower.Trace
end

/- BallierSteinDomino -/
namespace BallierStein.Domino
open Growth Recode StageDecision

/-- The computational state keeps the whole preceding marked quotient. -/
structure State where
  table : Growth.Table.{0}
  previous : Retainer table

def selected (i : ℕ) (s : Growth.Table.{0}) := select s (scheduled i).2

def advance (i : ℕ) (s : State) :=
  Growth.next s.table (s.previous.prod (selected i s.table))

def run : ℕ → State
  | 0 => ⟨Tower.initialTable,.trivial _⟩
  | i+1 =>
    let e := advance i (run i)
    ⟨e.nextTable,e.keep⟩

abbrev stage (i : ℕ) := (run i).table
abbrev successor (i : ℕ) := advance i (run i)

private theorem product_fst {s : Growth.Table.{0}} (p q : Retainer s) :
    (MonoidHom.fst _ _).comp (p.prod q).hom = p.hom := by
  apply HNNExtension.hom_ext
  · ext k : 1; simp [Retainer.prod,Retainer.hom]
  · simp [Retainer.prod,Retainer.hom]

private theorem product_snd {s : Growth.Table.{0}} (p q : Retainer s) :
    (MonoidHom.snd _ _).comp (p.prod q).hom = q.hom := by
  apply HNNExtension.hom_ext
  · ext k : 1; simp [Retainer.prod,Retainer.hom]
  · simp [Retainer.prod,Retainer.hom]

/-- The sequence of marked HNN extensions and maps read from that exact run. -/
def trace : Tower.Trace where
  s i := (stage i).toStage
  a i := (stage i).a
  first_onto := Tower.initialTable_onto
  step i := (successor i).step
  onto i := (successor i).onto
  embed i := (successor i).embed
  base_comm i := (successor i).base_comm
  stable_letter i := (successor i).stable_letter
  mark_step _ := rfl
  conj_base i := (successor i).conj_base
  grow i := (successor i).grow
  Q i := (successor i).Q
  groupQ i := (successor i).groupQ
  finiteQ i := (successor i).finiteQ
  quotient i := (successor i).quotient
  quotient_onto i := (successor i).quotient_onto
  separates i := (successor i).separates
  back i := (MonoidHom.fst _ _).comp (successor (i+1)).project
  retain_prev i := by
    change (MonoidHom.fst _ _).comp (((successor (i+1)).project.comp
      (successor (i+1)).quotient).comp (successor (i+1)).step) = (successor i).quotient
    rw [(successor (i+1)).retained,product_fst]
    exact (successor i).keep_hom

abbrev G := trace.G
noncomputable abbrev a : G := trace.limitA
noncomputable abbrev t : G := trace.limitT
noncomputable abbrev directions := StageDecision.marks a t

private theorem retain_selected (i : ℕ) :
    ∃ f : G →* (selected i (stage i)).P,
      f.comp (trace.stages.project i) = (selected i (stage i)).hom := by
  apply trace.lift_selected i _ ((MonoidHom.snd _ _).comp (successor i).project)
  change (MonoidHom.snd _ _).comp (((successor i).project.comp
    (successor i).quotient).comp (successor i).step) = _
  rw [(successor i).retained,product_snd]

theorem stage_sound (i : ℕ) (yes : bit (stage i) (scheduled i).2 = true) :
    PeriodicWitness directions (scheduled i).2 := by
  obtain ⟨f,hf⟩ := retain_selected i
  let p := selected i (stage i)
  obtain ⟨c,hc⟩ := selected_coloring (stage i) (scheduled i).2 yes
  have ha : f a = p.base (stage i).a := by
    change f trace.limitA = _
    rw [←trace.project_mark i]
    change (f.comp (trace.stages.project i)) ((stage i).base (stage i).a) = _
    rw [hf]
    exact HNNExtension.lift_of ..
  have ht : f t = p.time := by
    change f trace.limitT = _
    rw [←trace.project_letter i]
    change (f.comp (trace.stages.project i)) (stage i).t = _
    rw [hf]; exact HNNExtension.lift_t ..
  apply periodic_of_finite_image f directions _ c
  rw [show f ∘ directions = marks (f a) (f t) from map_marks f a t]
  rw [ha,ht]
  exact hc

private theorem mapped_relation {V : Type*} [Group V] (s : Growth.Stage) (π : s.H →* V) (c : s.C) :
    (π.comp s.base) (s.theta c : s.K) * π s.t = π s.t * (π.comp s.base) c := by
  simp only [MonoidHom.comp_apply, ←map_mul]
  exact congrArg π (HNNExtension.t_mul_of (φ := s.theta) c).symm

theorem stage_complete (i : ℕ) (x : G → Fin (scheduled i).1) (hx : Legal directions (scheduled i).2 x) :
    bit (stage i) (scheduled i).2 = true := by
  obtain ⟨freq⟩ := trace.invariant_limit
  apply accept_of_tiling (FinEnum.toList (stage i).K) FinEnum.mem_toList (stage i).theta (stage i).a _
    freq (trace.limitBase i) t ?relation x ?legal
  case relation =>
    intro c
    have h := mapped_relation (trace.s i) (trace.stages.project i) c
    rw [trace.project_letter] at h
    exact h
  case legal =>
    change Legal (marks (trace.limitBase i (trace.a i)) t) _ _
    rw [trace.project_mark]
    exact hx

private theorem at_input (i : ℕ) (D : RuleCode) (same : scheduled i = D) :
    (bit (stage i) D.2=true ↔ ∃ x, Legal directions D.2 x) ∧
      ((∃ x,Legal directions D.2 x) → PeriodicWitness directions D.2) := by
  subst D
  exact ⟨⟨fun yes => (stage_sound i yes).nonempty,fun ⟨x,hx⟩ => stage_complete i x hx⟩,
    fun ⟨x,hx⟩ => stage_sound i (stage_complete i x hx)⟩

theorem periodic {A : Type*} [Finite A] (D : Rules (Fin 4) A) (h : ∃ x,Legal directions D x) :
    PeriodicWitness directions D :=
  finite_alphabet_periodic directions (fun n r => (at_input _ ⟨n,r⟩ (scheduled_index ⟨n,r⟩)).2) D h

theorem generated : Subgroup.closure ({a,t} : Set G) = ⊤ := by
  convert trace.stages.tower.generated using 2
  ext z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  · rintro ⟨b,rfl⟩; cases b <;> simp [a,t,Tower.Trace.limitA,Tower.Trace.limitT]

/-- The periodic-point property stated directly for forbidden patterns on group elements. -/
theorem group_offsets_periodic {A : Type*} [Finite A] (D : List (List (G × A)))
    (tiling : ∃ x, GroupLegal D x) : GroupPeriodicWitness D :=
  finite_offsets_periodic directions (signed_word_surjective a t generated) periodic D tiling

end BallierStein.Domino

namespace BallierStein
open OMA.S_arxiv_2406_04132

variable {G A : Type} [Group G]

/-- 只保留禁图在有限支集上的取值。 -/
private noncomputable def encode (q : Finset G × (G → A)) : List (G × A) :=
  q.1.toList.map fun h => (h, q.2 h)

private theorem legal_iff (P : Finset (Finset G × (G → A))) (x : G → A) :
    GroupLegal (P.toList.map encode) x ↔ ∀ q ∈ P, ¬ Appears q x := by
  constructor
  · rintro legal q hq ⟨g, hg⟩
    apply legal g (encode q) (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩)
    intro e he
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp he
    exact (hg h (Finset.mem_toList.mp hh)).symm
  · intro avoid g r hr occurs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    apply avoid q (Finset.mem_toList.mp hq)
    refine ⟨g, fun h hh => ?_⟩
    exact (occurs (h, q.2 h) (List.mem_map.mpr ⟨h, Finset.mem_toList.mpr hh, rfl⟩)).symm

/-- 有限商上的着色拉回后，其周期群包含商映射的核。 -/
private theorem rigid_of_quotients
    (periodic : ∀ (A : Type) [Finite A] (D : List (List (G × A))),
      (∃ x, GroupLegal D x) → GroupPeriodicWitness D) : PeriodicallyRigid G := by
  rintro A _ X ⟨P, rfl⟩ ⟨x, hx⟩ weak
  obtain ⟨Q, instQ, finQ, π, _, c, hc⟩ :=
    periodic A (P.toList.map encode) ⟨x, (legal_iff P x).mpr hx⟩
  exfalso
  apply weak (c ∘ π) ((legal_iff P _).mp hc)
  refine ⟨π.ker, inferInstance, ?_⟩
  intro g hg h
  have hg' : π g = 1 := hg
  simp only [Function.comp_apply, map_mul, map_inv, hg', inv_one, one_mul]

/-- 有限子群映入无挠子群的左陪集空间时是单射，故其阶受指数控制。 -/
private theorem bounded_by_index (K H : Subgroup G) [Finite K] [H.FiniteIndex]
    {B : Type} [Group B] [IsMulTorsionFree B] (e : H ≃* B) :
    Nat.card K ≤ H.index := by
  let q : K → G ⧸ H := fun x => ((x : G) : G ⧸ H)
  apply Nat.card_le_card_of_injective q
  intro x y heq
  have mem : (x : G)⁻¹ * (y : G) ∈ H := QuotientGroup.eq.mp heq
  let z : H := ⟨_, mem⟩
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (x⁻¹ * y))
  have hz : z ^ n = 1 := Subtype.ext (congrArg (fun k : K => (k : G)) hp)
  have he : e z = 1 := (pow_eq_one_iff_left hn.ne').mp (by rw [← map_pow, hz, map_one])
  have one : z = 1 := e.injective (he.trans (map_one e).symm)
  exact Subtype.ext (inv_mul_eq_one.mp (congrArg Subtype.val one))

private theorem refute_classification (a t : G) (generated : Subgroup.closure ({a, t} : Set G) = ⊤)
    (unbounded : ∀ n : ℕ, ∃ K : Subgroup G, Finite K ∧ n < Nat.card K)
    (rigid : PeriodicallyRigid G) : ¬ (type_of% @OMA.S_arxiv_2406_04132.main) := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_, generated, (Set.finite_singleton t).insert a⟩
  have : Infinite G := by
    constructor
    intro fin
    obtain ⟨K, _, hK⟩ := unbounded (Nat.card G)
    exact hK.not_ge (Nat.card_le_card_of_injective K.subtype K.subtype_injective)
  intro h
  rcases (h G).mp rigid with ⟨H, hi, ⟨e⟩⟩ | ⟨_, H, hi, ⟨e⟩⟩
  · obtain ⟨K, hfin, hk⟩ := unbounded H.index
    exact hk.not_ge (bounded_by_index K H e)
  · obtain ⟨K, hfin, hk⟩ := unbounded H.index
    exact hk.not_ge (bounded_by_index K H e)

end BallierStein

open BallierStein in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2406_04132.main) := by
  exact refute_classification Domino.a Domino.t Domino.generated Domino.trace.unbounded
    (rigid_of_quotients (fun _ _ => Domino.group_offsets_periodic))
