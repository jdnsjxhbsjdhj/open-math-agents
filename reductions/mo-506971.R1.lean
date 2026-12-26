import OMAStatements.S_mo_506971
import Mathlib

-- Credit: @bigdegenenergy
/-!
The finite case uses a diagram sentence. In the infinite case, transport both
structures to the naturals and pad the named relations to a common arity.
Naming finitely many points turns unary type realization into back-and-forth.
A single formula transfers any type that it isolates, leaving only non-isolated
unary types as an open hypothesis.
-/
open OMA.S_mo_506971

namespace OMA.R_mo_506971_R1

private def SameTheory {L : List ℕ} {M N : Type} (R : Relations M L) (S : Relations N L) : Prop :=
  ∀ f : Formula L 0 [], f.holds R Fin.elim0 (fun i => Fin.elim0 i) ↔
    f.holds S Fin.elim0 (fun i => Fin.elim0 i)

private def transfer {M N : Type} {L : List ℕ} (e : M ≃ N)
    (R : Relations M L) : Relations N L :=
  fun i x => R i (e.symm ∘ x)

private theorem transfer_push {M N : Type} {L : List ℕ} {k : ℕ} (e : M ≃ N)
    (R : Relations M L) (r : (Fin k → M) → Prop) :
    transfer e (pushRelation r R) = pushRelation (fun x => r (e.symm ∘ x)) (transfer e R) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem transfer_holds {L : List ℕ} {M N : Type} (e : M ≃ N)
    (R : Relations M L) {n : ℕ} {A : List ℕ} (f : Formula L n A)
    (v : Fin n → M) (rs : Relations M A) :
    f.holds R v rs ↔ f.holds (transfer e R) (e ∘ v) (transfer e rs) := by
  induction f with
  | falsum => rfl
  | equal i j =>
    simp only [Formula.holds, Function.comp_apply, Equiv.apply_eq_iff_eq]
  | namedRelation i args =>
    simp [Formula.holds, transfer, Function.comp_def]
  | boundRelation i args =>
    simp [Formula.holds, transfer, Function.comp_def]
  | implies f g hf hg =>
    exact (hf v rs).imp (hg v rs)
  | allIndividuals f hf =>
    have cons_eq (x : M) : e ∘ Fin.cons x v = Fin.cons (e x) (e ∘ v) := by
      funext i
      exact Fin.cases rfl (fun j => rfl) i
    change (∀ x, f.holds R (Fin.cons x v) rs) ↔
      ∀ y, f.holds (transfer e R) (Fin.cons y (e ∘ v)) (transfer e rs)
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := e.surjective y
      simpa only [cons_eq] using (hf (Fin.cons x v) rs).mp (h x)
    · intro h x
      exact (hf (Fin.cons x v) rs).mpr (by rw [cons_eq]; exact h (e x))
  | allRelations k f hf =>
    change (∀ r, f.holds R v (pushRelation r rs)) ↔
      ∀ r, f.holds (transfer e R) (e ∘ v) (pushRelation r (transfer e rs))
    constructor
    · intro h r
      have hr : (fun x : Fin k → N => r (e ∘ (e.symm ∘ x))) = r := by
        funext x
        congr 1
        funext i
        exact e.apply_symm_apply (x i)
      simpa only [transfer_push, hr] using
        (hf v (pushRelation (fun x => r (e ∘ x)) rs)).mp (h (fun x => r (e ∘ x)))
    · intro h r
      exact (hf v (pushRelation r rs)).mpr (by rw [transfer_push]; exact h _)

private theorem transfer_theory {L : List ℕ} {M N : Type} (e : M ≃ N) (R : Relations M L) :
    SameTheory R (transfer e R) := by
  intro f
  have hv : e ∘ (Fin.elim0 : Fin 0 → M) = (Fin.elim0 : Fin 0 → N) :=
    Subsingleton.elim _ _
  have hr : transfer e (fun i => Fin.elim0 i : Relations M []) =
      (fun i => Fin.elim0 i : Relations N []) := by
    funext i
    exact Fin.elim0 i
  simpa only [hv, hr] using transfer_holds e R f Fin.elim0 (fun i => Fin.elim0 i)

private def padIndex (L : List ℕ) (k : ℕ) (i : Fin L.length) :
    Fin (List.replicate L.length k).length :=
  Fin.cast (by simp) i

private def padSource (L : List ℕ) (k : ℕ) (i : Fin (List.replicate L.length k).length) :
    Fin L.length :=
  Fin.cast (by simp) i

private theorem pad_arity (L : List ℕ) (k : ℕ) (i : Fin (List.replicate L.length k).length) :
    (List.replicate L.length k).get i = k := by simp

private def padInclude {L : List ℕ} {k : ℕ} (h : ∀ i : Fin L.length, L.get i ≤ k)
    (i : Fin (List.replicate L.length k).length) :
    Fin (L.get (padSource L k i)) → Fin ((List.replicate L.length k).get i) :=
  Fin.castLE (by rw [pad_arity]; exact h _)

private def pad {M : Type} {L : List ℕ} {k : ℕ} (h : ∀ i : Fin L.length, L.get i ≤ k)
    (R : Relations M L) : Relations M (List.replicate L.length k) :=
  fun i x => R (padSource L k i) (x ∘ padInclude h i)

private def padArgs {M : Type} {L : List ℕ} {k : ℕ}
    (i : Fin (List.replicate L.length k).length)
    (x : Fin (L.get (padSource L k i)) → M) (d : M) :
    Fin ((List.replicate L.length k).get i) → M :=
  fun j => if hj : j.val < L.get (padSource L k i) then x ⟨j.val, hj⟩ else d

private theorem pad_restrict {M : Type} {L : List ℕ} {k : ℕ}
    (h : ∀ i : Fin L.length, L.get i ≤ k)
    (i : Fin (List.replicate L.length k).length)
    (x : Fin (L.get (padSource L k i)) → M) (d : M) :
    padArgs i x d ∘ padInclude h i = x := by
  funext j
  simp [padArgs, padInclude]

private def unpadFormula {L : List ℕ} {k : ℕ} (h : ∀ i : Fin L.length, L.get i ≤ k) :
    {n : ℕ} → {A : List ℕ} → Formula (List.replicate L.length k) n A → Formula L n A
  | _, _, .falsum => .falsum
  | _, _, .equal i j => .equal i j
  | _, _, .namedRelation i x => .namedRelation (padSource L k i) (x ∘ padInclude h i)
  | _, _, .boundRelation i x => .boundRelation i x
  | _, _, .implies f g => .implies (unpadFormula h f) (unpadFormula h g)
  | _, _, .allIndividuals f => .allIndividuals (unpadFormula h f)
  | _, _, .allRelations a f => .allRelations a (unpadFormula h f)

private theorem unpad_holds {L : List ℕ} {M : Type} {k : ℕ}
    (h : ∀ i : Fin L.length, L.get i ≤ k) (R : Relations M L)
    {n : ℕ} {A : List ℕ} (f : Formula (List.replicate L.length k) n A)
    (v : Fin n → M) (rs : Relations M A) :
    f.holds (pad h R) v rs ↔ (unpadFormula h f).holds R v rs := by
  induction f with
  | falsum => rfl
  | equal i j => rfl
  | namedRelation i args => rfl
  | boundRelation i args => rfl
  | implies f g hf hg =>
    exact (hf v rs).imp (hg v rs)
  | allIndividuals f hf =>
    exact forall_congr' fun x => hf (Fin.cons x v) rs
  | allRelations a f hf =>
    exact forall_congr' fun r => hf v (pushRelation r rs)

private theorem pad_reflect {L : List ℕ} {M N : Type} [Nonempty M] {k : ℕ}
    (h : ∀ i : Fin L.length, L.get i ≤ k) (R : Relations M L) (S : Relations N L)
    (e : M ≃ N) (he : PreservesRelations (pad h R) (pad h S) e) :
    PreservesRelations R S e := by
  have hsource (j : Fin (List.replicate L.length k).length)
      (x : Fin (L.get (padSource L k j)) → M) :
      R (padSource L k j) x ↔ S (padSource L k j) (e ∘ x) := by
    let d : M := Classical.choice inferInstance
    let t := padArgs j x d
    have ht : t ∘ padInclude h j = x := pad_restrict h j x d
    have hi := he j t
    change R (padSource L k j) (t ∘ padInclude h j) ↔
      S (padSource L k j) ((e ∘ t) ∘ padInclude h j) at hi
    rw [Function.comp_assoc, ht] at hi
    exact hi
  intro i x
  exact hsource (padIndex L k i) x

private def SameType {L : List ℕ} (R S : Relations ℕ L) {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  ∀ f : Formula L n [], f.holds R x (fun i => Fin.elim0 i) ↔
    f.holds S y (fun i => Fin.elim0 i)

private theorem reverse_type {L : List ℕ} {R S : Relations ℕ L} {n : ℕ}
    {x y : Fin n → ℕ} (h : SameType R S x y) : SameType S R y x :=
  fun f => (h f).symm

private def Extends {L : List ℕ} (R S : Relations ℕ L) : Prop :=
  ∀ {n : ℕ} (x y : Fin n → ℕ), SameType R S x y →
    ∀ a : ℕ, ∃ b : ℕ, SameType R S (Fin.cons a x) (Fin.cons b y)

private def Realized {L : List ℕ} (R S : Relations ℕ L) (p : Finset (ℕ × ℕ)) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → ℕ), SameType R S x y ∧
    ∀ q ∈ p, ∃ i, (x i, y i) = q

private theorem addLeft {L : List ℕ} {R S : Relations ℕ L} (he : Extends R S)
    {p : Finset (ℕ × ℕ)} (hp : Realized R S p) (a : ℕ) :
    ∃ b, Realized R S (insert (a, b) p) := by
  obtain ⟨n, x, y, hxy, hs⟩ := hp
  obtain ⟨b, hb⟩ := he x y hxy a
  refine ⟨b, n + 1, Fin.cons a x, Fin.cons b y, hb, ?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact ⟨0, rfl⟩
  · obtain ⟨i, hi⟩ := hs q hq
    exact ⟨i.succ, hi⟩

private theorem addRight {L : List ℕ} {R S : Relations ℕ L} (he : Extends S R)
    {p : Finset (ℕ × ℕ)} (hp : Realized R S p) (b : ℕ) :
    ∃ a, Realized R S (insert (a, b) p) := by
  obtain ⟨n, x, y, hxy, hs⟩ := hp
  obtain ⟨a, ha⟩ := he y x (reverse_type hxy) b
  refine ⟨a, n + 1, Fin.cons a x, Fin.cons b y, reverse_type ha, ?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact ⟨0, rfl⟩
  · obtain ⟨i, hi⟩ := hs q hq
    exact ⟨i.succ, hi⟩

private theorem extendStage {L : List ℕ} {R S : Relations ℕ L}
    (hr : Extends R S) (hs : Extends S R) (n : ℕ)
    (p : {p : Finset (ℕ × ℕ) // Realized R S p}) :
    ∃ q : {p : Finset (ℕ × ℕ) // Realized R S p},
      p.val ⊆ q.val ∧ (∃ b, (n, b) ∈ q.val) ∧ (∃ a, (a, n) ∈ q.val) := by
  obtain ⟨b, hb⟩ := addLeft hr p.prop n
  obtain ⟨a, ha⟩ := addRight hs hb n
  refine ⟨⟨_, ha⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  · exact ⟨a, Finset.mem_insert_self _ _⟩

private noncomputable def stages {L : List ℕ} {R S : Relations ℕ L} (h : SameTheory R S)
    (hr : Extends R S) (hs : Extends S R) :
    ℕ → {p : Finset (ℕ × ℕ) // Realized R S p}
  | 0 => ⟨∅, 0, Fin.elim0, Fin.elim0, h, fun q hq => (Finset.notMem_empty q hq).elim⟩
  | n + 1 => Classical.choose (extendStage hr hs n (stages h hr hs n))

private theorem backAndForth {L : List ℕ} (R S : Relations ℕ L) (h : SameTheory R S)
    (hr : Extends R S) (hs : Extends S R) :
    ∃ e : ℕ ≃ ℕ, PreservesRelations R S e := by
  classical
  let p := stages h hr hs
  have step (n : ℕ) : (p n).val ⊆ (p (n + 1)).val ∧
      (∃ b, (n, b) ∈ (p (n + 1)).val) ∧ (∃ a, (a, n) ∈ (p (n + 1)).val) :=
    Classical.choose_spec (extendStage hr hs n (p n))
  have mono : Monotone fun n => (p n).val :=
    monotone_nat_of_le_succ fun n => (step n).1
  let G (a b : ℕ) := ∃ n, (a, b) ∈ (p n).val
  have left (a : ℕ) : ∃ b, G a b := by
    obtain ⟨b, hb⟩ := (step a).2.1
    exact ⟨b, a + 1, hb⟩
  have right (b : ℕ) : ∃ a, G a b := by
    obtain ⟨a, ha⟩ := (step b).2.2
    exact ⟨a, b + 1, ha⟩
  have eq_iff {a b c d : ℕ} (h₁ : G a b) (h₂ : G c d) : a = c ↔ b = d := by
    obtain ⟨n, hn⟩ := h₁
    obtain ⟨m, hm⟩ := h₂
    obtain ⟨_, x, y, hxy, hmem⟩ := (p (max n m)).prop
    obtain ⟨i, hi⟩ := hmem _ (mono (le_max_left n m) hn)
    obtain ⟨j, hj⟩ := hmem _ (mono (le_max_right n m) hm)
    have hij : x i = x j ↔ y i = y j := hxy (.equal i j)
    have hia : x i = a := congrArg Prod.fst hi
    have hib : y i = b := congrArg Prod.snd hi
    have hjc : x j = c := congrArg Prod.fst hj
    have hjd : y j = d := congrArg Prod.snd hj
    simpa only [hia, hib, hjc, hjd] using hij
  let f (a : ℕ) := Classical.choose (left a)
  have hf (a : ℕ) : G a (f a) := Classical.choose_spec (left a)
  have hinj : Function.Injective f := fun {_ _} hEq => (eq_iff (hf _) (hf _)).mpr hEq
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := right b
    exact ⟨a, (eq_iff (hf a) ha).mp rfl⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i t => ?_⟩
  change R i t ↔ S i (f ∘ t)
  choose m hm using fun j : Fin (L.get i) => hf (t j)
  let n := Finset.univ.sup m
  obtain ⟨_, x, y, hxy, hmem⟩ := (p n).prop
  have ht (j : Fin (L.get i)) : ∃ u, (x u, y u) = (t j, f (t j)) :=
    hmem _ (mono (Finset.le_sup (Finset.mem_univ j)) (hm j))
  choose u hu using ht
  have hx : x ∘ u = t := funext fun j => congrArg Prod.fst (hu j)
  have hy : y ∘ u = f ∘ t := funext fun j => congrArg Prod.snd (hu j)
  have ha : R i (x ∘ u) ↔ S i (y ∘ u) := hxy (.namedRelation i u)
  rwa [hx, hy] at ha

private def withPoint {L : List ℕ} (k : ℕ) (R : Relations ℕ L) (a : ℕ) :
    Relations ℕ ((k + 1) :: L) :=
  pushRelation (fun t => t 0 = a) R

private def forgetPoint {L : List ℕ} {k : ℕ} :
    {n : ℕ} → {A : List ℕ} → Formula ((k + 1) :: L) n A → Formula L (n + 1) A
  | _, _, .falsum => .falsum
  | _, _, .equal i j => .equal i.castSucc j.castSucc
  | n, A, .namedRelation i t =>
    Fin.cases (motive := fun i => (Fin (((k + 1) :: L).get i) → Fin n) →
      Formula L (n + 1) A)
      (fun x => .equal (x (0 : Fin (k + 1))).castSucc (Fin.last n))
      (fun j x => .namedRelation j (Fin.castSucc ∘ x)) i t
  | _, _, .boundRelation i t => .boundRelation i (Fin.castSucc ∘ t)
  | _, _, .implies f g => .implies (forgetPoint f) (forgetPoint g)
  | _, _, .allIndividuals f => .allIndividuals (forgetPoint f)
  | _, _, .allRelations j f => .allRelations j (forgetPoint f)

private theorem forgetPoint_holds {L : List ℕ} {k : ℕ} (R : Relations ℕ L) (a : ℕ)
    {n : ℕ} {A : List ℕ} (f : Formula ((k + 1) :: L) n A)
    (v : Fin n → ℕ) (rs : Relations ℕ A) :
    f.holds (withPoint k R a) v rs ↔ (forgetPoint f).holds R (Fin.snoc v a) rs := by
  induction f with
  | falsum => rfl
  | equal i j => simp [forgetPoint, Formula.holds, Fin.snoc_castSucc]
  | namedRelation i t =>
    cases i using Fin.cases with
    | zero =>
      let w : Fin (_ + 1) → ℕ := Fin.snoc v a
      change v (t (0 : Fin (k + 1))) = a ↔ w (t (0 : Fin (k + 1))).castSucc = w (Fin.last _)
      simp [w]
    | succ j =>
      change R j (v ∘ t) ↔ R j (Fin.snoc v a ∘ (Fin.castSucc ∘ t))
      have ht : Fin.snoc v a ∘ (Fin.castSucc ∘ t) = v ∘ t := by
        funext i
        simp [Function.comp_def]
      rw [ht]
  | boundRelation i t =>
    simp [forgetPoint, Formula.holds, Function.comp_def, Fin.snoc_castSucc]
  | implies f g hf hg => exact (hf v rs).imp (hg v rs)
  | allIndividuals f hf =>
    exact forall_congr' fun b => by
      simpa only [Fin.cons_snoc_eq_snoc_cons] using hf (Fin.cons b v) rs
  | allRelations j f hf => exact forall_congr' fun r => hf v (pushRelation r rs)

private def shift {L : List ℕ} (k : ℕ) :
    {n m : ℕ} → {A : List ℕ} → Formula L n A → (Fin n → Fin m) →
      Formula ((k + 1) :: L) m A
  | _, _, _, .falsum, _ => .falsum
  | _, _, _, .equal i j, ρ => .equal (ρ i) (ρ j)
  | _, _, _, .namedRelation i t, ρ => .namedRelation i.succ (ρ ∘ t)
  | _, _, _, .boundRelation i t, ρ => .boundRelation i (ρ ∘ t)
  | _, _, _, .implies f g, ρ => .implies (shift k f ρ) (shift k g ρ)
  | _, _, _, .allIndividuals f, ρ => .allIndividuals (shift k f (Fin.cons 0 (Fin.succ ∘ ρ)))
  | _, _, _, .allRelations j f, ρ => .allRelations j (shift k f ρ)

private theorem shift_holds {L : List ℕ} (k : ℕ) (R : Relations ℕ L) (a : ℕ)
    {n m : ℕ} {A : List ℕ} (f : Formula L n A) (ρ : Fin n → Fin m)
    (v : Fin m → ℕ) (rs : Relations ℕ A) :
    (shift k f ρ).holds (withPoint k R a) v rs ↔ f.holds R (v ∘ ρ) rs := by
  induction f generalizing m with
  | falsum => rfl
  | equal i j => rfl
  | namedRelation i t => rfl
  | boundRelation i t => rfl
  | implies f g hf hg => exact (hf ρ v rs).imp (hg ρ v rs)
  | allIndividuals f hf =>
    have hcons (b : ℕ) :
        Fin.cons b v ∘ Fin.cons 0 (Fin.succ ∘ ρ) = Fin.cons b (v ∘ ρ) := by
      funext i
      exact Fin.cases rfl (fun j => rfl) i
    exact forall_congr' fun b => by
      simpa only [hcons] using hf (Fin.cons 0 (Fin.succ ∘ ρ)) (Fin.cons b v) rs
  | allRelations j f hf => exact forall_congr' fun r => hf ρ v (pushRelation r rs)

private def pin {L : List ℕ} (k : ℕ) {n : ℕ} (f : Formula L (n + 1) []) :
    Formula ((k + 1) :: L) n [] :=
  .allIndividuals (.implies (.namedRelation 0 (fun _ => 0))
    (shift k f (Fin.snoc Fin.succ 0)))

private theorem pin_holds {L : List ℕ} (k : ℕ) (R : Relations ℕ L) (a : ℕ)
    {n : ℕ} (f : Formula L (n + 1) []) (x : Fin n → ℕ) :
    (pin k f).holds (withPoint k R a) x (fun i => Fin.elim0 i) ↔
      f.holds R (Fin.snoc x a) (fun i => Fin.elim0 i) := by
  have henv (b : ℕ) : Fin.cons b x ∘ Fin.snoc Fin.succ 0 = Fin.snoc x b := by
    funext j
    cases j using Fin.lastCases <;> simp [Fin.snoc_castSucc]
  change (∀ b : ℕ, b = a → (shift k f (Fin.snoc Fin.succ 0)).holds
    (withPoint k R a) (Fin.cons b x) (fun i => Fin.elim0 i)) ↔ _
  simp only [shift_holds, henv, forall_eq]

private theorem point_type {L : List ℕ} (k : ℕ) (R S : Relations ℕ L) {n : ℕ}
    (x y : Fin n → ℕ) (a b : ℕ) :
    SameType (withPoint k R a) (withPoint k S b) x y ↔
      SameType R S (Fin.snoc x a) (Fin.snoc y b) := by
  constructor
  · intro h f
    exact (pin_holds k R a f x).symm.trans ((h (pin k f)).trans (pin_holds k S b f y))
  · intro h f
    exact (forgetPoint_holds R a f x _).trans ((h (forgetPoint f)).trans
      (forgetPoint_holds S b f y _).symm)

private theorem extends_of_points (k : ℕ) (h :
    ∀ m (R S : Relations ℕ (List.replicate m (k + 1))),
      SameTheory R S → ∀ a, ∃ b, SameType R S (fun _ : Fin 1 => a) (fun _ => b))
    (m : ℕ) (R S : Relations ℕ (List.replicate m (k + 1))) :
    Extends R S := by
  intro n
  induction n generalizing m with
  | zero =>
    intro x y hxy a
    obtain ⟨b, hb⟩ := h m R S (by
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      have hy : y = Fin.elim0 := Subsingleton.elim _ _
      rw [hx, hy] at hxy
      exact hxy) a
    have hc (a : ℕ) (v : Fin 0 → ℕ) : Fin.cons a v = fun _ => a := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    exact ⟨b, by simpa only [hc] using hb⟩
  | succ n ih =>
    intro x y hxy a
    let u := x (Fin.last n)
    let v := y (Fin.last n)
    let R' : Relations ℕ (List.replicate (m + 1) (k + 1)) := withPoint k R u
    let S' : Relations ℕ (List.replicate (m + 1) (k + 1)) := withPoint k S v
    have h' : SameType R' S' (Fin.init x) (Fin.init y) :=
      (point_type k R S _ _ u v).mpr (by simpa only [u, v, Fin.snoc_init_self] using hxy)
    obtain ⟨b, hb⟩ := ih (m + 1) R' S' _ _ h' a
    refine ⟨b, ?_⟩
    have hp := (point_type k R S (Fin.cons a (Fin.init x)) (Fin.cons b (Fin.init y)) u v).mp hb
    simpa only [← Fin.cons_snoc_eq_snoc_cons, u, v, Fin.snoc_init_self] using hp

private def pointHolds {L : List ℕ} (R : Relations ℕ L) (a : ℕ) (f : Formula L 1 []) : Prop :=
  f.holds R (fun _ => a) (fun i => Fin.elim0 i)

private def Isolated {L : List ℕ} (R : Relations ℕ L) (a : ℕ) : Prop :=
  ∃ f : Formula L 1 [], pointHolds R a f ∧
    ∀ c, pointHolds R c f → ∀ g, pointHolds R a g ↔ pointHolds R c g

private theorem cons_empty (a : ℕ) : Fin.cons a Fin.elim0 = (fun _ : Fin 1 => a) := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem realize_isolated {L : List ℕ} {R S : Relations ℕ L} (h : SameTheory R S)
    {a : ℕ} (ha : Isolated R a) :
    ∃ b : ℕ, SameType R S (fun _ : Fin 1 => a) (fun _ => b) := by
  classical
  obtain ⟨f, hfa, hf⟩ := ha
  let sentence : Formula L 0 [] := .implies (.allIndividuals (.implies f .falsum)) .falsum
  have hexists (T : Relations ℕ L) : sentence.holds T Fin.elim0 (fun i => Fin.elim0 i) ↔
      ∃ a : ℕ, pointHolds T a f := by
    simp [sentence, Formula.holds, cons_empty, pointHolds]
  obtain ⟨b, hfb⟩ := (hexists S).mp ((h sentence).mp ((hexists R).mpr ⟨a, hfa⟩))
  have transfer_imp (g : Formula L 1 [])
      (hg : ∀ c, pointHolds R c f → pointHolds R c g) : pointHolds S b g := by
    have h₀ := h (.allIndividuals (.implies f g))
    simp only [Formula.holds, cons_empty] at h₀
    exact (h₀.mp hg) b hfb
  refine ⟨b, fun g => ?_⟩
  change pointHolds R a g ↔ pointHolds S b g
  by_cases hg : pointHolds R a g
  · simp only [hg, true_iff]
    exact transfer_imp g (fun c hc => (hf c hc g).mp hg)
  · simp only [hg, false_iff]
    exact transfer_imp (.implies g .falsum) (fun c hc hcg => hg ((hf c hc g).mpr hcg))

def H1 : Prop :=
  ∀ (L : List ℕ) (M N : Type) [Finite M] (R : Relations M L) (S : Relations N L),
    (∀ f : Formula L 0 [], f.holds R Fin.elim0 (fun i => Fin.elim0 i) ↔
      f.holds S Fin.elim0 (fun i => Fin.elim0 i)) →
    ∃ e : M ≃ N, PreservesRelations R S e

def H2 : Prop :=
  Leibnizianity →
    ∀ (k m : ℕ) (R S : Relations ℕ (List.replicate m (k + 1))),
      (∀ f : Formula (List.replicate m (k + 1)) 0 [],
        f.holds R Fin.elim0 (fun i => Fin.elim0 i) ↔ f.holds S Fin.elim0 (fun i => Fin.elim0 i)) →
      ∀ a : ℕ,
        (¬ ∃ f : Formula (List.replicate m (k + 1)) 1 [],
          f.holds R (fun _ => a) (fun i => Fin.elim0 i) ∧
            ∀ c : ℕ, f.holds R (fun _ => c) (fun i => Fin.elim0 i) →
              ∀ g : Formula (List.replicate m (k + 1)) 1 [],
                g.holds R (fun _ => a) (fun i => Fin.elim0 i) ↔
                  g.holds R (fun _ => c) (fun i => Fin.elim0 i)) →
        ∃ b : ℕ, ∀ f : Formula (List.replicate m (k + 1)) 1 [],
        f.holds R (fun _ => a) (fun i => Fin.elim0 i) ↔ f.holds S (fun _ => b) (fun i => Fin.elim0 i)

theorem main : H1 → H2 → type_of% @OMA.S_mo_506971.main := by
  intro hf hi hl L M N _ _ _ _ R S h
  by_cases hm : Finite M
  · exact hf L M N R S h
  by_cases hn : Finite N
  · obtain ⟨e, he⟩ := hf L N M S R (fun f => (h f).symm)
    refine ⟨e.symm, fun i x => ?_⟩
    simpa [Function.comp_def] using (he i (e.symm ∘ x)).symm
  let : Infinite M := not_finite_iff_infinite.mp hm
  let : Infinite N := not_finite_iff_infinite.mp hn
  let em : M ≃ ℕ := Classical.choice inferInstance
  let en : N ≃ ℕ := Classical.choice inferInstance
  let RM := transfer em R
  let SN := transfer en S
  have hnat : SameTheory RM SN :=
    fun f => (transfer_theory em R f).symm.trans ((h f).trans (transfer_theory en S f))
  let k := L.sum
  have hk (i : Fin L.length) : L.get i ≤ k + 1 :=
    Nat.le_succ_of_le (List.le_sum_of_mem (List.get_mem L i))
  have hpad : SameTheory (pad hk RM) (pad hk SN) := fun f =>
    (unpad_holds hk RM f _ _).trans ((hnat (unpadFormula hk f)).trans
      (unpad_holds hk SN f _ _).symm)
  have realize (m : ℕ) (T U : Relations ℕ (List.replicate m (k + 1)))
      (hTU : SameTheory T U) (a : ℕ) :
      ∃ b, SameType T U (fun _ : Fin 1 => a) (fun _ => b) := by
    by_cases ha : Isolated T a
    · exact realize_isolated hTU ha
    · exact hi hl k m T U hTU a ha
  obtain ⟨e, he⟩ := backAndForth _ _ hpad
    (extends_of_points k realize L.length _ _)
    (extends_of_points k realize L.length _ _)
  have hpres := pad_reflect hk RM SN e he
  refine ⟨em.trans (e.trans en.symm), fun i x => ?_⟩
  simpa [RM, SN, transfer, Function.comp_def] using hpres i (em ∘ x)

end OMA.R_mo_506971_R1
