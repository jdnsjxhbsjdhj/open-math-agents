import OMAStatements.S_mo_438611
import Mathlib.Algebra.BigOperators.Fin

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_438611

namespace OMA.P_mo_438611

def sub (A : AbGroup) (x y : A.carrier) := A.add x (A.neg y)

lemma sub_add (A : AbGroup) (x y : A.carrier) : A.add (sub A x y) y = x := by
  rw [sub, A.add_assoc, A.add_left_neg, A.add_zero]

lemma sub_self (A : AbGroup) (x : A.carrier) : sub A x x = A.zero := by
  rw [sub, A.add_comm, A.add_left_neg]

lemma map_sub {A B : AbGroup} (f : AbHom A B) (x y : A.carrier) :
    f.toFun (sub A x y) = sub B (f.toFun x) (f.toFun y) := by
  rw [sub, sub, f.map_add, f.map_neg]

lemma five {A B C D E A' B' C' D' E' : AbGroup}
    (a : AbHom A B) (b : AbHom B C) (c : AbHom C D) (d : AbHom D E)
    (a' : AbHom A' B') (b' : AbHom B' C') (c' : AbHom C' D') (d' : AbHom D' E')
    (fa : AbHom A A') (fb : AbHom B B') (fc : AbHom C C')
    (fd : AbHom D D') (fe : AbHom E E')
    (ea : ExactAt a b) (eb : ExactAt b c) (ec : ExactAt c d)
    (ea' : ExactAt a' b') (eb' : ExactAt b' c') (ec' : ExactAt c' d')
    (ca : ∀ x, a'.toFun (fa.toFun x) = fb.toFun (a.toFun x))
    (cb : ∀ x, b'.toFun (fb.toFun x) = fc.toFun (b.toFun x))
    (cc : ∀ x, c'.toFun (fc.toFun x) = fd.toFun (c.toFun x))
    (cd : ∀ x, d'.toFun (fd.toFun x) = fe.toFun (d.toFun x))
    (ha : IsBijective fa.toFun) (hb : IsBijective fb.toFun)
    (hd : IsBijective fd.toFun) (he : IsBijective fe.toFun) :
    IsBijective fc.toFun := by
  constructor
  · have ker : ∀ x, fc.toFun x = C'.zero → x = C.zero := by
      intro x hx
      have hcx : c.toFun x = D.zero := hd.1 _ _ (by rw [← cc, hx, c'.map_zero, fd.map_zero])
      obtain ⟨y, rfl⟩ := eb.2 _ hcx
      obtain ⟨z, hz⟩ := ea'.2 (fb.toFun y) (by rw [cb, hx])
      obtain ⟨w, rfl⟩ := ha.2 z
      have hy : a.toFun w = y := hb.1 _ _ (by rw [← ca, hz])
      rw [← hy, ea.1]
    intro x y h
    have hxy := ker (sub C x y) (by rw [map_sub, h, sub_self])
    simpa only [sub_add, C.zero_add] using congrArg (fun z => C.add z y) hxy
  · intro x
    obtain ⟨u, hu⟩ := hd.2 (c'.toFun x)
    have hdu : d.toFun u = E.zero := he.1 _ _ (by rw [← cd, hu, ec'.1, fe.map_zero])
    obtain ⟨v, rfl⟩ := ec.2 _ hdu
    have hx : c'.toFun (sub C' x (fc.toFun v)) = D'.zero := by
      rw [map_sub, cc, hu, sub_self]
    obtain ⟨w, hw⟩ := eb'.2 _ hx
    obtain ⟨y, rfl⟩ := hb.2 w
    refine ⟨C.add (b.toFun y) v, ?_⟩
    rw [fc.map_add, ← cb, hw, sub_add]

lemma fold_map {A B : AbGroup} (f : AbHom A B) (m : Nat) (v : Fin m → A.carrier) :
    f.toFun (finSumAux A m v) = finSumAux B m (fun i => f.toFun (v i)) := by
  induction m with
  | zero => exact f.map_zero
  | succ m ih => simp only [finSumAux, f.map_add, ih]

lemma fold_add (B : AbGroup) (m : Nat) (x y : Fin m → B.carrier) :
    finSumAux B m (fun i => B.add (x i) (y i)) =
      B.add (finSumAux B m x) (finSumAux B m y) := by
  induction m with
  | zero => exact (B.zero_add _).symm
  | succ m ih =>
    simp only [finSumAux, ih, B.add_assoc]
    apply congrArg (B.add _)
    exact (B.add_assoc _ _ _).symm.trans
      ((congrArg (fun z => B.add z _) (B.add_comm _ _)).trans (B.add_assoc _ _ _))

lemma fold_zero (B : AbGroup) (m : Nat) :
    finSumAux B m (fun _ => B.zero) = B.zero := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSumAux, ih, B.add_zero]

lemma fold_neg (B : AbGroup) (m : Nat) (x : Fin m → B.carrier) :
    finSumAux B m (fun i => B.neg (x i)) = B.neg (finSumAux B m x) := by
  have h : B.add (finSumAux B m (fun i => B.neg (x i))) (finSumAux B m x) = B.zero := by
    rw [← fold_add]
    simp only [B.add_left_neg, fold_zero]
  simpa only [sub, B.add_assoc, B.add_comm (finSumAux B m x) (B.neg (finSumAux B m x)),
    B.add_left_neg, B.add_zero, B.zero_add] using congrArg (fun z => sub B z (finSumAux B m x)) h

def assemble {r : Nat} {A : Fin (r + 1) → AbGroup} {B : AbGroup}
    (f : ∀ k, AbHom (A k) B) : AbHom (FinDirectSum r A) B where
  toFun := sumMap r A B f
  map_add x y := by
    simpa only [sumMap, FinDirectSum, (f _).map_add] using
      fold_add B (r + 1) (fun i => (f i).toFun (x i)) (fun i => (f i).toFun (y i))
  map_zero := by simpa only [sumMap, FinDirectSum, (f _).map_zero] using fold_zero B (r + 1)
  map_neg x := by
    simpa only [sumMap, FinDirectSum, (f _).map_neg] using
      fold_neg B (r + 1) (fun i => (f i).toFun (x i))

def across {r : Nat} {A B : Fin (r + 1) → AbGroup} (f : ∀ k, AbHom (A k) (B k)) :
    AbHom (FinDirectSum r A) (FinDirectSum r B) where
  toFun x k := (f k).toFun (x k)
  map_add x y := funext fun k => (f k).map_add (x k) (y k)
  map_zero := funext fun k => (f k).map_zero
  map_neg x := funext fun k => (f k).map_neg (x k)

lemma across_exact {r : Nat} {A B C : Fin (r + 1) → AbGroup}
    {f : ∀ k, AbHom (A k) (B k)} {g : ∀ k, AbHom (B k) (C k)}
    (h : ∀ k, ExactAt (f k) (g k)) : ExactAt (across f) (across g) := by
  refine ⟨fun x => funext fun k => (h k).1 (x k), ?_⟩
  intro y hy
  have hy' : ∀ k, (g k).toFun (y k) = (C k).zero := fun k => congrFun hy k
  choose x hx using fun k => (h k).2 (y k) (hy' k)
  exact ⟨x, funext hx⟩

lemma assemble_comm {r : Nat} {A B : Fin (r + 1) → AbGroup} {C D : AbGroup}
    {f : ∀ k, AbHom (A k) C} {g : ∀ k, AbHom (B k) D}
    {h : ∀ k, AbHom (A k) (B k)} {j : AbHom C D}
    (comm : ∀ k x, j.toFun ((f k).toFun x) = (g k).toFun ((h k).toFun x))
    (x : (FinDirectSum r A).carrier) :
    j.toFun ((assemble f).toFun x) = (assemble g).toFun ((across h).toFun x) := by
  simp only [assemble, sumMap, fold_map, comm, across]

def deltaAt (S : DeligneCohomologySystem) (a b p : Int) (h : a = b - 1) :
    AbHom (S.H_dR a p) (S.H_D b p) := by
  subst a
  exact S.delta b p

lemma deltaAt_apply (S : DeligneCohomologySystem) (a b p : Int) (h : a = b - 1)
    (x : (S.H_dR a p).carrier) :
    (deltaAt S a b p h).toFun x = (S.delta b p).toFun (cast (congrArg (fun t =>
      (S.H_dR t p).carrier) h) x) := by
  subst a
  rfl

lemma deltaAt_left (S : DeligneCohomologySystem) (a b p : Int) (h : a = b - 1) :
    ExactAt (S.beta a p) (deltaAt S a b p h) := by
  subst a
  exact S.exact_at_dR b p

lemma deltaAt_right (S : DeligneCohomologySystem) (a b p : Int) (h : a = b - 1) :
    ExactAt (deltaAt S a b p h) (S.alpha b p) := by
  subst a
  exact S.exact_at_D b p

lemma deligne_bijective {r : Nat} (P : ProjectiveBundleDeligneData r) (n p : Int) :
    IsBijective (delignePBFMap P n p) := by
  let a := fun (k : Fin (r + 1)) => (n - 1) - 2 * (k.val : Int)
  let b := fun (k : Fin (r + 1)) => n - 2 * (k.val : Int)
  let q := fun (k : Fin (r + 1)) => p - (k.val : Int)
  have h (k : Fin (r + 1)) : a k = b k - 1 := by dsimp [a, b]; omega
  let δ := fun k => deltaAt P.base (a k) (b k) (q k) (h k)
  exact five (across fun k => P.base.beta (a k) (q k)) (across δ)
    (across fun k => P.base.alpha (b k) (q k)) (across fun k => P.base.beta (b k) (q k))
    (P.bundle.beta (n - 1) p) (P.bundle.delta n p) (P.bundle.alpha n p) (P.bundle.beta n p)
    (assemble (P.psi_B (n - 1) p)) (assemble (P.psi_dR (n - 1) p)) (assemble (P.psi_D n p))
    (assemble (P.psi_B n p)) (assemble (P.psi_dR n p))
    (across_exact fun k => deltaAt_left P.base _ _ _ (h k))
    (across_exact fun k => deltaAt_right P.base _ _ _ (h k))
    (across_exact fun k => P.base.exact_at_B (b k) (q k))
    (P.bundle.exact_at_dR n p) (P.bundle.exact_at_D n p) (P.bundle.exact_at_B n p)
    (assemble_comm (P.comm_beta (n - 1) p))
    (assemble_comm (fun k x => by
      simpa only [δ, deltaAt_apply] using P.comm_delta n p k x))
    (assemble_comm (P.comm_alpha n p)) (assemble_comm (P.comm_beta n p))
    (P.betti_pbf (n - 1) p) (P.dR_pbf (n - 1) p) (P.betti_pbf n p) (P.dR_pbf n p)

abbrev integers : AbGroup where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_comm := add_comm

def trivial : AbGroup where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := by intros; rfl
  zero_add := by intro x; cases x; rfl
  add_zero := by intro x; cases x; rfl
  add_left_neg := by intro x; rfl
  add_comm := by intros; rfl

def constantSystem (A : AbGroup) : DeligneCohomologySystem where
  H_B _ _ := A
  H_D _ _ := A
  H_dR _ _ := trivial
  beta _ _ := ⟨fun _ => (), fun _ _ => rfl, rfl, fun _ => rfl⟩
  delta _ _ := ⟨fun _ => A.zero, fun _ _ => (A.zero_add _).symm, rfl,
    fun _ => by
      have h := A.add_left_neg A.zero
      rw [A.add_zero] at h
      exact h.symm⟩
  alpha _ _ := ⟨id, fun _ _ => rfl, rfl, fun _ => rfl⟩
  exact_at_dR _ _ := ⟨fun _ => rfl, fun x _ => ⟨A.zero, by cases x; rfl⟩⟩
  exact_at_D _ _ := ⟨fun _ => rfl, fun _ h => ⟨(), h.symm⟩⟩
  exact_at_B _ _ := ⟨fun _ => rfl, fun x _ => ⟨x, rfl⟩⟩

abbrev intFamily (r : Nat) := FinDirectSum r (fun _ => integers)

def insert {r : Nat} (i : Fin (r + 1)) : AbHom integers (intFamily r) where
  toFun x j := if i = j then x else 0
  map_add x y := funext fun j => by
    change (if i = j then x + y else (0 : Int)) = (if i = j then x else 0) + (if i = j then y else 0)
    split <;> simp_all
  map_zero := funext fun j => by change (if i = j then (0 : Int) else 0) = 0; simp
  map_neg x := funext fun j => by
    change (if i = j then -x else (0 : Int)) = -(if i = j then x else 0)
    split <;> simp_all

lemma fold_coord {r : Nat} (m : Nat) (v : Fin m → (intFamily r).carrier) (j : Fin (r + 1)) :
    (finSumAux (intFamily r) m v) j = ∑ i, (v i j : Int) := by
  induction m with
  | zero => simp [finSumAux, FinDirectSum, integers] <;> rfl
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change (finSumAux (intFamily r) m (fun i => v i.castSucc)) j + v (Fin.last m) j = _
    rw [ih]

lemma insert_sum {r : Nat} (x : (intFamily r).carrier) :
    sumMap r (fun _ => integers) (intFamily r) insert x = x := by
  funext j
  change (finSumAux (intFamily r) (r + 1) (fun i => (insert i).toFun (x i))) j = x j
  rw [fold_coord, Fintype.sum_eq_single j]
  · simp [insert]
  · intro i hi
    simp [insert, hi]

def model (r : Nat) : ProjectiveBundleDeligneData r where
  base := constantSystem integers
  bundle := constantSystem (intFamily r)
  psi_B _ _ := insert
  psi_D _ _ := insert
  psi_dR _ _ _ := ⟨id, fun _ _ => rfl, rfl, fun _ => rfl⟩
  comm_beta _ _ _ _ := rfl
  comm_delta _ _ k _ := (insert k).map_zero.symm
  comm_alpha _ _ _ _ := rfl
  betti_pbf _ _ := by
    change IsBijective (sumMap r (fun _ => integers) (intFamily r) insert)
    exact ⟨fun x y h => by simpa only [insert_sum] using h, fun x => ⟨x, insert_sum x⟩⟩
  dR_pbf _ _ := by
    refine ⟨fun x y _ => funext fun k => ?_, fun y => ⟨fun _ => (), ?_⟩⟩
    · exact @Subsingleton.elim Unit inferInstance (x k) (y k)
    · exact @Subsingleton.elim Unit inferInstance _ y

end OMA.P_mo_438611

open OMA.P_mo_438611

theorem OMA.solution : type_of% @OMA.S_mo_438611.main := by
  refine ⟨fun r P n p => ⟨⟨assemble (P.psi_D n p), rfl⟩, deligne_bijective P n p⟩,
    fun r P n => deligne_bijective P n n, fun r => ⟨model r, ?_⟩⟩
  intro k
  refine ⟨fun _ => (1 : Int), ?_⟩
  intro h
  have hz : (1 : Int) = 0 := congrFun h k
  omega
