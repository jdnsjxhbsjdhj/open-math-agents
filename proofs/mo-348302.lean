import OMAStatements.S_mo_348302

namespace OMA.P_mo_348302

open OMA.S_mo_348302

section Gamma

def chi {n : ℕ} (S : Finset (Fin n)) : Fin n → Option (Fin 1) := fun i => if i ∈ S then some 0 else none

lemma chi_single {n : ℕ} (i : Fin n) : chi {i} = rho i := by
  funext j; simp [chi, rho]

lemma rho_one : (rho (0 : Fin 1)) = fun i => some i := by
  funext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp [rho]

variable (F : GammaSet) (hF : GammaSegal F)

noncomputable def tup {n : ℕ} (v : Fin n → F.obj 1) : F.obj n := ((hF n).2 v).choose

lemma tup_spec {n : ℕ} (v : Fin n → F.obj 1) (i : Fin n) : F.map (rho i) (tup F hF v) = v i :=
  congrFun ((hF n).2 v).choose_spec i

noncomputable def gone : F.obj 1 :=
  F.map (fun i : Fin 0 => i.elim0) (tup F hF (fun i : Fin 0 => i.elim0))

noncomputable def gmul (a b : F.obj 1) : F.obj 1 := F.map (fun _ : Fin 2 => some 0) (tup F hF ![a, b])

lemma map_empty {n : ℕ} (x : F.obj n) : F.map (chi ∅) x = gone F hF := by
  have h : (chi ∅ : Fin n → Option (Fin 1)) =
      fun i => ((fun _ => none : Fin n → Option (Fin 0)) i).bind (fun i : Fin 0 => i.elim0) := by
    funext i; simp [chi]
  rw [h, F.map_comp]
  exact congrArg _ ((hF 0).1 (funext fun i => i.elim0))

lemma map_union {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) (x : F.obj n) :
    F.map (chi (S ∪ T)) x = gmul F hF (F.map (chi S) x) (F.map (chi T) x) := by
  let φ : Fin n → Option (Fin 2) := fun i => if i ∈ S then some 0 else if i ∈ T then some 1 else none
  have h1 : chi (S ∪ T) = fun i => (φ i).bind (fun _ : Fin 2 => some 0) := by
    funext i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [chi, φ, hS, hT]
  have h2 : chi S = fun i => (φ i).bind (rho 0) := by
    funext i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [chi, φ, hS, hT, rho]
  have h3 : chi T = fun i => (φ i).bind (rho 1) := by
    funext i
    by_cases hS : i ∈ S
    · have hT : i ∉ T := Finset.disjoint_left.1 h hS
      simp [chi, φ, hS, hT, rho]
    · by_cases hT : i ∈ T <;> simp [chi, φ, hS, hT, rho]
  have key : F.map φ x = tup F hF ![F.map (chi S) x, F.map (chi T) x] := by
    refine (hF 2).1 (funext fun i => ?_)
    show F.map (rho i) (F.map φ x) = F.map (rho i) (tup F hF _)
    rw [tup_spec, ← F.map_comp]
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨(congrArg (fun f => F.map f x) h2).symm, (congrArg (fun f => F.map f x) h3).symm⟩
  rw [h1, F.map_comp, key]
  rfl

lemma gmul_comm (a b : F.obj 1) : gmul F hF a b = gmul F hF b a := by
  have h0 := tup_spec F hF ![a, b] 0
  have h1 := tup_spec F hF ![a, b] 1
  have e1 := map_union F hF (S := {0}) (T := {1}) (by decide) (tup F hF ![a, b])
  have e2 := map_union F hF (S := {1}) (T := {0}) (by decide) (tup F hF ![a, b])
  rw [chi_single, chi_single, h0, h1] at e1 e2
  rw [Finset.union_comm] at e2
  exact e1.symm.trans e2

lemma gone_mul (a : F.obj 1) : gmul F hF (gone F hF) a = a := by
  have hu : (chi Finset.univ : Fin 1 → Option (Fin 1)) = fun i => some i := by
    funext i; simp [chi, Subsingleton.elim i 0]
  have e := map_union F hF (S := ∅) (T := Finset.univ) (by simp) a
  rw [Finset.empty_union, map_empty F hF, hu, F.map_id] at e
  exact e.symm

lemma gmul_assoc (a b c : F.obj 1) : gmul F hF (gmul F hF a b) c = gmul F hF a (gmul F hF b c) := by
  have h0 := tup_spec F hF ![a, b, c] 0
  have h1 := tup_spec F hF ![a, b, c] 1
  have h2 := tup_spec F hF ![a, b, c] 2
  have e1 := map_union F hF (S := {0}) (T := {1}) (by decide) (tup F hF ![a, b, c])
  have e2 := map_union F hF (S := {1}) (T := {2}) (by decide) (tup F hF ![a, b, c])
  have e3 := map_union F hF (S := {0} ∪ {1}) (T := {2}) (by decide) (tup F hF ![a, b, c])
  have e4 := map_union F hF (S := {0}) (T := {1} ∪ {2}) (by decide) (tup F hF ![a, b, c])
  rw [e1, chi_single, chi_single, chi_single, h0, h1, h2] at e3
  rw [e2, chi_single, chi_single, chi_single, h0, h1, h2] at e4
  rw [Finset.union_assoc] at e3
  exact e3.symm.trans e4

noncomputable abbrev gMonoid : CommMonoid (F.obj 1) where
  mul := gmul F hF
  one := gone F hF
  mul_assoc := gmul_assoc F hF
  one_mul := gone_mul F hF
  mul_one a := (gmul_comm F hF a (gone F hF)).trans (gone_mul F hF a)
  mul_comm := gmul_comm F hF

lemma map_chi {n : ℕ} (S : Finset (Fin n)) (x : F.obj n) :
    letI := gMonoid F hF
    F.map (chi S) x = ∏ i ∈ S, F.map (rho i) x := by
  letI := gMonoid F hF
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact map_empty F hF x
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ← ih, ← chi_single, Finset.insert_eq,
      map_union F hF (Finset.disjoint_singleton_left.2 ha)]
    rfl

lemma gCompat : GammaCompat F (gMonoid F hF) := by
  intro n m φ x j
  have h : (fun i => (φ i).bind (rho j)) = chi (Finset.univ.filter (fun i => φ i = some j)) := by
    funext i
    cases h : φ i with
    | none => simp [chi, h]
    | some k => by_cases hk : k = j <;> simp [chi, rho, h, hk]
  rw [← F.map_comp, h]
  exact map_chi F hF _ x

lemma compat_fold (M : CommMonoid (F.obj 1)) (h : GammaCompat F M) (x : F.obj 2) :
    F.map (fun _ : Fin 2 => some 0) x = F.map (rho 0) x * F.map (rho 1) x := by
  have h1 := h 2 1 (fun _ => some 0) x 0
  rw [rho_one, F.map_id, Finset.filter_true_of_mem (fun _ _ => rfl), Fin.prod_univ_two] at h1
  exact h1

lemma compat_none (M : CommMonoid (F.obj 1)) (h : GammaCompat F M) {n : ℕ} (x : F.obj n) :
    F.map (fun _ : Fin n => (none : Option (Fin 1))) x = 1 := by
  have h1 := h n 1 (fun _ => none) x 0
  rw [rho_one, F.map_id, Finset.filter_false_of_mem (fun _ _ => by simp), Finset.prod_empty] at h1
  exact h1

lemma compat_mul (M : CommMonoid (F.obj 1)) (h : GammaCompat F M) (a b : F.obj 1) :
    a * b = gmul F hF a b := by
  have h1 := compat_fold F M h (tup F hF ![a, b])
  rw [tup_spec, tup_spec] at h1
  exact h1.symm

include hF in
lemma part1 : ∃! M : CommMonoid (F.obj 1), GammaCompat F M := by
  refine ⟨gMonoid F hF, gCompat F hF, fun M hM => ?_⟩
  refine CommMonoid.ext ?_
  funext a b
  exact compat_mul F hF M hM a b

end Gamma

section GammaOf

variable (A : Type) [CommMonoid A]

def gammaOf : GammaSet where
  obj n := Fin n → A
  map φ x := fun j => ∏ i ∈ Finset.univ.filter (fun i => φ i = some j), x i
  map_id n x := by
    funext j
    simp [Finset.prod_filter]
  map_comp f g x := by
    funext j
    rw [← Finset.prod_biUnion]
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext i
      simp [Option.bind_eq_some_iff, and_comm]
    · intro a _ b _ hab
      refine Finset.disjoint_left.2 fun i hi hj => hab ?_
      have h1 := (Finset.mem_filter.1 hi).2
      have h2 := (Finset.mem_filter.1 hj).2
      exact Option.some.inj (h1.symm.trans h2)

lemma gammaOf_rho {n : ℕ} (i : Fin n) (x : Fin n → A) (k : Fin 1) :
    (gammaOf A).map (rho i) x k = x i := by
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  show ∏ j ∈ Finset.univ.filter (fun j => rho i j = some 0), x j = x i
  have : Finset.univ.filter (fun j => rho i j = some 0) = {i} := by
    ext j
    by_cases h : j = i <;> simp [rho, h]
  rw [this, Finset.prod_singleton]

lemma gammaOf_rho' {n : ℕ} (i : Fin n) (x : Fin n → A) : (gammaOf A).map (rho i) x = fun _ => x i :=
  funext fun k => gammaOf_rho A i x k

lemma part2 : ∃ F : GammaSet, GammaSegal F ∧ ∃ (M : CommMonoid (F.obj 1)) (_ : F.obj 1 ≃* A), GammaCompat F M := by
  refine ⟨gammaOf A, fun n => ⟨fun x y h => ?_, fun v => ⟨fun i => v i 0, ?_⟩⟩,
    (inferInstance : CommMonoid (Fin 1 → A)), MulEquiv.funUnique (Fin 1) A, ?_⟩
  · funext i
    have := congrFun (congrFun h i) 0
    exact (gammaOf_rho A i x 0).symm.trans (this.trans (gammaOf_rho A i y 0))
  · funext i k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    exact gammaOf_rho A i _ 0
  · intro n m φ x j
    refine (gammaOf_rho' A j ((gammaOf A).map φ x)).trans ?_
    have key : ∀ y : Fin n → A, (∏ i ∈ Finset.univ.filter (fun i => φ i = some j), (fun _ : Fin 1 => y i)) =
        fun _ => (gammaOf A).map φ y j := by
      intro y
      funext k
      rw [Finset.prod_apply]
      rfl
    refine (key x).symm.trans ?_
    exact Finset.prod_congr rfl fun i _ => (gammaOf_rho' A i x).symm

end GammaOf

section Mor

variable (F G : GammaSet) (hF : GammaSegal F) (hG : GammaSegal G) (M : CommMonoid (F.obj 1)) (N : CommMonoid (G.obj 1))
  (hM : GammaCompat F M) (hN : GammaCompat G N)

include hG hM hN in
lemma part3a (f : F.obj 1 →* G.obj 1) :
    ∃! η : ∀ n, F.obj n → G.obj n, GammaNatural F G η ∧ ∀ a, η 1 a = f a := by
  have sp : ∀ (n : ℕ) (x : F.obj n) (i : Fin n),
      G.map (rho i) (tup G hG (fun i => f (F.map (rho i) x))) = f (F.map (rho i) x) :=
    fun n x i => tup_spec G hG _ i
  refine ⟨fun n x => tup G hG (fun i => f (F.map (rho i) x)), ⟨?_, ?_⟩, ?_⟩
  · intro n m φ x
    refine (hG m).1 (funext fun j => ?_)
    show G.map (rho j) (tup G hG _) = G.map (rho j) (G.map φ (tup G hG _))
    rw [sp, hM n m φ x j, map_prod, hN n m φ _ j]
    exact Finset.prod_congr rfl fun i _ => (sp n x i).symm
  · intro a
    have h := sp 1 a 0
    rw [rho_one, F.map_id, G.map_id] at h
    exact h
  · rintro η ⟨h1, h2⟩
    funext n x
    refine (hG n).1 (funext fun i => ?_)
    show G.map (rho i) (η n x) = G.map (rho i) (tup G hG _)
    rw [sp, ← h1, h2]

include hF hM hN in
lemma part3b (η : ∀ n, F.obj n → G.obj n) (h : GammaNatural F G η) :
    ∃ f : F.obj 1 →* G.obj 1, ∀ a, η 1 a = f a := by
  refine ⟨{ toFun := η 1, map_one' := ?_, map_mul' := ?_ }, fun a => rfl⟩
  · have h1 := h 1 1 (fun _ => none) (1 : F.obj 1)
    rw [compat_none F M hM, compat_none G N hN] at h1
    exact h1
  · intro a b
    have h1 := h 2 1 (fun _ => some 0) (tup F hF ![a, b])
    rw [compat_fold F M hM, compat_fold G N hN, ← h, ← h, tup_spec, tup_spec] at h1
    exact h1

end Mor

section Delta

variable (D : DeltaSet) (hD : DeltaSegal D)

noncomputable def dtup {n : ℕ} (v : Fin n → D.obj 1) : D.obj n := ((hD n).2 v).choose

lemma dtup_spec {n : ℕ} (v : Fin n → D.obj 1) (i : Fin n) :
    D.map (edge i.castSucc i.succ (Fin.castSucc_le_succ i)) (dtup D hD v) = v i :=
  congrFun ((hD n).2 v).choose_spec i

def cst {n m : ℕ} (a : Fin (n + 1)) : Fin (m + 1) →o Fin (n + 1) := ⟨fun _ => a, fun _ _ _ => le_rfl⟩

noncomputable def done : D.obj 1 := D.map (cst 0) (dtup D hD (fun i : Fin 0 => i.elim0))

noncomputable def dmul (a b : D.obj 1) : D.obj 1 := D.map (edge (0 : Fin (2 + 1)) 2 (by decide)) (dtup D hD ![a, b])

lemma map_degen {n : ℕ} (x : D.obj n) (a : Fin (n + 1)) : D.map (edge a a le_rfl) x = done D hD := by
  have h : edge a a le_rfl = (cst a : Fin (0 + 1) →o Fin (n + 1)).comp (cst 0 : Fin (1 + 1) →o Fin (0 + 1)) := by
    refine OrderHom.ext _ _ (funext fun i => ?_)
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [h, D.map_comp]
  exact congrArg _ ((hD 0).1 (funext fun i => i.elim0))

def tri {n : ℕ} (a b c : Fin (n + 1)) (h : a ≤ b) (h' : b ≤ c) : Fin (2 + 1) →o Fin (n + 1) :=
  ⟨![a, b, c], Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2 ⟨h, h'⟩)⟩

lemma map_edge {n : ℕ} (x : D.obj n) (a b c : Fin (n + 1)) (h : a ≤ b) (h' : b ≤ c) :
    D.map (edge a c (h.trans h')) x = dmul D hD (D.map (edge a b h) x) (D.map (edge b c h') x) := by
  have h1 : edge a c (h.trans h') = (tri a b c h h').comp (edge (0 : Fin (2 + 1)) 2 (by decide)) := by
    refine OrderHom.ext _ _ (funext fun i => ?_)
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have key : D.map (tri a b c h h') x = dtup D hD ![D.map (edge a b h) x, D.map (edge b c h') x] := by
    refine (hD 2).1 (funext fun i => ?_)
    show D.map (edge i.castSucc i.succ _) (D.map (tri a b c h h') x) = D.map (edge i.castSucc i.succ _) (dtup D hD _)
    rw [dtup_spec, ← D.map_comp]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine congrArg (fun f => D.map f x) (OrderHom.ext _ _ (funext fun i => ?_))
      revert i
      exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    · refine congrArg (fun f => D.map f x) (OrderHom.ext _ _ (funext fun i => ?_))
      revert i
      exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [h1, D.map_comp, key]
  rfl

lemma map_full (a : D.obj 1) : D.map (edge (0 : Fin (1 + 1)) 1 (by decide)) a = a := by
  have h : edge (0 : Fin (1 + 1)) 1 (by decide) = OrderHom.id := by
    refine OrderHom.ext _ _ (funext fun i => ?_)
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [h, D.map_id]

lemma done_mul (a : D.obj 1) : dmul D hD (done D hD) a = a := by
  have h := map_edge D hD a 0 0 1 le_rfl (by decide)
  rw [map_degen D hD, map_full] at h
  exact h.symm

lemma dmul_one (a : D.obj 1) : dmul D hD a (done D hD) = a := by
  have h := map_edge D hD a 0 1 1 (by decide) le_rfl
  rw [map_degen D hD, map_full] at h
  exact h.symm

lemma dmul_assoc (a b c : D.obj 1) : dmul D hD (dmul D hD a b) c = dmul D hD a (dmul D hD b c) := by
  have h0 : D.map (edge (0 : Fin (3 + 1)) 1 (by decide)) (dtup D hD ![a, b, c]) = a := dtup_spec D hD ![a, b, c] 0
  have h1 : D.map (edge (1 : Fin (3 + 1)) 2 (by decide)) (dtup D hD ![a, b, c]) = b := dtup_spec D hD ![a, b, c] 1
  have h2 : D.map (edge (2 : Fin (3 + 1)) 3 (by decide)) (dtup D hD ![a, b, c]) = c := dtup_spec D hD ![a, b, c] 2
  have e1 := map_edge D hD (dtup D hD ![a, b, c]) 0 1 2 (by decide) (by decide)
  have e2 := map_edge D hD (dtup D hD ![a, b, c]) 1 2 3 (by decide) (by decide)
  have e3 := map_edge D hD (dtup D hD ![a, b, c]) 0 2 3 (by decide) (by decide)
  have e4 := map_edge D hD (dtup D hD ![a, b, c]) 0 1 3 (by decide) (by decide)
  rw [h0, h1] at e1
  rw [h1, h2] at e2
  rw [e1, h2] at e3
  rw [e2, h0] at e4
  exact e3.symm.trans e4

noncomputable abbrev dMonoid : Monoid (D.obj 1) where
  mul := dmul D hD
  one := done D hD
  mul_assoc := dmul_assoc D hD
  one_mul := done_mul D hD
  mul_one := dmul_one D hD

include hD in
lemma part4 : ∃! M : Monoid (D.obj 1), DeltaCompat D M := by
  refine ⟨dMonoid D hD, fun n x a b c h h' => ⟨map_degen D hD x a, map_edge D hD x a b c h h'⟩, fun M hM => ?_⟩
  refine Monoid.ext ?_
  funext a b
  have h := (hM 2 (dtup D hD ![a, b]) 0 1 2 (by decide) (by decide)).2
  have h0 : D.map (edge (0 : Fin (2 + 1)) 1 (by decide)) (dtup D hD ![a, b]) = a := dtup_spec D hD ![a, b] 0
  have h1 : D.map (edge (1 : Fin (2 + 1)) 2 (by decide)) (dtup D hD ![a, b]) = b := dtup_spec D hD ![a, b] 1
  rw [h0, h1] at h
  exact h.symm

end Delta

section DeltaOf

variable (A : Type) [Monoid A]

/-- Families of elements on the edges of a simplex which are multiplicative. -/
def Nerve (n : ℕ) : Type :=
  {x : ∀ i j : Fin (n + 1), i ≤ j → A // (∀ i, x i i le_rfl = 1) ∧
    ∀ i j k (h : i ≤ j) (h' : j ≤ k), x i k (h.trans h') = x i j h * x j k h'}

def deltaOf : DeltaSet where
  obj n := Nerve A n
  map f x := ⟨fun i j h => x.1 (f i) (f j) (f.2 h), fun i => x.2.1 _, fun i j k h h' => x.2.2 _ _ _ _ _⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

lemma steps_bij (n : ℕ) :
    Function.Bijective (fun (x : Nerve A n) (i : Fin n) => x.1 i.castSucc i.succ (Fin.castSucc_le_succ i)) := by
  constructor
  · intro x y hxy
    have key : ∀ (d : ℕ) (i j : Fin (n + 1)) (h : i ≤ j), j.1 = i.1 + d → x.1 i j h = y.1 i j h := by
      intro d
      induction d with
      | zero =>
        intro i j h hd
        obtain rfl : i = j := Fin.ext (by omega)
        rw [x.2.1, y.2.1]
      | succ d ih =>
        intro i j h hd
        have hj := j.2
        have hlt : i.1 + d < n := by omega
        have hik : i ≤ (⟨i.1 + d, hlt⟩ : Fin n).castSucc := by
          rw [Fin.le_def]; simp
        have hj' : j = (⟨i.1 + d, hlt⟩ : Fin n).succ := Fin.ext (by simp; omega)
        subst hj'
        rw [x.2.2 i _ _ hik (Fin.castSucc_le_succ _), y.2.2 i _ _ hik (Fin.castSucc_le_succ _),
          ih i _ hik (by simp)]
        exact congrArg _ (congrFun hxy ⟨i.1 + d, hlt⟩)
    refine Subtype.ext ?_
    funext i j h
    exact key (j.1 - i.1) i j h (by have := Fin.le_def.1 h; omega)
  · intro v
    refine ⟨⟨fun i j _ => (((List.ofFn v).drop i.1).take (j.1 - i.1)).prod, fun i => by simp, ?_⟩, ?_⟩
    · intro i j k h h'
      have h1 := Fin.le_def.1 h
      have h2 := Fin.le_def.1 h'
      have e1 : k.1 - i.1 = (j.1 - i.1) + (k.1 - j.1) := by omega
      have e2 : i.1 + (j.1 - i.1) = j.1 := by omega
      show (((List.ofFn v).drop i.1).take (k.1 - i.1)).prod = _
      rw [e1, List.take_add, List.prod_append, List.drop_drop, e2]
    · funext i
      have hi : i.1 < (List.ofFn v).length := by simp
      show (((List.ofFn v).drop i.castSucc.1).take (i.succ.1 - i.castSucc.1)).prod = v i
      have e : i.succ.1 - i.castSucc.1 = 1 := by simp
      rw [e, Fin.val_castSucc, List.drop_eq_getElem_cons hi]
      simp

def ev (x : Nerve A 1) : A := x.1 0 1 (by decide)

lemma ev_bij : Function.Bijective (ev A) := by
  have h := (Equiv.funUnique (Fin 1) A).bijective.comp (steps_bij A 1)
  exact h

lemma part5 : ∃ D : DeltaSet, DeltaSegal D ∧ ∃ (M : Monoid (D.obj 1)) (_ : D.obj 1 ≃* A), DeltaCompat D M := by
  have hev : ∀ (n : ℕ) (x : Nerve A n) (a b : Fin (n + 1)) (h : a ≤ b),
      ev A ((deltaOf A).map (edge a b h) x) = x.1 a b h := fun _ _ _ _ _ => rfl
  let e : Nerve A 1 ≃ A := Equiv.ofBijective _ (ev_bij A)
  letI M : Monoid (Nerve A 1) := e.monoid
  have hmul : ∀ a b : Nerve A 1, ev A (a * b) = ev A a * ev A b := fun a b => e.apply_symm_apply _
  have hone : ev A 1 = 1 := e.apply_symm_apply _
  refine ⟨deltaOf A, fun n => ⟨fun x y hxy => ?_, fun w => ?_⟩, M, e.mulEquiv, ?_⟩
  · refine (steps_bij A n).1 (funext fun i => ?_)
    exact congrArg (ev A) (congrFun hxy i)
  · obtain ⟨x, hx⟩ := (steps_bij A n).2 (fun i => ev A (w i))
    refine ⟨x, funext fun i => (ev_bij A).1 ?_⟩
    exact congrFun hx i
  · intro n x a b c h h'
    refine ⟨(ev_bij A).1 ?_, (ev_bij A).1 ?_⟩
    · exact (x.2.1 a).trans hone.symm
    · exact (x.2.2 a b c h h').trans
        (hmul ((deltaOf A).map (edge a b h) x) ((deltaOf A).map (edge b c h') x)).symm

end DeltaOf

end OMA.P_mo_348302

open OMA.S_mo_348302 OMA.P_mo_348302 in
theorem OMA.solution : type_of% @OMA.S_mo_348302.main := by
  refine ⟨fun F hF => part1 F hF, fun A _ => part2 A, fun F G hF hG M N hM hN =>
    ⟨fun f => part3a F G hG M N hM hN f, fun η h => part3b F G hF M N hM hN η h⟩, fun D hD => part4 D hD,
    fun A _ => part5 A⟩
