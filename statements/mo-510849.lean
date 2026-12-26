import Mathlib

/-!
# Karoubi-Villamayor style definition of algebraic K-theory

Source: https://mathoverflow.net/questions/510849

For an associative unital ring A, define K_n(A) (for n >= 1) to be pi_{n-1} of the simplicial
group p |-> GL(A *_Z Z{t_0, ..., t_p} / (t_0 + ... + t_p - 1)), where Z{t_0, ..., t_p} denotes
the free associative algebra over Z and *_Z denotes the free product of associative unital
rings. Does this compute the Quillen algebraic K-theory K_n(A) of A?
-/

open scoped unitInterval

namespace OMA.S_mo_510849

/-- Defining relation $t_0 + \cdots + t_p = 1$ of the noncommutative algebraic $p$-simplex
$\mathbb{Z}\{t_0, \ldots, t_p\} / (t_0 + \cdots + t_p - 1)$. -/
inductive NcSimplexRel (p : ℕ) :
    FreeAlgebra ℤ (Fin (p + 1)) → FreeAlgebra ℤ (Fin (p + 1)) → Prop
  | sum_eq_one : NcSimplexRel p (∑ i : Fin (p + 1), FreeAlgebra.ι ℤ i) 1

/-- The noncommutative algebraic $p$-simplex ring
$\Delta^{\mathrm{nc}}_p = \mathbb{Z}\{t_0, \ldots, t_p\} / (t_0 + \cdots + t_p - 1)$. -/
abbrev NcSimplexRing (p : ℕ) : Type := RingQuot (NcSimplexRel p)

/-- The $i$-th coordinate generator $t_i \in \Delta^{\mathrm{nc}}_p$. -/
noncomputable def ncCoord (p : ℕ) (i : Fin (p + 1)) : NcSimplexRing p :=
  RingQuot.mkRingHom (NcSimplexRel p) (FreeAlgebra.ι ℤ i)

/-- Contravariant simplicial ring structure on $p \mapsto \Delta^{\mathrm{nc}}_p$: a monotone map
$\theta : [q] \to [p]$ induces the unital ring homomorphism sending
$t_j \mapsto \sum_{\theta(i) = j} t_i$. -/
noncomputable def ncSimplexMap {p q : ℕ} (θ : Fin (q + 1) →o Fin (p + 1)) :
    NcSimplexRing p →+* NcSimplexRing q :=
  let φ : FreeAlgebra ℤ (Fin (p + 1)) →+* NcSimplexRing q :=
    (FreeAlgebra.lift ℤ (fun j : Fin (p + 1) =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => θ i = j), ncCoord q i)).toRingHom
  RingQuot.lift ⟨φ, fun {_ _} h =>
    NcSimplexRel.casesOn h
      (((map_sum φ (fun j => FreeAlgebra.ι ℤ j) Finset.univ).trans
        ((Finset.sum_congr rfl fun j _ =>
          FreeAlgebra.lift_ι_apply _ j).trans
          ((Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)
            (fun i => ncCoord q i)).trans
            (((map_sum (RingQuot.mkRingHom (NcSimplexRel q))
                (fun i => FreeAlgebra.ι ℤ i) Finset.univ).symm).trans
              ((RingQuot.mkRingHom_rel NcSimplexRel.sum_eq_one).trans
                (map_one (RingQuot.mkRingHom (NcSimplexRel q)))))))).trans
        (map_one φ).symm)⟩

/-- Face homomorphism $\partial_i : \Delta^{\mathrm{nc}}_{p+1} \to \Delta^{\mathrm{nc}}_p$
(setting $t_i = 0$ and reindexing the remaining generators). -/
noncomputable def ncFace (p : ℕ) (i : Fin (p + 2)) :
    NcSimplexRing (p + 1) →+* NcSimplexRing p :=
  ncSimplexMap (Fin.succAboveOrderEmb i).toOrderHom

/-- The $i$-th degeneracy homomorphism $s_i : \Delta^{\mathrm{nc}}_p \to \Delta^{\mathrm{nc}}_{p+1}$
(sending $t_i \mapsto t_i + t_{i+1}$). -/
noncomputable def ncDegen (p : ℕ) (i : Fin (p + 1)) :
    NcSimplexRing p →+* NcSimplexRing (p + 1) :=
  ncSimplexMap ⟨Fin.predAbove i, Fin.predAbove_right_monotone i⟩

/-- Defining relations of the unital ring free product (coproduct over $\mathbb{Z}$)
$A *_{\mathbb{Z}} B$. -/
inductive RingFreeProdRel (A B : Type) [Ring A] [Ring B] :
    FreeAlgebra ℤ (A ⊕ B) → FreeAlgebra ℤ (A ⊕ B) → Prop
  | inl_one : RingFreeProdRel A B (FreeAlgebra.ι ℤ (Sum.inl 1)) 1
  | inl_add (a₁ a₂ : A) : RingFreeProdRel A B
      (FreeAlgebra.ι ℤ (Sum.inl (a₁ + a₂)))
      (FreeAlgebra.ι ℤ (Sum.inl a₁) + FreeAlgebra.ι ℤ (Sum.inl a₂))
  | inl_mul (a₁ a₂ : A) : RingFreeProdRel A B
      (FreeAlgebra.ι ℤ (Sum.inl (a₁ * a₂)))
      (FreeAlgebra.ι ℤ (Sum.inl a₁) * FreeAlgebra.ι ℤ (Sum.inl a₂))
  | inr_one : RingFreeProdRel A B (FreeAlgebra.ι ℤ (Sum.inr 1)) 1
  | inr_add (b₁ b₂ : B) : RingFreeProdRel A B
      (FreeAlgebra.ι ℤ (Sum.inr (b₁ + b₂)))
      (FreeAlgebra.ι ℤ (Sum.inr b₁) + FreeAlgebra.ι ℤ (Sum.inr b₂))
  | inr_mul (b₁ b₂ : B) : RingFreeProdRel A B
      (FreeAlgebra.ι ℤ (Sum.inr (b₁ * b₂)))
      (FreeAlgebra.ι ℤ (Sum.inr b₁) * FreeAlgebra.ι ℤ (Sum.inr b₂))

/-- Free product (coproduct of associative unital rings) $A *_{\mathbb{Z}} B$. -/
abbrev RingFreeProd (A B : Type) [Ring A] [Ring B] : Type :=
  RingQuot (RingFreeProdRel A B)

/-- Canonical left inclusion $A \to A *_{\mathbb{Z}} B$. -/
noncomputable def freeProdInl (A B : Type) [Ring A] [Ring B] : A →+* RingFreeProd A B :=
  let mk := RingQuot.mkRingHom (RingFreeProdRel A B)
  have hadd : ∀ a₁ a₂ : A, mk (FreeAlgebra.ι ℤ (Sum.inl (a₁ + a₂))) =
      mk (FreeAlgebra.ι ℤ (Sum.inl a₁)) + mk (FreeAlgebra.ι ℤ (Sum.inl a₂)) := fun a₁ a₂ =>
    (RingQuot.mkRingHom_rel (RingFreeProdRel.inl_add a₁ a₂)).trans (map_add mk _ _)
  { toFun := fun a => mk (FreeAlgebra.ι ℤ (Sum.inl a))
    map_one' := (RingQuot.mkRingHom_rel RingFreeProdRel.inl_one).trans (map_one mk)
    map_mul' := fun a₁ a₂ =>
      (RingQuot.mkRingHom_rel (RingFreeProdRel.inl_mul a₁ a₂)).trans (map_mul mk _ _)
    map_zero' := add_left_cancel
      (((hadd 0 0).symm.trans (congrArg (fun a => mk (FreeAlgebra.ι ℤ (Sum.inl a)))
        (zero_add 0))).trans (add_zero _).symm)
    map_add' := hadd }

/-- Canonical right inclusion $B \to A *_{\mathbb{Z}} B$. -/
noncomputable def freeProdInr (A B : Type) [Ring A] [Ring B] : B →+* RingFreeProd A B :=
  let mk := RingQuot.mkRingHom (RingFreeProdRel A B)
  have hadd : ∀ b₁ b₂ : B, mk (FreeAlgebra.ι ℤ (Sum.inr (b₁ + b₂))) =
      mk (FreeAlgebra.ι ℤ (Sum.inr b₁)) + mk (FreeAlgebra.ι ℤ (Sum.inr b₂)) := fun b₁ b₂ =>
    (RingQuot.mkRingHom_rel (RingFreeProdRel.inr_add b₁ b₂)).trans (map_add mk _ _)
  { toFun := fun b => mk (FreeAlgebra.ι ℤ (Sum.inr b))
    map_one' := (RingQuot.mkRingHom_rel RingFreeProdRel.inr_one).trans (map_one mk)
    map_mul' := fun b₁ b₂ =>
      (RingQuot.mkRingHom_rel (RingFreeProdRel.inr_mul b₁ b₂)).trans (map_mul mk _ _)
    map_zero' := add_left_cancel
      (((hadd 0 0).symm.trans (congrArg (fun b => mk (FreeAlgebra.ι ℤ (Sum.inr b)))
        (zero_add 0))).trans (add_zero _).symm)
    map_add' := hadd }

/-- Universal coproduct elimination $(f, g) : A *_{\mathbb{Z}} B \to C$. -/
noncomputable def freeProdLift {A B C : Type} [Ring A] [Ring B] [Ring C]
    (f : A →+* C) (g : B →+* C) : RingFreeProd A B →+* C :=
  let fg : A ⊕ B → C := Sum.elim f g
  let ψ : FreeAlgebra ℤ (A ⊕ B) →+* C := (FreeAlgebra.lift ℤ fg).toRingHom
  have hL : ∀ a : A, ψ (FreeAlgebra.ι ℤ (Sum.inl a)) = f a :=
    fun a => FreeAlgebra.lift_ι_apply fg (Sum.inl a)
  have hR : ∀ b : B, ψ (FreeAlgebra.ι ℤ (Sum.inr b)) = g b :=
    fun b => FreeAlgebra.lift_ι_apply fg (Sum.inr b)
  RingQuot.lift ⟨ψ, fun {_ _} h =>
    match h with
    | .inl_one => (hL 1).trans (f.map_one.trans ψ.map_one.symm)
    | .inl_add a₁ a₂ =>
      (hL (a₁ + a₂)).trans ((f.map_add a₁ a₂).trans
        ((congrArg₂ (· + ·) (hL a₁).symm (hL a₂).symm).trans (ψ.map_add _ _).symm))
    | .inl_mul a₁ a₂ =>
      (hL (a₁ * a₂)).trans ((f.map_mul a₁ a₂).trans
        ((congrArg₂ (· * ·) (hL a₁).symm (hL a₂).symm).trans (ψ.map_mul _ _).symm))
    | .inr_one => (hR 1).trans (g.map_one.trans ψ.map_one.symm)
    | .inr_add b₁ b₂ =>
      (hR (b₁ + b₂)).trans ((g.map_add b₁ b₂).trans
        ((congrArg₂ (· + ·) (hR b₁).symm (hR b₂).symm).trans (ψ.map_add _ _).symm))
    | .inr_mul b₁ b₂ =>
      (hR (b₁ * b₂)).trans ((g.map_mul b₁ b₂).trans
        ((congrArg₂ (· * ·) (hR b₁).symm (hR b₂).symm).trans (ψ.map_mul _ _).symm))⟩

/-- Functoriality of $A *_{\mathbb{Z}} -$ in the right factor. -/
noncomputable def freeProdMapRight (A : Type) [Ring A] {B C : Type} [Ring B] [Ring C]
    (g : B →+* C) : RingFreeProd A B →+* RingFreeProd A C :=
  freeProdLift (freeProdInl A C) ((freeProdInr A C).comp g)

/-- Stabilized infinite matrices over $R$ agreeing with the identity outside a finite block. -/
structure StabMat (R : Type) [Ring R] where
  entry : ℕ → ℕ → R
  isId_outside : ∃ N : ℕ, ∀ i j : ℕ, (N ≤ i ∨ N ≤ j) → entry i j = if i = j then 1 else 0

/-- Matrix entry product of stabilized infinite matrices. -/
noncomputable def stabMatMulEntry {R : Type} [Ring R] (M P : StabMat R) (i j : ℕ) : R :=
  ∑ᶠ k : ℕ, M.entry i k * P.entry k j

/-- Multiplicative monoid structure on `StabMat R`. -/
noncomputable instance instMonoidStabMat (R : Type) [Ring R] : Monoid (StabMat R) :=
  let sumEq : ∀ (M P : StabMat R) (L i j : ℕ),
      (∀ a b, (L ≤ a ∨ L ≤ b) → M.entry a b = if a = b then 1 else 0) →
      i < L → stabMatMulEntry M P i j = ∑ k ∈ Finset.range L, M.entry i k * P.entry k j :=
    fun M P L i j hM hi =>
      finsum_eq_sum_of_support_subset _ fun k hk => Finset.mem_coe.mpr (Finset.mem_range.mpr
        (lt_of_not_ge fun hLk => hk
          ((congrArg (· * P.entry k j)
            ((hM i k (Or.inr hLk)).trans (if_neg (ne_of_lt (lt_of_lt_of_le hi hLk))))).trans
            (zero_mul _))))
  let upBd : ∀ {M : StabMat R} {N L : ℕ}, N ≤ L →
      (∀ a b, (N ≤ a ∨ N ≤ b) → M.entry a b = if a = b then 1 else 0) →
      ∀ a b, (L ≤ a ∨ L ≤ b) → M.entry a b = if a = b then 1 else 0 :=
    fun hNL h a b hab => h a b (hab.imp (le_trans hNL) (le_trans hNL))
  let mulFn : StabMat R → StabMat R → StabMat R := fun M P =>
    { entry := stabMatMulEntry M P
      isId_outside :=
        Exists.elim M.isId_outside fun N₁ h₁ =>
        Exists.elim P.isId_outside fun N₂ h₂ =>
        ⟨max N₁ N₂, fun i j hij =>
          let L := max (max N₁ N₂) (max i j) + 1
          have h1L := upBd (le_trans (le_max_left N₁ N₂)
            (le_trans (le_max_left _ _) (Nat.le_succ _))) h₁
          have hiL : i < L := Nat.lt_succ_of_le (le_trans (le_max_left i j) (le_max_right _ _))
          have hjL : j < L := Nat.lt_succ_of_le (le_trans (le_max_right i j) (le_max_right _ _))
          (sumEq M P L i j h1L hiL).trans
            (hij.elim
              (fun hi =>
                (Finset.sum_congr rfl fun k _ =>
                  (congrArg (· * P.entry k j)
                    (h₁ i k (Or.inl (le_trans (le_max_left N₁ N₂) hi)))).trans
                    ((ite_mul (i = k) 1 0 (P.entry k j)).trans
                      (if_congr Iff.rfl (one_mul _) (zero_mul _)))).trans
                  ((Finset.sum_ite_eq (Finset.range L) i (fun k => P.entry k j)).trans
                    ((if_pos (Finset.mem_range.mpr hiL)).trans
                      (h₂ i j (Or.inl (le_trans (le_max_right N₁ N₂) hi))))))
              (fun hj =>
                (Finset.sum_congr rfl fun k _ =>
                  (congrArg (M.entry i k * ·)
                    (h₂ k j (Or.inr (le_trans (le_max_right N₁ N₂) hj)))).trans
                    ((mul_ite (k = j) (M.entry i k) 1 0).trans
                      (if_congr Iff.rfl (mul_one _) (mul_zero _)))).trans
                  ((Finset.sum_ite_eq' (Finset.range L) j (fun k => M.entry i k)).trans
                    ((if_pos (Finset.mem_range.mpr hjL)).trans
                      (h₁ i j (Or.inr (le_trans (le_max_left N₁ N₂) hj)))))))⟩ }
  let oneMat : StabMat R := ⟨fun i j => if i = j then 1 else 0, ⟨0, fun _ _ _ => rfl⟩⟩
  let mkExt : ∀ {A B : StabMat R}, (∀ i j, A.entry i j = B.entry i j) → A = B :=
    fun {A B} h =>
      match A, B, funext fun i => funext fun j => h i j with
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  { mul := mulFn
    one := oneMat
    one_mul := fun M => mkExt fun i j =>
      let L := i + 1
      have hiL : i < L := Nat.lt_succ_self i
      (sumEq oneMat M L i j (fun _ _ _ => rfl) hiL).trans
        ((Finset.sum_congr rfl fun k _ =>
          (ite_mul (i = k) 1 0 (M.entry k j)).trans
            (if_congr Iff.rfl (one_mul _) (zero_mul _))).trans
          ((Finset.sum_ite_eq (Finset.range L) i (fun k => M.entry k j)).trans
            (if_pos (Finset.mem_range.mpr hiL))))
    mul_one := fun M => mkExt fun i j =>
      Exists.elim M.isId_outside fun N hM =>
        let L := max N (max i j) + 1
        have hiL : i < L := Nat.lt_succ_of_le (le_trans (le_max_left i j) (le_max_right _ _))
        have hjL : j < L := Nat.lt_succ_of_le (le_trans (le_max_right i j) (le_max_right _ _))
        (sumEq M oneMat L i j (upBd (le_trans (le_max_left _ _) (Nat.le_succ _)) hM) hiL).trans
          ((Finset.sum_congr rfl fun k _ =>
            (mul_ite (k = j) (M.entry i k) 1 0).trans
              (if_congr Iff.rfl (mul_one _) (mul_zero _))).trans
            ((Finset.sum_ite_eq' (Finset.range L) j (fun k => M.entry i k)).trans
              (if_pos (Finset.mem_range.mpr hjL))))
    mul_assoc := fun A B C => mkExt fun i j =>
      Exists.elim A.isId_outside fun N₁ h₁ =>
      Exists.elim B.isId_outside fun N₂ h₂ =>
      Exists.elim (mulFn A B).isId_outside fun N₁₂ h₁₂ =>
        let L := max (max N₁ N₂) (max N₁₂ i) + 1
        have hA := upBd (le_trans (le_max_left N₁ N₂)
          (le_trans (le_max_left _ _) (Nat.le_succ _))) h₁
        have hB := upBd (le_trans (le_max_right N₁ N₂)
          (le_trans (le_max_left _ _) (Nat.le_succ _))) h₂
        have hAB := upBd (le_trans (le_max_left N₁₂ i)
          (le_trans (le_max_right _ _) (Nat.le_succ _))) h₁₂
        have hiL : i < L := Nat.lt_succ_of_le (le_trans (le_max_right N₁₂ i) (le_max_right _ _))
        ((sumEq (mulFn A B) C L i j hAB hiL).trans
          ((Finset.sum_congr rfl fun l _ =>
            (congrArg (· * C.entry l j) (sumEq A B L i l hA hiL)).trans
              (Finset.sum_mul (Finset.range L) (fun k => A.entry i k * B.entry k l)
                (C.entry l j))).trans
            (Finset.sum_comm.trans
              (Finset.sum_congr rfl fun k hk =>
                ((Finset.sum_congr rfl fun l _ => mul_assoc _ _ _).trans
                  (Finset.mul_sum (Finset.range L) (fun l => B.entry k l * C.entry l j)
                    (A.entry i k)).symm).trans
                  (congrArg (A.entry i k * ·)
                    (sumEq B C L k j hB (Finset.mem_range.mp hk)).symm))))).trans
          (sumEq A (mulFn B C) L i j hA hiL).symm }

/-- The infinite general linear group $\mathrm{GL}(R) = \varinjlim_N \mathrm{GL}_N(R)$. -/
abbrev StableGL (R : Type) [Ring R] : Type := (StabMat R)ˣ

/-- Functorial action of a unital ring homomorphism $f : R \to S$ on `StabMat`. -/
noncomputable def stabMatMap {R S : Type} [Ring R] [Ring S] (f : R →+* S) :
    StabMat R →* StabMat S where
  toFun M :=
    { entry := fun i j => f (M.entry i j)
      isId_outside := Exists.elim M.isId_outside fun N hN =>
        ⟨N, fun i j hij => (congrArg f (hN i j hij)).trans
          (if h : i = j then (congrArg f (if_pos h)).trans (f.map_one.trans (if_pos h).symm)
           else (congrArg f (if_neg h)).trans (f.map_zero.trans (if_neg h).symm))⟩ }
  map_one' :=
    have h1 : (fun i j : ℕ => f (if i = j then (1 : R) else 0)) =
        (fun i j : ℕ => if i = j then (1 : S) else 0) :=
      funext fun i => funext fun j =>
        if h : i = j then (congrArg f (if_pos h)).trans (f.map_one.trans (if_pos h).symm)
        else (congrArg f (if_neg h)).trans (f.map_zero.trans (if_neg h).symm)
    Eq.recOn (motive := fun e _ =>
        ∀ h₂, ({ entry := fun i j : ℕ => f (if i = j then (1 : R) else 0),
                 isId_outside := _ } : StabMat S) = ⟨e, h₂⟩)
      h1 (fun _ => rfl) _
  map_mul' M P :=
    have hent : ∀ i j : ℕ, f (stabMatMulEntry M P i j) =
        ∑ᶠ k : ℕ, f (M.entry i k) * f (P.entry k j) := fun i j =>
      Exists.elim M.isId_outside fun N hM =>
        let L := max N i + 1
        have hiL : i < L := Nat.lt_succ_of_le (le_max_right N i)
        have hNL : N ≤ L := le_trans (le_max_left N i) (Nat.le_succ _)
        have hsub1 : Function.support (fun k => M.entry i k * P.entry k j) ⊆ ↑(Finset.range L) :=
          fun k hk => Finset.mem_coe.mpr (Finset.mem_range.mpr
            (lt_of_not_ge fun hLk => hk ((congrArg (· * P.entry k j)
              ((hM i k (Or.inr (le_trans hNL hLk))).trans
                (if_neg (ne_of_lt (lt_of_lt_of_le hiL hLk))))).trans (zero_mul _))))
        have hsub2 : Function.support (fun k => f (M.entry i k) * f (P.entry k j)) ⊆
            ↑(Finset.range L) :=
          fun k hk => Finset.mem_coe.mpr (Finset.mem_range.mpr
            (lt_of_not_ge fun hLk => hk ((congrArg (· * f (P.entry k j))
              ((congrArg f ((hM i k (Or.inr (le_trans hNL hLk))).trans
                (if_neg (ne_of_lt (lt_of_lt_of_le hiL hLk))))).trans f.map_zero)).trans
              (zero_mul _))))
        ((congrArg f (finsum_eq_sum_of_support_subset _ hsub1)).trans
          ((map_sum f _ (Finset.range L)).trans
            (Finset.sum_congr rfl fun _ _ => f.map_mul _ _))).trans
          (finsum_eq_sum_of_support_subset _ hsub2).symm
    have mkE : ∀ {X Y : StabMat S}, X.entry = Y.entry → X = Y := fun {X Y} h =>
      match X, Y, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    mkE (funext fun i => funext fun j => hent i j)

/-- Functorial action of a unital ring homomorphism $f : R \to S$ on $\mathrm{GL}(R)$. -/
noncomputable def stableGLMap {R S : Type} [Ring R] [Ring S] (f : R →+* S) :
    StableGL R →* StableGL S :=
  Units.map (stabMatMap f)

/-- Degree-$p$ group $\mathrm{GL}(A *_{\mathbb{Z}} \mathbb{Z}\{t_0, \ldots, t_p\} /
(t_0 + \cdots + t_p - 1))$ of the noncommutative Karoubi-Villamayor simplicial group. -/
abbrev NcKVGroup (A : Type) [Ring A] (p : ℕ) : Type :=
  StableGL (RingFreeProd A (NcSimplexRing p))

/-- Face homomorphisms $\partial_i : G_{p+1}(A) \to G_p(A)$ ($0 \le i \le p + 1$). -/
noncomputable def ncKVFace (A : Type) [Ring A] (p : ℕ) (i : Fin (p + 2)) :
    NcKVGroup A (p + 1) →* NcKVGroup A p :=
  stableGLMap (freeProdMapRight A (ncFace p i))

/-- Degeneracy homomorphisms $s_i : G_p(A) \to G_{p+1}(A)$ ($0 \le i \le p$). -/
noncomputable def ncKVDegen (A : Type) [Ring A] (p : ℕ) (i : Fin (p + 1)) :
    NcKVGroup A p →* NcKVGroup A (p + 1) :=
  stableGLMap (freeProdMapRight A (ncDegen p i))

/-- Moore $m$-cycles $Z_m(G_\bullet(A))$ of the simplicial group $G_\bullet(A)$: all of $G_0(A)$
for $m = 0$, and $\bigcap_{i = 0}^m \ker \partial_i$ for $m \ge 1$. -/
noncomputable def mooreCycles (A : Type) [Ring A] : (m : ℕ) → Subgroup (NcKVGroup A m)
  | 0 => ⊤
  | m + 1 => ⨅ i : Fin (m + 2), (ncKVFace A m i).ker

/-- Moore $m$-boundaries $B_m(G_\bullet(A)) = \partial_0(\bigcap_{i = 1}^{m+1} \ker \partial_i)$
inside $Z_m(G_\bullet(A))$ (already normal in $Z_m$ under $s_0$-conjugation). -/
noncomputable def mooreBoundaries (A : Type) [Ring A] (m : ℕ) : Subgroup (mooreCycles A m) :=
  (Subgroup.map (ncKVFace A m 0)
    (⨅ i : Fin (m + 1), (ncKVFace A m i.succ).ker)).subgroupOf (mooreCycles A m)

/-- The proposed Karoubi-Villamayor-style group $K_n(A) = \pi_{n-1}(G_\bullet(A))$ ($n \ge 1$). -/
noncomputable abbrev ProposedK (A : Type) [Ring A] (n : ℕ) : Type :=
  ↥(mooreCycles A (n - 1)) ⧸ Subgroup.normalClosure (mooreBoundaries A (n - 1))

/-- Type wrapper carrying the discrete topology. -/
def DiscType (α : Type) : Type := α

instance instTopDiscType (α : Type) : TopologicalSpace (DiscType α) := ⊥

/-- Raw simplices $\bigsqcup_{p \ge 0} G^p \times \Delta^p$ of the bar classifying space $BG$. -/
def BGLCell (G : Type) : Type :=
  Σ p : ℕ, DiscType (Fin p → G) × ↥(stdSimplex ℝ (Fin (p + 1)))

instance instTopBGLCell (G : Type) : TopologicalSpace (BGLCell G) :=
  instTopologicalSpaceSigma

/-- Coface inclusion $\delta_i : \Delta^p \hookrightarrow \Delta^{p+1}$ inserting $0$ at $i$. -/
def simplexCoface {p : ℕ} (i : Fin (p + 2))
    (u : ↥(stdSimplex ℝ (Fin (p + 1)))) : ↥(stdSimplex ℝ (Fin (p + 2))) :=
  ⟨fun r => ∑ k ∈ Finset.univ.filter (fun k : Fin (p + 1) => i.succAbove k = r), u.1 k,
    ⟨fun _ => Finset.sum_nonneg fun k _ => u.2.1 k,
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) u.1).trans u.2.2⟩⟩

/-- Codegeneracy projection $\sigma_j : \Delta^{p+1} \to \Delta^p$ summing coordinates $j, j+1$. -/
def simplexCodegen {p : ℕ} (j : Fin (p + 1))
    (u : ↥(stdSimplex ℝ (Fin (p + 2)))) : ↥(stdSimplex ℝ (Fin (p + 1))) :=
  ⟨fun m => ∑ r ∈ Finset.univ.filter (fun r : Fin (p + 2) => Fin.predAbove j r = m), u.1 r,
    ⟨fun _ => Finset.sum_nonneg fun r _ => u.2.1 r,
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) u.1).trans u.2.2⟩⟩

/-- Face map $d_i : G^{p+1} \to G^p$ of the bar nerve $N_\bullet G$. -/
def barFace {G : Type} [Group G] {p : ℕ} (i : Fin (p + 2))
    (g : Fin (p + 1) → G) (k : Fin p) : G :=
  if k.1 + 1 < i.1 then g ⟨k.1, Nat.lt_succ_of_lt k.2⟩
  else if k.1 + 1 = i.1 then g ⟨k.1, Nat.lt_succ_of_lt k.2⟩ * g ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
  else g ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩

/-- Degeneracy map $s_j : G^p \to G^{p+1}$ of the bar nerve $N_\bullet G$ (inserting $1$ at $j$). -/
def barDegen {G : Type} [Group G] {p : ℕ} (j : Fin (p + 1))
    (g : Fin p → G) (r : Fin (p + 1)) : G :=
  if hlt : r.1 < j.1 then g ⟨r.1, lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.2)⟩
  else if heq : r.1 = j.1 then 1
  else
    have hgt : j.1 < r.1 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
    have hpos : 1 ≤ r.1 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hgt)
    g ⟨r.1 - 1, Nat.sub_lt_left_of_lt_add hpos (r.2.trans_eq (Nat.add_comm p 1))⟩

/-- Face and degeneracy gluing relations of the geometric realization $BG = |N_\bullet G|$. -/
inductive BGLRel (G : Type) [Group G] : BGLCell G → BGLCell G → Prop
  | face (p : ℕ) (i : Fin (p + 2)) (g : Fin (p + 1) → G)
      (u : ↥(stdSimplex ℝ (Fin (p + 1)))) :
      BGLRel G ⟨p + 1, g, simplexCoface i u⟩ ⟨p, barFace i g, u⟩
  | degen (p : ℕ) (j : Fin (p + 1)) (g : Fin p → G)
      (u : ↥(stdSimplex ℝ (Fin (p + 2)))) :
      BGLRel G ⟨p + 1, barDegen j g, u⟩ ⟨p, g, simplexCodegen j u⟩

/-- The classifying space $BG = |N_\bullet G|$ with its quotient (CW) topology. -/
def BGL (G : Type) [Group G] : Type := Quot (BGLRel G)

instance instTopBGL (G : Type) [Group G] : TopologicalSpace (BGL G) :=
  instTopologicalSpaceQuot

/-- Basepoint of $BG$ (the unique $0$-simplex). -/
noncomputable def bglBase (G : Type) [Group G] : BGL G :=
  Quot.mk (BGLRel G) ⟨0, Fin.elim0, ⟨fun _ => 1,
    ⟨fun _ => zero_le_one, (Finset.sum_const (1 : ℝ)).trans (one_smul ℕ (1 : ℝ))⟩⟩⟩

/-- The $1$-simplex loop $[0, 1] \to BG$ associated to an element $g \in G$. -/
noncomputable def bglEdgeLoop {G : Type} [Group G] (g : G) (s : ↥unitInterval) : BGL G :=
  Quot.mk (BGLRel G) ⟨1, fun _ => g,
    ⟨fun k => if k = 0 then 1 - s.1 else s.1,
      ⟨fun k => dite (k = 0)
        (fun h => (sub_nonneg.mpr s.2.2).trans_eq (if_pos h).symm)
        (fun h => s.2.1.trans_eq (if_neg h).symm),
        (Fin.sum_univ_two _).trans (sub_add_cancel 1 s.1)⟩⟩⟩

/-- Closed Euclidean $d$-disk $D^d$ and boundary sphere $S^{d-1}$. -/
abbrev EucDisk (d : ℕ) : Type := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

abbrev EucSphere (d : ℕ) : Type := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Normalized angle parameter $S^1 \to [0, 1]$ sending the basepoint $(1, 0)$ to $0$. -/
noncomputable def circleAngle (z : EucSphere 2) : ↥unitInterval :=
  let θ : ℝ := Real.arccos (z.1 0) / (2 * Real.pi)
  have hθ0 : 0 ≤ θ := div_nonneg (Real.arccos_nonneg _) (mul_nonneg zero_le_two Real.pi_nonneg)
  have hpi2 : Real.pi ≤ 2 * Real.pi :=
    (le_add_of_nonneg_left Real.pi_nonneg).trans_eq (two_mul Real.pi).symm
  have hθ1 : θ ≤ 1 := (div_le_one (mul_pos two_pos Real.pi_pos)).mpr
    (le_trans (Real.arccos_le_pi _) hpi2)
  if 0 ≤ z.1 1 then ⟨θ, ⟨hθ0, hθ1⟩⟩
  else ⟨1 - θ, ⟨sub_nonneg.mpr hθ1, sub_le_self 1 hθ0⟩⟩

/-- The perfect elementary/commutator subgroup $E(A) = [\mathrm{GL}(A), \mathrm{GL}(A)]$. -/
noncomputable def elemSubgroup (A : Type) [Ring A] : Subgroup (StableGL A) :=
  commutator (StableGL A)

/-- First stage $B\mathrm{GL}(A)_2$ of Quillen's plus-construction: attach one $2$-cell $D^2_e$
for each $e \in E(A)$ along its edge loop to kill $E(A)$ in $\pi_1$. -/
inductive BGL2Rel (A : Type) [Ring A] :
    BGL (StableGL A) ⊕ (DiscType ↥(elemSubgroup A) × EucDisk 2) →
    BGL (StableGL A) ⊕ (DiscType ↥(elemSubgroup A) × EucDisk 2) → Prop
  | attach (e : ↥(elemSubgroup A)) (z : EucSphere 2) :
      BGL2Rel A (Sum.inl (bglEdgeLoop e.1 (circleAngle z)))
        (Sum.inr (e, ⟨z.1, Metric.sphere_subset_closedBall z.2⟩))

/-- The $2$-cell attachment space $B\mathrm{GL}(A)_2$. -/
abbrev BGL2 (A : Type) [Ring A] : Type := Quot (BGL2Rel A)

noncomputable instance instTopBGL2 (A : Type) [Ring A] : TopologicalSpace (BGL2 A) :=
  instTopologicalSpaceQuot

/-- Basepoint of $B\mathrm{GL}(A)_2$. -/
noncomputable def bgl2Base (A : Type) [Ring A] : BGL2 A :=
  Quot.mk (BGL2Rel A) (Sum.inl (bglBase (StableGL A)))

/-- Second stage $B\mathrm{GL}(A)_3(\alpha)$ of Quillen's plus-construction: attach one $3$-cell
$D^3_e$ for each $e \in E(A)$ along $\alpha_e : S^2 \to B\mathrm{GL}(A)_2$. -/
inductive BGL3Rel (A : Type) [Ring A]
    (α : ↥(elemSubgroup A) → C(EucSphere 3, BGL2 A)) :
    BGL2 A ⊕ (DiscType ↥(elemSubgroup A) × EucDisk 3) →
    BGL2 A ⊕ (DiscType ↥(elemSubgroup A) × EucDisk 3) → Prop
  | attach (e : ↥(elemSubgroup A)) (z : EucSphere 3) :
      BGL3Rel A α (Sum.inl (α e z))
        (Sum.inr (e, ⟨z.1, Metric.sphere_subset_closedBall z.2⟩))

/-- The $3$-cell attachment space $B\mathrm{GL}(A)_3(\alpha)$. -/
abbrev BGL3 (A : Type) [Ring A] (α : ↥(elemSubgroup A) → C(EucSphere 3, BGL2 A)) : Type :=
  Quot (BGL3Rel A α)

noncomputable instance instTopBGL3 (A : Type) [Ring A]
    (α : ↥(elemSubgroup A) → C(EucSphere 3, BGL2 A)) : TopologicalSpace (BGL3 A α) :=
  instTopologicalSpaceQuot

/-- Basepoint of $B\mathrm{GL}(A)_3(\alpha)$. -/
noncomputable def bgl3Base (A : Type) [Ring A]
    (α : ↥(elemSubgroup A) → C(EucSphere 3, BGL2 A)) : BGL3 A α :=
  Quot.mk (BGL3Rel A α) (Sum.inl (bgl2Base A))

/-- Canonical inclusion $\iota_\alpha : B\mathrm{GL}(A) \to B\mathrm{GL}(A)_3(\alpha)$. -/
noncomputable def bglToBgl3 (A : Type) [Ring A]
    (α : ↥(elemSubgroup A) → C(EucSphere 3, BGL2 A)) (x : BGL (StableGL A)) : BGL3 A α :=
  Quot.mk (BGL3Rel A α) (Sum.inl (Quot.mk (BGL2Rel A) (Sum.inl x)))

/-- Basepoint $(1, 0, 0) \in S^2$. -/
noncomputable def sphere3Base : EucSphere 3 :=
  ⟨EuclideanSpace.single 0 1,
    (dist_zero_right (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).trans
      ((PiLp.norm_single 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3) (1 : ℝ)).trans norm_one)⟩

/-- Homotopy fiber of a map $f : X \to Y$ over $y_0 \in Y$. -/
def HomotopyFiber {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (y₀ : Y) : Type :=
  { q : X × C(↥unitInterval, Y) // q.2 0 = f q.1 ∧ q.2 1 = y₀ }

instance instTopHomotopyFiber {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (y₀ : Y) : TopologicalSpace (HomotopyFiber f y₀) :=
  instTopologicalSpaceSubtype

/-- Integral singular homology functor $H_q(-; \mathbb{Z})$. -/
noncomputable def singHomZ (q : ℕ) : CategoryTheory.Functor TopCat AddCommGrpCat :=
  (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat q).obj (AddCommGrpCat.of ℤ)

/-- A space $F$ is acyclic if $\widetilde{H}_q(F; \mathbb{Z}) = 0$ for all $q \ge 0$. -/
def IsAcyclicSpace (F : Type) [TopologicalSpace F] : Prop :=
  CategoryTheory.IsIso
    ((singHomZ 0).map (TopCat.ofHom ⟨fun _ : F => PUnit.unit, continuous_const⟩)) ∧
  ∀ q : ℕ, Subsingleton ((singHomZ (q + 1)).obj (TopCat.of F))

/-- Quillen's $3$-cell attaching family producing the acyclic map
$\iota : B\mathrm{GL}(A) \to B\mathrm{GL}(A)^+$ with $\ker \pi_1(\iota) = E(A)$. -/
noncomputable def quillenAttach3 (A : Type) [Ring A] :
    ↥(elemSubgroup A) → C(EucSphere 3, BGL2 A) :=
  open scoped Classical in
  if h : ∃ α : ↥(elemSubgroup A) → C(EucSphere 3, BGL2 A),
      (∀ e, α e sphere3Base = bgl2Base A) ∧
      IsAcyclicSpace (HomotopyFiber (bglToBgl3 A α) (bgl3Base A α))
  then Classical.choose h
  else fun _ => ContinuousMap.const (EucSphere 3) (bgl2Base A)

/-- Quillen's plus-construction $B\mathrm{GL}(A)^+$. -/
abbrev BGLPlus (A : Type) [Ring A] : Type := BGL3 A (quillenAttach3 A)

/-- Basepoint of $B\mathrm{GL}(A)^+$. -/
noncomputable def bglPlusBase (A : Type) [Ring A] : BGLPlus A :=
  bgl3Base A (quillenAttach3 A)

/-- Quillen's higher algebraic $K$-theory $K_n(A) = \pi_n(B\mathrm{GL}(A)^+, *)$ ($n \ge 1$). -/
abbrev QuillenK (A : Type) [Ring A] (n : ℕ) : Type :=
  HomotopyGroup.Pi n (BGLPlus A) (bglPlusBase A)

/-- Does $\pi_{n-1}$ of the simplicial group
$\mathrm{GL}(A *_{\mathbb{Z}} \mathbb{Z}\{t_0, \ldots, t_\bullet\} /
(t_0 + \cdots + t_\bullet - 1))$ compute Quillen's algebraic $K$-theory $K_n(A)$ for $n \ge 1$? -/
theorem main :
    ∀ (A : Type) [Ring A] (k : ℕ),
      Nonempty (ProposedK A (k + 1) ≃* QuillenK A (k + 1)) := by
  sorry

end OMA.S_mo_510849
