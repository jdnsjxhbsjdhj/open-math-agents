import OMAStatements.S_mo_106746
-- Earlier partial proof by: claude-opus-5-6
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a5388390b6128fc2fcf80a68c4ffb071a74a430c/reductions/mo-106746.R1.lean (via LTS Wiki)
namespace OMA.R_mo_106746_R1
open OMA.S_mo_106746
def H1 : Prop := genus 5 2 = 2
def H2 : Prop := ∀ n k : ℕ,
  Nat.card (johnson n k).Dart = n.choose k * (k*(n-k)) ∧
  (2 ≤ k*(n-k) →
    12 + Nat.card (johnson n k).Dart ≤ 12*genus n k + 6*n.choose k)
def H3 : Prop := ∀ n k : ℕ, k ≤ n →
  let t := min k (n-k)
  0 < t → genus n k + n.choose (t-1) ≤
    n.choose (t-1) * orientableGenus (⊤ : SimpleGraph (Fin (n-t+1))) + (t-1)*n.choose t + 1
def H4 : Prop := ∀ s : ℕ, 2 ≤ s →
  orientableGenus (⊤ : SimpleGraph (Fin s)) ≤ completeGenus s
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_106746.main := by
  intro five euler glue complete
  refine ⟨five,?_⟩
  intro n k hk
  let t := min k (n-k)
  have ht1 : t ≤ k := min_le_left ..
  have ht2 : t ≤ n-k := min_le_right ..
  have hv : n.choose t = n.choose k := by
    rcases le_total k (n-k) with h|h
    · simp [t,Nat.min_eq_left h]
    · simp [t,Nat.min_eq_right h,Nat.choose_symm hk]
  have hd : t*(n-t) = k*(n-k) := by
    rcases le_total k (n-k) with h|h
    · simp [t,Nat.min_eq_left h]
    · simp [t,Nat.min_eq_right h,Nat.sub_sub_self hk,Nat.mul_comm]
  obtain ⟨card,lower⟩ := euler n k
  refine ⟨?_,?_,?_⟩
  · intro hz
    change t = 0 at hz
    rw [hz,zero_mul] at hd
    exact if_pos (show Nat.card (johnson n k).Dart = 0 by rw [card,← hd,Nat.mul_zero])
  · intro hn ht
    change 0 < t at ht
    have hdeg : 2 ≤ k*(n-k) := by
      by_cases h : k=1
      · subst k; omega
      · exact le_trans (show 2 ≤ k by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have h := lower hdeg
    rw [card] at h
    change 12 + n.choose t*t*(n-t) ≤ _ + 6*n.choose t
    rwa [hv,Nat.mul_assoc,hd]
  · intro ht
    have h := glue n k hk ht
    have hs : 2 ≤ n-t+1 := by change 0 < t at ht; omega
    exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (complete _ hs)) _) _)
end OMA.R_mo_106746_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a5388390b6128fc2fcf80a68c4ffb071a74a430c/proofs/mo-106746.R1.H2.lean (via LTS Wiki)
open OMA.S_mo_106746
namespace OMA.Sol106746H2
theorem pow_apply_invariant {α β : Type*} (f : Equiv.Perm α) (g : α → β)
    (hg : ∀ x, g (f x) = g x) (i : ℕ) (x : α) : g ((f ^ i) x) = g x := by
  induction i with
  | zero => rw [pow_zero, Equiv.Perm.one_apply]
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hg, ih]
theorem sameCycle_invariant {α β : Type*} [Finite α] (f : Equiv.Perm α) (g : α → β)
    (hg : ∀ x, g (f x) = g x) {x y : α} (h : f.SameCycle x y) : g x = g y := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  exact (pow_apply_invariant f g hg i x).symm
theorem conj_pow_apply {α γ : Type*} (e : α ≃ γ) (σ : Equiv.Perm γ) (i : ℕ) (x : α) :
    ((e.trans (σ.trans e.symm) : Equiv.Perm α) ^ i) x = e.symm ((σ ^ i) (e x)) := by
  induction i with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply, Equiv.symm_apply_apply]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ' σ, Equiv.Perm.mul_apply]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
def rotSigma {β : Type*} (m : β → ℕ) : Equiv.Perm (Σ b : β, Fin (m b)) :=
  Equiv.sigmaCongrRight (fun b => finRotate (m b))
theorem rotSigma_pow_apply {β : Type*} (m : β → ℕ) (i : ℕ) (b : β) (x : Fin (m b)) :
    ((rotSigma m) ^ i) ⟨b, x⟩ = ⟨b, ((finRotate (m b)) ^ i) x⟩ := by
  induction i with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ' (finRotate (m b)), Equiv.Perm.mul_apply]
    rfl
theorem finRotate_exists_pow (m : ℕ) (x y : Fin m) : ∃ i : ℕ, ((finRotate m) ^ i) x = y := by
  by_cases hm : 2 ≤ m
  · have hx : finRotate m x ≠ x := Equiv.Perm.mem_support.1
      (by rw [support_finRotate_of_le hm]; exact Finset.mem_univ x)
    have hy : finRotate m y ≠ y := Equiv.Perm.mem_support.1
      (by rw [support_finRotate_of_le hm]; exact Finset.mem_univ y)
    exact ((isCycle_finRotate_of_le hm).sameCycle hx hy).exists_nat_pow_eq
  · refine ⟨0, ?_⟩
    rw [pow_zero, Equiv.Perm.one_apply]
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    omega
theorem rotSigma_exists_pow {β : Type*} (m : β → ℕ) (p q : Σ b : β, Fin (m b))
    (h : p.1 = q.1) : ∃ i : ℕ, ((rotSigma m) ^ i) p = q := by
  obtain ⟨b, x⟩ := p
  obtain ⟨b', y⟩ := q
  obtain rfl : b = b' := h
  obtain ⟨i, hi⟩ := finRotate_exists_pow (m b) x y
  exact ⟨i, by rw [rotSigma_pow_apply, hi]⟩
noncomputable def fibreEquiv {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    α ≃ Σ b : β, Fin (Fintype.card {x // f x = b}) :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight (fun b => Fintype.equivFin {x // f x = b}))
theorem fibreEquiv_fst {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (x : α) :
    (fibreEquiv f x).1 = f x := rfl
theorem fibreEquiv_symm {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (p : Σ b : β, Fin (Fintype.card {x // f x = b})) : f ((fibreEquiv f).symm p) = p.1 :=
  ((Fintype.equivFin {x // f x = p.1}).symm p.2).2
theorem exists_perm_sameCycle_iff {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    ∃ r : Equiv.Perm α, ∀ x y, r.SameCycle x y ↔ f x = f y := by
  refine ⟨(fibreEquiv f).trans ((rotSigma (fun b => Fintype.card {x // f x = b})).trans
    (fibreEquiv f).symm), fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine sameCycle_invariant _ f (fun z => ?_) h
    exact (fibreEquiv_symm f
      ((rotSigma (fun b => Fintype.card {x // f x = b})) (fibreEquiv f z))).trans
      (fibreEquiv_fst f z)
  · obtain ⟨i, hi⟩ := rotSigma_exists_pow (fun b => Fintype.card {x // f x = b})
      (fibreEquiv f x) (fibreEquiv f y) h
    refine ⟨(i : ℤ), ?_⟩
    rw [zpow_natCast, conj_pow_apply, hi, Equiv.symm_apply_apply]
theorem three_mul_card_quot_le {X : Type*} [Finite X] (φ : Equiv.Perm X)
    (h1 : ∀ d, φ d ≠ d) (h2 : ∀ d, φ (φ d) ≠ d) :
    3 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) ≤ Nat.card X := by
  have key : ∀ (x : X) (a b : ℕ), a < 3 → b < 3 → (φ ^ a) x = (φ ^ b) x → a = b := by
    intro x a b ha hb h
    have h1' : φ (φ x) ≠ φ x := fun h' => h1 x (φ.injective h')
    have e0 : (φ ^ 0) x = x := by rw [pow_zero, Equiv.Perm.one_apply]
    have e1 : (φ ^ 1) x = φ x := by rw [pow_one]
    have e2 : (φ ^ 2) x = φ (φ x) := by rw [sq, Equiv.Perm.mul_apply]
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · rfl
    · rw [e0, e1] at h; exact absurd h.symm (h1 x)
    · rw [e0, e2] at h; exact absurd h.symm (h2 x)
    · rw [e1, e0] at h; exact absurd h (h1 x)
    · rfl
    · rw [e1, e2] at h; exact absurd h.symm h1'
    · rw [e2, e0] at h; exact absurd h (h2 x)
    · rw [e2, e1] at h; exact absurd h h1'
    · rfl
  have hsc : ∀ (x : X) (a : ℕ),
      Quotient.mk (Equiv.Perm.SameCycle.setoid φ) ((φ ^ a) x) = Quotient.mk _ x :=
    fun x _ => Quotient.sound (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl φ x))
  have hg : Function.Injective
      (fun p : Quotient (Equiv.Perm.SameCycle.setoid φ) × Fin 3 => (φ ^ (p.2 : ℕ)) p.1.out) := by
    rintro ⟨c, a⟩ ⟨c', b⟩ h
    have h' : (φ ^ (a : ℕ)) c.out = (φ ^ (b : ℕ)) c'.out := h
    have hc : c = c' := by
      rw [← Quotient.out_eq c, ← Quotient.out_eq c', ← hsc c.out a, ← hsc c'.out b, h']
    subst hc
    exact Prod.ext rfl (Fin.ext (key c.out a b a.isLt b.isLt h'))
  have hcard := Nat.card_le_card_of_injective _ hg
  rw [Nat.card_prod, Nat.card_fin] at hcard
  omega
noncomputable def cyclePt {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X)
    (c : {c // c ∈ σ.cycleFactorsFinset}) : X :=
  Classical.choose (Equiv.Perm.mem_cycleFactorsFinset_iff.1 c.2).1.nonempty_support
theorem cyclePt_mem {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X)
    (c : {c // c ∈ σ.cycleFactorsFinset}) : cyclePt σ c ∈ (c.1 : Equiv.Perm X).support :=
  Classical.choose_spec (Equiv.Perm.mem_cycleFactorsFinset_iff.1 c.2).1.nonempty_support
noncomputable def classMap {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    {x // x ∈ σ.supportᶜ} ⊕ {c // c ∈ σ.cycleFactorsFinset} →
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
  Sum.elim (fun x => Quotient.mk _ x.1) (fun c => Quotient.mk _ (cyclePt σ c))
theorem card_quot_add_card_support {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) + σ.support.card =
      Fintype.card X + σ.cycleFactorsFinset.card := by
  have hfix : ∀ x : {x // x ∈ σ.supportᶜ}, σ x.1 = x.1 := fun x => by
    by_contra h
    exact (Finset.mem_compl.1 x.2) (Equiv.Perm.mem_support.2 h)
  have hmem : ∀ c : {c // c ∈ σ.cycleFactorsFinset}, cyclePt σ c ∈ σ.support := fun c =>
    Equiv.Perm.mem_cycleFactorsFinset_support_le c.2 (cyclePt_mem σ c)
  have hf : Function.Injective (classMap σ) := by
    rintro (x | c) (y | c') h
    · have h1 : σ.SameCycle x.1 y.1 := Quotient.exact h
      exact congrArg Sum.inl (Subtype.ext (h1.eq_of_left (hfix x)))
    · exfalso
      have h1 : σ.SameCycle x.1 (cyclePt σ c') := Quotient.exact h
      have h2 := hmem c'
      rw [← h1.eq_of_left (hfix x), Equiv.Perm.mem_support] at h2
      exact h2 (hfix x)
    · exfalso
      have h1 : σ.SameCycle y.1 (cyclePt σ c) := Quotient.exact h.symm
      have h2 := hmem c
      rw [← h1.eq_of_left (hfix y), Equiv.Perm.mem_support] at h2
      exact h2 (hfix y)
    · have h1 : σ.SameCycle (cyclePt σ c) (cyclePt σ c') := Quotient.exact h
      have e1 := Equiv.Perm.cycle_is_cycleOf (cyclePt_mem σ c) c.2
      have e2 := Equiv.Perm.cycle_is_cycleOf (cyclePt_mem σ c') c'.2
      exact congrArg Sum.inr (Subtype.ext (e1.trans (h1.cycleOf_eq.trans e2.symm)))
  have hs : Function.Surjective (classMap σ) := by
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    by_cases hx : σ x = x
    · exact ⟨Sum.inl ⟨x, Finset.mem_compl.2 (fun h => (Equiv.Perm.mem_support.1 h) hx)⟩, rfl⟩
    · have hc : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Equiv.Perm.mem_support.2 hx)
      refine ⟨Sum.inr ⟨σ.cycleOf x, hc⟩, ?_⟩
      have h1 := (Equiv.Perm.mem_support_cycleOf_iff.1 (cyclePt_mem σ ⟨σ.cycleOf x, hc⟩)).1
      exact Quotient.sound h1.symm
  have hcard := Nat.card_congr (Equiv.ofBijective (classMap σ) ⟨hf, hs⟩)
  rw [Nat.card_sum, Nat.card_eq_finsetCard, Nat.card_eq_finsetCard, Finset.card_compl] at hcard
  have hle := σ.support.card_le_univ
  omega
theorem units_neg_one_pow_mod (a : ℕ) : ((-1 : ℤˣ) ^ a) = (-1) ^ (a % 2) := by
  conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
theorem units_one_ne_neg_one : (1 : ℤˣ) ≠ -1 := by
  intro h
  have h' := congrArg Units.val h
  rw [Units.val_one, Units.val_neg, Units.val_one] at h'
  omega
theorem mod_two_eq_of_neg_one_pow_eq {a b : ℕ} (h : ((-1 : ℤˣ) ^ a) = (-1) ^ b) :
    a % 2 = b % 2 := by
  rw [units_neg_one_pow_mod a, units_neg_one_pow_mod b] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · omega
  · rw [ha, hb, pow_zero, pow_one] at h
    exact absurd h units_one_ne_neg_one
  · rw [ha, hb, pow_zero, pow_one] at h
    exact absurd h.symm units_one_ne_neg_one
  · omega
theorem sign_eq_neg_one_pow {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    Equiv.Perm.sign σ =
      (-1) ^ (Fintype.card X + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType]
  have h1 : Multiset.card σ.cycleType = σ.cycleFactorsFinset.card := Multiset.card_map _ _
  have h2 := card_quot_add_card_support σ
  have h3 := σ.support.card_le_univ
  rw [h1, units_neg_one_pow_mod, units_neg_one_pow_mod (Fintype.card X + _)]
  congr 1
  omega
section Graph
variable {V : Type*}
theorem symm_fst' {G : SimpleGraph V} (d : G.Dart) : d.symm.fst = d.snd := rfl
theorem rot_fst {G : SimpleGraph V} {r : Equiv.Perm G.Dart} (hr : isRotation G r)
    (d : G.Dart) : (r d).fst = d.fst :=
  ((hr d (r d)).1 (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl r d))).symm
theorem phi_apply {G : SimpleGraph V} (r : Equiv.Perm G.Dart) (d : G.Dart) :
    (r * reverseDart G) d = r d.symm := rfl
theorem phi_ne {G : SimpleGraph V} {r : Equiv.Perm G.Dart} (hr : isRotation G r)
    (d : G.Dart) : (r * reverseDart G) d ≠ d := by
  intro h
  have h1 : ((r * reverseDart G) d).fst = d.snd := by
    rw [phi_apply, rot_fst hr, symm_fst']
  rw [h] at h1
  exact d.fst_ne_snd h1
theorem phi_phi_ne [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : Equiv.Perm G.Dart} (hr : isRotation G r) (hdeg : ∀ v, 2 ≤ G.degree v)
    (d : G.Dart) : (r * reverseDart G) ((r * reverseDart G) d) ≠ d := by
  intro h
  rw [phi_apply, phi_apply] at h
  have h2 : (r d.symm).snd = d.fst := by
    have h' : (r (r d.symm).symm).fst = d.fst := congrArg (fun x : G.Dart => x.fst) h
    rwa [rot_fst hr, symm_fst'] at h'
  have h1 : (r d.symm).fst = d.snd := by rw [rot_fst hr, symm_fst']
  have hfix : r d.symm = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
  have hall : ∀ x : G.Dart, x.fst = d.snd → x = d.symm := by
    intro x hx
    have hsc : r.SameCycle d.symm x := (hr d.symm x).2 (by rw [symm_fst', hx])
    exact (hsc.eq_of_left hfix).symm
  have hsub : (Finset.univ.filter fun x : G.Dart => x.fst = d.snd) ⊆ {d.symm} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_singleton]
    exact hall x hx.2
  have hcard := Finset.card_le_card hsub
  rw [SimpleGraph.dart_fst_fiber_card_eq_degree, Finset.card_singleton] at hcard
  have h3 := hdeg d.snd
  omega
theorem three_mul_faces_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Equiv.Perm G.Dart} (hr : isRotation G r)
    (hdeg : ∀ v, 2 ≤ G.degree v) : 3 * faces G r ≤ Nat.card G.Dart :=
  three_mul_card_quot_le (r * reverseDart G) (phi_ne hr) (phi_phi_ne hr hdeg)
theorem exists_rotation [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ r : Equiv.Perm G.Dart, isRotation G r := by
  obtain ⟨r, hr⟩ := exists_perm_sameCycle_iff (fun d : G.Dart => d.fst)
  exact ⟨r, hr⟩
theorem card_quot_rotation {G : SimpleGraph V} {r : Equiv.Perm G.Dart}
    (hr : isRotation G r) (hex : ∀ v, ∃ d : G.Dart, d.fst = v) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid r)) = Nat.card V := by
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift (fun d : G.Dart => d.fst) (fun a b h => (hr a b).1 h))
    ⟨?_, ?_⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' (fun a b h => ?_)
    exact Quotient.sound ((hr a b).2 h)
  · intro v
    obtain ⟨d, hd⟩ := hex v
    exact ⟨Quotient.mk _ d, hd⟩
theorem card_quot_reverse [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (reverseDart G))) = G.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift (fun d : G.Dart => (⟨d.edge, d.edge_mem⟩ : G.edgeSet))
    (fun a b h => Subtype.ext (sameCycle_invariant (reverseDart G) (fun d : G.Dart => d.edge)
      (fun d => d.edge_symm) h))) ⟨?_, ?_⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' (fun a b h => ?_)
    have h' : a.edge = b.edge := congrArg Subtype.val h
    rcases (SimpleGraph.dart_edge_eq_iff a b).1 h' with rfl | rfl
    · rfl
    · exact Quotient.sound (show (reverseDart G).SameCycle b.symm b from
        ⟨1, by rw [zpow_one]; exact SimpleGraph.Dart.symm_symm b⟩)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u w => exact ⟨Quotient.mk _ ⟨(u, w), by simpa using he⟩, rfl⟩
theorem faces_parity [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : Equiv.Perm G.Dart} (hr : isRotation G r) (hex : ∀ v, ∃ d : G.Dart, d.fst = v) :
    (faces G r + Nat.card V + Nat.card G.Dart / 2) % 2 = 0 := by
  have h1 := sign_eq_neg_one_pow (r * reverseDart G)
  rw [Equiv.Perm.sign_mul, sign_eq_neg_one_pow r, sign_eq_neg_one_pow (reverseDart G),
    ← pow_add] at h1
  have h4 := mod_two_eq_of_neg_one_pow_eq h1
  rw [card_quot_rotation hr hex, card_quot_reverse G] at h4
  have h5 := G.dart_card_eq_twice_card_edges
  have h6 : faces G r = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (r * reverseDart G))) :=
    rfl
  rw [h6, Nat.card_eq_fintype_card (α := G.Dart)]
  omega
theorem sInf_le_bound {S : Set ℕ} {P : ℕ → Prop} (hne : S.Nonempty) (hP : ∀ g ∈ S, P g) :
    P (sInf S) :=
  hP _ (Nat.sInf_mem hne)
theorem genus_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, 2 ≤ G.degree v) (hV : 3 * Nat.card V ≤ Nat.card G.Dart / 2 + 6)
    (hD : Nat.card G.Dart ≠ 0) :
    12 + Nat.card G.Dart ≤ 12 * orientableGenus G + 6 * Nat.card V := by
  have hex : ∀ v, ∃ d : G.Dart, d.fst = v := fun v => by
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (by have h0 := hdeg v; omega)
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have heven : Nat.card G.Dart % 2 = 0 := by
    rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges]
    omega
  obtain ⟨r0, hr0⟩ := exists_rotation G
  have hF0 := three_mul_faces_le hr0 hdeg
  have hP0 := faces_parity hr0 hex
  unfold orientableGenus
  rw [if_neg hD]
  refine sInf_le_bound (P := fun g => 12 + Nat.card G.Dart ≤ 12 * g + 6 * Nat.card V) ?_ ?_
  · exact ⟨(2 + Nat.card G.Dart / 2 - Nat.card V - faces G r0) / 2, r0, hr0, by omega⟩
  · rintro g ⟨r, hr, hg⟩
    have hF := three_mul_faces_le hr hdeg
    show 12 + Nat.card G.Dart ≤ 12 * g + 6 * Nat.card V
    omega
end Graph
section Exchange
variable {α : Type*} [DecidableEq α]
theorem exch_inj {S : Finset α} {a b a' b' : α} (ha : a ∈ S) (hb : b ∉ S)
    (h : insert b (S.erase a) = insert b' (S.erase a')) : a = a' ∧ b = b' := by
  have h1 : b ∈ insert b' (S.erase a') := by
    rw [← h]
    exact Finset.mem_insert_self b _
  have h2 : a ∉ insert b' (S.erase a') := by
    rw [← h]
    intro hmem
    rcases Finset.mem_insert.1 hmem with hab | hmem'
    · exact hb (by rw [← hab]; exact ha)
    · exact (Finset.mem_erase.1 hmem').1 rfl
  constructor
  · by_contra hne
    exact h2 (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, ha⟩))
  · rcases Finset.mem_insert.1 h1 with h3 | h3
    · exact h3
    · exact absurd (Finset.mem_erase.1 h3).2 hb
theorem exch_surj {S T : Finset α} {k : ℕ} (hS : S.card = k) (hT : T.card = k)
    (hST : (S ∩ T).card + 1 = k) : ∃ a ∈ S, ∃ b, b ∉ S ∧ T = insert b (S.erase a) := by
  have e1 := Finset.card_sdiff_add_card_inter S T
  have e2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at e2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (S \ T).card = 1 by omega)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show (T \ S).card = 1 by omega)
  have haST : a ∈ S \ T := by
    rw [ha]
    exact Finset.mem_singleton_self a
  have hbTS : b ∈ T \ S := by
    rw [hb]
    exact Finset.mem_singleton_self b
  rw [Finset.mem_sdiff] at haST hbTS
  refine ⟨a, haST.1, b, hbTS.2, ?_⟩
  ext x
  rw [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hx
    by_cases hxS : x ∈ S
    · exact Or.inr ⟨fun hxa => haST.2 (by rw [← hxa]; exact hx), hxS⟩
    · left
      have hx' : x ∈ T \ S := Finset.mem_sdiff.2 ⟨hx, hxS⟩
      rw [hb] at hx'
      exact Finset.mem_singleton.1 hx'
  · rintro (rfl | ⟨hxa, hxS⟩)
    · exact hbTS.1
    · by_contra hxT
      have hx' : x ∈ S \ T := Finset.mem_sdiff.2 ⟨hxS, hxT⟩
      rw [ha] at hx'
      exact hxa (Finset.mem_singleton.1 hx')
end Exchange
instance johnsonDecAdj (n k : ℕ) : DecidableRel (johnson n k).Adj := fun S T =>
  inferInstanceAs (Decidable (S ≠ T ∧ (S.val ∩ T.val).card + 1 = k))
def exchV {n k : ℕ} (S : Vertex n k) (a b : Fin n) (ha : a ∈ S.val) (hb : b ∉ S.val) :
    Vertex n k :=
  ⟨insert b (S.val.erase a), by
    have h1 : 0 < S.val.card := Finset.card_pos.2 ⟨a, ha⟩
    have h2 := S.prop
    rw [Finset.card_insert_of_notMem (show b ∉ S.val.erase a from
      fun h => hb (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem ha]
    omega⟩
theorem exchV_adj {n k : ℕ} (S : Vertex n k) (a b : Fin n) (ha : a ∈ S.val) (hb : b ∉ S.val) :
    (johnson n k).Adj S (exchV S a b ha hb) := by
  show S ≠ exchV S a b ha hb ∧ (S.val ∩ (exchV S a b ha hb).val).card + 1 = k
  refine ⟨fun h => hb ?_, ?_⟩
  · rw [h]
    exact Finset.mem_insert_self b _
  · show (S.val ∩ insert b (S.val.erase a)).card + 1 = k
    rw [Finset.inter_insert_of_notMem hb, Finset.inter_eq_right.2 (Finset.erase_subset a S.val),
      Finset.card_erase_of_mem ha]
    have h1 : 0 < S.val.card := Finset.card_pos.2 ⟨a, ha⟩
    have h2 := S.prop
    omega
theorem johnson_degree (n k : ℕ) (S : Vertex n k) : (johnson n k).degree S = k * (n - k) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hS : (S.val ×ˢ S.valᶜ).card = k * (n - k) := by
    rw [Finset.card_product, Finset.card_compl, S.prop, Fintype.card_fin]
  rw [← hS]
  symm
  refine Finset.card_bij (fun p hp => exchV S p.1 p.2 (Finset.mem_product.1 hp).1
    (Finset.mem_compl.1 (Finset.mem_product.1 hp).2)) ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_neighborFinset]
    exact exchV_adj S _ _ _ _
  · intro p hp q hq h
    have h' : insert p.2 (S.val.erase p.1) = insert q.2 (S.val.erase q.1) :=
      congrArg Subtype.val h
    obtain ⟨e1, e2⟩ := exch_inj (Finset.mem_product.1 hp).1
      (Finset.mem_compl.1 (Finset.mem_product.1 hp).2) h'
    exact Prod.ext e1 e2
  · intro T hT
    rw [SimpleGraph.mem_neighborFinset] at hT
    obtain ⟨-, hcard⟩ := hT
    obtain ⟨a, ha, b, hb, hTeq⟩ := exch_surj S.prop T.prop hcard
    exact ⟨(a, b), Finset.mem_product.2 ⟨ha, Finset.mem_compl.2 hb⟩, Subtype.ext hTeq.symm⟩
theorem johnson_vertex_card (n k : ℕ) : Nat.card (Vertex n k) = n.choose k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]
theorem johnson_dart_card (n k : ℕ) :
    Nat.card (johnson n k).Dart = n.choose k * (k * (n - k)) := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
  simp only [johnson_degree, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, johnson_vertex_card]
theorem johnson_count_bound (n k : ℕ) (h : 2 ≤ k * (n - k)) :
    6 * n.choose k ≤ n.choose k * (k * (n - k)) + 12 := by
  rcases Nat.lt_or_ge (k * (n - k)) 6 with h6 | h6
  · have hm : 0 < n - k := by
      rcases Nat.eq_zero_or_pos (n - k) with h0 | h0
      · rw [h0, Nat.mul_zero] at h
        omega
      · exact h0
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, Nat.zero_mul] at h
        omega
      · exact h0
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    rw [Nat.add_sub_cancel_left] at h h6 hm ⊢
    have hk5 : k ≤ 5 := by
      have h7 := Nat.le_mul_of_pos_right k hm
      omega
    have hm5 : m ≤ 5 := by
      have h7 := Nat.le_mul_of_pos_left m hk
      omega
    interval_cases k <;> interval_cases m <;> first | omega | decide
  · have h7 := Nat.mul_le_mul_left (n.choose k) h6
    omega
end OMA.Sol106746H2
theorem JH.solH2 : OMA.R_mo_106746_R1.H2 := by
  intro n k
  refine ⟨OMA.Sol106746H2.johnson_dart_card n k, fun h => ?_⟩
  have hV := OMA.Sol106746H2.johnson_vertex_card n k
  have hD := OMA.Sol106746H2.johnson_dart_card n k
  have hb := OMA.Sol106746H2.johnson_count_bound n k h
  have hkn : k ≤ n := by
    by_contra hkn
    have h0 : n - k = 0 := by omega
    rw [h0, Nat.mul_zero] at h
    omega
  have hpos : 0 < n.choose k := Nat.choose_pos hkn
  have hd2 : 2 ≤ n.choose k * (k * (n - k)) := le_trans h (Nat.le_mul_of_pos_left _ hpos)
  have key := OMA.Sol106746H2.genus_bound (johnson n k)
    (fun v => by rw [OMA.Sol106746H2.johnson_degree]; exact h)
    (by rw [hD, hV]; omega) (by rw [hD]; omega)
  rw [hD, hV] at key
  rw [hD]
  exact key

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a5388390b6128fc2fcf80a68c4ffb071a74a430c/proofs/mo-106746.R1.H3.lean (via LTS Wiki)
open OMA.S_mo_106746
open OMA.S_mo_106746 OMA.Sol106746H2 Equiv Equiv.Perm
open scoped Classical
noncomputable section
namespace JohnsonGlue
private theorem swap_invariant_map {X Y : Type} (f : X → Y) {a b : X} (h : f a = f b)
    (x : X) : f (Equiv.swap a b x) = f x := by
  by_cases ha : x = a
  · rw [ha, Equiv.swap_apply_left, h]
  by_cases hb : x = b
  · rw [hb, Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]
theorem swap_loss {X : Type} [Finite X] (σ : Perm X) (a b : X) :
    Nat.card (Quotient (SameCycle.setoid σ)) ≤
      Nat.card (Quotient (SameCycle.setoid (Equiv.swap a b * σ))) + 1 := by
  let τ := Equiv.swap a b * σ
  let q := Quotient.mk (SameCycle.setoid σ)
  let f := fun x : X => if q x = q b then q a else q x
  have he : f a = f b := by simp [f]
  have hi : ∀ x, f (τ x) = f x := by
    intro x
    have hc : q (σ x) = q x := Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl σ x))
    change f (Equiv.swap a b (σ x)) = f x
    rw [swap_invariant_map f he]
    simp only [f,hc]
  let F : Quotient (SameCycle.setoid τ) → Quotient (SameCycle.setoid σ) :=
    Quotient.lift f (fun _ _ h => sameCycle_invariant τ f hi h)
  let G := fun o : Option (Quotient (SameCycle.setoid τ)) => o.elim (q b) F
  have hG : Function.Surjective G := by
    intro y
    refine Quotient.inductionOn y (fun x => ?_)
    by_cases h : q x = q b
    · exact ⟨none, h.symm⟩
    · refine ⟨some (Quotient.mk _ x), ?_⟩
      change f x = q x
      exact if_neg h
  rw [← Finite.card_option]
  exact Nat.card_le_card_of_surjective G hG
theorem swap_joins {X : Type} [Finite X] (σ : Perm X) (a b : X)
    (hne : ¬σ.SameCycle a b) : (Equiv.swap a b * σ).SameCycle a b := by
  let τ := Equiv.swap a b * σ
  have walk : ∀ n : ℕ, τ.SameCycle a ((σ ^ n) a) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_apply]
    | succ n ih =>
      rw [pow_succ', mul_apply]
      by_cases ha : σ ((σ ^ n) a) = a
      · rw [ha]
      have hb : σ ((σ ^ n) a) ≠ b := by
        intro h
        apply hne
        rw [← h, sameCycle_apply_right, sameCycle_pow_right]
      have h := ih.apply_right
      change τ.SameCycle a (Equiv.swap a b (σ ((σ ^ n) a))) at h
      rw [Equiv.swap_apply_of_ne_of_ne ha hb] at h
      exact h
  have hpre : σ.SameCycle a (σ.symm a) := sameCycle_symm_apply_right.mpr SameCycle.rfl
  obtain ⟨n,hn⟩ := hpre.exists_nat_pow_eq
  have h := (walk n).apply_right
  change τ.SameCycle a (Equiv.swap a b (σ ((σ ^ n) a))) at h
  rw [hn, Equiv.apply_symm_apply, Equiv.swap_apply_left] at h
  exact h
theorem swap_gain {X : Type} [Finite X] (σ : Perm X) (a b : X)
    (hne : ¬σ.SameCycle a b) :
    Nat.card (Quotient (SameCycle.setoid (Equiv.swap a b * σ))) <
      Nat.card (Quotient (SameCycle.setoid σ)) := by
  let τ := Equiv.swap a b * σ
  let q := Quotient.mk (SameCycle.setoid τ)
  have he : q a = q b := Quotient.sound (swap_joins σ a b hne)
  have hi : ∀ x, q (σ x) = q x := by
    intro x
    rw [← swap_invariant_map q he (σ x)]
    exact Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl τ x))
  let F : Quotient (SameCycle.setoid σ) → Quotient (SameCycle.setoid τ) :=
    Quotient.lift q (fun _ _ h => sameCycle_invariant σ q hi h)
  have hF : Function.Surjective F := by
    intro y
    exact Quotient.inductionOn y (fun x => ⟨Quotient.mk _ x, rfl⟩)
  by_contra! h
  have inj := (hF.bijective_of_nat_card_le h).1
  apply hne
  exact Quotient.exact (inj (a₁ := Quotient.mk _ a) (a₂ := Quotient.mk _ b) he)
theorem splice {V : Type} [Finite V] (G : SimpleGraph V)
    (hex : ∀ v, ∃ d : G.Dart, d.fst = v) (r : Perm G.Dart)
    (hf : ∀ d, (r d).fst = d.fst) :
    ∃ ρ : Perm G.Dart, isRotation G ρ ∧
      faces G r + Nat.card V ≤ faces G ρ + Nat.card (Quotient (SameCycle.setoid r)) := by
  let := Fintype.ofFinite V
  generalize hn : Nat.card (Quotient (SameCycle.setoid r)) = n
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases h : ∀ a b : G.Dart, a.fst = b.fst → r.SameCycle a b
    · have hrot : isRotation G r := fun a b =>
        ⟨fun hab => sameCycle_invariant r (fun d => d.fst) hf hab, h a b⟩
      exact ⟨r,hrot,by rw [← hn, card_quot_rotation hrot hex]⟩
    push Not at h
    obtain ⟨a,b,he,hne⟩ := h
    let r' := @Equiv.swap G.Dart (Classical.typeDecidableEq _) a b * r
    have hg : Nat.card (Quotient (SameCycle.setoid r')) < n := by
      rw [← hn]
      exact swap_gain r a b hne
    have hf' : ∀ d, (r' d).fst = d.fst := fun d =>
      (swap_invariant_map (fun x : G.Dart => x.fst) he (r d)).trans (hf d)
    obtain ⟨ρ,hρ,hbound⟩ := ih _ hg r' hf' rfl
    have hl : faces G r ≤ faces G r' + 1 := by
      have hl' := swap_loss (r * reverseDart G) a b
      rw [← mul_assoc] at hl'
      exact hl'
    exact ⟨ρ,hρ,by omega⟩
private def labelComplement {n t : ℕ} (ht : 0 < t) (htn : t < n) (b : Vertex n (t-1)) :
    Fin (n-t+1) ≃ ↥(b.valᶜ) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, b.prop]
    omega)
private def cliquePoint {n t : ℕ} (ht : 0 < t) (htn : t < n) (b : Vertex n (t-1))
    (i : Fin (n-t+1)) : Vertex n t :=
  ⟨insert (labelComplement ht htn b i).val b.val, by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp (labelComplement ht htn b i).prop),
      b.prop]
    omega⟩
private theorem cliquePoint_inj {n t : ℕ} (ht : 0 < t) (htn : t < n)
    (b : Vertex n (t-1)) : Function.Injective (cliquePoint ht htn b) := by
  intro i j h
  have eq : insert (labelComplement ht htn b i).val b.val =
      insert (labelComplement ht htn b j).val b.val := congrArg Subtype.val h
  have hmem := Finset.mem_insert_self (labelComplement ht htn b i).val b.val
  rw [eq] at hmem
  apply (labelComplement ht htn b).injective
  exact Subtype.ext ((Finset.mem_insert.mp hmem).resolve_right
    (Finset.mem_compl.mp (labelComplement ht htn b i).prop))
private theorem cliquePoint_inter {n t : ℕ} (ht : 0 < t) (htn : t < n)
    (b : Vertex n (t-1)) {i j : Fin (n-t+1)} (hne : i ≠ j) :
    (cliquePoint ht htn b i).val ∩ (cliquePoint ht htn b j).val = b.val := by
  have ne : (labelComplement ht htn b i).val ≠ (labelComplement ht htn b j).val :=
    fun h => hne ((labelComplement ht htn b).injective (Subtype.ext h))
  have miss : (labelComplement ht htn b i).val ∉ insert (labelComplement ht htn b j).val b.val :=
    fun h => (Finset.mem_compl.mp (labelComplement ht htn b i).prop)
      ((Finset.mem_insert.mp h).resolve_left ne)
  dsimp only [cliquePoint]
  rw [Finset.insert_inter_of_notMem miss,
    Finset.inter_insert_of_notMem (Finset.mem_compl.mp (labelComplement ht htn b j).prop),
    Finset.inter_self]
private def coverDart {n t : ℕ} (ht : 0 < t) (htn : t < n)
    (x : Vertex n (t-1) × (⊤ : SimpleGraph (Fin (n-t+1))).Dart) :
    (johnson n t).Dart :=
  ⟨(cliquePoint ht htn x.1 x.2.fst, cliquePoint ht htn x.1 x.2.snd),
    (cliquePoint_inj ht htn x.1).ne x.2.fst_ne_snd, by
      change ((cliquePoint ht htn x.1 x.2.fst).val ∩
        (cliquePoint ht htn x.1 x.2.snd).val).card + 1 = t
      rw [cliquePoint_inter ht htn x.1 x.2.fst_ne_snd, x.1.prop]
      omega⟩
private theorem coverDart_inj {n t : ℕ} (ht : 0 < t) (htn : t < n) :
    Function.Injective (coverDart ht htn) := by
  rintro ⟨b,d⟩ ⟨b',d'⟩ eq
  have h₁ : cliquePoint ht htn b d.fst = cliquePoint ht htn b' d'.fst :=
    congrArg (fun x : (johnson n t).Dart => x.fst) eq
  have h₂ : cliquePoint ht htn b d.snd = cliquePoint ht htn b' d'.snd :=
    congrArg (fun x : (johnson n t).Dart => x.snd) eq
  have hb : b = b' := by
    apply Subtype.ext
    rw [← cliquePoint_inter ht htn b d.fst_ne_snd,
      ← cliquePoint_inter ht htn b' d'.fst_ne_snd, h₁,h₂]
  subst b'
  exact Prod.ext rfl (SimpleGraph.Dart.ext d d' (Prod.ext (cliquePoint_inj ht htn b h₁)
    (cliquePoint_inj ht htn b h₂)))
private theorem cliqueDart_count (m : ℕ) :
    Nat.card (⊤ : SimpleGraph (Fin m)).Dart = m*(m-1) := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
  have deg (i : Fin m) : (⊤ : SimpleGraph (Fin m)).degree i = m-1 := by
    have e : (⊤ : SimpleGraph (Fin m)).neighborFinset i = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree,e, Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  simp only [deg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
theorem clique_cover (n t : ℕ) (ht : 0 < t) (htn : t < n) :
    ∃ e : (Vertex n (t-1) × (⊤ : SimpleGraph (Fin (n-t+1))).Dart) ≃ (johnson n t).Dart,
      (∀ b (d : (⊤ : SimpleGraph (Fin (n-t+1))).Dart), e (b,d.symm) = (e (b,d)).symm) ∧
      (∀ b (d d' : (⊤ : SimpleGraph (Fin (n-t+1))).Dart), d.fst = d'.fst →
        (e (b,d)).fst = (e (b,d')).fst) := by
  have hb : Function.Bijective (coverDart ht htn) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨coverDart_inj ht htn,?_⟩
    rw [Nat.card_prod, johnson_vertex_card, cliqueDart_count, johnson_dart_card]
    have h := Nat.choose_succ_right_eq n (t-1)
    rw [show t-1+1 = t by omega, show n-(t-1) = n-t+1 by omega] at h
    rw [Nat.add_sub_cancel,← mul_assoc,← h,mul_assoc]
  refine ⟨Equiv.ofBijective _ hb, ?_, ?_⟩
  · intro b d
    rfl
  · intro b d d' e
    exact congrArg (cliquePoint ht htn b) e
private theorem euler_value {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : Perm G.Dart} (hr : isRotation G r)
    (n t : ℕ) (ht : 0 < t) (htn : t < n) (hV : Nat.card V = n.choose t)
    (hd : ∀ v, G.degree v = t * (n - t)) :
    ∃ g : ℕ, 2 + Nat.card G.Dart / 2 = 2*g + Nat.card V + faces G r := by
  have hD : Nat.card G.Dart = n.choose t * (t * (n - t)) := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
    simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, hV]
  have hpos : 0 < t * (n - t) := Nat.mul_pos ht (Nat.sub_pos_of_lt htn)
  have hex : ∀ v, ∃ d : G.Dart, d.fst = v := by
    intro v
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 ((hd v).symm ▸ hpos)
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have hpar := faces_parity hr hex
  refine ⟨(2 + Nat.card G.Dart / 2 - Nat.card V - faces G r) / 2, ?_⟩
  by_cases h : 2 ≤ t * (n - t)
  · have hF := three_mul_faces_le hr (fun v => (hd v).symm ▸ h)
    have hcount := johnson_count_bound n t h
    omega
  · have hF : faces G r ≤ Nat.card G.Dart :=
      Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid (r * reverseDart G)))
        Quotient.mk_surjective
    have ht1 : t = 1 := by
      have := Nat.le_mul_of_pos_right t (Nat.sub_pos_of_lt htn)
      omega
    have hn2 : n = 2 := by
      have := Nat.le_mul_of_pos_left (n - t) ht
      omega
    rw [hn2, ht1] at hV hD
    have hv2 : Nat.card V = 2 := hV.trans (by decide)
    have hd2 : Nat.card G.Dart = 2 := hD.trans (by decide)
    omega
theorem complete_best (s : ℕ) (hs : 2 ≤ s) :
    ∃ r : Perm (⊤ : SimpleGraph (Fin s)).Dart, isRotation (⊤ : SimpleGraph (Fin s)) r ∧
      2 + Nat.card (⊤ : SimpleGraph (Fin s)).Dart / 2 =
        2*orientableGenus (⊤ : SimpleGraph (Fin s)) + s + faces (⊤ : SimpleGraph (Fin s)) r := by
  let G : SimpleGraph (Fin s) := ⊤
  have hd : ∀ v, G.degree v = 1 * (s - 1) := by
    intro v
    simpa only [Fintype.card_fin, one_mul] using SimpleGraph.complete_graph_degree v
  obtain ⟨r, hr⟩ := exists_rotation G
  obtain ⟨g, hg⟩ := euler_value hr s 1 (by decide) hs (by simp) hd
  have hD : Nat.card G.Dart ≠ 0 := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
    simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
    exact (Nat.mul_pos (by omega) (by omega)).ne'
  let S := {g : ℕ | ∃ r : Perm G.Dart, isRotation G r ∧
      2 + Nat.card G.Dart / 2 = 2*g + Nat.card (Fin s) + faces G r}
  obtain ⟨p, hp, he⟩ := Nat.sInf_mem (show S.Nonempty from ⟨g, r, hr, hg⟩)
  refine ⟨p, hp, ?_⟩
  rw [Nat.card_fin] at he
  change 2 + Nat.card G.Dart / 2 = 2*orientableGenus G + s + faces G p
  rw [orientableGenus, if_neg hD]
  exact he
theorem johnson_compare (n t : ℕ) (ht : 0 < t) (htn : t < n)
    (r : Perm (johnson n t).Dart) (hr : isRotation (johnson n t) r) :
    2 * genus n t + Nat.card (Vertex n t) + faces (johnson n t) r ≤
      2 + Nat.card (johnson n t).Dart / 2 := by
  obtain ⟨g, hg⟩ := euler_value hr n t ht htn (johnson_vertex_card n t) (johnson_degree n t)
  have hgen : genus n t ≤ g := by
    unfold genus orientableGenus
    split
    · exact Nat.zero_le _
    · exact Nat.sInf_le ⟨r, hr, hg⟩
  omega
private theorem compl_sameCycle {X Y : Type} (e : X ≃ Y) (r : Perm X) (x y : X) :
    (e.permCongrHom r).SameCycle (e x) (e y) ↔ r.SameCycle x y := by
  unfold SameCycle
  apply exists_congr
  intro i
  rw [← map_zpow]
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.apply_eq_iff_eq]
private theorem compl_cycles {X Y : Type} (e : X ≃ Y) (r : Perm X) :
    Nat.card (Quotient (SameCycle.setoid r)) =
      Nat.card (Quotient (SameCycle.setoid (e.permCongrHom r))) := by
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift
    (fun x : X => Quotient.mk (SameCycle.setoid (e.permCongrHom r)) (e x))
    (fun x y h => Quotient.sound ((compl_sameCycle e r x y).mpr h))) ⟨?_, ?_⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' (fun x y h => ?_)
    exact Quotient.sound ((compl_sameCycle e r x y).mp (Quotient.exact h))
  · intro q
    refine Quotient.inductionOn q (fun y => ?_)
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨Quotient.mk _ x, rfl⟩
private def compl_darts {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : V ≃ W) (h : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) : G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), (h _ _).mp d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), (h _ _).mpr (by simp)⟩
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext (e.symm_apply_apply d.fst)
    (e.symm_apply_apply d.snd))
  right_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext (e.apply_symm_apply d.fst)
    (e.apply_symm_apply d.snd))
private theorem compl_genus_iso {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : V ≃ W) (h : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) :
    orientableGenus G = orientableGenus H := by
  let D := compl_darts G H e h
  have rev : D.permCongrHom (reverseDart G) = reverseDart H := by
    ext d : 1
    obtain ⟨x, rfl⟩ := D.surjective d
    rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  have hr (r : Perm G.Dart) : isRotation H (D.permCongrHom r) ↔ isRotation G r := by
    unfold isRotation
    rw [D.surjective.forall]
    apply forall_congr'
    intro x
    rw [D.surjective.forall]
    apply forall_congr'
    intro y
    rw [compl_sameCycle]
    change (r.SameCycle x y ↔ e x.fst = e y.fst) ↔ _
    rw [e.apply_eq_iff_eq]
  have hf (r : Perm G.Dart) : faces G r = faces H (D.permCongrHom r) := by
    unfold faces
    rw [compl_cycles D (r * reverseDart G), map_mul, rev]
  unfold orientableGenus
  rw [Nat.card_congr D, Nat.card_congr e]
  congr 2
  ext g
  simp only [Set.mem_ofPred_eq]
  rw [D.permCongrHom.surjective.exists]
  simp only [hr, hf]
private def compl_vertices (n k : ℕ) (hk : k ≤ n) : Vertex n k ≃ Vertex n (n-k) where
  toFun S := ⟨S.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.property]⟩
  invFun S := ⟨S.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.property]; omega⟩
  left_inv S := Subtype.ext (compl_compl S.val)
  right_inv S := Subtype.ext (compl_compl S.val)
theorem genus_compl (n k : ℕ) (hk : k ≤ n) : genus n k = genus n (n-k) := by
  apply compl_genus_iso (johnson n k) (johnson n (n-k)) (compl_vertices n k hk)
  intro S T
  change (S ≠ T ∧ (S.val ∩ T.val).card + 1 = k) ↔
    (compl_vertices n k hk S ≠ compl_vertices n k hk T ∧
      (S.valᶜ ∩ T.valᶜ).card + 1 = n-k)
  rw [(compl_vertices n k hk).injective.ne_iff, ← Finset.compl_union,
    Finset.card_compl, Fintype.card_fin]
  have hu := Finset.card_union_add_card_inter S.val T.val
  have hle := Finset.card_le_univ (S.val ∪ T.val)
  rw [Fintype.card_fin] at hle
  rw [S.property, T.property] at hu
  exact and_congr_right (fun _ => by omega)
private def copies {B X Y : Type} (e : (B × X) ≃ Y) (σ : Perm X) : Perm Y :=
  e.symm.trans ((Equiv.prodCongr (Equiv.refl B) σ).trans e)
private theorem copies_apply {B X Y : Type} (e : (B × X) ≃ Y) (σ : Perm X) (b : B) (x : X) :
    copies e σ (e (b,x)) = e (b,σ x) := by
  simp [copies]
private theorem copies_pow {B X Y : Type} (e : (B × X) ≃ Y) (σ : Perm X) (b : B) (x : X)
    (k : ℕ) : (copies e σ ^ k) (e (b,x)) = e (b,(σ^k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,copies_apply,pow_succ',Equiv.Perm.mul_apply]
private theorem copies_card {B X Y : Type} [Finite B] [Finite X] [Finite Y]
    (e : (B × X) ≃ Y) (σ : Perm X) :
    Nat.card (Quotient (SameCycle.setoid (copies e σ))) =
      Nat.card B * Nat.card (Quotient (SameCycle.setoid σ)) := by
  let f : Y → B × Quotient (SameCycle.setoid σ) :=
    fun y => ((e.symm y).1,Quotient.mk _ (e.symm y).2)
  have he (b : B) (x : X) : f (e (b,x)) = (b,Quotient.mk _ x) := by simp [f]
  have hi (y : Y) : f (copies e σ y) = f y := by
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective y
    rw [copies_apply,he,he]
    exact Prod.ext rfl (Quotient.sound (SameCycle.symm (SameCycle.apply_right (SameCycle.refl σ x))))
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift f (fun _ _ h => sameCycle_invariant _ f hi h)) ⟨?_,?_⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' (fun y z h => ?_)
    change f y = f z at h
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective y
    obtain ⟨⟨c,w⟩,rfl⟩ := e.surjective z
    rw [he,he,Prod.mk.injEq] at h
    obtain ⟨rfl,hx⟩ := h
    have hc : σ.SameCycle x w := Quotient.exact hx
    obtain ⟨k,rfl⟩ := hc.exists_nat_pow_eq
    apply Quotient.sound
    exact ⟨(k:ℤ), by rw [zpow_natCast, copies_pow]⟩
  · rintro ⟨b,q⟩
    refine Quotient.inductionOn q (fun x => ?_)
    exact ⟨Quotient.mk _ (e (b,x)),he b x⟩
theorem glue_bound (n t : ℕ) (ht : 0 < t) (htn : t < n) :
    genus n t + n.choose (t-1) ≤
      n.choose (t-1) * orientableGenus (⊤ : SimpleGraph (Fin (n-t+1))) + (t-1)*n.choose t + 1 := by
  let s := n-t+1
  let B := Vertex n (t-1)
  let K : SimpleGraph (Fin s) := ⊤
  let J := johnson n t
  have hs : 2 ≤ s := by unfold s; omega
  obtain ⟨e,he,hf⟩ := clique_cover n t ht htn
  obtain ⟨σ,hσ,hE⟩ := complete_best s hs
  let r := copies e σ
  have hfst : ∀ d : J.Dart, (r d).fst = d.fst := by
    intro d
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective d
    rw [show r = copies e σ from rfl, copies_apply]
    exact hf b _ _ (rot_fst hσ x)
  have hfac : r * reverseDart J = copies e (σ * reverseDart K) := by
    apply Equiv.ext
    intro d
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective d
    rw [phi_apply, ← he, copies_apply, copies_apply, phi_apply]
  have hF : faces J r = Nat.card B * faces K σ := by
    unfold faces
    rw [hfac, copies_card]
  have hexK : ∀ v, ∃ d : K.Dart, d.fst = v := by
    intro v
    have hd : K.degree v = s-1 := by
      simpa only [Fintype.card_fin] using SimpleGraph.complete_graph_degree v
    obtain ⟨w, hw⟩ := (K.degree_pos_iff_exists_adj v).1 (by omega)
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have hexJ : ∀ v, ∃ d : J.Dart, d.fst = v := by
    intro v
    obtain ⟨w, hw⟩ := (J.degree_pos_iff_exists_adj v).1 (by
      change 0 < (johnson n t).degree v
      rw [johnson_degree]
      exact Nat.mul_pos ht (Nat.sub_pos_of_lt htn))
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have hR : Nat.card (Quotient (SameCycle.setoid r)) = Nat.card B * s := by
    rw [show r = copies e σ from rfl, copies_card, card_quot_rotation hσ hexK, Nat.card_fin]
  obtain ⟨ρ,hρ,hh⟩ := splice J hexJ r hfst
  rw [hF, hR] at hh
  have hJ := johnson_compare n t ht htn ρ hρ
  have hD : Nat.card J.Dart = Nat.card B * Nat.card K.Dart := by
    rw [← Nat.card_prod]
    exact Nat.card_congr e.symm
  have hhalf : Nat.card J.Dart / 2 = Nat.card B * (Nat.card K.Dart / 2) := by
    have hd : Nat.card K.Dart / 2 * 2 = Nat.card K.Dart := by
      rw [Nat.card_eq_fintype_card, K.dart_card_eq_twice_card_edges]
      omega
    rw [hD, ← Nat.mul_div_assoc _ (show 2 ∣ Nat.card K.Dart from ⟨_, by rw [mul_comm]; exact hd.symm⟩)]
  have heq := congrArg (fun z : ℕ => Nat.card B * z) hE
  have hi : Nat.card B * s = (t-1) * Nat.card (Vertex n t) + Nat.card (Vertex n t) := by
    have h := Nat.choose_succ_right_eq n (t-1)
    rw [show t-1+1 = t by omega, show n-(t-1) = n-t+1 by omega] at h
    unfold B s
    rw [johnson_vertex_card, johnson_vertex_card, ← h, ← Nat.succ_mul, show (t-1).succ = t by omega, mul_comm]
  change 2 * genus n t + Nat.card (Vertex n t) + faces J ρ ≤ 2 + Nat.card J.Dart / 2 at hJ
  rw [hhalf] at hJ
  rw [← johnson_vertex_card, ← johnson_vertex_card]
  change genus n t + Nat.card B ≤ Nat.card B * orientableGenus K + (t-1) * Nat.card (Vertex n t) + 1
  change Nat.card B * (2 + Nat.card K.Dart / 2) =
    Nat.card B * (2 * orientableGenus K + s + faces K σ) at heq
  linarith only [hh, hJ, heq, hi]
theorem glue (n k : ℕ) (hk : k ≤ n) :
    let t := min k (n-k)
    0 < t → genus n k + n.choose (t-1) ≤
      n.choose (t-1) * orientableGenus (⊤ : SimpleGraph (Fin (n-t+1))) + (t-1)*n.choose t + 1 := by
  intro t ht
  have he : genus n k = genus n t := by
    rcases le_total k (n-k) with h|h
    · simp [t, Nat.min_eq_left h]
    · simpa only [t, Nat.min_eq_right h] using genus_compl n k hk
  rw [he]
  exact glue_bound n t ht (by unfold t at *; omega)
end JohnsonGlue
end
theorem JH.solH3 : OMA.R_mo_106746_R1.H3 := JohnsonGlue.glue

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a5388390b6128fc2fcf80a68c4ffb071a74a430c/proofs/mo-106746.R1.H1.lean (via LTS Wiki)
namespace JohnsonFiveTwo
open OMA.S_mo_106746
open Finset Equiv Equiv.Perm
private abbrev G := johnson 5 2
private abbrev D := Fin 10 × Fin 6
private instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a.val ∩ b.val).card + 1 = 2))
private def vertexSet : Fin 10 → Finset (Fin 5) := ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]
private theorem vertexSet_card : ∀ u, (vertexSet u).card = 2 := by decide
private def vertex (u : Fin 10) : Vertex 5 2 := ⟨vertexSet u, vertexSet_card u⟩
private def neighbor : Fin 10 → Fin 6 → Fin 10 := ![![1, 2, 3, 4, 5, 6], ![0, 2, 3, 4, 7, 8], ![0, 1, 3, 5, 7, 9], ![0, 1, 2, 6, 8, 9], ![0, 5, 6, 1, 7, 8], ![0, 4, 6, 2, 7, 9], ![0, 4, 5, 3, 8, 9], ![1, 4, 8, 2, 5, 9], ![1, 4, 7, 3, 6, 9], ![2, 5, 7, 3, 6, 8]]
private def reverseIndex : Fin 10 → Fin 6 → Fin 6 := ![![0, 0, 0, 0, 0, 0], ![0, 1, 1, 3, 0, 0], ![1, 1, 2, 3, 3, 0], ![2, 2, 2, 3, 3, 3], ![3, 1, 1, 3, 1, 1], ![4, 1, 2, 3, 4, 1], ![5, 2, 2, 3, 4, 4], ![4, 4, 2, 4, 4, 2], ![5, 5, 2, 4, 4, 5], ![5, 5, 5, 5, 5, 5]]
private def sampleIndex : Fin 10 → Fin 6 → Fin 6 := ![![2, 0, 5, 4, 1, 3], ![1, 5, 0, 4, 2, 3], ![3, 0, 4, 2, 5, 1], ![1, 2, 4, 0, 5, 3], ![2, 0, 4, 5, 3, 1], ![1, 2, 5, 0, 3, 4], ![3, 0, 4, 5, 1, 2], ![1, 2, 4, 0, 5, 3], ![5, 0, 4, 2, 1, 3], ![2, 4, 1, 5, 3, 0]]
private def samplePrev : Fin 10 → Fin 6 → Fin 6 := ![![1, 4, 0, 5, 3, 2], ![2, 0, 4, 5, 3, 1], ![1, 5, 3, 0, 2, 4], ![3, 0, 1, 5, 2, 4], ![1, 5, 0, 4, 2, 3], ![3, 0, 1, 4, 5, 2], ![1, 4, 5, 0, 2, 3], ![3, 0, 1, 5, 2, 4], ![1, 4, 3, 5, 2, 0], ![5, 2, 0, 4, 1, 3]]
private def sampleLabel : Fin 10 → Fin 6 → Fin 18 := ![![0, 1, 2, 3, 4, 5], ![2, 0, 6, 7, 8, 9], ![0, 9, 10, 1, 6, 11], ![5, 2, 6, 12, 10, 13], ![4, 14, 3, 8, 15, 7], ![1, 4, 14, 10, 16, 17], ![3, 15, 17, 5, 14, 12], ![6, 8, 15, 11, 10, 16], ![7, 14, 10, 13, 15, 9], ![9, 16, 11, 12, 17, 13]]
private def sampleRep : Fin 18 → D := ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 5), (3, 3), (3, 5), (4, 1), (4, 4), (5, 4), (5, 5)]
private theorem adj_neighbor : ∀ d : D, G.Adj (vertex d.1) (vertex (neighbor d.1 d.2)) := by decide
private def dart (d : D) : G.Dart := ⟨(vertex d.1, vertex (neighbor d.1 d.2)), adj_neighbor d⟩
set_option maxHeartbeats 1600000 in
private theorem vertex_injective : ∀ u v : Fin 10, vertex u = vertex v → u = v := by decide
set_option maxHeartbeats 1600000 in
private theorem neighbor_injective : ∀ (u : Fin 10) (i j : Fin 6),
    neighbor u i = neighbor u j → i = j := by decide
private theorem dart_injective : Function.Injective dart := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  have hu : u = v := vertex_injective _ _ (congrArg (fun d : G.Dart => d.fst) h)
  subst v
  exact Prod.ext rfl (neighbor_injective _ _ _ (vertex_injective _ _ (congrArg (fun d : G.Dart => d.snd) h)))
private theorem vertex_surjective : ∀ a : Vertex 5 2, ∃ u : Fin 10, vertex u = a := by decide
private theorem neighbor_surjective : ∀ u v : Fin 10, G.Adj (vertex u) (vertex v) →
    ∃ i : Fin 6, neighbor u i = v := by decide
private theorem dart_surjective : Function.Surjective dart := by
  intro d
  obtain ⟨u, hu⟩ := vertex_surjective d.fst
  obtain ⟨v, hv⟩ := vertex_surjective d.snd
  have ha := d.adj
  rw [← hu, ← hv] at ha
  obtain ⟨i, hi⟩ := neighbor_surjective u v ha
  refine ⟨(u,i), SimpleGraph.Dart.ext _ _ ?_⟩
  exact Prod.ext hu (by simpa only [dart, hi] using hv)
private noncomputable def dartEquiv : D ≃ G.Dart :=
  Equiv.ofBijective dart ⟨dart_injective, dart_surjective⟩
private theorem cardV : Nat.card (Vertex 5 2) = 10 := by
  rw [← Nat.card_congr (Equiv.ofBijective vertex ⟨vertex_injective, vertex_surjective⟩), Nat.card_fin]
private theorem cardD : Nat.card G.Dart = 60 := by
  rw [← Nat.card_congr dartEquiv, Nat.card_prod, Nat.card_fin, Nat.card_fin]
private def reflect (d : D) : D := (neighbor d.1 d.2, reverseIndex d.1 d.2)
private theorem reflect_invol : ∀ d : D, reflect (reflect d) = d := by decide +kernel
private def flip : Equiv.Perm D := Function.Involutive.toPerm reflect reflect_invol
private theorem dart_flip (d : D) : dart (flip d) = (dart d).symm := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (congrArg (fun x : D => vertex x.1) (reflect_invol d))
private def rotate (x : D) : D := (x.1, sampleIndex x.1 x.2)
private def unrotate (x : D) : D := (x.1, samplePrev x.1 x.2)
private theorem rotate_left : ∀ x : D, unrotate (rotate x) = x := by decide +kernel
private theorem rotate_right : ∀ x : D, rotate (unrotate x) = x := by decide +kernel
private def sample : Equiv.Perm D := ⟨rotate, unrotate, rotate_left, rotate_right⟩
private def label (x : D) : Fin 18 := sampleLabel x.1 x.2
private theorem label_face : ∀ x : D, label ((sample * flip) x) = label x := by decide +kernel
private theorem label_rep : ∀ j : Fin 18, label (sampleRep j) = j := by decide
set_option maxHeartbeats 1600000 in
private theorem to_rep : ∀ x : D, ∃ n : Fin 5, ((sample * flip) ^ n.val) x = sampleRep (label x) := by
  decide
private theorem sample_star : ∀ x : D, ∃ n : Fin 6, (sample ^ n.val) (x.1, 0) = x := by decide
private theorem sample_fst : ∀ x : D, (sample x).1 = x.1 := fun _ => rfl
private theorem sameCycle_congr {α β : Type} (e : α ≃ β) (p : Equiv.Perm α) (x y : α) :
    p.SameCycle x y ↔ (e.permCongr p).SameCycle (e x) (e y) := by
  change (∃ i : ℤ, (p ^ i) x = y) ↔ _
  have he (i : ℤ) : (e.permCongr p ^ i) (e x) = e ((p ^ i) x) := by
    change (e.permCongrHom p ^ i) (e x) = _
    rw [← map_zpow]
    simp [Equiv.permCongrHom, Equiv.permCongr_apply]
  change _ ↔ ∃ i : ℤ, (e.permCongr p ^ i) (e x) = e y
  simp only [he, e.injective.eq_iff]
private theorem star_agrees (x y : D) : (dartEquiv x).fst = (dartEquiv y).fst ↔ x.1 = y.1 :=
  ⟨vertex_injective _ _, congrArg vertex⟩
private theorem reverse_conj : dartEquiv.permCongr flip = reverseDart G := by
  apply Equiv.ext
  intro d
  obtain ⟨x, rfl⟩ := dartEquiv.surjective d
  rw [Equiv.permCongr_apply, dartEquiv.symm_apply_apply]
  exact dart_flip x
private abbrev Orbit {α : Type} (p : Equiv.Perm α) := Quotient (SameCycle.setoid p)
private def orbit {α : Type} (p : Equiv.Perm α) (x : α) : Orbit p := Quotient.mk _ x
private theorem orbit_eq {α : Type} (p : Equiv.Perm α) {x y : α} :
    orbit p x = orbit p y ↔ p.SameCycle x y := Quotient.eq
private theorem orbit_step {α : Type} (p : Equiv.Perm α) (x : α) : orbit p (p x) = orbit p x :=
  (orbit_eq p).mpr ((SameCycle.refl p _).apply_left)
private theorem sample_rotation : isRotation G (dartEquiv.permCongr sample) := by
  intro d e
  obtain ⟨x,rfl⟩ := dartEquiv.surjective d
  obtain ⟨y,rfl⟩ := dartEquiv.surjective e
  rw [← sameCycle_congr, star_agrees]
  constructor
  · intro h
    obtain ⟨n, -, -, hn⟩ := h.exists_pow_eq sample
    have hl (k : ℕ) : ((sample ^ k) x).1 = x.1 := by
      induction k with
      | zero => rfl
      | succ k ih => simpa [pow_succ', mul_apply, sample_fst] using ih
    rw [← hn, hl]
  · intro h
    obtain ⟨i, hi⟩ := sample_star x
    obtain ⟨j, hj⟩ := sample_star y
    rw [← h] at hj
    exact (show sample.SameCycle (x.1, 0) x from ⟨(i.val : ℤ), by simpa using hi⟩).symm.trans
      ⟨(j.val : ℤ), by simpa using hj⟩
private theorem sample_class : ∀ x y : D, (sample * flip).SameCycle x y ↔ label x = label y := by
  intro x y
  let p := sample * flip
  constructor
  · intro h
    obtain ⟨n, -, -, hn⟩ := h.exists_pow_eq p
    have hh (k : ℕ) : label ((p ^ k) x) = label x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', mul_apply, label_face, ih]
    exact (hh n).symm.trans (congrArg label hn)
  · intro h
    obtain ⟨i, hi⟩ := to_rep x
    obtain ⟨j, hj⟩ := to_rep y
    rw [← h] at hj
    exact (show p.SameCycle x (sampleRep (label x)) from ⟨(i.val : ℤ), by simpa using hi⟩).trans
      (show p.SameCycle y (sampleRep (label x)) from ⟨(j.val : ℤ), by simpa using hj⟩).symm
private theorem sample_faces : faces G (dartEquiv.permCongr sample) = 18 := by
  let p := sample * flip
  have hconj : dartEquiv.permCongr p = dartEquiv.permCongr sample * reverseDart G := by
    rw [← reverse_conj]
    exact map_mul dartEquiv.permCongrHom sample flip
  let f : Orbit p → Fin 18 := Quotient.lift label (fun x y h => (sample_class x y).mp h)
  have hb : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro x y h
      exact (orbit_eq p).mpr ((sample_class x y).mpr h)
    · intro j
      exact ⟨orbit p (sampleRep j), label_rep j⟩
  let e : Orbit p ≃ Orbit (dartEquiv.permCongr p) := Quotient.congr dartEquiv (sameCycle_congr dartEquiv p)
  unfold faces
  rw [← hconj, ← Nat.card_congr e, Nat.card_congr (Equiv.ofBijective f hb), Nat.card_fin]
open Classical in
private noncomputable def fiber {α : Type} (p : Equiv.Perm α) (s : Finset α) (q : Orbit p) : Finset α :=
  s.filter (fun x => orbit p x = q)
private theorem mem_fiber {α : Type} {p : Equiv.Perm α} {s : Finset α} {q : Orbit p} {x : α} :
    x ∈ fiber p s q ↔ x ∈ s ∧ orbit p x = q := by
  simp [fiber]
private theorem orbit_pow {α : Type} (p : Equiv.Perm α) (a : α) (n : ℕ) : orbit p ((p ^ n) a) = orbit p a :=
  (orbit_eq p).mpr ((SameCycle.refl p _).pow_left)
private theorem orbit_surj {α : Type} (p : Equiv.Perm α) : Function.Surjective (orbit p) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x, rfl⟩
private theorem univ_sum_fiber {α : Type} [Fintype α] (p : Equiv.Perm α) [Fintype (Orbit p)] :
    (∑ q : Orbit p, (fiber p univ q).card) = Fintype.card α := by
  classical
  simpa only [fiber, card_univ] using
    (card_eq_sum_card_fiberwise (f := orbit p) (s := (univ : Finset α))
      (t := (univ : Finset (Orbit p))) (fun _ _ => mem_univ _)).symm
private theorem fiber_three {α : Type} (p : Equiv.Perm α) (s : Finset α)
    (hs : ∀ x ∈ s, p x ∈ s) (h1 : ∀ x, p x ≠ x) (h2 : ∀ x, p (p x) ≠ x)
    {x : α} (hx : x ∈ s) : 3 ≤ (fiber p s (orbit p x)).card := by
  classical
  have h21 : p (p x) ≠ p x := fun h => h1 x (p.injective h)
  have sub : ({p (p x), p x, x} : Finset α) ⊆ fiber p s (orbit p x) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact mem_fiber.mpr ⟨hs _ (hs _ hx), (orbit_step p _).trans (orbit_step p _)⟩
    · exact mem_fiber.mpr ⟨hs _ hx, orbit_step p _⟩
    · exact mem_fiber.mpr ⟨hx, rfl⟩
  have h := card_le_card sub
  simpa [h21, h2 x, h1 x, card_insert_of_notMem] using h
private theorem third_of_fiber_three {α : Type} [Fintype α] (p : Equiv.Perm α)
    (h1 : ∀ x, p x ≠ x) (h2 : ∀ x, p (p x) ≠ x) {x : α}
    (hc : (fiber p univ (orbit p x)).card = 3) : p (p (p x)) = x := by
  classical
  by_contra ht
  have h32 : p (p (p x)) ≠ p (p x) := fun h => h1 x (p.injective (p.injective h))
  have h31 : p (p (p x)) ≠ p x := fun h => h2 x (p.injective h)
  have h21 : p (p x) ≠ p x := fun h => h1 x (p.injective h)
  have sub : ({p (p (p x)), p (p x), p x, x} : Finset α) ⊆ fiber p univ (orbit p x) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact mem_fiber.mpr ⟨mem_univ _, (orbit_step p _).trans ((orbit_step p _).trans (orbit_step p _))⟩
    · exact mem_fiber.mpr ⟨mem_univ _, (orbit_step p _).trans (orbit_step p _)⟩
    · exact mem_fiber.mpr ⟨mem_univ _, orbit_step p _⟩
    · exact mem_fiber.mpr ⟨mem_univ _, rfl⟩
  have h := card_le_card sub
  simp [h32, h31, ht, h21, h2 x, h1 x, hc, card_insert_of_notMem] at h
private theorem fiber_of_period_three {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)
    (s : Finset α) (hs : ∀ x ∈ s, p x ∈ s)
    (h1 : ∀ x, p x ≠ x) (h2 : ∀ x, p (p x) ≠ x)
    (h3 : ∀ x, p (p (p x)) = x) {x : α} (hx : x ∈ s) :
    (fiber p s (orbit p x)).card = 3 := by
  classical
  have upper : fiber p s (orbit p x) ⊆ {p (p x), p x, x} := by
    intro y hy
    have hor := (orbit_eq p).mp (mem_fiber.mp hy).2
    obtain ⟨n, -, -, hn⟩ := hor.symm.exists_pow_eq p
    have hp : p ^ 3 = 1 := by
      ext a
      simpa [pow_succ', mul_apply] using h3 a
    have hh : (p ^ n) x = (p ^ (n % 3)) x := by
      conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hp, one_pow, mul_one]
    rw [hh] at hn
    have hm : n % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases h : n % 3 <;> simp_all [pow_succ', mul_apply]
  have hu := card_le_card upper
  have h21 : p (p x) ≠ p x := fun h => h1 x (p.injective h)
  have hu' : (fiber p s (orbit p x)).card ≤ 3 := by simpa [h21, h2 x, h1 x, card_insert_of_notMem] using hu
  exact le_antisymm hu' (fiber_three p s hs h1 h2 hx)
private def block (i : Fin 6) : ℕ := i.val / 3
private def crossing (x y : D) : Prop := block x.2 ≠ block y.2
set_option maxHeartbeats 3000000 in
private theorem link_condition : ∀ (u : Fin 10) (i j k : Fin 6),
    neighbor (neighbor u i) k = neighbor u j →
    block i = block j ∨ i.val % 3 = j.val % 3 := by decide
set_option maxHeartbeats 3000000 in
private theorem triangle_corner : ∀ (x : D) (j k : Fin 6),
    let y : D := (neighbor x.1 x.2, j)
    let z : D := (neighbor y.1 y.2, k)
    neighbor z.1 z.2 = x.1 → (crossing (flip x) y ↔ crossing (flip y) z) := by
  simp only [crossing]
  decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem local_count : ∀ r : Equiv.Perm (Fin 6),
    (∀ i : Fin 6, r.SameCycle 0 i) →
    (∀ i : Fin 6, block i = block (r i) ∨ i.val % 3 = (r i).val % 3) →
    ((univ : Finset (Fin 6)).filter (fun i => block i ≠ block (r i))).card = 2 := by decide
private def arcEnd (d : D) : Fin 10 := neighbor d.1 d.2
private theorem flip_start (d : D) : (flip d).1 = arcEnd d := rfl
private theorem flip_end (d : D) : arcEnd (flip d) = d.1 :=
  congrArg Prod.fst (reflect_invol d)
private theorem flip_flip (d : D) : flip (flip d) = d := reflect_invol d
private theorem rot_preserves (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (x : D) : (r x).1 = x.1 :=
  (hr _ _).mp (by simpa only [sameCycle_apply_left] using (SameCycle.refl r x))
private theorem rot_ne (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (x : D) : r x ≠ x := by
  intro h
  have hz : r.SameCycle x (x.1, x.2 + 1) := (hr _ _).mpr rfl
  have he : x = (x.1, x.2 + 1) := hz.eq_of_left h
  have bad : ∀ i : Fin 6, i ≠ i + 1 := by decide
  exact bad x.2 (congrArg Prod.snd he)
private def localRot (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (u : Fin 10) : Equiv.Perm (Fin 6) where
  toFun i := (r (u,i)).2
  invFun j := (r.symm (u,j)).2
  left_inv i := by
    change (r.symm (u, (r (u,i)).2)).2 = i
    rw [show (u, (r (u,i)).2) = r (u,i) from Prod.ext (rot_preserves r hr (u,i)).symm rfl,
      r.symm_apply_apply]
  right_inv j := by
    change (r (u, (r.symm (u,j)).2)).2 = j
    have h := rot_preserves r hr (r.symm (u,j))
    rw [r.apply_symm_apply] at h
    rw [show (u, (r.symm (u,j)).2) = r.symm (u,j) from Prod.ext h rfl, r.apply_symm_apply]
private theorem local_cycle (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (u : Fin 10) (i : Fin 6) :
    (localRot r hr u).SameCycle 0 i := by
  obtain ⟨n, -, -, hn⟩ := ((hr (u,0) (u,i)).mpr rfl).exists_pow_eq r
  let p := localRot r hr u
  have bridge (k : ℕ) : (u, (p ^ k) 0) = (r ^ k) (u,0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply, mul_apply, ← ih]
      exact Prod.ext (rot_preserves r hr (u, (p ^ k) 0)).symm rfl
  exact ⟨(n : ℤ), by simpa using congrArg Prod.snd ((bridge n).trans hn)⟩
private theorem ends_ne : ∀ d : D, arcEnd d ≠ d.1 := by decide
private theorem face_start (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (d : D) : ((r * flip) d).1 = arcEnd d :=
  rot_preserves r hr (flip d)
private theorem no_monogon (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (d : D) : (r * flip) d ≠ d := by
  intro h
  exact ends_ne d ((face_start r hr d).symm.trans (congrArg Prod.fst h))
private theorem no_digon (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (d : D) :
    (r * flip) ((r * flip) d) ≠ d := by
  intro h
  let e := (r * flip) d
  have he : e.1 = (flip d).1 := face_start r hr d
  have he' : arcEnd e = arcEnd (flip d) := by
    rw [← face_start r hr e, h, flip_end]
  have heq : e = flip d := by
    apply dart_injective
    apply SimpleGraph.Dart.ext
    exact Prod.ext (congrArg vertex he) (congrArg vertex he')
  exact rot_ne r hr (flip d) heq
private theorem triangle_allowed (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1)
    (ht : ∀ x, (r * flip) ((r * flip) ((r * flip) x)) = x)
    (u : Fin 10) (i : Fin 6) :
    block i = block (localRot r hr u i) ∨ i.val % 3 = (localRot r hr u i).val % 3 := by
  let p := r * flip
  let d : D := (u,i)
  let e := p (flip d)
  let g := p e
  have he : e = r d := by simp [e, p, mul_apply, flip_flip]
  have he₁ : e.1 = u := by rw [he, rot_preserves r hr]
  have hg₁ : g.1 = arcEnd e := face_start r hr e
  have hg₂ : arcEnd g = (flip d).1 := (face_start r hr g).symm.trans (congrArg Prod.fst (ht (flip d)))
  have hag : neighbor (arcEnd e) g.2 = neighbor u i := by
    rw [← hg₁]
    exact hg₂
  have hae : arcEnd e = neighbor u (localRot r hr u i) := by
    change neighbor e.1 e.2 = _
    rw [he₁, he]
    rfl
  have h := link_condition u (localRot r hr u i) i g.2 (hae ▸ hag)
  exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
open Classical in
private noncomputable def crossingSet (r : Equiv.Perm D) : Finset D :=
  univ.filter (fun x => crossing x (r x))
open Classical in
private theorem crossing_count (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1)
    (ht : ∀ x, (r * flip) ((r * flip) ((r * flip) x)) = x) :
    (crossingSet r).card = 20 := by
  have h := card_eq_sum_card_fiberwise (s := crossingSet r) (t := (univ : Finset (Fin 10)))
     (f := Prod.fst) (fun _ _ => mem_univ _)
  have hh (u : Fin 10) : ((crossingSet r).filter (fun x => x.1 = u)).card = 2 := by
    rw [← local_count (localRot r hr u) (local_cycle r hr u) (triangle_allowed r hr ht u)]
    apply card_bij (fun d _ => d.2)
    · intro d hd
      obtain ⟨hc, h⟩ := mem_filter.mp hd
      have hc' := (mem_filter.mp hc).2
      obtain ⟨v,i⟩ := d
      change v = u at h
      subst v
      exact mem_filter.mpr ⟨mem_univ _, hc'⟩
    · intro a ha b hb hab
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    · intro i hi
      refine ⟨(u,i), ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
  rw [h, sum_congr rfl (fun u _ => hh u)]
  simp
open Classical in
private noncomputable def special (r : Equiv.Perm D) : Finset D :=
  univ.filter (fun x => crossing (flip x) ((r * flip) x))
private theorem special_count (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1)
    (ht : ∀ x, (r * flip) ((r * flip) ((r * flip) x)) = x) :
    (special r).card = 20 := by
  classical
  rw [← crossing_count r hr ht]
  apply card_bij (fun d _ => flip d)
  · intro d hd
    simpa [special, crossingSet, mul_apply] using hd
  · intro a ha b hb hab
    exact flip.injective hab
  · intro d hd
    refine ⟨flip d, ?_, flip_flip _⟩
    simpa [special, crossingSet, mul_apply, flip_flip] using hd
private theorem special_closed (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1)
    (ht : ∀ x, (r * flip) ((r * flip) ((r * flip) x)) = x) :
    ∀ x ∈ special r, (r * flip) x ∈ special r := by
  let p := r * flip
  intro x hx
  simp only [special, mem_filter, mem_univ, true_and] at hx ⊢
  have hy : (p x).1 = arcEnd x := face_start r hr x
  have hz : (p (p x)).1 = arcEnd (p x) := face_start r hr (p x)
  have hh : arcEnd (p (p x)) = x.1 :=
    (face_start r hr (p (p x))).symm.trans (congrArg Prod.fst (ht x))
  have h := triangle_corner x (p x).2 (p (p x)).2
  rw [show (neighbor x.1 x.2, (p x).2) = p x from Prod.ext hy.symm rfl] at h
  change arcEnd (arcEnd (p x), (p (p x)).2) = x.1 →
    (crossing (flip x) (p x) ↔ crossing (flip (p x)) (arcEnd (p x), (p (p x)).2)) at h
  rw [show (arcEnd (p x), (p (p x)).2) = p (p x) from Prod.ext hz.symm rfl] at h
  exact (h hh).mp hx
private theorem not_all_triangular (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) : Nat.card (Orbit (r * flip)) < 20 := by
  classical
  let p := r * flip
  let _ : Fintype (Orbit p) := Fintype.ofFinite _
  have hsum : (∑ q : Orbit p, (fiber p univ q).card) = 60 := by
    rw [univ_sum_fiber]
    decide
  have h1 : ∀ x : D, p x ≠ x := no_monogon r hr
  have h2 : ∀ x : D, p (p x) ≠ x := no_digon r hr
  have hmin (q : Orbit p) : 3 ≤ (fiber p univ q).card := by
    obtain ⟨x, rfl⟩ := orbit_surj p q
    exact fiber_three p univ (fun _ _ => mem_univ _) h1 h2 (mem_univ x)
  have hc : (∑ _q : Orbit p, 3) = 3 * Fintype.card (Orbit p) := by simp [Nat.mul_comm]
  have hle : (∑ _q : Orbit p, 3) ≤ ∑ q : Orbit p, (fiber p univ q).card :=
    sum_le_sum (fun q _ => hmin q)
  rw [hc, hsum] at hle
  change Nat.card (Orbit p) < 20
  rw [Nat.card_eq_fintype_card]
  by_contra! hlarge
  have h20 : Fintype.card (Orbit p) = 20 := by omega
  have heq : (∑ _q : Orbit p, 3) = ∑ q : Orbit p, (fiber p univ q).card := by
    rw [hc, h20, hsum]
  have hfib (q : Orbit p) : (fiber p univ q).card = 3 :=
    ((sum_eq_sum_iff_of_le (fun q _ => hmin q)).mp heq q (mem_univ q)).symm
  have ht (x : D) : p (p (p x)) = x := third_of_fiber_three p h1 h2 (hfib (orbit p x))
  let s := special r
  have hs : s.card = 20 := special_count r hr ht
  have hf (q : Orbit p) (hq : q ∈ s.image (orbit p)) : (fiber p s q).card = 3 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact fiber_of_period_three p s (special_closed r hr ht) h1 h2 ht hx
  have : s.card = 3 * (s.image (orbit p)).card := by
    calc
      s.card = ∑ q ∈ s.image (orbit p), (fiber p s q).card := by
        simpa only [fiber] using (card_eq_sum_card_image (f := orbit p) (s := s))
      _ = ∑ _q ∈ s.image (orbit p), 3 := sum_congr rfl hf
      _ = 3 * (s.image (orbit p)).card := by simp [Nat.mul_comm]
  omega
private theorem below_two_impossible (r : Equiv.Perm G.Dart) (hr : isRotation G r) :
    faces G r < 20 := by
  let a := dartEquiv.permCongr.symm r
  have ha : dartEquiv.permCongr a = r := dartEquiv.permCongr.apply_symm_apply r
  have har (x y : D) : a.SameCycle x y ↔ x.1 = y.1 :=
    (sameCycle_congr dartEquiv a x y).trans (ha ▸ (hr _ _).trans (star_agrees x y))
  let p := a * flip
  let e : Orbit p ≃ Orbit (dartEquiv.permCongr p) := Quotient.congr dartEquiv (sameCycle_congr dartEquiv p)
  have hm : dartEquiv.permCongr p = r * reverseDart G := by
    rw [← ha, ← reverse_conj]
    exact map_mul dartEquiv.permCongrHom a flip
  unfold faces
  rw [← hm, ← Nat.card_congr e]
  exact not_all_triangular a har
private theorem genus_exact : genus 5 2 = 2 := by
  unfold genus orientableGenus
  rw [if_neg (by rw [cardD]; decide)]
  let A := {g : ℕ | ∃ r : Equiv.Perm G.Dart, isRotation G r ∧
      2 + Nat.card G.Dart / 2 = 2*g + Nat.card (Vertex 5 2) + faces G r}
  change sInf A = 2
  have h2 : 2 ∈ A := by
    refine ⟨dartEquiv.permCongr sample, sample_rotation, ?_⟩
    rw [cardD, cardV, sample_faces]
  have hle := Nat.sInf_le h2
  obtain ⟨r, hr, hχ⟩ := Nat.sInf_mem (show A.Nonempty from ⟨2,h2⟩)
  have hf := below_two_impossible r hr
  rw [cardD, cardV] at hχ
  omega
end JohnsonFiveTwo
theorem JH.solH1 : OMA.R_mo_106746_R1.H1 := by
  exact JohnsonFiveTwo.genus_exact

open OMA.S_mo_106746
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-106746.R1.H2.lean (via LTS Wiki)
namespace NextRot
theorem three_periodic {X : Type*} [Finite X] (φ : Equiv.Perm X) {x y : X}
    (hx : φ (φ (φ x)) = x) (h : φ.SameCycle x y) : y = x ∨ y = φ x ∨ y = φ (φ x) := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  induction i with
  | zero => left; rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl φ x)) with e | e | e
    · rw [e]; right; left; rfl
    · rw [e]; right; right; rfl
    · rw [e, hx]; left; rfl
theorem card_periodic_le {X : Type*} [Fintype X] [DecidableEq X] (φ : Equiv.Perm X)
    (P : Finset X) (hP : ∀ x, x ∈ P ↔ φ (φ (φ x)) = x) :
    P.card + (if P = Finset.univ then 0 else 3) ≤
      3 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) := by
  classical
  let q : X → Quotient (Equiv.Perm.SameCycle.setoid φ) := Quotient.mk _
  have h1 : P.card ≤ 3 * (P.image q).card := by
    refine Finset.card_le_mul_card_image P 3 (fun a ha => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    have hsub : (P.filter (fun y => q y = q x)) ⊆ {x, φ x, φ (φ x)} := by
      intro y hy
      have h2 : φ.SameCycle y x := Quotient.exact (Finset.mem_filter.1 hy).2
      have h3 := three_periodic φ ((hP x).1 hx) h2.symm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using h3
    exact (Finset.card_le_card hsub).trans Finset.card_le_three
  rw [Nat.card_eq_fintype_card]
  by_cases hu : P = Finset.univ
  · rw [if_pos hu]
    have h4 := Finset.card_le_univ (P.image q)
    omega
  · rw [if_neg hu]
    obtain ⟨x, hx⟩ : ∃ x, x ∉ P := by
      by_contra hc
      push Not at hc
      exact hu (Finset.eq_univ_iff_forall.2 hc)
    have hnot : q x ∉ P.image q := by
      intro hm
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 hm
      have h2 : φ.SameCycle y x := Quotient.exact hxy
      have hy' := (hP y).1 hy
      apply hx
      rw [hP]
      rcases three_periodic φ hy' h2 with e | e | e
      · rw [e, hy']
      · rw [e, hy']
      · rw [e, hy']
    have h4 := Finset.card_le_univ (insert (q x) (P.image q))
    rw [Finset.card_insert_of_notMem hnot] at h4
    omega
theorem count_bound (n : ℕ) (hn : 3 ≤ n) : 6 * n ≤ n * (n - 1) + 12 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega]
  rcases Nat.lt_or_ge m 1 with h | h
  · obtain rfl : m = 0 := by omega
    norm_num
  · nlinarith
section
variable {n : ℕ}
def stepD (N : Fin n → Fin n → Fin n) (hne : ∀ u v, u ≠ v → N u v ≠ u)
    (d : (⊤ : SimpleGraph (Fin n)).Dart) : (⊤ : SimpleGraph (Fin n)).Dart :=
  ⟨(d.fst, N d.fst d.snd), (SimpleGraph.top_adj _ _).2 (hne _ _ d.fst_ne_snd).symm⟩
theorem stepD_inj (N : Fin n → Fin n → Fin n) (hne : ∀ u v, u ≠ v → N u v ≠ u)
    (hinj : ∀ u v w, u ≠ v → u ≠ w → N u v = N u w → v = w) :
    Function.Injective (stepD N hne) := by
  intro d e h
  have h1 : d.fst = e.fst := congrArg (fun x => x.fst) h
  have h2 : N d.fst d.snd = N e.fst e.snd := congrArg (fun x => x.snd) h
  rw [← h1] at h2
  have h3 := hinj d.fst d.snd e.snd d.fst_ne_snd (by rw [h1]; exact e.fst_ne_snd) h2
  exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h3)
noncomputable def rotN (N : Fin n → Fin n → Fin n) (hne : ∀ u v, u ≠ v → N u v ≠ u)
    (hinj : ∀ u v w, u ≠ v → u ≠ w → N u v = N u w → v = w) :
    Equiv.Perm (⊤ : SimpleGraph (Fin n)).Dart :=
  Equiv.ofBijective (stepD N hne) (Finite.injective_iff_bijective.1 (stepD_inj N hne hinj))
theorem rotN_pow (N : Fin n → Fin n → Fin n) (hne : ∀ u v, u ≠ v → N u v ≠ u)
    (hinj : ∀ u v w, u ≠ v → u ≠ w → N u v = N u w → v = w) (k : ℕ)
    (d : (⊤ : SimpleGraph (Fin n)).Dart) :
    (((rotN N hne hinj) ^ k) d).fst = d.fst ∧
      (((rotN N hne hinj) ^ k) d).snd = (N d.fst)^[k] d.snd := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
    refine ⟨ih.1, ?_⟩
    show N (((rotN N hne hinj) ^ k) d).fst (((rotN N hne hinj) ^ k) d).snd = _
    rw [ih.1, ih.2]
theorem rotN_rot (N : Fin n → Fin n → Fin n) (hne : ∀ u v, u ≠ v → N u v ≠ u)
    (hinj : ∀ u v w, u ≠ v → u ≠ w → N u v = N u w → v = w)
    (hcyc : ∀ u v w, u ≠ v → u ≠ w → ∃ k : ℕ, (N u)^[k] v = w) :
    isRotation (⊤ : SimpleGraph (Fin n)) (rotN N hne hinj) := by
  intro d e
  constructor
  · intro h
    exact OMA.Sol106746H2.sameCycle_invariant _ (fun d : (⊤ : SimpleGraph (Fin n)).Dart => d.fst)
      (fun _ => rfl) h
  · intro h
    obtain ⟨k, hk⟩ := hcyc d.fst d.snd e.snd d.fst_ne_snd (by rw [h]; exact e.fst_ne_snd)
    have h1 := rotN_pow N hne hinj k d
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    exact SimpleGraph.Dart.ext _ _ (Prod.ext (h1.1.trans h) (h1.2.trans hk))
theorem top_degree (v : Fin n) : (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
  rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
theorem top_darts : Fintype.card (⊤ : SimpleGraph (Fin n)).Dart = n * (n - 1) := by
  rw [SimpleGraph.dart_card_eq_sum_degrees]
  simp only [top_degree, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
theorem genus_fin (hn3 : 3 ≤ n) (N : Fin n → Fin n → Fin n) (bad : Finset (Fin n × Fin n))
    (hne : ∀ u v, u ≠ v → N u v ≠ u)
    (hinj : ∀ u v w, u ≠ v → u ≠ w → N u v = N u w → v = w)
    (hcyc : ∀ u v w, u ≠ v → u ≠ w → ∃ k : ℕ, (N u)^[k] v = w)
    (htri : ∀ u v, u ≠ v → (u, v) ∉ bad → N (N v u) v = u ∧ N u (N v u) = v)
    (hF : 3*(2 + n*(n-1)/2) ≤ 3*(2*completeGenus n + n) + (n*(n-1) - bad.card)
      + (if bad.card = 0 then 0 else 3)) :
    orientableGenus (⊤ : SimpleGraph (Fin n)) ≤ completeGenus n := by
  classical
  have hr := rotN_rot N hne hinj hcyc
  set r := rotN N hne hinj with hrdef
  have hex : ∀ v, ∃ d : (⊤ : SimpleGraph (Fin n)).Dart, d.fst = v := fun v => by
    obtain ⟨w, hw⟩ := ((⊤ : SimpleGraph (Fin n)).degree_pos_iff_exists_adj v).1
      (by rw [top_degree]; omega)
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have hpar := OMA.Sol106746H2.faces_parity hr hex
  have h3 := OMA.Sol106746H2.three_mul_faces_le hr (fun v => by rw [top_degree]; omega)
  have hD : Nat.card (⊤ : SimpleGraph (Fin n)).Dart = n * (n - 1) := by
    rw [Nat.card_eq_fintype_card, top_darts]
  have hV : Nat.card (Fin n) = n := Nat.card_fin n
  have hcb := count_bound n hn3
  let φ := r * reverseDart (⊤ : SimpleGraph (Fin n))
  let P : Finset (⊤ : SimpleGraph (Fin n)).Dart :=
    Finset.univ.filter (fun d => φ (φ (φ d)) = d)
  have hc := card_periodic_le φ P (fun x => by
    rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
  have hfac : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) =
      faces (⊤ : SimpleGraph (Fin n)) r := rfl
  rw [hfac] at hc
  have hgood : ∀ d : (⊤ : SimpleGraph (Fin n)).Dart, d.toProd ∉ bad → d ∈ P := by
    intro d hd
    obtain ⟨t1, t2⟩ := htri d.fst d.snd d.fst_ne_snd hd
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have e : φ (φ (φ d)) = stepD N hne (stepD N hne (stepD N hne d.symm).symm).symm := rfl
    rw [e]
    refine SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
    · show N (N d.snd d.fst) d.snd = d.fst
      exact t1
    · show N (N (N d.snd d.fst) d.snd) (N d.snd d.fst) = d.snd
      rw [t1]
      exact t2
  have hbadcard : Pᶜ.card ≤ bad.card := by
    refine Finset.card_le_card_of_injOn (fun d => d.toProd) ?_ ?_
    · intro d hd
      by_contra hcon
      exact (Finset.mem_compl.1 hd) (hgood d hcon)
    · intro d _ e _ h
      exact SimpleGraph.Dart.ext _ _ h
  rw [Finset.card_compl, top_darts] at hbadcard
  have hPuniv : P = Finset.univ → P.card = n * (n - 1) := by
    intro h
    rw [h, Finset.card_univ, top_darts]
  have hPne : P ≠ Finset.univ → bad.card ≠ 0 := by
    intro h h0
    apply h
    rw [Finset.card_eq_zero] at h0
    refine Finset.eq_univ_iff_forall.2 (fun d => hgood d ?_)
    rw [h0]
    exact Finset.notMem_empty _
  have hdvd : 2 ∣ n * (n - 1) := by
    have h5 := (⊤ : SimpleGraph (Fin n)).dart_card_eq_twice_card_edges
    rw [top_darts] at h5
    exact ⟨_, h5⟩
  rw [hD] at hpar h3
  rw [hV] at hpar
  have hD0 : 6 ≤ n * (n - 1) := by omega
  generalize hX : n * (n - 1) = X at *
  generalize hFdef : faces (⊤ : SimpleGraph (Fin n)) r = F at *
  unfold orientableGenus
  rw [hD, if_neg (by omega)]
  have hkey : 2 + X / 2 ≤ 2 * completeGenus n + n + F := by
    by_cases hu : P = Finset.univ
    · have h6 := hPuniv hu
      rw [if_pos hu] at hc
      split_ifs at hF <;> omega
    · have h6 := hPne hu
      rw [if_neg hu] at hc
      rw [if_neg h6] at hF
      omega
  have hmem : (2 + X / 2 - n - F) / 2 ∈ {g : ℕ | ∃ r : Equiv.Perm (⊤ : SimpleGraph (Fin n)).Dart,
      isRotation (⊤ : SimpleGraph (Fin n)) r ∧
      2 + X / 2 = 2*g + Nat.card (Fin n) + faces (⊤ : SimpleGraph (Fin n)) r} := by
    refine ⟨r, hr, ?_⟩
    rw [hV, hFdef]
    omega
  exact (Nat.sInf_le hmem).trans (by omega)
end
end NextRot
theorem genus_of_next {V : Type} [Fintype V] [DecidableEq V] (n : ℕ) (hn : Fintype.card V = n)
    (hn3 : 3 ≤ n) (N : V → V → V) (bad : Finset (V × V))
    (hne : ∀ u v, u ≠ v → N u v ≠ u)
    (hinj : ∀ u v w, u ≠ v → u ≠ w → N u v = N u w → v = w)
    (hcyc : ∀ u v w, u ≠ v → u ≠ w → ∃ k : ℕ, (N u)^[k] v = w)
    (htri : ∀ u v, u ≠ v → (u, v) ∉ bad → N (N v u) v = u ∧ N u (N v u) = v)
    (_hbad : ∀ p ∈ bad, p.1 ≠ p.2)
    (hF : 3*(2 + n*(n-1)/2) ≤ 3*(2*completeGenus n + n) + (n*(n-1) - bad.card)
      + (if bad.card = 0 then 0 else 3)) :
    orientableGenus (⊤ : SimpleGraph (Fin n)) ≤ completeGenus n := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  have hs : ∀ a b : Fin n, a ≠ b → e.symm a ≠ e.symm b := fun a b h => e.symm.injective.ne h
  refine NextRot.genus_fin hn3 (fun a b => e (N (e.symm a) (e.symm b)))
    (bad.map (Equiv.prodCongr e e).toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro u v h h1
    apply hne _ _ (hs u v h)
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact h1
  · intro u v w h1 h2 h
    exact e.symm.injective (hinj _ _ _ (hs u v h1) (hs u w h2) (e.injective h))
  · intro u v w h1 h2
    obtain ⟨k, hk⟩ := hcyc _ _ _ (hs u v h1) (hs u w h2)
    refine ⟨k, ?_⟩
    have hsc : Function.Semiconj e (N (e.symm u)) (fun b => e (N (e.symm u) (e.symm b))) := by
      intro x
      show e (N (e.symm u) x) = e (N (e.symm u) (e.symm (e x)))
      rw [Equiv.symm_apply_apply]
    have h3 := (hsc.iterate_right k) (e.symm v)
    rw [hk, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
    exact h3.symm
  · intro u v h h1
    have h2 : (e.symm u, e.symm v) ∉ bad := by
      intro h3
      apply h1
      rw [Finset.mem_map_equiv]
      exact h3
    obtain ⟨t1, t2⟩ := htri _ _ (hs u v h) h2
    simp only [Equiv.symm_apply_apply, t1, t2, Equiv.apply_symm_apply, and_self]
  · rw [Finset.card_map]
    exact hF
namespace NextCert
def force (w : ℕ) (F : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (F 0) (fun m _ => F (Nat.succ m)) w
theorem force_eq (w : ℕ) (F : ℕ → Bool) : force w F = F w := by
  cases w <;> rfl
def memB (bad : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  bad.any (fun p => Nat.beq p.1 a && Nat.beq p.2 b)
def triB (f : ℕ → ℕ → ℕ) (bad : List (ℕ × ℕ)) (u v w : ℕ) : Bool :=
  (Nat.beq (f v w) u && Nat.beq (f w u) v) || memB bad v u
def walkB (n : ℕ) (f : ℕ → ℕ → ℕ) (bad : List (ℕ × ℕ)) (u s : ℕ) : ℕ → ℕ → Bool
  | 0, v => Nat.beq v s
  | k + 1, v => !(Nat.beq v s) && (!(Nat.beq v u) && (Nat.ble (Nat.succ v) n &&
      force (f u v) (fun w => triB f bad u v w && walkB n f bad u s k w)))
def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allB k p
def countB (n b : ℕ) : Bool :=
  (Nat.beq b 0 || Nat.ble 3 b) &&
  Nat.ble (3*(2 + n*(n-1)/2))
    (3*(2*(((n-3)*(n-4)+11)/12) + n) + (n*(n-1) - b) + (if b = 0 then 0 else 3))
def rowB (n : ℕ) (f : ℕ → ℕ → ℕ) (bad : List (ℕ × ℕ)) (u : ℕ) : Bool :=
  force (1 - u) (fun s => force (f u s) (fun w =>
    triB f bad u s w && walkB n f bad u s (n - 2) w))
def certOK (n : ℕ) (f : ℕ → ℕ → ℕ) (bad : List (ℕ × ℕ)) : Bool :=
  countB n bad.length && allB n (rowB n f bad)
def TriP (f : ℕ → ℕ → ℕ) (bad : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (f v (f u v) = u ∧ f (f u v) u = v) ∨ (v, u) ∈ bad
theorem triB_spec {f : ℕ → ℕ → ℕ} {bad : List (ℕ × ℕ)} {u v : ℕ}
    (h : triB f bad u v (f u v) = true) : TriP f bad u v := by
  unfold triB at h
  rw [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact Or.inl ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
  · right
    unfold memB at h
    rw [List.any_eq_true] at h
    obtain ⟨p, hp, h⟩ := h
    rw [Bool.and_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1
    have h2 := Nat.eq_of_beq_eq_true h.2
    rw [← h1, ← h2]
    exact hp
theorem ne_of_notBeq {a b : ℕ} (h : (!(Nat.beq a b)) = true) : a ≠ b := by
  rintro rfl
  rw [Nat.beq_refl] at h
  exact absurd h (by decide)
theorem walkB_spec {n : ℕ} {f : ℕ → ℕ → ℕ} {bad : List (ℕ × ℕ)} {u s : ℕ} :
    ∀ k v, walkB n f bad u s k v = true →
      (∀ j < k, (f u)^[j] v ≠ s ∧ (f u)^[j] v ≠ u ∧ (f u)^[j] v < n ∧
        TriP f bad u ((f u)^[j] v)) ∧ (f u)^[k] v = s := by
  intro k
  induction k with
  | zero =>
    intro v h
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), Nat.eq_of_beq_eq_true h⟩
  | succ k ih =>
    intro v h
    unfold walkB at h
    simp only [force_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨i1, i2⟩ := ih _ h5
    refine ⟨fun j hj => ?_, i2⟩
    cases j with
    | zero =>
      exact ⟨ne_of_notBeq h1, ne_of_notBeq h2, Nat.le_of_ble_eq_true h3, triB_spec h4⟩
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact i1 j (by omega)
theorem allB_spec {p : ℕ → Bool} : ∀ k, allB k p = true → ∀ j < k, p j = true := by
  intro k
  induction k with
  | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro h j hj
    unfold allB at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
    · exact ih h.2 j h1
    · rw [h1]; exact h.1
theorem row_facts {n u s : ℕ} (g : ℕ → ℕ) (hn3 : 3 ≤ n) (hu : u < n)
    (h1 : ∀ j < n - 1, g^[j] s ≠ u ∧ g^[j] s < n)
    (h2 : ∀ j < n - 1, 0 < j → g^[j] s ≠ s) (h3 : g^[n - 1] s = s) :
    (∀ v < n, v ≠ u → ∃ j < n - 1, g^[j] s = v) ∧
    (∀ v w, v < n → w < n → v ≠ u → w ≠ u → g v = g w → v = w) ∧
    (∀ v w, v < n → w < n → v ≠ u → w ≠ u → ∃ k, g^[k] v = w) ∧
    (∀ v < n, v ≠ u → g v ≠ v) := by
  have hlt : ∀ i j, i < j → j < n - 1 → g^[i] s ≠ g^[j] s := by
    intro i j hij hj h
    have h4 : g^[n - 1 - j + i] s = g^[n - 1 - j + j] s := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, h]
    rw [show n - 1 - j + j = n - 1 by omega, h3] at h4
    exact h2 _ (by omega) (by omega) h4
  have hinj : ∀ i j, i < n - 1 → j < n - 1 → g^[i] s = g^[j] s → i = j := by
    intro i j hi hj h
    rcases Nat.lt_trichotomy i j with h4 | h4 | h4
    · exact absurd h (hlt i j h4 hj)
    · exact h4
    · exact absurd h.symm (hlt j i h4 hi)
  have hsurj : ∀ v < n, v ≠ u → ∃ j < n - 1, g^[j] s = v := by
    have himg : (Finset.range (n - 1)).image (fun j => g^[j] s) = (Finset.range n).erase u := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
        have h4 := h1 j (Finset.mem_range.1 hj)
        exact Finset.mem_erase.2 ⟨h4.1, Finset.mem_range.2 h4.2⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_range.2 hu), Finset.card_range,
          Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj h
        exact hinj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
    intro v hv hvu
    have h4 : v ∈ (Finset.range n).erase u := Finset.mem_erase.2 ⟨hvu, Finset.mem_range.2 hv⟩
    rw [← himg] at h4
    obtain ⟨j, hj, h5⟩ := Finset.mem_image.1 h4
    exact ⟨j, Finset.mem_range.1 hj, h5⟩
  refine ⟨hsurj, ?_, ?_, ?_⟩
  · intro v w hv hw hvu hwu h
    obtain ⟨i, hi, rfl⟩ := hsurj v hv hvu
    obtain ⟨j, hj, rfl⟩ := hsurj w hw hwu
    rw [← Function.iterate_succ_apply' g i s, ← Function.iterate_succ_apply' g j s] at h
    by_cases hi1 : i + 1 = n - 1
    · by_cases hj1 : j + 1 = n - 1
      · rw [show i = j by omega]
      · rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, hi1, h3] at h
        exact absurd h.symm (h2 (j + 1) (by omega) (by omega))
    · by_cases hj1 : j + 1 = n - 1
      · rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, hj1, h3] at h
        exact absurd h (h2 (i + 1) (by omega) (by omega))
      · have h4 := hinj (i + 1) (j + 1) (by omega) (by omega) h
        rw [show i = j by omega]
  · intro v w hv hw hvu hwu
    obtain ⟨i, hi, rfl⟩ := hsurj v hv hvu
    obtain ⟨j, hj, rfl⟩ := hsurj w hw hwu
    refine ⟨j + (n - 1 - i), ?_⟩
    rw [← Function.iterate_add_apply, show j + (n - 1 - i) + i = j + (n - 1) by omega,
      Function.iterate_add_apply, h3]
  · intro v hv hvu h
    obtain ⟨i, hi, rfl⟩ := hsurj v hv hvu
    rw [← Function.iterate_succ_apply' g i s] at h
    by_cases hi1 : i + 1 = n - 1
    · rw [Nat.succ_eq_add_one, hi1, h3] at h
      exact h2 i hi (by omega) h.symm
    · have h4 := hinj (i + 1) i (by omega) hi h
      omega
theorem rowB_spec {n : ℕ} (hn3 : 3 ≤ n) {f : ℕ → ℕ → ℕ} {bad : List (ℕ × ℕ)} {u : ℕ}
    (hu : u < n) (h : rowB n f bad u = true) :
    (∀ v < n, v ≠ u → f u v ≠ u ∧ f u v < n ∧ f u v ≠ v ∧ TriP f bad u v) ∧
    (∀ v w, v < n → w < n → v ≠ u → w ≠ u → f u v = f u w → v = w) ∧
    (∀ v w, v < n → w < n → v ≠ u → w ≠ u → ∃ k, (f u)^[k] v = w) := by
  unfold rowB at h
  rw [force_eq, force_eq, Bool.and_eq_true] at h
  obtain ⟨h0, hw⟩ := h
  obtain ⟨w1, w2⟩ := walkB_spec _ _ hw
  have e0 : 1 - u ≠ u := by omega
  have e1 : 1 - u < n := by omega
  have a3 : (f u)^[n - 1] (1 - u) = 1 - u := by
    rw [show n - 1 = (n - 2) + 1 by omega, Function.iterate_succ_apply]
    exact w2
  have a1 : ∀ j < n - 1, (f u)^[j] (1 - u) ≠ u ∧ (f u)^[j] (1 - u) < n ∧
      TriP f bad u ((f u)^[j] (1 - u)) := by
    intro j hj
    cases j with
    | zero => exact ⟨e0, e1, triB_spec h0⟩
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact (w1 j (by omega)).2
  have a2 : ∀ j < n - 1, 0 < j → (f u)^[j] (1 - u) ≠ 1 - u := by
    intro j hj hj0
    cases j with
    | zero => exact absurd hj0 (Nat.lt_irrefl 0)
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact (w1 j (by omega)).1
  obtain ⟨b1, b2, b3, b4⟩ := row_facts (f u) hn3 hu (fun j hj => ⟨(a1 j hj).1, (a1 j hj).2.1⟩) a2 a3
  refine ⟨fun v hv hvu => ?_, b2, b3⟩
  have b5 := b4 v hv hvu
  obtain ⟨j, hj, rfl⟩ := b1 v hv hvu
  have h5 := (a1 j hj).2.2
  rw [← Function.iterate_succ_apply' (f u) j (1 - u)] at b5 ⊢
  by_cases hj1 : j + 1 = n - 1
  · rw [Nat.succ_eq_add_one, hj1, a3] at b5 ⊢
    exact ⟨e0, e1, b5, h5⟩
  · have h6 := a1 (j + 1) (by omega)
    exact ⟨h6.1, h6.2.1, b5, h5⟩
end NextCert
open NextCert in
theorem genus_of_cert (n : ℕ) (hn3 : 3 ≤ n) (f : ℕ → ℕ → ℕ) (bad : List (ℕ × ℕ))
    (h : certOK n f bad = true) :
    orientableGenus (⊤ : SimpleGraph (Fin n)) ≤ completeGenus n := by
  classical
  unfold certOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, hall⟩ := h
  have hrow : ∀ u : Fin n, _ := fun u => rowB_spec hn3 u.isLt (allB_spec n hall u.1 u.isLt)
  have hpos : 0 < n := by omega
  let N : Fin n → Fin n → Fin n := fun u v => ⟨f u.1 v.1 % n, Nat.mod_lt _ hpos⟩
  have hval : ∀ u v : Fin n, u ≠ v → (N u v).1 = f u.1 v.1 := fun u v huv =>
    Nat.mod_eq_of_lt ((hrow u).1 v.1 v.isLt (fun e => huv (Fin.ext e.symm))).2.1
  have hne : ∀ u v : Fin n, u ≠ v → N u v ≠ u := by
    intro u v huv e
    apply ((hrow u).1 v.1 v.isLt (fun e => huv (Fin.ext e.symm))).1
    rw [← hval u v huv, e]
  have hiter : ∀ (u v : Fin n) (k : ℕ), u ≠ v →
      ((N u)^[k] v).1 = (f u.1)^[k] v.1 ∧ u ≠ (N u)^[k] v := by
    intro u v k huv
    induction k with
    | zero => exact ⟨rfl, huv⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨by rw [hval _ _ ih.2, ih.1], (hne _ _ ih.2).symm⟩
  let badF : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ (p.1.1, p.2.1) ∈ bad)
  have hbc : badF.card ≤ bad.length := by
    refine le_trans ?_ (List.toFinset_card_le bad)
    refine Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_
    · intro p hp
      exact List.mem_toFinset.2 (Finset.mem_filter.1 hp).2.2
    · intro p _ q _ hpq
      exact Prod.ext (Fin.ext (congrArg Prod.fst hpq)) (Fin.ext (congrArg Prod.snd hpq))
  refine genus_of_next n (Fintype.card_fin n) hn3 N badF hne ?_ ?_ ?_ ?_ ?_
  · intro u v w huv huw e
    refine Fin.ext ((hrow u).2.1 v.1 w.1 v.isLt w.isLt (fun e => huv (Fin.ext e.symm))
      (fun e => huw (Fin.ext e.symm)) ?_)
    rw [← hval u v huv, ← hval u w huw, e]
  · intro u v w huv huw
    obtain ⟨k, hk⟩ := (hrow u).2.2 v.1 w.1 v.isLt w.isLt (fun e => huv (Fin.ext e.symm))
      (fun e => huw (Fin.ext e.symm))
    exact ⟨k, Fin.ext ((hiter u v k huv).1.trans hk)⟩
  · intro u v huv hb
    obtain ⟨-, -, h0, h1⟩ := (hrow v).1 u.1 u.isLt (fun e => huv (Fin.ext e))
    have h2 : (u.1, v.1) ∉ bad := fun h2 =>
      hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, h2⟩)
    obtain ⟨t1, t2⟩ := h1.resolve_right h2
    rw [← hval v u huv.symm] at t1 t2
    have h3 : N v u ≠ v := hne v u huv.symm
    have h4 : u ≠ N v u := fun e => h0 (by rw [← hval v u huv.symm, ← e])
    exact ⟨Fin.ext ((hval _ _ h3).trans t2), Fin.ext ((hval _ _ h4).trans t1)⟩
  · intro p hp
    exact (Finset.mem_filter.1 hp).2.1
  · unfold countB at hc
    rw [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨c1, c2⟩ := hc
    have c3 := Nat.le_of_ble_eq_true c2
    have c1' : bad.length = 0 ∨ 3 ≤ bad.length := c1.imp Nat.eq_of_beq_eq_true
      Nat.le_of_ble_eq_true
    have hX := NextRot.count_bound n hn3
    unfold completeGenus
    generalize n * (n - 1) = X at *
    generalize ((n - 3) * (n - 4) + 11) / 12 = G at *
    split_ifs at c3 ⊢ <;> omega
def tabF (n k T u v : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight
    (Nat.land (Nat.shiftRight T (Nat.mul (Nat.mul k n) u))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul k n)) 1))
    (Nat.mul k v)) (Nat.sub (Nat.shiftLeft 1 k) 1)
theorem genus_of_table (n k T : ℕ) (hn3 : 3 ≤ n) (bad : List (ℕ × ℕ))
    (h : NextCert.certOK n (tabF n k T) bad = true) :
    orientableGenus (⊤ : SimpleGraph (Fin n)) ≤ completeGenus n :=
  genus_of_cert n hn3 (tabF n k T) bad h


namespace RYFam
def Reach {X : Type*} (f : X → X) (a b : X) : Prop := ∃ k : ℕ, f^[k] a = b
theorem Reach.refl {X : Type*} (f : X → X) (a : X) : Reach f a a := ⟨0, rfl⟩
theorem Reach.trans {X : Type*} {f : X → X} {a b d : X} (h : Reach f a b) (h' : Reach f b d) :
    Reach f a d := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, rfl⟩ := h'
  exact ⟨m + k, Function.iterate_add_apply f m k a⟩
theorem Reach.of_eq {X : Type*} {f : X → X} {a b : X} (h : f a = b) : Reach f a b := ⟨1, h⟩
theorem Reach.tail {X : Type*} {f : X → X} {a b d : X} (h : Reach f a b) (h' : f b = d) :
    Reach f a d := h.trans (.of_eq h')
theorem Reach.map {X Y : Type*} {f : X → X} {g : Y → Y} (φ : X → Y)
    (h : ∀ a, Reach g (φ a) (φ (f a))) {a b : X} (hab : Reach f a b) : Reach g (φ a) (φ b) := by
  obtain ⟨k, rfl⟩ := hab
  induction k with
  | zero => exact .refl _ _
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (h _)
theorem reach_all {X : Type*} {f : X → X} {S : X → Prop} {x y : X}
    (h : ∀ b, S b → Reach f x b) (hy : S y) (hxy : f y = x) {a b : X} (ha : S a) (hb : S b) :
    Reach f a b := by
  obtain ⟨k, hk⟩ := h a ha
  obtain ⟨m, hm⟩ := h y hy
  have hp : f^[m+1] x = x := by rw [Function.iterate_succ_apply', hm, hxy]
  have hq : f^[(m+1)*k] x = x := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hp k
  have hax : Reach f a x := ⟨(m+1)*k - k, by
    rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel (by nlinarith), hq]⟩
  exact hax.trans (h b hb)
abbrev Letter (s : ℕ) := ZMod (4*s+1) × Fin 3
def c (s : ℕ) (z : ℤ) (j : Fin 3) : Letter s := ((z : ZMod (4*s+1)), j)
def al (σ : ℤ) (i : Fin 3) : ℤ := if i = 2 then σ else 0
def be (σ : ℤ) (i : Fin 3) : ℤ := if i = 0 then -σ else if i = 1 then 1 else -1
def ga (i : Fin 3) : ℤ := if i = 0 then 1 else if i = 1 then -1 else 0
def H (i : Fin 3) (e : ℤ) : Prop := if i = 1 then e % 2 = 1 else e % 2 = 0
instance (i : Fin 3) (e : ℤ) : Decidable (H i e) := by unfold H; infer_instance
theorem c_eq (s : ℕ) {a b : ℤ} (k : ℤ) (j : Fin 3) (h : a = b + k*(4*s+1)) :
    c s a j = c s b j := by
  have h0 : (((4*s+1 : ℕ) : ℤ) : ZMod (4*s+1)) = 0 := by
    exact_mod_cast ZMod.natCast_self (4*s+1)
  have : ((a : ℤ) : ZMod (4*s+1)) = (b : ZMod (4*s+1)) := by
    rw [h]; push_cast at h0 ⊢; rw [h0]; ring
  simp [c, this]
theorem val_c (s : ℕ) (z : ℤ) (h0 : 0 ≤ z) (h1 : z < 4*s+1) :
    (((z : ZMod (4*s+1)).val : ℕ) : ℤ) = z := by
  rw [ZMod.val_intCast]; push_cast; exact Int.emod_eq_of_lt h0 h1
theorem exists_c (s : ℕ) (t : ℤ) (a : Letter s) :
    ∃ n : ℤ, 0 ≤ n ∧ n < 4*s+1 ∧ a = c s (n+t) a.2 := by
  refine ⟨((a.1 - (t : ZMod (4*s+1))).val : ℤ), by omega, ?_, ?_⟩
  · have := ZMod.val_lt (a.1 - (t : ZMod (4*s+1)))
    omega
  · ext
    · simp [c]
    · rfl
def half (s : ℕ) (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (n + (4*s+1)) / 2
def gA (s : ℕ) (σ : ℤ) (i : Fin 3) (e : ℤ) : Letter s ⊕ Fin 2 :=
  if H i e then .inl (c s (e + al σ i) (i+1)) else .inl (c s (e + be σ i) (i-1))
def gB (s : ℕ) (σ : ℤ) (i : Fin 3) (e : ℤ) : Letter s ⊕ Fin 2 :=
  if e ≠ 0 ∧ ¬ H i e then .inl (c s (2*e) i)
  else if e + ga i = 0 ∨ e + ga i = 4*s+1 then .inr 1
  else .inl (c s (-e - ga i - be σ (i+1)) (i+1))
def gC (s : ℕ) (σ : ℤ) (i : Fin 3) (e : ℤ) : Letter s ⊕ Fin 2 :=
  if e ≠ 0 ∧ H i e then .inl (c s (2*e) i)
  else if e + ga (i-1) = 0 ∨ e + ga (i-1) = 4*s+1 then .inr 0
  else .inl (c s (-e - ga (i-1) - al σ (i-1)) (i-1))
def gen (s : ℕ) (σ : ℤ) (i : Fin 3) (a : Letter s) : Letter s ⊕ Fin 2 :=
  if a.2 = i then gA s σ i (half s (a.1.val : ℤ))
  else if a.2 = i+1 then gB s σ i ((a.1 - ((al σ i : ℤ) : ZMod (4*s+1))).val : ℤ)
  else gC s σ i ((a.1 - ((be σ i : ℤ) : ZMod (4*s+1))).val : ℤ)
theorem f3a (i : Fin 3) : i + 1 ≠ i := by revert i; decide
theorem f3b (i : Fin 3) : i - 1 ≠ i := by revert i; decide
theorem f3c (i : Fin 3) : i - 1 ≠ i + 1 := by revert i; decide
theorem gen_diag (s : ℕ) (σ : ℤ) (i : Fin 3) (e : ℤ) (h0 : 0 < e) (h1 : e < 4*s+1) :
    gen s σ i (c s (2*e) i) = gA s σ i e := by
  have hd : half s ((((2*e : ℤ) : ZMod (4*s+1)).val : ℕ) : ℤ) = e := by
    unfold half
    rcases lt_or_ge (2*e) (4*s+1) with h | h
    · rw [val_c _ _ (by omega) h]; split_ifs <;> omega
    · have h2 := congrArg Prod.fst (c_eq s (a := 2*e) (b := 2*e-(4*s+1)) 1 0 (by ring))
      simp only [c] at h2
      rw [h2, val_c _ _ (by omega) (by omega)]; split_ifs <;> omega
  unfold gen
  rw [if_pos (by rfl)]
  exact congrArg (gA s σ i) hd
theorem gen_up (s : ℕ) (σ : ℤ) (i : Fin 3) (e : ℤ) (h0 : 0 ≤ e) (h1 : e < 4*s+1) :
    gen s σ i (c s (e + al σ i) (i+1)) = gB s σ i e := by
  have hd : ((((e + al σ i : ℤ) : ZMod (4*s+1)) - ((al σ i : ℤ) : ZMod (4*s+1))).val : ℤ) = e := by
    have : ((e + al σ i : ℤ) : ZMod (4*s+1)) - ((al σ i : ℤ) : ZMod (4*s+1)) =
        ((e : ℤ) : ZMod (4*s+1)) := by push_cast; ring
    rw [this, val_c _ _ h0 h1]
  unfold gen
  rw [if_neg (show ¬ (c s (e + al σ i) (i+1)).2 = i from f3a i), if_pos (by rfl)]
  exact congrArg (gB s σ i) hd
theorem gen_dn (s : ℕ) (σ : ℤ) (i : Fin 3) (e : ℤ) (h0 : 0 ≤ e) (h1 : e < 4*s+1) :
    gen s σ i (c s (e + be σ i) (i-1)) = gC s σ i e := by
  have hd : ((((e + be σ i : ℤ) : ZMod (4*s+1)) - ((be σ i : ℤ) : ZMod (4*s+1))).val : ℤ) = e := by
    have : ((e + be σ i : ℤ) : ZMod (4*s+1)) - ((be σ i : ℤ) : ZMod (4*s+1)) =
        ((e : ℤ) : ZMod (4*s+1)) := by push_cast; ring
    rw [this, val_c _ _ h0 h1]
  unfold gen
  rw [if_neg (show ¬ (c s (e + be σ i) (i-1)).2 = i from f3b i),
    if_neg (show ¬ (c s (e + be σ i) (i-1)).2 = i+1 from f3c i)]
  exact congrArg (gC s σ i) hd
theorem al0 (σ : ℤ) : al σ 0 = 0 := rfl
theorem al1 (σ : ℤ) : al σ 1 = 0 := rfl
theorem al2 (σ : ℤ) : al σ 2 = σ := rfl
theorem be0 (σ : ℤ) : be σ 0 = -σ := rfl
theorem be1 (σ : ℤ) : be σ 1 = 1 := rfl
theorem be2 (σ : ℤ) : be σ 2 = -1 := rfl
theorem ga0 : ga 0 = 1 := rfl
theorem ga1 : ga 1 = -1 := rfl
theorem ga2 : ga 2 = 0 := rfl
theorem H0 (e : ℤ) : H 0 e ↔ e % 2 = 0 := Iff.rfl
theorem H1 (e : ℤ) : H 1 e ↔ e % 2 = 1 := Iff.rfl
theorem H2 (e : ℤ) : H 2 e ↔ e % 2 = 0 := Iff.rfl
theorem p01 : (0 + 1 : Fin 3) = 1 := rfl
theorem p11 : (1 + 1 : Fin 3) = 2 := rfl
theorem p21 : (2 + 1 : Fin 3) = 0 := rfl
theorem m01 : (0 - 1 : Fin 3) = 2 := rfl
theorem m11 : (1 - 1 : Fin 3) = 0 := rfl
theorem m21 : (2 - 1 : Fin 3) = 1 := rfl
def dl (i : Fin 3) : ℤ := 2 * ga i - 2 * ga (i-1)
theorem dl0 : dl 0 = 2 := rfl
theorem dl1 : dl 1 = -4 := rfl
theorem dl2 : dl 2 = 2 := rfl
theorem nm : (∀ σ, al σ 0 = 0) ∧ (∀ σ, al σ 1 = 0) ∧ (∀ σ, al σ 2 = σ) ∧ (∀ σ, be σ 0 = -σ) ∧
    (∀ σ, be σ 1 = 1) ∧ (∀ σ, be σ 2 = -1) ∧ ga 0 = 1 ∧ ga 1 = -1 ∧ ga 2 = 0 ∧
    dl 0 = 2 ∧ dl 1 = -4 ∧ dl 2 = 2 ∧
    (∀ e, H 0 e ↔ e % 2 = 0) ∧ (∀ e, H 1 e ↔ e % 2 = 1) ∧ (∀ e, H 2 e ↔ e % 2 = 0) ∧
    (0 + 1 : Fin 3) = 1 ∧ (1 + 1 : Fin 3) = 2 ∧ (2 + 1 : Fin 3) = 0 ∧
    (0 - 1 : Fin 3) = 2 ∧ (1 - 1 : Fin 3) = 0 ∧ (2 - 1 : Fin 3) = 1 :=
  ⟨al0, al1, al2, be0, be1, be2, ga0, ga1, ga2, rfl, rfl, rfl, H0, H1, H2, p01, p11, p21,
    m01, m11, m21⟩
theorem stA {s : ℕ} {σ : ℤ} {i j : Fin 3} (z z' e k k' : ℤ) (hj : j = i+1) (h0 : 0 < e := by (try simp only [nm]); (first | omega | simp))
    (h1 : e < 4*s+1 := by (try simp only [nm]); (first | omega | simp)) (hH : H i e := by (try simp only [nm]); (first | omega | simp)) (hz : z = 2*e + k*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) (hz' : z' = e + al σ i + k'*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) :
    gen s σ i (c s z i) = .inl (c s z' j) := by
  subst hj
  rw [c_eq s k i hz, c_eq s k' _ hz', gen_diag s σ i e h0 h1, gA, if_pos hH]
theorem stD {s : ℕ} {σ : ℤ} {i j : Fin 3} (z z' e k k' : ℤ) (hj : j = i-1) (h0 : 0 < e := by (try simp only [nm]); (first | omega | simp))
    (h1 : e < 4*s+1 := by (try simp only [nm]); (first | omega | simp)) (hH : ¬ H i e := by (try simp only [nm]); (first | omega | simp)) (hz : z = 2*e + k*(4*s+1) := by (try simp only [nm]); (first | omega | simp))
    (hz' : z' = e + be σ i + k'*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) :
    gen s σ i (c s z i) = .inl (c s z' j) := by
  subst hj
  rw [c_eq s k i hz, c_eq s k' _ hz', gen_diag s σ i e h0 h1, gA, if_neg hH]
theorem stB {s : ℕ} {σ : ℤ} {i j : Fin 3} (z z' e k k' : ℤ) (hj : j = i+1) (h0 : 0 < e := by (try simp only [nm]); (first | omega | simp))
    (h1 : e < 4*s+1 := by (try simp only [nm]); (first | omega | simp)) (hH : ¬ H i e := by (try simp only [nm]); (first | omega | simp)) (hz : z = e + al σ i + k*(4*s+1) := by (try simp only [nm]); (first | omega | simp))
    (hz' : z' = 2*e + k'*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) :
    gen s σ i (c s z j) = .inl (c s z' i) := by
  subst hj
  rw [c_eq s k _ hz, c_eq s k' _ hz', gen_up s σ i e h0.le h1, gB, if_pos ⟨h0.ne', hH⟩]
theorem stF {s : ℕ} {σ : ℤ} {i j : Fin 3} (z z' e k k' : ℤ) (hj : j = i+1) (h0 : 0 ≤ e := by (try simp only [nm]); (first | omega | simp))
    (h1 : e < 4*s+1 := by (try simp only [nm]); (first | omega | simp)) (hH : e = 0 ∨ H i e := by (try simp only [nm]); (first | omega | simp)) (h2 : e + ga i ≠ 0 := by (try simp only [nm]); (first | omega | simp)) (h3 : e + ga i ≠ 4*s+1 := by (try simp only [nm]); (first | omega | simp))
    (hz : z = e + al σ i + k*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) (hz' : z' = -e - ga i - be σ (i+1) + k'*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) :
    gen s σ i (c s z j) = .inl (c s z' j) := by
  subst hj
  rw [c_eq s k _ hz, c_eq s k' _ hz', gen_up s σ i e h0 h1, gB, if_neg (by tauto), if_neg (by tauto)]
theorem stY {s : ℕ} {σ : ℤ} {i j : Fin 3} (z e k : ℤ) (hj : j = i+1) (h0 : 0 ≤ e := by (try simp only [nm]); (first | omega | simp))
    (h1 : e < 4*s+1 := by (try simp only [nm]); (first | omega | simp)) (hH : e = 0 ∨ H i e := by (try simp only [nm]); (first | omega | simp)) (h2 : e + ga i = 0 ∨ e + ga i = 4*s+1 := by (try simp only [nm]); (first | omega | simp))
    (hz : z = e + al σ i + k*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) :
    gen s σ i (c s z j) = .inr 1 := by
  subst hj
  rw [c_eq s k _ hz, gen_up s σ i e h0 h1, gB, if_neg (by tauto), if_pos h2]
theorem stC {s : ℕ} {σ : ℤ} {i j : Fin 3} (z z' e k k' : ℤ) (hj : j = i-1) (h0 : 0 < e := by (try simp only [nm]); (first | omega | simp))
    (h1 : e < 4*s+1 := by (try simp only [nm]); (first | omega | simp)) (hH : H i e := by (try simp only [nm]); (first | omega | simp)) (hz : z = e + be σ i + k*(4*s+1) := by (try simp only [nm]); (first | omega | simp))
    (hz' : z' = 2*e + k'*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) :
    gen s σ i (c s z j) = .inl (c s z' i) := by
  subst hj
  rw [c_eq s k _ hz, c_eq s k' _ hz', gen_dn s σ i e h0.le h1, gC, if_pos ⟨h0.ne', hH⟩]
theorem stE {s : ℕ} {σ : ℤ} {i j : Fin 3} (z z' e k k' : ℤ) (hj : j = i-1) (h0 : 0 ≤ e := by (try simp only [nm]); (first | omega | simp))
    (h1 : e < 4*s+1 := by (try simp only [nm]); (first | omega | simp)) (hH : e = 0 ∨ ¬ H i e := by (try simp only [nm]); (first | omega | simp)) (h2 : e + ga (i-1) ≠ 0 := by (try simp only [nm]); (first | omega | simp)) (h3 : e + ga (i-1) ≠ 4*s+1 := by (try simp only [nm]); (first | omega | simp))
    (hz : z = e + be σ i + k*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) (hz' : z' = -e - ga (i-1) - al σ (i-1) + k'*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) :
    gen s σ i (c s z j) = .inl (c s z' j) := by
  subst hj
  rw [c_eq s k _ hz, c_eq s k' _ hz', gen_dn s σ i e h0 h1, gC, if_neg (by tauto), if_neg (by tauto)]
theorem stX {s : ℕ} {σ : ℤ} {i j : Fin 3} (z e k : ℤ) (hj : j = i-1) (h0 : 0 ≤ e := by (try simp only [nm]); (first | omega | simp))
    (h1 : e < 4*s+1 := by (try simp only [nm]); (first | omega | simp)) (hH : e = 0 ∨ ¬ H i e := by (try simp only [nm]); (first | omega | simp)) (h2 : e + ga (i-1) = 0 ∨ e + ga (i-1) = 4*s+1 := by (try simp only [nm]); (first | omega | simp))
    (hz : z = e + be σ i + k*(4*s+1) := by (try simp only [nm]); (first | omega | simp)) :
    gen s σ i (c s z j) = .inr 0 := by
  subst hj
  rw [c_eq s k _ hz, gen_dn s σ i e h0 h1, gC, if_neg (by tauto), if_pos h2]
theorem f3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
def Six {X : Type*} (f : X → X) (E : ℤ → Fin 3 → X) (σ : ℤ) (i : Fin 3) (e : ℤ) : Prop :=
  f (E (2*e) i) = E (e + al σ i) (i+1) ∧
  f (E (e + al σ i) (i+1)) = E (-e - 2 * ga i + al σ i) (i+1) ∧
  f (E (-e - 2 * ga i + al σ i) (i+1)) = E (-2*e - 4 * ga i) i ∧
  f (E (-2*e - 4 * ga i) i) = E (-e - 2 * ga i + be σ i) (i-1) ∧
  f (E (-e - 2 * ga i + be σ i) (i-1)) = E (e + dl i + be σ i) (i-1) ∧
  f (E (e + dl i + be σ i) (i-1)) = E (2*(e + dl i)) i
theorem Six.fwd {X : Type*} {f : X → X} {E : ℤ → Fin 3 → X} {σ : ℤ} {i : Fin 3} {e : ℤ}
    (h : Six f E σ i e) :
    Reach f (E (2*e) i) (E (e + al σ i) (i+1)) ∧
    Reach f (E (2*e) i) (E (-e - 2 * ga i + al σ i) (i+1)) ∧
    Reach f (E (2*e) i) (E (-2*e - 4 * ga i) i) ∧
    Reach f (E (2*e) i) (E (-e - 2 * ga i + be σ i) (i-1)) ∧
    Reach f (E (2*e) i) (E (e + dl i + be σ i) (i-1)) ∧
    Reach f (E (2*e) i) (E (2*(e + dl i)) i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have r1 := Reach.of_eq h1
  have r2 := r1.tail h2
  have r3 := r2.tail h3
  have r4 := r3.tail h4
  have r5 := r4.tail h5
  exact ⟨r1, r2, r3, r4, r5, r5.tail h6⟩
theorem Six.bwd {X : Type*} {f : X → X} {E : ℤ → Fin 3 → X} {σ : ℤ} {i : Fin 3} {e : ℤ}
    (h : Six f E σ i e) :
    Reach f (E (e + al σ i) (i+1)) (E (2*(e + dl i)) i) ∧
    Reach f (E (-e - 2 * ga i + al σ i) (i+1)) (E (2*(e + dl i)) i) ∧
    Reach f (E (-2*e - 4 * ga i) i) (E (2*(e + dl i)) i) ∧
    Reach f (E (-e - 2 * ga i + be σ i) (i-1)) (E (2*(e + dl i)) i) ∧
    Reach f (E (e + dl i + be σ i) (i-1)) (E (2*(e + dl i)) i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have r5 := Reach.of_eq h6
  have r4 := (Reach.of_eq h5).trans r5
  have r3 := (Reach.of_eq h4).trans r4
  have r2 := (Reach.of_eq h3).trans r3
  exact ⟨(Reach.of_eq h2).trans r2, r2, r3, r4, r5⟩
theorem strand {X : Type*} {f : X → X} {E : ℤ → Fin 3 → X} {σ : ℤ} {i : Fin 3} (a : ℤ) (n : ℕ)
    (h : ∀ m : ℕ, m < n → Six f E σ i (a + m * dl i)) :
    Reach f (E (2*a) i) (E (2*(a + n * dl i)) i) := by
  induction n with
  | zero => simpa using Reach.refl f _
  | succ n ih =>
    have h1 := ih (fun m hm => h m (by omega))
    have h2 := (h n (by omega)).fwd.2.2.2.2.2
    have h3 : a + ((n+1 : ℕ) : ℤ) * dl i = a + n * dl i + dl i := by push_cast; ring
    rw [h3]
    exact h1.trans h2
theorem gen_six (s : ℕ) (σ : ℤ) (i : Fin 3) (e : ℤ) (hH : H i e) (h0 : 0 < e) (h1 : e < 4*s+1)
    (h2 : 0 < e + 2 * ga i) (h3 : e + 2 * ga i < 4*s+1)
    (h4 : 0 < e + dl i) (h5 : e + dl i < 4*s+1)
    (f : Letter s ⊕ Fin 2 → Letter s ⊕ Fin 2) (hf : ∀ a, f (.inl a) = gen s σ i a) :
    Six f (fun z j => .inl (c s z j)) σ i e := by
  rcases f3 i with rfl | rfl | rfl
  · simp only [nm] at hH h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hf]
    · exact stA _ _ e 0 0 rfl h0 h1
    · exact stF _ _ e 0 0 rfl h0.le h1
    · exact stB _ _ (4*s+1 - e - 2 * ga 0) (-1) (-2) rfl
    · exact stD _ _ (4*s+1 - e - 2 * ga 0) (-2) (-1) rfl
    · exact stE _ _ (4*s+1 - e - 2 * ga 0) (-1) 1 rfl
    · exact stC _ _ (e + dl 0) 0 0 rfl
  · simp only [nm] at hH h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hf]
    · exact stA _ _ e 0 0 rfl h0 h1
    · exact stF _ _ e 0 0 rfl h0.le h1
    · exact stB _ _ (4*s+1 - e - 2 * ga 1) (-1) (-2) rfl
    · exact stD _ _ (4*s+1 - e - 2 * ga 1) (-2) (-1) rfl
    · exact stE _ _ (4*s+1 - e - 2 * ga 1) (-1) 1 rfl
    · exact stC _ _ (e + dl 1) 0 0 rfl
  · simp only [nm] at hH h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hf]
    · exact stA _ _ e 0 0 rfl h0 h1
    · exact stF _ _ e 0 0 rfl h0.le h1
    · exact stB _ _ (4*s+1 - e - 2 * ga 2) (-1) (-2) rfl
    · exact stD _ _ (4*s+1 - e - 2 * ga 2) (-2) (-1) rfl
    · exact stE _ _ (4*s+1 - e - 2 * ga 2) (-1) 1 rfl
    · exact stC _ _ (e + dl 2) 0 0 rfl
def Rv (s : ℕ) (σ : ℤ) (i : Fin 3) : Letter s ⊕ Fin 2 → Letter s ⊕ Fin 2
  | .inl a => gen s σ i a
  | .inr k => if k = 0 then .inl (c s (al σ i) (i+1)) else .inl (c s (be σ i) (i-1))
abbrev L (s : ℕ) (z : ℤ) (j : Fin 3) : Letter s ⊕ Fin 2 := .inl (c s z j)
theorem L_eq (s : ℕ) {a b : ℤ} (k : ℤ) (j : Fin 3) (h : a = b + k*(4*s+1)) : L s a j = L s b j :=
  congrArg _ (c_eq s k j h)
theorem rto {s : ℕ} {f : Letter s ⊕ Fin 2 → Letter s ⊕ Fin 2} {x : Letter s ⊕ Fin 2} {a b : ℤ}
    {j : Fin 3} (h : Reach f x (L s a j)) (k : ℤ) (hk : b = a + k*(4*s+1)) :
    Reach f x (L s b j) := by rw [L_eq s k j hk]; exact h
theorem row0_reach (s : ℕ) (hs : 1 ≤ s) (σ : ℤ) (b : Letter s ⊕ Fin 2) (hb : b ≠ L s 0 0) :
    Reach (Rv s σ 0) (.inr 0) b := by
  have six : ∀ e : ℤ, H 0 e → 0 < e → 0 < e + dl 0 → e + dl 0 < 4*s+1 → e < 4*s+1 →
      0 < e + 2 * ga 0 → e + 2 * ga 0 < 4*s+1 → Six (Rv s σ 0) (L s) σ 0 e :=
    fun e h1 h2 h3 h4 h5 h6 h7 => gen_six s σ 0 e h1 h2 h5 h6 h7 h3 h4 _ (fun _ => rfl)
  have s1 : Rv s σ 0 (.inr 0) = (L s 0 1) := rfl
  have s2 : Rv s σ 0 (L s 0 1) = (L s (-2) 1) := stF _ _ 0 0 0 rfl
  have s3 : Rv s σ 0 (L s (-2) 1) = (L s (-4) 0) := stB _ _ (4*s-1) (-1) (-2) rfl
  have s4 : Rv s σ 0 (L s (-4) 0) = (L s (-2-σ) 2) := stD _ _ (4*s-1) (-2) (-1) rfl
  have s5 : Rv s σ 0 (L s (-2-σ) 2) = (L s (2-σ) 2) := stE _ _ (4*s-1) (-1) 1 rfl
  have s6 : Rv s σ 0 (L s (2-σ) 2) = (L s (2*2) 0) := stC _ _ 2 0 0 rfl
  have r1 := Reach.of_eq s1
  have r2 := r1.tail s2
  have r3 := r2.tail s3
  have r4 := r3.tail s4
  have r5 := r4.tail s5
  have r6 := r5.tail s6
  have D : ∀ e : ℤ, e % 2 = 0 → 2 ≤ e → e ≤ 4*s → Reach (Rv s σ 0) (.inr 0) (L s (2*e) 0) := by
    intro e h1 h2 h3
    have h5 := strand (f := Rv s σ 0) (E := L s) (σ := σ) (i := 0) (2) ((e-2)/2).toNat
      (fun m hm => six _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)))
    have h4 : (2 : ℤ) + (((e-2)/2).toNat : ℤ) * dl 0 = e := (by (try simp only [nm]); (first | omega | simp))
    rw [h4] at h5
    exact r6.trans h5
  have t1 : Rv s σ 0 (L s (2*(4*s)) 0) = (L s (4*s) 1) := stA _ _ (4*s) 0 0 rfl
  have t2 : Rv s σ 0 (L s (4*s) 1) = (.inr 1) := stY _ (4*s) 0 rfl
  have t3 : Rv s σ 0 (.inr 1) = (L s (-σ) 2) := rfl
  have w1 := (D (4*s) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).tail t1
  have w2 := w1.tail t2
  have w3 := w2.tail t3
  rcases b with a | k
  · rcases f3 a.2 with hj | hj | hj
    · obtain ⟨n, h0, h1, ha⟩ := exists_c s (0) a
      rw [hj] at ha
      subst ha
      have hn : n ≠ 0 := by
        rintro rfl
        exact hb rfl
      by_cases q0 : n % 4 = 0
      · exact rto (D (n/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q1 : n % 4 = 3
      · exact rto (D ((n+(4*s+1))/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))) (-1) (by (try simp only [nm]); (first | omega | simp))
      by_cases q2 : n % 4 = 2
      · exact rto ((D (4*s+1-(n+4)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (4*s+1-(n+4)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.1) (2) (by (try simp only [nm]); (first | omega | simp))
      by_cases q3 : n = 4*s-3
      · exact rto (r3) (1) (by (try simp only [nm]); (first | omega | simp))
      exact rto ((D ((4*s-3-n)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six ((4*s-3-n)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.1) (1) (by (try simp only [nm]); (first | omega | simp))
    · obtain ⟨n, h0, h1, ha⟩ := exists_c s (0) a
      rw [hj] at ha
      subst ha
      by_cases q0 : n = 0
      · exact rto (r1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q1 : n = 4*s
      · exact rto (w1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q2 : n % 2 = 0
      · exact rto ((D (n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q3 : n = 4*s-1
      · exact rto (r2) (1) (by (try simp only [nm]); (first | omega | simp))
      exact rto ((D (4*s-1-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (4*s-1-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.1) (1) (by (try simp only [nm]); (first | omega | simp))
    · obtain ⟨n, h0, h1, ha⟩ := exists_c s (-σ) a
      rw [hj] at ha
      subst ha
      by_cases q0 : n = 0
      · exact rto (w3) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q1 : n = 2
      · exact rto (r5) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q2 : n % 2 = 0
      · exact rto ((D (n-2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (n-2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.2.2.1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q3 : n = 4*s-1
      · exact rto (r4) (1) (by (try simp only [nm]); (first | omega | simp))
      exact rto ((D (4*s-1-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (4*s-1-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.2.1) (1) (by (try simp only [nm]); (first | omega | simp))
  · have hk : k = 0 ∨ k = 1 := by clear hb; revert k; decide
    rcases hk with rfl | rfl
    · exact .refl _ _
    · exact w2
theorem row1_reach (s : ℕ) (hs : 1 ≤ s) (σ : ℤ) (b : Letter s ⊕ Fin 2) (hb : b ≠ L s 0 1) :
    Reach (Rv s σ 1) (.inr 0) b := by
  have six : ∀ e : ℤ, H 1 e → 0 < e → 0 < e + dl 1 → e + dl 1 < 4*s+1 → e < 4*s+1 →
      0 < e + 2 * ga 1 → e + 2 * ga 1 < 4*s+1 → Six (Rv s σ 1) (L s) σ 1 e :=
    fun e h1 h2 h3 h4 h5 h6 h7 => gen_six s σ 1 e h1 h2 h5 h6 h7 h3 h4 _ (fun _ => rfl)
  have s1 : Rv s σ 1 (.inr 0) = (L s 0 2) := rfl
  have s2 : Rv s σ 1 (L s 0 2) = (L s 2 2) := stF _ _ 0 0 0 rfl
  have s3 : Rv s σ 1 (L s 2 2) = (L s 4 1) := stB _ _ 2 0 0 rfl
  have s4 : Rv s σ 1 (L s 4 1) = (L s 3 0) := stD _ _ 2 0 0 rfl
  have s5 : Rv s σ 1 (L s 3 0) = (L s (-3) 0) := stE _ _ 2 0 0 rfl
  have s6 : Rv s σ 1 (L s (-3) 0) = (L s (2*(4*s-3)) 1) := stC _ _ (4*s-3) (-1) 0 rfl
  have r1 := Reach.of_eq s1
  have r2 := r1.tail s2
  have r3 := r2.tail s3
  have r4 := r3.tail s4
  have r5 := r4.tail s5
  have r6 := r5.tail s6
  have DA : ∀ e : ℤ, e % 4 = 1 → 1 ≤ e → e ≤ 4*s-3 → Reach (Rv s σ 1) (.inr 0) (L s (2*e) 1) := by
    intro e h1 h2 h3
    have h5 := strand (f := Rv s σ 1) (E := L s) (σ := σ) (i := 1) (4*s-3) ((4*s-3-e)/4).toNat
      (fun m hm => six _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)))
    have h4 : (4*s-3 : ℤ) + (((4*s-3-e)/4).toNat : ℤ) * dl 1 = e := (by (try simp only [nm]); (first | omega | simp))
    rw [h4] at h5
    exact r6.trans h5
  have u1 : Rv s σ 1 (L s (2*1) 1) = (L s 1 2) := stA _ _ 1 0 0 rfl
  have u2 : Rv s σ 1 (L s 1 2) = (.inr 1) := stY _ 1 0 rfl
  have u3 : Rv s σ 1 (.inr 1) = (L s 1 0) := rfl
  have u4 : Rv s σ 1 (L s 1 0) = (L s (-1) 0) := stE _ _ 0 0 0 rfl
  have u5 : Rv s σ 1 (L s (-1) 0) = (L s (2*(4*s-1)) 1) := stC _ _ (4*s-1) (-1) 0 rfl
  have w1 := (DA 1 (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).tail u1
  have w2 := w1.tail u2
  have w3 := w2.tail u3
  have w4 := w3.tail u4
  have w5 := w4.tail u5
  have DB : ∀ e : ℤ, e % 4 = 3 → 3 ≤ e → e ≤ 4*s-1 → Reach (Rv s σ 1) (.inr 0) (L s (2*e) 1) := by
    intro e h1 h2 h3
    have h5 := strand (f := Rv s σ 1) (E := L s) (σ := σ) (i := 1) (4*s-1) ((4*s-1-e)/4).toNat
      (fun m hm => six _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)))
    have h4 : (4*s-1 : ℤ) + (((4*s-1-e)/4).toNat : ℤ) * dl 1 = e := (by (try simp only [nm]); (first | omega | simp))
    rw [h4] at h5
    exact w5.trans h5
  have v1 : Rv s σ 1 (L s (2*3) 1) = (L s 3 2) := stA _ _ 3 0 0 rfl
  have v2 : Rv s σ 1 (L s 3 2) = (L s (-1) 2) := stF _ _ 3 0 0 rfl
  have v3 : Rv s σ 1 (L s (-1) 2) = (L s (-2) 1) := stB _ _ (4*s) (-1) (-2) rfl
  have v4 : Rv s σ 1 (L s (-2) 1) = (L s 0 0) := stD _ _ (4*s) (-2) (-1) rfl
  have x1 := (DB 3 (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).tail v1
  have x2 := x1.tail v2
  have x3 := x2.tail v3
  have x4 := x3.tail v4
  have D : ∀ e : ℤ, e % 2 = 1 → 1 ≤ e → e ≤ 4*s-1 → Reach (Rv s σ 1) (.inr 0) (L s (2*e) 1) := by
    intro e h1 h2 h3
    by_cases h : e % 4 = 1
    · exact DA e h h2 (by (try simp only [nm]); (first | omega | simp))
    · exact DB e (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) h3
  rcases b with a | k
  · rcases f3 a.2 with hj | hj | hj
    · obtain ⟨n, h0, h1, ha⟩ := exists_c s (0) a
      rw [hj] at ha
      subst ha
      by_cases q0 : n = 0
      · exact rto (x4) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q1 : n = 1
      · exact rto (w3) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q2 : n = 3
      · exact rto (r4) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q3 : n % 2 = 1
      · exact rto ((D (4*s+4-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (4*s+4-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.2.1) (1) (by (try simp only [nm]); (first | omega | simp))
      by_cases q4 : n = 4*s-2
      · exact rto (r5) (1) (by (try simp only [nm]); (first | omega | simp))
      by_cases q5 : n = 4*s
      · exact rto (w4) (1) (by (try simp only [nm]); (first | omega | simp))
      exact rto ((D (n+3) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (n+3) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.2.2.1) (0) (by (try simp only [nm]); (first | omega | simp))
    · obtain ⟨n, h0, h1, ha⟩ := exists_c s (0) a
      rw [hj] at ha
      subst ha
      have hn : n ≠ 0 := by
        rintro rfl
        exact hb rfl
      by_cases q0 : n = 4
      · exact rto (r3) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q1 : n % 4 = 0
      · exact rto ((D (4*s+3-n/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (4*s+3-n/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.1) (2) (by (try simp only [nm]); (first | omega | simp))
      by_cases q2 : n % 4 = 2
      · exact rto (D (n/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q3 : n % 4 = 1
      · exact rto (D ((n+(4*s+1))/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))) (-1) (by (try simp only [nm]); (first | omega | simp))
      by_cases q4 : n = 4*s-1
      · exact rto (x3) (1) (by (try simp only [nm]); (first | omega | simp))
      exact rto ((D ((4*s+5-n)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six ((4*s+5-n)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.1) (1) (by (try simp only [nm]); (first | omega | simp))
    · obtain ⟨n, h0, h1, ha⟩ := exists_c s (0) a
      rw [hj] at ha
      subst ha
      by_cases q0 : n = 1
      · exact rto (w1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q1 : n = 3
      · exact rto (x1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q2 : n % 2 = 1
      · exact rto ((D (n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q3 : n = 0
      · exact rto (r1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q4 : n = 2
      · exact rto (r2) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q5 : n = 4*s
      · exact rto (x2) (1) (by (try simp only [nm]); (first | omega | simp))
      exact rto ((D (4*s+3-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (4*s+3-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.1) (1) (by (try simp only [nm]); (first | omega | simp))
  · have hk : k = 0 ∨ k = 1 := by clear hb; revert k; decide
    rcases hk with rfl | rfl
    · exact .refl _ _
    · exact w2
theorem row2_reach (s : ℕ) (hs : 1 ≤ s) (σ : ℤ) (b : Letter s ⊕ Fin 2) (hb : b ≠ L s 0 2) :
    Reach (Rv s σ 2) (.inr 0) b := by
  have six : ∀ e : ℤ, H 2 e → 0 < e → 0 < e + dl 2 → e + dl 2 < 4*s+1 → e < 4*s+1 →
      0 < e + 2 * ga 2 → e + 2 * ga 2 < 4*s+1 → Six (Rv s σ 2) (L s) σ 2 e :=
    fun e h1 h2 h3 h4 h5 h6 h7 => gen_six s σ 2 e h1 h2 h5 h6 h7 h3 h4 _ (fun _ => rfl)
  have s1 : Rv s σ 2 (.inr 0) = (L s σ 0) := rfl
  have s2 : Rv s σ 2 (L s σ 0) = (.inr 1) := stY _ 0 0 rfl
  have s3 : Rv s σ 2 (.inr 1) = (L s (-1) 1) := rfl
  have s4 : Rv s σ 2 (L s (-1) 1) = (L s 1 1) := stE _ _ 0 0 0 rfl
  have s5 : Rv s σ 2 (L s 1 1) = (L s (2*2) 2) := stC _ _ 2 0 0 rfl
  have r1 := Reach.of_eq s1
  have r2 := r1.tail s2
  have r3 := r2.tail s3
  have r4 := r3.tail s4
  have r5 := r4.tail s5
  have D : ∀ e : ℤ, e % 2 = 0 → 2 ≤ e → e ≤ 4*s → Reach (Rv s σ 2) (.inr 0) (L s (2*e) 2) := by
    intro e h1 h2 h3
    have h5 := strand (f := Rv s σ 2) (E := L s) (σ := σ) (i := 2) (2) ((e-2)/2).toNat
      (fun m hm => six _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)))
    have h4 : (2 : ℤ) + (((e-2)/2).toNat : ℤ) * dl 2 = e := (by (try simp only [nm]); (first | omega | simp))
    rw [h4] at h5
    exact r5.trans h5
  have t1 : Rv s σ 2 (L s (2*(4*s)) 2) = (L s (4*s+σ) 0) := stA _ _ (4*s) 0 0 rfl
  have t2 : Rv s σ 2 (L s (4*s+σ) 0) = (L s (-4*s+σ) 0) := stF _ _ (4*s) 0 0 rfl
  have t3 : Rv s σ 2 (L s (-4*s+σ) 0) = (L s 2 2) := stB _ _ 1 (-1) 0 rfl
  have t4 : Rv s σ 2 (L s 2 2) = (L s 0 1) := stD _ _ 1 0 0 rfl
  have w1 := (D (4*s) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).tail t1
  have w2 := w1.tail t2
  have w3 := w2.tail t3
  have w4 := w3.tail t4
  rcases b with a | k
  · rcases f3 a.2 with hj | hj | hj
    · obtain ⟨n, h0, h1, ha⟩ := exists_c s (σ) a
      rw [hj] at ha
      subst ha
      by_cases q0 : n = 0
      · exact rto (r1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q1 : n = 4*s
      · exact rto (w1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q2 : n % 2 = 0
      · exact rto ((D (n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q3 : n = 1
      · exact rto (w2) (1) (by (try simp only [nm]); (first | omega | simp))
      exact rto ((D (4*s+1-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (4*s+1-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.1) (1) (by (try simp only [nm]); (first | omega | simp))
    · obtain ⟨n, h0, h1, ha⟩ := exists_c s (0) a
      rw [hj] at ha
      subst ha
      by_cases q0 : n = 1
      · exact rto (r4) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q1 : n % 2 = 1
      · exact rto ((D (n-1) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (n-1) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.2.2.1) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q2 : n = 0
      · exact rto (w4) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q3 : n = 4*s
      · exact rto (r3) (1) (by (try simp only [nm]); (first | omega | simp))
      exact rto ((D (4*s-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (4*s-n) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.2.1) (1) (by (try simp only [nm]); (first | omega | simp))
    · obtain ⟨n, h0, h1, ha⟩ := exists_c s (0) a
      rw [hj] at ha
      subst ha
      have hn : n ≠ 0 := by
        rintro rfl
        exact hb rfl
      by_cases q0 : n = 2
      · exact rto (w3) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q1 : n % 4 = 0
      · exact rto (D (n/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))) (0) (by (try simp only [nm]); (first | omega | simp))
      by_cases q2 : n % 4 = 3
      · exact rto (D ((n+(4*s+1))/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))) (-1) (by (try simp only [nm]); (first | omega | simp))
      by_cases q3 : n % 4 = 2
      · exact rto ((D (4*s+1-n/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six (4*s+1-n/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.1) (2) (by (try simp only [nm]); (first | omega | simp))
      exact rto ((D ((4*s+1-n)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).trans (six ((4*s+1-n)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))).fwd.2.2.1) (1) (by (try simp only [nm]); (first | omega | simp))
  · have hk : k = 0 ∨ k = 1 := by clear hb; revert k; decide
    rcases hk with rfl | rfl
    · exact .refl _ _
    · exact r2
theorem row_close (s : ℕ) (hs : 1 ≤ s) (σ : ℤ) (i : Fin 3) :
    Rv s σ i (L s (-al σ (i-1)) (i-1)) = .inr 0 := by
  rcases f3 i with rfl | rfl | rfl
  · exact stX _ 0 0 rfl
  · exact stX _ (4*s) (-1) rfl
  · exact stX _ 1 0 rfl
theorem row_cycle (s : ℕ) (hs : 1 ≤ s) (σ : ℤ) (i : Fin 3) (a b : Letter s ⊕ Fin 2)
    (ha : a ≠ L s 0 i) (hb : b ≠ L s 0 i) : Reach (Rv s σ i) a b := by
  refine reach_all (S := fun b => b ≠ L s 0 i) ?_ ?_ (row_close s hs σ i) ha hb
  · rcases f3 i with rfl | rfl | rfl
    · exact row0_reach s hs σ
    · exact row1_reach s hs σ
    · exact row2_reach s hs σ
  · intro h
    exact f3b i (congrArg Prod.snd (Sum.inl.inj h))
def Orb (s : ℕ) (σ : ℤ) (i : Fin 3) (d : ℤ) (j : Fin 3) (r : ℤ) (k : Fin 3) : Prop :=
  gen s σ i (c s d j) = .inl (c s r k) ∧
  gen s σ j (c s (r-d) k) = .inl (c s (-d) i) ∧
  gen s σ k (c s (-r) i) = .inl (c s (d-r) j)
theorem Orb.rot {s : ℕ} {σ : ℤ} {i j k : Fin 3} {d r : ℤ} (h : Orb s σ i d j r k) :
    Orb s σ j (r-d) k (-d) i := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, ?_, ?_⟩
  · rw [show -d - (r-d) = -r by ring, show -(r-d) = d-r by ring]; exact h3
  · rw [show - -d = d by ring, show r - d - -d = r by ring]; exact h1
theorem orbW (s : ℕ) (hs : 1 ≤ s) (σ : ℤ) (i : Fin 3) (e : ℤ) (h0 : 0 < e) (h1 : e < 4*s+1)
    (hH : H i e) : Orb s σ i (2*e) i (e + al σ i) (i+1) := by
  rcases f3 i with rfl | rfl | rfl
  · simp only [H0] at hH
    refine ⟨stA _ _ e 0 0 rfl h0 h1, stB _ _ (4*s+1-e) (-1) (-2) rfl, ?_⟩
    exact stE (i := 1) (j := 0) _ _ (4*s+1-e-1) (-1) 1 rfl
  · simp only [H1] at hH
    refine ⟨stA _ _ e 0 0 rfl h0 h1, stB _ _ (4*s+1-e) (-1) (-2) rfl, ?_⟩
    by_cases h : e = 1
    · subst h
      exact stE (i := 2) (j := 1) _ _ 0 0 0 rfl
    · exact stE (i := 2) (j := 1) _ _ (4*s+1-e+1) (-1) 1 rfl
  · simp only [H2] at hH
    refine ⟨stA _ _ e 0 0 rfl h0 h1, stB _ _ (4*s+1-e) (-1) (-2) rfl, ?_⟩
    exact stE (i := 0) (j := 2) _ _ (4*s+1-e) (-1) 1 rfl
theorem orbB (s : ℕ) (hs : 1 ≤ s) (σ : ℤ) (i : Fin 3) (e : ℤ) (h0 : 0 < e) (h1 : e < 4*s+1)
    (hH : H i e) : Orb s σ i (e + be σ i) (i-1) (2*e) i := by
  rcases f3 i with rfl | rfl | rfl
  · simp only [H0] at hH
    refine ⟨stC _ _ e 0 0 rfl h0 h1, ?_, stD _ _ (4*s+1-e) (-2) (-1) rfl⟩
    exact stF (i := 2) (j := 0) _ _ e 0 0 rfl
  · simp only [H1] at hH
    refine ⟨stC _ _ e 0 0 rfl h0 h1, ?_, stD _ _ (4*s+1-e) (-2) (-1) rfl⟩
    exact stF (i := 0) (j := 1) _ _ (e-1) 0 0 rfl
  · simp only [H2] at hH
    refine ⟨stC _ _ e 0 0 rfl h0 h1, ?_, stD _ _ (4*s+1-e) (-2) (-1) rfl⟩
    by_cases h : e = 4*s
    · subst h
      exact stF (i := 1) (j := 2) _ _ 0 1 (-1) rfl
    · exact stF (i := 1) (j := 2) _ _ (e+1) 0 0 rfl
def OrbL (s : ℕ) (σ : ℤ) (i : Fin 3) (a b : Letter s) : Prop :=
  gen s σ i a = .inl b ∧
  gen s σ a.2 (b.1 - a.1, b.2) = .inl (-a.1, i) ∧
  gen s σ b.2 (-b.1, i) = .inl (a.1 - b.1, a.2)
theorem Orb.toL {s : ℕ} {σ : ℤ} {i j k : Fin 3} {d r : ℤ} (h : Orb s σ i d j r k) (z t : ℤ)
    (hz : z = d + t*(4*s+1)) : ∃ b, OrbL s σ i (c s z j) b := by
  rw [c_eq s t j hz]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨c s r k, h1, ?_, ?_⟩
  · simpa only [c, Int.cast_sub, Int.cast_neg] using h2
  · simpa only [c, Int.cast_sub, Int.cast_neg] using h3
theorem f3j (i j : Fin 3) : j = i ∨ j = i+1 ∨ j = i-1 := by revert i j; decide
theorem cover (s : ℕ) (hs : 1 ≤ s) (σ : ℤ) (i : Fin 3) (a : Letter s) (ha : a ≠ c s 0 i) :
    (∃ b, OrbL s σ i a b) ∨ a = c s (-al σ (i-1)) (i-1) ∨ a = c s (-be σ (i+1)) (i+1) := by
  have hj : a.2 = i ∨ a.2 = i+1 ∨ a.2 = i-1 := by
    exact f3j i a.2
  rcases hj with hj | hj | hj
  · obtain ⟨n, h0, h1, hn⟩ := exists_c s 0 a
    rw [hj] at hn
    subst hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact ha rfl
    left
    obtain ⟨e, t, he0, he1, het⟩ : ∃ e t : ℤ, 0 < e ∧ e < 4*s+1 ∧ n = 2*e + t*(4*s+1) := by
      by_cases h : n % 2 = 0
      · exact ⟨n/2, 0, by omega, by omega, by omega⟩
      · exact ⟨(n+(4*s+1))/2, -1, by omega, by omega, by omega⟩
    by_cases hH : H i e
    · exact (orbW s hs σ i e he0 he1 hH).toL _ t (by rw [het]; ring)
    · have hH' : H i (4*s+1-e) := by
        rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at hH ⊢ <;> omega
      have h := (orbB s hs σ i (4*s+1-e) (by omega) (by omega) hH').rot.rot
      exact h.toL _ (t+2) (by rw [het]; ring)
  · obtain ⟨n, h0, h1, hn⟩ := exists_c s (al σ i) a
    rw [hj] at hn
    subst hn
    by_cases q : n ≠ 0 ∧ ¬ H i n
    · left
      have hH' : H i (4*s+1-n) := by
        rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q ⊢ <;> omega
      exact (orbW s hs σ i (4*s+1-n) (by omega) (by omega) hH').rot.toL _ 1 (by ring)
    · by_cases q2 : n + ga i = 0 ∨ n + ga i = 4*s+1
      · right; right
        rcases q2 with q2 | q2
        · refine c_eq s 0 _ ?_
          rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q2 ⊢ <;> omega
        · refine c_eq s 1 _ ?_
          rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q2 ⊢ <;> omega
      · left
        obtain ⟨g, t, hg, hg0, hg1, hgt⟩ : ∃ g t : ℤ, H (i+1) g ∧ 0 < g ∧ g < 4*s+1 ∧
            n = g - ga i + t*(4*s+1) := by
          by_cases q3 : 0 < n + ga i
          · refine ⟨n + ga i, 0, ?_, q3, ?_, by ring⟩
            · rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q q2 q3 ⊢ <;> omega
            · rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q q2 q3 ⊢ <;> omega
          · refine ⟨4*s+1 + n + ga i, -1, ?_, ?_, ?_, by ring⟩
            · rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q q2 q3 ⊢ <;> omega
            · rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q q2 q3 ⊢ <;> omega
            · rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q q2 q3 ⊢ <;> omega
        have h := (orbB s hs σ (i+1) g hg0 hg1 hg).rot
        rw [show i + 1 - 1 = i from add_sub_cancel_right i 1] at h
        refine h.toL _ t ?_
        rw [hgt]
        rcases f3 i with rfl | rfl | rfl <;> simp only [nm] <;> ring
  · obtain ⟨n, h0, h1, hn⟩ := exists_c s (be σ i) a
    rw [hj] at hn
    subst hn
    by_cases q : n ≠ 0 ∧ H i n
    · left
      exact (orbB s hs σ i n (by omega) h1 q.2).toL _ 0 (by ring)
    · by_cases q2 : n + ga (i-1) = 0 ∨ n + ga (i-1) = 4*s+1
      · right; left
        rcases q2 with q2 | q2
        · refine c_eq s 0 _ ?_
          rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q2 ⊢ <;> omega
        · refine c_eq s 1 _ ?_
          rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q2 ⊢ <;> omega
      · left
        obtain ⟨g, t, hg, hg0, hg1, hgt⟩ : ∃ g t : ℤ, H (i-1) g ∧ 0 < g ∧ g < 4*s+1 ∧
            n = -g - ga (i-1) + t*(4*s+1) := by
          by_cases q3 : 0 < -n - ga (i-1)
          · refine ⟨-n - ga (i-1), 0, ?_, q3, ?_, by ring⟩
            · rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q q2 q3 ⊢ <;> omega
            · rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q q2 q3 ⊢ <;> omega
          · refine ⟨4*s+1-n - ga (i-1), 1, ?_, ?_, ?_, by ring⟩
            · rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q q2 q3 ⊢ <;> omega
            · rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q q2 q3 ⊢ <;> omega
            · rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at q q2 q3 ⊢ <;> omega
        have h := (orbW s hs σ (i-1) g hg0 hg1 hg).rot.rot
        rw [show i - 1 + 1 = i from sub_add_cancel i 1] at h
        refine h.toL _ t ?_
        rw [hgt]
        rcases f3 i with rfl | rfl | rfl <;> simp only [nm] <;> ring
theorem linkX (s : ℕ) (hs : 1 ≤ s) (σ : ℤ) (i : Fin 3) :
    gen s σ i (c s (-al σ (i-1)) (i-1)) = .inr 0 := row_close s hs σ i
theorem linkY (s : ℕ) (hs : 1 ≤ s) (σ : ℤ) (i : Fin 3) :
    gen s σ i (c s (-be σ (i+1)) (i+1)) = .inr 1 := by
  rcases f3 i with rfl | rfl | rfl
  · exact stY _ (4*s) (-1) rfl
  · exact stY _ 1 0 rfl
  · exact stY _ 0 0 rfl
theorem two_mul_ne (s : ℕ) (e : ℤ) (h0 : 0 < e) (h1 : e < 4*s+1) (i : Fin 3) :
    c s (2*e) i ≠ c s 0 i := by
  intro h
  have h2 : ((2*e : ℤ) : ZMod (4*s+1)) = 0 := by simpa [c] using congrArg Prod.fst h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  obtain ⟨k, hk⟩ := h2
  push_cast at hk
  have k0 : 0 < k := by nlinarith
  have k1 : k < 2 := by nlinarith
  have : k = 1 := by omega
  subst this
  omega
theorem gen_ne (s : ℕ) (σ : ℤ) (i : Fin 3) (a : Letter s) : gen s σ i a ≠ .inl (c s 0 i) := by
  have hj : a.2 = i ∨ a.2 = i+1 ∨ a.2 = i-1 := by
    exact f3j i a.2
  have h1 : ∀ z, (Sum.inl (c s z (i+1)) : Letter s ⊕ Fin 2) ≠ .inl (c s 0 i) := fun z h =>
    f3a i (congrArg Prod.snd (Sum.inl.inj h))
  have h2 : ∀ z, (Sum.inl (c s z (i-1)) : Letter s ⊕ Fin 2) ≠ .inl (c s 0 i) := fun z h =>
    f3b i (congrArg Prod.snd (Sum.inl.inj h))
  rcases hj with hj | hj | hj
  · unfold gen
    rw [if_pos hj]
    unfold gA
    split_ifs
    · exact h1 _
    · exact h2 _
  · obtain ⟨n, h0, h3, hn⟩ := exists_c s (al σ i) a
    rw [hj] at hn
    subst hn
    rw [gen_up s σ i n h0 h3]
    unfold gB
    split_ifs with q
    · exact fun h => two_mul_ne s n (by omega) h3 i (Sum.inl.inj h)
    · simp
    · exact h1 _
  · obtain ⟨n, h0, h3, hn⟩ := exists_c s (be σ i) a
    rw [hj] at hn
    subst hn
    rw [gen_dn s σ i n h0 h3]
    unfold gC
    split_ifs with q
    · exact fun h => two_mul_ne s n (by omega) h3 i (Sum.inl.inj h)
    · simp
    · exact h2 _
def sh (s : ℕ) (g : ZMod (4*s+1)) : Letter s ⊕ Fin 2 → Letter s ⊕ Fin 2
  | .inl a => .inl (g + a.1, a.2)
  | .inr k => .inr k
def N2 (s : ℕ) : Letter s ⊕ Fin 2 → Letter s ⊕ Fin 2 → Letter s ⊕ Fin 2
  | .inl u, v => sh s u.1 (Rv s 1 u.2 (sh s (-u.1) v))
  | .inr k, .inl u =>
      if k = 0 then .inl (u.1 + (c s (-al 1 (u.2-1)) 0).1, u.2-1)
      else .inl (u.1 + (c s (-be 1 (u.2+1)) 0).1, u.2+1)
  | .inr _, .inr _ => .inl (0, 0)
def fold (s : ℕ) (i : Fin 3) : Letter s ⊕ Fin 2 → Letter s
  | .inl a => a
  | .inr k => if k = 0 then c s (al 0 i) (i+1) else c s (be 0 i) (i-1)
def N0 (s : ℕ) (u v : Letter s) : Letter s :=
  (u.1 + (fold s u.2 (gen s 0 u.2 (v.1 - u.1, v.2))).1,
    (fold s u.2 (gen s 0 u.2 (v.1 - u.1, v.2))).2)
theorem c_add (s : ℕ) (u : Letter s) (h : Letter s) (e : (h.1 - u.1, h.2) = c s 0 u.2) : h = u := by
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  simp only [c, Int.cast_zero] at h1 h2
  exact Prod.ext (sub_eq_zero.1 h1) h2
theorem N0_ne (s : ℕ) (u v : Letter s) : N0 s u v ≠ u := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [N0] at h1 h2
  rcases hg : gen s 0 u.2 (v.1 - u.1, v.2) with a | k
  · rw [hg] at h1 h2
    apply gen_ne s 0 u.2 (v.1 - u.1, v.2)
    rw [hg]
    congr 1
    refine Prod.ext ?_ h2
    simpa [c, fold] using h1
  · rw [hg] at h2
    simp only [fold] at h2
    split_ifs at h2
    · exact f3a _ h2
    · exact f3b _ h2
theorem q1 (i : Fin 3) : i + 1 = i - 1 - 1 := by revert i; decide
theorem q2 (i : Fin 3) : i - 1 + 1 = i := by revert i; decide
theorem q3 (i : Fin 3) : i + 1 + 1 = i - 1 := by revert i; decide
theorem q4 (i : Fin 3) : i + 1 - 1 = i := by revert i; decide
theorem bsum (i : Fin 3) : be 0 i + be 0 (i+1) + be 0 (i-1) = 0 := by revert i; decide
theorem lkX (s : ℕ) (hs : 1 ≤ s) (i j : Fin 3) (hj : j = i-1) (z : ZMod (4*s+1)) (hz : z = 0) :
    fold s i (gen s 0 i (z, j)) = (0, i+1) := by
  subst hj hz
  have h := linkX s hs 0 i
  rw [show c s (-al 0 (i-1)) (i-1) = (0, i-1) by simp [c, al]] at h
  rw [h]
  simp [fold, c, al]
theorem lkY (s : ℕ) (hs : 1 ≤ s) (i j : Fin 3) (hj : j = i+1) (z : ZMod (4*s+1))
    (hz : z = -((be 0 (i+1) : ℤ) : ZMod (4*s+1))) :
    fold s i (gen s 0 i (z, j)) = (((be 0 i : ℤ) : ZMod (4*s+1)), i-1) := by
  subst hj hz
  have h := linkY s hs 0 i
  rw [show c s (-be 0 (i+1)) (i+1) = (-((be 0 (i+1) : ℤ) : ZMod (4*s+1)), i+1) by simp [c]] at h
  rw [h]
  simp [fold, c]
theorem N0_tri (s : ℕ) (hs : 1 ≤ s) (u v : Letter s) (huv : v ≠ u) :
    N0 s v (N0 s u v) = u ∧ N0 s (N0 s u v) u = v := by
  obtain ⟨g, i⟩ := u
  obtain ⟨h, j⟩ := v
  obtain ⟨d, rfl⟩ : ∃ d, h = g + d := ⟨h - g, by ring⟩
  have hd : ((g + d - g, j) : Letter s) = (d, j) := by rw [add_sub_cancel_left]
  have ha : ((d, j) : Letter s) ≠ c s 0 i := by
    intro e
    exact huv (c_add s (g, i) (g + d, j) (hd.trans e))
  have key : ∀ (r : ZMod (4*s+1)) (k : Fin 3), fold s i (gen s 0 i (d, j)) = (r, k) →
      fold s j (gen s 0 j (r - d, k)) = (-d, i) → fold s k (gen s 0 k (-r, i)) = (d - r, j) →
      N0 s (g + d, j) (N0 s (g, i) (g + d, j)) = (g, i) ∧
      N0 s (N0 s (g, i) (g + d, j)) (g, i) = (g + d, j) := by
    intro r k h1 h2 h3
    have e1 : N0 s (g, i) (g + d, j) = (g + r, k) := by
      simp only [N0, hd, h1]
    rw [e1]
    constructor
    · simp only [N0]
      rw [show g + r - (g + d) = r - d by ring, h2]
      exact Prod.ext (by ring) rfl
    · simp only [N0]
      rw [show g - (g + r) = -r by ring, h3]
      exact Prod.ext (by ring) rfl
  rcases cover s hs 0 i (d, j) ha with ⟨b, h1, h2, h3⟩ | hx | hy
  · exact key b.1 b.2 (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl)
  · simp only [Prod.ext_iff, c] at hx
    obtain ⟨hd0, rfl⟩ := hx
    have hd1 : d = 0 := by rw [hd0]; simp [al]
    refine key 0 (i+1) ?_ ?_ ?_
    · rw [lkX s hs i (i-1) rfl d hd1]
    · rw [lkX s hs (i-1) (i+1) (q1 i) _ (by rw [hd1]; ring), q2 i, hd1, neg_zero]
    · rw [lkX s hs (i+1) i (q4 i).symm _ (by ring), q3 i, hd1, sub_zero]
  · simp only [Prod.ext_iff, c] at hy
    obtain ⟨hd0, rfl⟩ := hy
    have hb : ((be 0 i : ℤ) : ZMod (4*s+1)) + ((be 0 (i+1) : ℤ) : ZMod (4*s+1)) +
        ((be 0 (i-1) : ℤ) : ZMod (4*s+1)) = 0 := by
      rw [← Int.cast_add, ← Int.cast_add, bsum i, Int.cast_zero]
    push_cast at hd0
    refine key ((be 0 i : ℤ) : ZMod (4*s+1)) (i-1) ?_ ?_ ?_
    · rw [lkY s hs i (i+1) rfl d hd0]
    · rw [lkY s hs (i+1) (i-1) (q3 i).symm _ (by rw [q3 i, hd0]; linear_combination hb), q4 i, hd0,
        neg_neg]
    · rw [lkY s hs (i-1) i (q2 i).symm _ (by rw [q2 i]), ← q1 i, hd0]
      exact Prod.ext (by linear_combination hb) rfl
theorem N0_cyc (s : ℕ) (hs : 1 ≤ s) (u v w : Letter s) (hv : u ≠ v) (hw : u ≠ w) :
    Reach (N0 s u) v w := by
  obtain ⟨g, i⟩ := u
  let φ : Letter s ⊕ Fin 2 → Letter s := fun a => (g + (fold s i a).1, (fold s i a).2)
  have hφ : ∀ a, Reach (N0 s (g, i)) (φ a) (φ (Rv s 0 i a)) := by
    rintro (a | k)
    · refine .of_eq ?_
      simp only [φ, N0, fold, add_sub_cancel_left]
      rfl
    · have : φ (Rv s 0 i (.inr k)) = φ (.inr k) := by
        simp only [φ, Rv, fold]
        split_ifs <;> rfl
      rw [this]
      exact .refl _ _
  have hl : ∀ v : Letter s, (g, i) ≠ v → (Sum.inl (v.1 - g, v.2) : Letter s ⊕ Fin 2) ≠ L s 0 i :=
    fun v hv h => hv (c_add s (g, i) v (Sum.inl.inj h)).symm
  have h := (row_cycle s hs 0 i _ _ (hl v hv) (hl w hw)).map φ hφ
  have e : ∀ v : Letter s, φ (.inl (v.1 - g, v.2)) = v := fun v => Prod.ext (by simp [φ, fold]) rfl
  rwa [e, e] at h
theorem N0_card (s : ℕ) : Fintype.card (Letter s) = 12*s+3 := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; ring
theorem N0_all (s : ℕ) (hs : 1 ≤ s) :
    (∀ u v, u ≠ v → N0 s u v ≠ u) ∧
    (∀ u v w, u ≠ v → u ≠ w → N0 s u v = N0 s u w → v = w) ∧
    (∀ u v w, u ≠ v → u ≠ w → ∃ k : ℕ, (N0 s u)^[k] v = w) ∧
    (∀ u v, u ≠ v → N0 s (N0 s v u) v = u ∧ N0 s u (N0 s v u) = v) := by
  refine ⟨fun u v _ => N0_ne s u v, ?_, fun u v w => N0_cyc s hs u v w, ?_⟩
  · intro u v w h1 h2 h
    rw [← (N0_tri s hs u v h1.symm).2, h, (N0_tri s hs u w h2.symm).2]
  · intro u v h
    exact ⟨(N0_tri s hs v u h).2, (N0_tri s hs v u h).1⟩
theorem N2_inl (s : ℕ) (g : ZMod (4*s+1)) (i : Fin 3) (a : Letter s ⊕ Fin 2) :
    N2 s (.inl (g, i)) (sh s g a) = sh s g (Rv s 1 i a) := by
  rcases a with a | k <;> simp [N2, sh]
theorem N2_ne (s : ℕ) (u v : Letter s ⊕ Fin 2) : N2 s u v ≠ u := by
  rcases u with ⟨g, i⟩ | k
  · obtain ⟨a, rfl⟩ : ∃ a, v = sh s g a := ⟨sh s (-g) v, by rcases v with v | k <;> simp [sh]⟩
    rw [N2_inl]
    have h : Rv s 1 i a ≠ .inl (c s 0 i) := by
      rcases a with a | k
      · exact gen_ne s 1 i a
      · simp only [Rv]
        split_ifs
        · exact fun h => f3a i (congrArg Prod.snd (Sum.inl.inj h))
        · exact fun h => f3b i (congrArg Prod.snd (Sum.inl.inj h))
    rcases h1 : Rv s 1 i a with b | k
    · rw [h1] at h
      intro h2
      apply h
      have h3 := Sum.inl.inj h2
      have h4 := congrArg Prod.fst h3
      have h5 := congrArg Prod.snd h3
      simp only at h4 h5
      congr 1
      exact Prod.ext (by simpa [c] using h4) h5
    · simp [sh]
  · rcases v with v | l
    · simp only [N2]
      split_ifs <;> simp
    · simp [N2]
theorem N2_tri (s : ℕ) (hs : 1 ≤ s) (u v : Letter s ⊕ Fin 2) (huv : v ≠ u)
    (hx : ¬ ∃ k l, u = .inr k ∧ v = .inr l) :
    N2 s v (N2 s u v) = u ∧ N2 s (N2 s u v) u = v := by
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have vx : ∀ (g : ZMod (4*s+1)) (i j : Fin 3) (z : ZMod (4*s+1)), j = i-1 →
      z = g - ((al 1 (i-1) : ℤ) : ZMod (4*s+1)) → N2 s (.inl (g, i)) (.inl (z, j)) = .inr 0 := by
    rintro g i _ _ rfl rfl
    have h := N2_inl s g i (.inl (c s (-al 1 (i-1)) (i-1)))
    rw [show Rv s 1 i (.inl (c s (-al 1 (i-1)) (i-1))) = .inr 0 from linkX s hs 1 i] at h
    simpa [sh, c, sub_eq_add_neg] using h
  have vy : ∀ (g : ZMod (4*s+1)) (i j : Fin 3) (z : ZMod (4*s+1)), j = i+1 →
      z = g - ((be 1 (i+1) : ℤ) : ZMod (4*s+1)) → N2 s (.inl (g, i)) (.inl (z, j)) = .inr 1 := by
    rintro g i _ _ rfl rfl
    have h := N2_inl s g i (.inl (c s (-be 1 (i+1)) (i+1)))
    rw [show Rv s 1 i (.inl (c s (-be 1 (i+1)) (i+1))) = .inr 1 from linkY s hs 1 i] at h
    simpa [sh, c, sub_eq_add_neg] using h
  have wx : ∀ (g : ZMod (4*s+1)) (i : Fin 3), N2 s (.inl (g, i)) (.inr 0) =
      .inl (g + ((al 1 i : ℤ) : ZMod (4*s+1)), i+1) := fun g i => rfl
  have wy : ∀ (g : ZMod (4*s+1)) (i : Fin 3), N2 s (.inl (g, i)) (.inr 1) =
      .inl (g + ((be 1 i : ℤ) : ZMod (4*s+1)), i-1) := fun g i => rfl
  have xx : ∀ (g : ZMod (4*s+1)) (i : Fin 3), N2 s (.inr 0) (.inl (g, i)) =
      .inl (g - ((al 1 (i-1) : ℤ) : ZMod (4*s+1)), i-1) := fun g i => by simp [N2, c, sub_eq_add_neg]
  have yy : ∀ (g : ZMod (4*s+1)) (i : Fin 3), N2 s (.inr 1) (.inl (g, i)) =
      .inl (g - ((be 1 (i+1) : ℤ) : ZMod (4*s+1)), i+1) := fun g i => by
        simp [N2, c, sub_eq_add_neg]
  rcases u with ⟨g, i⟩ | k
  · rcases v with ⟨h, j⟩ | k
    · obtain ⟨d, rfl⟩ : ∃ d, h = g + d := ⟨h - g, by ring⟩
      have ha : ((d, j) : Letter s) ≠ c s 0 i := by
        intro e
        have hd : ((g + d - g, j) : Letter s) = (d, j) := by rw [add_sub_cancel_left]
        exact huv (congrArg _ (c_add s (g, i) (g + d, j) (hd.trans e)))
      rcases cover s hs 1 i (d, j) ha with ⟨⟨r, k⟩, h1, h2, h3⟩ | h1 | h1
      · simp only at h2 h3
        have e1 : N2 s (.inl (g, i)) (.inl (g + d, j)) = .inl (g + r, k) :=
          (N2_inl s g i (.inl (d, j))).trans (congrArg (sh s g) h1)
        rw [e1]
        constructor
        · have h := (N2_inl s (g+d) j (.inl (r - d, k))).trans (congrArg (sh s (g+d)) h2)
          simpa [sh] using h
        · have h := (N2_inl s (g+r) k (.inl (-r, i))).trans (congrArg (sh s (g+r)) h3)
          simpa [sh] using h
      · simp only [Prod.ext_iff, c] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [vx g i (i-1) _ rfl (by push_cast; ring), wx, xx, q2 i]
        push_cast
        exact ⟨by rw [neg_add_cancel_right], by rw [sub_eq_add_neg]⟩
      · simp only [Prod.ext_iff, c] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [vy g i (i+1) _ rfl (by push_cast; ring), wy, yy, q4 i]
        push_cast
        exact ⟨by rw [neg_add_cancel_right], by rw [sub_eq_add_neg]⟩
    · rcases two k with rfl | rfl
      · rw [wx, xx, q4 i, add_sub_cancel_right]
        exact ⟨rfl, vx _ _ _ _ (q4 i).symm (by rw [q4 i]; ring)⟩
      · rw [wy, yy, q2 i, add_sub_cancel_right]
        exact ⟨rfl, vy _ _ _ _ (q2 i).symm (by rw [q2 i]; ring)⟩
  · rcases v with ⟨h, j⟩ | l
    · rcases two k with rfl | rfl
      · rw [xx, wx, q2 j, sub_add_cancel]
        exact ⟨vx _ _ _ _ rfl rfl, rfl⟩
      · rw [yy, wy, q4 j, sub_add_cancel]
        exact ⟨vy _ _ _ _ rfl rfl, rfl⟩
    · exact absurd ⟨k, l, rfl, rfl⟩ hx
theorem N2_cyc_inl (s : ℕ) (hs : 1 ≤ s) (u : Letter s) (v w : Letter s ⊕ Fin 2)
    (hv : .inl u ≠ v) (hw : .inl u ≠ w) : Reach (N2 s (.inl u)) v w := by
  obtain ⟨g, i⟩ := u
  have hl : ∀ v : Letter s ⊕ Fin 2, .inl (g, i) ≠ v → ∃ a, a ≠ L s 0 i ∧ sh s g a = v := by
    intro v hv
    refine ⟨sh s (-g) v, ?_, by rcases v with v | k <;> simp [sh]⟩
    rintro h
    rcases v with v | k
    · have h1 := Sum.inl.inj h
      exact hv (congrArg _ (c_add s (g, i) v (by rw [← h1]; simp [sub_eq_add_neg, add_comm])).symm)
    · simp [sh] at h
  obtain ⟨a, ha, rfl⟩ := hl v hv
  obtain ⟨b, hb, rfl⟩ := hl w hw
  exact (row_cycle s hs 1 i a b ha hb).map (sh s g) (fun a => .of_eq (N2_inl s g i a))
theorem N2_x (s : ℕ) (g : ZMod (4*s+1)) (i : Fin 3) : N2 s (.inr 0) (.inl (g, i)) =
    .inl (g - ((al 1 (i-1) : ℤ) : ZMod (4*s+1)), i-1) := by simp [N2, c, sub_eq_add_neg]
theorem N2_y (s : ℕ) (g : ZMod (4*s+1)) (i : Fin 3) : N2 s (.inr 1) (.inl (g, i)) =
    .inl (g - ((be 1 (i+1) : ℤ) : ZMod (4*s+1)), i+1) := by simp [N2, c, sub_eq_add_neg]
theorem N2_cyc_inr (s : ℕ) (k : Fin 2) (v w : Letter s) :
    Reach (N2 s (.inr k)) (.inl v) (.inl w) := by
  have two : k = 0 ∨ k = 1 := by revert k; decide
  rcases two with rfl | rfl
  · have a0 : ∀ g, N2 s (.inr 0) (.inl (g, 0)) = .inl (g - 1, 2) := fun g => by
      rw [N2_x]; simp only [m01, al2, Int.cast_one]
    have a2 : ∀ g, N2 s (.inr 0) (.inl (g, 2)) = .inl (g, 1) := fun g => by
      rw [N2_x]; simp [m21, al1]
    have a1 : ∀ g, N2 s (.inr 0) (.inl (g, 1)) = .inl (g, 0) := fun g => by
      rw [N2_x]; simp [m11, al0]
    have r : ∀ n : ℕ, Reach (N2 s (.inr 0)) (.inl (0, 0)) (.inl (-(n : ZMod (4*s+1)), 0)) := by
      intro n
      induction n with
      | zero => simpa using Reach.refl _ _
      | succ n ih =>
        refine (((ih.tail (a0 _)).tail (a2 _)).tail (a1 _)).trans ?_
        rw [show -((n+1 : ℕ) : ZMod (4*s+1)) = -(n : ZMod (4*s+1)) - 1 by push_cast; ring]
        exact .refl _ _
    have r0 : ∀ g, Reach (N2 s (.inr 0)) (.inl (0, 0)) (.inl (g, 0)) := fun g => by
      have h := r (-g).val
      rwa [ZMod.natCast_zmod_val, neg_neg] at h
    have r2 : ∀ g, Reach (N2 s (.inr 0)) (.inl (0, 0)) (.inl (g, 2)) := fun g => by
      have h := (r0 (g+1)).tail (a0 _)
      rwa [add_sub_cancel_right] at h
    have r1 : ∀ g, Reach (N2 s (.inr 0)) (.inl (0, 0)) (.inl (g, 1)) := fun g => (r2 g).tail (a2 g)
    refine reach_all (S := fun b => ∃ w : Letter s, b = .inl w) ?_ ⟨(0, 1), rfl⟩ (a1 0) ⟨v, rfl⟩ ⟨w, rfl⟩
    rintro _ ⟨⟨g, i⟩, rfl⟩
    rcases f3 i with rfl | rfl | rfl
    exacts [r0 g, r1 g, r2 g]
  · have a0 : ∀ g, N2 s (.inr 1) (.inl (g, 0)) = .inl (g - 1, 1) := fun g => by
      rw [N2_y]; simp [p01, be1]
    have a1 : ∀ g, N2 s (.inr 1) (.inl (g, 1)) = .inl (g + 1, 2) := fun g => by
      rw [N2_y]; simp [p11, be2]
    have a2 : ∀ g, N2 s (.inr 1) (.inl (g, 2)) = .inl (g + 1, 0) := fun g => by
      rw [N2_y]; simp [p21, be0]
    have r : ∀ n : ℕ, Reach (N2 s (.inr 1)) (.inl (0, 0)) (.inl ((n : ZMod (4*s+1)), 0)) := by
      intro n
      induction n with
      | zero => simpa using Reach.refl _ _
      | succ n ih =>
        refine (((ih.tail (a0 _)).tail (a1 _)).tail (a2 _)).trans ?_
        rw [show ((n+1 : ℕ) : ZMod (4*s+1)) = (n : ZMod (4*s+1)) - 1 + 1 + 1 by push_cast; ring]
        exact .refl _ _
    have r0 : ∀ g, Reach (N2 s (.inr 1)) (.inl (0, 0)) (.inl (g, 0)) := fun g => by
      have h := r g.val
      rwa [ZMod.natCast_zmod_val] at h
    have r1 : ∀ g, Reach (N2 s (.inr 1)) (.inl (0, 0)) (.inl (g, 1)) := fun g => by
      have h := (r0 (g+1)).tail (a0 _)
      rwa [add_sub_cancel_right] at h
    have r2 : ∀ g, Reach (N2 s (.inr 1)) (.inl (0, 0)) (.inl (g, 2)) := fun g => by
      have h := (r1 (g-1)).tail (a1 _)
      rwa [sub_add_cancel] at h
    refine reach_all (S := fun b => ∃ w : Letter s, b = .inl w) ?_ ⟨(-1, 2), rfl⟩
      ((a2 (-1)).trans (by rw [neg_add_cancel])) ⟨v, rfl⟩ ⟨w, rfl⟩
    rintro _ ⟨⟨g, i⟩, rfl⟩
    rcases f3 i with rfl | rfl | rfl
    exacts [r0 g, r1 g, r2 g]
theorem N2_card (s : ℕ) : Fintype.card (Letter s ⊕ Fin 2) = 12*s+5 := by
  rw [Fintype.card_sum, N0_card, Fintype.card_fin]
def Adj2 (s : ℕ) (u v : Letter s ⊕ Fin 2) : Prop := u ≠ v ∧ ¬ ∃ k l, u = .inr k ∧ v = .inr l
theorem N2_all (s : ℕ) (hs : 1 ≤ s) :
    (∀ u v, N2 s u v ≠ u) ∧
    (∀ u v w, Adj2 s u v → Adj2 s u w → N2 s u v = N2 s u w → v = w) ∧
    (∀ u v w, Adj2 s u v → Adj2 s u w → ∃ k : ℕ, (N2 s u)^[k] v = w) ∧
    (∀ u v, Adj2 s u v → N2 s (N2 s v u) v = u ∧ N2 s u (N2 s v u) = v) := by
  refine ⟨N2_ne s, ?_, ?_, ?_⟩
  · intro u v w h1 h2 h
    rw [← (N2_tri s hs u v h1.1.symm h1.2).2, h, (N2_tri s hs u w h2.1.symm h2.2).2]
  · rintro (u | k) v w h1 h2
    · exact N2_cyc_inl s hs u v w h1.1 h2.1
    · rcases v with v | l
      · rcases w with w | l
        · exact N2_cyc_inr s k v w
        · exact absurd ⟨k, l, rfl, rfl⟩ h2.2
      · exact absurd ⟨k, l, rfl, rfl⟩ h1.2
  · intro u v h
    have h' : ¬ ∃ k l, v = .inr k ∧ u = .inr l := fun ⟨k, l, a, b⟩ => h.2 ⟨l, k, b, a⟩
    exact ⟨(N2_tri s hs v u h.1 h').2, (N2_tri s hs v u h.1 h').1⟩
theorem N0_count (s : ℕ) (hs : 1 ≤ s) : 3*(2 + (12*s+3)*((12*s+3)-1)/2) ≤
    3*(2*OMA.S_mo_106746.completeGenus (12*s+3) + (12*s+3)) + (12*s+3)*((12*s+3)-1) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t+1 := ⟨s-1, by omega⟩
  have h1 : (12*(t+1)+3)*((12*(t+1)+3)-1)/2 = (12*t+15)*(6*t+7) := by
    rw [show (12*(t+1)+3)-1 = 2*(6*t+7) by omega]
    apply Nat.div_eq_of_eq_mul_right (by norm_num)
    ring
  have h2 : OMA.S_mo_106746.completeGenus (12*(t+1)+3) = (t+1)*(12*t+11) := by
    unfold OMA.S_mo_106746.completeGenus
    rw [show 12*(t+1)+3-3 = 12*(t+1) by omega, show 12*(t+1)+3-4 = 12*t+11 by omega]
    rw [show 12*(t+1)*(12*t+11)+11 = 11 + 12*((t+1)*(12*t+11)) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
    norm_num
  rw [h1, h2, show (12*(t+1)+3)-1 = 2*(6*t+7) by omega]
  nlinarith
abbrev Code (v : ℕ) := (ℤ × Fin 3) ⊕ Fin v
def emb (s v : ℕ) : Code v → Letter s ⊕ Fin v
  | .inl a => .inl (c s a.1 a.2)
  | .inr k => .inr k
def blk (σ : ℤ) (i : Fin 3) (e : ℤ) (a : ℤ × Fin 3) : Prop :=
  a = (2*e, i) ∨ a = (e + al σ i, i+1) ∨ a = (-e - 2 * ga i + al σ i, i+1) ∨
  a = (-2*e - 4 * ga i, i) ∨ a = (-e - 2 * ga i + be σ i, i-1) ∨ a = (e + dl i + be σ i, i-1)
instance (σ : ℤ) (i : Fin 3) (e : ℤ) (a : ℤ × Fin 3) : Decidable (blk σ i e a) := by
  unfold blk; infer_instance
def GenOn (s v : ℕ) (σ : ℤ) (i : Fin 3) (K : ℤ) (f : Letter s ⊕ Fin v → Letter s ⊕ Fin v) : Prop :=
  ∀ e : ℤ, H i e → K ≤ e → e ≤ 4*s+1-K → ∀ a, blk σ i e a →
    ∀ b, gen s σ i (c s a.1 a.2) = .inl b → f (.inl (c s a.1 a.2)) = .inl b
theorem GenOn.six {s v : ℕ} {σ : ℤ} {i : Fin 3} {K : ℤ} {f : Letter s ⊕ Fin v → Letter s ⊕ Fin v}
    (h : GenOn s v σ i K f) (hK : 5 ≤ K) (e : ℤ) (hH : H i e) (h0 : K ≤ e) (h1 : e ≤ 4*s+1-K) :
    Six f (fun z j => .inl (c s z j)) σ i e := by
  have h2 : 0 < e + 2 * ga i ∧ e + 2 * ga i < 4*s+1 ∧ 0 < e + dl i ∧ e + dl i < 4*s+1 := by
    rcases f3 i with rfl | rfl | rfl <;> simp only [nm] <;> omega
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gen_six s σ i e hH (by omega) (by omega) h2.1 h2.2.1 h2.2.2.1
    h2.2.2.2 (Rv s σ i) (fun _ => rfl)
  have k := h e hH h0 h1
  exact ⟨k (2*e, i) (by simp [blk]) _ g1, k (e + al σ i, i+1) (by simp [blk]) _ g2,
    k (-e - 2 * ga i + al σ i, i+1) (by simp [blk]) _ g3,
    k (-2*e - 4 * ga i, i) (by simp [blk]) _ g4,
    k (-e - 2 * ga i + be σ i, i-1) (by simp [blk]) _ g5,
    k (e + dl i + be σ i, i-1) (by simp [blk]) _ g6⟩
def strands (v : ℕ) (i : Fin 3) (K : ℤ) : List (Code v × Code v) :=
  if i = 1 then [(.inl (-2*K, 1), .inl (2*(K-3), 1)), (.inl (-2*(K+2), 1), .inl (2*(K-1), 1))]
  else [(.inl (2*K, i), .inl (-2*(K-1), i))]
theorem strands_reach {s v : ℕ} {σ : ℤ} {i : Fin 3} {K : ℤ}
    {f : Letter s ⊕ Fin v → Letter s ⊕ Fin v} (h : GenOn s v σ i K f) (hK : 5 ≤ K)
    (hK2 : K % 2 = 0) (hs : 4*K+20 ≤ 4*s+1) :
    (∀ p ∈ strands v i K, Reach f (emb s v p.1) (emb s v p.2)) ∧
    (∀ e : ℤ, H i e → K ≤ e → e ≤ 4*s+1-K →
      ∃ p ∈ strands v i K, Reach f (emb s v p.1) (.inl (c s (2*e) i))) := by
  have S := fun (a : ℤ) (n : ℕ) (hh : ∀ m : ℕ, m < n → H i (a + m * dl i) ∧ K ≤ a + m * dl i ∧
      a + m * dl i ≤ 4*s+1-K) => strand (f := f) (E := fun z j => .inl (c s z j)) (σ := σ) (i := i) a n
        (fun m hm => h.six hK _ (hh m hm).1 (hh m hm).2.1 (hh m hm).2.2)
  have up : ∀ e e' z z' k k' n : ℤ, 0 ≤ n → e' = e + n * dl i → H i e →
      (∀ m : ℤ, 0 ≤ m → m < n → K ≤ e + m * dl i ∧ e + m * dl i ≤ 4*s+1-K) →
      z = 2*e + k*(4*s+1) → z' = 2*e' + k'*(4*s+1) →
      Reach f (.inl (c s z i)) (.inl (c s z' i)) := by
    intro e e' z z' k k' n h1 h2 h3 h6 h7 h8
    rw [c_eq s k i h7, c_eq s k' i h8, h2]
    have h10 := S e n.toNat (fun m hm => ⟨by
      rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at h3 ⊢ <;> omega,
      h6 m (by omega) (by omega)⟩)
    rwa [Int.toNat_of_nonneg h1] at h10
  rcases f3 i with rfl | rfl | rfl
  · constructor
    · intro p hp
      have hp : p = (.inl (2*K, 0), .inl (-2*(K-1), 0)) := by simpa [strands] using hp
      subst hp
      exact up K (4*s+1-(K-1)) _ _ 0 (-2) ((4*s+1-(K-1)-K)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (fun m hm0 hm => (by (try simp only [nm]); (first | omega | simp))) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))
    · intro e h1 h2 h3
      simp only [H0] at h1
      refine ⟨(.inl (2*K, 0), .inl (-2*(K-1), 0)), by simp [strands], ?_⟩
      exact up K e _ _ 0 0 ((e-K)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (fun m hm0 hm => (by (try simp only [nm]); (first | omega | simp))) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))
  · constructor
    · intro p hp
      have hp : p = (.inl (-2*K, 1), .inl (2*(K-3), 1)) ∨
        p = (.inl (-2*(K+2), 1), .inl (2*(K-1), 1)) := by simpa [strands] using hp
      rcases hp with rfl | rfl
      · exact up (4*s+1-K) (K-3) _ _ (-2) 0 ((4*s+1-K-(K-3))/4) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (fun m hm0 hm => (by (try simp only [nm]); (first | omega | simp))) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))
      · exact up (4*s+1-(K+2)) (K-1) _ _ (-2) 0 ((4*s+1-(K+2)-(K-1))/4) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (fun m hm0 hm => (by (try simp only [nm]); (first | omega | simp))) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))
    · intro e h1 h2 h3
      simp only [H1] at h1
      by_cases q : (4*s+1-K-e) % 4 = 0
      · refine ⟨(.inl (-2*K, 1), .inl (2*(K-3), 1)), by simp [strands], ?_⟩
        exact up (4*s+1-K) e _ _ (-2) 0 ((4*s+1-K-e)/4) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (fun m hm0 hm => (by (try simp only [nm]); (first | omega | simp))) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))
      · refine ⟨(.inl (-2*(K+2), 1), .inl (2*(K-1), 1)), by simp [strands], ?_⟩
        exact up (4*s+1-(K+2)) e _ _ (-2) 0 ((4*s+1-(K+2)-e)/4) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (fun m hm0 hm => (by (try simp only [nm]); (first | omega | simp))) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))
  · constructor
    · intro p hp
      have hp : p = (.inl (2*K, 2), .inl (-2*(K-1), 2)) := by simpa [strands] using hp
      subst hp
      exact up K (4*s+1-(K-1)) _ _ 0 (-2) ((4*s+1-(K-1)-K)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (fun m hm0 hm => (by (try simp only [nm]); (first | omega | simp))) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))
    · intro e h1 h2 h3
      simp only [H2] at h1
      refine ⟨(.inl (2*K, 2), .inl (-2*(K-1), 2)), by simp [strands], ?_⟩
      exact up K e _ _ 0 0 ((e-K)/2) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (fun m hm0 hm => (by (try simp only [nm]); (first | omega | simp))) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp))
def hasM {α : Type*} [DecidableEq α] (a : α) (l : List α) : Bool := l.any fun b => decide (b = a)
theorem hasM_iff {α : Type*} [DecidableEq α] (a : α) (l : List α) : hasM a l = true ↔ a ∈ l := by
  simp [hasM]
def walk {v : ℕ} (T E : List (Code v × Code v)) (h : Code v) : Code v → List (Code v) → Bool
  | a, [] => hasM (a, h) T
  | a, b :: l => hasM (a, b) E && walk T E h b l
theorem walk_reach {s v : ℕ} {f : Letter s ⊕ Fin v → Letter s ⊕ Fin v}
    {T E : List (Code v × Code v)} (hE : ∀ p ∈ E, Reach f (emb s v p.1) (emb s v p.2))
    (hT : ∀ p ∈ T, f (emb s v p.1) = emb s v p.2) (h : Code v) :
    ∀ (l : List (Code v)) (a : Code v), walk T E h a l = true →
      (∀ b ∈ a :: l, Reach f (emb s v a) (emb s v b)) ∧
      ∃ y, Reach f (emb s v a) y ∧ f y = emb s v h := by
  intro l
  induction l with
  | nil =>
    intro a ha
    simp only [walk, hasM_iff] at ha
    refine ⟨?_, _, .refl _ _, hT _ ha⟩
    intro b hb
    rw [List.mem_singleton.1 hb]
    exact .refl _ _
  | cons d l ih =>
    intro a ha
    simp only [walk, Bool.and_eq_true, hasM_iff] at ha
    obtain ⟨h1, y, h2, h4⟩ := ih d ha.2
    have h3 := hE _ ha.1
    refine ⟨?_, y, h3.trans h2, h4⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact .refl _ _
    · exact h3.trans (h1 b hb)
theorem far (s : ℕ) (σ : ℤ) (hσ : -2 ≤ σ ∧ σ ≤ 2) (i j : Fin 3) (K n : ℤ) (hK : 5 ≤ K)
    (h0 : 2*K+6 < n) (h1 : n < 4*s+1 - (2*K+6)) :
    ∃ e k : ℤ, H i e ∧ K ≤ e ∧ e ≤ 4*s+1-K ∧ blk σ i e (n - k*(4*s+1), j) := by
  obtain ⟨hσ1, hσ2⟩ := hσ
  rcases f3 i with rfl | rfl | rfl <;> rcases f3 j with rfl | rfl | rfl
  · by_cases q0 : n % 4 = 0
    · exact ⟨n/2, 0, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)⟩
    by_cases q1 : n % 4 = 3
    · exact ⟨(n+(4*s+1))/2, -1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)⟩
    by_cases q2 : n % 4 = 2
    · exact ⟨(4*s+1)-(n+4)/2, 2, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))⟩
    exact ⟨((4*s+1)-4-n)/2, 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))⟩
  · by_cases q0 : n % 2 = 0
    · exact ⟨n, 0, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))⟩
    exact ⟨(4*s+1)-2-n, 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))⟩
  · by_cases q0 : (n+σ) % 2 = 0
    · exact ⟨n+σ-2, 0, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))⟩
    exact ⟨(4*s+1)-2-(n+σ), 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))⟩
  · by_cases q0 : n % 2 = 1
    · exact ⟨(4*s+1)+3-n, 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))⟩
    exact ⟨n+3, 0, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))⟩
  · by_cases q0 : n % 4 = 2
    · exact ⟨n/2, 0, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)⟩
    by_cases q1 : n % 4 = 1
    · exact ⟨(n+(4*s+1))/2, -1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)⟩
    by_cases q2 : n % 4 = 0
    · exact ⟨(4*s+1)+2-n/2, 2, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))⟩
    exact ⟨((4*s+1)+4-n)/2, 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))⟩
  · by_cases q0 : n % 2 = 1
    · exact ⟨n, 0, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))⟩
    exact ⟨(4*s+1)+2-n, 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))⟩
  · by_cases q0 : (n-σ) % 2 = 0
    · exact ⟨n-σ, 0, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))⟩
    exact ⟨(4*s+1)-(n-σ), 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))⟩
  · by_cases q0 : n % 2 = 1
    · exact ⟨n-1, 0, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))⟩
    exact ⟨(4*s+1)-1-n, 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))⟩
  · by_cases q0 : n % 4 = 0
    · exact ⟨n/2, 0, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)⟩
    by_cases q1 : n % 4 = 3
    · exact ⟨(n+(4*s+1))/2, -1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)⟩
    by_cases q2 : n % 4 = 2
    · exact ⟨(4*s+1)-n/2, 2, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))⟩
    exact ⟨((4*s+1)-n)/2, 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))⟩
theorem mid (s : ℕ) (σ : ℤ) (i : Fin 3) (K z : ℤ) (hK : 5 ≤ K) (hs : 4*K+20 ≤ 4*s+1)
    (h0 : -(2*K+6) ≤ z) (h1 : z ≤ 2*K+6) (h2 : z % 2 = 1) :
    ∃ e k : ℤ, H i e ∧ K ≤ e ∧ e ≤ 4*s+1-K ∧ blk σ i e (z - k*(4*s+1), i) := by
  rcases f3 i with rfl | rfl | rfl
  · by_cases q : z % 4 = 3
    · exact ⟨(z+(4*s+1))/2, -1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)⟩
    · exact ⟨(4*s+1-z-4)/2, 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))⟩
  · by_cases q : z % 4 = 1
    · exact ⟨(z+(4*s+1))/2, -1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)⟩
    · exact ⟨(4*s+1-z+4)/2, 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))⟩
  · by_cases q : z % 4 = 3
    · exact ⟨(z+(4*s+1))/2, -1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)⟩
    · exact ⟨(4*s+1-z)/2, 1, (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), (by (try simp only [nm]); (first | omega | simp)), Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))⟩
theorem blk_shift (s : ℕ) (σ : ℤ) (i : Fin 3) (e : ℤ) (a : ℤ × Fin 3) (h : blk σ i e a) :
    ∃ a', blk σ i (e + (4*s+1)) a' ∧ c s a'.1 a'.2 = c s a.1 a.2 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, .inl rfl, c_eq s 2 _ (by ring)⟩
  · exact ⟨_, .inr (.inl rfl), c_eq s 1 _ (by ring)⟩
  · exact ⟨_, .inr (.inr (.inl rfl)), c_eq s (-1) _ (by ring)⟩
  · exact ⟨_, .inr (.inr (.inr (.inl rfl))), c_eq s (-2) _ (by ring)⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inl rfl)))), c_eq s (-1) _ (by ring)⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inr rfl)))), c_eq s 1 _ (by ring)⟩
def inner (σ : ℤ) (i : Fin 3) (K : ℤ) (a : ℤ × Fin 3) : Bool :=
  (List.range (K+12).toNat).any fun r =>
    (decide (H i (K+r)) && decide (blk σ i (K+r) a)) ||
    (decide (¬ H i (-(K+r))) && decide (blk σ i (-(K+r)) a))
def rowOK {v : ℕ} (σ : ℤ) (i : Fin 3) (K : ℤ) (T : List (Code v × Code v)) (h : Code v)
    (l : List (Code v)) : Bool :=
  walk T (T ++ strands v i K) h h l &&
  ((strands v i K).all fun p => hasM p.1 (h :: l)) &&
  ((List.finRange v).all fun k => hasM (.inr k) (h :: l)) &&
  (List.range (4*K+13).toNat).all fun r => (List.finRange 3).all fun j =>
    decide (((r:ℤ) - (2*K+6), j) = ((0:ℤ), i)) ||
    hasM (.inl ((r:ℤ) - (2*K+6), j)) (h :: l) ||
    inner σ i K ((r:ℤ) - (2*K+6), j) || decide (j = i ∧ ((r:ℤ) - (2*K+6)) % 2 = 1)
theorem general_row {s v : ℕ} {σ : ℤ} {i : Fin 3} {K : ℤ}
    {f : Letter s ⊕ Fin v → Letter s ⊕ Fin v} (hG : GenOn s v σ i K f) (hK : 5 ≤ K)
    (hK2 : K % 2 = 0) (hσ : -2 ≤ σ ∧ σ ≤ 2) (hs : 4*K+20 ≤ 4*s+1)
    (T : List (Code v × Code v)) (hT : ∀ p ∈ T, f (emb s v p.1) = emb s v p.2)
    (h : Code v) (l : List (Code v)) (hok : rowOK σ i K T h l = true)
    (a b : Letter s ⊕ Fin v) (ha : a ≠ .inl (c s 0 i)) (hb : b ≠ .inl (c s 0 i)) :
    Reach f a b := by
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, hasM_iff] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  obtain ⟨S1, S2⟩ := strands_reach hG hK hK2 hs
  have hE : ∀ p ∈ T ++ strands v i K, Reach f (emb s v p.1) (emb s v p.2) := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact .of_eq (hT p hp)
    · exact S1 p hp
  obtain ⟨w1, y, w2, w3⟩ := walk_reach hE hT h l h h1
  have blkR : ∀ e a, H i e → K ≤ e → e ≤ 4*s+1-K → blk σ i e a →
      Reach f (emb s v h) (.inl (c s a.1 a.2)) := by
    intro e a e1 e2 e3 e4
    obtain ⟨p, hp, hp2⟩ := S2 e e1 e2 e3
    have r0 := (w1 _ (h2 p hp)).trans hp2
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := (hG.six hK e e1 e2 e3).fwd
    rcases e4 with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [r0, r0.trans b1, r0.trans b2, r0.trans b3, r0.trans b4, r0.trans b5]
  have near : ∀ (z : ℤ) (j : Fin 3), -(2*K+6) ≤ z → z ≤ 2*K+6 → c s z j ≠ c s 0 i →
      Reach f (emb s v h) (.inl (c s z j)) := by
    intro z j z1 z2 z3
    have h5 := h4 (z + (2*K+6)).toNat (List.mem_range.2 (by omega)) j (List.mem_finRange j)
    rw [show (((z + (2*K+6)).toNat : ℕ) : ℤ) - (2*K+6) = z by omega] at h5
    rcases h5 with ((h5 | h5) | h5) | h5
    · have h6 : z = 0 ∧ j = i := by simpa using h5
      exact absurd (by rw [h6.1, h6.2]) z3
    · exact w1 _ h5
    · simp only [inner, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h5
      obtain ⟨r, hr, h5 | h5⟩ := h5
      · exact blkR _ _ h5.1 (by omega) (by omega) h5.2
      · obtain ⟨a', h6, h7⟩ := blk_shift s σ i _ _ h5.2
        rw [← h7]
        refine blkR _ _ ?_ (by omega) (by omega) h6
        have h8 := h5.1
        rcases f3 i with rfl | rfl | rfl <;> simp only [nm] at h8 ⊢ <;> omega
    · obtain ⟨rfl, h6⟩ := h5
      obtain ⟨e, k, e1, e2, e3, e4⟩ := mid s σ j K z hK hs z1 z2 h6
      have := blkR e _ e1 e2 e3 e4
      rwa [show c s (z - k*(4*s+1)) j = c s z j from c_eq s (-k) j (by ring)] at this
  have all : ∀ b, b ≠ .inl (c s 0 i) → Reach f (emb s v h) b := by
    rintro (b | k) hb
    · obtain ⟨n, n0, n1, hn⟩ := exists_c s 0 b
      rw [add_zero] at hn
      generalize b.2 = j at hn
      subst hn
      have hb' : c s n j ≠ c s 0 i := fun e => hb (congrArg _ e)
      by_cases q : n ≤ 2*K+6
      · exact near n j (by omega) q hb'
      · by_cases q2 : 4*s+1-(2*K+6) ≤ n
        · have e1 : c s n j = c s (n-(4*s+1)) j := c_eq s 1 j (by ring)
          rw [e1] at hb' ⊢
          exact near _ j (by omega) (by omega) hb'
        · obtain ⟨e, k, e1, e2, e3, e4⟩ := far s σ hσ i j K n hK (by omega) (by omega)
          have := blkR e _ e1 e2 e3 e4
          rwa [show c s (n - k*(4*s+1)) j = c s n j from c_eq s (-k) j (by ring)] at this
    · exact w1 _ (h3 k (List.mem_finRange k))
  exact reach_all (S := fun b => Reach f (emb s v h) b) (fun _ h => h) w2 w3 (all a ha) (all b hb)
def rowF (s v : ℕ) (σ : ℤ) (i : Fin 3) (T : List (Code v × Code v)) (a : Letter s ⊕ Fin v) :
    Letter s ⊕ Fin v :=
  match T.find? (fun p => decide (emb s v p.1 = a)) with
  | some p => emb s v p.2
  | none => match a with
    | .inl a => match gen s σ i a with
      | .inl b => .inl b
      | .inr _ => .inl a
    | .inr k => .inr k
def keyOK {v : ℕ} (σ : ℤ) (i : Fin 3) (K : ℤ) : Code v → Bool
  | .inl a => decide (-(2*K+6) ≤ a.1 ∧ a.1 ≤ 2*K+6) && !(inner σ i K a) &&
      decide (¬ (a.2 = i ∧ a.1 % 2 = 1))
  | .inr _ => true
def tabOK {v : ℕ} (σ : ℤ) (i : Fin 3) (K : ℤ) (T : List (Code v × Code v)) : Bool :=
  (T.all fun p => keyOK σ i K p.1) && decide ((T.map Prod.fst).Nodup)
theorem c_inj (s : ℕ) {a b : ℤ} {j j' : Fin 3} (h : c s a j = c s b j') :
    j = j' ∧ ∃ k : ℤ, a = b + k*(4*s+1) := by
  refine ⟨congrArg Prod.snd h, ?_⟩
  have h1 : ((b : ℤ) : ZMod (4*s+1)) = ((a : ℤ) : ZMod (4*s+1)) := (congrArg Prod.fst h).symm
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  obtain ⟨k, hk⟩ := h1
  push_cast at hk
  exact ⟨k, by linear_combination hk⟩
theorem inner_pos (σ : ℤ) (i : Fin 3) (K e : ℤ) (a : ℤ × Fin 3) (h : H i e) (h0 : K ≤ e)
    (h1 : e < 2*K+12) (hb : blk σ i e a) : inner σ i K a = true := by
  simp only [inner, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨(e-K).toNat, by omega, .inl ?_⟩
  rw [show K + (((e-K).toNat : ℕ) : ℤ) = e by omega]
  exact ⟨h, hb⟩
theorem inner_neg (σ : ℤ) (i : Fin 3) (K e : ℤ) (a : ℤ × Fin 3) (h : ¬ H i e) (h0 : e ≤ -K)
    (h1 : -e < 2*K+12) (hb : blk σ i e a) : inner σ i K a = true := by
  simp only [inner, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨(-e-K).toNat, by omega, .inr ?_⟩
  rw [show -(K + (((-e-K).toNat : ℕ) : ℤ)) = e by omega]
  exact ⟨h, hb⟩
theorem blk_win (s : ℕ) (σ : ℤ) (i j : Fin 3) (K e z k : ℤ) (hK : 5 ≤ K) (hs : 4*K+20 ≤ 4*s+1)
    (hσ : -2 ≤ σ ∧ σ ≤ 2) (hH : H i e) (h0 : K ≤ e) (h1 : e ≤ 4*s+1-K)
    (hz : -(2*K+6) ≤ z ∧ z ≤ 2*K+6) (hb : blk σ i e (z + k*(4*s+1), j)) :
    inner σ i K (z, j) = true ∨ (j = i ∧ z % 2 = 1) := by
  obtain ⟨hσ1, hσ2⟩ := hσ
  obtain ⟨hz1, hz2⟩ := hz
  have hk : -2 ≤ k ∧ k ≤ 2 := by
    have hr : -(2*(4*s+1)) ≤ z + k*(4*s+1) ∧ z + k*(4*s+1) ≤ 2*(4*s+1) := by
      rcases f3 i with rfl | rfl | rfl <;> rcases hb with hb | hb | hb | hb | hb | hb <;>
        (have hb1 := congrArg Prod.fst hb; simp only [nm] at hb1; rw [hb1]; constructor <;> omega)
    constructor <;> by_contra hc <;> nlinarith
  obtain ⟨hk1, hk2⟩ := hk
  rcases f3 i with rfl | rfl | rfl
  · simp only [nm] at hH
    rcases hb with hb | hb | hb | hb | hb | hb
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inr ⟨rfl, by omega⟩
  · simp only [nm] at hH
    rcases hb with hb | hb | hb | hb | hb | hb
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inr ⟨rfl, by omega⟩
  · simp only [nm] at hH
    rcases hb with hb | hb | hb | hb | hb | hb
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl))))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inr ⟨rfl, by omega⟩
    · obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 hb
      simp only [nm] at hb1 hb2
      subst hb2
      interval_cases k <;> first
        | omega
        | exact .inl (inner_pos _ _ K e _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inl (inner_neg _ _ K (e-(4*s+1)) _ (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (by (try simp only [nm]); (first | omega | simp)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg₂ Prod.mk (by (try simp only [nm]); (first | omega | simp)) rfl)))))))
        | exact .inr ⟨rfl, by omega⟩
theorem emb_key {s v : ℕ} {σ : ℤ} {i : Fin 3} {K : ℤ} (hK : 5 ≤ K) (hs : 4*K+20 ≤ 4*s+1)
    (x y : Code v) (hx : keyOK σ i K x = true) (hy : keyOK σ i K y = true)
    (h : emb s v x = emb s v y) : x = y := by
  rcases x with ⟨a, j⟩ | k <;> rcases y with ⟨b, j'⟩ | k'
  · simp only [keyOK, Bool.and_eq_true, decide_eq_true_eq] at hx hy
    obtain ⟨h1, k, h2⟩ := c_inj s (Sum.inl.inj h)
    have h3 := hx.1.1
    have h4 := hy.1.1
    have h5 : k = 0 := by
      have : -1 < k ∧ k < 1 := by constructor <;> by_contra hc <;> nlinarith
      omega
    simp only at h1 h2
    subst h5 h1
    simp only [zero_mul, add_zero] at h2
    rw [h2]
  · simp [emb] at h
  · simp [emb] at h
  · simpa [emb] using h
theorem rowF_tab {s v : ℕ} {σ : ℤ} {i : Fin 3} {K : ℤ} {T : List (Code v × Code v)}
    (hK : 5 ≤ K) (hs : 4*K+20 ≤ 4*s+1) (hT : tabOK σ i K T = true) :
    ∀ p ∈ T, rowF s v σ i T (emb s v p.1) = emb s v p.2 := by
  intro p hp
  simp only [tabOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hT
  unfold rowF
  cases hf : T.find? (fun q => decide (emb s v q.1 = emb s v p.1)) with
  | none =>
    have := List.find?_eq_none.1 hf p hp
    simp at this
  | some q =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : emb s v q.1 = emb s v p.1 := by simpa using List.find?_some hf
    have h3 := emb_key hK hs q.1 p.1 (hT.1 q h1) (hT.1 p hp) h2
    have h4 := List.inj_on_of_nodup_map hT.2 h1 hp h3
    rw [h4]
theorem rowF_gen {s v : ℕ} {σ : ℤ} {i : Fin 3} {K : ℤ} {T : List (Code v × Code v)}
    (hK : 5 ≤ K) (hs : 4*K+20 ≤ 4*s+1) (hσ : -2 ≤ σ ∧ σ ≤ 2) (hT : tabOK σ i K T = true) :
    GenOn s v σ i K (rowF s v σ i T) := by
  intro e hH h0 h1 a ha b hg
  simp only [tabOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hT
  unfold rowF
  cases hf : T.find? (fun q => decide (emb s v q.1 = .inl (c s a.1 a.2))) with
  | none => simp only [hg]
  | some q =>
    exfalso
    have h2 := hT.1 q (List.mem_of_find?_eq_some hf)
    have h3 : emb s v q.1 = .inl (c s a.1 a.2) := by simpa using List.find?_some hf
    rcases q with ⟨⟨z, j⟩ | k, q2⟩
    · simp only [keyOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
      obtain ⟨h4, k, h5⟩ := c_inj s (Sum.inl.inj h3).symm
      have h6 : blk σ i e (z + k*(4*s+1), j) := by
        simp only at h4 h5
        rw [← h5, ← h4]; exact ha
      rcases blk_win s σ i j K e z k hK hs hσ hH h0 h1 h2.1.1 h6 with h7 | h7
      · rw [h2.1.2] at h7; exact Bool.noConfusion h7
      · exact h2.2 h7
    · simp [emb] at h3
theorem table_row {s v : ℕ} {σ : ℤ} {i : Fin 3} {K : ℤ} (hK : 5 ≤ K) (hK2 : K % 2 = 0)
    (hσ : -2 ≤ σ ∧ σ ≤ 2) (hs : 4*K+20 ≤ 4*s+1) (T : List (Code v × Code v))
    (hT : tabOK σ i K T = true) (h : Code v) (l : List (Code v)) (hok : rowOK σ i K T h l = true)
    (a b : Letter s ⊕ Fin v) (ha : a ≠ .inl (c s 0 i)) (hb : b ≠ .inl (c s 0 i)) :
    ∃ k : ℕ, (rowF s v σ i T)^[k] a = b :=
  general_row (rowF_gen hK hs hσ hT) hK hK2 hσ hs T (rowF_tab hK hs hT) h l hok a b ha hb
end RYFam

namespace RYSpec
open RYFam
structure Spec (v : ℕ) where
  K : ℤ
  W : Fin 3 → List (Code v × Code v)
  P : Fin v → Fin 3 → ℤ × Fin 3
  Q : List (Code v × Code v × Code v)
  B : List (Code v × Code v)
def shv (s v : ℕ) (g : ZMod (4*s+1)) : Letter s ⊕ Fin v → Letter s ⊕ Fin v
  | .inl a => .inl (g + a.1, a.2)
  | .inr k => .inr k
def NB {v : ℕ} (S : Spec v) (s : ℕ) : Letter s ⊕ Fin v → Letter s ⊕ Fin v → Letter s ⊕ Fin v
  | .inl u, w => shv s v u.1 (rowF s v 1 u.2 (S.W u.2) (shv s v (-u.1) w))
  | .inr x, .inl w => .inl (w.1 + ((S.P x w.2).1 : ZMod (4*s+1)), (S.P x w.2).2)
  | .inr _, .inr y => .inr y
def NS {v : ℕ} (S : Spec v) (s : ℕ) (u w : Letter s ⊕ Fin v) : Letter s ⊕ Fin v :=
  match S.Q.find? (fun q => decide (emb s v q.1 = u ∧ emb s v q.2.1 = w)) with
  | some q => emb s v q.2.2
  | none => NB S s u w
end RYSpec
namespace RYSpec
open RYFam
def sm {v : ℕ} (B : ℤ) : Code v → Bool
  | .inl a => decide (-B ≤ a.1 ∧ a.1 ≤ B)
  | .inr _ => true
theorem emb_sm {s v : ℕ} {B : ℤ} (hB : 2*B < 4*s+1) {x y : Code v} (hx : sm B x = true)
    (hy : sm B y = true) (h : emb s v x = emb s v y) : x = y := by
  rcases x with ⟨a, j⟩ | k <;> rcases y with ⟨b, j'⟩ | k'
  · simp only [sm, decide_eq_true_eq] at hx hy
    obtain ⟨h1, k, h2⟩ := c_inj s (Sum.inl.inj h)
    simp only at h1 h2
    have h5 : k = 0 := by
      have : -1 < k ∧ k < 1 := by constructor <;> by_contra hc <;> nlinarith
      omega
    subst h5 h1
    simp only [zero_mul, add_zero] at h2
    rw [h2]
  · simp [emb] at h
  · simp [emb] at h
  · simpa [emb] using h
theorem sm_mono {v : ℕ} {x : Code v} (h : sm 3 x = true) : sm 21 x = true := by
  rcases x with y | y
  · simp only [sm, decide_eq_true_eq] at h ⊢; omega
  · rfl
theorem sm_far {s v : ℕ} {x : Code v} {z : ℤ} {j : Fin 3} (h1 : 4 ≤ z) (h2 : z ≤ 4*s+1-4)
    (h : sm 3 x = true) (e : emb s v x = .inl (c s z j)) : False := by
  rcases x with y | y
  · obtain ⟨-, k, hk⟩ := c_inj s (Sum.inl.inj e)
    simp only [sm, decide_eq_true_eq] at h
    have : -1 < k ∧ k < 0 := by constructor <;> by_contra hc <;> nlinarith
    omega
  · simp [emb] at e
def shC {v : ℕ} (d : ℤ) : Code v → Code v
  | .inl a => .inl (a.1 + d, a.2)
  | .inr k => .inr k
def qs {v : ℕ} (a0 : ℤ × Fin 3) : List (Code v × Code v × Code v) → List (Code v × Code v)
  | [] => []
  | q :: Q => if q.1 = .inl a0 then (shC (-a0.1) q.2.1, shC (-a0.1) q.2.2) :: qs a0 Q else qs a0 Q
theorem shv_shC (s v : ℕ) (z : ℤ) (x : Code v) (a : Letter s ⊕ Fin v) :
    emb s v x = shv s v (z : ZMod (4*s+1)) a ↔ emb s v (shC (-z) x) = a := by
  rcases x with ⟨b, j⟩ | k <;> rcases a with ⟨g, j'⟩ | k'
  · simp only [emb, shv, shC, c, Sum.inl.injEq, Prod.mk.injEq]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1]; ring, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← h1]; ring, h2⟩
  · simp [emb, shv, shC]
  · simp [emb, shv, shC]
  · simp [emb, shv, shC]
theorem shv_emb (s v : ℕ) (z : ℤ) (x : Code v) :
    shv s v (z : ZMod (4*s+1)) (emb s v (shC (-z) x)) = emb s v x :=
  ((shv_shC s v z x _).2 rfl).symm
theorem rowF_cons (s v : ℕ) (σ : ℤ) (i : Fin 3) (p : Code v × Code v) (T : List (Code v × Code v))
    (a : Letter s ⊕ Fin v) :
    rowF s v σ i (p :: T) a = if emb s v p.1 = a then emb s v p.2 else rowF s v σ i T a := by
  by_cases h : emb s v p.1 = a
  · rw [if_pos h]; unfold rowF; rw [List.find?_cons_of_pos (by simpa using h)]
  · rw [if_neg h]; unfold rowF; rw [List.find?_cons_of_neg (by simpa using h)]
def ov (s : ℕ) {v : ℕ} (Q : List (Code v × Code v × Code v)) (u w d : Letter s ⊕ Fin v) :
    Letter s ⊕ Fin v :=
  match Q.find? (fun q => decide (emb s v q.1 = u ∧ emb s v q.2.1 = w)) with
  | some q => emb s v q.2.2
  | none => d
theorem NS_ov {v : ℕ} (S : Spec v) (s : ℕ) (u w : Letter s ⊕ Fin v) :
    NS S s u w = ov s S.Q u w (NB S s u w) := rfl
theorem ov_cons (s : ℕ) {v : ℕ} (q : Code v × Code v × Code v) (Q : List (Code v × Code v × Code v))
    (u w d : Letter s ⊕ Fin v) : ov s (q :: Q) u w d =
      if emb s v q.1 = u ∧ emb s v q.2.1 = w then emb s v q.2.2 else ov s Q u w d := by
  by_cases h : emb s v q.1 = u ∧ emb s v q.2.1 = w
  · rw [if_pos h]; unfold ov; rw [List.find?_cons_of_pos (by simpa using h)]
  · rw [if_neg h]; unfold ov; rw [List.find?_cons_of_neg (by simpa using h)]
theorem ov_row {s v : ℕ} (hs : 2*3 < 4*(s:ℤ)+1) (a0 : ℤ × Fin 3) (h0 : sm (v := v) 3 (.inl a0) = true)
    (W : List (Code v × Code v)) (a : Letter s ⊕ Fin v) :
    ∀ Q : List (Code v × Code v × Code v), (∀ q ∈ Q, sm 3 q.1 = true) →
    ov s Q (emb s v (.inl a0)) (shv s v (a0.1 : ZMod (4*s+1)) a)
      (shv s v (a0.1 : ZMod (4*s+1)) (rowF s v 1 a0.2 W a)) =
    shv s v (a0.1 : ZMod (4*s+1)) (rowF s v 1 a0.2 (qs a0 Q ++ W) a) := by
  intro Q
  induction Q with
  | nil => intro _; rfl
  | cons q Q ih =>
    intro hQ
    have ih := ih (fun q hq => hQ q (List.mem_cons_of_mem _ hq))
    rw [ov_cons]
    by_cases h : q.1 = .inl a0
    · have e1 : qs a0 (q :: Q) ++ W =
          (shC (-a0.1) q.2.1, shC (-a0.1) q.2.2) :: (qs a0 Q ++ W) := by
        rw [qs, if_pos h]; rfl
      rw [e1, rowF_cons, h]
      simp only [shv_shC, true_and]
      by_cases h2 : emb s v (shC (-a0.1) q.2.1) = a
      · rw [if_pos h2, if_pos h2, shv_emb]
      · rw [if_neg h2, if_neg h2]; exact ih
    · have h' : emb s v q.1 ≠ emb s v (.inl a0) := fun e => h (emb_sm hs (hQ q (by simp)) h0 e)
      simp only [qs, if_neg h, h', false_and, if_false]
      exact ih
theorem shv_neg (s v : ℕ) (g : ZMod (4*s+1)) (a : Letter s ⊕ Fin v) :
    shv s v (-g) (shv s v g a) = a := by
  rcases a with a | k <;> simp [shv]
theorem shv_neg' (s v : ℕ) (g : ZMod (4*s+1)) (a : Letter s ⊕ Fin v) :
    shv s v g (shv s v (-g) a) = a := by
  rcases a with a | k <;> simp [shv]
def Hs (i : Fin 3) (e : ℤ) : Prop := (0 < e ∧ H i e) ∨ (e < 0 ∧ ¬ H i e)
instance (i : Fin 3) (e : ℤ) : Decidable (Hs i e) := by unfold Hs; infer_instance
def genZ {v : ℕ} (i : Fin 3) : Code v → Option (Code v)
  | .inr _ => none
  | .inl a =>
    if a.2 = i then
      if a.1 % 2 = 0 ∧ a.1 / 2 ≠ 0 then
        some (if Hs i (a.1/2) then .inl (a.1/2 + al 1 i, i+1) else .inl (a.1/2 + be 1 i, i-1))
      else none
    else if a.2 = i+1 then
      if a.1 - al 1 i ≠ 0 ∧ ¬ Hs i (a.1 - al 1 i) then some (.inl (2*(a.1 - al 1 i), i))
      else if a.1 - al 1 i + ga i = 0 then none
      else some (.inl (-(a.1 - al 1 i) - ga i - be 1 (i+1), i+1))
    else
      if a.1 - be 1 i ≠ 0 ∧ Hs i (a.1 - be 1 i) then some (.inl (2*(a.1 - be 1 i), i))
      else if a.1 - be 1 i + ga (i-1) = 0 then none
      else some (.inl (-(a.1 - be 1 i) - ga (i-1) - al 1 (i-1), i-1))
theorem Hflip (s : ℕ) (i : Fin 3) (e : ℤ) : H i (e + (4*s+1)) ↔ ¬ H i e := by
  rcases f3 i with rfl | rfl | rfl <;> simp only [nm] <;> omega
theorem bnd (i : Fin 3) : -1 ≤ ga i ∧ ga i ≤ 1 ∧ 0 ≤ al 1 i ∧ al 1 i ≤ 1 ∧ -1 ≤ be 1 i ∧ be 1 i ≤ 1 := by
  revert i; decide
theorem genZ_ok {s v : ℕ} {K : ℤ} (hK : 5 ≤ K) (hs : 4*K+20 ≤ 4*s+1) (i : Fin 3) (x y : Code v)
    (hx : sm (2*K+6) x = true) (h : genZ i x = some y) :
    rowF s v 1 i ([] : List (Code v × Code v)) (emb s v x) = emb s v y := by
  rcases x with ⟨z, j⟩ | k
  swap
  · simp [genZ] at h
  simp only [sm, decide_eq_true_eq] at hx
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bnd i
  obtain ⟨d1, d2, -⟩ := bnd (i-1)
  have key : ∀ z' j', y = .inl (z', j') → gen s 1 i (c s z j) = .inl (c s z' j') →
      rowF s v 1 i ([] : List (Code v × Code v)) (emb s v (.inl (z, j))) = emb s v y := by
    rintro z' j' rfl hg
    simp only [rowF, List.find?_nil, emb, hg]
  have F := Hflip s i
  simp only [genZ] at h
  split_ifs at h with h1 h2 h3 h2 h3 h4 h3 h4
  · obtain rfl := h1
    obtain ⟨h4, h5⟩ := h2
    refine key _ _ (Option.some.inj h).symm ?_
    rcases h3 with h3 | h3
    · exact stA _ _ (z/2) 0 0 rfl h3.1 (by omega) h3.2 (by omega) (by omega)
    · exact stA _ _ (z/2 + (4*s+1)) (-2) (-1) rfl (by omega) (by omega) ((F _).2 h3.2) (by omega)
        (by omega)
  · obtain rfl := h1
    obtain ⟨h4, h5⟩ := h2
    refine key _ _ (Option.some.inj h).symm ?_
    unfold Hs at h3
    by_cases q : 0 < z/2
    · exact stD _ _ (z/2) 0 0 rfl q (by omega) (fun e => h3 (.inl ⟨q, e⟩)) (by omega) (by omega)
    · exact stD _ _ (z/2 + (4*s+1)) (-2) (-1) rfl (by omega) (by omega)
        (fun e => h3 (.inr ⟨by omega, (F _).1 e⟩)) (by omega) (by omega)
  · refine key _ _ (Option.some.inj h).symm ?_
    obtain ⟨h4, h5⟩ := h3
    unfold Hs at h5
    by_cases q : 0 < z - al 1 i
    · exact stB _ _ (z - al 1 i) 0 0 h2 q (by omega) (fun e => h5 (.inl ⟨q, e⟩)) (by omega) (by omega)
    · exact stB _ _ (z - al 1 i + (4*s+1)) (-1) (-2) h2 (by omega) (by omega)
        (fun e => h5 (.inr ⟨by omega, (F _).1 e⟩)) (by omega) (by omega)
  · refine key _ _ (Option.some.inj h).symm ?_
    subst h2
    by_cases q0 : z - al 1 i = 0
    · exact stF _ _ 0 0 0 rfl le_rfl (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
    · have h5 : Hs i (z - al 1 i) := by
        by_contra hc; exact h3 ⟨q0, hc⟩
      rcases h5 with h5 | h5
      · exact stF _ _ (z - al 1 i) 0 0 rfl h5.1.le (by omega) (.inr h5.2) h4 (by omega) (by omega)
          (by omega)
      · exact stF _ _ (z - al 1 i + (4*s+1)) (-1) 1 rfl (by omega) (by omega) (.inr ((F _).2 h5.2))
          (by omega) (by omega) (by omega) (by omega)
  · refine key _ _ (Option.some.inj h).symm ?_
    have hj : j = i-1 := by
      rcases f3j i j with e | e | e
      exacts [absurd e h1, absurd e h2, e]
    obtain ⟨h4, h5⟩ := h3
    rcases h5 with h5 | h5
    · exact stC _ _ (z - be 1 i) 0 0 hj h5.1 (by omega) h5.2 (by omega) (by omega)
    · exact stC _ _ (z - be 1 i + (4*s+1)) (-1) (-2) hj (by omega) (by omega) ((F _).2 h5.2)
        (by omega) (by omega)
  · refine key _ _ (Option.some.inj h).symm ?_
    have hj : j = i-1 := by
      rcases f3j i j with e | e | e
      exacts [absurd e h1, absurd e h2, e]
    subst hj
    by_cases q0 : z - be 1 i = 0
    · exact stE _ _ 0 0 0 rfl le_rfl (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
    · by_cases q : 0 < z - be 1 i
      · exact stE _ _ (z - be 1 i) 0 0 rfl q.le (by omega)
          (.inr fun e => h3 ⟨q0, .inl ⟨q, e⟩⟩) h4 (by omega) (by omega) (by omega)
      · exact stE _ _ (z - be 1 i + (4*s+1)) (-1) 1 rfl (by omega) (by omega)
          (.inr fun e => h3 ⟨q0, .inr ⟨by omega, (F _).1 e⟩⟩) (by omega) (by omega) (by omega) (by omega)
def nxT {v : ℕ} (i : Fin 3) (x : Code v) : List (Code v × Code v) → Option (Code v)
  | [] => genZ i x
  | p :: T => if p.1 = x then some p.2 else nxT i x T
theorem key_sm {v : ℕ} {σ : ℤ} {i : Fin 3} {K : ℤ} {x : Code v} (h : keyOK σ i K x = true) :
    sm (2*K+6) x = true := by
  rcases x with a | k
  · simp only [keyOK, Bool.and_eq_true] at h
    exact h.1.1
  · rfl
theorem nxT_ok {s v : ℕ} {K : ℤ} (hK : 5 ≤ K) (hs : 4*K+20 ≤ 4*s+1) (i : Fin 3) (x y : Code v)
    (hx : keyOK 1 i K x = true) : ∀ T : List (Code v × Code v), (∀ p ∈ T, keyOK 1 i K p.1 = true) →
    nxT i x T = some y → rowF s v 1 i T (emb s v x) = emb s v y := by
  intro T
  induction T with
  | nil => intro _ h; exact genZ_ok hK hs i x y (key_sm hx) h
  | cons p T ih =>
    intro hT h
    rw [rowF_cons]
    unfold nxT at h
    by_cases q : p.1 = x
    · rw [if_pos q] at h
      rw [if_pos (by rw [q]), Option.some.inj h]
    · rw [if_neg q] at h
      rw [if_neg (fun e => q (emb_key hK hs _ _ (hT p (by simp)) hx e))]
      exact ih (fun p hp => hT p (List.mem_cons_of_mem _ hp)) h
theorem rowF_genOn {s v : ℕ} {σ : ℤ} {i : Fin 3} {K : ℤ} {T : List (Code v × Code v)}
    (hK : 5 ≤ K) (hs : 4*K+20 ≤ 4*s+1) (hσ : -2 ≤ σ ∧ σ ≤ 2) (hT : ∀ p ∈ T, keyOK σ i K p.1 = true) :
    GenOn s v σ i K (rowF s v σ i T) := by
  intro e hH h0 h1 a ha b hg
  unfold rowF
  cases hf : T.find? (fun q => decide (emb s v q.1 = .inl (c s a.1 a.2))) with
  | none => simp only [hg]
  | some q =>
    exfalso
    have h2 := hT q (List.mem_of_find?_eq_some hf)
    have h3 : emb s v q.1 = .inl (c s a.1 a.2) := by simpa using List.find?_some hf
    rcases q with ⟨⟨z, j⟩ | k, q2⟩
    · simp only [keyOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
      obtain ⟨h4, k, h5⟩ := c_inj s (Sum.inl.inj h3).symm
      have h6 : blk σ i e (z + k*(4*s+1), j) := by
        simp only at h4 h5
        rw [← h5, ← h4]; exact ha
      rcases blk_win s σ i j K e z k hK hs hσ hH h0 h1 h2.1.1 h6 with h7 | h7
      · rw [h2.1.2] at h7; exact Bool.noConfusion h7
      · exact h2.2 h7
    · simp [emb] at h3
def tOf {v : ℕ} (K : ℤ) (i : Fin 3) (T : List (Code v × Code v)) (C : List (Code v)) :
    List (Code v × Code v) :=
  C.filterMap fun a => if keyOK 1 i K a = true then (nxT i a T).map fun b => (a, b) else none
def rowC {v : ℕ} (K : ℤ) (i : Fin 3) (T : List (Code v × Code v)) (C : Code v × List (Code v)) : Bool :=
  (T.all fun p => keyOK 1 i K p.1 && (sm (2*K+6) p.2 && decide (p.2 ≠ .inl (0, i)))) &&
  rowOK 1 i K (tOf K i T (C.1 :: C.2)) C.1 C.2
theorem row_any {s v : ℕ} {K : ℤ} (hK : 5 ≤ K) (hK2 : K % 2 = 0) (hs : 4*K+20 ≤ 4*s+1) (i : Fin 3)
    (T : List (Code v × Code v)) (C : Code v × List (Code v)) (h : rowC K i T C = true) :
    (∀ a, a ≠ .inl (c s 0 i) → rowF s v 1 i T a ≠ .inl (c s 0 i)) ∧
    (∀ a b, a ≠ .inl (c s 0 i) → b ≠ .inl (c s 0 i) → Reach (rowF s v 1 i T) a b) := by
  simp only [rowC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro a ha
    unfold rowF
    cases hf : T.find? (fun q => decide (emb s v q.1 = a)) with
    | some q =>
      have h3 := h1 q (List.mem_of_find?_eq_some hf)
      intro e
      refine h3.2.2 (emb_sm (s := s) (B := 2*K+6) (by omega) h3.2.1 ?_ e)
      simp only [sm, decide_eq_true_eq]; omega
    | none =>
      rcases a with a | k
      · simp only
        have hg := gen_ne s 1 i a
        rcases hh : gen s 1 i a with b | k
        · rw [hh] at hg
          exact fun e => hg (congrArg _ (Sum.inl.inj e))
        · exact ha
      · simp
  · intro a b ha hb
    refine general_row (rowF_genOn hK hs (by omega) fun p hp => (h1 p hp).1) hK hK2 (by omega) hs
      (tOf K i T (C.1 :: C.2)) ?_ C.1 C.2 h2 a b ha hb
    intro p hp
    simp only [tOf, List.mem_filterMap] at hp
    obtain ⟨x, -, hx⟩ := hp
    split_ifs at hx with hk
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact nxT_ok hK hs i x y hk T (fun p hp => (h1 p hp).1) hy
def vD (P : Fin 3 → ℤ × Fin 3) (w : ℤ × Fin 3) : ℤ × Fin 3 := (w.1 + (P w.2).1, (P w.2).2)
def vstr (v : ℕ) (c : ℤ) : List (Code v × Code v) :=
  if c = 1 then [(.inl (12, 0), .inl (-11, 0))]
  else if c = -1 then [(.inl (-12, 0), .inl (11, 0))]
  else if c = 2 then [(.inl (12, 0), .inl (-11, 0)), (.inl (13, 0), .inl (-10, 0))]
  else [(.inl (-12, 0), .inl (11, 0)), (.inl (-13, 0), .inl (10, 0))]
def nxV {v : ℕ} (x : Fin v) (P : Fin 3 → ℤ × Fin 3) (a : Code v) :
    List (Code v × Code v × Code v) → Option (Code v)
  | [] => match a with
    | .inl w => some (.inl (vD P w))
    | .inr _ => none
  | q :: Q => if q.1 = .inr x ∧ q.2.1 = a then some q.2.2 else nxV x P a Q
def tV {v : ℕ} (x : Fin v) (P : Fin 3 → ℤ × Fin 3) (Q : List (Code v × Code v × Code v))
    (C : List (Code v)) : List (Code v × Code v) :=
  C.filterMap fun a => if sm 21 a = true then (nxV x P a Q).map fun b => (a, b) else none
structure VS where
  o1 : ℤ
  j1 : Fin 3
  o2 : ℤ
  j2 : Fin 3
  c : ℤ
def vS (P : Fin 3 → ℤ × Fin 3) : VS :=
  let a := vD P (0, 0)
  let b := vD P a
  ⟨a.1, a.2, b.1, b.2, (vD P b).1⟩
def vOK (P : Fin 3 → ℤ × Fin 3) (S : VS) : Prop :=
  P 0 = (S.o1, S.j1) ∧ P S.j1 = (S.o2 - S.o1, S.j2) ∧ P S.j2 = (S.c - S.o2, 0) ∧
  (∀ j : Fin 3, j = 0 ∨ j = S.j1 ∨ j = S.j2) ∧ (-8 ≤ S.o1 ∧ S.o1 ≤ 8) ∧ (-8 ≤ S.o2 ∧ S.o2 ≤ 8) ∧
  (S.c = 1 ∨ S.c = -1 ∨ S.c = 2 ∨ S.c = -2)
instance (P : Fin 3 → ℤ × Fin 3) (S : VS) : Decidable (vOK P S) := by unfold vOK; infer_instance
def vin (S : VS) (z : ℤ) (j : Fin 3) : Prop :=
  (j = 0 ∧ (12 ≤ z ∨ z ≤ -12)) ∨ (j = S.j1 ∧ (12 ≤ z - S.o1 ∨ z - S.o1 ≤ -12)) ∨
  (j = S.j2 ∧ (12 ≤ z - S.o2 ∨ z - S.o2 ≤ -12))
instance (S : VS) (z : ℤ) (j : Fin 3) : Decidable (vin S z j) := by unfold vin; infer_instance
def vorC {v : ℕ} (x : Fin v) (P : Fin 3 → ℤ × Fin 3) (Q : List (Code v × Code v × Code v))
    (C : Code v × List (Code v)) : Bool :=
  decide (vOK P (vS P)) &&
  (walk (tV x P Q (C.1 :: C.2)) (tV x P Q (C.1 :: C.2) ++ vstr v (vS P).c) C.1 C.1 C.2 &&
  (((vstr v (vS P).c).all fun p => hasM p.1 (C.1 :: C.2)) &&
  (((List.finRange v).all fun k => decide (k = x) || hasM (.inr k) (C.1 :: C.2)) &&
  (List.range 43).all fun r => (List.finRange 3).all fun j =>
    decide (vin (vS P) ((r:ℤ) - 21) j) || hasM (.inl ((r:ℤ) - 21, j)) (C.1 :: C.2))))
theorem vor_row {s v : ℕ} (hs : 45 ≤ 4*(s:ℤ)+1) (x : Fin v) (P : Fin 3 → ℤ × Fin 3)
    (Q : List (Code v × Code v × Code v)) (C : Code v × List (Code v)) (hC : vorC x P Q C = true)
    (f : Letter s ⊕ Fin v → Letter s ⊕ Fin v)
    (hf : ∀ a b, sm 21 a = true → nxV x P a Q = some b → f (emb s v a) = emb s v b)
    (hD : ∀ w : ℤ × Fin 3, 4 ≤ w.1 → w.1 ≤ 4*s+1-4 → f (.inl (c s w.1 w.2)) =
      .inl (c s (vD P w).1 (vD P w).2))
    (a b : Letter s ⊕ Fin v) (ha : a ≠ .inr x) (hb : b ≠ .inr x) : Reach f a b := by
  simp only [vorC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, hasM_iff] at hC
  obtain ⟨h0, h1, h2, h3, h4⟩ := hC
  generalize vS P = S at h0 h1 h2 h4
  obtain ⟨P0, P1, P2, hj, ho1, ho2, hc⟩ := h0
  have round : ∀ z : ℤ, 12 ≤ z → z ≤ 4*s+1-12 →
      f (.inl (c s z 0)) = .inl (c s (z + S.o1) S.j1) ∧
      f (.inl (c s (z + S.o1) S.j1)) = .inl (c s (z + S.o2) S.j2) ∧
      f (.inl (c s (z + S.o2) S.j2)) = .inl (c s (z + S.c) 0) := by
    intro z z1 z2
    refine ⟨?_, ?_, ?_⟩
    · have h := hD (z, 0) (by simp only; omega) (by simp only; omega)
      simpa only [vD, P0] using h
    · have h := hD (z + S.o1, S.j1) (by simp only; omega) (by simp only; omega)
      simp only [vD, P1] at h
      rwa [show z + S.o1 + (S.o2 - S.o1) = z + S.o2 by ring] at h
    · have h := hD (z + S.o2, S.j2) (by simp only; omega) (by simp only; omega)
      simp only [vD, P2] at h
      rwa [show z + S.o2 + (S.c - S.o2) = z + S.c by ring] at h
  have rounds : ∀ (z : ℤ) (n : ℕ), (∀ m : ℕ, m < n → 12 ≤ z + m * S.c ∧ z + m * S.c ≤ 4*s+1-12) →
      Reach f (.inl (c s z 0)) (.inl (c s (z + n * S.c) 0)) := by
    intro z n
    induction n with
    | zero => intro _; simpa using Reach.refl f _
    | succ n ih =>
      intro h
      obtain ⟨r1, r2, r3⟩ := round _ (h n (by omega)).1 (h n (by omega)).2
      have h5 := (((ih fun m hm => h m (by omega)).tail r1).tail r2).tail r3
      rwa [show z + ((n+1 : ℕ) : ℤ) * S.c = z + n * S.c + S.c by push_cast; ring]
  have go : ∀ (y y' z z' k k' n : ℤ), 0 ≤ n → z' = z + n * S.c → y = z + k*(4*s+1) →
      y' = z' + k'*(4*s+1) → (∀ m : ℤ, 0 ≤ m → m < n → 12 ≤ z + m * S.c ∧ z + m * S.c ≤ 4*s+1-12) →
      Reach f (.inl (c s y 0)) (.inl (c s y' 0)) := by
    intro y y' z z' k k' n n0 e1 e2 e3 h
    rw [c_eq s k 0 e2, c_eq s k' 0 e3, e1]
    have h5 := rounds z n.toNat (fun m hm => h m (by omega) (by omega))
    rwa [Int.toNat_of_nonneg n0] at h5
  have S1 : ∀ p ∈ vstr v S.c, Reach f (emb s v p.1) (emb s v p.2) := by
    intro p hp
    rcases hc with hc | hc | hc | hc
    · have : p = (.inl (12, 0), .inl (-11, 0)) := by simpa [vstr, hc] using hp
      subst this
      exact go _ _ 12 (4*s+1-11) 0 (-1) (4*s+1-23) (by omega) (by rw [hc]; ring) (by ring) (by ring)
        (fun m _ _ => by rw [hc]; omega)
    · have : p = (.inl (-12, 0), .inl (11, 0)) := by simpa [vstr, hc] using hp
      subst this
      exact go _ _ (4*s+1-12) 11 (-1) 0 (4*s+1-23) (by omega) (by rw [hc]; ring) (by ring) (by ring)
        (fun m _ _ => by rw [hc]; omega)
    · have : p = (.inl (12, 0), .inl (-11, 0)) ∨ p = (.inl (13, 0), .inl (-10, 0)) := by
        simpa [vstr, hc] using hp
      rcases this with rfl | rfl
      · exact go _ _ 12 (4*s+1-11) 0 (-1) (2*s-11) (by omega) (by rw [hc]; ring) (by ring) (by ring)
          (fun m _ _ => by rw [hc]; omega)
      · exact go _ _ 13 (4*s+1-10) 0 (-1) (2*s-11) (by omega) (by rw [hc]; ring) (by ring) (by ring)
          (fun m _ _ => by rw [hc]; omega)
    · have : p = (.inl (-12, 0), .inl (11, 0)) ∨ p = (.inl (-13, 0), .inl (10, 0)) := by
        simpa [vstr, hc] using hp
      rcases this with rfl | rfl
      · exact go _ _ (4*s+1-12) 11 (-1) 0 (2*s-11) (by omega) (by rw [hc]; ring) (by ring) (by ring)
          (fun m _ _ => by rw [hc]; omega)
      · exact go _ _ (4*s+1-13) 10 (-1) 0 (2*s-11) (by omega) (by rw [hc]; ring) (by ring) (by ring)
          (fun m _ _ => by rw [hc]; omega)
  have S2 : ∀ z : ℤ, 12 ≤ z → z ≤ 4*s+1-12 →
      ∃ p ∈ vstr v S.c, Reach f (emb s v p.1) (.inl (c s z 0)) := by
    intro z z1 z2
    rcases hc with hc | hc | hc | hc
    · refine ⟨(.inl (12, 0), .inl (-11, 0)), by simp [vstr, hc], ?_⟩
      exact go _ _ 12 z 0 0 (z-12) (by omega) (by rw [hc]; ring) (by ring) (by ring)
        (fun m _ _ => by rw [hc]; omega)
    · refine ⟨(.inl (-12, 0), .inl (11, 0)), by simp [vstr, hc], ?_⟩
      exact go _ _ (4*s+1-12) z (-1) 0 (4*s+1-12-z) (by omega) (by rw [hc]; ring) (by ring) (by ring)
        (fun m _ _ => by rw [hc]; omega)
    · by_cases q : z % 2 = 0
      · refine ⟨(.inl (12, 0), .inl (-11, 0)), by simp [vstr, hc], ?_⟩
        exact go _ _ 12 z 0 0 ((z-12)/2) (by omega) (by rw [hc]; omega) (by ring) (by ring)
          (fun m _ _ => by rw [hc]; omega)
      · refine ⟨(.inl (13, 0), .inl (-10, 0)), by simp [vstr, hc], ?_⟩
        exact go _ _ 13 z 0 0 ((z-13)/2) (by omega) (by rw [hc]; omega) (by ring) (by ring)
          (fun m _ _ => by rw [hc]; omega)
    · by_cases q : z % 2 = 1
      · refine ⟨(.inl (-12, 0), .inl (11, 0)), by simp [vstr, hc], ?_⟩
        exact go _ _ (4*s+1-12) z (-1) 0 ((4*s+1-12-z)/2) (by omega) (by rw [hc]; omega) (by ring)
          (by ring) (fun m _ _ => by rw [hc]; omega)
      · refine ⟨(.inl (-13, 0), .inl (10, 0)), by simp [vstr, hc], ?_⟩
        exact go _ _ (4*s+1-13) z (-1) 0 ((4*s+1-13-z)/2) (by omega) (by rw [hc]; omega) (by ring)
          (by ring) (fun m _ _ => by rw [hc]; omega)
  have hT : ∀ p ∈ tV x P Q (C.1 :: C.2), f (emb s v p.1) = emb s v p.2 := by
    intro p hp
    simp only [tV, List.mem_filterMap] at hp
    obtain ⟨y, -, hx⟩ := hp
    split_ifs at hx with hk
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hf y z hk hz
  have hE : ∀ p ∈ tV x P Q (C.1 :: C.2) ++ vstr v S.c, Reach f (emb s v p.1) (emb s v p.2) := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact .of_eq (hT p hp)
    · exact S1 p hp
  obtain ⟨w1, y, w2, w3⟩ := walk_reach hE hT C.1 C.2 C.1 h1
  have far : ∀ z : ℤ, 12 ≤ z → z ≤ 4*s+1-12 → Reach f (emb s v C.1) (.inl (c s z 0)) ∧
      Reach f (emb s v C.1) (.inl (c s (z + S.o1) S.j1)) ∧
      Reach f (emb s v C.1) (.inl (c s (z + S.o2) S.j2)) := by
    intro z z1 z2
    obtain ⟨p, hp, hp2⟩ := S2 z z1 z2
    obtain ⟨r1, r2, -⟩ := round z z1 z2
    have r0 := (w1 _ (h2 p hp)).trans hp2
    exact ⟨r0, r0.tail r1, (r0.tail r1).tail r2⟩
  have far' : ∀ (n z : ℤ) (j : Fin 3) (k : ℤ), n = z + k*(4*s+1) →
      ((j = 0 ∧ 12 ≤ z ∧ z ≤ 4*s+1-12) ∨ (j = S.j1 ∧ 12 ≤ z - S.o1 ∧ z - S.o1 ≤ 4*s+1-12) ∨
        (j = S.j2 ∧ 12 ≤ z - S.o2 ∧ z - S.o2 ≤ 4*s+1-12)) →
      Reach f (emb s v C.1) (.inl (c s n j)) := by
    intro n z j k e h
    rw [c_eq s k j e]
    rcases h with ⟨rfl, z1, z2⟩ | ⟨rfl, z1, z2⟩ | ⟨rfl, z1, z2⟩
    · exact (far z z1 z2).1
    · have h := (far _ z1 z2).2.1
      rwa [sub_add_cancel] at h
    · have h := (far _ z1 z2).2.2
      rwa [sub_add_cancel] at h
  have near : ∀ (z : ℤ) (j : Fin 3), -21 ≤ z → z ≤ 21 → Reach f (emb s v C.1) (.inl (c s z j)) := by
    intro z j z1 z2
    have h5 := h4 (z + 21).toNat (List.mem_range.2 (by omega)) j (List.mem_finRange j)
    rw [show (((z + 21).toNat : ℕ) : ℤ) - 21 = z by omega] at h5
    rcases h5 with h5 | h5
    · rcases h5 with ⟨e, h5 | h5⟩ | ⟨e, h5 | h5⟩ | ⟨e, h5 | h5⟩
      · exact far' z z j 0 (by ring) (.inl ⟨e, by omega, by omega⟩)
      · exact far' z (z+(4*s+1)) j (-1) (by ring) (.inl ⟨e, by omega, by omega⟩)
      · exact far' z z j 0 (by ring) (.inr (.inl ⟨e, by omega, by omega⟩))
      · exact far' z (z+(4*s+1)) j (-1) (by ring) (.inr (.inl ⟨e, by omega, by omega⟩))
      · exact far' z z j 0 (by ring) (.inr (.inr ⟨e, by omega, by omega⟩))
      · exact far' z (z+(4*s+1)) j (-1) (by ring) (.inr (.inr ⟨e, by omega, by omega⟩))
    · exact w1 _ h5
  have all : ∀ b, b ≠ .inr x → Reach f (emb s v C.1) b := by
    rintro (b | k) hb
    · obtain ⟨n, n0, n1, hn⟩ := exists_c s 0 b
      rw [add_zero] at hn
      generalize b.2 = j at hn
      subst hn
      by_cases q : n ≤ 21
      · exact near n j (by omega) q
      · by_cases q2 : 4*s+1-21 ≤ n
        · rw [show c s n j = c s (n-(4*s+1)) j from c_eq s 1 j (by ring)]
          exact near _ j (by omega) (by omega)
        · refine far' n n j 0 (by ring) ?_
          rcases hj j with e | e | e
          · exact .inl ⟨e, by omega, by omega⟩
          · exact .inr (.inl ⟨e, by omega, by omega⟩)
          · exact .inr (.inr ⟨e, by omega, by omega⟩)
    · have hk : k ≠ x := fun e => hb (by rw [e])
      exact w1 _ ((h3 k (List.mem_finRange k)).resolve_left hk)
  exact reach_all (S := fun b => Reach f (emb s v C.1) b) (fun _ h => h) w2 w3 (all a ha) (all b hb)
structure Cert (v : ℕ) where
  rw : Fin 3 → Code v × List (Code v)
  sp : List ((ℤ × Fin 3) × (Code v × List (Code v)))
  vx : Fin v → Code v × List (Code v)
def qOK {v : ℕ} (S : Spec v) (C : Cert v) : Bool :=
  decide (6 ≤ S.K) && decide (S.K % 2 = 0) &&
  S.Q.all fun q => sm 3 q.1 && (sm 3 q.2.1 && (sm 3 q.2.2 && (decide (q.2.2 ≠ q.1) &&
    match q.1 with
    | .inl a => hasM a (C.sp.map Prod.fst)
    | .inr _ => true)))
def rowsOK {v : ℕ} (S : Spec v) (C : Cert v) : Bool :=
  qOK S C && (((List.finRange 3).all fun i => rowC S.K i (S.W i) (C.rw i)) &&
  ((C.sp.all fun p => decide (-3 ≤ p.1.1 ∧ p.1.1 ≤ 3) &&
    rowC S.K p.1.2 (qs p.1 S.Q ++ S.W p.1.2) p.2) &&
  (List.finRange v).all fun x => vorC x (S.P x) S.Q (C.vx x)))
theorem row_shift {s v : ℕ} (g : ZMod (4*s+1)) (i : Fin 3) (F f : Letter s ⊕ Fin v → Letter s ⊕ Fin v)
    (hF : ∀ a, F (shv s v g a) = shv s v g (f a))
    (h : (∀ a, a ≠ .inl (c s 0 i) → f a ≠ .inl (c s 0 i)) ∧
      (∀ a b, a ≠ .inl (c s 0 i) → b ≠ .inl (c s 0 i) → Reach f a b)) :
    (∀ w, .inl (g, i) ≠ w → F w ≠ .inl (g, i)) ∧
    (∀ a b, .inl (g, i) ≠ a → .inl (g, i) ≠ b → Reach F a b) := by
  have e0 : shv s v g (.inl (c s 0 i)) = .inl (g, i) := by simp [shv, c]
  have pull : ∀ w, .inl (g, i) ≠ w → ∃ a, a ≠ .inl (c s 0 i) ∧ shv s v g a = w := by
    intro w hw
    refine ⟨shv s v (-g) w, fun e => hw ?_, shv_neg' s v g w⟩
    rw [← e0, ← e, shv_neg']
  constructor
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := pull w hw
    rw [hF, ← e0]
    intro e
    have e2 := congrArg (shv s v (-g)) e
    rw [shv_neg, shv_neg] at e2
    exact h.1 a ha e2
  · intro a b ha hb
    obtain ⟨a', ha', rfl⟩ := pull a ha
    obtain ⟨b', hb', rfl⟩ := pull b hb
    exact (h.2 a' b' ha' hb').map (shv s v g) (fun a => .of_eq (hF a))
theorem NB_row {s v : ℕ} (S : Spec v) (g : ZMod (4*s+1)) (i : Fin 3) (a : Letter s ⊕ Fin v) :
    NB S s (.inl (g, i)) (shv s v g a) = shv s v g (rowF s v 1 i (S.W i) a) := by
  simp only [NB, shv_neg]
theorem rows_ok {v : ℕ} (S : Spec v) (C : Cert v) (hC : rowsOK S C = true) (s : ℕ)
    (hs : 4*S.K+20 ≤ 4*s+1) :
    (∀ u w, u ≠ w → NS S s u w ≠ u) ∧
    (∀ u a b, u ≠ a → u ≠ b → ∃ k : ℕ, (NS S s u)^[k] a = b) := by
  simp only [rowsOK, qOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨hK, hK2⟩, hQ⟩, hR, hP, hV⟩ := hC
  have hq1 : ∀ q ∈ S.Q, sm 3 q.1 = true := fun q hq => (hQ q hq).1
  suffices h : ∀ u, (∀ w, u ≠ w → NS S s u w ≠ u) ∧
      (∀ a b, u ≠ a → u ≠ b → Reach (NS S s u) a b) from
    ⟨fun u => (h u).1, fun u => (h u).2⟩
  rintro (⟨g, i⟩ | x)
  · by_cases hn : ∃ q ∈ S.Q, emb s v q.1 = .inl (g, i)
    · obtain ⟨q, hq, hqe⟩ := hn
      obtain ⟨h1, -, -, -, h5⟩ := hQ q hq
      rcases hq0 : q.1 with a0 | k
      · rw [hq0] at hqe h1 h5
        simp only [hasM_iff, List.mem_map] at h5
        obtain ⟨p, hp, hp1⟩ := h5
        have hrow := (hP p hp).2
        rw [hp1] at hrow
        have e1 : (a0.1 : ZMod (4*s+1)) = g ∧ a0.2 = i := by
          have := Sum.inl.inj hqe
          exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
        obtain ⟨rfl, rfl⟩ := e1
        refine row_shift _ _ _ _ ?_ (row_any (by omega) hK2 hs a0.2 _ _ hrow)
        intro a
        rw [NS_ov, NB_row]
        exact ov_row (by omega) a0 h1 (S.W a0.2) a S.Q hq1
      · rw [hq0] at hqe
        simp [emb] at hqe
    · refine row_shift g i _ _ ?_ (row_any (by omega) hK2 hs i _ _ (hR i (List.mem_finRange i)))
      intro a
      have : S.Q.find? (fun q => decide (emb s v q.1 = .inl (g, i) ∧ emb s v q.2.1 = shv s v g a)) =
          none := by
        rw [List.find?_eq_none]
        intro q hq h
        simp only [decide_eq_true_eq] at h
        exact hn ⟨q, hq, h.1⟩
      rw [NS, this]
      exact NB_row S g i a
  · constructor
    · intro w hw
      unfold NS
      cases hf : S.Q.find? (fun q => decide (emb s v q.1 = .inr x ∧ emb s v q.2.1 = w)) with
      | some q =>
        have h1 := hQ q (List.mem_of_find?_eq_some hf)
        have h2 : emb s v q.1 = .inr x ∧ emb s v q.2.1 = w := by simpa using List.find?_some hf
        simp only
        rw [← h2.1]
        exact fun e => h1.2.2.2.1 (emb_sm (s := s) (B := 3) (by omega) h1.2.2.1 h1.1 e)
      | none =>
        rcases w with w | y
        · simp [NB]
        · simpa [NB] using hw.symm
    · intro a b ha hb
      refine vor_row (by omega) x (S.P x) S.Q (C.vx x) (hV x (List.mem_finRange x)) _ ?_ ?_ a b
        ha.symm hb.symm
      · intro a b ha h
        have key : ∀ Q : List (Code v × Code v × Code v), (∀ q ∈ Q, sm 3 q.2.1 = true) →
            nxV x (S.P x) a Q = some b →
            ov s Q (.inr x) (emb s v a) (NB S s (.inr x) (emb s v a)) = emb s v b := by
          intro Q
          induction Q with
          | nil =>
            intro _ h
            rcases a with w | k
            · obtain rfl := (Option.some.inj h)
              simp [ov, NB, emb, vD, c]
            · simp [nxV] at h
          | cons q Q ih =>
            intro hs3 h
            rw [ov_cons]
            unfold nxV at h
            have e1 : emb s v q.1 = .inr x ↔ q.1 = .inr x := by
              rcases q.1 with y | y <;> simp [emb]
            have h3 : sm 21 q.2.1 = true := sm_mono (hs3 q (by simp))
            have e2 : emb s v q.2.1 = emb s v a ↔ q.2.1 = a :=
              ⟨emb_sm (by omega) h3 ha, fun e => by rw [e]⟩
            by_cases hc : q.1 = .inr x ∧ q.2.1 = a
            · rw [if_pos hc] at h
              rw [if_pos ⟨e1.2 hc.1, e2.2 hc.2⟩, Option.some.inj h]
            · rw [if_neg hc] at h
              rw [if_neg fun e => hc ⟨e1.1 e.1, e2.1 e.2⟩]
              exact ih (fun q hq => hs3 q (List.mem_cons_of_mem _ hq)) h
        exact key S.Q (fun q hq => (hQ q hq).2.1) h
      · intro w w1 w2
        have : S.Q.find? (fun q => decide (emb s v q.1 = .inr x ∧
            emb s v q.2.1 = .inl (c s w.1 w.2))) = none := by
          rw [List.find?_eq_none]
          intro q hq h
          simp only [decide_eq_true_eq] at h
          exact sm_far w1 w2 (hQ q hq).2.1 h.2
        rw [NS, this]
        simp [NB, vD, c]
end RYSpec
namespace RYSpec
open RYFam
def par (i : Fin 3) (e : ℤ) : Bool := if i = 1 then decide (e % 2 = 1) else decide (e % 2 = 0)
theorem par_iff (i : Fin 3) (e : ℤ) : par i e = true ↔ H i e := by
  rcases f3 i with rfl | rfl | rfl <;> simp [par, H]
def in2 (i : Fin 3) (K e : ℤ) : Bool := cond (par i e) (decide (K ≤ e)) (decide (e ≤ -K))
theorem in2_iff (i : Fin 3) (K e : ℤ) : in2 i K e = true ↔ (H i e ∧ K ≤ e) ∨ (¬ H i e ∧ e ≤ -K) := by
  unfold in2
  by_cases h : H i e
  · simp [(par_iff i e).2 h, h]
  · have : par i e = false := by
      rw [← Bool.not_eq_true, par_iff]; exact h
    simp [this, h]
def innerF (i : Fin 3) (K : ℤ) (a : ℤ × Fin 3) : Bool :=
  if a.2 = i then decide (a.1 % 2 = 0) && (in2 i K (a.1/2) || in2 i K (-(a.1/2) - 2 * ga i))
  else if a.2 = i+1 then in2 i K (a.1 - al 1 i) || in2 i K (-a.1 - 2 * ga i + al 1 i)
  else in2 i K (-a.1 - 2 * ga i + be 1 i) || in2 i K (a.1 - dl i - be 1 i)
theorem in2_inner {i : Fin 3} {K e : ℤ} {a : ℤ × Fin 3} (h : in2 i K e = true)
    (h1 : -(2*K+12) < e ∧ e < 2*K+12) (hb : blk 1 i e a) : inner 1 i K a = true := by
  rcases (in2_iff i K e).1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact inner_pos 1 i K e a h2 h3 h1.2 hb
  · exact inner_neg 1 i K e a h2 h3 (by omega) hb
theorem innerF_iff (i : Fin 3) (K : ℤ) (a : ℤ × Fin 3) (ha : -(2*K+6) ≤ a.1 ∧ a.1 ≤ 2*K+6) :
    innerF i K a = true ↔ inner 1 i K a = true := by
  obtain ⟨z, j⟩ := a
  simp only at ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bnd i
  have b7 : -4 ≤ dl i ∧ dl i ≤ 2 := by revert i; decide
  constructor
  · intro h
    simp only [innerF] at h
    split_ifs at h with h1 h2
    · subst h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      obtain ⟨h0, h | h⟩ := h
      · exact in2_inner h (by omega) (.inl (congrArg₂ Prod.mk (by omega) rfl))
      · exact in2_inner h (by omega) (.inr (.inr (.inr (.inl (congrArg₂ Prod.mk (by omega) rfl)))))
    · subst h2
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact in2_inner h (by omega) (.inr (.inl (congrArg₂ Prod.mk (by omega) rfl)))
      · exact in2_inner h (by omega) (.inr (.inr (.inl (congrArg₂ Prod.mk (by omega) rfl))))
    · have hj : j = i-1 := by
        rcases f3j i j with e | e | e
        exacts [absurd e h1, absurd e h2, e]
      subst hj
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact in2_inner h (by omega)
          (.inr (.inr (.inr (.inr (.inl (congrArg₂ Prod.mk (by omega) rfl))))))
      · exact in2_inner h (by omega)
          (.inr (.inr (.inr (.inr (.inr (congrArg₂ Prod.mk (by omega) rfl))))))
  · intro h
    have : ∃ e, in2 i K e = true ∧ blk 1 i e (z, j) := by
      simp only [RYFam.inner, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h
      obtain ⟨r, hr, h5 | h5⟩ := h
      · exact ⟨_, (in2_iff _ _ _).2 (.inl ⟨h5.1, by omega⟩), h5.2⟩
      · exact ⟨_, (in2_iff _ _ _).2 (.inr ⟨h5.1, by omega⟩), h5.2⟩
    obtain ⟨e, h1, h2⟩ := this
    have c1 := f3a i
    have c2 := f3b i
    have c3 := f3c i
    unfold innerF
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;> obtain ⟨h3, rfl⟩ := Prod.ext_iff.1 h2 <;>
      simp only at h3 <;> subst h3
    · simp only [if_true]
      rw [show 2*e/2 = e by omega, h1]; simp
    · simp only [c1, if_false, if_true]
      rw [show e + al 1 i - al 1 i = e by ring, h1]; simp
    · simp only [c1, if_false, if_true]
      rw [show -(-e - 2 * ga i + al 1 i) - 2 * ga i + al 1 i = e by ring, h1]; simp
    · simp only [if_true]
      rw [show -((-2*e - 4 * ga j)/2) - 2 * ga j = e by omega, h1]
      simp only [Bool.or_true, Bool.and_true, decide_eq_true_eq]; omega
    · simp only [c2, c3, if_false]
      rw [show -(-e - 2 * ga i + be 1 i) - 2 * ga i + be 1 i = e by ring, h1]; simp
    · simp only [c2, c3, if_false]
      rw [show e + dl i + be 1 i - dl i - be 1 i = e by ring, h1]; simp
def genD (i : Fin 3) (K : ℤ) (a : ℤ × Fin 3) : Bool :=
  (decide (a.2 = i) && decide (a.1 % 2 = 1)) || innerF i K a
def keyF {v : ℕ} (i : Fin 3) (K : ℤ) : Code v → Bool
  | .inl a => decide (-(2*K+6) ≤ a.1) && (decide (a.1 ≤ 2*K+6) && !(genD i K a))
  | .inr _ => true
theorem keyF_ok {v : ℕ} {i : Fin 3} {K : ℤ} {x : Code v} (h : keyF i K x = true) :
    keyOK 1 i K x = true := by
  rcases x with a | k
  · simp only [keyF, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', genD,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [keyOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨⟨⟨h1, h2⟩, ?_⟩, by tauto⟩
    rw [← Bool.not_eq_true] at h4 ⊢
    rwa [innerF_iff i K a ⟨h1, h2⟩] at h4
  · rfl
def enc {v : ℕ} : Code v → ℕ
  | .inl a => v + (3 * (a.1 + 100).toNat + a.2.val)
  | .inr k => k.val
def mask {v : ℕ} : List (Code v) → ℕ
  | [] => 0
  | a :: l => 2 ^ enc a ||| mask l
def hasK {v : ℕ} (m : ℕ) (a : Code v) : Bool := sm 99 a && m.testBit (enc a)
theorem hasK_ok {v : ℕ} {a : Code v} : ∀ l : List (Code v), hasK (mask l) a = true → a ∈ l := by
  intro l
  induction l with
  | nil => intro h; simp [hasK, mask] at h
  | cons b l ih =>
    intro h
    simp only [hasK, mask, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at h
    obtain ⟨h1, h2 | h2⟩ := h
    · rw [Nat.testBit_two_pow] at h2
      have h3 : enc b = enc a := by simpa using h2
      suffices e : a = b by rw [e]; exact List.mem_cons_self
      rcases a with ⟨z, j⟩ | k <;> rcases b with ⟨z', j'⟩ | k' <;>
        simp only [enc, sm, decide_eq_true_eq] at h1 h3
      · have h4 := j.isLt
        have h5 := j'.isLt
        have h6 : z = z' := by omega
        have h7 : j = j' := Fin.ext (by omega)
        rw [h6, h7]
      · have := k'.isLt; omega
      · have := k.isLt; omega
      · rw [Fin.ext h3]
    · exact List.mem_cons_of_mem _ (ih (by simp [hasK, h1, h2]))
def stp {v : ℕ} (K : ℤ) (i : Fin 3) (T : List (Code v × Code v)) (a b : Code v) : Bool :=
  keyF i K a && decide (nxT i a T = some b)
def walkF {v : ℕ} (K : ℤ) (i : Fin 3) (T : List (Code v × Code v)) (h : Code v) :
    Code v → List (Code v) → Bool
  | a, [] => stp K i T a h
  | a, b :: l => (stp K i T a b || hasM (a, b) (strands v i K)) && walkF K i T h b l
theorem stp_mem {v : ℕ} {K : ℤ} {i : Fin 3} {T : List (Code v × Code v)} {a b : Code v}
    {C : List (Code v)} (ha : a ∈ C) (h : stp K i T a b = true) : (a, b) ∈ tOf K i T C := by
  simp only [stp, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [tOf, List.mem_filterMap]
  exact ⟨a, ha, by rw [if_pos (keyF_ok h.1), h.2]; rfl⟩
theorem walkF_ok {v : ℕ} {K : ℤ} {i : Fin 3} {T : List (Code v × Code v)} {h : Code v}
    {C : List (Code v)} : ∀ (l : List (Code v)) (a : Code v), (∀ x ∈ a :: l, x ∈ C) →
      walkF K i T h a l = true → walk (tOf K i T C) (tOf K i T C ++ strands v i K) h a l = true := by
  intro l
  induction l with
  | nil =>
    intro a ha hw
    simp only [walk, hasM_iff]
    exact stp_mem (ha a (by simp)) hw
  | cons b l ih =>
    intro a ha hw
    simp only [walkF, Bool.and_eq_true, Bool.or_eq_true, hasM_iff] at hw
    simp only [walk, Bool.and_eq_true, hasM_iff]
    refine ⟨?_, ih b (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hw.2⟩
    rcases hw.1 with h1 | h1
    · exact List.mem_append_left _ (stp_mem (ha a (by simp)) h1)
    · exact List.mem_append_right _ h1
def covF (v : ℕ) (K : ℤ) (i : Fin 3) (m : ℕ) : Bool :=
  ((strands v i K).all fun p => hasK m p.1) &&
  (((List.finRange v).all fun k => hasK m (.inr k : Code v)) &&
  (List.range (4*K+13).toNat).all fun r => (List.finRange 3).all fun j =>
    genD i K ((r:ℤ) - (2*K+6), j) || (hasK m (.inl ((r:ℤ) - (2*K+6), j) : Code v) ||
      decide (((r:ℤ) - (2*K+6), j) = ((0:ℤ), i))))
def rowCF {v : ℕ} (K : ℤ) (i : Fin 3) (T : List (Code v × Code v)) (C : Code v × List (Code v)) : Bool :=
  (T.all fun p => keyF i K p.1 && (sm (2*K+6) p.2 && decide (p.2 ≠ .inl (0, i)))) &&
  (walkF K i T C.1 C.1 C.2 && covF v K i (mask (C.1 :: C.2)))
theorem rowCF_ok {v : ℕ} {K : ℤ} {i : Fin 3} {T : List (Code v × Code v)}
    {C : Code v × List (Code v)} (h : rowCF K i T C = true) : rowC K i T C = true := by
  simp only [rowCF, covF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.mem_range] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [rowC, rowOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    hasM_iff, List.mem_range]
  refine ⟨fun p hp => ⟨keyF_ok (h1 p hp).1, (h1 p hp).2⟩, ⟨⟨walkF_ok _ _ (fun x hx => hx) h2,
    fun p hp => hasK_ok _ (h3 p hp)⟩, fun k hk => hasK_ok _ (h4 k hk)⟩, ?_⟩
  intro r hr j hj
  rcases h5 r hr j hj with h | h | h
  · simp only [genD, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact .inr h
    · exact .inl (.inr ((innerF_iff i K _ (by simp only; omega)).1 h))
  · exact .inl (.inl (.inr (hasK_ok _ h)))
  · exact .inl (.inl (.inl h))
def qx {v : ℕ} (x : Fin v) (Q : List (Code v × Code v × Code v)) : List (Code v × Code v) :=
  match Q with
  | [] => []
  | q :: Q => if q.1 = .inr x then q.2 :: qx x Q else qx x Q
def nxL {v : ℕ} (P : Fin 3 → ℤ × Fin 3) (a : Code v) : List (Code v × Code v) → Option (Code v)
  | [] => match a with
    | .inl w => some (.inl (vD P w))
    | .inr _ => none
  | q :: Q => if q.1 = a then some q.2 else nxL P a Q
theorem nxL_eq {v : ℕ} (x : Fin v) (P : Fin 3 → ℤ × Fin 3) (a : Code v) :
    ∀ Q, nxL P a (qx x Q) = nxV x P a Q := by
  intro Q
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    unfold nxV qx
    by_cases h : q.1 = .inr x
    · rw [if_pos h]
      by_cases h2 : q.2.1 = a
      · rw [if_pos ⟨h, h2⟩, nxL, if_pos h2]
      · rw [if_neg fun e => h2 e.2, nxL, if_neg h2, ih]
    · rw [if_neg h, if_neg fun e => h e.1, ih]
def stV {v : ℕ} (P : Fin 3 → ℤ × Fin 3) (T : List (Code v × Code v)) (a b : Code v) : Bool :=
  sm 21 a && decide (nxL P a T = some b)
def walkV {v : ℕ} (P : Fin 3 → ℤ × Fin 3) (T : List (Code v × Code v)) (c : ℤ) (h : Code v) :
    Code v → List (Code v) → Bool
  | a, [] => stV P T a h
  | a, b :: l => (stV P T a b || hasM (a, b) (vstr v c)) && walkV P T c h b l
theorem stV_mem {v : ℕ} {x : Fin v} {P : Fin 3 → ℤ × Fin 3} {Q : List (Code v × Code v × Code v)}
    {a b : Code v} {C : List (Code v)} (ha : a ∈ C) (h : stV P (qx x Q) a b = true) :
    (a, b) ∈ tV x P Q C := by
  simp only [stV, Bool.and_eq_true, decide_eq_true_eq, nxL_eq] at h
  simp only [tV, List.mem_filterMap]
  exact ⟨a, ha, by rw [if_pos h.1, h.2]; rfl⟩
theorem walkV_ok {v : ℕ} {x : Fin v} {P : Fin 3 → ℤ × Fin 3} {Q : List (Code v × Code v × Code v)}
    {c : ℤ} {h : Code v} {C : List (Code v)} : ∀ (l : List (Code v)) (a : Code v),
      (∀ x ∈ a :: l, x ∈ C) → walkV P (qx x Q) c h a l = true →
      walk (tV x P Q C) (tV x P Q C ++ vstr v c) h a l = true := by
  intro l
  induction l with
  | nil =>
    intro a ha hw
    simp only [walk, hasM_iff]
    exact stV_mem (ha a (by simp)) hw
  | cons b l ih =>
    intro a ha hw
    simp only [walkV, Bool.and_eq_true, Bool.or_eq_true, hasM_iff] at hw
    simp only [walk, Bool.and_eq_true, hasM_iff]
    refine ⟨?_, ih b (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hw.2⟩
    rcases hw.1 with h1 | h1
    · exact List.mem_append_left _ (stV_mem (ha a (by simp)) h1)
    · exact List.mem_append_right _ h1
def vorCF {v : ℕ} (x : Fin v) (P : Fin 3 → ℤ × Fin 3) (Q : List (Code v × Code v × Code v))
    (C : Code v × List (Code v)) : Bool :=
  decide (vOK P (vS P)) &&
  (walkV P (qx x Q) (vS P).c C.1 C.1 C.2 &&
  (((vstr v (vS P).c).all fun p => hasK (mask (C.1 :: C.2)) p.1) &&
  (((List.finRange v).all fun k => decide (k = x) || hasK (mask (C.1 :: C.2)) (.inr k : Code v)) &&
  (List.range 43).all fun r => (List.finRange 3).all fun j =>
    hasK (mask (C.1 :: C.2)) (.inl ((r:ℤ) - 21, j) : Code v) || decide (vin (vS P) ((r:ℤ) - 21) j))))
theorem vorCF_ok {v : ℕ} {x : Fin v} {P : Fin 3 → ℤ × Fin 3} {Q : List (Code v × Code v × Code v)}
    {C : Code v × List (Code v)} (h : vorCF x P Q C = true) : vorC x P Q C = true := by
  simp only [vorCF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [vorC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, hasM_iff]
  exact ⟨h1, walkV_ok _ _ (fun x hx => hx) h2, fun p hp => hasK_ok _ (h3 p hp),
    fun k hk => (h4 k hk).imp id (hasK_ok _), fun r hr j hj => (h5 r hr j hj).symm.imp id (hasK_ok _)⟩
def spF {v : ℕ} (S : Spec v) (l : List ((ℤ × Fin 3) × (Code v × List (Code v)))) : Bool :=
  l.all fun p => decide (-3 ≤ p.1.1 ∧ p.1.1 ≤ 3) && rowCF S.K p.1.2 (qs p.1 S.Q ++ S.W p.1.2) p.2
def baseF {v : ℕ} (S : Spec v) (C : Cert v) : Bool :=
  qOK S C && ((List.finRange 3).all fun i => rowCF S.K i (S.W i) (C.rw i))
def vorF {v : ℕ} (S : Spec v) (C : Cert v) : Bool :=
  (List.finRange v).all fun x => vorCF x (S.P x) S.Q (C.vx x)
theorem rowsOK_of {v : ℕ} {S : Spec v} {C : Cert v} (h1 : baseF S C = true) (h2 : spF S C.sp = true)
    (h3 : vorF S C = true) : rowsOK S C = true := by
  simp only [baseF, spF, vorF, Bool.and_eq_true, List.all_eq_true] at h1 h2 h3
  simp only [rowsOK, Bool.and_eq_true, List.all_eq_true]
  exact ⟨h1.1, fun i hi => rowCF_ok (h1.2 i hi), fun p hp => ⟨(h2 p hp).1, rowCF_ok (h2 p hp).2⟩,
    fun x hx => vorCF_ok (h3 x hx)⟩
def rowsF {v : ℕ} (S : Spec v) (C : Cert v) : Bool := baseF S C && (spF S C.sp && vorF S C)
theorem rowsF_ok {v : ℕ} {S : Spec v} {C : Cert v} (h : rowsF S C = true) : rowsOK S C = true := by
  simp only [rowsF, Bool.and_eq_true] at h
  exact rowsOK_of h.1 h.2.1 h.2.2
end RYSpec
namespace RYSpec
open RYFam
def small {v : ℕ} (K : ℤ) : Code v → Bool
  | .inl a => decide (-(2*K+6) ≤ a.1 ∧ a.1 ≤ 2*K+6)
  | .inr _ => true
theorem emb_small {s v : ℕ} {K : ℤ} (hs : 4*K+20 ≤ 4*s+1)
    (x y : Code v) (hx : small K x = true) (hy : small K y = true)
    (h : emb s v x = emb s v y) : x = y := by
  rcases x with ⟨a, j⟩ | k <;> rcases y with ⟨b, j'⟩ | k'
  · simp only [small, decide_eq_true_eq] at hx hy
    obtain ⟨h1, k, h2⟩ := c_inj s (Sum.inl.inj h)
    have h5 : k = 0 := by
      have : -1 < k ∧ k < 1 := by constructor <;> by_contra hc <;> nlinarith
      omega
    simp only at h1 h2
    subst h5 h1
    simp only [zero_mul, add_zero] at h2
    rw [h2]
  · simp [emb] at h
  · simp [emb] at h
  · simpa [emb] using h
def shc {v : ℕ} (g : ℤ) : Code v → Code v
  | .inl a => .inl (g + a.1, a.2)
  | .inr k => .inr k
theorem emb_shc {s v : ℕ} (g : ℤ) (x : Code v) :
    emb s v (shc g x) = shv s v (g : ZMod (4*s+1)) (emb s v x) := by
  rcases x with a | k
  · simp [emb, shc, shv, c]
  · rfl
theorem shv_shv {s v : ℕ} (g h : ZMod (4*s+1)) (x : Letter s ⊕ Fin v) :
    shv s v g (shv s v h x) = shv s v (g+h) x := by
  rcases x with a | k
  · simp [shv, add_assoc]
  · rfl
theorem shv_zero {s v : ℕ} (x : Letter s ⊕ Fin v) : shv s v 0 x = x := by
  rcases x with a | k
  · simp [shv]
  · rfl
theorem NB_sh {v : ℕ} (S : Spec v) (s : ℕ) (g : ZMod (4*s+1)) (u w : Letter s ⊕ Fin v) :
    NB S s (shv s v g u) (shv s v g w) = shv s v g (NB S s u w) := by
  rcases u with ⟨h, i⟩ | x
  · show shv s v (g+h) (rowF s v 1 i (S.W i) (shv s v (-(g+h)) (shv s v g w))) =
      shv s v g (shv s v h (rowF s v 1 i (S.W i) (shv s v (-h) w)))
    rw [shv_shv, shv_shv, show -(g+h) + g = -h by ring]
  · rcases w with ⟨h, i⟩ | y
    · simp [NB, shv, add_assoc]
    · rfl
def HsL (i : Fin 3) (e : ℤ) : Bool := decide ((0 < e ∧ H i e) ∨ (e < 0 ∧ ¬ H i e))
def gpat (i : Fin 3) (e : ℤ) : List ((ℤ × Fin 3) × (ℤ × Fin 3)) :=
  (if HsL i e then [((2*e, i), (e + al 1 i, i+1)), ((e + al 1 i - 2*e, i+1), (-(2*e), i)),
    ((e + be 1 i, i-1), (2*e, i)), ((-(2*e), i), (e + be 1 i - 2*e, i-1))] else []) ++
  (if HsL (i-1) e then [((-(e + al 1 (i-1)), i-1), (2*e - (e + al 1 (i-1)), i-1))] else []) ++
  (if HsL (i+1) e then [((2*e - (e + be 1 (i+1)), i+1), (-(e + be 1 (i+1)), i+1))] else [])
def gl (i : Fin 3) : List ((ℤ × Fin 3) × (ℤ × Fin 3)) :=
  (List.range 24).flatMap fun r : ℕ => gpat i ((r:ℤ)+1) ++ gpat i (-((r:ℤ)+1))
theorem Orb.shift {s : ℕ} {σ : ℤ} {i j k : Fin 3} {d r d' r' : ℤ} (h : Orb s σ i d j r k)
    (t t' : ℤ) (hd : d = d' + t*(4*s+1)) (hr : r = r' + t'*(4*s+1)) : Orb s σ i d' j r' k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← c_eq s t j hd, ← c_eq s t' k hr]; exact h1
  · rw [← c_eq s (t'-t) k (show r - d = (r'-d') + (t'-t)*(4*s+1) by rw [hd, hr]; ring),
      ← c_eq s (-t) i (show -d = -d' + (-t)*(4*s+1) by rw [hd]; ring)]; exact h2
  · rw [← c_eq s (-t') i (show -r = -r' + (-t')*(4*s+1) by rw [hr]; ring),
      ← c_eq s (t-t') j (show d - r = (d'-r') + (t-t')*(4*s+1) by rw [hd, hr]; ring)]; exact h3
theorem Hs_cases {i : Fin 3} {e : ℤ} (h : HsL i e = true) :
    (0 < e ∧ H i e) ∨ (e < 0 ∧ ¬ H i e) := by simpa [HsL] using h
theorem H_flip (s : ℕ) (i : Fin 3) (e : ℤ) (h : ¬ H i e) : H i (e + (4*s+1)) := by
  rcases f3 i with rfl | rfl | rfl
  · rw [H0] at h ⊢; omega
  · rw [H1] at h ⊢; omega
  · rw [H2] at h ⊢; omega
theorem orbW' (s : ℕ) (hs : 24 < 4*(s:ℤ)+1) (i : Fin 3) (e : ℤ) (h : HsL i e = true)
    (h1 : -24 ≤ e ∧ e ≤ 24) : Orb s 1 i (2*e) i (e + al 1 i) (i+1) := by
  rcases Hs_cases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact orbW s (by omega) 1 i e h2 (by omega) h3
  · exact Orb.shift (orbW s (by omega) 1 i (e + (4*s+1)) (by omega) (by omega) (H_flip s i e h3)) 2 1
      (by ring) (by ring)
theorem orbB' (s : ℕ) (hs : 24 < 4*(s:ℤ)+1) (i : Fin 3) (e : ℤ) (h : HsL i e = true)
    (h1 : -24 ≤ e ∧ e ≤ 24) : Orb s 1 i (e + be 1 i) (i-1) (2*e) i := by
  rcases Hs_cases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact orbB s (by omega) 1 i e h2 (by omega) h3
  · exact Orb.shift (orbB s (by omega) 1 i (e + (4*s+1)) (by omega) (by omega) (H_flip s i e h3)) 1 2
      (by ring) (by ring)
theorem gpat_gen (s : ℕ) (hs : 24 < 4*(s:ℤ)+1) (i : Fin 3) (e : ℤ) (h1 : -24 ≤ e ∧ e ≤ 24)
    (p : (ℤ × Fin 3) × (ℤ × Fin 3)) (hp : p ∈ gpat i e) :
    gen s 1 i (c s p.1.1 p.1.2) = .inl (c s p.2.1 p.2.2) := by
  simp only [gpat, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · split_ifs at hp with h
    · have w := orbW' s hs i e h h1
      have b := orbB' s hs i e h h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact w.1
      · exact w.2.1
      · exact b.1
      · exact b.2.2
    · simp at hp
  · split_ifs at hp with h
    · have w := (orbW' s hs (i-1) e h h1).2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      rw [q2] at w
      exact w
    · simp at hp
  · split_ifs at hp with h
    · have b := (orbB' s hs (i+1) e h h1).2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      rw [q4] at b
      exact b
    · simp at hp
theorem gl_gen (s : ℕ) (hs : 24 < 4*(s:ℤ)+1) (i : Fin 3)
    (p : (ℤ × Fin 3) × (ℤ × Fin 3)) (hp : p ∈ gl i) :
    gen s 1 i (c s p.1.1 p.1.2) = .inl (c s p.2.1 p.2.2) := by
  simp only [gl, List.mem_flatMap, List.mem_range, List.mem_append] at hp
  obtain ⟨r, hr, hp | hp⟩ := hp
  · exact gpat_gen s hs i _ (by omega) p hp
  · exact gpat_gen s hs i _ (by omega) p hp
end RYSpec
namespace RYSpec
open RYFam
def keyIn {v : ℕ} (T : List (Code v × Code v)) (a : Code v) : Bool := T.any fun p => decide (p.1 = a)
theorem keyIn_iff {v : ℕ} (T : List (Code v × Code v)) (a : Code v) :
    keyIn T a = true ↔ ∃ p ∈ T, p.1 = a := by simp [keyIn]
theorem rowF_mem {s v : ℕ} {σ K : ℤ} {i : Fin 3} {T : List (Code v × Code v)}
    (hs : 4*K+20 ≤ 4*s+1) (hsm : ∀ p ∈ T, small K p.1 = true) (hnd : (T.map Prod.fst).Nodup)
    (p : Code v × Code v) (hp : p ∈ T) : rowF s v σ i T (emb s v p.1) = emb s v p.2 := by
  unfold rowF
  cases hf : T.find? (fun q => decide (emb s v q.1 = emb s v p.1)) with
  | none =>
    have := List.find?_eq_none.1 hf p hp
    simp at this
  | some q =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : emb s v q.1 = emb s v p.1 := by simpa using List.find?_some hf
    have h4 := List.inj_on_of_nodup_map hnd h1 hp (emb_small hs q.1 p.1 (hsm q h1) (hsm p hp) h2)
    rw [h4]
theorem rowF_none {s v : ℕ} {σ : ℤ} {i : Fin 3} {T : List (Code v × Code v)} (a b : Letter s)
    (h : ¬ ∃ p ∈ T, emb s v p.1 = .inl a) (hg : gen s σ i a = .inl b) :
    rowF s v σ i T (.inl a) = .inl b := by
  unfold rowF
  rw [List.find?_eq_none.2 (by
    intro p hp hq
    exact h ⟨p, hp, by simpa using hq⟩)]
  simp only [hg]
def memP {α β : Type} [DecidableEq α] [DecidableEq β] (l : List (α × β)) (a : α) (b : β) : Bool :=
  l.any fun q => decide (q.1 = a) && decide (q.2 = b)
theorem memP_iff {α β : Type} [DecidableEq α] [DecidableEq β] (l : List (α × β)) (a : α) (b : β) :
    memP l a b = true ↔ (a, b) ∈ l := by
  simp only [memP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩; exact hq
  · intro h; exact ⟨_, h, rfl, rfl⟩
def WB {v : ℕ} (S : Spec v) : Code v → Code v → Code v → Bool
  | .inl u, y, z => memP (S.W u.2) (shc (-u.1) y) (shc (-u.1) z)
  | .inr x, .inl w, z => decide (z = .inl (w.1 + (S.P x w.2).1, (S.P x w.2).2))
  | .inr _, .inr _, _ => false
def GB {v : ℕ} (S : Spec v) : Code v → Code v → Code v → Bool
  | .inl u, .inl a, .inl b => small S.K (.inl (-u.1 + a.1, a.2) : Code v) &&
      !(keyIn (S.W u.2) (.inl (-u.1 + a.1, a.2))) &&
      memP (gl u.2) (-u.1 + a.1, a.2) (-u.1 + b.1, b.2)
  | _, _, _ => false
def linkA (i : Fin 3) : ℤ × Fin 3 := (-al 1 (i-1), i-1)
def linkB (i : Fin 3) : ℤ × Fin 3 := (-be 1 (i+1), i+1)
def closedOK {v : ℕ} (S : Spec v) (i : Fin 3) : Code v → Bool
  | .inr _ => true
  | .inl κ => decide (κ = linkA i) || decide (κ = linkB i) ||
      (gl i).any fun q => decide (q.1 = κ) &&
        keyIn (S.W κ.2) (.inl (q.2.1 - κ.1, q.2.2)) && keyIn (S.W q.2.2) (.inl (-q.2.1, i))
structure WOK {v : ℕ} (S : Spec v) : Prop where
  hK : 5 ≤ S.K
  sm : ∀ i, ∀ p ∈ S.W i, small S.K p.1 = true
  t1 : ∀ i, ∀ p ∈ S.W i, WB S p.1 p.2 (.inl (0, i)) = true
  t2 : ∀ i, ∀ p ∈ S.W i, WB S p.2 (.inl (0, i)) p.1 = true
  lf : ∀ i, ∀ p ∈ S.W i, p.1.isLeft = true ∨ p.2.isLeft = true
  nd : ∀ i, ((S.W i).map Prod.fst).Nodup
  vx : ∀ i x, keyIn (S.W i) (.inr x) = true
  p1 : ∀ x j, WB S (.inl (0, j)) (.inl (S.P x j)) (.inr x) = true
  p2 : ∀ x j, WB S (.inl (S.P x j)) (.inr x) (.inl (0, j)) = true
  la : ∀ i, keyIn (S.W i) (.inl (linkA i)) = true
  lb : ∀ i, keyIn (S.W i) (.inl (linkB i)) = true
  cl : ∀ i, ∀ p ∈ S.W i, closedOK S i p.1 = true
theorem shc_shc {v : ℕ} (g h : ℤ) (x : Code v) : shc g (shc h x) = shc (g+h) x := by
  rcases x with a | k
  · simp [shc, add_assoc]
  · rfl
theorem shc_zero {v : ℕ} (x : Code v) : shc 0 x = x := by
  rcases x with a | k
  · simp [shc]
  · rfl
theorem WB_sound {v : ℕ} {S : Spec v} (hW : WOK S) {s : ℕ} (hs : 4*S.K+20 ≤ 4*s+1)
    (x y z : Code v) (h : WB S x y z = true) : NB S s (emb s v x) (emb s v y) = emb s v z := by
  rcases x with ⟨g, i⟩ | x
  · simp only [WB, memP_iff] at h
    have h1 := rowF_mem (σ := 1) (i := i) hs (hW.sm i) (hW.nd i) _ h
    show shv s v (g : ZMod (4*s+1)) (rowF s v 1 i (S.W i) (shv s v (-(g : ZMod (4*s+1))) (emb s v y))) = _
    rw [show (-(g : ZMod (4*s+1))) = ((-g : ℤ) : ZMod (4*s+1)) by push_cast; ring, ← emb_shc, h1,
      ← emb_shc, shc_shc, add_neg_cancel, shc_zero]
  · rcases y with ⟨g, i⟩ | y
    · simp only [WB, decide_eq_true_eq] at h
      subst h
      simp [NB, emb, c]
    · simp [WB] at h
theorem GB_sound {v : ℕ} {S : Spec v} {s : ℕ} (hs : 4*S.K+20 ≤ 4*s+1) (hK : 5 ≤ S.K)
    (hW : WOK S)
    (x y z : Code v) (h : GB S x y z = true) : NB S s (emb s v x) (emb s v y) = emb s v z := by
  rcases x with ⟨g, i⟩ | x
  · rcases y with a | y
    · rcases z with b | z
      · simp only [GB, Bool.and_eq_true, memP_iff, Bool.not_eq_true'] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        have h4 := gl_gen s (by omega) i _ h3
        have h5 : ¬ ∃ p ∈ S.W i, emb s v p.1 = .inl (c s (-g + a.1) a.2) := by
          rintro ⟨p, hp, hq⟩
          have := emb_small hs p.1 (.inl (-g + a.1, a.2)) (hW.sm i p hp) h1 hq
          have h6 := (keyIn_iff (S.W i) (.inl (-g + a.1, a.2))).2 ⟨p, hp, this⟩
          rw [h2] at h6; exact Bool.noConfusion h6
        have h6 := rowF_none _ _ h5 h4
        show shv s v (g : ZMod (4*s+1)) (rowF s v 1 i (S.W i) (shv s v (-(g : ZMod (4*s+1)))
          (emb s v (.inl a)))) = _
        rw [show (-(g : ZMod (4*s+1))) = ((-g : ℤ) : ZMod (4*s+1)) by push_cast; ring, ← emb_shc]
        show shv s v (g : ZMod (4*s+1)) (rowF s v 1 i (S.W i) (.inl (c s (-g + a.1) a.2))) = _
        rw [h6]
        simp [shv, emb, c]
      · simp [GB] at h
    · simp [GB] at h
  · simp [GB] at h
theorem NB_zero {v : ℕ} (S : Spec v) (s : ℕ) (i : Fin 3) (a : Letter s ⊕ Fin v) :
    NB S s (.inl (c s 0 i)) a = rowF s v 1 i (S.W i) a := by
  show shv s v ((0:ℤ) : ZMod (4*s+1)) (rowF s v 1 i (S.W i) (shv s v (-((0:ℤ) : ZMod (4*s+1))) a)) = _
  rw [Int.cast_zero, neg_zero, shv_zero, shv_zero]
def isKey {v : ℕ} (S : Spec v) (s : ℕ) (i : Fin 3) (a : Letter s ⊕ Fin v) : Prop :=
  ∃ p ∈ S.W i, emb s v p.1 = a
theorem isKey_of {v : ℕ} {S : Spec v} {s : ℕ} {i : Fin 3} {a : Code v} (h : keyIn (S.W i) a = true) :
    isKey S s i (emb s v a) := by
  obtain ⟨p, hp, rfl⟩ := (keyIn_iff _ _).1 h
  exact ⟨p, hp, rfl⟩
theorem KC {v : ℕ} {S : Spec v} (hW : WOK S) {s : ℕ} (hs : 4*S.K+20 ≤ 4*s+1) (i : Fin 3)
    (κ y : Letter s) (hk : isKey S s i (.inl κ)) (hg : gen s 1 i κ = .inl y) :
    isKey S s κ.2 (.inl (y.1 - κ.1, y.2)) ∧ isKey S s y.2 (.inl (-y.1, i)) := by
  have hK := hW.hK
  obtain ⟨p, hp, hq⟩ := hk
  have hc := hW.cl i p hp
  rcases hp1 : p.1 with κ0 | k
  · rw [hp1] at hq hc
    have hκ : κ = c s κ0.1 κ0.2 := (Sum.inl.inj hq).symm
    simp only [closedOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hc
    rcases hc with (hc | hc) | hc
    · rw [hκ, hc] at hg
      have := linkX s (by omega) 1 i
      rw [show c s (linkA i).1 (linkA i).2 = c s (-al 1 (i-1)) (i-1) from rfl, this] at hg
      exact absurd hg (by simp)
    · rw [hκ, hc] at hg
      have := linkY s (by omega) 1 i
      rw [show c s (linkB i).1 (linkB i).2 = c s (-be 1 (i+1)) (i+1) from rfl, this] at hg
      exact absurd hg (by simp)
    · obtain ⟨q, hq1, ⟨hq2, hq3⟩, hq4⟩ := hc
      have h4 := gl_gen s (by omega) i q hq1
      rw [hq2, ← hκ, hg] at h4
      have hy : y = c s q.2.1 q.2.2 := Sum.inl.inj h4
      subst hκ hy
      refine ⟨?_, ?_⟩
      · have := isKey_of (s := s) hq3
        simpa [emb, c] using this
      · have := isKey_of (s := s) hq4
        simpa [emb, c] using this
  · rw [hp1] at hq; simp [emb] at hq
theorem RB {v : ℕ} {S : Spec v} (hW : WOK S) {s : ℕ} (hs : 4*S.K+20 ≤ 4*s+1) (i : Fin 3)
    (a : Letter s ⊕ Fin v) (ha : a ≠ .inl (c s 0 i)) :
    NB S s a (NB S s (.inl (c s 0 i)) a) = .inl (c s 0 i) ∧
    NB S s (NB S s (.inl (c s 0 i)) a) (.inl (c s 0 i)) = a ∧
    (a.isLeft = true ∨ (NB S s (.inl (c s 0 i)) a).isLeft = true) := by
  have hK := hW.hK
  by_cases hk : isKey S s i a
  · obtain ⟨p, hp, rfl⟩ := hk
    have h1 : NB S s (.inl (c s 0 i)) (emb s v p.1) = emb s v p.2 := by
      rw [NB_zero]; exact rowF_mem hs (hW.sm i) (hW.nd i) p hp
    rw [h1]
    refine ⟨WB_sound hW hs _ _ _ (hW.t1 i p hp), WB_sound hW hs _ _ _ (hW.t2 i p hp), ?_⟩
    have := hW.lf i p hp
    rcases p with ⟨a | a, b | b⟩ <;> simp_all [emb]
  · rcases a with a | x
    · have ha' : a ≠ c s 0 i := fun h => ha (congrArg _ h)
      rcases cover s (by omega) 1 i a ha' with ⟨b, h1, h2, h3⟩ | h | h
      · have e1 : NB S s (.inl (c s 0 i)) (.inl a) = .inl b := by
          rw [NB_zero]; exact rowF_none a b hk h1
        rw [e1]
        have k1 : ¬ isKey S s a.2 (.inl (b.1 - a.1, b.2)) := by
          intro h
          have := (KC hW hs a.2 _ _ h h2).2
          apply hk
          simpa using this
        have k2 : ¬ isKey S s b.2 (.inl (-b.1, i)) := by
          intro h
          have := (KC hW hs b.2 _ _ h h3).1
          apply hk
          simpa using this
        refine ⟨?_, ?_, .inl rfl⟩
        · show shv s v a.1 (rowF s v 1 a.2 (S.W a.2) (.inl (-a.1 + b.1, b.2))) = _
          rw [show -a.1 + b.1 = b.1 - a.1 by ring, rowF_none _ _ k1 h2]
          simp [shv, c]
        · show shv s v b.1 (rowF s v 1 b.2 (S.W b.2) (.inl (-b.1 + ((0:ℤ) : ZMod (4*s+1)), i))) = _
          rw [show -b.1 + ((0:ℤ) : ZMod (4*s+1)) = -b.1 by push_cast; ring, rowF_none _ _ k2 h3]
          simp [shv]
      · exact absurd (isKey_of (s := s) (hW.la i)) (by rw [h] at hk; exact hk)
      · exact absurd (isKey_of (s := s) (hW.lb i)) (by rw [h] at hk; exact hk)
    · exact absurd (isKey_of (s := s) (hW.vx i x)) hk
theorem shv_isLeft {s v : ℕ} (g : ZMod (4*s+1)) (x : Letter s ⊕ Fin v) :
    (shv s v g x).isLeft = x.isLeft := by rcases x with a | k <;> rfl
theorem BT {v : ℕ} {S : Spec v} (hW : WOK S) {s : ℕ} (hs : 4*S.K+20 ≤ 4*s+1)
    (u w : Letter s ⊕ Fin v) (huw : u ≠ w) (hv : u.isLeft = true ∨ w.isLeft = true) :
    NB S s w (NB S s u w) = u ∧ NB S s (NB S s u w) u = w ∧
    (w.isLeft = true ∨ (NB S s u w).isLeft = true) ∧
    ((NB S s u w).isLeft = true ∨ u.isLeft = true) := by
  rcases u with ⟨g, i⟩ | x
  · have hu : (Sum.inl (g, i) : Letter s ⊕ Fin v) = shv s v g (.inl (c s 0 i)) := by simp [shv, c]
    obtain ⟨a, rfl⟩ : ∃ a, w = shv s v g a := ⟨shv s v (-g) w, by rw [shv_shv, add_neg_cancel, shv_zero]⟩
    have ha : a ≠ .inl (c s 0 i) := by rintro rfl; exact huw hu
    obtain ⟨h1, h2, h3⟩ := RB hW hs i a ha
    rw [hu, NB_sh, NB_sh, NB_sh, h1, h2, shv_isLeft, shv_isLeft, shv_isLeft]
    exact ⟨rfl, rfl, h3, .inr rfl⟩
  · rcases w with ⟨g, i⟩ | y
    · have hu : (Sum.inl (g, i) : Letter s ⊕ Fin v) = shv s v g (.inl (c s 0 i)) := by simp [shv, c]
      have hx : (Sum.inr x : Letter s ⊕ Fin v) = shv s v g (.inr x) := rfl
      have e1 : NB S s (.inr x) (.inl (c s 0 i)) = emb s v (.inl (S.P x i)) := by simp [NB, emb, c]
      have h1 := WB_sound hW hs _ _ _ (hW.p1 x i)
      have h2 := WB_sound hW hs _ _ _ (hW.p2 x i)
      rw [hu, hx, NB_sh, NB_sh, NB_sh, e1, shv_isLeft, shv_isLeft, shv_isLeft]
      refine ⟨congrArg _ h1, congrArg _ h2, .inl rfl, .inl rfl⟩
    · simp at hv
end RYSpec
namespace RYSpec
open RYFam
def qk {v : ℕ} (S : Spec v) (a b : Code v) : Bool := S.Q.any fun q => decide (q.1 = a) && decide (q.2.1 = b)
structure QOK {v : ℕ} (S : Spec v) (D : List (Code v × Code v × Code v)) : Prop where
  sm : ∀ q ∈ S.Q, small S.K q.1 = true ∧ small S.K q.2.1 = true
  nd : (S.Q.map fun q => (q.1, q.2.1)).Nodup
  tr : ∀ q ∈ S.Q, memP S.B q.2.1 q.1 = true ∨ (memP S.Q q.2.2 (q.1, q.2.1) = true ∧ memP S.Q q.2.1 (q.2.2, q.1) = true)
  vv : ∀ x y : Fin v, x ≠ y → qk S (.inr x) (.inr y) = true
  cl : ∀ q ∈ S.Q, (q.1.isLeft = false ∧ q.2.1.isLeft = false) ∨
    ∃ d ∈ D, d.1 = q.1 ∧ d.2.1 = q.2.1 ∧ qk S d.2.1 d.2.2 = true ∧ qk S d.2.2 d.1 = true
  dd : ∀ d ∈ D, WB S d.1 d.2.1 d.2.2 = true ∨ GB S d.1 d.2.1 d.2.2 = true
def isQ {v : ℕ} (S : Spec v) (s : ℕ) (u w : Letter s ⊕ Fin v) : Prop :=
  ∃ q ∈ S.Q, emb s v q.1 = u ∧ emb s v q.2.1 = w
theorem isQ_of {v : ℕ} {S : Spec v} {s : ℕ} {a b : Code v} (h : qk S a b = true) :
    isQ S s (emb s v a) (emb s v b) := by
  simp only [qk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q, hq, rfl, rfl⟩ := h
  exact ⟨q, hq, rfl, rfl⟩
theorem NS_mem {v : ℕ} {S : Spec v} {D : List (Code v × Code v × Code v)} (hQ : QOK S D) {s : ℕ}
    (hs : 4*S.K+20 ≤ 4*s+1) (q : Code v × Code v × Code v) (hq : q ∈ S.Q) :
    NS S s (emb s v q.1) (emb s v q.2.1) = emb s v q.2.2 := by
  unfold NS
  cases hf : S.Q.find? (fun p => decide (emb s v p.1 = emb s v q.1 ∧ emb s v p.2.1 = emb s v q.2.1)) with
  | none =>
    have := List.find?_eq_none.1 hf q hq
    simp at this
  | some p =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : emb s v p.1 = emb s v q.1 ∧ emb s v p.2.1 = emb s v q.2.1 := by
      simpa using List.find?_some hf
    have e1 := emb_small hs _ _ (hQ.sm p h1).1 (hQ.sm q hq).1 h2.1
    have e2 := emb_small hs _ _ (hQ.sm p h1).2 (hQ.sm q hq).2 h2.2
    have h4 := List.inj_on_of_nodup_map hQ.nd h1 hq (Prod.ext e1 e2)
    rw [h4]
theorem NS_none {v : ℕ} {S : Spec v} {s : ℕ} {u w : Letter s ⊕ Fin v} (h : ¬ isQ S s u w) :
    NS S s u w = NB S s u w := by
  unfold NS
  rw [List.find?_eq_none.2 (by
    intro p hp hq
    exact h ⟨p, hp, by simpa using hq⟩)]
theorem QC {v : ℕ} {S : Spec v} {D : List (Code v × Code v × Code v)} (hW : WOK S) (hQ : QOK S D)
    {s : ℕ} (hs : 4*S.K+20 ≤ 4*s+1) (u w : Letter s ⊕ Fin v) (h : isQ S s u w)
    (hv : u.isLeft = true ∨ w.isLeft = true) :
    isQ S s w (NB S s u w) ∧ isQ S s (NB S s u w) u := by
  obtain ⟨q, hq, rfl, rfl⟩ := h
  rcases hQ.cl q hq with h | ⟨d, hd, h1, h2, h3, h4⟩
  · exfalso
    obtain ⟨h1, h2⟩ := h
    rcases q with ⟨a | a, b | b, z⟩ <;> simp_all [emb]
  · have e : NB S s (emb s v d.1) (emb s v d.2.1) = emb s v d.2.2 := by
      rcases hQ.dd d hd with h | h
      · exact WB_sound hW hs _ _ _ h
      · exact GB_sound hs hW.hK hW _ _ _ h
    rw [← h1, ← h2, e]
    exact ⟨isQ_of h3, isQ_of h4⟩
theorem NS_tri {v : ℕ} {S : Spec v} {D : List (Code v × Code v × Code v)} (hW : WOK S)
    (hQ : QOK S D) {s : ℕ} (hs : 4*S.K+20 ≤ 4*s+1) (u w : Letter s ⊕ Fin v) (huw : u ≠ w)
    (hb : ¬ ∃ p ∈ S.B, emb s v p.1 = u ∧ emb s v p.2 = w) :
    NS S s (NS S s w u) w = u ∧ NS S s u (NS S s w u) = w := by
  by_cases hk : isQ S s w u
  · obtain ⟨q, hq, rfl, rfl⟩ := hk
    rw [NS_mem hQ hs q hq]
    rcases hQ.tr q hq with h | ⟨h1, h2⟩
    · exact absurd ⟨_, (memP_iff _ _ _).1 h, rfl, rfl⟩ hb
    · exact ⟨NS_mem hQ hs _ ((memP_iff _ _ _).1 h1), NS_mem hQ hs _ ((memP_iff _ _ _).1 h2)⟩
  · have hv : w.isLeft = true ∨ u.isLeft = true := by
      rcases w with a | x
      · exact .inl rfl
      · rcases u with b | y
        · exact .inr rfl
        · have hxy : x ≠ y := by rintro rfl; exact huw rfl
          exact absurd (isQ_of (s := s) (hQ.vv x y hxy)) hk
    obtain ⟨h1, h2, h3, h4⟩ := BT hW hs w u huw.symm hv
    rw [NS_none hk]
    have k1 : ¬ isQ S s u (NB S s w u) := by
      intro h
      have := (QC hW hQ hs _ _ h h3).2
      rw [h1] at this; exact hk this
    have k2 : ¬ isQ S s (NB S s w u) w := by
      intro h
      have := (QC hW hQ hs _ _ h h4).1
      rw [h2] at this; exact hk this
    rw [NS_none k1, NS_none k2]
    exact ⟨h2, h1⟩
theorem inj_of_cyc {V : Type} [Finite V] (f : V → V) (u : V) (hne : ∀ w, u ≠ w → f w ≠ u)
    (hcyc : ∀ a b, u ≠ a → u ≠ b → ∃ k : ℕ, f^[k] a = b) :
    ∀ a b, u ≠ a → u ≠ b → f a = f b → a = b := by
  let g : {w // u ≠ w} → {w // u ≠ w} := fun w => ⟨f w.1, (hne w.1 w.2).symm⟩
  have hg : ∀ (k : ℕ) (x : {w // u ≠ w}), (g^[k] x).1 = f^[k] x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
  have hs : Function.Surjective g := by
    intro b
    obtain ⟨k, hk⟩ := hcyc (f b.1) b.1 (hne b.1 b.2).symm b.2
    refine ⟨g^[k] b, Subtype.ext ?_⟩
    show f (g^[k] b).1 = b.1
    rw [hg, ← Function.iterate_succ_apply' f k, Function.iterate_succ_apply]
    exact hk
  have hi := Finite.injective_iff_surjective.2 hs
  intro a b ha hb h
  exact congrArg Subtype.val (@hi ⟨a, ha⟩ ⟨b, hb⟩ (Subtype.ext h))
theorem letter_card (s v : ℕ) : Fintype.card (Letter s ⊕ Fin v) = 12*s+3+v := by
  rw [Fintype.card_sum, Fintype.card_fin, N0_card]
theorem spec_genus {v : ℕ} (S : Spec v) (D : List (Code v × Code v × Code v)) (hW : WOK S)
    (hQ : QOK S D) (s : ℕ) (hs : 4*S.K+20 ≤ 4*s+1)
    (hr : (∀ u w, u ≠ w → NS S s u w ≠ u) ∧
      (∀ u a b, u ≠ a → u ≠ b → ∃ k : ℕ, (NS S s u)^[k] a = b))
    (hB : ∀ p ∈ S.B, p.1 ≠ p.2)
    (hBs : ∀ p ∈ S.B, small S.K p.1 = true ∧ small S.K p.2 = true)
    (hF : 3*(2 + (12*s+3+v)*((12*s+3+v)-1)/2) + S.B.length ≤
      3*(2*OMA.S_mo_106746.completeGenus (12*s+3+v) + (12*s+3+v)) +
      (12*s+3+v)*((12*s+3+v)-1) + (if S.B.length = 0 then 0 else 3))
    (hB2 : S.B.length ≤ (12*s+3+v)*((12*s+3+v)-1)) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+v))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+v) := by
  classical
  have hK := hW.hK
  let bad : Finset ((Letter s ⊕ Fin v) × (Letter s ⊕ Fin v)) :=
    (S.B.map fun p => (emb s v p.1, emb s v p.2)).toFinset
  have hc : bad.card ≤ S.B.length := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
  have hc0 : bad.card = 0 → S.B.length = 0 := by
    intro h
    have h1 := List.toFinset_eq_empty_iff _ |>.1 (Finset.card_eq_zero.1 h)
    rw [List.map_eq_nil_iff.1 h1]; rfl
  refine genus_of_next (12*s+3+v) (letter_card s v) (by omega) (NS S s) bad hr.1 ?_ hr.2 ?_ ?_ ?_
  · intro u a b ha hb h
    exact inj_of_cyc (NS S s u) u (hr.1 u) (hr.2 u) a b ha hb h
  · intro u w huw hb
    refine NS_tri hW hQ hs u w huw ?_
    rintro ⟨p, hp, h1, h2⟩
    exact hb (List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, by rw [h1, h2]⟩))
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    exact fun h => hB q hq (emb_small hs _ _ (hBs q hq).1 (hBs q hq).2 h)
  · by_cases h0 : bad.card = 0
    · rw [hc0 h0] at hF
      simp only [h0, if_true] at hF ⊢
      omega
    · have h1 : S.B.length ≠ 0 := by omega
      rw [if_neg h1] at hF
      rw [if_neg h0]
      omega
end RYSpec
namespace RYSpec
open RYFam
def dc {v : ℕ} [NeZero v] (c : ℕ) : Code v :=
  if c < 210 then .inl (((c/3 : ℕ) : ℤ) - 35, Fin.ofNat 3 c) else .inr (Fin.ofNat v (c - 210))
def dl {v : ℕ} [NeZero v] : ℕ → ℕ → List (Code v)
  | 0, _ => []
  | n+1, N => dc (N % 256) :: dl n (N / 256)
def dp {v : ℕ} [NeZero v] : ℕ → ℕ → List (Code v × Code v)
  | 0, _ => []
  | n+1, N => (dc (N % 256), dc (N / 256 % 256)) :: dp n (N / 65536)
def dt {v : ℕ} [NeZero v] : ℕ → ℕ → List (Code v × Code v × Code v)
  | 0, _ => []
  | n+1, N => (dc (N % 256), dc (N / 256 % 256), dc (N / 65536 % 256)) :: dt n (N / 16777216)
def dh {v : ℕ} [NeZero v] (n N : ℕ) : Code v × List (Code v) := (dc (N % 256), dl n (N / 256))
theorem large {v : ℕ} (S : Spec v) (D : List (Code v × Code v × Code v)) (C : Cert v) (hW : WOK S)
    (hQ : QOK S D) (hC : rowsOK S C = true) (b : ℕ) (hb : S.B.length = b)
    (hB : ∀ p ∈ S.B, p.1 ≠ p.2)
    (hBs : ∀ p ∈ S.B, small S.K p.1 = true ∧ small S.K p.2 = true) (h8 : b ≤ 8)
    (s : ℕ) (hs : 4*S.K+20 ≤ 4*s+1)
    (hF : 3*(2 + (12*s+3+v)*((12*s+3+v)-1)/2) + b ≤
      3*(2*OMA.S_mo_106746.completeGenus (12*s+3+v) + (12*s+3+v)) +
      (12*s+3+v)*((12*s+3+v)-1) + (if b = 0 then 0 else 3)) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+v))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+v) := by
  have hK := hW.hK
  refine spec_genus S D hW hQ s hs (rows_ok S C hC s hs) hB hBs (by rw [hb]; exact hF) ?_
  rw [hb]
  have h : 1 * 8 ≤ (12*s+3+v)*((12*s+3+v)-1) := Nat.mul_le_mul (by omega) (by omega)
  omega
end RYSpec

namespace RYSpec
open RYFam
def spec2 : Spec 2 where
  K := 6
  W := ![dp 4 0xd36768d3d2686ad2, dp 4 0xd36e6cd36bd2d269, dp 4 0x67d3d36c6cd2d26a]
  P := ![![(-1, 2), (0, 0), (0, 1)], ![(-1, 1), (1, 2), (1, 0)]]
  Q := dt 8 0xd368d274d2d370d374d37470d270d367d3d268d267d26768
  B := dp 8 0xd268d3d274d37074d370d2d367d26867
def cert2 : Cert 2 where
  rw := ![dh 34 0x4b8d7a5645587681745c515e70756e625d646ad268d36763656b6f6d61575f717b735b, dh 35 0x7c465a788277655e666cd36e706f6358627a883a547e8e7d5f52607276716bd269646874, dh 34 0x4d8f795b5360788373615f6672776d67d36cd26a716f696564707d7563595e76897b5d]
  sp := [((-1, 1), dh 35 0x7c465a788277655e666cd36e706f6358627a883a547e8e7d5f52607276716bd269646874), ((-1, 2), dh 34 0x4d8f795b5360788373615f6672776d67d36cd26a716f696564707d7563595e76897b5d), ((2, 1), dh 35 0x7c465a788277655e666cd36e706f6358627a883a547e8e7d5f52607276716bd269646874), ((3, 2), dh 34 0x4d8f795b5360788373615f6672776d67d36cd26a716f696564707d7563595e76897b5d)]
  vx := ![dh 70 0x8a45464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f6061626364656667d368696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f80818283848586878889, dh 70 0x488d8c888a898587868284837f81807c7e7d797b7a767877737574d27072716d6f6e6a6c6b6769686466656163625e605f5b5d5c585a595557565254534f51504c4e4d494b4a46]
theorem wok2 : WOK spec2 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem qok2 : QOK spec2 (dt 6 0xd267686768d268d2677470d370d374d37470) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk2 : rowsOK spec2 cert2 = true := rowsF_ok (by decide +kernel)
theorem large2 (s : ℕ) (hs : 44 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+2))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+2) := by
  refine large spec2 _ cert2 wok2 qok2 chk2 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(6:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+2)*((12*s+3+2)-1) = 144*(s*s) + 108*s + 20 := by
    rw [show (12*s+3+2)-1 = 12*s+4 by omega]; ring
  have h2 : ((12*s+3+2)-3)*((12*s+3+2)-4) = 144*(s*s) + 36*s + 2 := by
    rw [show (12*s+3+2)-3 = 12*s+2 by omega, show (12*s+3+2)-4 = 12*s+1 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec
namespace RYSpec
open RYFam
def spec3 : Spec 3 where
  K := 8
  W := ![dp 23 0x6ad4d46e5d6470756f7b7563575d6d6b67d3d3685f717b736157656a645f6ed2d26762616b65716d6362686f5e70, dp 23 0xd4696bd46f636866d36c71d360726965656f5864767c705e5e687476d2746cd2726b777064716e62666e63587c75, dp 23 0xd46a66d4696dd3646cd35965777d715f7d756359706f75706d61d26661d26a7265696f71645e5f6773776763726c]
  P := ![![(-1, 1), (3, 2), (-1, 0)], ![(-1, 2), (1, 0), (-2, 1)], ![(1, 2), (0, 0), (0, 1)]]
  Q := dt 33 0xd3d2d4d2d4d3d4d3d2d266d466d4d2d4d2666471d371d364d36471d36cd26cd2d3d2d36c666bd36bd366d3666b646b666b666466646bd36a646a64d364d36ad26a716a71d271d26a716a6c6a6c716c716a6c6bd26ad26cd36c6ad46ad36bd3d4d2d46b
  B := dp 6 0xd26b6cd26a6cd36ad4d36bd4
def cert3 : Cert 3 where
  rw := ![dh 47 0x3f99805039527c8d7a5645587681745c515e7075636261575d645f716d6b656ad46ed267d3686f7b735b4b5977877955, dh 48 0x883a547e8e7d5f5260726bd469656f63586471d36cd274767c755d4c5c80942e4e849a8359465a788277705e68666e627a, dh 47 0x419b7f55475a7e8f795b5360788373777d75706f715f67635965696d61d266d46a726cd3645e76897b5d4d587c958157]
  sp := [((-2, 1), dh 48 0x883a547e8e7d5f5260726bd469656f635864716cd274767c755d4c5c80942e4e849a8359465a788277d3705e68666e627a), ((-1, 0), dh 47 0x3f99805039527c8d7a5645587681745c515e7075636261575d645f716d6b656ad4d2676ed3686f7b735b4b5977877955), ((0, 1), dh 48 0x883a547e8e7d5f5260726bd469656f635864d36c71d274767c755d4c5c80942e4e849a8359465a788277705e68666e627a), ((0, 2), dh 47 0x419b7f55475a7e8f795b5360788373777d75706f715f67635965696d61d2d46a726cd366645e76897b5d4d587c958157), ((1, 0), dh 47 0x3f99805039527c8d7a5645587681745c515e7075636261575d645f716d6b656ad46e67d2d3686f7b735b4b5977877955), ((2, 2), dh 47 0x419b7f55475a7e8f795b5360788373777d75706f715f67635965696d61d26466d46a726cd35e76897b5d4d587c958157)]
  vx := ![dh 71 0x488d92888a8f85878c8284897f81867c7e83797b8076787d73757a7072776d6f746a7167696e6466d4d36c6b6163685e60655b5d62585a5f55575c5254594f51564c4e53494b5046, dh 72 0x8a45434a4b4950514f5657555c5d5b6263616869676e6f6d7475737a7b7980817f868742404748464d4e4c535452595a585f605e65666b6cd2d46a647172707778767d7e7c83848289, dh 71 0x488d8e8f8a8b8c8788898485868182837e7f807b7c7d78797a7576777273746f70716c6d6e696a6bd3d26667686364656061625d5e5f5a5b5c5758595455565152534e4f504b4c4d]
theorem wok3 : WOK spec3 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem qok3 : QOK spec3 (dt 27 0x6664d364d366d36664d26c716c71d271d26cd46b666b66d466d46b666bd26bd266d2666b646bd36bd364d3646bd36a716a71d371d36ad26a6c6a6cd26cd26a716a646a647164716a6c6ad36ad36cd36c6a) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk3 : rowsOK spec3 cert3 = true := rowsF_ok (by decide +kernel)
theorem large3 (s : ℕ) (hs : 52 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+3))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+3) := by
  refine large spec3 _ cert3 wok3 qok3 chk3 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(8:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+3)*((12*s+3+3)-1) = 144*(s*s) + 132*s + 30 := by
    rw [show (12*s+3+3)-1 = 12*s+5 by omega]; ring
  have h2 : ((12*s+3+3)-3)*((12*s+3+3)-4) = 144*(s*s) + 60*s + 6 := by
    rw [show (12*s+3+3)-3 = 12*s+3 by omega, show (12*s+3+3)-4 = 12*s+2 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec
namespace RYSpec
open RYFam
def spec4 : Spec 4 where
  K := 8
  W := ![dp 24 0x5f6b6ad5d56e68d4d46d67d3d3627571655d5d616d756f6a6463626861736ed2d2677064575f717b63656b6f5e577b70, dp 24 0xd5696bd5777c5865646b7170d46866d4d36c68d37266696f7c726058d26e6cd25e636f767671655e70746e6474626375, dp 24 0x7775695f5f717d776559d56a66d5705e6a64d46c6dd4d36d72d3636f71726c65d26667d26470756361676f695961737d]
  P := ![![(-1, 1), (1, 2), (-1, 0)], ![(-3, 2), (1, 0), (1, 1)], ![(1, 1), (-1, 2), (1, 0)], ![(1, 2), (0, 0), (0, 1)]]
  Q := dt 141 0x6864666466686668646f636863686f686f63686367636768676863706e646e647064706e6e6d6f6d6f6e6f6e6d656c666c666566656c656b646b646564656b6d6b6f6b6f6d6f6d6b6f6a6e6a6e6f6e6f6a6c6a686a686c686c6a6569676967656765696d696b696b6d6b6d696a696e696e6a6e6a6967d56dd56d676d67d565d563d563656365d564d566d566646664d563d569d569636963d56ed567d5676e676ed56bd56cd56c6b6c6bd56ad568d5686a686ad567d466d466676667d465d46cd46c656c65d46cd46bd46b6c6b6cd46bd470d4706b706bd46ad4d5d4d56ad56ad469d46fd46f696f69d4d5d46dd46dd56dd5d46fd367d3676f676fd368d36fd36f686f68d367d365d365676567d365d3d4d3d465d465d364d3d5d3d564d564d36ed368d3686e686ed36dd36cd36c6d6c6dd36cd370d3706c706cd36bd36ad36a6b6a6bd36ad369d3696a696ad3d4d36dd36dd46dd4d36fd269d2696f696fd268d2d4d2d468d468d266d2d3d2d366d366d264d263d263646364d26ed26dd26d6e6d6ed26ad264d2646a646ad2d5d268d268d568d5d2d4d26ed26ed46ed4d2d3d2d5d2d5d3d5d3d2
  B := dp 0 0x0
def cert4 : Cert 4 where
  rw := ![dh 48 0x3f99805039527c8d7a5645587681745c515e575f6b6f6ad56ed267d36268d46d75717b706463655d61735b4b5977877955, dh 49 0x883a547e8e7d5f526058655e63755d4c5c80942e4e849a8359465a7882777c7266d468d36cd26e646bd5696f76717074627a, dh 48 0x419b7f55475a7e8f795b53607883737d7775636f695f7172d36dd46c65596167d266d56a64705e76897b5d4d587c958157]
  sp := [((-2, 0), dh 48 0x3f99805039527c8d7a5645587681745c515e575f6bd56f6ad267d36268d46d6e75717b706463655d61735b4b5977877955), ((-2, 1), dh 49 0x883a547e8e7d5f526058655e63755d4c5c80942e4e849a8359465a7882777c7266d468d3d56c6e646b7170d2696f7674627a), ((-2, 2), dh 48 0x419b7f55475a7e8f795b53607883737d7775636f6dd3d4726c65596167d266d5695f716a64705e76897b5d4d587c958157), ((-1, 0), dh 48 0x3f99805039527c8d7a5645587681745c515e575f6b67d56ed2d362686f6ad46d75717b706463655d61735b4b5977877955), ((-1, 1), dh 49 0x883a547e8e7d5f526058655e63755d4c5c80942e4e849a8359465a7882777c72d3686cd26e646b66d4696f7671d57074627a), ((-1, 2), dh 48 0x419b7f55475a7e8f795b53607883737d7775636f6dd5d2d46c65596167695f71d372666a64705e76897b5d4d587c958157), ((0, 0), dh 48 0x3f99805039527c8d7a5645587681745c515e575f6b6d75717b706463d56e6ad36268d46fd267655d61735b4b5977877955), ((0, 1), dh 49 0x883a547e8e7d5f526058655e63755d4c5c80942e4e849a8359465a7882777c7266d4d5686cd2646bd3696e6f76717074627a), ((0, 2), dh 48 0x419b7f55475a7e8f795b53607883737d7775636f6d695f7172d36a6465596167d266d56cd4705e76897b5d4d587c958157), ((1, 0), dh 48 0x3f99805039527c8d7a5645587681745c515e575f6b6f6ad36d75717b70646362d468d56ed267655d61735b4b5977877955), ((1, 1), dh 49 0x883a547e8e7d5f526058655e63755d4c5c80942e4e849a8359465a7882777c7266686c6bd26e64d5d4d3696f76717074627a), ((1, 2), dh 48 0x419b7f55475a7e8f795b53607883737d7775636f695f7172d36559616dd4d26a6c6766d564705e76897b5d4d587c958157), ((2, 0), dh 48 0x3f99805039527c8d7a5645587681745c515e575f6b6f6ad56ed263d46d75717b70646867655d62d361735b4b5977877955), ((2, 1), dh 49 0x883a547e8e7d5f52605865d4685e63755d4c5c80942e4e849a8359465a7882777c7266d36cd26e646bd5696f76717074627a)]
  vx := ![dh 72 0x8a454a46484d494b504c4e534f515652545955575c585a5f5b5d625e60656163646a6c716d6ed468d5d3666b67696f7470727773757a76787d797b807c7e837f818682848985878c88, dh 72 0x8a4543414846444b49474e4c4a514f4d5452505755535a58565d5b59605e5c63615f66d2d56462696a6b72706c6dd465676f686e7573717876747b79777e7c7a817f7d848280878583, dh 72 0x488d8c8e8a898b8786888483858180827e7d7f7b7a7c7877797574767271736f6968d26e706b6c65d36dd56a6667636264605f615d5c5e5a595b5756585453555150524e4d4f4b4a4c, dh 72 0x488d8e8f8a8b8c8788898485868182837e7f807b7c7d78797a7576777273746f70716c6b6664d3d2686ad46d676e6963656061625d5e5f5a5b5c5758595455565152534e4f504b4c4d]
theorem wok4 : WOK spec4 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem qok4 : QOK spec4 (dt 129 0x6f636763676f676f63686e6f6e6f686f686e6e6d676d676e676e6d686c666c666866686c706b646b647064706b656b6c6b6c656c656b646a6e6a6e646e646a6f696b696b6f6b6f696569636963656365696a696f696f6a6f6a6968d567d567686768d567d566d566676667d565d564d564656465d564d563d563646364d563d568d568636863d56ed56dd56d6e6d6ed56dd56cd56c6d6c6dd56bd56ad56a6b6a6bd56ad569d5696a696ad567d465d465676567d465d466d466656665d46ed46fd46f6e6f6ed46dd46bd46b6d6b6dd46cd470d4706c706cd46bd46cd46c6b6c6bd46ad468d4686a686ad469d46dd46d696d69d46fd368d3686f686fd368d36ad36a686a68d367d369d369676967d365d367d367656765d364d366d366646664d36ed370d3706e706ed36dd36fd36f6d6f6dd36cd365d3656c656cd36bd36dd36d6b6d6bd36ad36cd36c6a6c6ad36fd26dd26d6f6d6fd268d263d263686368d266d264d264666466d264d268d268646864d26ed269d2696e696ed26ad26ed26e6a6e6ad2) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk4 : rowsOK spec4 cert4 = true := rowsF_ok (by decide +kernel)
theorem large4 (s : ℕ) (hs : 52 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+4))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+4) := by
  refine large spec4 _ cert4 wok4 qok4 chk4 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(8:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+4)*((12*s+3+4)-1) = 144*(s*s) + 156*s + 42 := by
    rw [show (12*s+3+4)-1 = 12*s+6 by omega]; ring
  have h2 : ((12*s+3+4)-3)*((12*s+3+4)-4) = 144*(s*s) + 84*s + 12 := by
    rw [show (12*s+3+4)-3 = 12*s+4 by omega, show (12*s+3+4)-4 = 12*s+3 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec
namespace RYSpec
open RYFam
def spec5 : Spec 5 where
  K := 8
  W := ![dp 25 0x67d6d662616d64d5d568636a706f6a715d616d7568d4d4676f6b65636ed3d373756e625d6bd2d2645e577b705f65575f717b, dp 25 0xd66c6bd67672665e777c58657462d56f68d55e707c766458696371697266d46e6cd470746e64d36860d3d26b6fd263756571, dp 25 0xd66a72d6705e5961737dd56d6cd56364d46c67d46167696fd3666dd365777d715f596672d2696ad27770645f71756f657563]
  P := ![![(-2, 1), (0, 2), (0, 0)], ![(3, 1), (-1, 2), (-1, 0)], ![(-1, 1), (1, 2), (1, 0)], ![(-1, 2), (2, 0), (1, 1)], ![(-3, 2), (1, 0), (0, 1)]]
  Q := dt 71 0x66646564656665666468696769676867686964696869686468646967d665d665676567d665d666d666656665d667d568d568676867d564d5d6d5d664d664d56cd565d5656c656cd5d6d56cd56cd66cd6d564d469d469646964d469d4d6d4d669d669d4d6d468d468d668d6d4d5d466d466d566d5d467d3d6d3d667d667d3d5d3d4d3d4d5d4d5d3d4d365d365d465d4d367d2d4d2d467d467d269d2d5d2d569d569d2d6d264d264d664d6d2d5d2d3d2d3d5d3d5d2d4d268d268d468d4d2d3d2d6d2d6d3d6d3d26cd56b676b6c696c67d567696b69d5
  B := dp 5 0x6bd56c6b676c6967d569
def cert5 : Cert 5 where
  rw := ![dh 49 0x3f99805039527c8d7a5645587681745c515e575f65636a717b706f6bd264d568d467d6625d616d756ed3735b4b5977877955, dh 50 0x883a547e8e7d5f5260d368d56fd26bd66cd46e645865716963755d4c5c80942e4e849a8359465a7882777c7672665e7074627a, dh 49 0x419b7f55475a7e8f795b53607883737d717563645f596167d46cd56dd36672d66ad2696f6577705e76897b5d4d587c958157]
  sp := [((-2, 1), dh 50 0x883a547e8e7d5f5260d368d5d6d26b6cd46f6e645865716963755d4c5c80942e4e849a8359465a7882777c7672665e7074627a), ((-2, 2), dh 49 0x419b7f55475a7e8f795b53607883737d717563645f596167d4d36672d56dd66c6ad2696f6577705e76897b5d4d587c958157), ((-1, 0), dh 49 0x3f99805039527c8d7a5645587681745c515e575f65636a717b706f6bd264d5d46768d6625d616d756ed3735b4b5977877955), ((-1, 1), dh 50 0x883a547e8e7d5f5260d3d668d56b6c6fd2d46e645865716963755d4c5c80942e4e849a8359465a7882777c7672665e7074627a), ((-1, 2), dh 49 0x419b7f55475a7e8f795b53607883737d717563645f5961676c6ad56dd36672d6d4d2696f6577705e76897b5d4d587c958157), ((0, 0), dh 49 0x3f99805039527c8d7a5645587681745c515e575f65636a717b706f6bd2d5676864d4d6625d616d756ed3735b4b5977877955), ((0, 2), dh 49 0x419b7f55475a7e8f795b53607883737d717563645f596167d46cd56dd36672d66ad2696f6577705e76897b5d4d587c958157), ((1, 0), dh 49 0x3f99805039527c8d7a5645587681745c515e575f65636a717b706f6bd26468d467d6d5625d616d756ed3735b4b5977877955)]
  vx := ![dh 74 0x8a4547464b4d4c5153525759585d5f5e636564d6d3d5696b6a6f71707577767b7d7c81838287424443484a494e504f5456555a5c5b6062616668d4676c6e6d727473787a797e807f848685, dh 73 0x488d92948a8f91878c8e84898b8186887e83857b8082787d7f757a7c7277796f74766c7173696e70666b6d63686a6065d4d5d2d6675d62645a5f61575c5e54595b5156584e53554b5052, dh 73 0x488d8c888a898587868284837f81807c7e7d797b7a7678777375747072716d6f6e6a6c6b67d268d6696466d5d3656163625e605f5b5d5c585a595557565254534f51504c4e4d494b4a46, dh 74 0x488d8886878280817c7a7b767475706e6f6a6867656cd66462635e5c5d5856575250514c4a4b908b898a8583847f7d7e7977787371726d6b69d2d3d466615f605b595a5553544f4d4e4947, dh 74 0x8a4543444b494a514f505755565d5b5c63616269d4686f6d6e7573747b797a817f80874240414846474e4c4d5452535a5859605e5f666567d3d264d56c6a6b7270717876777e7c7d848283]
theorem wok5 : WOK spec5 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem qok5 : QOK spec5 (dt 51 0x68d667d667686768d667d669d669676967d665d664d664656465d664d666d666646664d66cd665d6656c656cd667d56cd56c676c67d566d565d565666566d564d569d569646964d56cd56bd56b6c6b6cd569d568d568696869d568d469d469686968d465d466d466656665d464d468d468646864d469d467d467696769d467d365d365676567d367d268d268676867d269d264d264696469d2) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk5 : rowsOK spec5 cert5 = true := rowsF_ok (by decide +kernel)
theorem large5 (s : ℕ) (hs : 52 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+5))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+5) := by
  refine large spec5 _ cert5 wok5 qok5 chk5 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(8:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+5)*((12*s+3+5)-1) = 144*(s*s) + 180*s + 56 := by
    rw [show (12*s+3+5)-1 = 12*s+7 by omega]; ring
  have h2 : ((12*s+3+5)-3)*((12*s+3+5)-4) = 144*(s*s) + 108*s + 20 := by
    rw [show (12*s+3+5)-3 = 12*s+5 by omega, show (12*s+3+5)-4 = 12*s+4 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec
namespace RYSpec
open RYFam
def spec6 : Spec 6 where
  K := 8
  W := ![dp 26 0x5d64707571656f7b7563575d6d736ad7d76b5f7165d6d661645f62675e577b7067d5d56e6bd4d46d61d3d36263686e6f68d2d26a, dp 26 0x6f63777170666064d76971d7d66872d6656f6c6564767c705e586375d56c6bd5d46b66d4d3726ed3d26e69d25862747c7674685e, dp 26 0x5f636f776471655e5965777d715fd76469d77d756359d66f6dd675707072d56a66d5d4696ad4d36772d36c66d26c67d27361616d]
  P := ![![(0, 1), (1, 2), (1, 0)], ![(-3, 2), (3, 0), (-1, 1)], ![(1, 1), (0, 2), (0, 0)], ![(1, 2), (1, 0), (0, 1)], ![(-3, 1), (-1, 2), (2, 0)], ![(0, 2), (0, 0), (-2, 1)]]
  Q := dt 75 0x6766686668676867666f6b676b676f676f6b676b666b666766676b6a696b696b6a6b6a6966d5d7d5d766d766d5d7d5d6d5d6d7d6d7d568d4d6d4d668d668d46bd4d5d4d56bd56bd46ad469d4696a696ad4d6d4d7d4d7d6d7d6d46bd3d4d3d46bd46bd3d7d367d367d767d7d3d6d36fd36fd66fd6d3d5d3d6d3d6d5d6d5d3d4d3d7d3d7d4d7d4d367d2d6d2d667d667d266d2d4d2d466d466d269d2d7d2d769d769d2d7d26ad26ad76ad7d2d6d26bd26bd66bd6d2d5d2d3d2d3d5d3d5d2d4d2d5d2d5d4d5d4d2d3d267d267d367d3d26ad468d6686a6f6ad667d66fd46f676867d4
  B := dp 6 0x68d46a68d66a6fd6676fd467
def cert6 : Cert 6 where
  rw := ![dh 50 0x3f99805039527c8d7a5645587681745c515e575d645f7165d661d36267d56e6f7b70756368d26ad76bd46d735b4b5977877955, dh 51 0x883a547e8e7d5f52606476747c7066d46bd56c656f63755d4c5c80942e4e849a8359465a78827771d769d26ed372d6685e58627a, dh 50 0x419b7f55475a7e8f795b5360788373616dd66f777d757072d367d26c66d56ad469d764715f6359655e76897b5d4d587c958157]
  sp := [((-1, 0), dh 50 0x3f99805039527c8d7a5645587681745c515e575d645f7165d661d36267d5d76b6a6e6f7b70756368d2d46d735b4b5977877955), ((-1, 1), dh 51 0x883a547e8e7d5f52606476747c7066d4726e696bd56c656f63755d4c5c80942e4e849a8359465a78827771d7d3d2d6685e58627a), ((-1, 2), dh 50 0x419b7f55475a7e8f795b5360788373616dd4d66f777d757072d367d26c66d56a69d764715f6359655e76897b5d4d587c958157), ((0, 0), dh 50 0x3f99805039527c8d7a5645587681745c515e575d645f7165d661d36267d56e6f7b70756368d2d76b6ad46d735b4b5977877955), ((0, 1), dh 51 0x883a547e8e7d5f52606476747c7066d4696bd56c656f63755d4c5c80942e4e849a8359465a78827771d7d26ed372d6685e58627a), ((0, 2), dh 50 0x419b7f55475a7e8f795b5360788373616dd6d26c66676f777d757072d3d4d56a69d764715f6359655e76897b5d4d587c958157), ((2, 0), dh 50 0x3f99805039527c8d7a5645587681745c515e575d645f716561d6d36267d56e6f7b70756368d26ad76bd46d735b4b5977877955)]
  vx := ![dh 75 0x488d8c8887868281807c7b7a767574706f6e6ad769686463625e5d5c5857565251504c4b908f8b8a898584837f7e7d7978777372716d6c6bd667d3d5d4666561605f5b5a595554534f4e4d49, dh 74 0x8a453d414840444b43474e464a51494d544c50574f535a52565d555960585c635b5f665e626961656c64686fd6d5d267d7d46b726a6e756d717870747b73777e767a81797d847c80877f83, dh 74 0x488d8f8e8a8c8b8789888486858183827e807f7b7d7c787a797577767274736f71706c6e6d696a66d2d56bd3d7d668676365646062615d5f5e5a5c5b5759585456555153524e504f4b4d4c, dh 75 0x488d8b8c878586817f807b797a7573746f6d6e6967686361625d5b5c575556514f504b908e8f8a88898482837e7c7d7876777270716c6a6bd4d2d3d6d7666465605e5f5a58595452534e4c4d, dh 75 0x8a4541434b4749514d4f5753555d595b635f61696567d26b6d7571737b7779817d7f87423e404844464e4a4c5450525a5658605c5e6662646c68d4d7d5d36f6a726e707874767e7a7c848082, dh 75 0x8a45464d4b4c5351525957585f5d5e6563646b69d26a716f707775767d7b7c838182898742434a4849504e4f5654555c5a5b6260616866d5d6d4d3676e6c6d7472737a7879807e7f8684858c]
theorem wok6 : WOK spec6 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem qok6 : QOK spec6 (dt 45 0x67d766d766676667d76ad769d7696a696ad76fd667d6676f676fd66bd66fd66f6b6f6bd66ad668d6686a686ad666d56bd56b666b66d568d466d466686668d467d468d468676867d46bd469d4696b696bd46ad46bd46b6a6b6ad467d36fd36f676f67d36bd367d3676b676bd367d26bd26b676b67d266d267d267666766d269d26ad26a696a69d2) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk6 : rowsOK spec6 cert6 = true := rowsF_ok (by decide +kernel)
theorem large6 (s : ℕ) (hs : 52 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+6))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+6) := by
  refine large spec6 _ cert6 wok6 qok6 chk6 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(8:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+6)*((12*s+3+6)-1) = 144*(s*s) + 204*s + 72 := by
    rw [show (12*s+3+6)-1 = 12*s+8 by omega]; ring
  have h2 : ((12*s+3+6)-3)*((12*s+3+6)-4) = 144*(s*s) + 132*s + 30 := by
    rw [show (12*s+3+6)-3 = 12*s+6 by omega, show (12*s+3+6)-4 = 12*s+5 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec
namespace RYSpec
open RYFam
def spec7 : Spec 7 where
  K := 8
  W := ![dp 27 0x6b6167736dd8d865636a706f5d626e75626e6a7065d7d7645763757b6f5d5ed6d66b71d5d56d64d4d46868d3d36761d2d25f7b715f57, dp 27 0x7274766c605ed86665d8696370696364d7716fd75e707c766458777c5865d67571d6d56b66d5d46f6bd47462d3686cd3d2726ed2686e, dp 27 0x6169d8706fd872667772665fd76f64d7705ed66469d6d5636ad5d46a6cd45961737dd36c6dd3d26775d26375716d676565777d715f59]
  P := ![![(-4, 2), (3, 0), (-1, 1)], ![(-1, 1), (-1, 2), (1, 0)], ![(-1, 2), (2, 0), (0, 1)], ![(1, 1), (0, 2), (-2, 0)], ![(0, 2), (4, 0), (-2, 1)], ![(-2, 1), (2, 2), (2, 0)], ![(-2, 2), (-1, 0), (2, 1)]]
  Q := dt 99 0x706b6c6b6c706c706b6f6a6e6a6e6f6e6f6a686a6c6a6c686c686a6b6a6f6a6f6b6f6b6a6bd86cd86c6b6c6bd86fd771d7716f716fd768d7d8d7d868d868d76bd76ad76a6b6a6bd76cd6d7d6d76cd76cd6d6d5d8d5d8d6d8d6d571d4d6d4d671d671d46fd4d7d4d76fd76fd46cd46ed46e6c6e6cd46bd4d5d4d56bd56bd4d8d470d470d870d8d4d7d46ad46ad76ad7d4d6d46fd46fd66fd6d4d5d4d8d4d8d5d8d5d46cd368d3686c686cd36bd3d4d3d46bd46bd3d8d3d6d3d6d8d6d8d3d7d3d5d3d5d7d5d7d3d6d3d7d3d7d6d7d6d3d5d36ad36ad56ad5d36ed2d6d2d66ed66ed2d8d2d3d2d3d8d3d8d2d7d2d8d2d8d7d8d7d2d6d2d5d2d5d6d5d6d2d5d2d7d2d7d5d7d5d2d4d26ad26ad46ad4d2d3d2d4d2d4d3d4d3d2d8d36c706cd871d8706a7071d3716a6c6ad3
  B := dp 6 0x6cd3d86c70d871706a71d36a
def cert7 : Cert 7 where
  rw := ![dh 51 0x3f99805039527c8d7a5645587681745c515ed66b61d25f57636a706f5d626e757b71d56dd865d764d468d367735b4b5977877955, dh 52 0x883a547e8e7d5f52605e706963645865d866d56bd46fd771d6755d4c5c80942e4e849a8359465a7882777c766cd3686ed27274627a, dh 51 0x419b7f55475a7e8f795b53607883737d716dd36cd46ad56375d267657772665f596169d664d76fd8705e76897b5d4d587c958157]
  sp := [((-1, 2), dh 51 0x419b7f55475a7e8f795b53607883737d716d6fd36cd46ad56375d267657772665f596169d664d7d8705e76897b5d4d587c958157), ((0, 1), dh 52 0x883a547e8e7d5f52605e706963645865d866d5d371d6755d4c5c80942e4e849a8359465a7882777c766c686e6f6bd7d4d27274627a), ((0, 2), dh 51 0x419b7f55475a7e8f795b53607883737d716dd3d4d56375d267657772665f596169d664d76a6fd86c705e76897b5d4d587c958157), ((1, 0), dh 51 0x3f99805039527c8d7a5645587681745c515ed6d764d46b61d25f57636a706f5d626e757b71d56d68d8d36567735b4b5977877955), ((1, 2), dh 51 0x419b7f55475a7e8f795b53607883737d716dd36c67657772665f596169d46ad56375d2d664d76fd8705e76897b5d4d587c958157), ((2, 0), dh 51 0x3f99805039527c8d7a5645587681745c515ed6d4d76b61d25f57636a706f5d626e757b71d56dd8656468d367735b4b5977877955), ((2, 1), dh 52 0x883a547e8e7d5f52605e70696364586566d56bd8d46fd771d6755d4c5c80942e4e849a8359465a7882777c766cd3686ed27274627a), ((2, 2), dh 51 0x419b7f55475a7e8f795b53607883737d716dd36cd4d6646ad56375d267657772665f596169d76fd8705e76897b5d4d587c958157)]
  vx := ![dh 76 0x8a453d414b434751494d574f535d5559635b5f6961656f676b756d717b737781797d87423a3e4840444e464a544c505a525660585c665e626c6468726ad4d3d8d7d5d66e7870747e767a847c80, dh 75 0x8a4544464847494b4a4c4e4d4f5150525453555756585a595b5d5c5e605f6163626466656769686c6ad5d7d6d8d2d46b6d6f6e707271737574767877797b7a7c7e7d7f818082848385878688, dh 75 0x488d88898a8586878283847f80817c7d7e797a7b76777873747570d8d56bd3d26ad76fd671726d6e6c6768696465666162635e5f605b5c5d58595a5556575253544f50514c4d4e494a4b4647, dh 75 0x8a454d4c48504f4b53524e5655515958545c5b575f5e5a62615d6564606867636bd4d8d6d2d7d36a666e6d6971706c74736f7776727a79757d7c78807f7b83827e8685818988848c8b878f8e, dh 76 0x488d8289877c8381767d7b7077756a71d46f646b695e6563585f5d5259574c5351464d4b90858c8a7f868479807e737a786d7472676ed2d5d8d3d76c6168665b6260555c5a4f565449504e434a, dh 76 0x488d898287837c817d767b777075716fd46a6b6469655e635f585d595257534c514d464b908c858a867f8480797e7a7378746d726e676cd6d3d5d2d8686166625b605c555a564f5450494e4a43, dh 75 0x8a454944484c474b4f4a4e524d515550545853575b565a5e595d615c60645f636762666a65696d68d7d2d3d6d5d4706c6b6f736e727671757974787c777b7f7a7e827d818580848883878b86]
theorem wok7 : WOK spec7 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem qok7 : QOK spec7 (dt 57 0x70d86cd86c706c70d86cd868d8686c686cd86bd870d8706b706bd86fd76ad76a6f6a6fd768d76cd76c686c68d76bd76fd76f6b6f6bd76ad771d7716a716ad76fd671d6716f716fd66cd66ed66e6c6e6cd66ad56bd56b6a6b6ad571d470d470717071d46fd46ed46e6f6e6fd46cd46bd46b6c6b6cd46bd46ad46a6b6a6bd46ad46fd46f6a6f6ad46cd36ad36a6c6a6cd36bd36cd36c6b6c6bd36ad368d3686a686ad36ed26ad26a6e6a6ed2) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk7 : rowsOK spec7 cert7 = true := rowsF_ok (by decide +kernel)
theorem large7 (s : ℕ) (hs : 52 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+7))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+7) := by
  refine large spec7 _ cert7 wok7 qok7 chk7 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(8:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+7)*((12*s+3+7)-1) = 144*(s*s) + 228*s + 90 := by
    rw [show (12*s+3+7)-1 = 12*s+9 by omega]; ring
  have h2 : ((12*s+3+7)-3)*((12*s+3+7)-4) = 144*(s*s) + 156*s + 42 := by
    rw [show (12*s+3+7)-3 = 12*s+7 by omega, show (12*s+3+7)-4 = 12*s+6 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec
namespace RYSpec
open RYFam
def spec8 : Spec 8 where
  K := 8
  W := ![dp 28 0x6bd9d97363757b6f5d57575f717b6f6761636ed8d86d68d7d764706a64d6d6655fd5d561756e625d67d4d46265716ad3d3686dd2d26b5e70, dp 28 0xd96860d96c72d86566d87462d7746fd764636970d66f71d6d56e72d5d46c68d46b7177765e6bd36965d3d2666ed2707c7664585e63587c75, dp 28 0xd9696dd95f717d7765597563d86670d85961737dd76c61d7d6646fd6d57567d56672d46d72d4716a6465776f635f6a5ed3706cd3d26769d2]
  P := ![![(0, 2), (-1, 0), (-1, 1)], ![(-1, 2), (0, 0), (2, 1)], ![(-3, 2), (1, 0), (1, 1)], ![(-3, 1), (1, 2), (4, 0)], ![(-2, 2), (2, 0), (-2, 1)], ![(-2, 1), (3, 2), (1, 0)], ![(1, 1), (-2, 2), (-1, 0)], ![(3, 1), (-1, 2), (0, 0)]]
  Q := dt 122 0x6664686468666866646e6c706c706e706e6c68696d696d686d68696b696469646b646b696ad966d9666a666ad968d7d8d7d868d868d7d8d7d9d7d9d8d9d8d76bd669d6696b696bd6d9d668d668d968d9d6d7d6d9d6d9d7d9d7d6d9d5d8d5d8d9d8d9d5d7d5d6d5d6d7d6d7d5d6d564d564d664d6d564d4d6d4d664d664d46ed4d9d4d96ed96ed4d9d470d470d970d9d4d7d4d5d4d5d7d5d7d4d5d4d8d4d8d5d8d5d468d369d369686968d36ad368d3686a686ad369d3d9d3d969d969d3d9d3d5d3d5d9d5d9d3d8d36dd36dd86dd8d3d7d3d4d3d4d7d4d7d3d6d3d8d3d8d6d8d6d3d4d3d6d3d6d4d6d4d370d26ed26e706e70d268d266d266686668d266d2d4d2d466d466d26dd268d2686d686dd26cd264d2646c646cd26ad269d2696a696ad269d2d7d2d769d769d2d9d26bd26bd96bd9d2d8d2d6d2d6d8d6d8d2d7d2d3d2d3d7d3d7d2d5d26cd26cd56cd5d2d4d2d8d2d8d4d8d4d2d3d2d5d2d5d3d5d3d268d2d96cd968d6686cd26cd6d9d6d2
  B := dp 5 0xd9d268d96c68d66cd2d6
def cert8 : Cert 8 where
  rw := ![dh 52 0x3f99805039527c8d7a5645587681745c515e706ad368d764d665717b6f67d4625d575fd56163756ed86dd26bd9735b4b5977877955, dh 53 0x883a547e8e7d5f5260d968d46c72d56ed266d865d369707c755d4c5c80942e4e849a8359465a788277766463585e6b71d66fd774627a, dh 52 0x419b7f55475a7e8f795b53607883737d776fd664655961d76cd370d86672d46dd969d267d575635f716a5e76897b5d4d587c958157]
  sp := [((-2, 1), dh 53 0x883a547e8e7d5f5260d968d4d6d56e6c72d266d865d369707c755d4c5c80942e4e849a8359465a788277766463585e6b716fd774627a), ((-1, 0), dh 52 0x3f99805039527c8d7a5645587681745c515e706ad368d764d665717b6f676bd2d4625d575fd56163756ed86dd9735b4b5977877955), ((-1, 2), dh 52 0x419b7f55475a7e8f795b53607883737d776fd9d664655961d7d86672d46dd36c70d26967d575635f716a5e76897b5d4d587c958157), ((0, 0), dh 52 0x3f99805039527c8d7a5645587681745c515e706ad2d7646bd665717b6f67d4625d575fd56163756ed86d68d3d9735b4b5977877955), ((0, 1), dh 53 0x883a547e8e7d5f5260d966d865d368d46c72d56ed269707c755d4c5c80942e4e849a8359465a788277766463585e6b71d66fd774627a), ((0, 2), dh 52 0x419b7f55475a7e8f795b53607883737d776fd66964655961d76cd370d86672d46dd9d267d575635f716a5e76897b5d4d587c958157), ((1, 0), dh 52 0x3f99805039527c8d7a5645587681745c515e706ad368d764d665717b6f67d4625d575fd5d26163756ed86d6bd9735b4b5977877955), ((1, 1), dh 53 0x883a547e8e7d5f5260d968d46c72d56ed26566d8d369707c755d4c5c80942e4e849a8359465a788277766463585e6b71d66fd774627a), ((1, 2), dh 52 0x419b7f55475a7e8f795b53607883737d776fd664655961d76cd370d86672d4d9696dd267d575635f716a5e76897b5d4d587c958157), ((2, 1), dh 53 0x883a547e8e7d5f5260d9d46c72d56ed26866d865d369707c755d4c5c80942e4e849a8359465a788277766463585e6b71d66fd774627a)]
  vx := ![dh 77 0x8a45494d4b4f53515559575b5f5d616563676bd9d6d8d466686d716f737775797d7b7f838185898742464a484c504e525654585c5a5e6260646cd5d3d7696a6e707472767a787c807e828684888c, dh 76 0x488d8e898a8b8687888384858081827d7e7f7a7b7c7778797475767172736e6f706b6c6dd8d6d4d7d2d5d969686a6566676263645f60615c5d5e595a5b5657585354555051524d4e4f4a4b4c47, dh 76 0x8a4543414846444b49474e4c4a514f4d5452505755535a58565d5b59605e5c63615f66d2d8d5d7d3d664626967656c6a686f6d6b7270d96e7573717876747b79777e7c7a817f7d848280878583, dh 77 0x488d837f877d798177737b716d756b676f6561695f5b6359555d534f574d495147434b9086828a807c847a767e7470786e6a726864d6d7d4d8d9d3d26c625e665c586056525a504c544a464e4440, dh 77 0x8a4540474b464d514c535752595d585f635e65696b6f6a717570777b767d817c8387423d4448434a4e4950544f565a555c605b62666168d9d7d564d4d3d8d26c676e726d7478737a7e7980847f86, dh 77 0x488d8c8287867c8180767b7a7075746a6f6e6469d2d3d4d5d6d9d8685e6362585d5c5257564c5150464b908f858a897f8483797e7d7378776d7271676c6b6166655b605f555a594f5453494e4d43, dh 77 0x8a454a4f4b505551565b575c615d62676368d7d9d5d4d2d6d36d696e736f7479757a7f7b808581868b8742474c484d524e535854595e5a5f6460656a666b706c717672777c787d827e838884898e, dh 77 0x488d8f9187898b8183857b7d7f7577796f717369d3d5d8d7d668d26b6d6365675d5f6157595b5153554b9092948a8c8e8486887e8082787a7c7274766c6ed470666a6062645a5c5e5456584e5052]
theorem wok8 : WOK spec8 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem qok8 : QOK spec8 (dt 66 0x70d96ed96e706e70d968d966d966686668d96bd969d9696b696bd96ad968d9686a686ad96dd868d8686d686dd868d769d769686968d764d669d669646964d66cd668d6686c686cd66bd664d6646b646bd66cd564d5646c646cd564d466d466646664d46ed470d4706e706ed468d36dd36d686d68d36ad369d3696a696ad369d368d368696869d370d26cd26c706c70d268d264d264686468d266d268d268666866d26dd269d2696d696dd26cd26ed26e6c6e6cd26ad266d2666a666ad269d26bd26b696b69d2) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk8 : rowsOK spec8 cert8 = true := rowsF_ok (by decide +kernel)
theorem large8 (s : ℕ) (hs : 52 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+8))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+8) := by
  refine large spec8 _ cert8 wok8 qok8 chk8 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(8:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+8)*((12*s+3+8)-1) = 144*(s*s) + 252*s + 110 := by
    rw [show (12*s+3+8)-1 = 12*s+10 by omega]; ring
  have h2 : ((12*s+3+8)-3)*((12*s+3+8)-4) = 144*(s*s) + 180*s + 56 := by
    rw [show (12*s+3+8)-3 = 12*s+8 by omega, show (12*s+3+8)-4 = 12*s+7 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec
namespace RYSpec
open RYFam
def spec9 : Spec 9 where
  K := 10
  W := ![dp 41 0x775f70dada6874d9d9704b6381876f5164d8d877756e625d6bd7d77667d6d6746ad5d56b575c6e7b616d5d59657559d4d45e766463676d6f5ed3d365586a7b715f5787795b4b5c61515b7381686271d2d273, dp 41 0xda6368da706b65647d884c5fd97463d95e687476d86f77d8827a62525f716b77d75c5dd7d66c7ad6d56971d57672665ed46275d4585d6f7c6c66d3756ed369587c7b5a78726552708882644c7860d26e60d2, dp 41 0x535d7583da6d6cda6a707658d96061d96d61d85e5dd85b7366727d766459776a5e5fd76979d75977897d5f4dd65b60d6d56469d578667b6fd47b73d44d6583897153d3676fd363757078656c7271d26367d2]
  P := ![![(3, 1), (1, 2), (-2, 0)], ![(-2, 2), (4, 0), (-1, 1)], ![(-4, 1), (-3, 2), (6, 0)], ![(0, 2), (0, 0), (-2, 1)], ![(3, 2), (1, 0), (-5, 1)], ![(4, 1), (-5, 2), (0, 0)], ![(4, 2), (2, 0), (-4, 1)], ![(2, 1), (3, 2), (-3, 0)], ![(-1, 2), (-2, 0), (1, 1)]]
  Q := dt 198 0x737172717273727371726266626672667262676272627267726762666168616866686661626166616662666261676061606167616760716d666d667166716d736c666c667366736c616c736c736173616c726b676b677267726b716b616b617161716b676b606b606760676b6d6b666b666d666d6b666a716a716671666a73da6bda6b736b73da71da6dda6d716d71da67da71da71677167da6dda6cda6c6d6c6dda6cda6ada6a6c6a6cda67d966d966676667d966d973d973667366d96cd96bd96b6c6b6cd9d9d8dad8dad9dad9d866d7d8d7d866d866d7d8d7dad7dad8dad8d760d6dad6da60da60d6dad6d9d6d9dad9dad6d9d671d671d971d9d673d5d7d5d773d773d571d572d572717271d568d56ad56a686a68d567d5d9d5d967d967d566d5dad5da66da66d561d5d6d5d661d661d5dad568d568da68dad5d9d560d560d960d9d5d8d561d561d861d8d5d6d566d566d666d6d573d4dad4da73da73d472d46bd46b726b72d46cd4d5d4d56cd56cd4dad472d472da72dad4d9d461d461d961d9d4d8d4d6d4d6d8d6d8d4d7d4d9d4d9d7d9d7d4d6d4d7d4d7d6d7d6d471d3d9d3d971d971d367d3d4d3d467d467d366d372d372667266d36bd3d6d3d66bd66bd3d9d3d7d3d7d9d7d9d3d8d3d5d3d5d8d5d8d3d7d3dad3dad7dad7d3d6d3d8d3d8d6d8d6d3d5d36dd36dd56dd5d3d4d362d362d462d4d367d2d3d2d367d367d26dd2d9d2d96dd96dd2dad26bd26bda6bdad2d9d2d8d2d8d9d8d9d2d8d2d4d2d4d8d4d8d2d7d2d6d2d6d7d6d7d2d6d271d271d671d6d2d5d2d7d2d7d5d7d5d2d4d2d5d2d5d4d5d4d2d3d2dad2dad3dad3d2
  B := dp 0 0x0
def cert9 : Cert 9 where
  rw := ![dh 65 0x33a5864a2d4c8299805039527c8d7a5645586ad56bd77664d8775f575c616d6f515b4b6367d674d970da68625d59d45ed365756e7b71d273818779553f537d937f4f, dh 66 0x942e4e849a8359465a7860d26ed375d46252706b77d86f7c7b57405686a022488aa689533a547e8e7d88827ad66c665e68da63d974767265644c5f71d569585dd75c80, dh 65 0x35a7854f3b54849b7f55475a7e8f79d769d56459776a7078667271535dd85e5f4d656cda6d61d960d65b73d47b6fd367d2637583897d76587c958157415282a18751]
  sp := [((-3, 0), dh 65 0x33a5864a2d4c8299805039527c8d7a5645586a7074d9d56bd77664d8775f575c616d6f515b4b6367d6da68625d59d45ed365756e7b71d273818779553f537d937f4f), ((-3, 1), dh 66 0x942e4e849a8359465a7860d26ed3757c7b57405686a022488aa689533a547e8e7d88827a74767265644c5f716f6b77d8d5d66c665e68da63d9d462527069585dd75c80), ((-3, 2), dh 65 0x35a7854f3b54849b7f55475a7e8f79d769d56459776a6f7b7078667271535dd85e5f4d656cda6d61d960d65b73d4d367d2637583897d76587c958157415282a18751), ((-1, 0), dh 65 0x33a5864a2d4c8299805039527c8d7a5645586ad9766f515b4b6367d6d5da68625d59d45ed37565646bd7d8775f575c616d74706e7b71d273818779553f537d937f4f), ((-1, 1), dh 66 0x942e4e849a8359465a7860d2d3d46252706b77d86f7c7b57405686a022488aa689533a547e8e7d88827ad66c665e68da74767265756e63644c5f71d5d969585dd75c80), ((-1, 2), dh 65 0x35a7854f3b54849b7f55475a7e8f79d7696459776a7078667271535dd85e5f4d656cdad56d61d960d65b73d47b6fd367d2637583897d76587c958157415282a18751), ((0, 1), dh 66 0x942e4e849a8359465a7860d26ed375d46252706b77d86f7c7b57405686a022488aa689533a547e8e7d88827ad66cda63d974767265644c5f71665e68d569585dd75c80), ((0, 2), dh 65 0x35a7854f3b54849b7f55475a7e8f79d769d56459776a7078666d6171535dd85e5f4d656cd9606772d47b6fd3d65b73dad2637583897d76587c958157415282a18751), ((1, 0), dh 65 0x33a5864a2d4c8299805039527c8d7a5645586ada67d674d968625d59d4d56bd77664d8775f575c616d6f515b4b63705ed365756e7b71d273818779553f537d937f4f), ((1, 1), dh 66 0x942e4e849a8359465a7860d2d974767265644c5f71d5d375d46252706b77d86f7c7b57405686a022488aa689533a547e8e7d88827ad66c665e68636eda69585dd75c80), ((2, 2), dh 65 0x35a7854f3b54849b7f55475a7e8f79d769d56c6d61da67606459776a7078667271535dd85e5f4d655b73d47b6fd3d9d6d2637583897d76587c958157415282a18751), ((3, 0), dh 65 0x33a5864a2d4c8299805039527c8d7a5645586a68d56bd77664d8775f575c616d6f515b4b6367d674d970dad4625e595dd365756e7b71d273818779553f537d937f4f), ((3, 1), dh 66 0x942e4e849a8359465a7860d26ed375d4da6252706b77d86f7c7b57405686a022488aa689533a547e8e7d88827ad66c665e686958635dd974767265644c5f71d5d75c80)]
  vx := ![dh 78 0x488d9591878f8b8189857b837f757d796f77736971d6d7d5d4d8d96d636bdad3675d6561575f5b5159554b9098948a928e848c887e868278807c727a766c7470666e6a6068645a625e545c584e5652, dh 77 0x488d82868a7f83877c8084797d81767a7e73777b7074786dd5d8d66b6f64686c6165695e62d467d2dad7d971756a6e72665b5f63585c6055595d52565a4f53574c5054494d51464a4e43474b4044, dh 77 0x8a45353d4838404b3b434e3e4651414954444c57474f5a4a525d4d5560505863535b66565e695961d9d7d6d8d2d56c5c646f5f67d3626a75656d7868707b6b72da737e6e7681717984747c87777f, dh 78 0x8a45464d4b4c5351525957585f5d5e6563646b696a68da66d661d8d36d7472716f707775767d7b7c838182898742434a4849504e4f5654555c5a5b6260d9676e6cd4d2d7737a7879807e7f8684858c, dh 77 0x8a4543534846564b49594e4c5c514f5f5452625755655a58685d5b6bd3d8d4d7d271d9da605e6e6361d56664746967776c6a7a6f6d7d7270807573837876867b79897e7c8c817f8f848292878595, dh 77 0x8a454755484a584b4d5b4e505e5153615456645759675a5c6a5d5f6d606270636573d5d2d6d4d9d3dad8666876696b796c6e7c6f717f727482757785787a887b7d8b7e808e818391848694878997, dh 78 0x488d889587828f817c897b768375707d6f6a77696471635e6b5d586557525f514c594b908b988a8592847f8c7e7986787380726d7a6c677466d7dad9d2d4d6d3d5616e605b685a5562544f5c4e4956, dh 78 0x488d988e879288818c827b867c7580766f7a7069746a636e645d685e576258515c524b909b918a958b848f857e897f788379727d736667d5606b6c776dd2d8dad671d3d7d4615a655b545f554e594f, dh 78 0x8a454c4a4b5250515856575e5c5d6462636a6c6d71676566d56869706e6f7674757c7a7b828081888687424947484f4d4e5553545b595a615f60d6d9d8d7d3d26b73d4727977787f7d7e8583848b89]
theorem wok9 : WOK spec9 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem qok9 : QOK spec9 (dt 126 0x666272627266726662736166616673667361626167616762676261726b666b667266726b716b726b727172716b666a6c6a6c666c666a73da6cda6c736c73da72da71da71727172da71da73da73717371da68da6ada6a686a68da67da60da60676067da6dda66da666d666dda6cda6bda6b6c6b6cda6bda6dda6d6b6d6bda71d966d966716671d967d971d971677167d966d96dd96d666d66d961d96bd96b616b61d960d967d967606760d96cd973d9736c736cd961d866d866616661d866d773d773667366d771d661d661716171d666d671d671667166d660d66bd66b606b60d673d572d572737273d571d56ad56a716a71d568d561d561686168d567d566d566676667d566d568d568666866d561d560d560616061d56dd56cd56c6d6c6dd573d46bd46b736b73d472d467d467726772d462d472d472627262d46cd461d4616c616cd471d36dd36d716d71d367d372d372677267d366d362d362666266d36bd367d3676b676bd367d26bd26b676b67d26dd271d2716d716dd2) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk9 : rowsOK spec9 cert9 = true := rowsF_ok (by decide +kernel)
theorem large9 (s : ℕ) (hs : 60 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+9))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+9) := by
  refine large spec9 _ cert9 wok9 qok9 chk9 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(10:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+9)*((12*s+3+9)-1) = 144*(s*s) + 276*s + 132 := by
    rw [show (12*s+3+9)-1 = 12*s+11 by omega]; ring
  have h2 : ((12*s+3+9)-3)*((12*s+3+9)-4) = 144*(s*s) + 204*s + 72 := by
    rw [show (12*s+3+9)-3 = 12*s+9 by omega, show (12*s+3+9)-4 = 12*s+8 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec
namespace RYSpec
open RYFam
def spec10 : Spec 10 where
  K := 10
  W := ![dp 42 0x5b7962dbdb73687461dada5f64d9d9626a766dd8d868776558d7d7597670756a5e5d5fd6d65e6bd5d55b7b6e5c57515c74815775877b5d4b716b6ed4d46d6f8781634b51597773676361676f70d3d37165d2d264, dp 42 0x88785a4c7468db5c60dbda726bdad96f65d976695d5ed8665fd8708882644c52d77b71d7645d63706975525f7782d66e75d67d7c586bd57778d5d46566d4687a7c7462585e606c76726cd3636ed3d2716fd27a62, dp 42 0x5f616d77db7279db776c605fda6a75dad97072d94d6583897153d8766cd8595d6f7dd7647bd7765ed67567d66a58d5695ed56678786065636971d46670d47d6d5b596173897b5d4dd36763d3d26f64d2535b7383]
  P := ![![(-2, 1), (2, 2), (2, 0)], ![(2, 2), (-2, 0), (-1, 1)], ![(1, 1), (-2, 2), (-1, 0)], ![(-5, 1), (4, 2), (0, 0)], ![(-4, 1), (1, 2), (4, 0)], ![(-6, 2), (6, 0), (-2, 1)], ![(-1, 2), (-1, 0), (4, 1)], ![(-3, 2), (2, 0), (2, 1)], ![(-4, 2), (3, 0), (0, 1)], ![(3, 1), (-5, 2), (3, 0)]]
  Q := dt 153 0x736165616573657361726168616872687261726d716d717271726d686d726d726872686d716a6f6a6f716f716a65d96fd96f656f65d96ad972d9726a726ad9dbd9dad9dadbdadbd968d7dad7da68da68d7dad7dbd7dbdadbdad7d8d772d772d872d8d765d6dbd6db65db65d661d6d7d6d761d761d6dad672d672da72dad6d9d6d8d6d8d9d8d9d6d8d6dad6dad8dad8d6d9d5dad5dad9dad9d5d8d5d9d5d9d8d9d8d5d7d5dbd5dbd7dbd7d5d6d5d7d5d7d6d7d6d56fd4d5d4d56fd56fd4dbd473d473db73dbd4dad4d8d4d8dad8dad4d9d4d6d4d6d9d6d9d4d8d4d7d4d7d8d7d8d4d7d4d9d4d9d7d9d7d4d6d468d468d668d6d4d5d4dbd4dbd5dbd5d471d3d8d3d871d871d365d3d6d3d665d665d3dbd3d9d3d9dbd9dbd3dad3d4d3d4dad4dad3d9d36dd36dd96dd9d3d8d3dbd3dbd8dbd8d3d7d361d361d761d7d3d6d3d5d3d5d6d5d6d3d5d3dad3dad5dad5d372d2dad2da72da72d26fd2d6d2d66fd66fd26ad2d9d2d96ad96ad2dbd2d8d2d8dbd8dbd2dad26ad26ada6adad2d9d2d7d2d7d9d7d9d2d8d2d5d2d5d8d5d8d2d7d2d3d2d3d7d3d7d2d6d2dbd2dbd6dbd6d2d5d271d271d571d5d2d4d26dd26dd46dd4d2d3d2d4d2d4d3d4d3d2616a657465617361746f74736a736f656f6a
  B := dp 6 0x656a6165746173746f736a6f
def cert10 : Cert 10 where
  rw := ![dh 66 0x33a5864a2d4c8299805039527c8d7a564558d7597765d264d962db73676f877b6ed46dd86874816361da5fd65e5d4b515c57756a7670d3716bd55b79553f537d937f4f, dh 67 0x942e4e849a8359465a4c525fd866d465d96fd271d77b57405686a022488aa689533a547e8e7d7c74687a62586bda726c766975d66ed363708878d57782645d5e60db5c80, dh 66 0x35a7854f3b54849b7f55475a7e8f79db72d970d46678605f617383897bd764d26f7d6d776cd8765ed56971535b595d4d6563d367d675da6a587c958157415282a18751]
  sp := [((-3, 1), dh 67 0x942e4e849a8359465a4c525fd866d465d96fd2717b57405686a022488aa689533a547e8e7d6e7c74687a62586bda726c766975d6d7d363708878d57782645d5e60db5c80), ((-2, 2), dh 66 0x35a7854f3b54849b7f55475a7e8f796770d46678605f617383897bd764d26f7d6d776cd8765ed56971535b595d4d6563d3d6db72d975da6a587c958157415282a18751), ((-1, 2), dh 66 0x35a7854f3b54849b7f55475a7e8f79db72d9707564d26f7d6d776cd8765ed56971535b595d4d6563d367d6d46678605f617383897bd7da6a587c958157415282a18751), ((0, 1), dh 67 0x942e4e849a8359465a4c525fd866d4656f71d77b57405686a022488aa689533a547e8e7d7c74687a62586bdad2d9726c766975d66ed363708878d57782645d5e60db5c80), ((1, 1), dh 67 0x942e4e849a8359465a4c525fd866d4d271d77b57405686a022488aa689533a547e8e7d7c74687a62586bda726c766975d66e6f65d9d363708878d57782645d5e60db5c80), ((2, 0), dh 66 0x33a5864a2d4c8299805039527c8d7a564558d7597765d2d65e5d4b515c57756a7670d3716b646dd86874816361da5fd962db73676f877b6ed4d55b79553f537d937f4f), ((2, 2), dh 66 0x35a7854f3b54849b7f55475a7e8f79db72d970d46678605f617383897bd7646971535b595d4d6563d3d8765ed5d26f7d6d776c67d675da6a587c958157415282a18751), ((3, 0), dh 66 0x33a5864a2d4c8299805039527c8d7a5645585f646874816361d962db73676f877b6ed46dd8d7597765d2dad65e5d4b515c57756a7670d3716bd55b79553f537d937f4f), ((3, 1), dh 67 0x942e4e849a8359465a4c525fd8666bda726c766975d66ed363708878d57782645d5e60dbd465d96fd271d77b57405686a022488aa689533a547e8e7d7c74687a62585c80), ((3, 2), dh 66 0x35a7854f3b54849b7f55475a7e8f79db72d970d46678605f617383897bd764d26f7d6d776cd8765ed56971535b595d4d6563d367d675da6a587c958157415282a18751)]
  vx := ![dh 79 0x488d898287837c817d767b77707571d5d8dbd66f6b6469655e635f585d595257534c514d464b908c858a867f8480797e7a7378746dd4d3d7d96ada726e676c686166625b605c555a564f5450494e4a43, dh 78 0x8a454c50484f534b52564e555951585c545b5f575e625a61d7d2d4dad5d6655d646860676b636a6e666dd9dbd8716970746c73776f767a72797d757c80787f837b82867e858981888c848b8f878e92, dh 79 0x8a454a4f4b505551565b575c615d62676368d6d9d7d8dad3d26d696e73dbd56f7479757a7f7b808581868b8742474c484d524e535854595e5a5f6460656a666b706c717672777c787d827e838884898e, dh 78 0x8a45473a484a3d4b4d404e504351534654564957594c5a5c4f5d5f5260625563655866685b696b5e6c6e616fd4dbd7d6d3dad9d8d2716472746775776a787a6d7b7d707e807381837684867987897c, dh 78 0x488d837f8a807c877d79847a768177737e74707b716d786e6a756b6772dad8d9d468646fd2db65d3d5d7616c625e695f5b665c586359556056525d534f5a504c574d49544a465147434e44404b413d, dh 79 0x8a45343b4b3a4151404757464d5d4c5363525969585f6f5e6575646b7b6a718170778742313848373e4e3d4454434a5a4950604f5666555c6c5b6272d8d4d9d2d361d6d5dbda6878676e7e6d7484737a, dh 79 0x488d9186878b8081857a7b7f7475796e6f7368696d6263675c5d6156575b5051554a4b9094898a8e8384887d7e8277787c71d3dbd2d5d9d6dad4d772766b6c7065666a5f6064595a5e5354584d4e5247, dh 78 0x488d88838a858087827d847f7a817c777e79747b767178736e75706b726ad2d7d4d6d8d5dadbd36d686f656c676269645f66615c635e59605b565d58535a555057524d544f4a514c474e49444b4641, dh 78 0x8a453d3e4840414b43444e464751494a544c4d574f505a52535d5556605859635b5c665e5f6961626c64656f6768d7dbd9d5d3d4d8d672d26a6b756d6e7870717b73747e767781797a847c7d877f80, dh 78 0x488d86948a839187808e847d8b817a887e77857b748278717f756e7c726b796f68766c65d6d2d8d3d9dad7d5d473696270665f6d635c6a6059675d56645a536157505e544d5b514a584e47554b4452]
theorem wok10 : WOK spec10 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem qok10 : QOK spec10 (dt 63 0x73617461747374736173db65db65736573db72da68da68726872da6ada72da726a726ada65d96ad96a656a65d96dd972d9726d726dd96ad96fd96f6a6f6ad972d871d871727172d868d761d761686168d761d772d772617261d768d672d672687268d665d66fd66f656f65d661d665d665616561d671d56fd56f716f71d56fd473d4736f736fd46dd468d4686d686dd471d36dd36d716d71d365d361d361656165d372d26dd26d726d72d26fd26ad26a6f6a6fd26ad271d2716a716ad2) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk10 : rowsOK spec10 cert10 = true := rowsF_ok (by decide +kernel)
theorem large10 (s : ℕ) (hs : 60 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+10))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+10) := by
  refine large spec10 _ cert10 wok10 qok10 chk10 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(10:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+10)*((12*s+3+10)-1) = 144*(s*s) + 300*s + 156 := by
    rw [show (12*s+3+10)-1 = 12*s+12 by omega]; ring
  have h2 : ((12*s+3+10)-3)*((12*s+3+10)-4) = 144*(s*s) + 228*s + 90 := by
    rw [show (12*s+3+10)-3 = 12*s+10 by omega, show (12*s+3+10)-4 = 12*s+9 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec
namespace RYSpec
open RYFam
def spec11 : Spec 11 where
  K := 10
  W := ![dp 43 0x76dcdc7462dbdb5b63595f6f5e766adada7159d9d96d705e74d8d8646d6e73675d7b8775574b676164d7d7657b77655758d6d66b515f77815b796f8781634b5175685c5d61d5d56271d4d4706ed3d3736bd2d26a685c, dp 43 0xdc5d6edcdb7478db82755d527d884c5fda6974dad95c66d9627a5863757cd8776fd86b667a685e606c76646c7270d76f71d7686ed67b77d688785a4c70827c645258766b5f5ed57265d5d47163d4d36260d3d26569d2, dp 43 0x53718983654ddc6760dcdb7261db7b7576584d5f7d897759da6163dad97b79d983735b53d8605ed8666a595b6d7dd7646fd7716d67655d6fd65e69d6755d6c786a76d57072d5d46364d4d36673d3d26970d25f6c7877]
  P := ![![(0, 1), (-2, 2), (0, 0)], ![(3, 1), (-3, 2), (-1, 0)], ![(2, 1), (2, 2), (-2, 0)], ![(-3, 2), (3, 0), (2, 1)], ![(0, 2), (6, 0), (-4, 1)], ![(-2, 2), (2, 0), (-2, 1)], ![(-2, 1), (4, 2), (-3, 0)], ![(1, 1), (-5, 2), (6, 0)], ![(2, 2), (0, 0), (-3, 1)], ![(-5, 1), (3, 2), (3, 0)], ![(3, 2), (-4, 0), (-1, 1)]]
  Q := dt 218 0xdbd9dad9dadbdadbd9dbd7dcd7dcdbdcdbd7dad6dbd6dbdadbdad6d9d6dcd6dcd9dcd9d6d8d6d9d6d9d8d9d8d6d7d6d8d6d8d7d8d7d6dad5dcd5dcdadcdad5d9d5d8d5d8d9d8d9d5d8d5dad5dad8dad8d5d7d5d9d5d9d7d9d7d5dcd4d9d4d9dcd9dcd4dbd4d5d4d5dbd5dbd4dad4d8d4d8dad8dad4d9d4dad4dad9dad9d4d7d4d6d4d6d7d6d7d4d6d4dbd4dbd6dbd6d4d5d4dcd4dcd5dcd5d4dcd3dbd3dbdcdbdcd3dbd3d8d3d8dbd8dbd3d8d3d7d3d7d8d7d8d3d7d3dad3dad7dad7d3d6d3dcd3dcd6dcd6d3d5d3d6d3d6d5d6d5d3dcd2d8d2d8dcd8dcd2d9d2d7d2d7d9d7d9d2d8d2dbd2dbd8dbd8d2d7d2dcd2dcd7dcd7d2d5d2d3d2d3d5d3d5d2d3d2d9d2d9d3d9d3d2d568db68dbd5dbd568da67d767d7dad7da67d767d567d5d7d5d767d267db67dbd2dbd267da66d666d6dad6da66d866dc66dcd8dcd866d466676667d467d4666866d366d368d36866dc71da71dadcdadc71db71d771d7dbd7db71da71677167da67da71d471d871d8d4d8d4716671d271d266d26671d970d370d3d9d3d970d470d270d2d4d2d470687066706668666870d56fd26fd2d5d2d56fd26f686f68d268d26f686fd66fd668d6686f716f676f677167716f706fd56fd570d5706fd66ed26ed2d6d2d66ed46ed36ed3d4d3d46e666e676e676667666ed76c6e6c6ed76ed76cd26cd66cd6d2d6d26c6e6c676c676e676e6cd66bd56bd5d6d5d66bd26b666b66d266d26b706bd26bd270d2706bd76ad46ad4d7d4d76ad26ada6adad2dad26a666a716a716671666ada69d269d2dad2da69d4696e696ed46ed469d369da69dad3dad369d269d469d4d2d4d2697169d669d671d6716970696b696b706b70696b696a696a6b6a6b696a697169716a716a69db6cd96fd9db71db6fd46f71d371d470d4d36cd370d9706c
  B := dp 8 0xd96cdbd96fdb716fd471d3d470d36c70
def cert11 : Cert 11 where
  rw := ![dh 67 0x33a5864a2d4c8299805039527c8d7a564558d66bd26ada71d4705e76dc74d864d765574b515f6f8775685c5d7b77816359d96d6ed3736761d562db5b79553f537d937f4f, dh 68 0x942e4e849a8359465a4c5f5e60d3627a686edc5d525863d471d76fd877d67b57405686a022488aa689533a547e8e7d8878db74da69d265d5727082757c646c766b66d95c80, dh 67 0x35a7854f3b54849b7f55475a7e8f79d97b755d6fd764d463da61db72d570d269d65ed860dc67654d5f6c7877595b53716d7d898373d3666a76587c958157415282a18751]
  sp := [((-1, 0), dh 67 0x33a5864a2d4c8299805039527c8d7a564558d6da716ad4705e76dcd864d765574b515f6f8775685c5d7b77816359d96d74d26ed36b736761d562db5b79553f537d937f4f), ((-1, 1), dh 68 0x942e4e849a8359465a4c5f5e60d3627a686edc5d525863d469716fd877d67b57405686a022488aa689533a547e8e7d8878dbd265d5d7da74727082757c646c766b66d95c80), ((-1, 2), dh 67 0x35a7854f3b54849b7f55475a7e8f79d97b755d6fd764d463da61dbd570d272d65ed860dc67654d5f6c7877595b53716d7d89837369d3666a76587c958157415282a18751), ((0, 0), dh 67 0x33a5864a2d4c8299805039527c8d7a564558d6716a6b705e76dc74d864d765574b515f6f8775685c5d7b77816359d96d6ed4d2dad3736761d562db5b79553f537d937f4f), ((0, 1), dh 68 0x942e4e849a8359465a4c5f5e60d3627a686edc5d525863d4d76fd877d67b57405686a022488aa689533a547e8e7d8878db74dad265d5727082757c646c766b697166d95c80), ((0, 2), dh 67 0x35a7854f3b54849b7f55475a7e8f79d97b755d6fd764d463da61db72d5d65ed860dc67654d5f6c7877595b53716d7d898373d366d270696a76587c958157415282a18751), ((1, 0), dh 67 0x33a5864a2d4c8299805039527c8d7a564558d6d26ada71d4705e76dc74d8646bd765574b515f6f8775685c5d7b77816359d96d6ed3736761d562db5b79553f537d937f4f), ((1, 2), dh 67 0x35a7854f3b54849b7f55475a7e8f79d97b755d6fd7696463da61db72d570d2d65ed860dc67654d5f6c7877595b53716d7d898373d3d4666a76587c958157415282a18751), ((2, 0), dh 67 0x33a5864a2d4c8299805039527c8d7a564558d662d2d56ada71d4705e76dc74d864d765574b515f6f8775685c5d7b77816359d96d6ed37367616bdb5b79553f537d937f4f), ((2, 1), dh 68 0x942e4e849a8359465a4c5f5e60627a686edc5d52586365d2d471d76fd877d67b57405686a022488aa689533a547e8e7d8878db74da69d5727082757c646c766b66d3d95c80), ((2, 2), dh 67 0x35a7854f3b54849b7f55475a7e8f79d97b755d6fd7db72d570d2606463d65ed8d46961dadc67654d5f6c7877595b53716d7d898373d3666a76587c958157415282a18751)]
  vx := ![dh 80 0x8a45474c4b4d5251535857595e5d5f6463656ada69d4706b66717675777c7b7d8281838887424449484a4f4e505554565b5a5c61606267dbd8dcd7d9d3d56f686d6cd66e73727479787a7f7e808584868b, dh 79 0x8a454a52484d554b50584e535b51565e545961575c645a5f675d626a60656d6368666b7369dad7d8dbdcd6d5d2d970d46e766c71796f747c72777f757a82787d857b80887e838b81868e848991878c94, dh 80 0x488d958e878f888189827b837c757d766f7770d2696ed371d8dad9dcd5dbd6d76a636b645d655e575f585159524b9098918a928b848c857e867f788079727a736c746d66676068615a625b545c554e564f, dh 80 0x488d8580877f7a8179747b736e756d68dbd4dcdad8d9d7676269615c635b565d5550574f4a5149444b9088838a827d847c777e767178706fd2d3d66b726a656c645f665e596058535a524d544c474e4641, dh 80 0x488d7c8987768381707d7b6a7775647169586563525f5d4c5957465351404d4b907f8c8a79868473807e6d7a78677472616ed26c5b686f5e6bd5d3dcd9d8d7d4dbda665562604f5c5a49565443504e3d4a, dh 80 0x8a4540474b464d514c535752595d585f635e6569646b6f6ad4d6d8d3da67d5d9d2dcdb717570777b767d817c8387423d4448434a4e4950544f565a555c605b626661686c6e726d7478737a7e7980847f86, dh 79 0x8a4550434853464b56494e594c515c4f545f525762555a65585d685b606b5e636e6166dcd2dbd3d7d6d9d5dad471646974676c776a6f7a6d727d707580737883767b86797e897c818c7f848f82879285, dh 80 0x488d7d8b87778581717f7b6b797565736f5f6d6959676353615d4d5b57475551414f4b90808e8a7a888474827e6e7c786876726270d3d2d7d5d8d6dcd4dadb6c5c6a66566460505e5a4a585444524e3e4c, dh 79 0x8a4546504849534b4c564e4f5951525c54555f5758625a5b655d5e6860616b63646e66d6dbd9d4d8d5dc7167d7d369d26a746c6d776f707a72737d7576807879837b7c867e7f8981828c84858f878892, dh 79 0x488d867c8a8379878076847d73817a707e776d7b746a7871d7dcd3d8d267756e64726b616fd9dad6d4d5685e6c655b696258665f55635c5260594f5d564c5a5349575046544d43514a404e473d4b443a, dh 80 0x8a4552564b585c515e625764685d6a6e63707469767a6f7c807582867b888c818e9287424f534855594e5b5f5461655a676b606d71dad5d4d9d6d3dbd7d2d86673776c797d727f837885897e8b8f849195]
theorem wok11 : WOK spec11 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem qok11 : QOK spec11 (dt 108 0xda66676667da67da66d266686668d268d2666866d666d668d668666766d266d267d26766dc71667166dc66dc71db71677167db67db716771da71da67da67716671d871d866d86671d370667066d366d3706870d370d368d36870db6f686f68db68db6fd56f676f67d567d56fd26f716f71d271d26f686fd56fd568d5686f716fd66fd671d6716f706fd26fd270d2706fd46e676e67d467d46e676ed76ed767d7676e666ed46ed466d4666ed76c676c67d767d76cd26c6e6c6ed26ed26c706cd96cd970d9706c6e6cd66cd66ed66e6cd26b706b70d270d26b706bd56bd570d5706bd76a716a71d771d76a666a6b6a6b666b666a716ad46ad471d4716ada696a696ada6ada69d469716971d471d469d3696e696ed36ed369d2696b696bd26bd2697169da69da71da71697069d469d470d470696b69d669d66bd66b696a69d269d26ad26a69) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk11 : rowsOK spec11 cert11 = true := rowsF_ok (by decide +kernel)
theorem large11 (s : ℕ) (hs : 60 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+11))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+11) := by
  refine large spec11 _ cert11 wok11 qok11 chk11 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(10:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+11)*((12*s+3+11)-1) = 144*(s*s) + 324*s + 182 := by
    rw [show (12*s+3+11)-1 = 12*s+13 by omega]; ring
  have h2 : ((12*s+3+11)-3)*((12*s+3+11)-4) = 144*(s*s) + 252*s + 110 := by
    rw [show (12*s+3+11)-3 = 12*s+11 by omega, show (12*s+3+11)-4 = 12*s+10 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec
namespace RYSpec
open RYFam
def spec13 : Spec 13 where
  K := 10
  W := ![dp 45 0x756e625d76dede746edddd765864596563595f6f6bdcdc5e64dbdb5f7b736157706a5cdada6768d9d95b67d8d86b77d7d77973d6d6715bd5d562515c74816f8781634b51656171d4d46d5e705d7b8775574b6dd3d3776ad2d268, dp 45 0xde5d62dedd655ddd7d776f5e767b708882644c52dc7475dcdb6f68db607264636970da5c6cdad97a78d9d86c71d8525f7782d76b5ad7d6606bd6d57874d55f71726ed46866d45e7c8876584c7c7563587a62d3666ed3d26965d2, dp 45 0x6672de7360dedd6670dd5e7165584d6583897153777b6f5f7b75dc6961dcdb6d75db5f7d8977594dda7879dad96c5bd9d86469d8765ed75d6ad7d66a63d6d56172d578607d766459676fd4636dd4535b7383d3675dd3d2706cd2]
  P := ![![(-1, 2), (0, 0), (2, 1)], ![(4, 2), (-1, 0), (-1, 1)], ![(1, 1), (-1, 2), (-2, 0)], ![(-3, 2), (5, 0), (-3, 1)], ![(2, 2), (-3, 0), (0, 1)], ![(5, 1), (0, 2), (-4, 0)], ![(0, 2), (1, 0), (-2, 1)], ![(-5, 1), (5, 2), (1, 0)], ![(-1, 1), (-5, 2), (5, 0)], ![(-4, 2), (2, 0), (1, 1)], ![(-4, 1), (3, 2), (0, 0)], ![(4, 1), (-2, 2), (-1, 0)], ![(3, 2), (-4, 0), (3, 1)]]
  Q := dt 348 0xdedcdddcdddedddedcdddbdedbdedddedddbdcd9dad9dadcdadcd9dbd9ded9dedbdedbd9ded7d8d7d8ded8ded7dcd7d9d7d9dcd9dcd7dbd7dad7dadbdadbd7ded6dad6dadedaded6dcd6dbd6dbdcdbdcd6dbd6d8d6d8dbd8dbd6d8d6d9d6d9d8d9d8d6ddd5d6d5d6ddd6ddd5dbd5dcd5dcdbdcdbd5d9d5ded5ded9ded9d5d7d5d9d5d9d7d9d7d5d6d5dad5dad6dad6d5ddd4d7d4d7ddd7ddd4dbd4d5d4d5dbd5dbd4dad4dcd4dcdadcdad4d9d4d8d4d8d9d8d9d4d8d4ddd4ddd8ddd8d4d7d4dad4dad7dad7d4d5d4ded4ded5ded5d4ddd3d5d3d5ddd5ddd3dcd3d7d3d7dcd7dcd3dbd3d9d3d9dbd9dbd3dad3ded3dedadedad3d9d3ddd3ddd9ddd9d3d8d3dad3dad8dad8d3d7d3d8d3d8d7d8d7d3d6d3d4d3d4d6d4d6d3d5d3dcd3dcd5dcd5d3dbd2d7d2d7dbd7dbd2d8d2d5d2d5d8d5d8d2d7d2d6d2d6d7d6d7d2d5d2dad2dad5dad5d2d4d2dcd2dcd4dcd4d2d3d2ded2ded3ded3d2dd68d268d2ddd2dd68d268d968d9d2d9d268da67d867d8dad8da67d867dc67dcd8dcd867d367686768d368d367dd66da66dadddadd66d966d466d4d9d4d966d866de66ded8ded866d466d666d6d4d6d466dd65d965d9ddd9dd65d865d265d2d8d2d865d265dc65dcd2dcd2656665d665d666d66665da64db64dbdadbda64d664d764d7d6d7d664d564d864d8d5d8d564d364d264d2d3d2d364666465646566656664de63d663d6ded6de63dc63dd63dddcdddc63d463de63ded4ded463646365636564656463de71d771d7ded7de71dc71d671d6dcd6dc71d771677167d767d771db70d470d4dbd4db70d670dd70ddd6ddd670d270de70ded2ded2706670717071667166706370d770d763d76370717063706371637170d96fd26fd2d9d2d96fde6edc6edcdedcde6ed86edb6edbd8dbd86ed76ed56ed5d7d5d76ed66ed96ed9d6d9d66ed26e666e66d266d26e676ed66ed667d6676e666ed36ed366d3666e646e636e636463646e706edd6edd70dd706e6f6ed86ed86fd86f6edb6dd36dd3dbd3db6dd66d686d68d668d66dd46dd26dd2d4d2d46dd26ddd6dddd2ddd26d686dd76dd768d7686d6f6d6e6d6e6f6e6f6ddc6cd86cd8dcd8dc6cd26cda6cdad2dad26c706c6e6c6e706e706c6e6cd46cd46ed46e6cdd6bdb6bdbdddbdd6bd86b636b63d863d86bd76bdd6bddd7ddd76bd66b706b70d670d66bd26bd66bd6d2d6d26b636bd26bd263d2636b706bd46bd470d4706b6d6b6c6b6c6d6c6d6bda6add6adddaddda6ad66ad36ad3d6d3d66ad46a6e6a6ed46ed46ad36a6b6a6bd36bd36ad26a6c6a6cd26cd26a666a646a646664666a656ad76ad765d7656a636a656a656365636a6b6a666a666b666b6add69d869d8ddd8dd69db69d269d2dbd2db69d969da69dad9dad969d8696d696dd86dd869d369d469d4d3d4d3696869646964686468696769686968676867696d696e696e6d6e6d696b696769676b676b69
  B := dp 0 0x0
def cert13 : Cert 13 where
  rw := ![dh 69 0x33a5864a2d4c8299805039527c8d7a56455864db5f6f87756edd76de748163596561574b515cda67d86bdc5e706ad268d95bd5625d7b73d671d46dd377d779553f537d937f4f, dh 70 0x942e4e849a8359465ad76bd660726ed366d468db6f5e7c75dc74d578d97a62de5ddd65d2697088767b57405686a022488aa689533a547e8e7d77826463584c525f71d86cda5c80, dh 69 0x35a7854f3b54849b7f55475a7e8f79da7860de738389777b75db6dd463d66ad75dd3676f5f7d765e71535bd96cd270dd6672d561dc69d864594d65587c958157415282a18751]
  sp := [((-2, 0), dh 69 0x33a5864a2d4c8299805039527c8d7a56455864db5f6f87756edddc5e706b6a748163596561574b515cda67d871d268d95bd5625d7b73d6ded46dd37776d779553f537d937f4f), ((-2, 1), dh 70 0x942e4e849a8359465ad7d660726e6f5e7c75dc74696b6c7088767b57405686a022488aa689533a547e8e7d77826463584c525f71d8d578d97a62de5ddd65d2d366d468dbda5c80), ((-2, 2), dh 69 0x35a7854f3b54849b7f55475a7e8f79da7860de738389777b75db6dd463d66c6a6970d75dd3676f5f7d765e71535bd9dd6672d561dcd2d864594d65587c958157415282a18751), ((-1, 0), dh 69 0x33a5864a2d4c8299805039527c8d7a56455864db5f6f87756e6d6768d6d4d95bd5625d7b73748163596561574b515cdadd76ded86bdc5e706ad271d377d779553f537d937f4f), ((-1, 1), dh 70 0x942e4e849a8359465ad774d578d97a62de5ddd65d2697088767b57405686a022488aa689533a547e8e7d77826463584c525f71d660726e6c6bd366d468db6f5e7c75dcd8da5c80), ((-1, 2), dh 69 0x35a7854f3b54849b7f55475a7e8f79da7860de738389777b75db6dd463d670d75dd36a6c676f5f7d765e71535bd9d2dd6672d561dc69d864594d65587c958157415282a18751), ((0, 0), dh 69 0x33a5864a2d4c8299805039527c8d7a5645586468676bdc5e706ad2db5f6f87756e6dd8dd76de748163596561574b515cdad95bd5625d7b73d671d4d377d779553f537d937f4f), ((0, 1), dh 70 0x942e4e849a8359465ad76563584c525f71d86cd2697088767b57405686a022488aa689533a547e8e7d778264666bd3d660726ed468db6f5e7c75dc74d578d97a62de5dddda5c80), ((0, 2), dh 69 0x35a7854f3b54849b7f55475a7e8f79da7860de738389777b75dbddd75dd36a6672d561dc69676f5f7d765e71535bd96c6dd470d6d263d864594d65587c958157415282a18751), ((1, 0), dh 69 0x33a5864a2d4c8299805039527c8d7a56455864db5f6f87756edd76de748163596561574b515cdad267d8dc5e706a68d95bd5625d7b73d671d46b6dd377d779553f537d937f4f), ((1, 1), dh 70 0x942e4e849a8359465ad765d660726ed3db6f5e7c75dc74d578d97a62de5dddd2d468697088767b57405686a022488aa689533a547e8e7d77826463584c525f71d8666b6cda5c80), ((1, 2), dh 69 0x35a7854f3b54849b7f55475a7e8f79da786061dcde738389777b75dbd86c6a6672d5d75dd363d270dd6d69d4676f5f7d765e71535bd9d664594d65587c958157415282a18751), ((2, 0), dh 69 0x33a5864a2d4c8299805039527c8d7a56455864db5f6f87756edd76de748163596561574b515cda6768d86bdc5e706ad2d95bd5625d7b73d671d46dd377d779553f537d937f4f), ((2, 1), dh 70 0x942e4e849a8359465ad75d6b60726ed36668ddd665d4db6f5e7c75dc74d578d97a62ded2697088767b57405686a022488aa689533a547e8e7d77826463584c525f71d86cda5c80), ((2, 2), dh 69 0x35a7854f3b54849b7f55475a7e8f79da78606a5dd3676f5f7d765e71535bd96cd270dd6672d561d7de738389777b75db6dd463d6dc69d864594d65587c958157415282a18751)]
  vx := ![dh 81 0x488d8e898a8b8687888384858081827d7e7f7a7b7c7778797475767172736e666762636bd6d7db696a6cdad5d865dcd46ddd68d96f70ded3645f60615c5d5e595a5b5657585354555051524d4e4f4a4b4c47, dh 82 0x488d9195878b8f8185897b7f8375797d6f737769d4d66a6b5d6165575b5f5155594b9094988a8e9284888c7e8286787c8072767a6c7074666e6064d2dedad8d7dcd5ddd9db6d716367685a5e6254585c4e5256, dh 82 0x8a454d4f4b535551595b575f615d656763ded5db706b6dd2dcdad7ddd8d966d6d36971736f7779757d7f7b838581898b87424a4c4850524e5658545c5e5a626460686a6e6c7476727a7c7880827e8688848c8e, dh 81 0x8a453741483a444b3d474e404a51434d5446505749535a4c565d4f5960525c63555f665862695b656c5e686f616b7264d8d2dad6ddd3dcdbd4ded9d76e756771786a747b6d777e707a81737d847680877983, dh 81 0x8a454f504852534b55564e5859515b5c545e5f5761625a64d7d26b70ddd5dade636d68606ad3d466655d676ed9d8dbdc716973746c76776f797a727c7d757f807882837b85867e8889818b8c848e8f879192, dh 81 0x488d9b9a8a9897879594849291818f8e7e8c8b7b898878868575838272807f6f7d7c6c7a796977766674736370606ed5d9dcd3d8de716757656a5a686d5d6bddd4dadbd2d664546261515f5e4e5c5b4b5958, dh 81 0x8a45434a48464d4b49504e4c53514f5654525957555c5a585f5d5b62605e65d2d5646b63616866ded7d3da67dc6c6a716f6edbd6d9d4dd696d7472707775737a78767d7b79807e7c83817f8684828987858c, dh 81 0x488d8c7c8a89798786768483738180707e7d6d7b7a6a7877677574647271616fd2685866d4d8d66e5e6c6b5b69dadcd7d5dedbd3dd6555636252605f4f5d5c4c5a59495756465453435150404e4d3d4b4a3a, dh 81 0x8a453846483b494b3e4c4e414f514452544755574a585a4d5b5d505e605361635664dbd7d4dcd9695c6add665967d8d3ded6d5d26c5f6d6f6270726573756876786b797b6e7c7e717f817482847785877a88, dh 81 0x8a45403e4843414b46444e4947514c4a544f4d5752505a55535d5856605b59635e5c66615f69d2d7da64626c67656f6a68726dd3d9dedd6b7570d4d5dcd6d86e7873717b76747e7977817c7a847f7d878280, dh 81 0x8a45473d484a404b4d434e504651534954564c57594f5a5c525d5f5560625863ddde6e646f71d6dbd5d3d7d9dad4d2655b66685e696b616cd86772746a75776d787a707b7d737e807681837984867c87897f, dh 81 0x488d92978a8f94878c9184898e81868b7e83887b8085787d82757a7f72777c6f74796c717669d8d4d76bdbdedc6368d26d6065d9d3d5d6706e7366da6a5d62675a5f64575c6154595e51565b4e53584b5055, dh 82 0x488d9a9287948c818e867b888075827a6f7c7469766edcdddbd9d5d463d6dad3d270685d6a6257645c515e564b909d958a978f8491897e8b8378857d727f776c7971d7d866736b606d655a675f5461594e5b53]
theorem wok13 : WOK spec13 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem qok13 : QOK spec13 (dt 192 0xd667686768d668d6676867d767d768d76867d265666566d266d2656665d965d966d96665da64666466da66da64d664656465d665d664d364686468d368d3646664d864d866d866646564d764d765d76564dc63656365dc65dc63d263646364d264d2636563d863d865d86563de71667166de66de71dc71677167dc67dc716371d771d763d76371dd70637063dd63dd70d670717071d671d6706670d670d666d666706370de70de63de63707170d770d771d77170de6e636e63de63de6ed66e666e66d666d66ed46e706e70d470d46ed26e6f6e6fd26fd26e676ed86ed867d8676e666ed46ed466d4666e646ed56ed564d5646e706edb6edb70db706e6f6ed96ed96fd96f6ed66d6e6d6ed66ed66dd26d686d68d268d26d686ddd6ddd68dd686d6f6dd86dd86fd86f6d6e6dd76dd76ed76e6ddc6c6e6c6edc6edc6cd26c6d6c6dd26dd26c706cd46cd470d4706c6e6cd86cd86ed86e6cdd6b706b70dd70dd6bd66b636b63d663d66bd26b6c6b6cd26cd26b676bd36bd367d3676b666bdd6bdd66dd666b636bd46bd463d4636b706bd26bd270d2706b6d6bdb6bdb6ddb6d6bda6a6c6a6cda6cda6ad66a6b6a6bd66bd66ad46a666a66d466d46ad36a6e6a6ed36ed36ad26a656a65d265d26a666ad36ad366d3666a656add6add65dd656a636a646a646364636a6b6ad76ad76bd76b6add696e696edd6edd69db69646964db64db69d969686968d968d969d869676967d867d869d3696d696dd36dd3696869d269d268d268696769da69da67da67696d69d469d46dd46d696b69d869d86bd86b69) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem chk13 : rowsOK spec13 cert13 = true := rowsF_ok (by decide +kernel)
theorem large13 (s : ℕ) (hs : 60 ≤ 4*s+1) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+13))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3+13) := by
  refine large spec13 _ cert13 wok13 qok13 chk13 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) s
    (by show 4*(10:ℤ)+20 ≤ 4*(s:ℤ)+1; omega) ?_
  unfold OMA.S_mo_106746.completeGenus
  have h1 : (12*s+3+13)*((12*s+3+13)-1) = 144*(s*s) + 372*s + 240 := by
    rw [show (12*s+3+13)-1 = 12*s+15 by omega]; ring
  have h2 : ((12*s+3+13)-3)*((12*s+3+13)-4) = 144*(s*s) + 300*s + 156 := by
    rw [show (12*s+3+13)-3 = 12*s+13 by omega, show (12*s+3+13)-4 = 12*s+12 by omega]; ring
  rw [h1, h2]
  norm_num
  generalize s*s = t
  omega
end RYSpec


namespace SymCert
open NextCert
def RowGood (n : ℕ) (f : ℕ → ℕ → ℕ) (bad : List (ℕ × ℕ)) (u : ℕ) : Prop :=
  (∀ v < n, v ≠ u → f u v ≠ u ∧ f u v < n ∧ f u v ≠ v ∧ TriP f bad u v) ∧
  (∀ v w, v < n → w < n → v ≠ u → w ≠ u → f u v = f u w → v = w) ∧
  (∀ v w, v < n → w < n → v ≠ u → w ≠ u → ∃ k, (f u)^[k] v = w)
theorem genus_of_rows (n : ℕ) (hn3 : 3 ≤ n) (f : ℕ → ℕ → ℕ) (bad : List (ℕ × ℕ))
    (hc : countB n bad.length = true) (hrow' : ∀ u < n, RowGood n f bad u) :
    orientableGenus (⊤ : SimpleGraph (Fin n)) ≤ completeGenus n := by
  classical
  have hrow : ∀ u : Fin n, RowGood n f bad u.1 := fun u => hrow' u.1 u.isLt
  have hpos : 0 < n := by omega
  let N : Fin n → Fin n → Fin n := fun u v => ⟨f u.1 v.1 % n, Nat.mod_lt _ hpos⟩
  have hval : ∀ u v : Fin n, u ≠ v → (N u v).1 = f u.1 v.1 := fun u v huv =>
    Nat.mod_eq_of_lt ((hrow u).1 v.1 v.isLt (fun e => huv (Fin.ext e.symm))).2.1
  have hne : ∀ u v : Fin n, u ≠ v → N u v ≠ u := by
    intro u v huv e
    apply ((hrow u).1 v.1 v.isLt (fun e => huv (Fin.ext e.symm))).1
    rw [← hval u v huv, e]
  have hiter : ∀ (u v : Fin n) (k : ℕ), u ≠ v →
      ((N u)^[k] v).1 = (f u.1)^[k] v.1 ∧ u ≠ (N u)^[k] v := by
    intro u v k huv
    induction k with
    | zero => exact ⟨rfl, huv⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨by rw [hval _ _ ih.2, ih.1], (hne _ _ ih.2).symm⟩
  let badF : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ (p.1.1, p.2.1) ∈ bad)
  have hbc : badF.card ≤ bad.length := by
    refine le_trans ?_ (List.toFinset_card_le bad)
    refine Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) ?_ ?_
    · intro p hp
      exact List.mem_toFinset.2 (Finset.mem_filter.1 hp).2.2
    · intro p _ q _ hpq
      exact Prod.ext (Fin.ext (congrArg Prod.fst hpq)) (Fin.ext (congrArg Prod.snd hpq))
  refine genus_of_next n (Fintype.card_fin n) hn3 N badF hne ?_ ?_ ?_ ?_ ?_
  · intro u v w huv huw e
    refine Fin.ext ((hrow u).2.1 v.1 w.1 v.isLt w.isLt (fun e => huv (Fin.ext e.symm))
      (fun e => huw (Fin.ext e.symm)) ?_)
    rw [← hval u v huv, ← hval u w huw, e]
  · intro u v w huv huw
    obtain ⟨k, hk⟩ := (hrow u).2.2 v.1 w.1 v.isLt w.isLt (fun e => huv (Fin.ext e.symm))
      (fun e => huw (Fin.ext e.symm))
    exact ⟨k, Fin.ext ((hiter u v k huv).1.trans hk)⟩
  · intro u v huv hb
    obtain ⟨-, -, h0, h1⟩ := (hrow v).1 u.1 u.isLt (fun e => huv (Fin.ext e))
    have h2 : (u.1, v.1) ∉ bad := fun h2 =>
      hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, h2⟩)
    obtain ⟨t1, t2⟩ := h1.resolve_right h2
    rw [← hval v u huv.symm] at t1 t2
    have h3 : N v u ≠ v := hne v u huv.symm
    have h4 : u ≠ N v u := fun e => h0 (by rw [← hval v u huv.symm, ← e])
    exact ⟨Fin.ext ((hval _ _ h3).trans t2), Fin.ext ((hval _ _ h4).trans t1)⟩
  · intro p hp
    exact (Finset.mem_filter.1 hp).2.1
  · unfold countB at hc
    rw [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨c1, c2⟩ := hc
    have c3 := Nat.le_of_ble_eq_true c2
    have c1' : bad.length = 0 ∨ 3 ≤ bad.length := c1.imp Nat.eq_of_beq_eq_true
      Nat.le_of_ble_eq_true
    have hX := NextRot.count_bound n hn3
    unfold completeGenus
    generalize n * (n - 1) = X at *
    generalize ((n - 3) * (n - 4) + 11) / 12 = G at *
    split_ifs at c3 ⊢ <;> omega
def br (b : Bool) (x y : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) y x b
theorem br_eq (b : Bool) (x y : ℕ) : br b x y = if b = true then x else y := by
  cases b <;> rfl
def sh (T t x : ℕ) : ℕ := br (Nat.ble T x) x (Nat.mod (Nat.add x t) T)
theorem sh_ge {T t x : ℕ} (h : T ≤ x) : sh T t x = x := by
  unfold sh
  rw [Nat.ble_eq_true_of_le h]
  rfl
theorem sh_lt {T t x : ℕ} (h : x < T) : sh T t x = (x + t) % T := by
  unfold sh
  have h1 : Nat.ble T x = false := by
    cases h2 : Nat.ble T x with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true h2) (by omega)
  rw [h1]
  rfl
theorem mod_if {T x : ℕ} (h : x < 2 * T) : x % T = if x < T then x else x - T := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
theorem sh_if {T t x : ℕ} (h : x < T) (ht : t ≤ T) :
    sh T t x = if x + t < T then x + t else x + t - T := by
  rw [sh_lt h, mod_if (by omega)]
theorem sh_lt_T {T t x : ℕ} (h : x < T) : sh T t x < T := by
  rw [sh_lt h]
  exact Nat.mod_lt _ (by omega)
theorem sh_range {T t x n : ℕ} (hT : T ≤ n) (h : x < n) : sh T t x < n := by
  by_cases hx : T ≤ x
  · rw [sh_ge hx]; exact h
  · exact lt_of_lt_of_le (sh_lt_T (by omega)) hT
theorem sh_back {T t x : ℕ} (ht : t < T) : sh T (T - t) (sh T t x) = x := by
  by_cases hx : T ≤ x
  · rw [sh_ge hx, sh_ge hx]
  · have h1 := sh_lt_T (t := t) (show x < T by omega)
    rw [sh_if h1 (by omega)]
    rw [sh_if (by omega) (by omega)] at h1 ⊢
    split_ifs at h1 ⊢ <;> omega
theorem sh_forth {T t x : ℕ} (ht : t < T) : sh T t (sh T (T - t) x) = x := by
  by_cases hx : T ≤ x
  · rw [sh_ge hx, sh_ge hx]
  · have h1 := sh_lt_T (t := T - t) (show x < T by omega)
    rw [sh_if h1 (by omega)]
    rw [sh_if (by omega) (by omega)] at h1 ⊢
    split_ifs at h1 ⊢ <;> omega
theorem sh_sh {T t b w : ℕ} : sh T t (sh T b w) = sh T ((b + t) % T) w := by
  by_cases hx : T ≤ w
  · rw [sh_ge hx, sh_ge hx, sh_ge hx]
  · have h0 : w < T := by omega
    rw [sh_lt (sh_lt_T h0), sh_lt h0, sh_lt h0, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
theorem sh_sub {T t b c : ℕ} (ht : t < T) (hb : b < T) :
    sh T (T - (b + t) % T) (sh T t c) = sh T (T - b) c := by
  by_cases hx : T ≤ c
  · rw [sh_ge hx, sh_ge hx, sh_ge hx]
  · have h0 : c < T := by omega
    have h1 := sh_lt_T (t := t) h0
    have h2 : (b + t) % T < T := Nat.mod_lt _ (by omega)
    rw [sh_if h1 (by omega), sh_if h0 (by omega)]
    rw [sh_if h0 (by omega)] at h1 ⊢
    rw [mod_if (by omega)] at h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
theorem sh_code {T t a : ℕ} (hT : T % 3 = 0) (ht3 : t % 3 = 0) (ht : t < T) (ha : a < T) :
    sh T t a % 3 = a % 3 ∧ sh T t a - sh T t a % 3 = (a - a % 3 + t) % T := by
  rw [sh_if ha (by omega), mod_if (T := T) (x := a - a % 3 + t) (by omega)]
  split_ifs <;> omega
def f0 (T : ℕ) (R X : ℕ → ℕ → ℕ) (u w : ℕ) : ℕ :=
  br (Nat.ble T u)
    (br (Nat.ble T w) T (sh T (Nat.sub w (Nat.mod w 3)) (X (Nat.sub u T) (Nat.mod w 3))))
    (sh T (Nat.sub u (Nat.mod u 3))
      (R (Nat.mod u 3) (sh T (Nat.sub T (Nat.sub u (Nat.mod u 3))) w)))
theorem f0_dummy {T : ℕ} {R X : ℕ → ℕ → ℕ} {u w : ℕ} (hu : T ≤ u) (hw : T ≤ w) :
    f0 T R X u w = T := by
  unfold f0
  rw [Nat.ble_eq_true_of_le hu, Nat.ble_eq_true_of_le hw]
  rfl
theorem ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases h2 : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true h2) (by omega)
theorem f0_vortex {T : ℕ} {R X : ℕ → ℕ → ℕ} {u w : ℕ} (hu : T ≤ u) (hw : w < T) :
    f0 T R X u w = sh T (w - w % 3) (X (u - T) (w % 3)) := by
  unfold f0
  rw [Nat.ble_eq_true_of_le hu, ble_false hw]
  rfl
theorem f0_plain {T : ℕ} {R X : ℕ → ℕ → ℕ} {u w : ℕ} (hu : u < T) :
    f0 T R X u w = sh T (u - u % 3) (R (u % 3) (sh T (T - (u - u % 3)) w)) := by
  unfold f0
  rw [ble_false hu]
  rfl
theorem f0_equiv {T : ℕ} {R X : ℕ → ℕ → ℕ} {t a c : ℕ} (hT : T % 3 = 0) (ht3 : t % 3 = 0)
    (ht : t < T) (hac : a < T ∨ c < T) :
    f0 T R X (sh T t a) (sh T t c) = sh T t (f0 T R X a c) := by
  by_cases ha : a < T
  · obtain ⟨e1, e2⟩ := sh_code hT ht3 ht ha
    rw [f0_plain ha, f0_plain (sh_lt_T ha), e2, e1, sh_sub ht (by omega), sh_sh]
  · have hc : c < T := by omega
    obtain ⟨e1, e2⟩ := sh_code hT ht3 ht hc
    rw [sh_ge (show T ≤ a by omega), f0_vortex (by omega) hc,
      f0_vortex (by omega) (sh_lt_T hc), e2, e1, sh_sh]
theorem row_translate {n T : ℕ} {R X f : ℕ → ℕ → ℕ} {bad : List (ℕ × ℕ)} {nm : ℕ → Bool}
    (hT3 : T % 3 = 0) (hTn : T ≤ n) {u : ℕ} (huT : u < T) (hnm : nm u = false)
    (hbase : RowGood n (f0 T R X) [] (u % 3))
    (hf : ∀ a c, nm a = false ∨ nm c = false → f a c = f0 T R X a c)
    (hC : ∀ a c, a < n → c < n → nm (f0 T R X a c) = false → f a c = f0 T R X a c) :
    RowGood n f bad u := by
  obtain ⟨g1, g2, g3⟩ := hbase
  have ht : u - u % 3 < T := by omega
  have ht3 : (u - u % 3) % 3 = 0 := by omega
  have hi : u % 3 < T := by omega
  have hu : sh T (u - u % 3) (u % 3) = u := by
    rw [sh_if hi (by omega)]
    split_ifs <;> omega
  generalize u - u % 3 = t at ht ht3 hu
  generalize u % 3 = i at g1 g2 g3 hi hu
  have hσ : ∀ v < n, v ≠ u → ∃ v0 < n, v0 ≠ i ∧ sh T t v0 = v := by
    intro v hv hvu
    refine ⟨sh T (T - t) v, sh_range hTn hv, ?_, sh_forth ht⟩
    intro h
    apply hvu
    rw [← sh_forth (x := v) ht, h, hu]
  have hinj : ∀ a b, sh T t a = sh T t b → a = b := by
    intro a b h
    rw [← sh_back (x := a) ht, h, sh_back ht]
  have hfu : ∀ v0, f u (sh T t v0) = sh T t (f0 T R X i v0) := by
    intro v0
    rw [hf u _ (Or.inl hnm), ← f0_equiv hT3 ht3 ht (Or.inl hi), hu]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv hvu
    obtain ⟨v0, hv0, hvi, rfl⟩ := hσ v hv hvu
    obtain ⟨a1, a2, a3, a4⟩ := g1 v0 hv0 hvi
    obtain ⟨b1, b2⟩ := a4.resolve_right (List.not_mem_nil)
    rw [hfu]
    refine ⟨fun h => a1 (hinj _ _ (h.trans hu.symm)), sh_range hTn a2, fun h => a3 (hinj _ _ h),
      Or.inl ?_⟩
    rw [hfu]
    generalize f0 T R X i v0 = w0 at a1 a2 a3 b1 b2
    constructor
    · have h1 : v0 < T ∨ w0 < T := by
        by_contra hcon
        rw [f0_dummy (by omega) (by omega)] at b1
        omega
      have h2 : f0 T R X (sh T t v0) (sh T t w0) = u := by
        rw [f0_equiv hT3 ht3 ht h1, b1, hu]
      rw [hC _ _ (sh_range hTn hv0) (sh_range hTn a2) (by rw [h2]; exact hnm), h2]
    · have h2 : f0 T R X (sh T t w0) (sh T t i) = sh T t v0 := by
        rw [f0_equiv hT3 ht3 ht (Or.inr hi), b2]
      rw [hu] at h2
      rw [hf _ u (Or.inr hnm), h2]
  · intro v w hv hw hvu hwu h
    obtain ⟨v0, hv0, hvi, rfl⟩ := hσ v hv hvu
    obtain ⟨w0, hw0, hwi, rfl⟩ := hσ w hw hwu
    rw [hfu, hfu] at h
    rw [g2 v0 w0 hv0 hw0 hvi hwi (hinj _ _ h)]
  · intro v w hv hw hvu hwu
    obtain ⟨v0, hv0, hvi, rfl⟩ := hσ v hv hvu
    obtain ⟨w0, hw0, hwi, rfl⟩ := hσ w hw hwu
    obtain ⟨k, hk⟩ := g3 v0 w0 hv0 hw0 hvi hwi
    refine ⟨k, ?_⟩
    have hsc : Function.Semiconj (sh T t) (f0 T R X i) (f u) := fun x => (hfu x).symm
    rw [← hk]
    exact ((hsc.iterate_right k) v0).symm
def nmB (A B u : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Nat.ble B u) true (Nat.ble (Nat.succ u) A)
def allNm (n A B : ℕ) (p : ℕ → Bool) : Bool :=
  allB A p && allB (n - B) (fun j => force (Nat.add B j) p)
theorem allNm_spec {n A B : ℕ} {p : ℕ → Bool} (h : allNm n A B p = true) {a : ℕ} (ha : a < n)
    (hn : nmB A B a = true) : p a = true := by
  unfold allNm at h
  rw [Bool.and_eq_true] at h
  by_cases h1 : a < A
  · exact allB_spec _ h.1 a h1
  · unfold nmB at hn
    rw [ble_false (show A < Nat.succ a by omega)] at hn
    have h2 : B ≤ a := Nat.le_of_ble_eq_true hn
    have h3 := allB_spec _ h.2 (a - B) (by omega)
    rw [force_eq] at h3
    rw [← h3]
    congr 1
    exact (Nat.add_sub_cancel' h2).symm
def dig (b D k : ℕ) : ℕ := Nat.land (Nat.shiftRight D (Nat.mul b k)) (Nat.sub (Nat.shiftLeft 1 b) 1)
def pt (n A B P u w : ℕ) : ℕ :=
  br (nmB A B u) (br (nmB A B w)
    (dig 6 P (Nat.add (Nat.mul (br (Nat.ble B u) (Nat.sub u (Nat.sub B A)) u) (Nat.sub n (Nat.sub B A)))
      (br (Nat.ble B w) (Nat.sub w (Nat.sub B A)) w))) 0) 0
def base (b n T D : ℕ) : ℕ → ℕ → ℕ :=
  f0 T (fun i x => dig b D (Nat.add (Nat.mul n i) x))
    (fun a i => dig b D (Nat.add (Nat.mul n 3) (Nat.add (Nat.mul a 3) i)))
def nxt (b n T A B D P u w : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (base b n T D u w)
    (fun p _ => br (Nat.ble A p) (Nat.add p (Nat.sub B A)) p) (pt n A B P u w)
def symOK (b n T A B D P : ℕ) (bad : List (ℕ × ℕ)) : Bool :=
  (countB n bad.length && (Nat.beq (Nat.mod T 3) 0 && (Nat.ble 3 T && (Nat.ble T n && Nat.ble B T)))) &&
  (allB 3 (rowB n (base b n T D) []) &&
  (allNm n A B (fun a => allNm n A B (fun c => force (pt n A B P a c) (fun p =>
    Nat.beq p 0 || nmB A B (base b n T D a c)))) &&
  allNm n A B (rowB n (nxt b n T A B D P) bad)))
theorem genus_of_sym (b n T A B D P : ℕ) (bad : List (ℕ × ℕ))
    (h : symOK b n T A B D P bad = true) :
    orientableGenus (⊤ : SimpleGraph (Fin n)) ≤ completeGenus n := by
  unfold symOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hc, h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  have k1 : T % 3 = 0 := Nat.eq_of_beq_eq_true h1
  have k2 := Nat.le_of_ble_eq_true h2
  have k3 := Nat.le_of_ble_eq_true h3
  have k4 := Nat.le_of_ble_eq_true h4
  have hn3 : 3 ≤ n := k2.trans k3
  have hp0 : ∀ a c, pt n A B P a c = 0 → nxt b n T A B D P a c = base b n T D a c := by
    intro a c h0
    unfold nxt
    rw [h0]
    rfl
  refine genus_of_rows n hn3 (nxt b n T A B D P) bad hc (fun u hu => ?_)
  cases hnm : nmB A B u with
  | true => exact rowB_spec hn3 hu (allNm_spec h7 hu hnm)
  | false =>
    have huT : u < T := by
      by_contra hcon
      unfold nmB at hnm
      rw [Nat.ble_eq_true_of_le (show B ≤ u by omega)] at hnm
      cases h8 : Nat.ble (Nat.succ u) A <;> rw [h8] at hnm <;> exact absurd hnm (by decide)
    refine row_translate (nm := nmB A B) k1 k3 huT hnm
      (rowB_spec hn3 (by omega) (allB_spec _ h5 (u % 3) (Nat.mod_lt _ (by omega)))) ?_ ?_
    · intro a c hac
      apply hp0
      unfold pt
      rcases hac with h8 | h8
      · rw [h8]; rfl
      · rw [h8]
        cases nmB A B a <;> rfl
    · intro a c ha hc' h8
      apply hp0
      cases h9 : nmB A B a with
      | false => unfold pt; rw [h9]; rfl
      | true =>
        cases h10 : nmB A B c with
        | false => unfold pt; rw [h9, h10]; rfl
        | true =>
          have h11 := allNm_spec (allNm_spec h6 ha h9) hc' h10
          rw [force_eq, Bool.or_eq_true] at h11
          rcases h11 with h12 | h12
          · exact Nat.eq_of_beq_eq_true h12
          · have h13 : nmB A B (base b n T D a c) = false := h8
            rw [h12] at h13
            exact absurd h13 (by decide)
end SymCert
namespace SymCert
open NextCert
theorem genus_of_labels (n F : ℕ) (hn3 : 3 ≤ n) (f l : ℕ → ℕ → ℕ) (bad : List (ℕ × ℕ))
    (hrow' : ∀ u < n, RowGood n f bad u)
    (hl : ∀ u < n, ∀ v < n, u ≠ v → l v (f v u) = l u v)
    (hs : ∀ c < F, ∃ u < n, ∃ v < n, u ≠ v ∧ l u v = c)
    (hF : 2 + n*(n-1)/2 ≤ 2*completeGenus n + n + F) :
    orientableGenus (⊤ : SimpleGraph (Fin n)) ≤ completeGenus n := by
  classical
  have hrow : ∀ u : Fin n, RowGood n f bad u.1 := fun u => hrow' u.1 u.isLt
  have hpos : 0 < n := by omega
  let N : Fin n → Fin n → Fin n := fun u v => ⟨f u.1 v.1 % n, Nat.mod_lt _ hpos⟩
  have hval : ∀ u v : Fin n, u ≠ v → (N u v).1 = f u.1 v.1 := fun u v huv =>
    Nat.mod_eq_of_lt ((hrow u).1 v.1 v.isLt (fun e => huv (Fin.ext e.symm))).2.1
  have hne : ∀ u v : Fin n, u ≠ v → N u v ≠ u := by
    intro u v huv e
    apply ((hrow u).1 v.1 v.isLt (fun e => huv (Fin.ext e.symm))).1
    rw [← hval u v huv, e]
  have hiter : ∀ (u v : Fin n) (k : ℕ), u ≠ v →
      ((N u)^[k] v).1 = (f u.1)^[k] v.1 ∧ u ≠ (N u)^[k] v := by
    intro u v k huv
    induction k with
    | zero => exact ⟨rfl, huv⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨by rw [hval _ _ ih.2, ih.1], (hne _ _ ih.2).symm⟩
  have hinj : ∀ u v w : Fin n, u ≠ v → u ≠ w → N u v = N u w → v = w := by
    intro u v w huv huw e
    refine Fin.ext ((hrow u).2.1 v.1 w.1 v.isLt w.isLt (fun e => huv (Fin.ext e.symm))
      (fun e => huw (Fin.ext e.symm)) ?_)
    rw [← hval u v huv, ← hval u w huw, e]
  have hcyc : ∀ u v w : Fin n, u ≠ v → u ≠ w → ∃ k : ℕ, (N u)^[k] v = w := by
    intro u v w huv huw
    obtain ⟨k, hk⟩ := (hrow u).2.2 v.1 w.1 v.isLt w.isLt (fun e => huv (Fin.ext e.symm))
      (fun e => huw (Fin.ext e.symm))
    exact ⟨k, Fin.ext ((hiter u v k huv).1.trans hk)⟩
  have hr := NextRot.rotN_rot N hne hinj hcyc
  set r := NextRot.rotN N hne hinj with hrdef
  have hex : ∀ v, ∃ d : (⊤ : SimpleGraph (Fin n)).Dart, d.fst = v := fun v => by
    obtain ⟨w, hw⟩ := ((⊤ : SimpleGraph (Fin n)).degree_pos_iff_exists_adj v).1
      (by rw [NextRot.top_degree]; omega)
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have hpar := OMA.Sol106746H2.faces_parity hr hex
  have h3 := OMA.Sol106746H2.three_mul_faces_le hr (fun v => by rw [NextRot.top_degree]; omega)
  have hD : Nat.card (⊤ : SimpleGraph (Fin n)).Dart = n * (n - 1) := by
    rw [Nat.card_eq_fintype_card, NextRot.top_darts]
  have hV : Nat.card (Fin n) = n := Nat.card_fin n
  have hcb := NextRot.count_bound n hn3
  have hfaces : F ≤ faces (⊤ : SimpleGraph (Fin n)) r := by
    let φ := r * reverseDart (⊤ : SimpleGraph (Fin n))
    let g : (⊤ : SimpleGraph (Fin n)).Dart → ℕ := fun d => l d.fst.1 d.snd.1
    have hg : ∀ d, g (φ d) = g d := by
      intro d
      show l d.snd.1 (N d.snd d.fst).1 = l d.fst.1 d.snd.1
      rw [hval _ _ d.fst_ne_snd.symm]
      exact hl _ d.fst.isLt _ d.snd.isLt (fun e => d.fst_ne_snd (Fin.ext e))
    let G : Quotient (Equiv.Perm.SameCycle.setoid φ) → ℕ :=
      Quotient.lift g (fun _ _ h => OMA.Sol106746H2.sameCycle_invariant φ g hg h)
    have hsub : Finset.range F ⊆ Finset.univ.image G := by
      intro c hc
      obtain ⟨u, hu, v, hv, huv, e⟩ := hs c (Finset.mem_range.1 hc)
      refine Finset.mem_image.2 ⟨Quotient.mk _ ⟨(⟨u, hu⟩, ⟨v, hv⟩),
        (SimpleGraph.top_adj _ _).2 (fun h => huv (congrArg Fin.val h))⟩, Finset.mem_univ _, e⟩
    have h4 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_univ, ← Nat.card_eq_fintype_card] at h4
    exact h4
  have hdvd : 2 ∣ n * (n - 1) := by
    have h5 := (⊤ : SimpleGraph (Fin n)).dart_card_eq_twice_card_edges
    rw [NextRot.top_darts] at h5
    exact ⟨_, h5⟩
  rw [hD] at hpar h3
  rw [hV] at hpar
  have hD0 : 6 ≤ n * (n - 1) := by omega
  generalize hX : n * (n - 1) = X at *
  generalize hFdef : faces (⊤ : SimpleGraph (Fin n)) r = F' at *
  unfold orientableGenus
  rw [hD, if_neg (by omega)]
  have hmem : (2 + X / 2 - n - F') / 2 ∈ {g : ℕ | ∃ r : Equiv.Perm (⊤ : SimpleGraph (Fin n)).Dart,
      isRotation (⊤ : SimpleGraph (Fin n)) r ∧
      2 + X / 2 = 2*g + Nat.card (Fin n) + faces (⊤ : SimpleGraph (Fin n)) r} := by
    refine ⟨r, hr, ?_⟩
    rw [hV, hFdef]
    omega
  exact (Nat.sInf_le hmem).trans (by omega)
theorem small_n8 : orientableGenus (⊤ : SimpleGraph (Fin 8)) ≤ completeGenus 8 := by
  have h : allB 8 (rowB 8 (tabF 8 4 0x521430600731524600217433010657224070561514070364325060717265430)
      [(5, 0), (5, 1), (0, 2), (1, 2), (2, 3), (3, 5), (6, 5), (2, 6)]) = true := by decide +kernel
  exact genus_of_labels 8 18 (by decide) (tabF 8 4 0x521430600731524600217433010657224070561514070364325060717265430)
    (tabF 8 5 0x1a3073520880257ad066c40a230e14bd8080d45820ef03844705ac3816302d4941c023148310400)
    [(5, 0), (5, 1), (0, 2), (1, 2), (2, 3), (3, 5), (6, 5), (2, 6)]
    (fun u hu => rowB_spec (by decide) hu (allB_spec _ h u hu)) (by decide +kernel) (by decide +kernel) (by decide)
end SymCert
namespace SymCert
theorem small_v0 (s : ℕ) (h0 : 1 ≤ s) (h1 : s ≤ 4) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3))) ≤ completeGenus (12*s+3) := by
  interval_cases s
  · exact genus_of_sym 4 15 15 0 15 0x643cb51a97e800da94e06d573bc80292783dc45e6b1a0 0 [] (by decide +kernel)
  · exact genus_of_sym 5 27 27 0 27 0xc20f1789d499aca683e5aa06d56b900066cf8380652c94bb3299eab2694e38e1001544d43f2922dc3be147a4a6c81746886c0 0 [] (by decide +kernel)
  · exact genus_of_sym 6 39 39 0 39 0x1210392374d2897d744c40f78b14759566680671b61a5018a14ce20002589570e0065914148cc28f11a85294b7e07586494e66de3451c35e42000a109321b95511138f8c928d5037e440b69e75858781264c7059865c1880 0 [] (by decide +kernel)
  · exact genus_of_sym 6 51 51 0 51 0x18103c2fa53289ae375240fa9744d59594b14c71b932b078a17e6806a2779a501bad64e200031b9ba0e006897714bcc59541ab52291120a58c4fae69de94b7ec8e46494f286a3451c37702000ad099227c6111739bbd529350fac9411683a7058d82a96470b99e8d8887b127cca05c86741b80 0 [] (by decide +kernel)
end SymCert
namespace SymCert
def patch2 : ℕ := 0x3000000000000000000005800000000005005c0000000000000000000000000000000000580000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem small_v2 (s : ℕ) (h0 : 1 ≤ s) (h1 : s ≤ 10) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+2))) ≤ completeGenus (12*s+3+2) := by
  interval_cases s
  · exact genus_of_sym 5 17 15 15 15 0x32b420734692140b605483ba00798625248e019a53c16c401ee0be0748da52098642d40 0x30000000000040000000000038044000000000000000000000000040000000000000000000000f000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      [(7, 16), (11, 7), (13, 14), (14, 15), (15, 13), (15, 16), (16, 11), (16, 15)] (by decide +kernel)
  · exact genus_of_sym 5 29 27 12 18 0x32e420d646f2441761d459ae49852bac06c86bb80d9862b3e0e0194b252ecca67aac9a53f2384037a0ef8dabf2522123a2d47c4a718098675ec0 patch2
      [(7, 28), (11, 7), (25, 26), (26, 27), (27, 25), (27, 28), (28, 11), (28, 27)] (by decide +kernel)
  · exact genus_of_sym 6 41 39 12 30 0x31650409a50d511d02330d2917d748f40584b6075a06667897146da9018884cea009c60c289570e0065914148cc28f11a85294b7e07586494e66de3451e85e42009e6067a1385b94510e54f80b28d2437d140891e69758761265d702306523880 patch2
      [(7, 40), (11, 7), (37, 38), (38, 39), (39, 37), (39, 40), (40, 11), (40, 39)] (by decide +kernel)
  · exact genus_of_sym 6 53 51 12 42 0x3171040cb10db12902f31329dae3495411b5760d58594b78f72c9f29078a07e6a89a1485ac01b8864ed00cc60c2b9ba0e006897714bcc59541ab52291120a58c4fae69de94b7ec8e46494f286a3451f4770200cf2073d19b67c4511485bb0b29354fad140e24399758dc2a95d70891e8238876127e9a023066afb80 patch2
      [(7, 52), (11, 7), (49, 50), (50, 51), (51, 49), (51, 52), (52, 11), (52, 51)] (by decide +kernel)
  · exact genus_of_sym 7 65 63 12 54 0x30af40807cf41a108d403b18645296ebc91b2075ca3304cb11625cf15381598b483513856f950f50b16b2601d7204a99b09685139a7805d083e3a0007e181827485a0e001971d5051d8c446ce1a7248b172081a9814542266679e916eb17a4623d5b25aa928b3ee14b032249be4ed86850f011bc1001fbe02fe01f72cde8508696a7702c519426db912050a8f645cb13120d89d3839e36588d10d60a95a9502121e4cbd70730492b5680860640edd00 patch2
      [(7, 64), (11, 7), (61, 62), (62, 63), (63, 61), (63, 64), (64, 11), (64, 63)] (by decide +kernel)
  · exact genus_of_sym 7 77 75 12 66 0x30b2408095241a70904047187c53586ec92120a62af3064b1d7a8cf1b3845f97484d1056e2d5155111cca603573862f9b0f68b19b2781dd20569a109805169a90063084a3a60096181828c9e00e0019d23685238c5c8541a8a4911d38820982c6c8267e7851708b1da492561b272a9e916ee1ab0623d5be66d928b3f117bc32249ca5b086850f314c810025ca032e6258afe4850881cb3882c51f5a9e191206909b7c5cb192a3de9d3850483708d1139109ba95039e3664bd70d60a98b5682121e58edd0730495c180086064d1e300 patch2
      [(7, 76), (11, 7), (73, 74), (74, 75), (75, 73), (75, 76), (76, 11), (76, 75)] (by decide +kernel)
  · exact genus_of_sym 7 89 87 12 78 0x30b54080ad541ad093405318945419f1c92720d68bb307cb2992bcf2138765a34865111865d51b501628b604d7507b59b156911fca7835d386efa10f80b1cb2901e320629a709985199aa806908563ac00ae18182a4b660e001a329805298c749da1aa24972350826984484e269678b1d20b23a4146c2328aaaa979ee20b092561be7ed9e916f11dbc623d5ca730928b3f41ac832249d667386850f617d41002bd6035ec2ba32ea85089a2bfa02c52572ce79120816a7945cb1f426e49d3868a8f888d119120e1a95052a4e7cbd7139109eb56839e3670edd0d60a9bc1802121e651e30730498cd9808606594e900 patch2
      [(7, 88), (11, 7), (85, 86), (86, 87), (87, 85), (87, 88), (88, 11), (88, 87)] (by decide +kernel)
  · exact genus_of_sym 7 101 99 12 90 0x30b84080c5841b3096405f18ac54db74c92d2106ec73094b35aaecf2738a6baf487d11d9e8d52150468976065705922db1b69725e2784dd50875a11581122ca90363387afa70f98b1fb2a81e9206e9ad09b051c9ac006f08623b200c618182bccec0e001a92f9852f8c8cb601aba49d296882c985c9d426ae7912338b29a42c84832a2a851d08e26b0c26edbe96daa979f123bc92561ca8b09e916f420c8623d5d67f3928b3f71dd432249e273686850f91ae010031e2038f231bb5f08508b28cbb82c52b8afed912099cb3ac5cb255a9ea9d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18039e367d1e30d60a9ecd982121e714e9073049bd9b008606657ef00 patch2
      [(7, 100), (11, 7), (97, 98), (98, 99), (99, 97), (99, 100), (100, 11), (100, 99)] (by decide +kernel)
  · exact genus_of_sym 7 113 111 12 102 0x30bb4080ddb41b9099406b18c4559cf7c93321374d330acb41c31cf2d38d71bb4895129b6bd5275076ea3607d711aa5db216816b8b7865d689fba11b81728e2904e350935a71599125caa83693886fad0fb0b22b2c01ef207a9b309c851f9ad8075086e3b800de18182d4e720e001af35b05358ca4ce61ad24a32f808329874b5a26c67972950b2fa4449ce32baa8b2320e2cb0148423eaedb69dcf129bcc26edcaa30aa979f426c892561d69739e916f723d4623d5e28b6928b3fa20e032249ee7f986850fc1dec10037ee03bf837d38f68508caed7d02c531a32f39120b22bfc45cb2b72cf09d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9839e36894e90d60aa1d9b02121e7d7ef073049ee5c80860671af500 patch2
      [(7, 112), (11, 7), (109, 110), (110, 111), (111, 109), (111, 112), (112, 11), (112, 111)] (by decide +kernel)
  · exact genus_of_sym 7 125 123 12 114 0x30be4080f5e41bf09c407718dc565e7ac9392167adf30c4b4ddb4cf3339077c748ad135ceed52d50a74af609571dc28db276847197787dd05b62e12181d2efa9066368abba71b9972be2a84e9509f5ad15b1128cac036f3892fb30fc8b25b2d81f520869b909e05229af007b087a3be00f618182ecff80e001b53bc853b8cbce6c1aea4a93598838988cce026de79d2f68b35a45cb5432d2a912938e32b02c9c83ec6d85230912fbcf2879cabb0b69dcf42cc8c26edd6af3aa979f729d492561e2a369e916fa26e0623d5ee979928b3fd23ec32249fa8bc86850ff20f81003dfa03efe3debbfc8508e34e3e82c537bb5f99120ca8cbdc5cb318aff69d38b1cb3d08d12b5a9f3a9509909bc4bd7252a3f0b56880483b8edd1ff1cadc1806b666ad1e319c16aacd9852a4ea14e913910a7d9b039e36957ef0d60aa4e5c82121e89af507304a1f1e0086067ddfb00 patch2
      [(7, 124), (11, 7), (121, 122), (122, 123), (123, 121), (123, 124), (124, 11), (124, 123)] (by decide +kernel)
def patch3 : ℕ := 0x344001000000000000000000040010000000200b00000000d48035200000000000200000044400000000000000000000000000000000000000000000000000000000000348000000000000000000b00000000000000000000000000000000900000300000000000000044000000000000000000000000000000000000001100000000008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001008000000000000000000024040000001100d00000000000000000b240000000004000000440000000000000000000000000000000
theorem small_v3 (s : ℕ) (h0 : 2 ≤ s) (h1 : s ≤ 12) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+3))) ≤ completeGenus (12*s+3+3) := by
  interval_cases s
  · exact genus_of_sym 5 30 27 9 21 0x405b0f585e7039be3b5f32e2151692a14ae82661da0483b7120707e80a315a4a1d995cf75959d7c4789074392f36d13d95a1ac34ad47c4a7186ba8712e0 patch3
      [(1, 28), (2, 27), (3, 1), (27, 3), (28, 29), (29, 2)] (by decide +kernel)
  · exact genus_of_sym 6 42 39 9 33 0x10058839a42e59037d57675e894d11122248f40584b60e5a066678a7146da0463074c0240a630880dc56601618545050730a3c46a14a535f81d6192d39db7a23a3917a090290651689d309b32180e88f54b28d2437d140691e69758761265d726a485048c0 patch3
      [(1, 40), (2, 39), (3, 1), (39, 3), (40, 41), (41, 2)] (by decide +kernel)
  · exact genus_of_sym 6 54 51 9 45 0x1005b83cb02f1c03adba738f4c5311d22e495411b5760d58594b78f72c9f290e8a07e6a8aa1485a046307640240d6f0880e86f20221855dc5073165506ad48a4448296313eb9a77a535fb239192d3ce1aae3afc1dd09035071174cd90a732db14b9b84b29354fad140e24399758dc2a95d70691e8238876127e9a32d48684bc0 patch3
      [(1, 52), (2, 51), (3, 1), (51, 3), (52, 53), (53, 2)] (by decide +kernel)
  · exact genus_of_sym 7 66 63 9 57 0x4005740df3c16f5e036e85abf5f01e9908a443a246c81d728cc132c458973c54e05662d20d44e15be543d42c5ac980e5c812a66c29a144e68086181cf8012020bb04201b442f802e0c14ea8281c6223670d392458b9040d4c0a2a113333cf48b758bd2311ead92d549469f70a5819164dfa76ce873b788e00901040bd0b01f9f04cc6397069d275a2c519426db912050a8f645cb13120d89d3839e36588d10d60a95a9501921e4cbd70730492b568fa0884011d80 patch3
      [(1, 64), (2, 63), (3, 1), (63, 3), (64, 65), (65, 2)] (by decide +kernel)
  · exact genus_of_sym 7 78 75 9 69 0x40058c0e5481726403869e0cb773249f08d444624848298abcc192c75ea33c6ce117e5d2134415b8b5455444732980d5ce18be6c3da2c66c9e0e74815a6842a0145a68086181d28012026c704201c04f2803a0c151b4281c62e42a0d452488e9c4104c16364133f3c28b8458ed2492b0d93954f48b770d58311eadf336c9469f88bde19164e5ad851874790a660901340c90b325a504fc6458882333722c51f5a9e191206909b7c5cb192a3de9d3850483708d1139109ba95039e3664bd70d60a98b5681921e58edd0730495c1812a6884c12380 patch3
      [(1, 76), (2, 75), (3, 1), (75, 3), (76, 77), (77, 2)] (by decide +kernel)
  · exact genus_of_sym 7 90 87 9 81 0x4005a40eb541756a039eb66d78f62aa50904452249c835a2ecc1f2ca64af3c84e1d968d2194446197546d4058a2d8135d41ed66c55a447f29e0d74e1bbe843e02c72ca40e8c818a69c2a6146668086181d5801202cd304201cc5b580460c154c0281c63a4ed0d5124b91a84134c22427134b3c58e90591d20a36119455554bcf71058492b0df3f6cf48b788ede311eae539849469fa0d6419164ebb39d48753a8bec0901640d50b62bab052c651a09a93f8a2c52572ce79120816a7945cb1f426e49d3868a8f888d119120e1a95052a4e7cbd7139109eb56839e3670edd0d60a9bc1801921e651e30730498cd995ac885812980 patch3
      [(1, 88), (2, 87), (3, 1), (87, 3), (88, 89), (89, 2)] (by decide +kernel)
  · exact genus_of_sym 7 102 99 9 93 0x4005bc0f1601787003b6cece3a7930ab093445e24b4841bb1cc252cd6abb3c9ce29aebd21f44767a35485411a25d8195c1648b6c6da5c9789e1375421d684560448b2a40d8ce1ebe9c3e62c7ecaa0ea481ba6b42ac147268086181d88012032df04201d867880520c157cc281c6465b00d5d24e94b44164c2e4ea13573c8919c594d21642419515428e847135861376df4b6d54bcf891de492b0e54584f48b7a1064311eaeb3f9c9469fb8eea19164f1b9b57875fc0d720901940e10b931b1055c65db8b2f4ba22c52b8afed912099cb3ac5cb255a9ea9d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18039e367d1e30d60a9ecd981921e714e9073049bd9b18b2886412f80 patch3
      [(1, 100), (2, 99), (3, 1), (99, 3), (100, 101), (101, 2)] (by decide +kernel)
  · exact genus_of_sym 7 114 111 9 105 0x4005d40f76c17b7603cee72efbfc36b1096446a24cc84dd34cc2b2d070c73cb4e35c6ed22544a6daf549d41dba8d81f5c46a976c85a05ae2de1975a27ee846e05ca38a4138d424d69c56644972aa0da4e21beb43ec2c8acb00ebc81ea6cc2b2147e68086181db8012038eb04201e473b805e0c15ad8281c6526730d6925197c04194c3a5ad13633cb94a8597d2224e7195d5459190716580a4211f576db4ee7894de61376e5518554bcfa1364492b0eb4b9cf48b7b91ea311eaf145b49469fd107019164f7bfcda876bd8ef80901c40ed0bc37b7058c669d0cb557ba2c531a32f39120b22bfc45cb2b72cf09d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9839e36894e90d60aa1d9b01921e7d7ef073049ee5c9bb8887013580 patch3
      [(1, 112), (2, 111), (3, 1), (111, 3), (112, 113), (113, 2)] (by decide +kernel)
  · exact genus_of_sym 7 126 123 9 117 0x4005ec0fd7817e7c03e6ff8fbd7f3cb7099447624e4859eb7cc312d376d33ccce41df1d22b44d73bb54b5429d2bd8255c770a36c9da11c65de1f7416d8b8486074bbea4198da2aee9c6e65caf8aa13a5427d6b456c44a32b00dbce24becc3f22c96cb60ed4821a6e42b8148a68086181de801203ef704201f07fe806a0c15de4281c65e7360d752549acc41c4c46670136f3ce97b459ad22e5aa1969548949c71958164e41f636c29184897de7943ce55d85b4ee7a166461376eb579d54bcfb94ea492b0f151b4f48b7d1370311eaf74bcc9469fe91f619164fdc5e5d8777f107e0901f40f90bf3dbd05bc675e8e3b63d22c537bb5f99120ca8cbdc5cb318aff69d38b1cb3d08d12b5a9f3a9509909bc4bd7252a3f0b56880483b8edd1ff1cadc1806b666ad1e319c16aacd9852a4ea14e913910a7d9b039e36957ef0d60aa4e5c81921e89af507304a1f1e1ebe887c13b80 patch3
      [(1, 124), (2, 123), (3, 1), (123, 3), (124, 125), (125, 2)] (by decide +kernel)
  · exact genus_of_sym 8 138 135 9 129 0x10005820386840b8584037f457d877788853d04710882123f1065816b18371659795f1e391c4d7b532431224173472a332835753b302b2e296d2f362d341d6f233c253a11671742274005690b481f468061864e214c74637a541952685b6e5a1b585c5d6260135e50555666156444574a6c0d6a384f3e720f702c5132780e762049267e0a7c144b1a01060c074300090089830208037c458600760605417014070c6a3f641a81125e3b58207d1852394c267b1e4635402c77243a333432752a2e2f28387130222d1c3e6f36162910446b3c0a27044a694285237f50654879217356634e6d1d675c5f54611b5b625d5a55174f6859604915436e57663d113774536c310f2b7a5172250d1f804d78190b13874b7e820e83844788090089018505888743027b0c81803e826f750b0a3d69637f1110385d577a171637514b791d1c32453f7423223139337329282c2d276e2f2e2b211b6d353426150f683b3a25090367414020847e6247461f7872614d4c1a6c665c535219605a5b595814544e565f5e1348425565640e3c36506b6a0d302a4f717006241e4a7776071812497d7c86890844048300 patch3
      [(1, 136), (2, 135), (3, 1), (135, 3), (136, 137), (137, 2)] (by decide +kernel)
  · exact genus_of_sym 8 150 147 9 141 0x100058e0392900b9190038b4b899383949143047d088e124510718d77183d1665856b1e3f1c59875f2437224d7f532a392841814730312e35793b363334297b2f3c2b3a1d7323422d40117517482546056d0b4e274c8c6f92541f528067865a215874697a60195e68616e661b645c63626c136a505b56721570445d4a780d7638553e7e0f7c2c5732840e82204f268a0a8814511a01060c0749000900958f020803884b9200820605477c14070c7645701a8d126a41642089185e3f5826871e523b4c2c832446394032812a3a3534387d302e33283e7b36222f1c44773c162d104a75420a290450714891278b566f4e85237f5c6b5479217362695a6d1d67686560611b5b6e636655174f745f6c4915437a5d723d1137805978310f2b86577e250d1f8c5384190b1393518a8e0e8f904d9409009501910594934902870c8d8c448e7b810b0a43756f8b11103e69638617163d5d57851d1c38514b80232237453f7f29283239337a2f2e312d277935342c211b743b3a2b150f7341402609036e474625908a6d4d4c20847e6853521f78726759581a6c66625f5e19605a61656414544e5c6b6a1348425b71700e3c365677760d302a557d7c06241e5083820718124f89889295084a048f00 patch3
      [(1, 148), (2, 147), (3, 1), (147, 3), (148, 149), (149, 2)] (by decide +kernel)
def patch4 : ℕ := 0x8b45014028d0400003920043c014030f00d0040000000104432131d014034730049300000e3c42020403c64c048044028000004500000b0024064c028b0001c00110000001001801c000049100f0000004c000030b39000000000f0000000003000000113800011000d300000001200001100008d01300040000020000c00030000b3800000000003c00000004c000000000000000000000000000000310000000018000000000000000004f00a44000000000008600501000001245300000000b14040000708e4d21800000000000031c04410000cc14008000d0000110000004800001000000002c00004800074c04454800c04c000040000018100f00044a0021c0000380000012003000180
theorem small_v4 (s : ℕ) (h0 : 2 ≤ s) (h1 : s ≤ 12) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+4))) ≤ completeGenus (12*s+3+4) := by
  interval_cases s
  · exact genus_of_sym 5 31 27 9 21 0x10147a21074c17382272f9ec616296501e5483afa446d56f3a0f1858d0faf4a8b05b894bb326a9e536a01b8f2c0f07592d36da9edc7a123bad44c4e0c90bdd744c0 patch4
      [] (by decide +kernel)
  · exact genus_of_sym 6 43 39 9 33 0x10050e61040e09059641099557e70c130d5d100748f4058cb60a5a066679470e6da21d8a14e8a40a860a4983a5525615c2d14148cc28f11a79294e7e07586468476d33480275e8880a819a51609d38478a86ce54f8cb28d24371140891e69758461f64c482aa951d180 patch4
      [] (by decide +kernel)
  · exact genus_of_sym 6 55 51 9 45 0x10050f21040ecc05c70109c5baf30c13138dd007495411bd760d58594b78f72c9f290a8a07e6a94a0e85a229bad674d40d860b0c83d5b2621682d7714bcc59541aa92291120a58c4fae69de94e7ec8e4646b47853348033774b80d81cb116ccd9b47bb49d485bbcb29354fa1140e24399758dc2a95d70891e82388462b7cc482db56a9180 patch4
      [] (by decide +kernel)
  · exact genus_of_sym 7 67 63 9 57 0x100141be08101b87815ebc0825ea16efc18118657a9001c91b2075da3304cb11625cf15381598b483513856f950f50b16b260297204a99b14683939a10d5d393f02080841813c7c0e0a112b82b41675414763111b3869b122c5c8206a60515089999e7a45bac5e9188f56c96aa4a38fb852c0c86721d3931a2003f4701d008405f3d0ae1f9f721dd4066696a7762c519426da112050a8f645cb13120d89d3839e36588d10d60a95a9502121e4cbd70430dd28c240a14140d4300 patch4
      [] (by decide +kernel)
  · exact genus_of_sym 7 79 75 9 69 0x100141ca08101c490164c808264a7872c181187ddb5001c92120a63af3064b1d7a8cf1b3845f97484d1056e2d5155111cca603573862f9b0f68b19b27829d20569a114803969a11063454b326809c18148940e6a712e82c0168da148e31721506a1124474e208260b1b2099f9e145c22c769249586c9caa7a45bb86ac188f56f99b64a38fc45ef0c868a1d6931a2004b53323009c065490b125a58a1e34c7e81cb38e2c51f5a9e011206909b7c5cb192a3de9d3850483708d1139109ba95039e3664bd70d60a98b5682121e58edd04310d58c240a74d4d04300 patch4
      [] (by decide +kernel)
  · exact genus_of_sym 7 91 87 9 81 0x100141d608101d0a816ad40826aad9f5c18118963c1001c92720d69bb307cb2992bcf2138765a34865111865d51b501628b604d7507b59b156911fca7835d386efa10f80b1cb2902a320629a714983999a11369515762c80b418154ac0ecad13182cc16a6014a631d27686a7125c8d4209a61121389a59e2c7482c8e9051b08ca2aaaa5e7b882c249586f9fb67a45bc476f188f5729cc24a38fd06b20c86a21d9931a200575f62900b406b550b42baba21e958969a2bfa62c52572ce61120816a7945cb1f426e49d3868a8f888d119120e1a95052a4e7cbd7139109eb56839e3670edd0d60a9bc1802121e651e304313d88c240ad595934300 patch4
      [] (by decide +kernel)
  · exact genus_of_sym 7 103 99 9 93 0x100141e208101dcc0170e008270b3b78c18118ae9cd001c92d2106fc73094b35aaecf2738a6baf487d11d9e8d52150468976065705922db1b69725e2784dd50875a11581122ca90363387afa70f98b1fb2a82a9206e9ad14b039c9a1166f5d6393280cc18160c40f2b313482d816be614be3232d806ad1274a5a20b261727509ab9e448ce2ca690b2120ca8aa14742389ac309bb6fa5b6aa5e7c48ef2495872a2c27a45bd0832188f5759fce4a38fdc7750c86ba1dc931a200636b92f00cc071610b731b1ba1ef64aeb28cbbe2c52b8afec112099cb3ac5cb255a9ea9d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18039e367d1e30d60a9ecd982121e714e904316db8c240b3656564300 patch4
      [] (by decide +kernel)
  · exact genus_of_sym 7 115 111 9 105 0x100141ee08101e8d8176ec08276b9cfbc18118c6fd9001c93321375d330acb41c31cf2d38d71bb4895129b6bd5275076ea3607d711aa5db216816b8b7865d689fba11b81728e2904e350935a71599125caa83693886fad0fb0b22b2c02af207a9b314c839f9a11975696fc3880e41816cdc0f8b913782e416d6c14d632933986b3128cbe020ca61d2d689b19e5ca542cbe9112738caeaa2c8c838b2c052108fabb6da773c4a6f309bb72a8c2aa5e7d09b22495875a5ce7a45bdc8f5188f578a2da4a38fe88380c86d21df931a2006f77c3500e40776d0ba37b7d21f570c6caed7d62c531a32f21120b22bfc45cb2b72cf09d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9839e36894e90d60aa1d9b02121e7d7ef04319de8c240b9717194300 patch4
      [] (by decide +kernel)
  · exact genus_of_sym 7 127 123 9 117 0x100141fa08101f4f017cf80827cbfe7ec18118df5e5001c9392167bdf30c4b4ddb4cf3339077c748ad135ceed52d50a74af609571dc28db276847197787dd05b62e12181d2efa9066368abba71b9972be2a84e9509f5ad15b1128cac036f3892fb30fc8b25b2d82b520869b914e03a29a11c7b757bf3e80fc18178f40febf13a82f016ef214ee32f39b06b912a4d6620e262333809b79e74bda2cd69172d50cb4aa44a4e38cac0b2720fb1b6148c244bef3ca1e72aec2da773d0b32309bb75abceaa5e7dca752495878a8da7a45be89b8188f57ba5e64a38ff48fb0c86ea1e2931a2007b83f3b00fc07d790bd3dbdea1fb7cdee34e3ee2c537bb5f81120ca8cbdc5cb318aff69d38b1cb3d08d12b5a9f3a9509909bc4bd7252a3f0b56880483b8edd1ff1cadc1806b666ad1e319c16aacd9852a4ea14e913910a7d9b039e36957ef0d60aa4e5c82121e89af50431ce18c240bf7d7dc4300 patch4
      [] (by decide +kernel)
  · exact genus_of_sym 8 139 135 9 129 0x1000503860404038084058584040985457f8703010c3d77710007123f1065836b18371659795f1e391c4d7b532431224173472a332835753b302b2e296d2f362d341d6f233c253a11671742274005690b481f468061864e214c74637a541952685b6e5a1b585c5d6260135e50555666156444574a6c0d6a384f3e720f702c5132780a762049267e147c0e4b1a087d8281438889008a060284860389450976057c0b417014830c6a3f641a7e125e3b58207d1852394c267b1e4635402c77243a333432752a2e2f28387130222d1c3e6f36162910446b3c0a27044a694285237f50654879217356634e6d1d675c5f54611b5b625d5a55174f6859604915436e57663d113774536c310f2b7a5172250e1f804d78190681074b130d080087478882008a01868505808743810782887b3e756f830b0a3d69637c1110385d577a171637514b791d1c32453f7423223139337329282c2d276e2f2e2b211b6d353426150f683b3a25090367414020847e6247461f7872614d4c1a6c665c535219605a5b595814544e565f5e1348425565640e3c36506b6a0d302a4f717008241e4a777604187f490c12028a89447d0600 patch4
      [] (by decide +kernel)
  · exact genus_of_sym 8 151 147 9 141 0x1000503920404038c900591900409914b8b9303010c43837d0007124510718f77183d1665856b1e3f1c59875f2437224d7f532a392841814730312e35793b363334297b2f3c2b3a1d7323422d40117517482546056d0b4e274c8c6f92541f528067865a215874697a60195e68616e661b645c63626c136a505b56721570445d4a780d7638553e7e0f7c2c5732840a82204f268a14880e511a08898e8d49949500960602909203954b098205880b477c148f0c7645701a8a126a41642089185e3f5826871e523b4c2c832446394032812a3a3534387d302e33283e7b36222f1c44773c162d104a75420a290450714891278b566f4e85237f5c6b5479217362695a6d1d67686560611b5b6e636655174f745f6c4915437a5d723d1137805978310f2b86577e250e1f8c538419068d0751130d0800934d948e0096019291058c93498d078e948744817b8f0b0a43756f8811103e69638617163d5d57851d1c38514b80232237453f7f29283239337a2f2e312d277935342c211b743b3a2b150f7341402609036e474625908a6d4d4c20847e6853521f78726759581a6c66625f5e19605a61656414544e5c6b6a1348425b71700e3c365677760d302a557d7c08241e50838204188b4f0c120296954a890600 patch4
      [] (by decide +kernel)
def patch5 : ℕ := 0xb04e4523003500000000004c00001004500403d20140000000003000033cd0133900004410000000000000144123004c05000000000000000000002d13d400048000000000000000001300e50048004000000000000000000b44040001300050000000000004000f3004c00000002c000000000000000038401200001400d0000000000000004c000050100c0000000000000000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000004c000000000000e0000040000000000000000000000000000000000000000000000000000000004902c000e4c000f000000000000000
theorem small_v5 (s : ℕ) (h0 : 2 ≤ s) (h1 : s ≤ 12) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+5))) ≤ completeGenus (12*s+3+5) := by
  interval_cases s
  · exact genus_of_sym 5 32 27 9 21 0x47421b432e71a5005648f240be7c3558a596c795e088eb14701bee83fb16872371e95140b71298666753d9b787bb1fec08cdb4517bad8eeff7a123a2d44c720191d9371aa0 patch5
      [(0, 30), (2, 3), (3, 25), (25, 0), (30, 2)] (by decide +kernel)
  · exact genus_of_sym 6 44 39 9 33 0x10e01069831659262800a22439440557e81a130d5d188748f40574b60a5a06667a37086da9143804eaa40ae70a60de1a854958500b45052430a3c46a24a539f81d6194e11db36372aa57ae70089629850aaa537678eb6ce54f80b28d24371140891e69758462864148731f506840 patch5
      [(0, 42), (2, 3), (3, 37), (37, 0), (42, 2)] (by decide +kernel)
  · exact genus_of_sym 6 56 51 9 45 0x10ec106c83171c322800ae243c4405baf41ad3138ddb87495411a5760d58594b78f72c9f290a8a07e6aafa0885ac14380676d40df30b20ea1b46c988500b5dc5303165506ae48a4448296313eb9a77a539fb239194ed1e136fa36d5ddf3008c6ec850b6d59a73bf79d485bb0b29354fa1140e24399758dc2a95d70891e8238846347c148732b686b40 patch5
      [(0, 54), (2, 3), (3, 49), (49, 0), (54, 2)] (by decide +kernel)
  · exact genus_of_sym 7 68 63 9 57 0x41b80819f030af5e3e140013a120de840285bc00ce46195ea5d07246c81d6a8cc132c458973c54e05662d20d44e15be543d42c5ac980a5c812a66ceda084e69e141c00fc282021bf04f81b60d010895c1400b3aa0a3c1888d9c34e89162e410353028a844cccf3d22dd62f48c47ab64b55251c7dc2960649b90e9c6bb690a0a386fc0087ae9f05050a09f6afddc366696a7702c519426da112050a8f645cb13120d89d3839e36588d10d60a95a9502121e4cbd7043101281241c6374019c80 patch5
      [(0, 66), (2, 3), (3, 61), (61, 0), (66, 2)] (by decide +kernel)
  · exact genus_of_sym 7 80 75 9 69 0x41c4081a5030b2644a1400146120e484029e1cc0d1461f76d6307248482982bcc192c75ea33c6ce117e5d2134415b8b5455444732980d5ce18be6c3da2c66c9e0a74815a6851e0085a6a4141c012ce9a027cb05281c20d31389741400b46d0a4818b90a835189223a710413058d904cfcf0a2e1163b4924ac364e553d22ddc3560c47ab7ccdb251c7e22f78649c50eb46c7813a6a99f2c008931a505053a6a5832e3cf7e81cb3882c51f5a9e011206909b7c5cb192a3de9d3850483708d1139109ba95039e3664bd70d60a98b5682121e58edd043131581241c6434c1a280 patch5
      [(0, 78), (2, 3), (3, 73), (73, 0), (78, 2)] (by decide +kernel)
  · exact genus_of_sym 7 92 87 9 81 0x41d0081ab030b56a561400152120ea8402b67d80d446258f06907249c8359aecc1f2ca64af3c84e1d968d2194446197546d4058a2d8135d41ed66c55a447f29e0d74e1bbe843e02c72ca40a8c818a69d4e608666aa141c015dab202dd705581ce0d616898c1400b5300a5418e93b4354892e46a104d308909c4d2cf163a416474828d8465155552f3dc416124ac37cfdb3d22de23b78c47ab94e61251c7e83590649d10ecc6d3996acafb75c008ab4ab05056acab9b5e9db969a2bfa02c52572ce61120816a7945cb1f426e49d3868a8f888d119120e1a95052a4e7cbd7139109eb56839e3670edd0d60a9bc1802121e651e3043161881241c64f581a880 patch5
      [(0, 90), (2, 3), (3, 85), (85, 0), (90, 2)] (by decide +kernel)
  · exact genus_of_sym 7 104 99 9 93 0x41dc081b1030b87062140015e120f08402cede40d7462ba736f0724b4841b31cc252cd6abb3c9ce29aebd21f44767a35485411a25d8195c1648b6c6da5c9789e1375421d684560448b2a40d8ce1ebe9c3e62c7ecaa0aa481ba6b57ec08726b0141c018e6ca033e305881da0d91989a41400b5f30a6019196c0357893a52d105930b93a84d5cf2246716534859090654550a3a11c4d6184ddb7d2db552f3e2477924ac3951613d22de84190c47abacfe7251c7ee3ba8649dd0ee46dfb19b2b5cf8c008c37b105059b2b1b38efe7aeb28cbb82c52b8afec112099cb3ac5cb255a9ea9d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18039e367d1e30d60a9ecd982121e714e9043191b81241c65b641ae80 patch5
      [(0, 102), (2, 3), (3, 97), (97, 0), (102, 2)] (by decide +kernel)
  · exact genus_of_sym 7 116 111 9 105 0x41e8081b7030bb766e140016a120f68402e73f00da4631bf6750724cc84dcb4cc2b2d070c73cb4e35c6ed22544a6daf549d41dba8d81f5c46a976c85a05ae2de1975a27ee846e05ca38a4138d424d69c56644972aa0da4e21beb43ec2c8acb00abc81ea6cdaf2087e6b6141c01bf2e2039ef05b81e60dc1c89bc1400b6b60a6c19499cc35a89465f0106530e96b44d8cf2e52a165f488939c65755164641c5960290847d5db6d3b9e2537984ddb95461552f3e84d9124ac3ad2e73d22dee47a8c47abc516d251c7f441c0649e90efc6ebc9cb8bbe7bc008dbab70505cb8b7cbbf5f3c6caed7d02c531a32f21120b22bfc45cb2b72cf09d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9839e36894e90d60aa1d9b02121e7d7ef0431c1e81241c667701b480 patch5
      [(0, 114), (2, 3), (3, 109), (109, 0), (114, 2)] (by decide +kernel)
  · exact genus_of_sym 7 128 123 9 117 0x41f4081bd030be7c7a1400176120fc8402ff9fc0dd4637d797b0724e4859e37cc312d376d33ccce41df1d22b44d73bb54b5429d2bd8255c770a36c9da11c65de1f7416d8b8486074bbea4198da2aee9c6e65caf8aa13a5427d6b456c44a32b00dbce24becc3f22c96cb60ad4821a6e5df8088a6bc141c01efefa03ffb05e81f20df1f89d41400b7790a781979cd835d89526b3107131199c04dbcf3a5ed166b48b96a865a55225271c6560593907d8db0a461225f79e50f3957616d3b9e8599184ddbad5e7552f3ee53a924ac3c546d3d22df44dc0c47abdd2f3251c7fa47d8649f50f146f7e1fbec1ffec008f3dbd0505fbebde3efbffdee34e3e82c537bb5f81120ca8cbdc5cb318aff69d38b1cb3d08d12b5a9f3a9509909bc4bd7252a3f0b56880483b8edd1ff1cadc1806b666ad1e319c16aacd9852a4ea14e913910a7d9b039e36957ef0d60aa4e5c82121e89af50431f2181241c6737c1ba80 patch5
      [(0, 126), (2, 3), (3, 121), (121, 0), (126, 2)] (by decide +kernel)
  · exact genus_of_sym 8 140 135 9 129 0x1038004068603058584860a0002820903850401457f8806810c3d77718207123f10657d6b18371659795f1e391c4d7b532431224173472a332835753b302b2e296d2f362d341d6f233c253a11671742274005690b481f468061864e214c74637a541952685b6e5a1b585c5d6260135e50555666156444574a6c0d6a384f3e720f702c5132780a762049267e837c084b1a84140e00438a89008b870286037e068845097605000b417014840c6a3f641a82125e3b58207d1852394c267b1e4635402c77243a333432752a2e2f28387130222d1c3e6f36162910446b3c0a27044a694285237f50654879217356634e6d1d675c5f54611b5b625d5a55174f6859604915436e57663d113774536c310f2b7a5172250e1f804d78191381074b0d837c8a89478b87000885828605028a89437d87838b7b3e756f800b0a3d69637c1110385d577a171637514b791d1c32453f7423223139337329282c2d276e2f2e2b211b6d353426150f683b3a25090367414020847e6247461f7872614d4c1a6c665c535219605a5b595814544e565f5e1348425565640e3c36506b6a0d302a4f717008241e4a7776041888490112070c7f44068100 patch5
      [(0, 138), (2, 3), (3, 133), (133, 0), (138, 2)] (by decide +kernel)
  · exact genus_of_sym 8 152 147 9 141 0x1038c04069203059190920a00028e09039104014b8b94068d0c43837d8e07124510718977183d1665856b1e3f1c59875f2437224d7f532a392841814730312e35793b363334297b2f3c2b3a1d7323422d40117517482546056d0b4e274c8c6f92541f528067865a215874697a60195e68616e661b645c63626c136a505b56721570445d4a780d7638553e7e0f7c2c5732840a82204f268a8f8808511a90140e004996950097930292038a06944b098205000b477c14900c7645701a8e126a41642089185e3f5826871e523b4c2c832446394032812a3a3534387d302e33283e7b36222f1c44773c162d104a75420a290450714891278b566f4e85237f5c6b5479217362695a6d1d67686560611b5b6e636655174f745f6c4915437a5d723d1137805978310f2b86577e250e1f8c538419138d07510d8f8896954d97930008918e92050296954989938f978744817b8c0b0a43756f8811103e69638617163d5d57851d1c38514b80232237453f7f29283239337a2f2e312d277935342c211b743b3a2b150f7341402609036e474625908a6d4d4c20847e6853521f78726759581a6c66625f5e19605a61656414544e5c6b6a1348425b71700e3c365677760d302a557d7c08241e5083820418944f0112070c8b4a068d00 patch5
      [(0, 150), (2, 3), (3, 145), (145, 0), (150, 2)] (by decide +kernel)
def patch6 : ℕ := 0x4cd51204044000000000000000040048054f4ce0000000000004400004070144400d04800150000000000000000004554000cd50f0000000000000004c100e1d45404c040000000000000001200008345338001448000000000000000054048008000000e0000000000000000000100005513400c00000004800001c00130004000003c000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003800140000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001244050034000000000e0000000020000000155000000000000000000404900000800000000000000000000000c0
theorem small_v6 (s : ℕ) (h0 : 2 ≤ s) (h1 : s ≤ 12) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+6))) ≤ completeGenus (12*s+3+6) := by
  interval_cases s
  · exact genus_of_sym 6 33 27 9 21 0x1600219a4c10c50021192540c504011804964f7032e044e28521748641455a1d631f3536c079d2090981407cf1c348628b11468c65654d41c3935db45e7408015d909369550d20f31c7c658324b28760441148579d3a06c0 patch6
      [(1, 31), (6, 25), (25, 29), (26, 1), (29, 26), (31, 6)] (by decide +kernel)
  · exact genus_of_sym 6 45 39 9 33 0x220021a67c10c50021252600c5040124049955a035ec74d29122348f40584b60e5a06667867146da1e232b4df9c0aa92090a4140ad51c378659141498c28f11a71294b7e075866284d6e83938e75eaa40b018e509f9a181321b328ace88f54b28d24371140691e69758760465d485aa952c9c0 patch6
      [(1, 43), (6, 37), (37, 41), (38, 1), (41, 38), (43, 6)] (by decide +kernel)
  · exact genus_of_sym 6 57 51 9 45 0x2e0021b2ac10c500213126c0c5040130049c5bd038f8a5329d22f495411b5760d58594b78f72c9f290e8a07e6a86a1485a1ee33766bcc0db52090b0140ddb1c3a86897714c8c59541aa12291120a58c4fae69de94b7ec8e466eb4d874393bf3776d40e01bf10abcadb19227334dd4b9b84b29354fa1140e24399758dc2a95d70691e8238876047e9485db56b8cc0 patch6
      [(1, 55), (6, 49), (49, 53), (50, 1), (53, 50), (55, 6)] (by decide +kernel)
  · exact genus_of_sym 7 69 63 9 57 0x3a000833e6e04185000823d12e0185020023c0225ea1800d7c46a6452910ec91b2075ca3304cb11625cf15381598b483513856f950f50b16b260397204a99b06685139a0ee86433eddf80850440904f028086843836c1971d5051f0c446ce1a6848b172081a9814542266679e916eb17a4623d5b25aa928b3ee14b032e9c8d4f0071376fd1c2820220176f41377ce5c1f10cc6408669d275a2c519426da112050a8f645cb13120d89d3839e36588d10d60a95a9501921e4cbd70730112b524161414111f80 patch6
      [(1, 67), (6, 61), (61, 65), (62, 1), (65, 62), (67, 6)] (by decide +kernel)
  · exact genus_of_sym 7 81 75 9 69 0x46000834a860418500082491310185020024802264a7980ddd0827c535111c92120a62af3064b1d7a8cf1b3845f97484d1056e2d5155111cca603573862f9b0f68b19b27839d20569a106805169a0f1864f4b0e5809d3440905202809e9c3838419d23685250c5c8541a804911d38820982c6c8267e7851708b1da492561b272a9e916ee1ab0623d5be66d928b3f117bc331a28d5b307138f2d4ce9a028018f24143951622510fc64c9e82333722c51f5a9e011206909b7c5cb192a3de9d3850483708d1139109ba95039e3664bd70d60a98b5681921e58edd0730115c1241674d4d42580 patch6
      [(1, 79), (6, 73), (73, 77), (74, 1), (77, 74), (79, 6)] (by decide +kernel)
  · exact genus_of_sym 7 93 87 9 81 0x5200083569e041850008255134018502002540226aadb00e3dc9a94541114c92720d68bb307cb2992bcf2138765a34865111865d51b501628b604d7507b59b156911fca7835d386efa10f80b1cb2903a320629a706985199a0f4865b573eb80b5644090550280b6b43839c1a3298052b0c749da1a984972350826984484e269678b1d20b23a4146c2328aaaa979ee20b092561be7ed9e916f11dbc623d5ca730928b3f41ac8334a88d6760713a75d7dab202e01a75414fad4682b112c658b69a93f8a2c52572ce61120816a7945cb1f426e49d3868a8f888d119120e1a95052a4e7cbd7139109eb56839e3670edd0d60a9bc1801921e651e30730118cd2416d595972b80 patch6
      [(1, 91), (6, 85), (85, 89), (86, 1), (89, 86), (91, 6)] (by decide +kernel)
  · exact genus_of_sym 7 105 99 9 93 0x5e0008362b60418500082611370185020026002270b3c80e9e8b2ac54d117c92d2106ec73094b35aaecf2738a6baf487d11d9e8d52150468976065705922db1b69725e2784dd50875a11581122ca90363387afa70f98b1fb2a83a9206e9ad06b051c9a0f78667636f180cd944090580280cecc383b41a92f985310c8cb601ab049d296882c985c9d426ae7912338b29a42c84832a2a851d08e26b0c26edbe96daa979f123bc92561ca8b09e916f420c8623d5d67f3928b3f71dd4337ae8d7390713bf8dae6ca03401bf8415bc576e31115c664ceb2f4ba22c52b8afec112099cb3ac5cb255a9ea9d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18039e367d1e30d60a9ecd981921e714e9073011bd9241736565a3180 patch6
      [(1, 103), (6, 97), (97, 101), (98, 1), (101, 98), (103, 6)] (by decide +kernel)
  · exact genus_of_sym 7 117 111 9 105 0x6a000836ece04185000826d13a0185020026c02276b9e00eff4cac455911ac93321374d330acb41c31cf2d38d71bb4895129b6bd5275076ea3607d711aa5db216816b8b7865d689fba11b81728e2904e350935a71599125caa83693886fad0fb0b22b2c03af207a9b306c851f9a0fa86736f9f780e5c440905b0280e6e4383cc1af35b05370ca4ce61ac84a32f808329874b5a26c67972950b2fa4449ce32baa8b2320e2cb0148423eaedb69dcf129bcc26edcaa30aa979f426c892561d69739e916f723d4623d5e28b6928b3fa20e033ab48d7fc0713d7bddf2e203a01d7b4167dda7437118c670e6cb557ba2c531a32f21120b22bfc45cb2b72cf09d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9839e36894e90d60aa1d9b01921e7d7ef073011ee5241797171d3780 patch6
      [(1, 115), (6, 109), (109, 113), (110, 1), (113, 110), (115, 6)] (by decide +kernel)
  · exact genus_of_sym 8 129 123 9 117 0x760002067a730103050002047909740305010004780109793f7c036b8071370a65087712391059755f1831164d6d531e331c416f47242b2235673b2a2d2829692f30252e1d61233627341163173c1f3a055b0b422140745d7a48194668556e4e1b4c5c5762541352504f565a155844514a600d5e38493e660f642c4b326c0e6a20432672067014451a07760c7f3d737b007e7d0809027805007f3f070372066a3b64147a0c5e39581a701252354c207118463340266f1e3a2f342c6b242e2d2832692a22291c3865301627103e63360a2304445f3c7921734a5d426d1d67505948611b5b56574e55174f5c535449154362515a3d1137684d60310f2b6e4b66250b1f74476c1976750d457c0e13777b417e7d008001777902737a75743d086f0c7c7f387663690b0a375d5770111032514b6e171631453f6d1d1c2c39336823222b2d2767292826211b622f2e25150f6135342009035c3b3a1f78725b41401a6c6656474619605a554d4c14544e5053521348424f59580e3c364a5f5e0d302a49656406241e446b6a071804437112057e7d3e807b00 patch6
      [(1, 127), (6, 121), (121, 125), (122, 1), (125, 122), (127, 6)] (by decide +kernel)
  · exact genus_of_sym 8 141 135 9 129 0x82000206867f010305000204850980030501000484010985458803778c7d3d0a710883123f1065816b18371659795f1e391c4d7b532431224173472a332835753b302b2e296d2f362d341d6f233c253a11671742274005690b481f468061864e214c74637a541952685b6e5a1b585c5d6260135e50555666156444574a6c0d6a384f3e720f702c5132780e762049267e067c144b1a07820c8b437f87008a890809028405008b4507037e0676417014860c6a3f641a7c125e3b58207d1852394c267b1e4635402c77243a333432752a2e2f28387130222d1c3e6f36162910446b3c0a27044a694285237f50654879217356634e6d1d675c5f54611b5b625d5a55174f6859604915436e57663d113774536c310f2b7a5172250b1f804d781982810d4b880e138387478a89008c018385027f86818043087b0c888b3e826f750b0a3d69637c1110385d577a171637514b791d1c32453f7423223139337329282c2d276e2f2e2b211b6d353426150f683b3a25090367414020847e6247461f7872614d4c1a6c665c535219605a5b595814544e565f5e1348425565640e3c36506b6a0d302a4f717006241e4a7776071804497d12058a89448c8700 patch6
      [(1, 139), (6, 133), (133, 137), (134, 1), (137, 134), (139, 6)] (by decide +kernel)
  · exact genus_of_sym 8 153 147 9 141 0x8e000206928b01030500020491098c0305010004900109914b9403839889430a7d088f124510718d77183d1665856b1e3f1c59875f2437224d7f532a392841814730312e35793b363334297b2f3c2b3a1d7323422d40117517482546056d0b4e274c8c6f92541f528067865a215874697a60195e68616e661b645c63626c136a505b56721570445d4a780d7638553e7e0f7c2c5732840e82204f268a068814511a078e0c97498b93009695080902900500974b07038a0682477c14920c7645701a88126a41642089185e3f5826871e523b4c2c832446394032812a3a3534387d302e33283e7b36222f1c44773c162d104a75420a290450714891278b566f4e85237f5c6b5479217362695a6d1d67686560611b5b6e636655174f745f6c4915437a5d723d1137805978310f2b86577e250b1f8c5384198e8d0d51940e138f934d96950098018f91028b928d8c4908870c9497448e7b810b0a43756f8811103e69638617163d5d57851d1c38514b80232237453f7f29283239337a2f2e312d277935342c211b743b3a2b150f7341402609036e474625908a6d4d4c20847e6853521f78726759581a6c66625f5e19605a61656414544e5c6b6a1348425b71700e3c365677760d302a557d7c06241e5083820718044f89120596954a989300 patch6
      [(1, 151), (6, 145), (145, 149), (146, 1), (149, 146), (151, 6)] (by decide +kernel)
def patch7 : ℕ := 0xf4544d05400000000004800002040004001111d44d60000000000090000024804d10102561800000000000120005400004905800d55000000000000000000004402021d60034400000000140150001934005135424005800000000000000003d21004564d50920000000000000005000000005400000040000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074800000000000000000800000000002400005800000000000000000000c00000120005000000000000150000800000c00004001000000000000000000000001c00000000000000000000000000000000000d40000160110000000000004800083c0000012440000000000000102000580540003000553484000000011006000007000000000000000000000000000000000000
theorem small_v7 (s : ℕ) (h0 : 2 ≤ s) (h1 : s ≤ 12) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+7))) ≤ completeGenus (12*s+3+7) := by
  interval_cases s
  · exact genus_of_sym 6 34 27 9 21 0x761718859630254210119a0da6592511960010c430f6c965f78a2c560749741545a3948603487007535c621808315c3e129500b3845123194df2566e041d69135e00711740859a4dd70d86024f08c6c318b28561945204751e39f540 patch7
      [(1, 28), (3, 33), (7, 8), (8, 1), (28, 3), (33, 7)] (by decide +kernel)
  · exact genus_of_sym 6 46 39 9 33 0x79231888a23028421011a60e696525d1a20010c43159c996ba8d5d190748f40574b60a5a06667a37216da394b6c4c8a00a5f8c622408316856d5a100b45051e30a3c46a24a539f81d6194eb25b9ec72999736a0071237088a67e9a13b6c55b08e9cf18b28d24375140c91e69758562565204782a52b840 patch7
      [(1, 40), (3, 45), (7, 8), (8, 1), (40, 3), (45, 7)] (by decide +kernel)
  · exact genus_of_sym 6 58 51 9 45 0x7c2f188bae302b421011b20f2c712691ae0010c431bcc9c77d938ddc07495411a5760d58594b78f72c9f290a8a07e6aafa2d85a394e78648d00d6bbc62300831746f98ad00b5dc52a3165506ae48a4448296313eb9a77a539fb239194f7261cf8a35c9d37600712fa08bb2af5d19e78867094cdb18b29354fa5140e24399758dc2a95d70c91e8238856317d2047b366b7b40 patch7
      [(1, 52), (3, 57), (7, 8), (8, 1), (52, 3), (57, 7)] (by decide +kernel)
  · exact genus_of_sym 7 70 63 9 57 0x1de3b0c21d3a1809c82080433e06f9ebd12d433a00041841885f897b0e1195ea5e07246c81d6a8cc132c458973c54e05662d20d44e15be543d42c5ac980a5c812a66ceda394e687148b10f8880020b7761843c040c2c04315739002cea828d86223670d3a2458b9040d4c0a2a113333cf48b758bd2311ead92d549471f70a5819270c4a77f11a417c8c6c2001c23b6821d3e6f0601f8b116b30469fa70c2c519426da912050a8f645cb13120d89d3839e36588d10d60a95a9503121e4cbd70530f5292021dc42410dc80 patch7
      [(1, 64), (3, 69), (7, 8), (8, 1), (64, 3), (69, 7)] (by decide +kernel)
  · exact genus_of_sym 7 82 75 9 69 0x1e4470c22346180a282080434a072a4c913043460004184189e589933e71f76d6407248482982bcc192c75ea33c6ce117e5d2134415b8b5455444732980d5ce18be6c3da2c66c9e0a74815a6851e0455a68714a34128898026c38e18448040c2cc4f45d45002d1b4290862e42a0d462488e9c4104c16364133f3c28b8458ed2492b0d93954f48b770d58311eadf336c9471f88bde19273c4ad974204d94a46ce001c247802234a8736625a341cbf04825b30c2c51f5a9e091206909b7c5cb192a3de9d3850483708d1139109ba95039e3664bd70d60a98b5683121e58edd053125592021e24e4d3e280 patch7
      [(1, 76), (3, 81), (7, 8), (8, 1), (76, 3), (81, 7)] (by decide +kernel)
  · exact genus_of_sym 7 94 87 9 81 0x1ea530c22952180a8820804356075aad51334352000418418b6b89ab6ed258f06a07249c8359aecc1f2ca64af3c84e1d968d2194446197546d4058a2d8135d41ed66c55a447f29e0d74e1bbe843e02c72ca40a8c818a69d4e6516668714bb71588b002ccfa618454040c2d85b76351002d4c0293863a4ed0d5224b91a84134c22427134b3c58e90591d20a36119455554bcf71058492b0df3f6cf48b788ede311eae539849471fa0d6419276c4b3af72659acbc6da001c25398229569f66c2bbb722cb049abbf0c2c52572ce69120816a7945cb1f426e49d3868a8f888d119120e1a95052a4e7cbd7139109eb56839e3670edd0d60a9bc1803121e651e3053155892021e85a596e880 patch7
      [(1, 88), (3, 93), (7, 8), (8, 1), (88, 3), (93, 7)] (by decide +kernel)
  · exact genus_of_sym 7 106 99 9 93 0x1f05f0c22f5e180ae820804362078b0e1136435e000418418cf189c39f32ba73700724b4841b31cc252cd6abb3c9ce29aebd21f44767a35485411a25d8195c1648b6c6da5c9789e1375421d684560448b2a40d8ce1ebe9c3e62c7ecaa0aa481ba6b57ec5d7268714d3a1888c8032dbbe18460040c2e467a695d002d7cc29686465b00d5e24e94b44164c2e4ea13573c8919c594d21642419515428e847135861376df4b6d54bcf891de492b0e54584f48b7a1064311eaeb3f9c9471fb8eea19279c4b9c7a2c65c4d46e6001c25fb022f62b797231d3a28d704b31cb0c2c52b8afec912099cb3ac5cb255a9ea9d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18039e367d1e30d60a9ecd983121e714e9053185b92021ee66659ee80 patch7
      [(1, 100), (3, 105), (7, 8), (8, 1), (100, 3), (105, 7)] (by decide +kernel)
  · exact genus_of_sym 7 118 111 9 105 0x1f66b0c2356a180b482080436e07bb6ed139436a000418418e7789dbcf931bf6760724cc84dcb4cc2b2d070c73cb4e35c6ed22544a6daf549d41dba8d81f5c46a976c85a05ae2de1975a27ee846e05ca38a4138d424d69c56644972aa0da4e21beb43ec2c8acb00abc81ea6cdaf2697e68714ebd1b88e0038e7d61846c040c2f073d6f69002dad829986526730d6a25197c04194c3a5ad13633cb94a8597d2224e7195d5459190716580a4211f576db4ee7894de61376e5518554bcfa1364492b0eb4b9cf48b7b91ea311eaf145b49471fd10701927cc4bfdfd3271dcec6f2001c26bc82356ecfc7837ebd2ee304cb7d70c2c531a32f29120b22bfc45cb2b72cf09d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9839e36894e90d60aa1d9b03121e7d7ef0531b5e92021f47271cf480 patch7
      [(1, 112), (3, 117), (7, 8), (8, 1), (112, 3), (117, 7)] (by decide +kernel)
  · exact genus_of_sym 8 130 123 9 117 0x77877060876760c0275020401067a037a797909710676000103040c3f7b09797f7e376b65780712391059715f1831164d6d531e331c416f47242b2235673b2a2d2829692f30252e1d61233627341163173c1f3a055b0b422140745d7a48194668556e4e1b4c5c5762541352504f565a155844514a600d5e38493e660f642c4b326c0a6a20432672777075451a0e1481803d087c007d73770608780203057c3f816a75000b3b6414720c5e39581a761252354c207118463340266f1e3a2f342c6b242e2d2832692a22291c3865301627103e63360a2304445f3c7921734a5d426d1d67505948611b5b56574e55174f5c535449154362515a3d1137684d60310f2b6e4b66250e1f74476c19137f09457b80707d7a410d7e000704777008767a737d7c3d8180696f02387b63060b0a375d5771111032514b6e171631453f6d1d1c2c39336823222b2d2767292826211b622f2e25150f6135342009035c3b3a1f78725b41401a6c6656474619605a554d4c14544e5053521348424f59580e3c364a5f5e0d302a4965640c241e446b6a05187943120107747e3e7f7500 patch7
      [(1, 124), (3, 129), (7, 8), (8, 1), (124, 3), (129, 7)] (by decide +kernel)
  · exact genus_of_sym 8 142 135 9 129 0x78483060882820c0281020401068603868585097d0682000103040c458709858b8a3d77718407123f10657d6b18371659795f1e391c4d7b532431224173472a332835753b302b2e296d2f362d341d6f233c253a11671742274005690b481f468061864e214c74637a541952685b6e5a1b585c5d6260135e50555666156444574a6c0d6a384f3e720f702c5132780a762049267e837c814b1a0e148d8c43088800897f8306088402030588458d7681000b4170147e0c6a3f641a82125e3b58207d1852394c267b1e4635402c77243a333432752a2e2f28387130222d1c3e6f36162910446b3c0a27044a694285237f50654879217356634e6d1d675c5f54611b5b625d5a55174f6859604915436e57663d113774536c310f2b7a5172250e1f804d7819138b094b878c7c8986470d8a000704837c0882867f8988438d8c757b023e876f060b0a3d69637d1110385d577a171637514b791d1c32453f7423223139337329282c2d276e2f2e2b211b6d353426150f683b3a25090367414020847e6247461f7872614d4c1a6c665c535219605a5b595814544e565f5e1348425565640e3c36506b6a0d302a4f71700c241e4a777605188549120107808a448b8100 patch7
      [(1, 136), (3, 141), (7, 8), (8, 1), (136, 3), (141, 7)] (by decide +kernel)
  · exact genus_of_sym 8 154 147 9 141 0x7908f06088e8e0c028d0204010692039291910989068e000103040c4b930991979643837d9007124510718977183d1665856b1e3f1c59875f2437224d7f532a392841814730312e35793b363334297b2f3c2b3a1d7323422d40117517482546056d0b4e274c8c6f92541f528067865a215874697a60195e68616e661b645c63626c136a505b56721570445d4a780d7638553e7e0f7c2c5732840a82204f268a8f888d511a0e14999849089400958b8f060890020305944b99828d000b477c148a0c7645701a8e126a41642089185e3f5826871e523b4c2c832446394032812a3a3534387d302e33283e7b36222f1c44773c162d104a75420a290450714891278b566f4e85237f5c6b5479217362695a6d1d67686560611b5b6e636655174f745f6c4915437a5d723d1137805978310f2b86577e250e1f8c5384191397095193988895924d0d960007048f88088e928b959449999881870244937b060b0a43756f8911103e69638617163d5d57851d1c38514b80232237453f7f29283239337a2f2e312d277935342c211b743b3a2b150f7341402609036e474625908a6d4d4c20847e6853521f78726759581a6c66625f5e19605a61656414544e5c6b6a1348425b71700e3c365677760d302a557d7c0c241e5083820518914f1201078c964a978d00 patch7
      [(1, 148), (3, 153), (7, 8), (8, 1), (148, 3), (153, 7)] (by decide +kernel)
def patch8 : ℕ := 0x4d65511813d40000000004800000103405403d05d35120000000000000004400000145c04d24500560000000000000000000003d15c054b4960000004c00000000100400164942c05574400000000000000004000002104d158054d0000005000000170000000131525905005410000000000000000003d70d44571164c03404800000060003cb0015445405c000214001000d0000000010000110000000000000000000000000000000000020000004003cb00000000000000000000000000000000000000000000000000000000000049400010000f00000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000001700000000000000001000600000000000000000000000000000000000000048000000000800000000000400000000000000000001601000000000000000000000f0000000000135000004000000080000000000000000005c00000010000000000000140000000000004405c00000000000000004110100c000f08500000000000000000b000
theorem small_v8 (s : ℕ) (h0 : 2 ≤ s) (h1 : s ≤ 12) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+8))) ≤ completeGenus (12*s+3+8) := by
  interval_cases s
  · exact genus_of_sym 6 35 27 9 21 0x68a6171032d65865cc15310350701a6580841d319924300f6e159f30a2c554149441e5da61170e35d80022249818825a5c588f6e13562c711428c64e4e05430807de45d40070215a59164111c18d7e04dd78824350b2956223d741232139b1c0 patch8
      [(3, 31), (26, 3), (27, 34), (31, 27), (34, 26)] (by decide +kernel)
  · exact genus_of_sym 6 47 39 9 33 0x98a9231032e28868cc15f1038070269640841df1a52430159ed8ab30d5d184148f4058cb60a5a066679472a6da91da0e4e9b0022e7a41882668c5b959ed3622d141458c28f11a8529477e075864e4ec6c3080aea5e9700a0216689d941128193aec7e9a8e54f80b28d2436d140891e6975a162e66371232d5271c0 patch8
      [(3, 43), (38, 3), (39, 46), (43, 39), (46, 38)] (by decide +kernel)
  · exact genus_of_sym 6 59 51 9 45 0xc8ac2f1032eeb86bcc16b103b07032c700841eb1b124301bcf9bb73138ddb41495411bd760d58594b78f72c9f290a8a07e6a94a3685ac29d0e675e0023aab0188272bc5e9bcf936e2d771488c59541ab52291120a58c4fae69de9477ec8e464e4f8843080df6775a00d02172ba9c41134199df8af5d9485bb0b29354f9d140e24399758dc2a95d70891e8238ad63a7efa123396b31c0 patch8
      [(3, 55), (50, 3), (51, 58), (55, 51), (58, 50)] (by decide +kernel)
  · exact genus_of_sym 7 71 63 9 57 0x7c29e3b080c5ba7419d8c0adc203701c03e7af01040edc33d120c0217f15d4318657a9720491b2075da3304cb11625cf15381598b483513856f950f50b16b260297204a99b14690939a78d600e3f062001119b3c0c204be76163217f146ba16754145c3111b3869c922c5c8206a60515089999e7a45bac5e9188f56c96aa4a1cfb852c0c8e271138304021c24705a0080082be74d5e81090031f8711bc184696a7702c519426d9912050a8f645cb13120d89d3839e36588d10d60a95a9502121e4cbd73931192bb684864540fc380 patch8
      [(3, 67), (62, 3), (63, 70), (67, 63), (70, 62)] (by decide +kernel)
  · exact genus_of_sym 7 83 75 9 69 0x942a447080c5c68c1a38c0b0c203881c04a93201040f0c349120c027974634f187ddb58a0492120a63af3064b1d7a8cf1b3845f97484d1056e2d5155111cca603573862f9b0f68b19b27829d20569a114813969a910660e4b36800114a1480c204ca8e1692797446c6168da147431721506a2924474e208260b1b2099f9e145c22c769249586c9caa7a45bb86ac188f56f99b64a1cfc45ef0c8e274168304027ce533600098082ca8d0648109303259f421cd9c81cb3882c51f5a9df91206909b7c5cb192a3de9d3850483708d1139109ba95039e3664bd70d60a98b5682121e58edd4531495c780486514d2c380 patch8
      [(3, 79), (74, 3), (75, 82), (79, 75), (82, 74)] (by decide +kernel)
  · exact genus_of_sym 7 95 87 9 81 0xac2aa53080c5d2a41a98c0b3c203a01c056ab501040f3c355120c02daf7695b18963c1a20492720d69bb307cb2992bcf2138765a34865111865d51b501628b604d7507b59b156911fca7835d386efa10f80b1cb2902a320629a714996999aa936c0e5766e00117a7540c204d6a616f2daf746d216a60148c31d27686a8925c8d4209a61121389a59e2c7482c8e9051b08ca2aaaa5e7b882c249586f9fb67a45bc476f188f5729cc24a1cfd06b20c8e27719830402dda5f66600b0082d6a536a81096032bb7727d9b49a2bfa02c52572ce59120816a7945cb1f426e49d3868a8f888d119120e1a95052a4e7cbd7139109eb56839e3670edd0d60a9bc1802121e651e35131798d3984865d595c380 patch8
      [(3, 91), (86, 3), (87, 94), (91, 87), (94, 86)] (by decide +kernel)
  · exact genus_of_sym 7 107 99 9 93 0xc42b05f080c5debc1af8c0b6c203b81c062c3801040f6c361120c033c7a6f6718ae9cdba0492d2106fc73094b35aaecf2738a6baf487d11d9e8d52150468976065705922db1b69725e2784dd50875a11581122ca90363387afa70f98b1fb2a82a9206e9ad14b199c9ac16720e639740011aad600c204e2be17533c7a46de16be614a43232d806ae9274a5a20b261727509ab9e448ce2ca690b2120ca8aa14742389ac309bb6fa5b6aa5e7c48ef2495872a2c27a45bd0832188f5759fce4a1cfdc7750c8e27a1c8304033e66b96c00c8082e2bd670810990331cfa2de5ccb28cbb82c52b8afeb912099cb3ac5cb255a9ea9d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18039e367d1e30d60a9ecd982121e714e95d31a9bdfb048669658c380 patch8
      [(3, 103), (98, 3), (99, 106), (103, 99), (106, 98)] (by decide +kernel)
  · exact genus_of_sym 7 119 111 9 105 0xdc2b66b080c5ead41b58c0b9c203d01c06edbb01040f9c36d120c039dfd757318c6fd9d20493321375d330acb41c31cf2d38d71bb4895129b6bd5275076ea3607d711aa5db216816b8b7865d689fba11b81728e2904e350935a71599125caa83693886fad0fb0b22b2c02af207a9b314c9c9f9ad99780e6fc7a0011db36c0c204eed617b39dfd46ea16d6c14bc32933986b4928cbe020ca61d2d689b19e5ca542cbe9112738caeaa2c8c838b2c052108fabb6da773c4a6f309bb72a8c2aa5e7d09b22495875a5ce7a45bdc8f5188f578a2da4a1cfe88380c8e27d1f8304039f277c7200e0082eed59768109c0337e7d33f1e4caed7d02c531a32f19120b22bfc45cb2b72cf09d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9839e36894e90d60aa1d9b02121e7d7ef6931d9eebc84867571bc380 patch8
      [(3, 115), (110, 3), (111, 118), (115, 111), (118, 110)] (by decide +kernel)
  · exact genus_of_sym 8 131 123 9 117 0x7a0a787704030b767606770c057304037407007a79780204077306790903003f7b81767f0c376b65750112391059775f1831164d6d531e331c416f47242b2235673b2a2d2829692f30252e1d61233627341163173c1f3a055b0b422140745d7a48194668556e4e1b4c5c5762541352504f565a155844514a600d5e38493e660f642c4b326c0a6a2043267214707e451a78717c0e3d7d8000088272780608097a7705823f7b810d760b3b64146a0c5e39581a751252354c207118463340266f1e3a2f342c6b242e2d2832692a22291c3865301627103e63360a2304445f3c7921734a5d426d1d67505948611b5b56574e55174f5c535449154362515a3d1137684d60310f2b6e4b6625071f74476c190e1380450302007f7e417d70007c02057a76717901047c063d7f80737d7e386963740b0a375d576f111032514b6e171631453f6d1d1c2c39336823222b2d2767292826211b622f2e25150f6135342009035c3b3a1f78725b41401a6c6656474619605a554d4c14544e5053521348424f59580e3c364a5f5e0d302a49656408241e446b6a751882437770120c813e7b0700 patch8
      [(3, 127), (122, 3), (123, 130), (127, 123), (130, 122)] (by decide +kernel)
  · exact genus_of_sym 8 143 135 9 129 0x860a848304030b828206830c057f04038007008685840204077f068509030045878d828b0c3d77718101123f1065836b18371659795f1e391c4d7b532431224173472a332835753b302b2e296d2f362d341d6f233c253a11671742274005690b481f468061864e214c74637a541952685b6e5a1b585c5d6260135e50555666156444574a6c0d6a384f3e720f702c5132780a762049267e147c8a4b1a847d880e43898c00088e7e840608098683058e45878d0d820b417014760c6a3f641a81125e3b58207d1852394c267b1e4635402c77243a333432752a2e2f28387130222d1c3e6f36162910446b3c0a27044a694285237f50654879217356634e6d1d675c5f54611b5b625d5a55174f6859604915436e57663d113774536c310f2b7a517225071f804d78190e138c4b0302008b8a47897c0088020586827d8501048806438b8c7f898a3e756f800b0a3d69637b1110385d577a171637514b791d1c32453f7423223139337329282c2d276e2f2e2b211b6d353426150f683b3a25090367414020847e6247461f7872614d4c1a6c665c535219605a5b595814544e565f5e1348425565640e3c36506b6a0d302a4f717008241e4a777681188e49837c120c8d44870700 patch8
      [(3, 139), (134, 3), (135, 142), (139, 135), (142, 134)] (by decide +kernel)
  · exact genus_of_sym 8 155 147 9 141 0x920a908f04030b8e8e068f0c058b04038c07009291900204078b06910903004b93998e970c43837d8d01124510718f77183d1665856b1e3f1c59875f2437224d7f532a392841814730312e35793b363334297b2f3c2b3a1d7323422d40117517482546056d0b4e274c8c6f92541f528067865a215874697a60195e68616e661b645c63626c136a505b56721570445d4a780d7638553e7e0f7c2c5732840a82204f268a148896511a9089940e49959800089a8a90060809928f059a4b93990d8e0b477c14820c7645701a8d126a41642089185e3f5826871e523b4c2c832446394032812a3a3534387d302e33283e7b36222f1c44773c162d104a75420a290450714891278b566f4e85237f5c6b5479217362695a6d1d67686560611b5b6e636655174f745f6c4915437a5d723d1137805978310f2b86577e25071f8c5384190e13985103020097964d958800940205928e8991010494064997988b959644817b8c0b0a43756f8711103e69638617163d5d57851d1c38514b80232237453f7f29283239337a2f2e312d277935342c211b743b3a2b150f7341402609036e474625908a6d4d4c20847e6853521f78726759581a6c66625f5e19605a61656414544e5c6b6a1348425b71700e3c365677760d302a557d7c08241e5083828d189a4f8f88120c994a930700 patch8
      [(3, 151), (146, 3), (147, 154), (151, 147), (154, 146)] (by decide +kernel)
def patch9 : ℕ := 0x1a75c3532db5d92400000000000036050000040960007005977946c91404cb00000061900001a0000000c00006de01361759a7400000000006400000000000000000005d878058b69d64001c0000000000000000000000000007495d800e7036c001900000001e00001600000000000054d3964c011c60275e00000068001b00a00001700000028e69d6d601470000000001700001e0c000000064000059b65e7053c050060a00000000000001d00000001a0000dc61a25b65e0005c000000000000000000001d00000000000001e0000000000000004c00000000000000006400190000005d600001d0000003430003de00000000a0006546c001a00000e00000000a3c001d5c20000092c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800028e0000000000004c000000000000000000065c74000001500001301400400000000000900068000001d00000038000000000000000000000001400000000000000000000000000000000000000000000000061301900000000000400000000000024000000039e0000000000097930000cf00001400000000b0000000180005170007400006800050000000c000a64000001e0004c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002560000000190000030000000000000130000007800001400000180000000000000002c001300000000001d7802c40005c028078034000000000000050e000013000000100000015000000009000000000000000000000000000000000000000000000000000000000000000000000000
theorem small_v9 (s : ℕ) (h0 : 3 ≤ s) (h1 : s ≤ 14) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+9))) ≤ completeGenus (12*s+3+9) := by
  interval_cases s
  · exact genus_of_sym 6 48 39 12 30 0x486678b1dc18e01a3590cb88009281c94c8e114a0df6d0780286955a0f2ea9da12e72d44cac588d6205a92261d75217599090524ef8c03ac9a139b44830579c543263be950f2a45ac7c46804a51936606022e8ba235d42d9d7ac702a1cb8829415dc22f853a0d2666983a98153ca6c375140591e1adb23ae7652b8431f52a580 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 6 60 51 12 42 0x4b72a8b1e818e0263650cbb80092b28c4cbed14a0eb9d0a80286c5bd0f5f6cd313aa39755dd1b8d61a58520b78c72ca729208b57e61e352d865c0905267bbc03b8cad3a7448305aa86c326fef55cf5b08b855068048a50482c6317eb9ae7a51936639022f4ea1369739cdddc70361cbb82c418e823bb59d0d5729943b5b216d39cfa5141824319758ac2a95d70591e839e2fdf37d2e8432b6b6880 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 7 72 63 12 54 0x11cbe6c2c3b40c380321ac418b740011270d1e8c76e428a06dd9906c005067a8600f4709f990919a45526e19d7434c132c444173c54e056a2d21a44e15be543142c5ac98205d052a60ebca394ec5e090248fc776007447ce473322206056cd108312ee3c13a3d13c5d10d9c34009162e410383028a844ce8f3d28dd62f48c4fab64b55250c4cca960085c08c9c6b55115fa3861c0420e2dd027a057b4111dc9f80350be646874170b5399666da912050a8f0c5cb13120d89d3861e36588d10a60a95a9501521e4d1623b86fd2928c106374109700 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 7 84 75 12 66 0x122ca842c3c00c3803e1af418b8c00112890248c8f1428a070df908400506929e60f5f3a59f094a0516a867a98c34c192c744233c6ce11825d2134415b8b5455444732981a5ce18be6c31a2c66c9e2075355a60eeca455af640902492d38e00750951473f22206058501383131e9cd463d74875410a834009223a710443058d904d18f0a2e1163b4924ac364e553d28ddc3560c4fab7ccdb250c4ccaf78085cca4b46c169465a99e1c04e0e2e3029205dc0114e2a598356ca7c8074d88e599f7e9e091206909b0c5cb192a3de9d3850483708d1139109ba95061e3664bd70a60a98b5681521e59468479f2d592a4106434d39d00 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 7 96 87 12 78 0x128d69c2c3cc0c3804a1b2418ba400112a132a8ca74428a073e5909c00506aab6c0f776aba5097a65d829edb5a434c1f2ca442f3c84e1d9a8d2194446197546d4058a2d8135d41ed66c55a447f29e1a74e1bbe843202c72ca4208d658a60f1ca516726a0902495dfa60075cad4474b22206059d31683134efd9523dd548d713b4340092e46a1050308909c4d48f163a416474828d8465155552f3dc416124ac37cfdb3d28de23b78c4fab94e61250c4ccb590085d8bccc6cd8176bafb61c05a0e2e902aa063cc117e8abb035cd69498759a115fa596ce69120816a70c5cb1f426e49d3868a8f888d119120e1a95052a4e7cbd7139109eb56861e3670edd0a60a9bc1801521e6576e53b75d892bc1064f596a300 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 7 108 99 12 90 0x12ee2b42c3d80c380561b5418bbc00112b96308cbf7428a076eb90b400506c2cf20f8f9b1ab09aac699ab73c1bc34c252cd443b3c9ce29b2bd21f44767a35485411a25d8195c1648b6c6da5c9789e1375421d684560448b2a41a8ce1ebe9c3262c7ecaa20a595ba60f4ca5d735700902498ebbe00768c5747572220605b561983137f5e55e3e360a5a16c0340093a52d105c30b93a84d78f2246716534859090654550a3a11c4d6184ddb7d2db552f3e2477924ac3951613d28de84190c4fabacfe7250c4ccbba8085e4d4e46d999a71b5ce1c0660e2ef02c2069d811aeeb1c8362e2acb0765b9465abaefec912099cb30c5cb255a9ea9d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18061e367d1e30a60a9ecd981521e71a745fcf8db92d41065b659a900 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 7 120 111 12 102 0x134eecc2c3e40c380621b8418bd400112d19368cd7a428a079f190cc00506dae780fa7cb7b109db275b2cf9cdd434c2b2d044473cb4e35caed22544a6daf549d41dba8d81f5c46a976c85a05ae2de1975a27ee846e05ca38a4138d424d69c56644972aa1aa4e21beb432c2c8acb020bdc5ea60f7ca697f876090249bf7d600774dda47632220605cd91c8313afbf16a3e96cbdd19cc34009465f0106830e96b44da8f2e52a165f488939c65755164641c5960290847d5db6d3b9e2537984ddb95461552f3e84d9124ac3ad2e73d28dee47a8c4fabc516d250c4ccc1c0085f0ecfc6e5b1d77bbe61c0720e2f502da06fe411df4b7e0368eec4c8771d176bb1c72f29120b22bf0c5cb2b72cf09d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9861e36894e90a60aa1d9b01521e7dd7a6be7bde92ec1066771caf00 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 8 132 123 12 114 0x4757a720b0770060e006e0d6d030b760002127470790c7775050a03736f1072000a06793f7c0f5f7e7b370482708165397f59760d1831164d08531e331c417147242b2235673b2a2d2829692f30252e1d61233627341163173c1f3a055b0b422140745d7a48194668556e4e1b4c5c5762541352504f565a155844514a601a5e38493e660c642c4b326c206a7d4326076b1475456d780901123d8377000e807a750e6f11080c0572703f030977837d3b0f5e786a8039581a001252354c20741846334026761e3a2f342c6b242e2d2832692a22291c3865301627103e63360a2304445f3c7921734a5d426d1d67505948611b5b56574e55174f5c535449154362515a3d1437684d60311f2b6e4b6625061319476c020b7c82450d7164817b417f07007e070b760279016b700883753d7c0d5d7a6e380e7d746963376f5771111032514b06171631453f6d1d1c2c39336823222b2d2767292826211b622f2e25150f6135342009035c3b3a1f78725b41401a6c6656474619605a554d4c14544e5053521348424f5958183c364a5f5e0a302a49656405241e448180777f7b431282040c733e7e6a00 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 8 144 135 12 126 0x481867e0b077c060e007a0d79030b82000212807c850c8381050a037f7b107e000a068545880f6b8a873d048e7c8d713f8b65820d18371659085f1e391c4d7d532431224173472a332835753b302b2e296d2f362d341d6f233c253a11671742274005690b481f468061864e214c74637a541952685b6e5a1b585c5d6260135e50555666156444574a6c1a6a384f3e720c702c5132782076894926077714814b7984090112438f83000e8c86810e7b11080c057e7c450309838f89410f6a84768c3f641a00125e3b5820801852394c26821e4635402c77243a333432752a2e2f28387130222d1c3e6f36162910446b3c0a27044a694285237f50654879217356634e6d1d675c5f54611b5b625d5a55174f6859604915436e57663d143774536c311f2b7a5172250613194d78020b888e4b0d7d708d87478b07008a070b82028501777c088f8143880d69867a3e0e8980756f3d7b637d1110385d5706171637514b791d1c32453f7423223139337329282c2d276e2f2e2b211b6d353426150f683b3a25090367414020847e6247461f7872614d4c1a6c665c535219605a5b595814544e565f5e134842556564183c36506b6a0a302a4f717005241e4a8d8c838b8749128e040c7f448a7600 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 8 156 147 12 138 0x48d928a0b0788060e00860d85030b8e0002128c88910c8f8d050a038b87108a000a06914b940f77969343049a88997d4597718e0d183d1665086b1e3f1c59895f2437224d7f532a392841814730312e35793b363334297b2f3c2b3a1d7323422d40117517482546056d0b4e274c8c6f92541f528067865a215874697a60195e68616e661b645c63626c136a505b56721570445d4a781a7638553e7e0c7c2c5732842082954f260783148d518590090112499b8f000e98928d0e8711080c058a884b03098f9b95470f7690829845701a00126a4164208c185e3f58268e1e523b4c2c832446394032812a3a3534387d302e33283e7b36222f1c44773c162d104a75420a290450714891278b566f4e85237f5c6b5479217362695a6d1d67686560611b5b6e636655174f745f6c4915437a5d723d1437805978311f2b86577e250613195384020b949a510d897c99934d97070096070b8e0291018388089b8d49940d759286440e958c817b43876f8911103e69630617163d5d57851d1c38514b80232237453f7f29283239337a2f2e312d277935342c211b743b3a2b150f7341402609036e474625908a6d4d4c20847e6853521f78726759581a6c66625f5e19605a61656414544e5c6b6a1348425b7170183c365677760a302a557d7c05241e5099988f97934f129a040c8b4a968200 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 8 168 159 12 150 0x4999e960b0794060e00920d91030b9a00021298949d0c9b99050a0397931096000a069d51a00f83a29f4904a694a5894ba37d9a0d1843167108771e451c65956b243d22598b5f2a3f284d8d5330372e41854736393435873b3c313a297f2f4233401d8123482b461179174e2d4c057b0b54255298739e5a27588c7592601f5e806d86662164746f7a6c196a68676e721b705c69627813765061567e157c44634a841a82385b3e8a0c882c5d3290208ea15526078f149957919c0901124fa79b000ea49e990e9311080c0596945103099ba7a14d0f829c8ea44b7c1a00127647702098186a4564269a1e5e41582c8f24523f4c328d2a463b403889303a39343e87362e352844833c22331c4a8142162f10507d480a2d04567b4e9d29975c775491278b62755a85237f6871607921736e6f666d1d67746b6c611b5b7a697255174f80657849154386637e3d14378c5f84311f2b925d8a250613195990020ba0a6570d9588a59f53a30700a2070b9a029d018f9408a7994fa00d819e924a0ea1988d8749937b95111044756f061716436963911d1c3e5d578c23223d514b8b292838453f862f2e373933853534322d27803b3a31211b7f41402c150f7a47462b0903794d4c269c9674535225908a73595820847e6e5f5e1f78726d65641a6c66686b6a19605a67717014544e627776134842617d7c183c365c83820a302a5b898805241e56a5a49ba39f5512a6040c9750a28e00 patch9
      [] (by decide +kernel)
  · exact genus_of_sym 8 180 171 12 162 0x4a5aaa20b07a0060e009e0d9d030ba6000212a4a0a90ca7a5050a03a39f10a2000a06a957ac0f8faeab4f04b2a0b19551af89a60d1849167d08831e4b1c71a17724432265976b2a452859995f303d2e4d9153363f344193473c373a358b3b423940298d2f4831461d85234e334c118717542b52057f0b5a2d58a481aa60255e98799e6627648c7b926c1f6a80738672217074757a781976686d6e7e1b7c5c6f628413825067568a158844694a901a8e38613e960c942c63329c209aad5b26079b14a55d9da809011255b3a7000eb0aaa50e9f11080c05a2a0570309a7b3ad530f8ea89ab051881a0012824d7c20a418764b7026a61e6a47642c9b245e455832992a52414c389530463f403e93363a3b34448f3c2e39284a8d4222351c50894816331056874e0a2f045c8354a92da362815a9d2997687d6091278b6e7b6685237f74776c7921737a75726d1d67807178611b5b866f7e55174f8c6b8449154392698a3d1437986590311f2b9e6396250613195f9c020bacb25d0da194b1ab59af0700ae070ba602a9019ba008b3a555ac0d8daa9e500eada499934f9f87a111104a817b06171649756f9d1d1c446963982322435d579729283e514b922f2e3d453f9135343839338c3b3a372d278b414032211b86474631150f854d4c2c09038053522ba8a27f5958269c967a5f5e25908a79656420847e746b6a1f78727371701a6c666e777619605a6d7d7c14544e688382134842678988183c36628f8e0a302a61959405241e5cb1b0a7afab5b12b2040ca356ae9a00 patch9
      [] (by decide +kernel)
def patch10 : ℕ := 0x75759e49b65c6800000000000000180000000000000006c07d855c75764a00000000000000001a00000000001601e64069661c6df0800001c00000000000000000170002805da64061d59e25f00000000000000001b0000000000000197d828039a71675e0000000005c000000000000000000058a71e6405dd48760001f00001b0000000000000000000185de75f6c01da7000000000000000000160000000000002dc69b7557c079700000000000000000000064058000001d6057ce65e5806c000068000000000001c0000000000007026d95df24560000000000000000001e00068000001d0006c000000068000000000000028000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068000001700000000000000000b00000000074000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006800006c000000c00000000049500000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000007c00000003800000001c000000000000000001608071e0000003800000000000000001400005400000000005c000000064000000000000000000000200a00000000000000000000000000000000000000000000000000000001200059800000000000000000000200000000000024000000000000000000000000000000000000000000000000000000000001d60a00000000000000024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058000000001e00000000000000001d1c0480000000000000000000000000000000000000000000000000000000
theorem small_v10 (s : ℕ) (h0 : 3 ≤ s) (h1 : s ≤ 14) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+10))) ≤ completeGenus (12*s+3+10) := by
  interval_cases s
  · exact genus_of_sym 6 49 39 12 30 0x968a0497471a03649a24973057003999231258481888903090d295c1e1895a292ec8da74f78d5ca4456416065a0226904b6b6dfc00ba74d4380bea7828dd20c3e41462d5b696684477106e2c0e11a812954b2629fa8301362f9e1bab5c95803607e21167421478ed2933a762e846beb70fa8bb0369141e9192570559b06e83654a9508300 patch10
      [(1, 35), (6, 1), (10, 6), (11, 10), (31, 11), (35, 31)] (by decide +kernel)
  · exact genus_of_sym 6 61 51 12 42 0x998a049a471ac370cae4a3305a003a5c2f131b48188b903090d2c681edb9bd355f8bd3a4fa8d8d575194161a58520b78a72c9f29068a07e6c04e7786bf00eb3654380ef6a82be920c3f01462dbe75674457a1c9eef1541ab12287120598c4eae691e954e328dfd8301387bcedeb774988036caee122a42147bf92993b363ab54ef7a1bd93e0f99140624355758bc2a9dd71e925823061cbc7f43714b5688300 patch10
      [(1, 47), (6, 1), (10, 6), (11, 10), (43, 11), (47, 43)] (by decide +kernel)
  · exact genus_of_sym 7 73 63 12 54 0x964280896a1c3381af1f3a24bc605680073178ec23d722030874406090649eb40ee5d2181051c47665a8f6c3579b5275881304cb11105cf15381598b486913856f950a50b16b260197204a99e048b0d3b7900233f3e507008f09b0276d440c1ef028616862c1330089d68a19ba906ce1a7048b17208111814542266079e876eb17a462395b25aa929488f949f840c0134f1dfb98d0d1895c006b86ee822e6a08287771451f1cfcc46726a3c3689e119886d9112050a8f425cb13120d99d3819e36588d10b60a95a950792314cbc0ad7d212c01af49414020600 patch10
      [(1, 59), (6, 1), (10, 6), (11, 10), (55, 11), (59, 55)] (by decide +kernel)
  · exact genus_of_sym 7 85 75 12 66 0x97c28089821c3441b2254624ec605800073d911c2498a203088c40609064a4c00f1632799357d08e7e08f8435da16aa5e813064b1d108cf1b3845f97484d1056e2d5155111cca606973862f9b0a68b19b27819d20569a404a33d6c3a80294b4a50700a73a1028f0440c1f20286169e8cd33308a380d1fc6a88541a884911d38817182c6c826787851708b1da492561b272a9e876ee1ab062395be66d9294a12979f9c0c0135b4e5c5a53d48974006c4871823a82082878f445251d2cc528a829cf80ce71fa09df11206909b5a5cb192a3df9d3850483708d1139109ba95019e3664bd70b60a98b5687923d58ec0b995515cc1b2494d4c20600 patch10
      [(1, 71), (6, 1), (10, 6), (11, 10), (67, 11), (71, 67)] (by decide +kernel)
  · exact genus_of_sym 7 97 87 12 78 0x994280899a1c3501b52b52251c6059800749a94c255a220308a440609064aacc0f4692db165ddca69668f9c363a782d6481307cb2910bcf2138765a34865111865d51b501628b604d7507b59b156911fca7869d386efa10a80b1cb2901a320629aa04bb6d9cfc002f575650700bf6a702a73440c1f5028616b6ed933608a999025d2c09da1aa0497235081d184484e269078b1d20b23a4146c2328aaaa979ee20b092561be7ed9e876f11dbc62395ca7309294b959a9fb40c013677ebd1bd6d7898c006d09f482469a08287a77452b1d5cc5ea29afdb98fed25b8ce51120816a7725cb1f426e59d3868a8f888d119120e1a95052a4e7cbd7139109eb56819e3670edd0b60a9bc18079249651c0c5ad818d81b549595820600 patch10
      [(1, 83), (6, 1), (10, 6), (11, 10), (79, 11), (83, 79)] (by decide +kernel)
  · exact genus_of_sym 7 109 99 12 90 0x9ac28089b21c35c1b8315e254c605b000755c17c261ba20308bc40609064b0d80f76f33c9963e8beaec8fb4369ad9b06a813094b3510ecf2738a6baf487d11d9e8d52150468976065705922db1b69725e2784dd50875a11581122ca906a3387afa70a98b1fb2a81a9206e9b004d39dcdbd8035636250700d79ad02bf6440c1f8028616cf4e533908afb132bded8b601ab849d2968823185c9d426a87912338b29a42c84832a2a851d08e26b0c26edbe96daa979f123bc92561ca8b09e876f420c862395d67f39294d189d9fcc0c01373af1ddd59da89a4006dcb778252b208287bfa45311d8cc6abab35e7b12f32bd0feb112099cb38a5cb255a9eb9d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18019e367d1e30b60a9ecd9879255714c0d1c5b1be41b849656420600 patch10
      [(1, 95), (6, 1), (10, 6), (11, 10), (91, 11), (95, 91)] (by decide +kernel)
  · exact genus_of_sym 7 121 111 12 102 0x9c428089ca1c3681bb376a257c605c800761d9ac26dd220308d440609064b6e40fa7539e1c69f4d6c728fcc36fb3b33708130acb41111cf2d38d71bb4895129b6bd5275076ea3607d711aa5db216816b8b7865d689fba11b81728e2904e350935a71599125caa86a93886fad0ab0b22b2c01af207a9b604ebcdfe7f003b6f6e50700efcb302d79440c1fb028616e7af133c08b5c9631eaf0ce61ad04a32f808291874b5a26c07972950b2fa4449ce32baa8b2320e2cb0148423eaedb69dcf129bcc26edcaa30aa979f426c892561d69739e876f723d462395e28b69294e9ba09fe40c0137fdf7e9edcdd89bc006e8cfa825eca08287d7d45371dbcc76d2cbbf3c95f931e92f11120b22bfa25cb2b72cf19d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9819e36894e90b60aa1d9b0792617d7c0dddde1ef01bb49717020600 patch10
      [(1, 107), (6, 1), (10, 6), (11, 10), (103, 11), (107, 103)] (by decide +kernel)
  · exact genus_of_sym 8 133 123 12 114 0x96e0a0109710706740d787a76126b0c0570000e6d787704797508060876100c09031279700775763f7c7d5f807737710f720d6b3965596d011831164d08531e331c416f47242b2235673b2a2d2829692f30252e1d61233627341163173c1f3a055b0b422140745d7a48194668556e4e1b4c5c5762541352504f565a155844514a601a5e38493e660a642c4b326c066a2043267804817f45738400827b3d140e00837e72027771080c0f7805060b3f817d197c113b70646f768439581a741252354c205e18463340266c1e3a2f342c6b242e2d2832692a22291c3865301627103e63360a2304445f3c7921734a5d426d1d67505948611b5b56574e55174f5c535449154362515a3d0737684d60310e2b6e4b662514807a471f7e03001345837b75827f41096a000d747376046a7102050777810a3d0e7b18827538837f70637e3780576e111032514b5d171631453f6f1d1c2c39336823222b2d2767292826211b622f2e25150f6135342009035c3b3a1f78725b41401a6c6656474619605a554d4c14544e5053521348424f5958063c364a5f5e0b302a4965641e246d446b01697a84437c0d79127d3e080c00 patch10
      [(1, 119), (6, 1), (10, 6), (11, 10), (115, 11), (119, 115)] (by decide +kernel)
  · exact genus_of_sym 8 145 135 12 126 0x97a0a01097d0706800d84868212770c057c000e79848304858108060882100c090312857c0781824588896b8c833d7d0f7e0d773f7165790118371659085f1e391c4d7b532431224173472a332835753b302b2e296d2f362d341d6f233c253a11671742274005690b481f468061864e214c74637a541952685b6e5a1b585c5d6260135e50555666156444574a6c1a6a384f3e720a702c513278067620492684048d8b4b7f90008e8743140e008f8a7e02837d080c0f8405060b458d89198811417c707b82903f641a80125e3b58206a1852394c26781e4635402c77243a333432752a2e2f28387130222d1c3e6f36162910446b3c0a27044a694285237f50654879217356634e6d1d675c5f54611b5b625d5a55174f6859604915436e57663d073774536c310e2b7a517225148c864d1f8a0300134b8f87818e8b470976000d807f8204767d020507838d0a430e87188e813e8f8b7c6f8a3d8c637a1110385d5769171637514b7b1d1c32453f7423223139337329282c2d276e2f2e2b211b6d353426150f683b3a25090367414020847e6247461f7872614d4c1a6c665c535219605a5b595814544e565f5e134842556564063c36506b6a0b302a4f71701e24794a770175869049880d85128944080c00 patch10
      [(1, 131), (6, 1), (10, 6), (11, 10), (127, 11), (131, 127)] (by decide +kernel)
  · exact genus_of_sym 8 157 147 12 138 0x9860a01098907068c0d90928e12830c0588000e85908f04918d0806088e100c0903129188078d8e4b949577988f43890f8a0d83457d718501183d1665086b1e3f1c59875f2437224d7f532a392841814730312e35793b363334297b2f3c2b3a1d7323422d40117517482546056d0b4e274c8c6f92541f528067865a215874697a60195e68616e661b645c63626c136a505b56721570445d4a781a7638553e7e0a7c2c5732840682204f2690049997518b9c009a9349140e009b968a028f89080c0f9005060b4b999519941147887c878e9c45701a8c126a41642076185e3f5826841e523b4c2c832446394032812a3a3534387d302e33283e7b36222f1c44773c162d104a75420a290450714891278b566f4e85237f5c6b5479217362695a6d1d67686560611b5b6e636655174f745f6c4915437a5d723d0737805978310e2b86577e25149892531f96030013519b938d9a974d0982000d8c8b8e0482890205078f990a490e93189a8d449b97887b9643986f8611103e69637517163d5d57871d1c38514b80232237453f7f29283239337a2f2e312d277935342c211b743b3a2b150f7341402609036e474625908a6d4d4c20847e6853521f78726759581a6c66625f5e19605a61656414544e5c6b6a1348425b7170063c365677760b302a557d7c1e248550830181929c4f940d9112954a080c00 patch10
      [(1, 143), (6, 1), (10, 6), (11, 10), (139, 11), (143, 139)] (by decide +kernel)
  · exact genus_of_sym 8 169 159 12 150 0x9920a0109950706980d9c9e9a128f0c0594000e919c9b049d990806089a100c0903129d9407999a51a0a183a49b49950f960d8f4b897d91011843167108771e451c65936b243d22598b5f2a3f284d8d5330372e41854736393435873b3c313a297f2f4233401d8123482b461179174e2d4c057b0b54255298739e5a27588c7592601f5e806d86662164746f7a6c196a68676e721b705c69627813765061567e157c44634a841a82385b3e8a0a882c5d3290068e2055269c04a5a35797a800a69f4f140e00a7a296029b95080c0f9c05060b51a5a119a0114d9488939aa84b7c1a98127647702082186a456426901e5e41582c8f24523f4c328d2a463b403889303a39343e87362e352844833c22331c4a8142162f10507d480a2d04567b4e9d29975c775491278b62755a85237f6871607921736e6f666d1d67746b6c611b5b7a697255174f80657849154386637e3d07378c5f84310e2b925d8a2514a49e591fa203001357a79f99a6a353098e000d98979a048e950205079ba50a4f0e9f18a6994aa7a39487a249a47b92111044756f811716436963931d1c3e5d578c23223d514b8b292838453f862f2e373933853534322d27803b3a31211b7f41402c150f7a47462b0903794d4c269c9674535225908a73595820847e6e5f5e1f78726d65641a6c66686b6a19605a67717014544e627776134842617d7c063c365c83820b302a5b89881e2491568f018d9ea855a00d9d12a150080c00 patch10
      [(1, 155), (6, 1), (10, 6), (11, 10), (151, 11), (155, 151)] (by decide +kernel)
  · exact genus_of_sym 8 181 171 12 162 0x99e0a0109a10706a40da8aaa6129b0c05a0000e9da8a704a9a5080608a6100c090312a9a007a5a657acad8fb0a74fa10fa20d9b5195899d011849167d08831e4b1c719f7724432265976b2a452859995f303d2e4d9153363f344193473c373a358b3b423940298d2f4831461d85234e334c118717542b52057f0b5a2d58a481aa60255e98799e6627648c7b926c1f6a80738672217074757a781976686d6e7e1b7c5c6f628413825067568a158844694a901a8e38613e960a942c63329c069a205b26a804b1af5da3b400b2ab55140e00b3aea202a7a1080c0fa805060b57b1ad19ac1153a0949fa6b451881aa412824d7c208e18764b70269c1e6a47642c9b245e455832992a52414c389530463f403e93363a3b34448f3c2e39284a8d4222351c50894816331056874e0a2f045c8354a92da362815a9d2997687d6091278b6e7b6685237f74776c7921737a75726d1d67807178611b5b866f7e55174f8c6b8449154392698a3d0737986590310e2b9e63962514b0aa5f1fae0300135db3aba5b2af59099a000da4a3a6049aa1020507a7b10a550eab18b2a550b3afa093ae4fb0879e11104a817b8d171649756f9f1d1c446963982322435d579729283e514b922f2e3d453f9135343839338c3b3a372d278b414032211b86474631150f854d4c2c09038053522ba8a27f5958269c967a5f5e25908a79656420847e746b6a1f78727371701a6c666e777619605a6d7d7c14544e688382134842678988063c36628f8e0b302a6195941e249d5c9b0199aab45bac0da912ad56080c00 patch10
      [(1, 167), (6, 1), (10, 6), (11, 10), (163, 11), (167, 163)] (by decide +kernel)
def patch11 : ℕ := 0x112524195d84d45400160000000000000000005405c744961251a5934000000000000000000004d401948e3565d504024000001a0000000004115184804d05956884400000000000000006400003504d401155761968000000001200000000000041a45350048e0965c060000001900010000000045265a5d600355318001800000000f00040000948f6966174406501c05400000000080000140005d359825465a0062003400000110000400005506560505586942004c000f0000005c048000000058e09565a11105700700300000d4935000080180000000001d900d0000080000000100000000000005400130000006400120000180093401800000005006800003802511800000023c00000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006153800000405800001d00000000120000003420000110000074040cd0000000000000000010000090000000100003d400000000e4c000000000000000000040044000010e0000000000005400120000000000000000000000000000000000000000000000060000005000000000005c03800000000000000004c00003400000000004000000000480000000120000006000090000010000000000030004000000001984800000000140c0000002240
theorem small_v11 (s : ℕ) (h0 : 3 ≤ s) (h1 : s ≤ 14) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+11))) ≤ completeGenus (12*s+3+11) := by
  interval_cases s
  · exact genus_of_sym 6 50 39 9 33 0x256cb24b65f00849a11e3a28868dc4821c98212079202808c179f85070600988a1d5c6896ca54bed2eb3205c538d6045ae6660cf0528dac11a9b4c874092714f2e41883a385e0115429d35a851c29dc6e1c46904a532b81b7ed0d9c18aa926c99788d02f3600572e259f20508c293b2d62a9463c76a6c0e8438d141b91925271ec6856fa5d12e52b9c0 patch11
      [(3, 46), (6, 8), (7, 3), (8, 41), (40, 7), (41, 40), (46, 48), (48, 6)] (by decide +kernel)
  · exact genus_of_sym 6 62 51 9 45 0x319cb24b96b0084a612a3aeb86be84821c9b2d207c2c280bc1aabb50a06009b8a1dbf74c78d53ef95f73158d138d61458594b7a072cbf29048ba7e60cf05285af1dda7648a40c3314f2f01883afb6a0116c2cd38b45e85a9f7a55069c48a5048276311eb9a47a5337b237f90d9f21db5278c9db8d03b36c0632ee8ab20508c299e39636c546c79b2f13b4fbd140624355758ec2a85d727925812a1ef747fbd6913a6b7cc0 patch11
      [(3, 58), (6, 8), (7, 3), (8, 53), (52, 7), (53, 52), (58, 60), (60, 6)] (by decide +kernel)
  · exact genus_of_sym 7 74 63 9 57 0xf598b122d8b7002093208d873a7419db4240838970e440778e05007605b377241a060025d0a0e864c07b120998f151c3186d79d1c34c132c458973c54e05762d21444e15be548142c5ac98045d192a6063c0924e6a42984ccf886a01e3f0a3c5bc0c2073b72d80114209f935d00eb444d64c63670d282458b9040ccc0a2a113303cf4a3758bd2310ead92d549464370a4fc5066642785044c47c8dd0d011c6b802bc5ba5cdc405043051f8914c427a6938764fa419726dd912050a8f425cb13120d69d3819e36588d10e60a95a950cd2314c49a1e93012c782d4246410df80 patch11
      [(3, 70), (6, 8), (7, 3), (8, 65), (64, 7), (65, 64), (70, 72), (72, 6)] (by decide +kernel)
  · exact genus_of_sym 7 86 75 9 69 0x125f8b122dec3002093e09087468c1a3c02408389891440791105008e061438a42006002630a0e9eacc934269fa7457cf1885da91c34c192c75ea33c6ce118e5d2134415b8b545544473298145ce18be6c81a2c66c9e0475495a6063c0925a6aa359cfd288820244b0a3c5c80c207478b080114e0a59375311c05d06ad242a0d342488e9c40fcc16364133c3c28b8458ed2492b0d93954f4a3770d58310eadf336c9464f88bcfd10666a2d9d344d094a630d014c6c402ec5c6750c4050430525a144c4e92819877d2aa1f8a9e391206909b5a5cb192a3dc9d3850483708d1139109ba95019e3664bd70e60a98b568fd23d584a01eab315d39b042524d3e580 patch11
      [(3, 82), (6, 8), (7, 3), (8, 77), (76, 7), (77, 76), (82, 84), (84, 6)] (by decide +kernel)
  · exact genus_of_sym 7 98 87 9 81 0x15658b122e4cf002094a0938752a41a9cc2408389a144407a940500a60674fa242606002690a0eb70d8ab72ca5bf75ddb189e3b51c34c1f2ca64af3c84e1da68d2194446197546d4058a2d8135d41ed66c55a447f29e1474e1bbe848202c72ca4048d798a6063c092666b041b52d5889a02a570a3c5d40c20753a3380115a0ab938d614cc75370de4ed0d4024b91a8412cc2242713483c58e90591d20a36119455554bcf71058492b0df3f6cf4a3788ede310eae539849465ba0d4fdd0667033b5644dcacbe90d017c6d0031c5d28d3c405043052bb974c5aaa99f87955b025a2ce99120816a7725cb1f426e29d3868a8f888d119120e1a95052a4e7cbd7139109eb56819e3670edd0e60a9bc1812d249644a61ec3618dfb33425e596eb80 patch11
      [(3, 94), (6, 8), (7, 3), (8, 89), (88, 7), (89, 88), (94, 96), (96, 6)] (by decide +kernel)
  · exact genus_of_sym 7 110 99 9 93 0x186b8b122eadb0020956096875ebc1afd82408389b974407c170500be06d5bba42c060026f0a0ecf6e4c3a32abd7a63e718b69c11c34c252cd6abb3c9ce29bebd21f44767a35485411a25d8195c1648b6c6da5c9789e1375421d684560448b2a4148ce1ebe9c8262c7ecaa04a5a9ba6063c092726b64dcd5d888b2030630a3c5e00c2075fbb68011660b193a5917d88d676ea5b00d4c24e94b4415cc2e4ea13543c8919c594d21642419515428e847135861376df4b6d54bcf891de492b0e54584f4a37a1064310eaeb3f9c94667b8ecfe90667639cd944e8c4d6f0d01ac6dc034c5dea56c4050430531d1a4c66c2b2587ad8b62bbafef912099cb38a5cb255a9e89d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18019e367d1e30e60a9ecd995d255704ac1edb91bebcb6426a659f180 patch11
      [(3, 106), (6, 8), (7, 3), (8, 101), (100, 7), (101, 100), (106, 108), (108, 6)] (by decide +kernel)
  · exact genus_of_sym 7 122 111 9 105 0x1b718b122f0e70020962099876ad41b5e42408389d1a4407d9a0500d607367d243206002750a0ee7cf0dbd38b1efd69f318cefcd1c34c2b2d070c73cb4e35d6ed22544a6daf549d41dba8d81f5c46a976c85a05ae2de1975a27ee846e05ca38a4138d424d69c56644972aa14a4e21beb482c2c8acb004bdd9ea6063c0927e6bc59e58db88ca0366f0a3c5ec0c2076bd398011720b793bdc1ae4a597cf66730d5825197c0418cc3a5ad13603cb94a8597d2224e7195d5459190716580a4211f576db4ee7894de61376e5518554bcfa1364492b0eb4b9cf4a37b91ea310eaf145b494673d104ff50667c3fe5c44f4dcef50d01dc6e8037c5eabd9c4050430537e9d4c72dacab87c5bbc31d32f59120b22bfa25cb2b72cee9d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9819e36894e90e60aa1d9b18d2617c4b21ef3c1ef7e39427671cf780 patch11
      [(3, 118), (6, 8), (7, 3), (8, 113), (112, 7), (113, 112), (118, 120), (120, 6)] (by decide +kernel)
  · exact genus_of_sym 8 134 123 9 117 0x796f0b090b6d730008126e04720e7676067770120207097475080778740a0077017273751070060009760a073f857c79807d3783815f7f0c396b590e0d1831164d6d531e331c417747242b2235673b2a2d2829692f30252e1d61233627341163173c1f3a055b0b422140745d7a48194668556e4e1b4c5c5762541352504f565a155844514a60145e38493e6620642c4b326c046a824326030f0112451a84657e6f3d087100787b050f0b7806080e77757200113f027b136a7c3b705e71858239581a641252354c206f18463340266c1e3a2f342c6b242e2d2832692a22291c3865301627103e63360a2304445f3c7921734a5d426d1d67505948611b5b56574e55174f5c535449154362515a3d1437684d6031072b6e4b66250c7f74471f81031984457e7d09807a41760d00830d74016b0b766a730805020c0a3d8081187e793863076e7a8437755777111032514b5d171631453f691d1c2c39336823222b2d2767292826211b622f2e25150f6135342009035c3b3a1f78725b41401a6c6656474619605a554d4c14544e5053521348424f5958063c364a5f5e0e302a4965646f246d4412701e857c43837d7104823e7f7b00 patch11
      [(3, 130), (6, 8), (7, 3), (8, 125), (124, 7), (125, 124), (130, 132), (132, 6)] (by decide +kernel)
  · exact genus_of_sym 8 146 135 9 129 0x857b0b090b797f0008127a047e0e828206837c120207098081080784800a0083017e7f81107c060009820a07459188858c893d8f8d6b8b0c3f77650e0d18371659795f1e391c4d83532431224173472a332835753b302b2e296d2f362d341d6f233c253a11671742274005690b481f468061864e214c74637a541952685b6e5a1b585c5d6260135e50555666156444574a6c146a384f3e7220702c51327804768e4926030f01124b1a90718a7b43087d008487050f0b8406080e83817e0011450287137688417c6a7d918e3f641a70125e3b58207b1852394c26781e4635402c77243a333432752a2e2f28387130222d1c3e6f36162910446b3c0a27044a694285237f50654879217356634e6d1d675c5f54611b5b625d5a55174f6859604915436e57663d143774536c31072b7a5172250c8b804d1f8d0319904b8a89098c8647820d008f0d8001770b82767f0805020c0a438c8d188a853e6f077a86903d8163831110385d5769171637514b751d1c32453f7423223139337329282c2d276e2f2e2b211b6d353426150f683b3a25090367414020847e6247461f7872614d4c1a6c665c535219605a5b595814544e565f5e134842556564063c36506b6a0e302a4f71707b24794a127c1e9188498f897d048e448b8700 patch11
      [(3, 142), (6, 8), (7, 3), (8, 137), (136, 7), (137, 136), (142, 144), (144, 6)] (by decide +kernel)
  · exact genus_of_sym 8 158 147 9 141 0x91870b090b858b00081286048a0e8e8e068f88120207098c8d0807908c0a008f018a8b8d10880600098e0a074b9d94919895439b9977970c4583710e0d183d1665856b1e3f1c598f5f2437224d7f532a392841814730312e35793b363334297b2f3c2b3a1d7323422d40117517482546056d0b4e274c8c6f92541f528067865a215874697a60195e68616e661b645c63626c136a505b56721570445d4a78147638553e7e207c2c57328404829a4f26030f0112511a9c7d9687490889009093050f0b9006080e8f8d8a00114b0293138294478876899d9a45701a7c126a41642087185e3f5826841e523b4c2c832446394032812a3a3534387d302e33283e7b36222f1c44773c162d104a75420a290450714891278b566f4e85237f5c6b5479217362695a6d1d67686560611b5b6e636655174f745f6c4915437a5d723d143780597831072b86577e250c978c531f9903199c5196950998924d8e0d009b0d8c01830b8e828b0805020c0a499899189691447b0786929c438d6f8f11103e69637517163d5d57811d1c38514b80232237453f7f29283239337a2f2e312d277935342c211b743b3a2b150f7341402609036e474625908a6d4d4c20847e6853521f78726759581a6c66625f5e19605a61656414544e5c6b6a1348425b7170063c365677760e302a557d7c8724855012881e9d944f9b9589049a4a979300 patch11
      [(3, 154), (6, 8), (7, 3), (8, 149), (148, 7), (149, 148), (154, 156), (156, 6)] (by decide +kernel)
  · exact genus_of_sym 8 170 159 9 153 0x9d930b090b91970008129204960e9a9a069b9412020709989908079c980a009b0196979910940600099a0a0751a9a09da4a149a7a583a30c4b8f7d0e0d1843167191771e451c659b6b243d22598b5f2a3f284d8d5330372e41854736393435873b3c313a297f2f4233401d8123482b461179174e2d4c057b0b54255298739e5a27588c7592601f5e806d86662164746f7a6c196a68676e721b705c69627813765061567e157c44634a841482385b3e8a20882c5d3290048ea65526030f0112571aa889a2934f0895009c9f050f0b9c06080e9b9996001151029f138ea04d948295a9a64b7c1a88127647702093186a456426901e5e41582c8f24523f4c328d2a463b403889303a39343e87362e352844833c22331c4a8142162f10507d480a2d04567b4e9d29975c775491278b62755a85237f6871607921736e6f666d1d67746b6c611b5b7a697255174f80657849154386637e3d14378c5f8431072b925d8a250ca398591fa50319a857a2a109a49e539a0d00a70d98018f0b9a8e970805020c0a4fa4a518a29d4a8707929ea849997b9b111044756f8117164369638d1d1c3e5d578c23223d514b8b292838453f862f2e373933853534322d27803b3a31211b7f41402c150f7a47462b0903794d4c269c9674535225908a73595820847e6e5f5e1f78726d65641a6c66686b6a19605a67717014544e627776134842617d7c063c365c83820e302a5b89889324915612941ea9a055a7a19504a650a39f00 patch11
      [(3, 166), (6, 8), (7, 3), (8, 161), (160, 7), (161, 160), (166, 168), (168, 6)] (by decide +kernel)
  · exact genus_of_sym 8 182 171 9 165 0xa99f0b090b9da30008129e04a20ea6a606a7a012020709a4a50807a8a40a00a701a2a3a510a0060009a60a0757b5aca9b0ad4fb3b18faf0c519b890e0d1849167d9d831e4b1c71a77724432265976b2a452859995f303d2e4d9153363f344193473c373a358b3b423940298d2f4831461d85234e334c118717542b52057f0b5a2d58a481aa60255e98799e6627648c7b926c1f6a80738672217074757a781976686d6e7e1b7c5c6f628413825067568a158844694a90148e38613e9620942c63329c049ab25b26030f01125d1ab495ae9f5508a100a8ab050f0ba806080ea7a5a200115702ab139aac53a08ea1b5b251881a9412824d7c209f18764b70269c1e6a47642c9b245e455832992a52414c389530463f403e93363a3b34448f3c2e39284a8d4222351c50894816331056874e0a2f045c8354a92da362815a9d2997687d6091278b6e7b6685237f74776c7921737a75726d1d67807178611b5b866f7e55174f8c6b8449154392698a3d143798659031072b9e6396250cafa45f1fb10319b45daead09b0aa59a60d00b30da4019b0ba69aa30805020c0a55b0b118aea95093079eaab44fa587a711104a817b8d171649756f991d1c446963982322435d579729283e514b922f2e3d453f9135343839338c3b3a372d278b414032211b86474631150f854d4c2c09038053522ba8a27f5958269c967a5f5e25908a79656420847e746b6a1f78727371701a6c666e777619605a6d7d7c14544e688382134842678988063c36628f8e0e302a6195949f249d5c12a01eb5ac5bb3ada104b256afab00 patch11
      [(3, 178), (6, 8), (7, 3), (8, 173), (172, 7), (173, 172), (178, 180), (180, 6)] (by decide +kernel)
def patch13 : ℕ := 0x1a19b5195492974d844001600048040000000000064070334c0524d15973c00000006805002100156006ca0145d51112596134805804000000007000000005dc4c055151069220504000001800000058001b00044248b01a3997145564c001b0000000000004000174d161c04049a5953591d00006c000000050000000035238645401c6505d53006000130c00001c168001b5835d84934404066da64024001401c28000f0003006086564c65cb01b44254501234071a0c038001000049445a41c2d760065b5800000000000005400000002954136966d835c01414001700000064008018801141355771b61649a0402ce00000000000035900250020531510f4d40d869c01b00659100001701208a0190100000000050000005c044000100000001400000e00000058068018000f0010000000150000000000030180000127003005060000002c20080004000000c001700000040200000068001400d2c000000000028000000064000055601000000c28018000000000034f5006c00000080007000c000008c0002402c001600054050000000e0000000000000002003400000000000060120000006c00c070000900054a0001000140000000000101800000000000000000000001400000006800000006535c010034051100a0006d60072004850000110000003c04006d50000000000060400c001600058000000000000060000000000018048000540001900000029b2000005000420004004800040004400000006c000044018310000b54030000000000d00001601001814000001200b3c000000000000600e000
theorem small_v13 (s : ℕ) (h0 : 3 ≤ s) (h1 : s ≤ 14) :
    orientableGenus (⊤ : SimpleGraph (Fin (12*s+3+13))) ≤ completeGenus (12*s+3+13) := by
  interval_cases s
  · exact genus_of_sym 6 52 39 9 33 0xa6cb9233402dc10674f6a50d16620c26c24017887cf8219849643870267877cc41900184911b0d5a322eda5aa8f18db0a4458a361d58e226be05125f391c9e54f0b80af181b3260cf21808b9058e9568c998911eb406cef3846a14a570db8aa947d3c5679d030257b6c0273450a26a694e299204067bd35d662a8c6c3180fb8b8437d141b92c268c9ecd256b71d32952d1c0 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 6 64 51 9 45 0xa9cbc2f3402e8106a4f9b10d196e0c29c2401a88acfb2dc84c70387032a87acc425001b491270dbd3e5f9d53d8f18de15751baf61a58520b78a72c8f292988e7e6ee051287fc28cf167ce80dfdb273320cf22408bc05bf56f4f99b915f7706ffb5506ad48a1c48166313ab9a27a5a0dea3d947d3f61aa903c25de780333450ae9b2c4e2a5204073ed98e2636bd4f3db1be93b4fad140624355758bc2a85d727938834f9efd27f7a293356b91c0 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 7 76 63 9 57 0x2998b78ec68016d02066a3d93d06458ba06099822005b086e3dc397c11ebc1c1c03e6c1db8c20c40017224233068604a4716099843c30d886d49d74ecc132c444173c54e055e2d21a44e15be542942c5ac98355c392a68e80a124f2de347ef4fc88c021c970cc63e063c430042de0577050c09465d113b0d406971cd9c34e49162e410223028a844cb8f3d0edd62f48c472b64b552568363298450f93929db3501204a38b1003f1a1413a64f9e8e14c440402fe39f5eb8c42766a449709e319726db912050a8f425cb13120d69d3819e36588d10b60a95a950cd2444d0251e96492c368d46414114380 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 7 88 75 9 69 0x29f8b911c6801700206823df490645ec60609f822006108863e24594124c81c1c04a841e18c20f40018a2423f069e6565f4669f9c3c30da085aa98d1cc192c744233c6ce11765d2134415b8b5455444732981a5ce18be6c29a2c66c9e4174395a6a680a125b5e44097252d4a4027d588fc64a063c43c042e4058f353ccac66311473da06af4d0a835149223a7102e3058d904ce8f0a2e1163b4924ac364e553d0eddc3560c472b7ccdb25803692f9c50f93aab614101504a9a34004b1a141467d2a48e14f4404032e9a576e8c4e8e82a5588ce91f8a9e191206909b5a5cb192a3dc9d3850483708d1139109ba95019e3664bd70b60a98b568fd2505932b1eae495cf810464d4d44380 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 7 100 87 9 81 0x2a58ba94c68017302069a3e55506464d2060a58220067089e3e851ac12ad41c1c0569c1e78c2124001a22424b06b6c627776ca5b43c30db89e0b5a54cc1f2ca442f3c84e1d8e8d2194446197546d4058a2d8135d41ed66c55a447f29e1a74e1bbe842a02c72ca44d8c398a6be80a12678ea4caf555e0bc02de1a12c656063c448042ea05a7656d8c466911536e006c77d3b4354492e46a103a308909c4d18f163a416474828d8465155552f3dc416124ac37cfdb3d0ede23b78c472b94e61259836f35b450f93c2ce74d01804afbb700571a14152955aa8e1524404035efab8f18c5aa69b061a0fef25a2ce79120816a7725cb1f426e29d3868a8f888d119120e1a95052a4e7cbd7139109eb56819e3670edd0b60a9bc1812d25c656311ec6498db99346595974380 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 7 112 99 9 93 0x2ab8bc17c6801760206b23eb610646ade060ab822006d08b63ee5dc4130e01c1c062b41ed8c2154001ba2425706cf26e8fa72abcc3c30dd0b66c1bd7cc252cd443b3c9ce29a6bd21f44767a35485411a25d8195c1648b6c6da5c9789e1375421d684560448b2a41a8ce1ebe9c2a62c7ecaa59a439ba6d680a1273bf058c7858ecd4033edb95c662063c454042f005bf959e4dc66f115f9e606dfad6c0357493a52d104630b93a84d48f2246716534859090654550a3a11c4d6184ddb7d2db552f3e2477924ac3951613d0ede84190c472bacfe725b03753bcc50f93dae6d5901b04b5d3a00631a1415ead8b08e1554404038f5b1a748c66beb366db92f52bbafed912099cb38a5cb255a9e89d388109ba08d11f2a3e7a9506848394bd719c16a4b56852a4e88edd13910a1c18019e367d1e30b60a9ecd995d268719371ede49be7b16466565a4380 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 7 124 111 9 105 0x2b18bd9ac6801790206ca3f16d06470ea060b1822007308ce3f469dc136ec1c1c06ecc1f38c2184001d22426306e787aa7d78b1e43c30de8ceccdd5acc2b2d044473cb4e35beed22544a6daf549d41dba8d81f5c46a976c85a05ae2de1975a27ee846e05ca38a4138d424d69c56644972aa1aa4e21beb42ac2c8acb065bc39ea6ee80a127fef664dfb5bf8ec039f9d18c66e063c460042f605d7c5cf0f4675116bcec06f7dd9cc35a49465f0105230e96b44d78f2e52a165f488939c65755164641c5960290847d5db6d3b9e2537984ddb95461552f3e84d9124ac3ad2e73d0edee47a8c472bc516d25c837b41e450f93f2ff36501e04bbebd006f1a1416ac5bb68e158440403bfbb7bf78c72d6cbc79d15fb31d32f39120b22bfa25cb2b72cee9d38996a7b88d125426eda95080a8facbd71f120eab5686b666a0edd19c16a7c18052a4e951e313910a4cd9819e36894e90b60aa1d9b18d2747dc3d1ef649ef3c99467171d4380 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 8 136 123 9 117 0xa6f0b78770d000b700406710f6e7903116d7603026f0210017208730f74757a0479780e07007a7207730c106d00017509046f033f7c865f817d377e0f060d8039655976771831164d08531e331c416b47242b2235673b2a2d2829692f30252e1d61233627341163173c1f3a055b0b422140745d7a48194668556e4e1b4c5c5762541352504f565a155844514a601a5e38493e660a642c4b326c716a0e432683201412458778707b793d8482007f85746f0c7a030f086c020b7805777d3f7c861976113b7f6406878339581a751252354c205e18463340266a1e3a2f342c6b242e2d2832692a22291c3865301627103e63360a2304445f3c7921734a5d426d1d67505948611b5b56574e55174f5c535449154362515a3d0737684d60310e2b6e4b6625700d82477e141f1385457271008409418180007b0d0502766e7a790e0a6d0804017b833d6b6a187e7738848574638237755773111032514b5d171631453f691d1c2c39336823222b2d2767292826211b622f2e25150f6135342009035c3b3a1f78725b41401a6c6656474619605a554d4c14544e5053521348424f5958063c364a5f5e0b302a4965646f2480447c861e8712437f70710c7d3e810700 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 8 148 135 9 129 0xa7b0b84830d000b7c04067d0f7a850311798203027b0210017e087f0f8081860485840e0700867e077f0c107900018109047b034588926b8d893d8a0f060d8c3f7165828318371659085f1e391c4d77532431224173472a332835753b302b2e296d2f362d341d6f233c253a11671742274005690b481f468061864e214c74637a541952685b6e5a1b585c5d6260135e50555666156444574a6c1a6a384f3e720a702c5132787d760e49268f2014124b93847c878543908e008b91807b0c86030f0878020b84058389458892198211418b7006938f3f641a81125e3b58206a1852394c26761e4635402c77243a333432752a2e2f28387130222d1c3e6f36162910446b3c0a27044a694285237f50654879217356634e6d1d675c5f54611b5b625d5a55174f6859604915436e57663d073774536c310e2b7a5172257c0d8e4d8a141f13914b7e7d009009478d8c00870d0502827a86850e0a79080401878f437776188a833e9091806f8e3d81637f1110385d5769171637514b751d1c32453f7423223139337329282c2d276e2f2e2b211b6d353426150f683b3a25090367414020847e6247461f7872614d4c1a6c665c535219605a5b595814544e565f5e134842556564063c36506b6a0b302a4f71707b248c4a88921e9312498b7c7d0c89448d0700 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 8 160 147 9 141 0xa870b908f0d000b880406890f86910311858e0302870210018a088b0f8c8d920491900e0700928a078b0c108500018d090487034b949e77999543960f060d98457d718e8f183d1665086b1e3f1c59835f2437224d7f532a392841814730312e35793b363334297b2f3c2b3a1d7323422d40117517482546056d0b4e274c8c6f92541f528067865a215874697a60195e68616e661b645c63626c136a505b56721570445d4a781a7638553e7e0a7c2c57328489820e4f269b201412519f90889391499c9a00979d8c870c92030f0884020b90058f954b949e198e1147977c069f9b45701a8d126a41642076185e3f5826821e523b4c2c832446394032812a3a3534387d302e33283e7b36222f1c44773c162d104a75420a290450714891278b566f4e85237f5c6b5479217362695a6d1d67686560611b5b6e636655174f745f6c4915437a5d723d0737805978310e2b86577e25880d9a5396141f139d518a89009c094d999800930d05028e8692910e0a85080401939b49838218968f449c9d8c7b9a438d6f8b11103e69637517163d5d57811d1c38514b80232237453f7f29283239337a2f2e312d277935342c211b743b3a2b150f7341402609036e474625908a6d4d4c20847e6853521f78726759581a6c66625f5e19605a61656414544e5c6b6a1348425b7170063c365677760b302a557d7c87249850949e1e9f124f9788890c954a990700 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 8 172 159 9 153 0xa930b9c9b0d000b940406950f929d0311919a0302930210019608970f98999e049d9c0e07009e9607970c10910001990904930351a0aa83a5a149a20f060da44b897d9a9b1843167108771e451c658f6b243d22598b5f2a3f284d8d5330372e41854736393435873b3c313a297f2f4233401d8123482b461179174e2d4c057b0b54255298739e5a27588c7592601f5e806d86662164746f7a6c196a68676e721b705c69627813765061567e157c44634a841a82385b3e8a0a882c5d3290958e0e5526a720141257ab9c949f9d4fa8a600a3a998930c9e030f0890020b9c059ba151a0aa199a114da38806aba74b7c1a99127647702082186a4564268e1e5e41582c8f24523f4c328d2a463b403889303a39343e87362e352844833c22331c4a8142162f10507d480a2d04567b4e9d29975c775491278b62755a85237f6871607921736e6f666d1d67746b6c611b5b7a697255174f80657849154386637e3d07378c5f84310e2b925d8a25940da659a2141f13a957969500a80953a5a4009f0d05029a929e9d0e0a910804019fa74f8f8e18a29b4aa8a99887a649997b97111044756f8117164369638d1d1c3e5d578c23223d514b8b292838453f862f2e373933853534322d27803b3a31211b7f41402c150f7a47462b0903794d4c269c9674535225908a73595820847e6e5f5e1f78726d65641a6c66686b6a19605a67717014544e627776134842617d7c063c365c83820b302a5b89889324a456a0aa1eab1255a394950ca150a50700 patch13
      [] (by decide +kernel)
  · exact genus_of_sym 8 184 171 9 165 0xa9f0ba8a70d000ba00406a10f9ea903119da603029f021001a208a30fa4a5aa04a9a80e0700aaa207a30c109d0001a509049f0357acb68fb1ad4fae0f060db0519589a6a71849167d08831e4b1c719b7724432265976b2a452859995f303d2e4d9153363f344193473c373a358b3b423940298d2f4831461d85234e334c118717542b52057f0b5a2d58a481aa60255e98799e6627648c7b926c1f6a80738672217074757a781976686d6e7e1b7c5c6f628413825067568a158844694a901a8e38613e960a942c63329ca19a0e5b26b32014125db7a8a0aba955b4b200afb5a49f0caa030f089c020ba805a7ad57acb619a61153af9406b7b351881aa512824d7c208e18764b70269a1e6a47642c9b245e455832992a52414c389530463f403e93363a3b34448f3c2e39284a8d4222351c50894816331056874e0a2f045c8354a92da362815a9d2997687d6091278b6e7b6685237f74776c7921737a75726d1d67807178611b5b866f7e55174f8c6b8449154392698a3d0737986590310e2b9e639625a00db25fae141f13b55da2a100b40959b1b000ab0d0502a69eaaa90e0a9d080401abb3559b9a18aea750b4b5a493b24fa587a311104a817b8d171649756f991d1c446963982322435d579729283e514b922f2e3d453f9135343839338c3b3a372d278b414032211b86474631150f854d4c2c09038053522ba8a27f5958269c967a5f5e25908a79656420847e746b6a1f78727371701a6c666e777619605a6d7d7c14544e688382134842678988063c36628f8e0b302a6195949f24b05cacb61eb7125bafa0a10cad56b10700 patch13
      [] (by decide +kernel)
end SymCert
namespace SymCert
theorem small_n10 : orientableGenus (⊤ : SimpleGraph (Fin 10)) ≤ completeGenus 10 :=
  genus_of_table 10 4 0x215076384100467593264032501983500987421634801270906827019532169800547805136907479204386055732194860 (by decide)
    [(6, 0), (0, 2), (2, 4), (7, 6), (9, 7), (4, 9)] (by decide +kernel)
theorem small_n11 : orientableGenus (⊤ : SimpleGraph (Fin 11)) ≤ completeGenus 11 :=
  genus_of_table 11 4 0x834976102560a214305789005721a364516028a49034a180350792027a40968317503a602189862051704a91756093804a36498025a0723914a87650 (by decide)
    [(6, 0), (9, 3), (0, 4), (3, 6), (4, 9)] (by decide +kernel)
theorem small_n12 : orientableGenus (⊤ : SimpleGraph (Fin 12)) ≤ completeGenus 12 :=
  genus_of_table 12 4 0x90582174a6320b147306598a1060385274b705029b314a6462b010a58391380a0429b7582493006a1b73712b590860a05641a7b09826b3794a8005158a36b297004947a5861b320 (by decide)
    [] (by decide +kernel)
theorem small_n13 : orientableGenus (⊤ : SimpleGraph (Fin 13)) ≤ completeGenus 13 :=
  genus_of_table 13 4 0x435210687a9b0023564ac1789250134809cb671040753c2b6a84160095b7ac23320840b9a65c15712a308b904c98b762c00413ab67ac81302905a9860c71504b28ac41b9735006739cb0a4658026c5b9a2438170 (by decide)
    [(4, 0), (5, 1), (3, 2), (0, 3), (1, 4), (2, 5)] (by decide +kernel)
theorem small_n14 : orientableGenus (⊤ : SimpleGraph (Fin 14)) ≤ completeGenus 14 :=
  genus_of_table 14 4 0x9610543287cba2043d105ba98761508472d3ca60904307b6182c9d5c30206a5471b8d42a510b9d360c73189400a6d2b5cb0278350c9d1a486c0da1709b4237b6c5d90208a316a5bc4d80107929d74ac3b150068a8d639c270450b971db28ca65340 (by decide)
    [(13, 2), (11, 4), (9, 5), (4, 6), (2, 9), (6, 9), (9, 11), (5, 13)] (by decide +kernel)
theorem small_n16 : orientableGenus (⊤ : SimpleGraph (Fin 16)) ≤ completeGenus 16 :=
  genus_of_table 16 5 0x186572c0c43521110ea580a2235474bd88004663280408d892a1cb79c02415201804b091ed538c753c88008e13006e625a5025c378026214e26ad0c29d0d1380058c860b14f390cf605a072843281690a040495cf02daa21983701e13a08d1014c48cab634ee019e3504095a04412d8669cae1a400429e16854b2b0c40090703d2e1b0095116569c2f301c8209674246a7b0c07140d48c2a33d02639653b480 (by decide)
    [] (by decide +kernel)
theorem small_n18 : orientableGenus (⊤ : SimpleGraph (Fin 18)) ≤ completeGenus 18 :=
  genus_of_table 18 5 0x284641dcd611e5082034ac6052de9244a1008e6431cd3b401009103386c52571291614018381449245aa01de6502050382f245631312831d2233480182058a96173ce803871394080bc49341846aa0f29226000eb685c81246c0b0881c4c20014f834ee595a35bc40511c009d9129a0961622505a919800239eb441c44802f2b162402236c1473242a7218f00e0b01c8d8890b01d2d139ea2c06030591144ec32de16c1244140a039e6624b038d4d7200b880812a1d05912689d8d7894000c8768e0a8ad0c3392f09440 (by decide)
    [(15, 0), (13, 7), (7, 10), (0, 13), (10, 13), (13, 15)] (by decide +kernel)
theorem small_n19 : orientableGenus (⊤ : SimpleGraph (Fin 19)) ≤ completeGenus 19 :=
  genus_of_table 19 5 0x5988f50130704453a1b160c405146e4c90f6802431d905a8204904d444ee648032996f7240040c2c3c0cd5c642215496a2403880b33cac542211906861e203064a2b88b4be001044759a00282292346a439f288026515e024a081b0493b5cd84805491c01c5e712c283316c7c64440da0141c60a8072914b74223389800bda50264628d2a6be0230560039849223020909639e1281409356389ccf184e85b5c0249208b14283cae100c7531b21c50082d210388d0c8a64ad91140e07a9079346c04485429700bcc0725068b04b940643a54f038a06b0e582c2a8bc433212e93480 (by decide)
    [] (by decide +kernel)
theorem small_n20 : orientableGenus (⊤ : SimpleGraph (Fin 20)) ≤ completeGenus 20 :=
  genus_of_table 20 5 0x82f8a56a320f2801ac70ca4400f1814836b1cf5256104c467c00558820399039118e6a66a386409ad491948e6b22013cc88226200ca489ccb9040a4b58e1a4880018282e6132a457c5a72ac671040e9c149021f221a2c228a60b4004ce075886f93911695ee42a47025828cc268100361c0d21932701737c602414617184c1c90b534119bcf00808554d20940c178da0614878adc24c57350208648a403843305ed5814149c5023a4d181112b1f30ba0a692719080648c0861d6f034c96447313c2542dc03aa501310b74e25005ea21ccd04132905c3831e6412202b54b980e9891a7321cf2806c142695480b30d842bced0c450749335a140 (by decide)
    [(16, 1), (1, 7), (7, 15), (18, 16), (15, 18)] (by decide +kernel)
theorem small_n21 : orientableGenus (⊤ : SimpleGraph (Fin 21)) ≤ completeGenus 21 :=
  genus_of_table 21 5 0x404e65a93318a402919183dcd081283996a01062a3cae6b23092400290620a1cd9c60f3996aa30824002d38cd072a745c80963ca309d60030c253da99d0922a22e11cc1500b15d12e6026d1c888804ab5012024274436277b0521980453d25400669d0ec82dd10c8451d04e410e07ac123442a6c1337b8668b24550201225a29d0e0439a24ae1191180794680067431db2a0d0a7c027881c4118a09ad938b2420a5cf01a0068d4b214f48c0ae94cc86880b081944a8647c1e46364059e212a9c09d10910ce68806e9be8d41052482015b1465c2851366e430e30c920781515a9eda102c9c8f130810401c54a92e9b283044b23416143ce0692406c271a08a9231e850cee3016864c8f3c2890946b53a2233640 (by decide)
    [(1, 0), (19, 1), (18, 12), (0, 18), (20, 19), (12, 20)] (by decide +kernel)
theorem small_n22 : orientableGenus (⊤ : SimpleGraph (Fin 22)) ≤ completeGenus 22 :=
  genus_of_table 22 5 0x3c0c946017366b52507314831500070613a89f26b16a4a0e6290715c011735945250731483104127d62c1026a0981538dab2bc8e4269080255051332ade61314470da7405f1a02a052264748a15a46d130c7a34265d4093cc708900a4098e915b3890ab60106009f01c9270d2aa62e091929501cb30b9e28a0c054a4a7d1021c6a0312606b83039569526a811e30a04051ce4c681e6239286c0ef30034a80829c56c938a341d82799c59029500c3382971690e658c2e2b491952a01026f4aa0c3154b101a460e11a540194dc84bca44b9419306b13e14a80119b4e820d076a4115894173e9504a1361862394cc44a0a0a40d752a08be6b104ca215678bd204498da541074c2e2cd23228d07a2478ad94a800d7488f022634958d3c4d052e9500a751b6923ac4823986815e950620 (by decide)
    [(11, 2), (17, 11), (14, 12), (15, 14), (2, 15), (12, 17)] (by decide +kernel)
theorem small_n23 : orientableGenus (⊤ : SimpleGraph (Fin 23)) ≤ completeGenus 23 :=
  genus_of_table 23 5 0xcab35268732ca4189e08c10e6b26013e891a0cb500a43c82d6461673e40858cb525071040520d919d5cd9586011295080af7359181ccb525143d6c04080520dac8c02e5a933798a321d20731aa342d592e809bc2811053321606c589a3ec372825a82473cecb08d4064229a3aa269804416420054681d208bd88a36d592ca3990250256e7990085627a32c39288298085429ed72ce0b5606a4662924616360329e33249c003d484d822a1ab163c4469a131c9002b927ad801a2e117047262df3118e02350aad8a0a0ded04432129d33acc0ab2898588572185acc16825b132960112817c86d7448064cb27a0305a54010e87ad96a431d620475a492204de03b4d08a9278b69618055749012ce003316f4c0d465511114336cac0239e059d48a2e51054f60907363cc54b5c0542a6538f02ca960105388d6f431a0499696bca22569650c338490e3c580 (by decide)
    [(17, 1), (18, 2), (1, 16), (2, 17), (16, 18)] (by decide +kernel)
theorem small_n24 : orientableGenus (⊤ : SimpleGraph (Fin 24)) ≤ completeGenus 24 :=
  genus_of_table 24 5 0x12071182388153b51055b24e7b5355806f30640140a98d66722a976b9880280272d17285e44c29230cf3b31b1515200b467b100e121f3bae069562c62488001a235465504ee95a2f5de902c5033808c0ae82aa4066ddf072ad37ac012d80a6a66361c9543852a42e6ab945010404b1126c4c3a1d61bcdf61d1a9216e1022273320b14eaa05a4e20a6c40cd6000f092e2f505b4496b710c3289deba940605d50726cc9a09430440bc16e55080416c97b6758c8e33de461bac542a1104eac03c890d04d69ad758a1521d2f7025489583402610b175b29cfa0cc8234179c01111cb24822aa54ed74c4b78d80b4ae5804c4a20b04cd4663641bb8510547623c0b94ce47a0095c597a59a180142a8dc5435f665e74909ca81824a800b3c469b1d8eac5329dc2d2bd601d10051a02854d16d188bcac0991ca288270256f9be8b830b13daf50c86d491c03010a8c9d353e8481ab6182e26212d2ac07742ed926b31bd74388b60c4c861140 (by decide)
    [] (by decide +kernel)
theorem small_n25 : orientableGenus (⊤ : SimpleGraph (Fin 25)) ≤ completeGenus 25 :=
  genus_of_table 25 5 0x9ca80104a41ded57c60e6b0c83ad49702ab9e1a0289e331ed49452a0b20823540bb2580888889666aae907240379d964830ea0c0121e17921ea989ab3163549e40bc5d340cd6235702882a7b018bd166802c76caa54286c0bc910270e15913555e0a1987b91c928c115c041c354768245301e9a3070404535e1d525ae911988a11608966e03cea0caf86d8755b82819e70501a491851a240cb62f52a3059c42b232e079c6055a4d85689118f2c11500586e3022928995a4df742c261d3024bdb52c1000ac9375ed2880ea155034d8a68e2415026d05de4a38ec804b739175c2209a01809445668e6f3380625ae353f0712e74702b00c9856c5040b92f65d54ae04db4000314679466b1ac0db45d74cd9808aaf20114299509158a136b09596076221b9c6044c944be30604ed4cdc0b29f2b8cc4c0168ad05003dcb330526c6a92d2d840ce0506f37b4517290c0d170bd4932e0e930240b4df02980345d414d30773575246c0932448bca8124f69816dc1aec554707029488e0121eab32a4243309b39f72cda0 (by decide)
    [(3, 0), (4, 1), (5, 2), (1, 3), (2, 4), (0, 5)] (by decide +kernel)
theorem small_n26 : orientableGenus (⊤ : SimpleGraph (Fin 26)) ≤ completeGenus 26 :=
  genus_of_table 26 5 0x50831040b52507316728c1ee6b2f6ae18052507314831040bbdab49ca307b9b91ac0da10269a2ac8a618559c07e6472884a40193180b23d2f00bf09ab56ecc4c40a5e705e42592269d86076114629b981408ab8c0b442a1c0b22096dc1e774b32f59e346941580122791c30a99834ac8be5461c26c2028f5a02ecb4404df058d4f6495a27cae304dca382b960568b6090a19045b02e8d840935262d337028f5c0df338caab81b0a8411622449e6cb49a98138c2391365b1f4002176c472cd5482cf01286c61a2aabba6b03c0c80a39a24e496080754a23d1366c940c2eef0c33341871933058a72f3dcd37280800c82852a1b36374e090465c6b164d600eb10c2f9d01585988c0de7cb4b52469701941101d29adf585cf8138d96128354ec02a4015b6327504fb1b01697371ce299540442c0a641b3905d52e00c266c27c111a006752d376483103684c2ee3cd6ce79e13008c9522f1a020b64c78558593d5ae33e4009509b43335bd5790b09a8506a31a57440021eaf0664a726d10e11431cb3bb08d80163a3a6bcc52d45600c1c4531256b8d8f02a6d3495982187a3d78484851c6b615dc0 (by decide)
    [(12, 0), (20, 0), (24, 12), (25, 20), (0, 24), (25, 24), (0, 25), (24, 25)] (by decide +kernel)
theorem small_n28 : orientableGenus (⊤ : SimpleGraph (Fin 28)) ≤ completeGenus 28 :=
  genus_of_table 28 5 0x38ad89d09651e1ae0d9502f0d48829ac7638284641b742e6e06f25c24d67d6230c942634131adfab1d52a19d825d05a87701022972d8090945cd5a98cf74b8ec72201a784d04d14b044322636c4407a9d8556bce6cb805022695020f88efa59d82ccaa1d91cd2e286798f24240d74056cab4b0e23b01474612f3965ecd04801dd27b22b0897629830e329ab1c70e5e40700ac86d65b7c09a0a8d7a152c30a17a2b1b680353b011d39e3cad25b4c88b942fb4d2bd3000db7068668e11d4825643458807564c56560368372bf13a09a938f7189ea3353795a70a01660b11d79402c4345ad41bb11664c29174823235474b65e059d81c5751392817cdc5164161ac0c4ed0ab9a129df798347803a5420500a89465c7474d8af14adac3d80b9a9198d4706c292ba196a2a458635cddc2358b3848896834040e8fc30fba2810de2d1096a493ce3430193685375d6dacd267eaee8009b1c4ad11d60c3321952cab6e482bb30a3cc3d0ae4605aa02578046756a5c1203432ed8fbac4894cf8882b654334cb11400cca1134b75a013c64dbcc1baa5f82e1679985548479552cf0361165e40d6d0e092ea6c8b3da002c25757198f852d106747200764b228968e60ddeadd0ab736758031980cc2aa1763c72d2828e4ea6456192dbc1753c450ece6ab61861133a23321daeb8e9c0 (by decide)
    [] (by decide +kernel)
theorem small_n36 : orientableGenus (⊤ : SimpleGraph (Fin 36)) ≤ completeGenus 36 :=
  genus_of_table 36 6 0x1865d4452094a26c750368419c3a10532de3d508031080d5ca7d66805d871010745b8631930990c504d80048a74e51520b3df31625e4190165db3c31848e08854816024c031f21a25c35d50728e78b55114f6005568ce0810e27e111a01731220b7876516d071318935d29404439701456235600285e8036488cb68729d1984133db48544c7093000cd5804d484754806075f0983e22991897055d148e8da1102db80b2023150124d71941c07dc78158e84960545b12341a3626433ca49f28704b5006805854c621e6dd0d53604571108c988f64c85808e65a78918029301c21511214776388250c7d05833cd4613982e05c15633143c419b88041175f1d72ce48908564d0d360178a22158081c85488b4ce0c58cd00f41c78658a5da44111830249b01d24781521f8a04e129234210930038f6dd1556966500035cb05e8c871119f5070e17d280968c05444b00d3a37040195583c80962867621db40579300281e69f4592c34d028030d89b2486145ce1c155215c8468cf11d28805f7597906230923c900b3215111d74d634601c6846e01623835c91c079c61d3e088168e44028b21340659254c1426d90e37c484d39644621d6d770a7e101935000910748f1556942cc06360289e0e06cd55014772359125e80860c3c028319a3845194df2c08970617427db00a0c82cd1d83c465d41585a0067a306015259424231370e89719e8c82421ca3195ce0d870f52054015d8807c46964d104b49b3612c57621d104625f6163425db39365400472121e0e055240029a8cc44a11c84640015279754c0568cd0984c00db80774b7d468f2096621102436e014f20c69d5942c05627015d20028df1a129e4d93874581c33d10a37c43a12d97154ca21415b01668006279780975260d19034608e40189e0d380a61b5122477448c855900084f59f45c69730508c14134f02174649f2578d369181c0e21d46002043957906d958b7012c400c38881015a7915a24991df6c28464d700a0cd51d3e361574734f4988556450463108917d67a02c36d338970009710a0146a361c18c39a5e051510014b3e141e6dd7ca0a348d4620015832484d94d76c52cd6567dd50320428e80f42371e24189a3188400150911d27925a310a31854e7130870c935f2cf89b75102165a5e000850140651d69588324b5de35b48118244c60a3a18dc4088056567c01d300f59371952109128b74c8da0050507d724d8226cf1ce11855e00648825549b61380140f29c2e264810019e59131f8633873435d474015a3d151a8d749f0083896ca8581c334575540b7a089918c0964dc00420e41366259a7821cd4632605c684c11c50f29d7c36052c15526c0 (by decide)
    [] (by decide +kernel)
theorem small_n37 : orientableGenus (⊤ : SimpleGraph (Fin 37)) ≤ completeGenus 37 :=
  genus_of_table 37 6 0x88d3a330b2892071851030810103d85d65544d246181f79d71b6998009010103ce34c2ca2481c61440c289f79d71b6996175955134918634000810173ce34c2ca2481c61440d45959134918607de75c6da6582002400d669381941e49435855c1dd10a9022cf04c19b5df4458a33879087000956527d83dd45330d51b1970c940128e00b15a59e8448a318f1c56c005461179739c8522d64da8cc08890024d40a11955d8038853866446800135e175605b81129548d8cb88791020c3c90d851c7c210d1516036404125a071531a7e12540628ca00690f1cb3880974db7833044e15c26003d155f6d42d97a021d0228c940590e18a34705649a08b0c74a05815c03a151e69329875f65c4228c83c490d14930601544128278645f5405803604dd65225772161b3e28c738390c1082c541400905b74585e51054031f49c6112164e05da3a28c634290b0c72843d020055a70481d4cf5002de45b5e11ce49f5993628c530190a0862433c77864196c37dc48e4c029d85a5a008d4545583228c42c090904520e18f7c54d868279b44d48025c81954704c85d5172e28c329090800434539478449764175a84c44021b7d80c600b81c4d62a28c224f90740c1105d374345660071934b8401da78f08580a7db4952628c120e9062c331d5927028555d06d87ca80019914e0443c979a4542228c01cd90a08b61c5516c181458f6977897c016410d0033887598531e28d018c2412845db5216807d354e6567487802e40cc4023477188121a28cf1527e368d20a70b3816e48040226423005187854460c958f4e155774745e74b6631c96ca3406a488340c6011804d77c484508854e4a051672175c00a6231886893106648823cb5db14049678380404750d45f4d589c6d65094231476482cf6245c138a81a1004557427c30064cc85e49f6da2553c85a310660728e5e48803514d90c085470178240548b81d79a64c2143875630c55c624d5a48907214980808136c07413c444a7dd6583cb1d334652308458520c56489e6e04570407d26907003838497185e238a1923054e30435441cb52421d69f85600079164f6d034281b5d69223491512c44a300250318a4df1dc65e81540076160e68f3016965529223081212834634014c214901e19b61d7d43c07205cd64e2d95542119222c70e02428633c048110a41d15a5dc7933806df58c60d6144c31e192228609f2018233904403093dc11959b75234069e54b5d74d24021a092224505e1c07e334f8562c839b0d855a71130065d50a5924603c115f92220401d1907a330e25528735a0975196e12c061c4d546135f38011e9221c341c14f7632d22142463190564d86a02805db52180a31e3500dd9221823db10e7236911d32052d801549765f24059381f8c92dd30f09c92214139a0cd6d56611921c429741445661e200 (by decide)
    [(30, 1), (1, 13), (34, 23), (13, 30), (23, 30), (30, 34)] (by decide +kernel)
theorem small_n38 : orientableGenus (⊤ : SimpleGraph (Fin 38)) ≤ completeGenus 38 :=
  genus_of_table 38 6 0x338d30b28920718512408101140f4d28e28607de75c6da6585d65542800c20404503ce34c2e52481c614481f79d71b6996175955134a38a13c201744969572085605264461f7467803253946c31cd2d088a9054c838114059021951b7e05408d80d779c1dd44b94d4da08630a3e12641123406c40153c761369e7d44625c259d8c67102a531264114b24e80890331171a0c050e19749975e4d08560550a215b3c994b8d800428835f1e42d051b6420133455a361c7523e054090184468e2252a25d10c91cc78628f45369804048c1158976dc8ce7d41640200d93479498564022062dd24e4d04995c00232c352159a6e235e7049117c260c1a522054f04714a20d7523e361644088a09381565a84c25b0e441e0572c59477d43801841cc2dc8ce89755002124149f5186600c868290f74058a12519e4cd44518b7ca6e23615943c08080237935d81021d906439c45524394575231014a5de25a84c8154ce01f1d189d4963c304660090d6d05080a511c8cb1095567486602df51234078642172328e08015746431a3d31c19436e20c889455c1d87ca7938cc01d14f81b84934144459090b64e48602509a0876a14d46c65de25d4a22c070439f66020c0100d53e42983631519410467998124da15674872384a01b0cd0187c72d13c250e9095cc88442500531d61f8d264455c1db8a02406829515de18a40e0533642162e10cf44404b7177a28d80d46c66a17c80193a541674524f34048c90754a80240360029b59d8625c24da15981e1c004d94f55c10838c4632e419425f51f84f5e41a339d04958b34231094700a65310801870388579a6e04954de1a039690588d70021528c04b3e55002584831d15db0a111d65a7e349d9457cd56412131b4475092c028e8930085e308641668180371865e8dc36511e31490380b69019320a4497614801d688114f55901f09b5d889b20c94374b4e409f2993c54872505dc82300656100439461178169685a3c72e509c29290178960e1231885566df8801548110cd4d741d0198191ce18a9416c98e401d21734388561455a7a10044df40231258f7117d810634526501a22291170758c0a14174d465d8000d278f04b8d539b79780314c10895164786441b1952c168f5924d871f0028dd3802a250d75601f0842c31e54181a090f68550a3193958d25db78006270d4498537152517810ca08694f5c57e439911348b60d5228d669d00085b3102206d448841d00224116539611e90d6037e329731386255970046068b3c76930a31cf71104800494d54376431719e88958b4a085461b0107d928e65258188639b4001d10e531409c90b3457612152a37e04d76803de60962329502114d68f44640294b4c16e420c11c80750989e7d259900e7575e290951180431939014f06529201a5872c36df19322175e8d560035c5a166421341f0cb60d3c43809498d16d518a09a78548781c76251700c56041890748f78229730e0cd4652222da50524165d12319f6dc853580 (by decide)
    [(37, 3), (36, 10), (3, 24), (10, 24), (24, 36), (37, 36), (24, 37), (36, 37)] (by decide +kernel)
theorem small_n40 : orientableGenus (⊤ : SimpleGraph (Fin 40)) ≤ completeGenus 40 :=
  genus_of_table 40 6 0x1919a3c470d09581b1de5a345332685d6012d00c016489f29250e2095e550060564e0db30195f6869d589048b8e071700a3c224492179345d34721601d01711834268b2a47991665213d10e27db5894ce04856382749070c1872897005835cc0594138e760495d80e1c285e69521234019489f9913db2c561321b0150962c034f4a29970e471f2460609d950744c1057617a540e68a25748768050154a78c3918655828db2c81407e661d1904c311c82790f3594c859119901d0146a72cd4209150623ca1c425e9577056120836df9a338c7521d540560070985998a30f7e350010e4c60c89e459b2d744109a7a588d21c44650f11701b2606254cb39e89d6833521421e68d530a5900016679216876d015d3835807087d791228d9e151908c44404696280b4d53c90189a34849961cc82752201e0214597032d86cf1a44138ca5e57c938220d05515a8510e55462df99d5c09c981061b08a91a3858cf4a24d665e20d04730050472040291414a7a54d602621f3d768156364d1223918520d89c730018b25d91b7cf0637444e701254094778e59945489830384d4207025e618b2452889a369e38089c0d26094540241a73557d07615cb0a030f1db0569452881134658999cd2616c25172107408c598c39e3dc8162817cb4866805641131c305092162630881a2dd5873dc02212528d9ce6df55301e0911592548c34866403e381794b1df90a71518e6c08439d332635a79448914140460876209179824e89f5a42860a34db50535a02022648b94c66775140400f0d71dc8411675c83617958d37c189269d10c6404079512a42d899c00f0c93825866e058635c9899d164738b75f0023126de0056948581088978d590a4209410cf19514c6e52264189cd29c78904b45a5801197605c31e13a25234cf7e40025c55042da90794f6663136e720029081500361c7d608604d85d89239e8c939611d0ca6631a43d894b49a98725315f5000976de54120032072144d9e28cd5437024d888548e5e429166518800479d00159a9d484724b7db81032612231409b0525e11d13568d34189057490e770001566696018829e69f3cb80384b74168045610640c56248f5e395c20299b0095182a47c51d39d978e55f0a029c01925088314f2d48513965e46c706568021d3538de1064a66273d47817d36c960856108438a76040d7168da18091900798c4a29c31519571ce76701e49a2173148010cd4dc7cf19b5626452636005a52d186608442408b3a64e73de74421a04372114a9468980151d231f80d0106645a36d74540c128d95298e9dc14764009b8044e43215c950644b79f7403d88d589a5906c20133244653668c419824169f0d278b81621d1502a73dc00e5e252165595a04948b8d090c4620c55c80197829a729f5477043d350e6c035685d8182e46402112a23e30508421161c96274a599379419b0ce5dd35a00c56071f88a8d824741384e9803e00435462173519254a774568279670c6402d47db3614e25c818f4a05a524e7c009414704c42391199c1196a755b2d800a75e7cc8128561c539119590835e2417446002cf8a34256c39d999468a5c04dc41e2df46054610d0c55231cc9c801c09724a3a188f91a6e66257594d601230f9ca7907d41436c211d8862e61c96415884cd8213a345a95791c612540 (by decide)
    [] (by decide +kernel)
theorem small_n3 : orientableGenus (⊤ : SimpleGraph (Fin 3)) ≤ completeGenus 3 :=
  genus_of_table 3 2 0x1098 (by decide)
    [] (by decide +kernel)
theorem small_n4 : orientableGenus (⊤ : SimpleGraph (Fin 4)) ≤ completeGenus 4 :=
  genus_of_table 4 3 0x420194032d0 (by decide)
    [] (by decide +kernel)
theorem small_n5 : orientableGenus (⊤ : SimpleGraph (Fin 5)) ≤ completeGenus 5 :=
  genus_of_table 5 3 0x2c240422065a0218d0 (by decide)
    [(2, 0), (3, 0), (3, 1), (1, 2), (4, 2), (0, 3), (2, 3), (0, 4)] (by decide +kernel)
theorem small_n6 : orientableGenus (⊤ : SimpleGraph (Fin 6)) ≤ completeGenus 6 :=
  genus_of_table 6 3 0xa10d83421418a0a198d014bb10 (by decide)
    [(4, 0), (5, 1), (3, 2), (0, 3), (1, 4), (2, 5)] (by decide +kernel)
theorem small_n7 : orientableGenus (⊤ : SimpleGraph (Fin 7)) ≤ completeGenus 7 :=
  genus_of_table 7 3 0x621a885988c0356ab0108868cd6620b0d598 (by decide)
    [] (by decide +kernel)
theorem small_n9 : orientableGenus (⊤ : SimpleGraph (Fin 9)) ≤ completeGenus 9 :=
  genus_of_table 9 4 0x2716534400631528350120847287004361021307685148250076614875003435068702763482150 (by decide)
    [(4, 2), (7, 4), (7, 5), (2, 7), (8, 7), (5, 8)] (by decide +kernel)
end SymCert
namespace SymCert
theorem small_upto (n : ℕ) (h0 : 3 ≤ n) (h1 : n ≤ 62) :
    orientableGenus (⊤ : SimpleGraph (Fin n)) ≤ completeGenus n := by
  interval_cases n
  · exact small_n3
  · exact small_n4
  · exact small_n5
  · exact small_n6
  · exact small_n7
  · exact small_n8
  · exact small_n9
  · exact small_n10
  · exact small_n11
  · exact small_n12
  · exact small_n13
  · exact small_n14
  · exact small_v0 1 (by decide) (by decide)
  · exact small_n16
  · exact small_v2 1 (by decide) (by decide)
  · exact small_n18
  · exact small_n19
  · exact small_n20
  · exact small_n21
  · exact small_n22
  · exact small_n23
  · exact small_n24
  · exact small_n25
  · exact small_n26
  · exact small_v0 2 (by decide) (by decide)
  · exact small_n28
  · exact small_v2 2 (by decide) (by decide)
  · exact small_v3 2 (by decide) (by decide)
  · exact small_v4 2 (by decide) (by decide)
  · exact small_v5 2 (by decide) (by decide)
  · exact small_v6 2 (by decide) (by decide)
  · exact small_v7 2 (by decide) (by decide)
  · exact small_v8 2 (by decide) (by decide)
  · exact small_n36
  · exact small_n37
  · exact small_n38
  · exact small_v0 3 (by decide) (by decide)
  · exact small_n40
  · exact small_v2 3 (by decide) (by decide)
  · exact small_v3 3 (by decide) (by decide)
  · exact small_v4 3 (by decide) (by decide)
  · exact small_v5 3 (by decide) (by decide)
  · exact small_v6 3 (by decide) (by decide)
  · exact small_v7 3 (by decide) (by decide)
  · exact small_v8 3 (by decide) (by decide)
  · exact small_v9 3 (by decide) (by decide)
  · exact small_v10 3 (by decide) (by decide)
  · exact small_v11 3 (by decide) (by decide)
  · exact small_v0 4 (by decide) (by decide)
  · exact small_v13 3 (by decide) (by decide)
  · exact small_v2 4 (by decide) (by decide)
  · exact small_v3 4 (by decide) (by decide)
  · exact small_v4 4 (by decide) (by decide)
  · exact small_v5 4 (by decide) (by decide)
  · exact small_v6 4 (by decide) (by decide)
  · exact small_v7 4 (by decide) (by decide)
  · exact small_v8 4 (by decide) (by decide)
  · exact small_v9 4 (by decide) (by decide)
  · exact small_v10 4 (by decide) (by decide)
  · exact small_v11 4 (by decide) (by decide)
end SymCert

namespace RYSpec
open OMA.S_mo_106746
theorem genus_two : orientableGenus (⊤ : SimpleGraph (Fin 2)) ≤ completeGenus 2 := by
  let G : SimpleGraph (Fin 2) := ⊤
  let d0 : G.Dart := ⟨(0, 1), by simp [G]⟩
  let d1 : G.Dart := ⟨(1, 0), by simp [G]⟩
  have h2 : ∀ x y : Fin 2, x ≠ y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by decide
  have hd : ∀ d : G.Dart, d = d0 ∨ d = d1 := by
    intro d
    have h : d.fst ≠ d.snd := d.adj.ne
    rcases h2 _ _ h with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl (SimpleGraph.Dart.ext _ _ (Prod.ext a b))
    · exact .inr (SimpleGraph.Dart.ext _ _ (Prod.ext a b))
  have hne : d0 ≠ d1 := fun h => by
    have := congrArg (fun d : G.Dart => d.fst) h
    simp [d0, d1] at this
  have hs : d0.symm = d1 := rfl
  have hs' : d1.symm = d0 := rfl
  have hc : Nat.card G.Dart = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨d0, d1, hne, ?_⟩
    ext d; simpa using hd d
  have hrot : isRotation G 1 := by
    intro d e
    rw [Equiv.Perm.sameCycle_one]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    rcases hd d with rfl | rfl <;> rcases hd e with rfl | rfl <;> simp_all [d0, d1]
  have hf : faces G 1 = 1 := by
    unfold faces
    rw [one_mul, Nat.card_eq_one_iff_unique]
    have key : ∀ d, (reverseDart G).SameCycle d0 d := by
      intro d
      rcases hd d with rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, rfl⟩
    refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ d0⟩⟩
    induction a using Quotient.inductionOn with | _ a => ?_
    induction b using Quotient.inductionOn with | _ b => ?_
    exact Quotient.sound ((key a).symm.trans (key b))
  show orientableGenus G ≤ _
  unfold orientableGenus
  rw [if_neg (by rw [hc]; norm_num)]
  exact (Nat.sInf_le (show 0 ∈ {g : ℕ | ∃ r : Equiv.Perm G.Dart, isRotation G r ∧
    2 + Nat.card G.Dart / 2 = 2*g + Nat.card (Fin 2) + faces G r} from
    ⟨1, hrot, by rw [hc, hf]; simp⟩)).trans (Nat.zero_le _)
end RYSpec

theorem RYFam.genus_12s3 (s : ℕ) (hs : 1 ≤ s) :
    OMA.S_mo_106746.orientableGenus (⊤ : SimpleGraph (Fin (12*s+3))) ≤
      OMA.S_mo_106746.completeGenus (12*s+3) := by
  obtain ⟨h1, h2, h3, h4⟩ := RYFam.N0_all s hs
  refine genus_of_next (V := RYFam.Letter s) (12*s+3) (RYFam.N0_card s) (by omega) (RYFam.N0 s) ∅ h1 h2 h3
    (fun u v h _ => h4 u v h) (by simp) ?_
  have := RYFam.N0_count s hs
  simpa using this
namespace RYSpec
open OMA.S_mo_106746
theorem ringel_youngs_upper (n : ℕ) (hn : 2 ≤ n) :
    orientableGenus (⊤ : SimpleGraph (Fin n)) ≤ completeGenus n := by
  by_cases h51 : n ≤ 51
  · rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      exact genus_two
    · exact SymCert.small_upto n h (by omega)
  · obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 12 ∧ n = 12*s+3+r :=
      ⟨(n-3)/12, (n-3)%12, Nat.mod_lt _ (by norm_num), by omega⟩
    have hs : 4 ≤ s := by omega
    clear h51 hn
    interval_cases r
    · exact RYFam.genus_12s3 s (by omega)
    · obtain ⟨t, rfl⟩ : ∃ t, s = t+1 := ⟨s-1, by omega⟩
      rw [show 12*(t+1)+3+1 = 12*t+3+13 by ring]
      rcases Nat.lt_or_ge t 15 with h | h
      · exact SymCert.small_v13 t (by omega) (by omega)
      · exact large13 t (by omega)
    · rcases Nat.lt_or_ge s 11 with h | h
      · exact SymCert.small_v2 s (by omega) (by omega)
      · exact large2 s (by omega)
    · rcases Nat.lt_or_ge s 13 with h | h
      · exact SymCert.small_v3 s (by omega) (by omega)
      · exact large3 s (by omega)
    · rcases Nat.lt_or_ge s 13 with h | h
      · exact SymCert.small_v4 s (by omega) (by omega)
      · exact large4 s (by omega)
    · rcases Nat.lt_or_ge s 13 with h | h
      · exact SymCert.small_v5 s (by omega) (by omega)
      · exact large5 s (by omega)
    · rcases Nat.lt_or_ge s 13 with h | h
      · exact SymCert.small_v6 s (by omega) (by omega)
      · exact large6 s (by omega)
    · rcases Nat.lt_or_ge s 13 with h | h
      · exact SymCert.small_v7 s (by omega) (by omega)
      · exact large7 s (by omega)
    · rcases Nat.lt_or_ge s 13 with h | h
      · exact SymCert.small_v8 s (by omega) (by omega)
      · exact large8 s (by omega)
    · rcases Nat.lt_or_ge s 15 with h | h
      · exact SymCert.small_v9 s (by omega) (by omega)
      · exact large9 s (by omega)
    · rcases Nat.lt_or_ge s 15 with h | h
      · exact SymCert.small_v10 s (by omega) (by omega)
      · exact large10 s (by omega)
    · rcases Nat.lt_or_ge s 15 with h | h
      · exact SymCert.small_v11 s (by omega) (by omega)
      · exact large11 s (by omega)
end RYSpec
theorem OMA.solution : type_of% @OMA.S_mo_106746.main := by
  have five : OMA.R_mo_106746_R1.H1 := JH.solH1
  have euler : OMA.R_mo_106746_R1.H2 := JH.solH2
  have glue : OMA.R_mo_106746_R1.H3 := JH.solH3
  have complete : OMA.R_mo_106746_R1.H4 := RYSpec.ringel_youngs_upper
  exact OMA.R_mo_106746_R1.main five euler glue complete
