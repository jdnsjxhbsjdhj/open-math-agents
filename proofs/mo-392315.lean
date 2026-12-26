import OMAStatements.S_mo_392315

open OMA.S_mo_392315 TensorProduct

namespace OMA.P392315

universe u v w

section Bound

variable {k : Type v} [Field k] {S : Type u}

theorem comul_single' (s : S) (a : k) : Coalgebra.comul (R := k) (Finsupp.single s a : S →₀ k) =
    (Finsupp.single s 1) ⊗ₜ[k] (Finsupp.single s a) := by
  rw [Finsupp.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
  rfl

/-- evaluation of the first factor -/
noncomputable def ev (s : S) : (S →₀ k) ⊗[k] (S →₀ k) →ₗ[k] (S →₀ k) :=
  (TensorProduct.lid k (S →₀ k)).toLinearMap ∘ₗ LinearMap.rTensor (S →₀ k) (Finsupp.lapply s)

theorem ev_tmul (s : S) (a b : S →₀ k) : ev s (a ⊗ₜ[k] b) = a s • b := by simp [ev]

theorem ev_comul (s : S) (x : S →₀ k) : ev s (Coalgebra.comul (R := k) x) = Finsupp.single s (x s) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.add_apply, Finsupp.single_add]
  | single t a =>
    rw [comul_single', ev_tmul, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp
    · simp [Finsupp.single_apply, h]

theorem card_support_le {ι : Type w} (x : S →₀ k) (t : Finset ι) (a b : ι → S →₀ k)
    (h : Coalgebra.comul (R := k) x = ∑ i ∈ t, a i ⊗ₜ[k] b i) : x.support.card ≤ t.card := by
  classical
  have hmem : ∀ s ∈ x.support, (Finsupp.single s 1 : S →₀ k) ∈ Submodule.span k ((t.image b : Finset (S →₀ k)) : Set (S →₀ k)) := by
    intro s hs
    have hs' : x s ≠ 0 := Finsupp.mem_support_iff.mp hs
    have e : (Finsupp.single s 1 : S →₀ k) = (x s)⁻¹ • ∑ i ∈ t, a i s • b i := by
      have := ev_comul s x
      rw [h, map_sum] at this
      simp only [ev_tmul] at this
      rw [this, Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hs']
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    simpa using ⟨i, hi, rfl⟩
  set W := Submodule.span k ((t.image b : Finset (S →₀ k)) : Set (S →₀ k)) with hW
  have hli : LinearIndependent k (fun s : x.support => (⟨Finsupp.single (s : S) 1, hmem s s.2⟩ : W)) := by
    refine LinearIndependent.of_comp W.subtype ?_
    exact (Finsupp.linearIndependent_single_one k S).comp _ Subtype.val_injective
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at h1
  exact h1.trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)

end Bound

section Separate

variable {k : Type v} [Field k]

theorem separate {I : Type u} {S : ℕ → Type w} (π : ∀ n, I → S n) (hm : ∀ n a b, π (n + 1) a = π (n + 1) b → π n a = π n b)
    (hs : ∀ a b, (∀ n, π n a = π n b) → a = b) (y y' : I →₀ k)
    (h : ∀ n, Finsupp.mapDomain (π n) y = Finsupp.mapDomain (π n) y') : y = y' := by
  classical
  have mono : ∀ n m a b, n ≤ m → π m a = π m b → π n a = π n b := by
    intro n m a b hnm
    induction m, hnm using Nat.le_induction with
    | base => exact id
    | succ m _ ih => exact fun e => ih (hm m a b e)
  have hex : ∀ a b, ∃ n, a ≠ b → π n a ≠ π n b := by
    intro a b
    by_cases hab : a = b
    · exact ⟨0, fun e => absurd hab e⟩
    · by_contra hc
      push Not at hc
      exact hab (hs a b fun n => (hc n).2)
  choose d hd using hex
  let T : Finset I := y.support ∪ y'.support
  let N := (T ×ˢ T).sup fun q => d q.1 q.2
  have hinj : Set.InjOn (π N) (T : Set I) := by
    intro a ha b hb e
    by_contra hab
    have hle : d a b ≤ N := Finset.le_sup (f := fun q : I × I => d q.1 q.2) (b := (a, b)) (Finset.mem_product.mpr ⟨ha, hb⟩)
    exact hd a b hab (mono _ _ _ _ hle e)
  refine Finsupp.mapDomain_injOn (T : Set I) hinj ?_ ?_ (h N)
  · intro a ha; exact Finset.mem_coe.mpr (Finset.mem_union_left _ ha)
  · intro a ha; exact Finset.mem_coe.mpr (Finset.mem_union_right _ ha)

theorem map_nat {I J A B : Type*} (f : I → A) (g : J → B) (w : (I →₀ k) ⊗[k] (J →₀ k)) :
    finsuppTensorFinsupp' k A B (TensorProduct.map (Finsupp.lmapDomain k k f) (Finsupp.lmapDomain k k g) w) =
      Finsupp.mapDomain (Prod.map f g) (finsuppTensorFinsupp' k I J w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, Finsupp.mapDomain_add]
  | tmul a b =>
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hx, hy, Finsupp.mapDomain_add]
    | single i r =>
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy, Finsupp.mapDomain_add]
      | single j t =>
        rw [TensorProduct.map_tmul, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
          Finsupp.mapDomain_single, finsuppTensorFinsupp'_single_tmul_single, finsuppTensorFinsupp'_single_tmul_single,
          Finsupp.mapDomain_single]
        rfl

end Separate

section Threads

variable {S : ℕ → Type u} {p : ∀ n, S (n + 1) → S n}

theorem lim_ext (a b : Lim p) (h : ∀ n, Lim.pr n a = Lim.pr n b) : a = b := Subtype.ext (funext h)

theorem pr_comp (n : ℕ) : p n ∘ (Lim.pr (n + 1) : Lim p → S (n + 1)) = Lim.pr n := funext fun s => s.2 n

/-- transition maps going down -/
def R (p : ∀ n, S (n + 1) → S n) (n m : ℕ) (h : n ≤ m) : S m → S n :=
  Nat.leRecOn (C := fun m => S m → S n) h (fun {j} f => f ∘ p j) id

theorem R_self (n : ℕ) : R p n n le_rfl = id := Nat.leRecOn_self (C := fun m => S m → S n) _

theorem R_succ (n m : ℕ) (h : n ≤ m) : R p n (m + 1) (h.trans (Nat.le_succ m)) = R p n m h ∘ p m :=
  Nat.leRecOn_succ (C := fun m => S m → S n) h _

theorem p_R (n m : ℕ) (h : n + 1 ≤ m) (s : S m) : p n (R p (n + 1) m h s) = R p n m ((Nat.le_succ n).trans h) s := by
  induction m, h using Nat.le_induction with
  | base => rw [R_self, R_succ n n le_rfl, R_self]; rfl
  | succ m hm ih => rw [R_succ (n + 1) m hm, R_succ n m ((Nat.le_succ n).trans hm)]; exact ih _

/-- a thread through a point, from a compatible sequence of lifts -/
theorem thread (N : ℕ) (u : ∀ m, N ≤ m → S m) (hu : ∀ m h, p m (u (m + 1) (h.trans (Nat.le_succ m))) = u m h) :
    ∃ t : Lim p, ∀ m h, Lim.pr m t = u m h := by
  have key : ∀ n m (hnm : n ≤ m) (hn : N ≤ n), R p n m hnm (u m (hn.trans hnm)) = u n hn := by
    intro n m hnm hn
    induction m, hnm using Nat.le_induction with
    | base => rw [R_self]; rfl
    | succ m hm ih => rw [R_succ n m hm, Function.comp, hu m (hn.trans hm), ih]
  refine ⟨⟨fun n => R p n (N + n) (Nat.le_add_left n N) (u (N + n) (Nat.le_add_right N n)), fun n => ?_⟩, fun m h => ?_⟩
  · have e1 := p_R (p := p) n (N + (n + 1)) (Nat.le_add_left (n + 1) N) (u (N + (n + 1)) (Nat.le_add_right N (n + 1)))
    rw [e1]
    have e2 := R_succ (p := p) n (N + n) (Nat.le_add_left n N)
    have e3 := hu (N + n) (Nat.le_add_right N n)
    calc R p n (N + (n + 1)) _ (u (N + (n + 1)) _)
        = (R p n (N + n) (Nat.le_add_left n N) ∘ p (N + n)) (u (N + n + 1) ((Nat.le_add_right N n).trans (Nat.le_succ _))) :=
          congrFun e2 _
      _ = _ := congrArg (R p n (N + n) (Nat.le_add_left n N)) e3
  · exact key m (N + m) (Nat.le_add_left m N) h

variable {k : Type v} [Field k]

theorem bounded_lift (x : ∀ n, S n →₀ k) (hx : ∀ n, Finsupp.mapDomain (p n) (x (n + 1)) = x n) (m : ℕ)
    (hb : ∀ n, (x n).support.card ≤ m) : ∃ y : Lim p →₀ k, ∀ n, Finsupp.mapDomain (Lim.pr n) y = x n := by
  classical
  have hsub : ∀ n, (x n).support ⊆ (x (n + 1)).support.image (p n) := by
    intro n
    conv_lhs => rw [← hx n]
    exact Finsupp.mapDomain_support
  have hmono : Monotone fun n => (x n).support.card :=
    monotone_nat_of_le_succ fun n => (Finset.card_le_card (hsub n)).trans Finset.card_image_le
  -- the cardinals are eventually constant
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → (x n).support.card = (x N).support.card := by
    have hbd : BddAbove (Set.range fun n => (x n).support.card) := ⟨m, by rintro _ ⟨n, rfl⟩; exact hb n⟩
    obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty fun n => (x n).support.card) hbd
    refine ⟨N, fun n hn => le_antisymm ?_ (hmono hn)⟩
    have : (x n).support.card ≤ sSup (Set.range fun n => (x n).support.card) := le_csSup hbd ⟨n, rfl⟩
    exact this.trans hN.ge
  -- it is enough to find y above degree N
  suffices hs : ∃ y : Lim p →₀ k, ∀ n, N ≤ n → Finsupp.mapDomain (Lim.pr n) y = x n by
    obtain ⟨y, hy⟩ := hs
    refine ⟨y, ?_⟩
    have : ∀ d n, N ≤ n + d → Finsupp.mapDomain (Lim.pr n) y = x n := by
      intro d
      induction d with
      | zero => exact fun n h => hy n h
      | succ d ih =>
        intro n h
        rw [← pr_comp n, Finsupp.mapDomain_comp, ih (n + 1) (by omega), hx]
    exact fun n => this N n (Nat.le_add_left N n)
  by_cases h0 : (x N).support.card = 0
  · refine ⟨0, fun n hn => ?_⟩
    have := (hN n hn).trans h0
    rw [Finset.card_eq_zero, Finsupp.support_eq_empty] at this
    rw [this, Finsupp.mapDomain_zero]
  -- lifts on the supports
  have hq : ∀ n, N ≤ n → ∃ q : S n → S (n + 1), Finsupp.mapDomain q (x n) = x (n + 1) ∧
      ∀ s ∈ (x n).support, p n (q s) = s ∧ q s ∈ (x (n + 1)).support := by
    intro n hn
    have hne : (x (n + 1)).support.Nonempty := by
      rw [← Finset.card_pos, hN (n + 1) (by omega)]; omega
    have : Nonempty (S (n + 1)) := ⟨hne.choose⟩
    have hc : (x (n + 1)).support.card = (x n).support.card := by rw [hN (n + 1) (by omega), hN n hn]
    have hci : ((x (n + 1)).support.image (p n)).card = (x (n + 1)).support.card :=
      le_antisymm Finset.card_image_le (hc ▸ Finset.card_le_card (hsub n))
    have hinj : Set.InjOn (p n) ((x (n + 1)).support : Set (S (n + 1))) := Finset.card_image_iff.mp hci
    refine ⟨Function.invFunOn (p n) ((x (n + 1)).support : Set (S (n + 1))), ?_, ?_⟩
    · conv_lhs => rw [← hx n]
      rw [← Finsupp.mapDomain_comp]
      conv_rhs => rw [← Finsupp.mapDomain_id (v := x (n + 1))]
      refine Finsupp.mapDomain_congr fun s hs => ?_
      exact hinj.leftInvOn_invFunOn (Finset.mem_coe.mpr hs)
    · intro s hs
      obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp (hsub n hs)
      have hex : ∃ a ∈ ((x (n + 1)).support : Set (S (n + 1))), p n a = s := ⟨t, ht, hts⟩
      exact ⟨Function.invFunOn_eq hex, Function.invFunOn_mem hex⟩
  choose q q1 q2 using hq
  let U : ∀ m, N ≤ m → S N → S m := fun m h =>
    Nat.leRec (motive := fun m _ => S N → S m) id (fun m h f => q m h ∘ f) h
  have U0 : U N le_rfl = id := Nat.leRec_self (motive := fun m _ => S N → S m) _ _
  have U1 : ∀ m (h : N ≤ m), U (m + 1) (h.trans (Nat.le_succ m)) = q m h ∘ U m h := fun m h =>
    Nat.leRec_succ (motive := fun m _ => S N → S m) _ _ h
  have Us : ∀ s ∈ (x N).support, ∀ m (h : N ≤ m), U m h s ∈ (x m).support := by
    intro s hs m h
    induction m, h using Nat.le_induction with
    | base => rw [U0]; exact hs
    | succ m h ih => rw [U1 m h]; exact (q2 m h _ ih).2
  have Ux : ∀ m (h : N ≤ m), Finsupp.mapDomain (U m h) (x N) = x m := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => rw [U0, Finsupp.mapDomain_id]
    | succ m h ih => rw [U1 m h, Finsupp.mapDomain_comp, ih, q1]
  have hT : ∀ s ∈ (x N).support, ∃ t : Lim p, ∀ m h, Lim.pr m t = U m h s := by
    intro s hs
    refine thread N (fun m h => U m h s) fun m h => ?_
    rw [U1 m h]
    exact (q2 m h _ (Us s hs m h)).1
  have hne : (x N).support.Nonempty := by rw [← Finset.card_pos]; omega
  have : Nonempty (Lim p) := ⟨(hT _ hne.choose_spec).choose⟩
  have hT' : ∀ s, ∃ t : Lim p, s ∈ (x N).support → ∀ m h, Lim.pr m t = U m h s := by
    intro s
    by_cases hs : s ∈ (x N).support
    · exact ⟨(hT s hs).choose, fun _ => (hT s hs).choose_spec⟩
    · exact ⟨this.some, fun h => absurd h hs⟩
  choose T hT using hT'
  refine ⟨Finsupp.mapDomain T (x N), fun n hn => ?_⟩
  rw [← Finsupp.mapDomain_comp, ← Ux n hn]
  exact Finsupp.mapDomain_congr fun s hs => hT s hs n hn

theorem push_comul {A B : Type*} (f : A → B) (y : A →₀ k) :
    TensorProduct.map (Finsupp.lmapDomain k k f) (Finsupp.lmapDomain k k f) (Coalgebra.comul (R := k) y) =
      Coalgebra.comul (R := k) (Finsupp.mapDomain f y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.mapDomain_add, map_add]
  | single s a =>
    rw [comul_single', TensorProduct.map_tmul, Finsupp.mapDomain_single, comul_single', Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single]

theorem push_counit {A B : Type*} (f : A → B) (y : A →₀ k) :
    Coalgebra.counit (R := k) (Finsupp.mapDomain f y) = Coalgebra.counit (R := k) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, hx, hy]
  | single s a => rw [Finsupp.mapDomain_single, Finsupp.counit_single, Finsupp.counit_single]

/-- the coalgebra map induced by a map of sets -/
noncomputable def push {A B : Type*} (f : A → B) : (A →₀ k) →ₗc[k] (B →₀ k) :=
  { Finsupp.lmapDomain k k f with
    counit_comp := LinearMap.ext fun y => push_counit f y
    map_comp_comul := LinearMap.ext fun y => push_comul f y }

theorem inj2 (w w' : (Lim p →₀ k) ⊗[k] (Lim p →₀ k))
    (h : ∀ n, TensorProduct.map (Finsupp.lmapDomain k k (Lim.pr n)) (Finsupp.lmapDomain k k (Lim.pr n)) w =
      TensorProduct.map (Finsupp.lmapDomain k k (Lim.pr n)) (Finsupp.lmapDomain k k (Lim.pr n)) w') : w = w' := by
  apply (finsuppTensorFinsupp' k (Lim p) (Lim p)).injective
  refine separate (S := fun n => S n × S n) (fun n => Prod.map (Lim.pr n) (Lim.pr n)) ?_ ?_ _ _ ?_
  · rintro n ⟨a, a'⟩ ⟨b, b'⟩ e
    simp only [Prod.map_apply, Prod.mk.injEq] at e ⊢
    rw [← pr_comp n]
    exact ⟨congrArg (p n) e.1, congrArg (p n) e.2⟩
  · rintro ⟨a, a'⟩ ⟨b, b'⟩ e
    simp only [Prod.map_apply, Prod.mk.injEq] at e ⊢
    exact ⟨lim_ext _ _ fun n => (e n).1, lim_ext _ _ fun n => (e n).2⟩
  · intro n
    rw [← map_nat, ← map_nat, h]

theorem inj1 (y y' : Lim p →₀ k) (h : ∀ n, Finsupp.mapDomain (Lim.pr n) y = Finsupp.mapDomain (Lim.pr n) y') : y = y' := by
  refine separate (fun n => Lim.pr n) ?_ lim_ext y y' h
  intro n a b e
  rw [← pr_comp n]
  exact congrArg (p n) e

theorem universal {C : Type w} [AddCommGroup C] [Module k C] [Coalgebra k C] (f : ∀ n, C →ₗc[k] (S n →₀ k))
    (hf : ∀ n c, Finsupp.mapDomain (p n) (f (n + 1) c) = f n c) :
    ∃! g : C →ₗc[k] (Lim p →₀ k), ∀ n c, Finsupp.mapDomain (Lim.pr n) (g c) = f n c := by
  have hex : ∀ c, ∃ y : Lim p →₀ k, ∀ n, Finsupp.mapDomain (Lim.pr n) y = f n c := by
    intro c
    obtain ⟨t, ht⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) c)
    refine bounded_lift (fun n => f n c) (fun n => hf n c) t.card fun n => ?_
    refine card_support_le _ t (fun i => f n i.1) (fun i => f n i.2) ?_
    rw [← CoalgHomClass.map_comp_comul_apply (f n) c, ht, map_sum]
    rfl
  choose g hg using hex
  let G : C →ₗ[k] (Lim p →₀ k) :=
    { toFun := g
      map_add' := fun a b => inj1 _ _ fun n => by rw [Finsupp.mapDomain_add, hg, hg, hg, map_add]
      map_smul' := fun r a => inj1 _ _ fun n => by
        rw [hg, RingHom.id_apply, Finsupp.mapDomain_smul, hg, map_smul] }
  have hG : ∀ n, Finsupp.lmapDomain k k (Lim.pr n) ∘ₗ G = (f n : C →ₗ[k] (S n →₀ k)) := fun n =>
    LinearMap.ext fun c => hg c n
  let G' : C →ₗc[k] (Lim p →₀ k) :=
    { G with
      counit_comp := LinearMap.ext fun c => by
        change Coalgebra.counit (R := k) (g c) = _
        rw [← push_counit (Lim.pr 0) (g c), hg, CoalgHomClass.counit_comp_apply]
      map_comp_comul := LinearMap.ext fun c => by
        change TensorProduct.map G G (Coalgebra.comul (R := k) c) = Coalgebra.comul (R := k) (g c)
        refine inj2 _ _ fun n => ?_
        rw [push_comul, hg, ← CoalgHomClass.map_comp_comul_apply (f n) c, ← LinearMap.comp_apply,
          ← TensorProduct.map_comp, hG] }
  refine ⟨G', fun n c => hg c n, fun h hh => ?_⟩
  ext1 c
  exact inj1 _ _ fun n => (hh n c).trans (hg c n).symm

end Threads

section Example

variable (k : Type v) [Field k]

/-- one point of mass 1 at each i < n, and mass -n at n -/
noncomputable def X (n : ℕ) : ℕ →₀ k := (∑ i ∈ Finset.range n, Finsupp.single i 1) + Finsupp.single n (-(n : k))

theorem X_compat (n : ℕ) : Finsupp.mapDomain (fun i => min i n) (X k (n + 1)) = X k n := by
  unfold X
  rw [Finsupp.mapDomain_add, Finset.sum_range_succ, Finsupp.mapDomain_add, Finsupp.mapDomain_finset_sum,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, min_self, min_eq_right (Nat.le_succ n), add_assoc,
    ← Finsupp.single_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finsupp.mapDomain_single, min_eq_left (Finset.mem_range.mp hi).le]
  · congr 1; push_cast; ring

theorem X_card (n : ℕ) : n ≤ (X k n).support.card := by
  have : Finset.range n ⊆ (X k n).support := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [Finsupp.mem_support_iff, X, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_apply, if_neg (by omega),
      Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [Finsupp.single_apply, if_neg hj])]
    simp
  simpa using Finset.card_le_card this

end Example

theorem bounded_of_lift {k : Type v} [Field k] {S : ℕ → Type u} {p : ∀ n, S (n + 1) → S n} {x : ∀ n, S n →₀ k}
    (y : Lim p →₀ k) (h : ∀ n, Finsupp.mapDomain (Lim.pr n) y = x n) (n : ℕ) : (x n).support.card ≤ y.support.card := by
  classical
  rw [← h n]
  exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

end OMA.P392315

open OMA.P392315 in
theorem OMA.solution : type_of% @OMA.S_mo_392315.main := by
  refine ⟨fun k _ S p => ⟨⟨fun n => ⟨push (Lim.pr n), fun y => rfl⟩, fun C _ _ _ f hf => universal f hf⟩, inj1, ?_⟩, ?_⟩
  · intro x hx
    exact ⟨fun ⟨y, hy⟩ => ⟨_, bounded_of_lift y hy⟩, fun ⟨m, hm⟩ => bounded_lift x hx m hm⟩
  · intro k _
    refine ⟨fun _ => ℕ, fun n i => min i n, X k, X_compat k, ?_⟩
    rintro ⟨y, hy⟩
    have h1 := bounded_of_lift y hy (y.support.card + 1)
    have h2 := X_card k (y.support.card + 1)
    omega
