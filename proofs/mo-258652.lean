import OMAStatements.S_mo_258652

/-!
# Bass numbers and Betti numbers of a finite module have no gaps

* `core`, `gap`: if `N` is `m`-adically complete then `Ext^i(k, N)` cannot vanish strictly between two degrees
  where it does not vanish. Otherwise the torsion part of an injective resolution of `N` has a chain map of negative
  degree that is not null-homotopic. It extends to the whole resolution (`step`: the obstruction dies because
  `v ↦ (v n - y v (n+1))` is invertible on sequences in a complete module), which contradicts `Ext^{<0}(N, N) = 0`.
* `ext_completion`: `Ext^i(k, M) = 0` iff `Ext^i(k, M^) = 0`, by faithful flatness of the completion.
* `bass`: if `Ext^j(k, M) = 0` for all `j ≥ i` then `id M < i`. `depth_le_iff` is the theorem of Rees.
* `tor_ext`: `Tor_n(k, M) = 0` iff `Ext^n(M, k) = 0`; `pd_of_ext`: then `pd M < n`.
-/

namespace MO258652

open CategoryTheory OMA.S_mo_258652

universe u

section Core

variable {A : Type u} [CommRing A]

lemma ext_lin {J X Y : Type u} [AddCommGroup J] [Module A J] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (hJ : Module.Injective A J) (f : X →ₗ[A] Y) (g : X →ₗ[A] J)
    (hk : ∀ x, f x = 0 → g x = 0) : ∃ h : Y →ₗ[A] J, ∀ x, h (f x) = g x := by
  have hk' : LinearMap.ker f ≤ LinearMap.ker g := fun x hx => hk x hx
  obtain ⟨h, hh⟩ := hJ.out ((LinearMap.ker f).liftQ f le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker f).liftQ g hk')
  exact ⟨h, fun x => by simpa using hh (Submodule.Quotient.mk x)⟩

lemma dep_choice {α : ℕ → Type u} (R : ∀ n, α n → α (n + 1) → Prop)
    (h : ∀ n a, ∃ b, R n a b) (a0 : α 0) :
    ∃ f : ∀ n, α n, f 0 = a0 ∧ ∀ n, R n (f n) (f (n + 1)) := by
  choose F hF using h
  exact ⟨fun n => Nat.rec a0 (fun n a => F n a) n, rfl, fun n => hF n _⟩

section Two

variable {E T : ℕ → Type u} [∀ j, AddCommGroup (E j)] [∀ j, Module A (E j)]
  [∀ j, AddCommGroup (T j)] [∀ j, Module A (T j)]
  (e : ∀ j, E j →ₗ[A] E (j + 1)) (t : ∀ j, T j →ₗ[A] T (j + 1))

lemma lift_chain (hT : ∀ j, Module.Injective A (T j))
    (hex : ∀ j x, e (j + 1) x = 0 → ∃ y, e j y = x)
    (htt : ∀ j x, t (j + 1) (t j x) = 0)
    (r : E 0 →ₗ[A] T 0) (hr : ∀ x, e 0 x = 0 → t 0 (r x) = 0) :
    ∃ τ : ∀ j, E j →ₗ[A] T j, τ 0 = r ∧ ∀ j x, τ (j + 1) (e j x) = t j (τ j x) := by
  obtain ⟨f, h0, hf⟩ := dep_choice
    (α := fun j => {τ : E j →ₗ[A] T j // ∀ x, e j x = 0 → t j (τ x) = 0})
    (fun j a b => ∀ x, b.1 (e j x) = t j (a.1 x))
    (by
      rintro j ⟨a, ha⟩
      obtain ⟨b, hb⟩ := ext_lin (hT (j + 1)) (e j) (t j ∘ₗ a) (fun x hx => ha x hx)
      refine ⟨⟨b, fun x hx => ?_⟩, hb⟩
      obtain ⟨y, rfl⟩ := hex j x hx
      rw [hb]; exact htt _ _)
    ⟨r, hr⟩
  exact ⟨fun j => (f j).1, congrArg Subtype.val h0, hf⟩

lemma null_chain (hT : ∀ j, Module.Injective A (T j))
    (hex : ∀ j x, e (j + 1) x = 0 → ∃ y, e j y = x)
    (htt : ∀ j x, t (j + 1) (t j x) = 0)
    (φ : ∀ j, E j →ₗ[A] T j) (hφ : ∀ j x, φ (j + 1) (e j x) = t j (φ j x))
    (h0 : ∀ x, e 0 x = 0 → φ 0 x = 0) :
    ∃ k : ∀ j, E (j + 1) →ₗ[A] T j, (∀ x, φ 0 x = k 0 (e 0 x)) ∧
      ∀ j x, φ (j + 1) x = t j (k j x) + k (j + 1) (e (j + 1) x) := by
  obtain ⟨k0, hk0⟩ := ext_lin (hT 0) (e 0) (φ 0) h0
  obtain ⟨f, hf0, hf⟩ := dep_choice
    (α := fun j => {k : E (j + 1) →ₗ[A] T j // ∀ x, e (j + 1) x = 0 → φ (j + 1) x = t j (k x)})
    (fun j a b => ∀ x, b.1 (e (j + 1) x) = φ (j + 1) x - t j (a.1 x))
    (by
      rintro j ⟨a, ha⟩
      obtain ⟨b, hb⟩ := ext_lin (hT (j + 1)) (e (j + 1)) (φ (j + 1) - t j ∘ₗ a)
        (fun x hx => by simp [ha x hx])
      refine ⟨⟨b, fun x hx => ?_⟩, fun x => by simpa using hb x⟩
      obtain ⟨y, rfl⟩ := hex _ x hx
      rw [hb, hφ]; simp [htt])
    ⟨k0, fun x hx => by
      obtain ⟨y, rfl⟩ := hex _ x hx
      rw [hk0, hφ]⟩
  refine ⟨fun j => (f j).1, fun x => by simp [hf0, hk0], fun j x => ?_⟩
  simp only [hf j x]; abel

end Two

variable (I : ℕ → Type u) [∀ j, AddCommGroup (I j)] [∀ j, Module A (I j)]
  (d : ∀ j, I j →ₗ[A] I (j + 1))

/-- `y` acts completely on `ker (d 0)`. -/
structure Good (y : A) : Prop where
  sep : ∀ v : ℕ → I 0, (∀ n, d 0 (v n) = 0) → (∀ n, v n = y • v (n + 1)) → v 0 = 0
  comp : ∀ v : ℕ → I 0, (∀ n, d 0 (v n) = 0) →
    ∃ w : ℕ → I 0, (∀ n, d 0 (w n) = 0) ∧ ∀ n, w n - y • w (n + 1) = v n

/-- `v ↦ (v n - y v (n+1))` -/
def sig (y : A) (J : Type u) [AddCommGroup J] [Module A J] : (ℕ → J) →ₗ[A] (ℕ → J) where
  toFun v n := v n - y • v (n + 1)
  map_add' v w := by ext n; simp only [Pi.add_apply, smul_add]; abel
  map_smul' a v := by
    ext n; simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_comm y a]

lemma Good.sep' {y : A} (hy : Good I d y) (v : ℕ → I 0) (h1 : ∀ n, d 0 (v n) = 0)
    (h2 : ∀ n, v n = y • v (n + 1)) : v = 0 := by
  ext n
  have := hy.sep (fun i => v (n + i)) (fun i => h1 _) (fun i => h2 _)
  simpa using this

/-- the homotopy `1 - τσ = dk + kd` -/
lemma sig_homotopy (hI : ∀ j, Module.Injective A (I j))
    (hex : ∀ j x, d (j + 1) x = 0 → ∃ y, d j y = x)
    (hdd : ∀ j x, d (j + 1) (d j x) = 0) {y : A} (hy : Good I d y) :
    ∃ k : ∀ j, (ℕ → I (j + 1)) →ₗ[A] (ℕ → I j),
      ∀ j (x : ℕ → I (j + 1)), sig y _ x = 0 →
        x = (fun n => d j (k j x n)) + k (j + 1) (fun n => d (j + 1) (x n)) := by
  let D : ∀ j, (ℕ → I j) →ₗ[A] (ℕ → I (j + 1)) := fun j => (d j).compLeft ℕ
  have hP : ∀ j, Module.Injective A (ℕ → I j) := fun j => inferInstance
  have hDex : ∀ j x, D (j + 1) x = 0 → ∃ y, D j y = x := by
    intro j x hx
    choose z hz using fun n => hex j (x n) (congrFun hx n)
    exact ⟨z, funext hz⟩
  have hDD : ∀ j x, D (j + 1) (D j x) = 0 := fun j x => funext fun n => hdd _ _
  have hsD : ∀ j x, sig y _ (D j x) = D j (sig y _ x) := by
    intro j x; ext n; simp [sig, D]
  -- the inverse of `sig` on the kernel of `D 0`
  let K := LinearMap.ker (D 0)
  have hsK : ∀ x ∈ K, sig y _ x ∈ K := by
    intro x hx
    change D 0 _ = 0
    rw [← hsD, show D 0 x = 0 from hx, map_zero]
  let s : K →ₗ[A] K := (sig y (I 0)).restrict hsK
  have hs1 : Function.Injective s := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h
    have h' : sig y _ x = 0 := congrArg Subtype.val h
    apply Subtype.ext
    exact hy.sep' I d x (fun n => congrFun (show D 0 x = 0 from hx) n)
      (fun n => sub_eq_zero.mp (congrFun h' n))
  have hs2 : Function.Surjective s := by
    rintro ⟨x, hx⟩
    obtain ⟨w, hw1, hw2⟩ := hy.comp x (fun n => congrFun (show D 0 x = 0 from hx) n)
    exact ⟨⟨w, funext hw1⟩, Subtype.ext (funext hw2)⟩
  let si := LinearEquiv.ofBijective s ⟨hs1, hs2⟩
  obtain ⟨r, hr⟩ := ext_lin (hP 0) K.subtype (K.subtype ∘ₗ si.symm.toLinearMap)
    (fun x hx => by
      have : x = 0 := Subtype.ext hx
      simp [this])
  obtain ⟨τ, hτ0, hτ⟩ := lift_chain D D hP hDex hDD r (fun x hx => by
    have := hr ⟨x, hx⟩
    simp only [Submodule.subtype_apply] at this
    rw [this]; exact (si.symm ⟨x, hx⟩).2)
  obtain ⟨k, -, hk⟩ := null_chain D D hP hDex hDD
    (fun j => LinearMap.id - τ j ∘ₗ sig y _)
    (fun j x => by simp [hsD, hτ])
    (fun x hx => by
      have h1 := hr (si ⟨x, hx⟩)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Submodule.subtype_apply] at h1
      have h2 : ((si ⟨x, hx⟩ : K) : ℕ → I 0) = sig y _ x := rfl
      rw [h2] at h1
      simp [hτ0, h1])
  refine ⟨k, fun j x hx => ?_⟩
  have := hk j x
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hx, map_zero,
    sub_zero] at this
  exact this

lemma step {X : ℕ → Type u} [∀ j, AddCommGroup (X j)] [∀ j, Module A (X j)]
    (e : ∀ j, X j →ₗ[A] X (j + 1)) (hee : ∀ j x, e (j + 1) (e j x) = 0)
    (G G' : ∀ j, Submodule A (X j)) (hle : ∀ j, G' j ≤ G j)
    (hG : ∀ j x, x ∈ G j → e j x ∈ G (j + 1)) (hG' : ∀ j x, x ∈ G' j → e j x ∈ G' (j + 1))
    (y : A) (hdiv : ∀ j, ∀ x ∈ G j, ∃ x' ∈ G j, x - y • x' ∈ G' j)
    (hreg : ∀ j, ∀ x ∈ G j, y • x ∈ G' j → x ∈ G' j)
    (hI : ∀ j, Module.Injective A (I j))
    (hex : ∀ j x, d (j + 1) x = 0 → ∃ y, d j y = x)
    (hdd : ∀ j x, d (j + 1) (d j x) = 0) (hy : Good I d y)
    (g : ∀ j, X j →ₗ[A] I j) (hg : ∀ j, ∀ x ∈ G' j, d j (g j x) = g (j + 1) (e j x)) :
    ∃ g' : ∀ j, X j →ₗ[A] I j, (∀ j, ∀ x ∈ G' j, g' j x = g j x) ∧
      ∀ j, ∀ x ∈ G j, d j (g' j x) = g' (j + 1) (e j x) := by
  obtain ⟨k, hk⟩ := sig_homotopy I d hI hex hdd hy
  let S : ∀ j, Submodule A (G j) := fun j => (G' j).comap (G j).subtype
  let Q := fun j => (G j) ⧸ (S j)
  let mk : ∀ j, G j →ₗ[A] Q j := fun j => (S j).mkQ
  have mk0 : ∀ j (x : G j), mk j x = 0 ↔ (x : X j) ∈ G' j := fun j x =>
    Submodule.Quotient.mk_eq_zero (S j)
  have mks : ∀ j, Function.Surjective (mk j) := fun j => Submodule.mkQ_surjective _
  -- multiplication by y is bijective on Q
  have hbij : ∀ j, Function.Bijective (LinearMap.lsmul A (Q j) y) := by
    intro j
    constructor
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := mks j q
      rw [LinearMap.lsmul_apply, ← map_smul, mk0] at hq
      exact (mk0 _ _).2 (hreg j x x.2 hq)
    · intro q
      obtain ⟨x, rfl⟩ := mks j q
      obtain ⟨x', h1, h2⟩ := hdiv j x x.2
      refine ⟨mk j ⟨x', h1⟩, ?_⟩
      rw [LinearMap.lsmul_apply, ← map_smul, ← sub_eq_zero, ← map_sub, ← neg_sub, map_neg,
        neg_eq_zero, mk0]
      exact h2
  let Y : ∀ j, Q j →ₗ[A] Q j := fun j => (LinearEquiv.ofBijective _ (hbij j)).symm.toLinearMap
  have hY : ∀ j q, y • Y j q = q := fun j q =>
    (LinearEquiv.ofBijective _ (hbij j)).apply_symm_apply q
  let eG : ∀ j, G j →ₗ[A] G (j + 1) := fun j => (e j).restrict (hG j)
  let eb : ∀ j, Q j →ₗ[A] Q (j + 1) := fun j =>
    (S j).liftQ (mk (j + 1) ∘ₗ eG j) (fun x hx => (mk0 _ _).2 (hG' j x hx))
  have heb : ∀ j x, eb j (mk j x) = mk (j + 1) (eG j x) := fun j x => rfl
  have hebY : ∀ j q, eb j (Y j q) = Y (j + 1) (eb j q) := by
    intro j q
    apply (hbij (j + 1)).1
    simp only [LinearMap.lsmul_apply]
    rw [← map_smul, hY, hY]
  have hebYn : ∀ j n q, eb j ((Y j ^ n) q) = (Y (j + 1) ^ n) (eb j q) := by
    intro j n q
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hebY, ih]
  let δ : ∀ j, Q j →ₗ[A] I (j + 1) := fun j =>
    (S j).liftQ ((d j ∘ₗ g j - g (j + 1) ∘ₗ e j) ∘ₗ (G j).subtype)
      (fun x hx => by
        have := hg j x hx
        simp [this])
  have hδ : ∀ j x, δ j (mk j x) = d j (g j x) - g (j + 1) (e j x) := fun j x => rfl
  have hdδ : ∀ j q, d (j + 1) (δ j q) = - δ (j + 1) (eb j q) := by
    intro j q
    obtain ⟨x, rfl⟩ := mks j q
    rw [heb, hδ, hδ]
    have : ((eG j x : G (j + 1)) : X (j + 1)) = e j x := rfl
    rw [this, map_sub, hdd, hee, map_zero]; abel
  let Φ : ∀ j, Q j →ₗ[A] (ℕ → I (j + 1)) := fun j => LinearMap.pi fun n => δ j ∘ₗ (Y j ^ n)
  have hΦ : ∀ j q n, Φ j q n = δ j ((Y j ^ n) q) := fun _ _ _ => rfl
  have hσ : ∀ j q, sig y _ (Φ j q) = 0 := by
    intro j q
    ext n
    change Φ j q n - y • Φ j q (n + 1) = 0
    rw [hΦ, hΦ, ← map_smul, pow_succ', Module.End.mul_apply, hY, sub_self]
  let hb : ∀ j, Q j →ₗ[A] I j := fun j => LinearMap.proj 0 ∘ₗ k j ∘ₗ Φ j
  have key : ∀ j q, δ j q = d j (hb j q) - hb (j + 1) (eb j q) := by
    intro j q
    have h1 := congrFun (hk j (Φ j q) (hσ j q)) 0
    have h2 : (fun n => d (j + 1) (Φ j q n)) = - Φ (j + 1) (eb j q) := by
      ext n
      rw [hΦ, hdδ, Pi.neg_apply, hΦ, hebYn]
    rw [h2, map_neg] at h1
    simpa [hΦ, hb, sub_eq_add_neg] using h1
  choose h hh using fun j => ext_lin (hI j) (G j).subtype (hb j ∘ₗ mk j)
    (fun x hx => by
      have : x = 0 := Subtype.ext hx
      simp [this])
  refine ⟨fun j => g j - h j, fun j x hx => ?_, fun j x hx => ?_⟩
  · have h1 := hh j ⟨x, hle j hx⟩
    have h2 : mk j ⟨x, hle j hx⟩ = 0 := (mk0 _ _).2 hx
    simp only [LinearMap.comp_apply, h2, map_zero, Submodule.subtype_apply] at h1
    simp [h1]
  · have h1 := hh j ⟨x, hx⟩
    have h2 := hh (j + 1) (eG j ⟨x, hx⟩)
    have h3 := key j (mk j ⟨x, hx⟩)
    rw [heb, hδ] at h3
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 h2
    have h4 : ((eG j ⟨x, hx⟩ : G (j + 1)) : X (j + 1)) = e j x := rfl
    rw [h4] at h2
    simp only [LinearMap.sub_apply, map_sub, h1, h2]
    have h5 : d j (g j x) = g (j+1) (e j x) + (d j (hb j (mk j ⟨x, hx⟩)) -
      hb (j + 1) (mk (j + 1) (eG j ⟨x, hx⟩))) := by rw [← h3]; simp
    rw [h5]; abel

/-- elements killed by a power of each member of `S` -/
def Gs (S : Set A) (J : Type u) [AddCommGroup J] [Module A J] : Submodule A J where
  carrier := {x | ∀ y ∈ S, ∃ n : ℕ, y ^ n • x = 0}
  zero_mem' := fun y _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb y hy
    obtain ⟨n, hn⟩ := ha y hy
    obtain ⟨m, hm⟩ := hb y hy
    refine ⟨n + m, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hm, smul_zero, add_zero, smul_comm, hn, smul_zero]
  smul_mem' := by
    intro c x hx y hy
    obtain ⟨n, hn⟩ := hx y hy
    exact ⟨n, by rw [smul_comm, hn, smul_zero]⟩

lemma mem_Gs {S : Set A} {J : Type u} [AddCommGroup J] [Module A J] {x : J} :
    x ∈ Gs S J ↔ ∀ y ∈ S, ∃ n : ℕ, y ^ n • x = 0 := Iff.rfl

lemma map_Gs {S : Set A} {J J' : Type u} [AddCommGroup J] [Module A J] [AddCommGroup J']
    [Module A J'] (f : J →ₗ[A] J') {x : J} (hx : x ∈ Gs S J) : f x ∈ Gs S J' := by
  intro y hy
  obtain ⟨n, hn⟩ := hx y hy
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

lemma div_inj [IsNoetherianRing A] {J : Type u} [AddCommGroup J] [Module A J]
    (hJ : Module.Injective A J) (y : A) (x : J) :
    ∃ x' : J, (∃ n : ℕ, y ^ n • (x - y • x') = 0) ∧ ∀ a : A, a • x = 0 → a • x' = 0 := by
  -- ascending chain `(ann x : y ^ n)`
  let a : ℕ →o Ideal A := ⟨fun n => LinearMap.ker (LinearMap.toSpanSingleton A J (y ^ n • x)), by
    apply monotone_nat_of_le_succ
    intro n c hc
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hc ⊢
    rw [pow_succ', mul_smul, smul_comm, hc, smul_zero]⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing A› a
  have hn1 := hn (n + 1) (Nat.le_succ n)
  have hz : ∀ c : A, c • y ^ (n + 1) • x = 0 → c • y ^ n • x = 0 := by
    intro c hc
    have : c ∈ a (n + 1) := by
      change c • y ^ (n + 1) • x = 0; exact hc
    rw [← hn1] at this
    exact this
  -- the map on `A × A/..`: use `f : A × ann x → A`
  let 𝔟 : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A J x)
  let f : (A × 𝔟) →ₗ[A] A := (LinearMap.lsmul A A (y ^ (n + 1))).coprod 𝔟.subtype
  let g : (A × 𝔟) →ₗ[A] J := (LinearMap.toSpanSingleton A J (y ^ n • x)) ∘ₗ LinearMap.fst A A 𝔟
  obtain ⟨h, hh⟩ := ext_lin hJ f g (by
    rintro ⟨c, b⟩ hcb
    have h1 : y ^ (n + 1) * c + b = 0 := hcb
    have hb : (b : A) • x = 0 := b.2
    change c • y ^ n • x = 0
    apply hz
    have h2 : c * y ^ (n + 1) = - (b : A) := by linear_combination h1
    rw [smul_smul, h2, neg_smul, hb, neg_zero])
  refine ⟨h 1, ⟨n, ?_⟩, fun c hc => ?_⟩
  · have h1 := hh (1, 0)
    have h2 : f (1, 0) = y ^ (n + 1) • (1 : A) := by simp [f]
    have h3 : g (1, 0) = y ^ n • x := by simp [g]
    rw [h2, h3, map_smul] at h1
    rw [smul_sub, smul_smul, ← pow_succ, h1, sub_self]
  · have h1 := hh (0, ⟨c, hc⟩)
    have h2 : f (0, ⟨c, hc⟩) = c • (1 : A) := by simp [f]
    have h3 : g (0, ⟨c, hc⟩) = 0 := by simp [g]
    rw [h2, h3, map_smul] at h1
    exact h1

lemma div_Gs [IsNoetherianRing A] {J : Type u} [AddCommGroup J] [Module A J]
    (hJ : Module.Injective A J) (S : Set A) (y : A) (x : J) (hx : x ∈ Gs S J) :
    ∃ x' ∈ Gs S J, x - y • x' ∈ Gs (insert y S) J := by
  obtain ⟨x', ⟨n, hn⟩, h2⟩ := div_inj hJ y x
  have hx' : x' ∈ Gs S J := fun z hz => by
    obtain ⟨m, hm⟩ := hx z hz
    exact ⟨m, h2 _ hm⟩
  refine ⟨x', hx', ?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact ⟨n, hn⟩
  · exact (Gs S J).sub_mem hx ((Gs S J).smul_mem y hx') z hz

lemma reg_Gs {J : Type u} [AddCommGroup J] [Module A J] (S : Set A) (y : A) (x : J)
    (hx : x ∈ Gs S J) (h : y • x ∈ Gs (insert y S) J) : x ∈ Gs (insert y S) J := by
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · obtain ⟨n, hn⟩ := h z hz
    exact ⟨n + 1, by rw [pow_succ, mul_smul, hn]⟩
  · exact hx z hz

lemma Gs_anti {J : Type u} [AddCommGroup J] [Module A J] {S S' : Set A} (h : S ⊆ S') :
    Gs S' J ≤ Gs S J := fun _ hx y hy => hx y (h hy)

lemma extend_all [IsNoetherianRing A]
    {X : ℕ → Type u} [∀ j, AddCommGroup (X j)] [∀ j, Module A (X j)]
    (hX : ∀ j, Module.Injective A (X j))
    (e : ∀ j, X j →ₗ[A] X (j + 1)) (hee : ∀ j x, e (j + 1) (e j x) = 0)
    (hI : ∀ j, Module.Injective A (I j))
    (hex : ∀ j x, d (j + 1) x = 0 → ∃ y, d j y = x)
    (hdd : ∀ j x, d (j + 1) (d j x) = 0) (S : Set A) (hS : S.Finite) (hy : ∀ y ∈ S, Good I d y)
    (g : ∀ j, X j →ₗ[A] I j) (hg : ∀ j, ∀ x ∈ Gs S (X j), d j (g j x) = g (j + 1) (e j x)) :
    ∃ g' : ∀ j, X j →ₗ[A] I j, (∀ j, ∀ x ∈ Gs S (X j), g' j x = g j x) ∧
      ∀ j x, d j (g' j x) = g' (j + 1) (e j x) := by
  induction S, hS using Set.Finite.induction_on generalizing g with
  | empty => exact ⟨g, fun _ _ _ => rfl, fun j x => hg j x (fun y hy => by simp at hy)⟩
  | @insert y S _ _ ih =>
    obtain ⟨g1, h1, h2⟩ := step I d e hee (fun j => Gs S (X j)) (fun j => Gs (insert y S) (X j))
      (fun j => Gs_anti (Set.subset_insert _ _)) (fun j x hx => map_Gs _ hx)
      (fun j x hx => map_Gs _ hx) y (fun j x hx => div_Gs (hX j) S y x hx)
      (fun j x hx h => reg_Gs S y x hx h) hI hex hdd (hy y (Set.mem_insert _ _)) g hg
    obtain ⟨g2, h3, h4⟩ := ih (fun z hz => hy z (Set.mem_insert_of_mem _ hz)) g1 h2
    exact ⟨g2, fun j x hx => by
      rw [h3 j x (Gs_anti (Set.subset_insert _ _) hx), h1 j x hx], h4⟩

lemma hom_zero [IsNoetherianRing A] {X : Type u} [AddCommGroup X] [Module A X]
    (hX : Module.Injective A X) (S : Set A) (hS : S.Finite) (hy : ∀ y ∈ S, Good I d y)
    (φ : X →ₗ[A] I 0) (hφ : ∀ x, d 0 (φ x) = 0) (h0 : ∀ x ∈ Gs S X, φ x = 0) (x : X) :
    φ x = 0 := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact h0 x (fun y hy => by simp at hy)
  | @insert y S _ _ ih =>
    refine ih (fun z hz => hy z (Set.mem_insert_of_mem _ hz)) ?_
    intro x hx
    choose F hF1 hF2 using fun x : Gs S X => div_Gs hX S y x.1 x.2
    let v : ℕ → Gs S X := fun n => Nat.rec ⟨x, hx⟩ (fun _ x => ⟨F x, hF1 x⟩) n
    refine (hy y (Set.mem_insert _ _)).sep (fun n => φ (v n).1) (fun n => hφ _) (fun n => ?_)
    have := h0 _ (hF2 (v n))
    rw [map_sub, map_smul, sub_eq_zero] at this
    exact this

end Core

/-- The core: a chain map of negative degree on the torsion complex is null-homotopic. -/
lemma core {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : ℕ → Type u) [∀ j, AddCommGroup (I j)] [∀ j, Module A (I j)]
    (dd : ∀ i j, I i →ₗ[A] I j) (hI : ∀ j, Module.Injective A (I j))
    (hex : ∀ j x, dd (j + 1) (j + 2) x = 0 → ∃ y, dd j (j + 1) y = x)
    (hdd : ∀ i j k x, dd j k (dd i j x) = 0)
    (S : Set A) (hS : S.Finite) (hy : ∀ y ∈ S, Good I (fun j => dd j (j + 1)) y)
    (s b : ℕ) (f : I (s + 1 + b) →ₗ[A] I b)
    (hf1 : ∀ i, ∀ x ∈ Gs S (I i), f (dd i (s + 1 + b) x) = 0)
    (hf2 : ∀ x ∈ Gs S (I (s + 1 + b)), dd b (b + 1) (f x) = 0)
    (u : I (s + 1 + b)) (hu : u ∈ Gs S (I (s + 1 + b)))
    (hdu : dd (s + 1 + b) (s + 1 + b + 1) u = 0) :
    (b = 0 → f u = 0) ∧ ∀ b', b' + 1 = b → ∃ k : I (s + 1 + b) →ₗ[A] I b',
      f u = dd b' b (k u) := by
  let e : ∀ j, I (s + 1 + j) →ₗ[A] I (s + 1 + (j + 1)) := fun j => dd _ _
  let g : ∀ j, I (s + 1 + j) →ₗ[A] I j := Function.update (fun j => 0) b f
  have gb : g b = f := Function.update_self _ _ _
  have gn : ∀ j, j ≠ b → g j = 0 := fun j hj => Function.update_of_ne hj _ _
  have hg : ∀ j, ∀ x ∈ Gs S (I (s + 1 + j)), dd j (j + 1) (g j x) = g (j + 1) (e j x) := by
    intro j x hx
    by_cases h1 : j = b
    · subst h1
      rw [gb, gn (j + 1) (by omega), hf2 x hx]; rfl
    · by_cases h2 : j + 1 = b
      · subst h2
        rw [gb, gn j h1, hf1 _ x hx]; simp
      · rw [gn j h1, gn _ h2]; simp
  obtain ⟨g', h1, h2⟩ := extend_all (X := fun j => I (s + 1 + j)) I (fun j => dd j (j + 1))
    (fun j => hI _) e (fun j x => hdd _ _ _ _) hI hex (fun j x => hdd _ _ _ _) S hS hy g hg
  have h3 : ∀ x, g' 0 (dd s (s + 1 + 0) x) = 0 := by
    refine hom_zero I (fun j => dd j (j + 1)) (hI s) S hS hy (g' 0 ∘ₗ dd s (s + 1 + 0)) ?_ ?_
    · intro x
      have := h2 0 (dd s (s + 1 + 0) x)
      simp only [LinearMap.comp_apply]
      rw [this]
      change g' (0 + 1) (dd _ _ (dd _ _ x)) = 0
      rw [hdd, map_zero]
    · intro x hx
      simp only [LinearMap.comp_apply]
      rw [h1 0 _ (map_Gs _ hx)]
      by_cases hb : b = 0
      · subst hb; rw [gb]; exact hf1 _ x hx
      · rw [gn 0 (Ne.symm hb)]; rfl
  obtain ⟨k, hk0, hk⟩ := null_chain (E := fun j => I (s + 1 + j)) e (fun j => dd j (j + 1)) hI
    (fun j x hx => hex (s + 1 + j) x hx) (fun j x => hdd _ _ _ _) g' (fun j x => (h2 j x).symm)
    (fun x hx => by
      obtain ⟨y, rfl⟩ := hex s x hx
      exact h3 y)
  have hfu : f u = g' b u := by rw [h1 b u hu, gb]
  constructor
  · rintro rfl
    rw [hfu, hk0]
    change k 0 (dd _ _ u) = 0
    exact (congrArg _ hdu).trans (map_zero _)
  · rintro b' rfl
    refine ⟨k b', ?_⟩
    rw [hfu, hk]
    have : k (b' + 1) (e (b' + 1) u) = 0 := (congrArg _ hdu).trans (map_zero _)
    rw [this, add_zero]

section Bridge

open Abelian

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]


lemma ext_iso_sub {X Y : ModuleCat.{u} A} (e : X ≅ Y) (N : ModuleCat.{u} A) (j : ℕ)
    (h : Subsingleton (Ext Y N j)) : Subsingleton (Ext X N j) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h1 : (Ext.mk₀ e.inv).comp x (zero_add j) = 0 := Subsingleton.elim _ _
  have h2 : (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add j)) (zero_add j) = x := by
    rw [Ext.mk₀_comp_mk₀_assoc]; simp
  rw [← h2, h1, Ext.comp_zero]

lemma ext_mid_sub {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) (N : ModuleCat.{u} A)
    (j : ℕ) (h1 : Subsingleton (Ext S.X₁ N j)) (h3 : Subsingleton (Ext S.X₃ N j)) :
    Subsingleton (Ext S.X₂ N j) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂ hS N x (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, Ext.comp_zero]

/-- dévissage: vanishing on `k` gives vanishing on modules supported at the closed point -/
lemma ext_support (N : ModuleCat.{u} A) (j : ℕ)
    (h : Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) N j)) (L : Type u) [AddCommGroup L] [Module A L]
    [hL : Module.Finite A L] :
    (∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal A) ^ n, ∀ x : L, a • x = 0) → Subsingleton (Ext (ModuleCat.of A L) N j) := by
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A (M := L)
    (motive := fun L _ _ _ => (∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal A) ^ n, ∀ x : L, a • x = 0) →
      Subsingleton (Ext (ModuleCat.of A L) N j)) hL ?_ ?_ ?_
  · intro L _ _ _ _ _
    have : Limits.IsZero (ModuleCat.of A L) := ModuleCat.isZero_of_subsingleton _
    refine subsingleton_of_forall_eq 0 fun x => ?_
    rw [← x.mk₀_id_comp, this.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
  · intro L _ _ _ p e ⟨n, hn⟩
    have hp : p.asIdeal = (IsLocalRing.maximalIdeal A) := by
      apply le_antisymm (IsLocalRing.le_maximalIdeal p.2.ne_top)
      refine Ideal.IsPrime.le_of_pow_le (hP := p.2) (n := n) fun a ha => ?_
      have := hn a ha (e.symm (Ideal.Quotient.mk _ 1))
      rw [← map_smul, LinearEquiv.map_eq_zero_iff] at this
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [Algebra.smul_def] using this
    have e' : L ≃ₗ[A] (IsLocalRing.ResidueField A) := e.trans (Submodule.quotEquivOfEq _ _ hp)
    exact ext_iso_sub e'.toModuleIso N j h
  · intro L₁ _ _ _ L₂ _ _ _ L₃ _ _ _ f g hf hg hfg h1 h3 ⟨n, hn⟩
    let S := ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hfg hf hg
    refine ext_mid_sub hS N j (h1 ⟨n, fun a ha x => hf ?_⟩) (h3 ⟨n, fun a ha x => ?_⟩)
    · rw [map_smul, hn a ha, map_zero]
    · obtain ⟨y, rfl⟩ := hg x
      rw [← map_smul, hn a ha, map_zero]

/-- completeness of `N` in the form used by `core` -/
lemma adic_good (N : ModuleCat.{u} A) [hN : IsAdicComplete (IsLocalRing.maximalIdeal A) N] (R : InjectiveResolution N)
    (y : A) (hy : y ∈ (IsLocalRing.maximalIdeal A)) :
    Good (fun j => R.cocomplex.X j) (fun j => (R.cocomplex.d j (j + 1)).hom) y := by
  have hker : ∀ x : R.cocomplex.X 0, (R.cocomplex.d 0 1).hom x = 0 → ∃ z : N, (R.ι.f 0) z = x :=
    fun x hx => (ShortComplex.moduleCat_exact_iff _).mp R.exact₀ x hx
  have hker' : ∀ z : N, (R.cocomplex.d 0 1).hom ((R.ι.f 0) z) = 0 := fun z =>
    congrArg (fun f => f.hom z) R.ι_f_zero_comp_complex_d
  let ι : N →ₗ[A] R.cocomplex.X 0 := (R.ι.f 0).hom
  have hinj : Function.Injective ι := (ModuleCat.mono_iff_injective (R.ι.f 0)).mp inferInstance
  have hz : ∀ x : N, (∀ n, x ∈ ((IsLocalRing.maximalIdeal A) ^ n • ⊤ : Submodule A N)) → x = 0 := fun x hx =>
    hN.haus' x (fun n => SModEq.zero.mpr (hx n))
  constructor
  · intro v hv1 hv2
    choose z hz' using fun n => hker _ (hv1 n)
    have h1 : ∀ n, z n = y • z (n + 1) := fun n => hinj (by
      rw [map_smul]; exact (hz' n).trans ((hv2 n).trans (by rw [← hz' (n + 1)]; rfl)))
    have h2 : ∀ n, z 0 = y ^ n • z n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [ih, h1 n, smul_smul, pow_succ]
    have h3 : z 0 = 0 := hz _ fun n => by
      rw [h2 n]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hy n) trivial
    rw [← hz' 0]
    exact (congrArg ι h3).trans (map_zero ι)
  · intro v hv
    choose z hz' using fun n => hker _ (hv n)
    let s : ℕ → ℕ → N := fun n K => ∑ i ∈ Finset.range K, y ^ i • z (n + i)
    have hs : ∀ n, ∃ L : N, ∀ K, s n K ≡ L [SMOD ((IsLocalRing.maximalIdeal A) ^ K • ⊤ : Submodule A N)] := by
      intro n
      refine hN.prec' (s n) ?_
      intro a b hab
      rw [SModEq.sub_mem, ← neg_mem_iff, neg_sub]
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
      simp only [s, Finset.sum_range_add, add_sub_cancel_left]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [pow_add, mul_smul]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hy a) trivial
    choose w hw using hs
    refine ⟨fun n => ι (w n), fun n => hker' _, fun n => ?_⟩
    have key : w n - y • w (n + 1) - z n = 0 := by
      apply hz
      intro K
      have h1 := (hw n (K + 1))
      have h2 := (hw (n + 1) K)
      rw [SModEq.sub_mem] at h1 h2
      have h3 : s n (K + 1) = z n + y • s (n + 1) K := by
        simp only [s, Finset.sum_range_succ', pow_zero, one_smul, add_zero, Finset.smul_sum,
          smul_smul, ← pow_succ']
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [show n + (i + 1) = n + 1 + i by omega]
      have h4 : w n - y • w (n + 1) - z n =
          y • (s (n + 1) K - w (n + 1)) - (s n (K + 1) - w n) := by
        rw [h3, smul_sub]; abel
      rw [h4]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ h2) ?_
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ K)) h1
    have : w n - y • w (n + 1) = z n := sub_eq_zero.mp key
    rw [← hz' n, ← map_smul, ← map_sub, this]; rfl

/-- the map `k → J` attached to a socle element -/
lemma exists_soc {J : Type u} [AddCommGroup J] [Module A J] (x : J) (hx : ∀ a ∈ (IsLocalRing.maximalIdeal A), a • x = 0) :
    ∃ f : (IsLocalRing.ResidueField A) →ₗ[A] J, f 1 = x := by
  refine ⟨(show (A ⧸ (IsLocalRing.maximalIdeal A)) →ₗ[A] J from
    Submodule.liftQ (IsLocalRing.maximalIdeal A) (LinearMap.toSpanSingleton A J x) (fun a ha => hx a ha)), ?_⟩
  change (LinearMap.toSpanSingleton A J x) 1 = x
  simp

lemma kk_ext {J : Type u} [AddCommGroup J] [Module A J] {f g : (IsLocalRing.ResidueField A) →ₗ[A] J} (h : f 1 = g 1) :
    f = g := by
  ext x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  have : IsLocalRing.residue A a = a • (1 : (IsLocalRing.ResidueField A)) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [this, map_smul, map_smul, h]

lemma kk_smul_one (a : A) (ha : a ∈ (IsLocalRing.maximalIdeal A)) : a • (1 : (IsLocalRing.ResidueField A)) = 0 := by
  rw [Algebra.smul_def, mul_one]
  exact (IsLocalRing.residue_eq_zero_iff a).mpr ha

lemma mem_Gs_iff (S : Set A) (hS : Ideal.span S = (IsLocalRing.maximalIdeal A)) {J : Type u} [AddCommGroup J] [Module A J]
    (x : J) : x ∈ Gs S J ↔ ∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal A) ^ n, a • x = 0 := by
  constructor
  · intro hx
    let 𝔟 : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A J x)
    have : (IsLocalRing.maximalIdeal A) ≤ 𝔟.radical := by
      rw [← hS, Ideal.span_le]
      intro y hy
      obtain ⟨n, hn⟩ := hx y hy
      exact ⟨n, hn⟩
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg this (IsNoetherian.noetherian _)
    exact ⟨n, fun a ha => hn ha⟩
  · rintro ⟨n, hn⟩ y hy
    refine ⟨n, hn _ (Ideal.pow_mem_pow ?_ n)⟩
    rw [← hS]; exact Ideal.subset_span hy

lemma cocycle_factor (N : ModuleCat.{u} A) (R : InjectiveResolution N) (p : ℕ)
    (h : Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) N (p + 1))) (L : Type u) [AddCommGroup L]
    [Module A L] [Module.Finite A L] (hL : ∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal A) ^ n, ∀ x : L, a • x = 0)
    (φ : L →ₗ[A] R.cocomplex.X (p + 1))
    (hφ : ∀ x, (R.cocomplex.d (p + 1) (p + 2)).hom (φ x) = 0) :
    ∃ ψ : L →ₗ[A] R.cocomplex.X p, ∀ x, (R.cocomplex.d p (p + 1)).hom (ψ x) = φ x := by
  have h0 := ext_support N (p + 1) h L hL
  have hc : ModuleCat.ofHom φ ≫ R.cocomplex.d (p + 1) (p + 2) = 0 := by
    ext x; exact hφ x
  obtain ⟨g, hg⟩ := (R.extMk_eq_zero_iff (ModuleCat.ofHom φ) (p + 2) rfl hc p rfl).mp
    (Subsingleton.elim _ _)
  exact ⟨g.hom, fun x => congrArg (fun f => f.hom x) hg⟩

lemma socle_lift (N : ModuleCat.{u} A) (R : InjectiveResolution N)
    (hR : ∀ j, Module.Injective A (R.cocomplex.X j)) (p i q : ℕ) (hi : i = p + 1) (hq : q = i + 1)
    (h : Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) N i)) (v : R.cocomplex.X i)
    (hv : ∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal A) ^ n, a • v = 0)
    (hdv : ∀ a ∈ (IsLocalRing.maximalIdeal A), a • (R.cocomplex.d i q).hom v = 0) :
    ∃ v' : R.cocomplex.X i, (∀ a ∈ (IsLocalRing.maximalIdeal A), a • v' = 0) ∧
      (R.cocomplex.d i q).hom v' = (R.cocomplex.d i q).hom v := by
  subst hi hq
  let L : Submodule A (R.cocomplex.X (p + 1)) := (IsLocalRing.maximalIdeal A) • Submodule.span A {v}
  have hfg : L.FG := Submodule.FG.smul (IsNoetherian.noetherian _) (Submodule.fg_span_singleton v)
  have : Module.Finite A L := Module.Finite.iff_fg.mpr hfg
  have hmem : ∀ x ∈ L, ∃ a ∈ (IsLocalRing.maximalIdeal A), x = a • v := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_smul_span_singleton.mp hx
    exact ⟨a, ha, rfl⟩
  obtain ⟨n, hn⟩ := hv
  obtain ⟨ψ, hψ⟩ := cocycle_factor N R p h L ⟨n, fun b hb x => by
      obtain ⟨a, ha, hx⟩ := hmem x x.2
      apply Subtype.ext
      rw [Submodule.coe_smul, hx, smul_comm, hn b hb, smul_zero]; rfl⟩ L.subtype (fun x => by
    obtain ⟨a, ha, hx⟩ := hmem x x.2
    rw [Submodule.subtype_apply, hx, map_smul]
    exact hdv a ha)
  obtain ⟨η, hη⟩ := ext_lin (hR p) L.subtype ψ (fun x hx => by
    have : x = 0 := Subtype.ext hx
    simp [this])
  have hdd : ∀ x, (R.cocomplex.d (p + 1) (p + 1 + 1)).hom ((R.cocomplex.d p (p + 1)).hom x) = 0 :=
    fun x => congrArg (fun f => f.hom x) (R.cocomplex.d_comp_d p (p + 1) (p + 1 + 1))
  refine ⟨v - (R.cocomplex.d p (p + 1)).hom (η v), fun a ha => ?_, ?_⟩
  · have hav : a • v ∈ L :=
      Submodule.smul_mem_smul ha (Submodule.mem_span_singleton_self v)
    have h1 := hη ⟨a • v, hav⟩
    have h2 := hψ ⟨a • v, hav⟩
    simp only [Submodule.subtype_apply] at h1 h2
    rw [smul_sub, ← map_smul, ← map_smul, h1, h2, sub_self]
  · rw [map_sub, hdd, sub_zero]

/-- cocycles in the torsion complex form an injective module -/
lemma cocycles_injective (N : ModuleCat.{u} A) (R : InjectiveResolution N)
    (hR : ∀ j, Module.Injective A (R.cocomplex.X j)) (b : ℕ)
    (h : Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) N (b + 1))) (S : Set A) (hS : Ideal.span S = (IsLocalRing.maximalIdeal A)) :
    Module.Injective A ↥(LinearMap.ker (R.cocomplex.d b (b + 1)).hom ⊓
      Gs S (R.cocomplex.X b) : Submodule A (R.cocomplex.X b)) := by
  apply Module.Baer.injective
  let Z := (LinearMap.ker (R.cocomplex.d b (b + 1)).hom ⊓ Gs S (R.cocomplex.X b) :
    Submodule A (R.cocomplex.X b))
  change Module.Baer A Z
  intro 𝔞 g
  -- a power of (IsLocalRing.maximalIdeal A) kills the image
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal A) ^ n, ∀ x : 𝔞, a • g x = 0 := by
    have hfg : (LinearMap.range g).FG := by
      rw [LinearMap.range_eq_map]
      exact (Module.Finite.fg_top (R := A) (M := 𝔞)).map g
    obtain ⟨T, hT⟩ := hfg
    have h1 : ∀ T : Finset Z, ∃ n : ℕ, ∀ a ∈ (IsLocalRing.maximalIdeal A) ^ n, ∀ x ∈ T, a • x = 0 := by
      classical
      intro T
      induction T using Finset.induction with
      | empty => exact ⟨0, fun a _ x hx => absurd hx (Finset.notMem_empty _)⟩
      | insert x T _ ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm⟩ := (mem_Gs_iff S hS (x : R.cocomplex.X b)).mp x.2.2
        refine ⟨n + m, fun a ha y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Subtype.ext (hm a (Ideal.pow_le_pow_right (Nat.le_add_left _ _) ha))
        · exact hn a (Ideal.pow_le_pow_right (Nat.le_add_right _ _) ha) y hy
    obtain ⟨n, hn⟩ := h1 T
    refine ⟨n, fun a ha x => ?_⟩
    have hx : g x ∈ Submodule.span A (T : Set Z) := hT ▸ LinearMap.mem_range_self g x
    have : Submodule.span A (T : Set Z) ≤ LinearMap.ker (LinearMap.lsmul A Z a) :=
      Submodule.span_le.mpr fun y hy => hn a ha y hy
    exact this hx
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (M := A) (IsLocalRing.maximalIdeal A) 𝔞
  let q := n + k
  have hAR : ∀ a (ha : a ∈ 𝔞), a ∈ (IsLocalRing.maximalIdeal A) ^ q → g ⟨a, ha⟩ = 0 := by
    intro a ha haq
    have h1 : a ∈ (IsLocalRing.maximalIdeal A) ^ (q - k) • ((IsLocalRing.maximalIdeal A) ^ k • (⊤ : Submodule A A) ⊓ 𝔞) := by
      rw [← hk q (Nat.le_add_left _ _)]
      exact ⟨by simpa using haq, ha⟩
    have h2 : a ∈ (IsLocalRing.maximalIdeal A) ^ n • 𝔞 := by
      have : q - k = n := by omega
      rw [this] at h1
      exact Submodule.smul_mono le_rfl inf_le_right h1
    have h3 : (⟨a, ha⟩ : 𝔞) ∈ (IsLocalRing.maximalIdeal A) ^ n • (⊤ : Submodule A 𝔞) := by
      have h4 : (IsLocalRing.maximalIdeal A) ^ n • 𝔞 = ((IsLocalRing.maximalIdeal A) ^ n • (⊤ : Submodule A 𝔞)).map 𝔞.subtype := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      rw [h4] at h2
      obtain ⟨z, hz, hz'⟩ := h2
      have : z = ⟨a, ha⟩ := Subtype.ext hz'
      rwa [← this]
    refine Submodule.smul_induction_on (p := fun z => g z = 0) h3 (fun r hr z _ => ?_)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    rw [map_smul]; exact hn r hr z
  -- first extension, killed by (IsLocalRing.maximalIdeal A) ^ q
  obtain ⟨η, hη⟩ := ext_lin (hR b) (((IsLocalRing.maximalIdeal A) ^ q).mkQ ∘ₗ 𝔞.subtype) (Z.subtype ∘ₗ g) (fun x hx => by
    have : (x : A) ∈ (IsLocalRing.maximalIdeal A) ^ q := (Submodule.Quotient.mk_eq_zero _).mp hx
    have := hAR x x.2 this
    simp only [LinearMap.comp_apply]
    rw [show g x = 0 from this, map_zero])
  -- correct the coboundary
  let 𝔠 : Ideal A := 𝔞 ⊔ (IsLocalRing.maximalIdeal A) ^ q
  let dη : A →ₗ[A] R.cocomplex.X (b + 1) :=
    (R.cocomplex.d b (b + 1)).hom ∘ₗ η ∘ₗ ((IsLocalRing.maximalIdeal A) ^ q).mkQ
  have hd1 : 𝔠 ≤ LinearMap.ker dη := by
    refine sup_le (fun a ha => ?_) (fun a ha => ?_)
    · have h1 := hη ⟨a, ha⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
      change (R.cocomplex.d b (b + 1)).hom (η (((IsLocalRing.maximalIdeal A) ^ q).mkQ a)) = 0
      rw [h1]
      exact (g ⟨a, ha⟩).2.1
    · have : ((IsLocalRing.maximalIdeal A) ^ q).mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
      change (R.cocomplex.d b (b + 1)).hom (η (((IsLocalRing.maximalIdeal A) ^ q).mkQ a)) = 0
      rw [this, map_zero, map_zero]
  obtain ⟨ψ, hψ⟩ := cocycle_factor N R b h (A ⧸ 𝔠) ⟨q, fun a ha x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk 𝔠 (a * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact 𝔠.mul_mem_right _ (le_sup_right (a := 𝔞) ha)⟩
    (𝔠.liftQ dη hd1) (fun x => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact congrArg (fun f => f.hom (η (((IsLocalRing.maximalIdeal A) ^ q).mkQ x)))
        (R.cocomplex.d_comp_d b (b + 1) (b + 2)))
  let G : A →ₗ[A] R.cocomplex.X b := η ∘ₗ ((IsLocalRing.maximalIdeal A) ^ q).mkQ - ψ ∘ₗ 𝔠.mkQ
  have hG : ∀ a, G a ∈ Z := by
    intro a
    refine ⟨?_, (mem_Gs_iff S hS _).mpr ⟨q, fun c hc => ?_⟩⟩
    · change (R.cocomplex.d b (b + 1)).hom (η (((IsLocalRing.maximalIdeal A) ^ q).mkQ a) - ψ (𝔠.mkQ a)) = 0
      rw [map_sub, hψ]
      exact sub_self (dη a)
    · rw [← map_smul]
      have h1 : c • a ∈ (IsLocalRing.maximalIdeal A) ^ q := Ideal.mul_mem_right _ _ hc
      change η (((IsLocalRing.maximalIdeal A) ^ q).mkQ (c • a)) - ψ (𝔠.mkQ (c • a)) = 0
      rw [show ((IsLocalRing.maximalIdeal A) ^ q).mkQ (c • a) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr h1,
        show 𝔠.mkQ (c • a) = 0 from
          (Submodule.Quotient.mk_eq_zero _).mpr (le_sup_right (a := 𝔞) h1), map_zero, map_zero,
        sub_zero]
  refine ⟨G.codRestrict Z hG, fun a ha => Subtype.ext ?_⟩
  have h1 := hη ⟨a, ha⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
  change η (((IsLocalRing.maximalIdeal A) ^ q).mkQ a) - ψ (𝔠.mkQ a) = _
  rw [h1, show 𝔠.mkQ a = 0 from
          (Submodule.Quotient.mk_eq_zero _).mpr (le_sup_left (b := (IsLocalRing.maximalIdeal A) ^ q) ha), map_zero, sub_zero]

/-- **No gaps** for complete modules. -/
theorem gap (N : ModuleCat.{u} A) [IsAdicComplete (IsLocalRing.maximalIdeal A) N] (s b : ℕ)
    (hb : ¬ Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) N b))
    (hc : ¬ Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) N (s + 1 + 1 + b)))
    (hmid : ∀ j, b < j → j < s + 1 + 1 + b → Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) N j)) :
    False := by
  let R : InjectiveResolution N := InjectiveResolution.of N
  have hR : ∀ j, Module.Injective A (R.cocomplex.X j) := fun j =>
    Module.injective_module_of_injective_object (R := A) (M := R.cocomplex.X j)
      (inj := R.injective j)
  let dd : ∀ i j, R.cocomplex.X i →ₗ[A] R.cocomplex.X j := fun i j => (R.cocomplex.d i j).hom
  have hdd : ∀ i j k x, dd j k (dd i j x) = 0 := fun i j k x =>
    congrArg (fun f => f.hom x) (R.cocomplex.d_comp_d i j k)
  have hex : ∀ j x, dd (j + 1) (j + 2) x = 0 → ∃ y, dd j (j + 1) y = x := fun j x hx =>
    (ShortComplex.moduleCat_exact_iff _).mp (R.exact_succ j) x hx
  obtain ⟨S, hS⟩ : ((IsLocalRing.maximalIdeal A)).FG := IsNoetherian.noetherian _
  have hS : Ideal.span (S : Set A) = (IsLocalRing.maximalIdeal A) := hS
  have hSm : ∀ y ∈ (S : Set A), y ∈ (IsLocalRing.maximalIdeal A) := fun y hy => hS ▸ Ideal.subset_span hy
  have soc : ∀ {J : Type u} [AddCommGroup J] [Module A J] (x : J), (∀ a ∈ (IsLocalRing.maximalIdeal A), a • x = 0) →
      x ∈ Gs (S : Set A) J := fun x hx => (mem_Gs_iff _ hS x).mpr ⟨1, by simpa using hx⟩
  -- nonzero classes
  obtain ⟨α, hα⟩ : ∃ α : Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) N b, α ≠ 0 := by
    by_contra hh; push Not at hh; exact hb (subsingleton_of_forall_eq 0 hh)
  obtain ⟨β, hβ⟩ : ∃ α : Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) N (s + 1 + 1 + b), α ≠ 0 := by
    by_contra hh; push Not at hh; exact hc (subsingleton_of_forall_eq 0 hh)
  obtain ⟨wh, hwh, rfl⟩ := R.extMk_surjective α (b + 1) rfl
  obtain ⟨uh, huh, rfl⟩ := R.extMk_surjective β (s + 1 + 1 + b + 1) rfl
  let u : R.cocomplex.X (s + 1 + 1 + b) := uh.hom (1 : (IsLocalRing.ResidueField A))
  let w : R.cocomplex.X b := wh.hom (1 : (IsLocalRing.ResidueField A))
  have hum : ∀ a ∈ (IsLocalRing.maximalIdeal A), a • u = 0 := fun a ha => by
    change a • uh.hom (1 : (IsLocalRing.ResidueField A)) = 0
    rw [← map_smul, kk_smul_one a ha, map_zero]
  have hwm : ∀ a ∈ (IsLocalRing.maximalIdeal A), a • w = 0 := fun a ha => by
    change a • wh.hom (1 : (IsLocalRing.ResidueField A)) = 0
    rw [← map_smul, kk_smul_one a ha, map_zero]
  have hdu : dd (s + 1 + 1 + b) (s + 1 + 1 + b + 1) u = 0 :=
    congrArg (fun f => f.hom (1 : (IsLocalRing.ResidueField A))) huh
  have hdw : dd b (b + 1) w = 0 := congrArg (fun f => f.hom (1 : (IsLocalRing.ResidueField A))) hwh
  -- `u` is not a coboundary in the torsion complex
  have hu1 : ∀ i, i + 1 = s + 1 + 1 + b → ∀ v ∈ Gs (S : Set A) (R.cocomplex.X i),
      dd i (s + 1 + 1 + b) v ≠ u := by
    intro i hi v hv hvu
    obtain ⟨v', h1, h2⟩ := socle_lift N R hR (s + b) i (s + 1 + 1 + b) (by omega) (by omega)
      (hmid i (by omega) (by omega)) v ((mem_Gs_iff _ hS v).mp hv) (fun a ha => by
        rw [show (R.cocomplex.d i (s + 1 + 1 + b)).hom v = u from hvu]; exact hum a ha)
    obtain ⟨g, hg⟩ := exists_soc v' h1
    apply hβ
    rw [R.extMk_eq_zero_iff uh _ rfl huh i hi]
    refine ⟨ModuleCat.ofHom g, ?_⟩
    apply ModuleCat.hom_ext
    apply kk_ext
    change (R.cocomplex.d i (s + 1 + 1 + b)).hom (g 1) = u
    rw [hg, h2]; exact hvu
  let Z := (LinearMap.ker (R.cocomplex.d b (b + 1)).hom ⊓ Gs (S : Set A) (R.cocomplex.X b) :
    Submodule A (R.cocomplex.X b))
  have hZ : Module.Injective A Z :=
    cocycles_injective N R hR b (hmid (b + 1) (by omega) (by omega)) S hS
  let i₀ := s + 1 + b
  have hi₀ : i₀ + 1 = s + 1 + 1 + b := by omega
  let B : Submodule A (R.cocomplex.X (s + 1 + 1 + b)) :=
    (Gs (S : Set A) (R.cocomplex.X i₀)).map (dd i₀ (s + 1 + 1 + b))
  have huB : u ∉ B := by
    rintro ⟨v, hv, hvu⟩
    exact hu1 i₀ hi₀ v hv hvu
  obtain ⟨g1, hg1⟩ := exists_soc (B.mkQ u) (fun a ha => by rw [← map_smul, hum a ha, map_zero])
  obtain ⟨g2, hg2⟩ := exists_soc (⟨w, hdw, soc w hwm⟩ : Z) (fun a ha => Subtype.ext (hwm a ha))
  obtain ⟨f1, hf1⟩ := ext_lin hZ g1 g2 (fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0, map_zero]
    · exfalso
      obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (R := A) x⁻¹
      have h1 : a • x = (1 : (IsLocalRing.ResidueField A)) := by
        rw [Algebra.smul_def]
        change IsLocalRing.residue A a * x = 1
        rw [ha, inv_mul_cancel₀ hx0]
      have h2 : g1 1 = 0 := by rw [← h1, map_smul, hx, smul_zero]
      rw [hg1] at h2
      exact huB ((Submodule.Quotient.mk_eq_zero _).mp h2))
  let f : R.cocomplex.X (s + 1 + 1 + b) →ₗ[A] R.cocomplex.X b := Z.subtype ∘ₗ f1 ∘ₗ B.mkQ
  have hfu : f u = w := by
    change ((f1 (B.mkQ u) : Z) : R.cocomplex.X b) = w
    rw [← hg1, hf1, hg2]
  obtain ⟨c0, c1⟩ := core (fun j => R.cocomplex.X j) dd hR hex hdd (S : Set A) S.finite_toSet
    (fun y hy => adic_good N R y (hSm y hy)) (s + 1) b f
    (by
      intro i x hx
      by_cases hi : i + 1 = s + 1 + 1 + b
      · obtain rfl : i = i₀ := by omega
        have : B.mkQ (dd i₀ (s + 1 + 1 + b) x) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, hx, rfl⟩
        change ((f1 (B.mkQ (dd i₀ (s + 1 + 1 + b) x)) : Z) : R.cocomplex.X b) = 0
        rw [this, map_zero]; rfl
      · have : dd i (s + 1 + 1 + b) x = 0 := by
          change (R.cocomplex.d i (s + 1 + 1 + b)).hom x = 0
          rw [R.cocomplex.shape _ _ (by simpa using hi)]; rfl
        rw [this, map_zero])
    (fun x _ => (f1 (B.mkQ x)).2.1) u (soc u hum) hdu
  rw [hfu] at c0 c1
  rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · apply hα
    have : wh = 0 := by
      apply ModuleCat.hom_ext
      apply kk_ext
      exact c0 hb0
    subst this
    exact R.extMk_zero _ _
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨k, hk⟩ := c1 b' rfl
    apply hα
    rw [R.extMk_eq_zero_iff wh _ rfl hwh b' rfl]
    refine ⟨uh ≫ ModuleCat.ofHom k, ?_⟩
    apply ModuleCat.hom_ext
    apply kk_ext
    exact hk.symm

end Bridge
section Compare

open Abelian TensorProduct

variable {A : Type u} [CommRing A]


/-- `Ext^i(L, -)` vanishes iff a fixed matrix complex is exact (Hom form). -/
lemma mat_hom' [IsNoetherianRing A] (i : ℕ) : ∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Finite A L],
    ∃ (a b c : ℕ) (f : (Fin b → A) →ₗ[A] (Fin a → A)) (g : (Fin c → A) →ₗ[A] (Fin b → A)),
      f ∘ₗ g = 0 ∧ ∀ X : ModuleCat.{u} A, Subsingleton (Ext (ModuleCat.of A L) X i) ↔
        ∀ φ : (Fin b → A) →ₗ[A] X, φ ∘ₗ g = 0 → ∃ ψ : (Fin a → A) →ₗ[A] X, ψ ∘ₗ f = φ := by
  -- presentation of a finite module
  have pres : ∀ (K : Type u) [AddCommGroup K] [Module A K] [Module.Finite A K],
      ∃ (b c : ℕ) (p : (Fin b → A) →ₗ[A] K) (g : (Fin c → A) →ₗ[A] (Fin b → A)),
        Function.Surjective p ∧ LinearMap.range g = LinearMap.ker p := by
    intro K _ _ _
    obtain ⟨b, p, hp⟩ := Module.Finite.exists_fin' A K
    obtain ⟨c, q, hq⟩ := Module.Finite.exists_fin' A (LinearMap.ker p)
    refine ⟨b, c, p, (LinearMap.ker p).subtype ∘ₗ q, hp, ?_⟩
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hq, Submodule.map_top,
      Submodule.range_subtype]
  have desc : ∀ (K : Type u) [AddCommGroup K] [Module A K] (b c : ℕ) (p : (Fin b → A) →ₗ[A] K)
      (g : (Fin c → A) →ₗ[A] (Fin b → A)), Function.Surjective p →
      LinearMap.range g = LinearMap.ker p → ∀ (X : Type u) [AddCommGroup X] [Module A X]
      (φ : (Fin b → A) →ₗ[A] X), φ ∘ₗ g = 0 → ∃ θ : K →ₗ[A] X, θ ∘ₗ p = φ := by
    intro K _ _ b c p g hp hg X _ _ φ hφ
    have hk : LinearMap.ker p ≤ LinearMap.ker φ := by
      rw [← hg]; rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun hφ x
    let e := p.quotKerEquivOfSurjective hp
    refine ⟨(LinearMap.ker p).liftQ φ hk ∘ₗ e.symm.toLinearMap, ?_⟩
    ext1 x
    have : e.symm (p (Pi.single x 1)) = Submodule.Quotient.mk (Pi.single x 1) := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    ext
    simp [this]
  induction i with
  | zero =>
    intro L _ _ _
    obtain ⟨b, c, p, g, hp, hg⟩ := pres L
    refine ⟨0, b, c, 0, g, LinearMap.zero_comp _, fun X => ?_⟩
    rw [(Ext.addEquiv₀.trans ModuleCat.homAddEquiv).toEquiv.subsingleton_congr]
    constructor
    · intro h φ hφ
      obtain ⟨θ, rfl⟩ := desc L b c p g hp hg X φ hφ
      have : θ = 0 := @Subsingleton.elim _ h _ _
      exact ⟨0, by simp [this]⟩
    · intro h
      refine subsingleton_of_forall_eq (0 : L →ₗ[A] X) fun θ => ?_
      obtain ⟨ψ, hψ⟩ := h (θ ∘ₗ p) (by
        ext1 x; ext
        have : g (Pi.single x 1) ∈ LinearMap.ker p := hg ▸ LinearMap.mem_range_self g _
        have : p (g (Pi.single x 1)) = 0 := this
        simp [this])
      ext x
      obtain ⟨y, rfl⟩ := hp x
      simpa using (LinearMap.congr_fun hψ y).symm
  | succ n ih =>
    intro L _ _ _
    obtain ⟨a, q, hq⟩ := Module.Finite.exists_fin' A L
    let S := q.shortComplexKer
    let P : ModuleCat.{u} A := ModuleCat.of A (Fin a → A)
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hq
    have hP : Projective S.X₂ := by
      change Projective (ModuleCat.of A (Fin a → A))
      infer_instance
    rcases n with _ | n
    · obtain ⟨b, c, p, g, hp, hg⟩ := pres (LinearMap.ker q)
      refine ⟨a, b, c, (LinearMap.ker q).subtype ∘ₗ p, g, ?_, fun X => ?_⟩
      · rw [LinearMap.comp_assoc, LinearMap.range_le_ker_iff.mp hg.le, LinearMap.comp_zero]
      constructor
      · intro h φ hφ
        obtain ⟨θ, rfl⟩ := desc _ b c p g hp hg X φ hφ
        let θ' : S.X₁ ⟶ X := ModuleCat.ofHom θ
        obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS X (Ext.mk₀ θ') (n₁ := 0 + 1) rfl
          (@Subsingleton.elim _ h _ _)
        obtain ⟨ψ, rfl⟩ := Ext.homEquiv₀.symm.surjective y
        simp only [Ext.homEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] at hy
        have h2 : S.f ≫ ψ = θ' := Ext.homEquiv₀.symm.injective (by simpa using hy)
        refine ⟨ψ.hom, ?_⟩
        rw [← LinearMap.comp_assoc]
        congr 1
        exact congrArg ModuleCat.Hom.hom h2
      · intro h
        refine subsingleton_of_forall_eq 0 fun x => ?_
        obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS X x
          (Ext.eq_zero_of_projective _) (n₀ := 0) rfl
        obtain ⟨θ', rfl⟩ := Ext.homEquiv₀.symm.surjective y
        let θ : LinearMap.ker q →ₗ[A] X := θ'.hom
        obtain ⟨ψ, hψ⟩ := h (θ ∘ₗ p) (by
          ext1 x; ext
          have : g (Pi.single x 1) ∈ LinearMap.ker p := hg ▸ LinearMap.mem_range_self g _
          have : p (g (Pi.single x 1)) = 0 := this
          simp [this])
        have h2 : S.f ≫ ModuleCat.ofHom ψ = θ' := by
          apply ModuleCat.hom_ext
          ext1 x
          obtain ⟨y, rfl⟩ := hp x
          exact LinearMap.congr_fun hψ y
        simp only [Ext.homEquiv₀_symm_apply]
        rw [← h2, ← Ext.mk₀_comp_mk₀, ShortComplex.ShortExact.extClass_comp_assoc]
    · obtain ⟨a', b, c, f, g, hfg, h⟩ := ih (LinearMap.ker q)
      refine ⟨a', b, c, f, g, hfg, fun X => ?_⟩
      rw [← h X]
      constructor
      · intro h
        refine subsingleton_of_forall_eq 0 fun x => ?_
        obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS X x (n₁ := n + 1 + 1) (by omega)
          (@Subsingleton.elim _ h _ _)
        rw [← hy, Ext.eq_zero_of_projective y, Ext.comp_zero]
      · intro h
        refine subsingleton_of_forall_eq 0 fun x => ?_
        obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS X x
          (Ext.eq_zero_of_projective _) (n₀ := n + 1) (by omega)
        rw [@Subsingleton.elim _ h y 0, Ext.comp_zero]

/-- the tensor form of the matrix condition -/
lemma hom_iff_exact {a b c : ℕ} (f : (Fin b → A) →ₗ[A] (Fin a → A))
    (g : (Fin c → A) →ₗ[A] (Fin b → A)) (hfg : f ∘ₗ g = 0) (X : Type u) [AddCommGroup X]
    [Module A X] :
    (∀ φ : (Fin b → A) →ₗ[A] X, φ ∘ₗ g = 0 → ∃ ψ : (Fin a → A) →ₗ[A] X, ψ ∘ₗ f = φ) ↔
      Function.Exact ((f.dualMap).rTensor X) ((g.dualMap).rTensor X) := by
  have h1 : (f.lcomp A X) ∘ₗ (dualTensorHomEquiv A (Fin a → A) X).toLinearMap =
      (dualTensorHomEquiv A (Fin b → A) X).toLinearMap ∘ₗ (f.dualMap).rTensor X := by
    apply TensorProduct.ext'
    intro φ x
    ext
    simp [dualTensorHomEquiv]
  have h2 : (g.lcomp A X) ∘ₗ (dualTensorHomEquiv A (Fin b → A) X).toLinearMap =
      (dualTensorHomEquiv A (Fin c → A) X).toLinearMap ∘ₗ (g.dualMap).rTensor X := by
    apply TensorProduct.ext'
    intro φ x
    ext
    simp [dualTensorHomEquiv]
  rw [← Function.Exact.iff_of_ladder_linearEquiv h1 h2]
  constructor
  · intro h φ
    refine ⟨fun hφ => h φ hφ, ?_⟩
    rintro ⟨ψ, rfl⟩
    change (ψ ∘ₗ f) ∘ₗ g = 0
    rw [LinearMap.comp_assoc, hfg, LinearMap.comp_zero]
  · intro h φ hφ
    exact (h φ).mp hφ

lemma exact_tensor (B : Type u) [AddCommGroup B] [Module A B] [Module.FaithfullyFlat A B]
    {Q₀ Q₁ Q₂ : Type u} [AddCommGroup Q₀] [Module A Q₀] [AddCommGroup Q₁] [Module A Q₁]
    [AddCommGroup Q₂] [Module A Q₂] (f : Q₀ →ₗ[A] Q₁) (g : Q₁ →ₗ[A] Q₂) (X : Type u)
    [AddCommGroup X] [Module A X] :
    Function.Exact (f.rTensor (B ⊗[A] X)) (g.rTensor (B ⊗[A] X)) ↔
      Function.Exact (f.rTensor X) (g.rTensor X) := by
  refine Iff.trans ?_ (Module.FaithfullyFlat.lTensor_exact_iff_exact A B _ _)
  refine (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := TensorProduct.leftComm A Q₀ B X) (e₂ := TensorProduct.leftComm A Q₁ B X)
    (e₃ := TensorProduct.leftComm A Q₂ B X) ?_ ?_).symm
  · ext; simp
  · ext; simp

variable [IsNoetherianRing A] [IsLocalRing A]


instance adic_ff : Module.FaithfullyFlat A (AdicCompletion (IsLocalRing.maximalIdeal A) A) where
  submodule_ne_top := by
    intro m hm h
    obtain rfl := IsLocalRing.eq_maximalIdeal hm
    have h1 : (AdicCompletion.eval (IsLocalRing.maximalIdeal A) A 1) (AdicCompletion.of (IsLocalRing.maximalIdeal A) A 1) = 0 := by
      have h2 : AdicCompletion.of (IsLocalRing.maximalIdeal A) A 1 ∈ ((IsLocalRing.maximalIdeal A) • ⊤ : Submodule A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) := by
        rw [h]; trivial
      refine Submodule.smul_induction_on
        (p := fun z => (AdicCompletion.eval (IsLocalRing.maximalIdeal A) A 1) z = 0) h2 (fun r hr z _ => ?_)
        (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
      rw [map_smul]
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ ((AdicCompletion.eval (IsLocalRing.maximalIdeal A) A 1) z)
      rw [← hw, ← map_smul]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      rw [pow_one]
      exact Submodule.smul_mem_smul hr trivial
    have h3 : (1 : A) ∈ ((IsLocalRing.maximalIdeal A) ^ 1 • ⊤ : Submodule A A) := (Submodule.Quotient.mk_eq_zero _).mp h1
    rw [pow_one, smul_eq_mul, Ideal.mul_top] at h3
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr h3)

lemma ext_completion (M : ModuleCat.{u} A) [Module.Finite A M] (i : ℕ) :
    Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) (ModuleCat.of A (AdicCompletion (IsLocalRing.maximalIdeal A) M)) i) ↔
      Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M i) := by
  obtain ⟨a, b, c, f, g, hfg, h⟩ := mat_hom' (A := A) i (IsLocalRing.ResidueField A)
  rw [h, h, hom_iff_exact f g hfg, hom_iff_exact f g hfg,
    ← exact_tensor (AdicCompletion (IsLocalRing.maximalIdeal A) A) f.dualMap g.dualMap M]
  let e : AdicCompletion (IsLocalRing.maximalIdeal A) A ⊗[A] M ≃ₗ[A] AdicCompletion (IsLocalRing.maximalIdeal A) M :=
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (IsLocalRing.maximalIdeal A) M).restrictScalars A
  refine Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := LinearEquiv.lTensor _ e) (e₂ := LinearEquiv.lTensor _ e)
    (e₃ := LinearEquiv.lTensor _ e) ?_ ?_
  · ext; simp
  · ext; simp

end Compare
section TorPart

open Abelian TensorProduct

variable {A : Type u} [CommRing A] [IsLocalRing A]


lemma tor_zero (M : ModuleCat.{u} A) [Module.Finite A M] [Nontrivial M] :
    ¬ Limits.IsZero (torRes A M 0) := by
  intro h
  let F := (MonoidalCategory.tensoringLeft (ModuleCat.{u} A)).obj (ModuleCat.of A (IsLocalRing.ResidueField A))
  have h1 : Limits.IsZero (F.obj M) := h.of_iso (F.leftDerivedZeroIsoSelf.app M).symm
  have h2 : Subsingleton ((IsLocalRing.ResidueField A) ⊗[A] M) := ModuleCat.subsingleton_of_isZero h1
  have h3 := (IsLocalRing.subsingleton_tensorProduct (R := A) (M := M)).mp h2
  exact not_subsingleton M h3

/-- `Tor_{n+1}` vanishes iff `k ⊗ P` is exact there -/
lemma tor_exact (M : ModuleCat.{u} A) (R : ProjectiveResolution M) (n : ℕ) :
    Limits.IsZero (torRes A M (n + 1)) ↔
      Function.Exact ((R.complex.d (n + 2) (n + 1)).hom.lTensor (IsLocalRing.ResidueField A))
        ((R.complex.d (n + 1) n).hom.lTensor (IsLocalRing.ResidueField A)) := by
  let F := (MonoidalCategory.tensoringLeft (ModuleCat.{u} A)).obj (ModuleCat.of A (IsLocalRing.ResidueField A))
  have e := R.isoLeftDerivedObj F (n + 1)
  have h1 : Limits.IsZero (torRes A M (n + 1)) ↔
      ((F.mapHomologicalComplex _).obj R.complex).ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact e.isZero_iff
  rw [h1, HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

lemma lin_kk {V W : Type u} [AddCommGroup V] [Module (IsLocalRing.ResidueField A) V] [Module A V] [IsScalarTower A (IsLocalRing.ResidueField A) V]
    [AddCommGroup W] [Module (IsLocalRing.ResidueField A) W] [Module A W] [IsScalarTower A (IsLocalRing.ResidueField A) W] (f : V →ₗ[A] W) :
    ∃ g : V →ₗ[(IsLocalRing.ResidueField A)] W, ∀ x, g x = f x := by
  refine ⟨{ f with map_smul' := fun c x => ?_ }, fun _ => rfl⟩
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  have h1 : ∀ (U : Type u) [AddCommGroup U] [Module (IsLocalRing.ResidueField A) U] [Module A U] [IsScalarTower A (IsLocalRing.ResidueField A) U]
      (y : U), IsLocalRing.residue A a • y = a • y := fun U _ _ _ _ y => by
    rw [← algebraMap_smul (IsLocalRing.ResidueField A) a y]; rfl
  change f (IsLocalRing.residue A a • x) = IsLocalRing.residue A a • f x
  rw [h1, h1, map_smul]

lemma tor_ext (M : ModuleCat.{u} A) (n : ℕ) :
    Limits.IsZero (torRes A M (n + 1)) ↔
      Subsingleton (Ext M (ModuleCat.of A (IsLocalRing.ResidueField A)) (n + 1)) := by
  let R : ProjectiveResolution M := ProjectiveResolution.of M
  rw [tor_exact M R n]
  let P := fun j => R.complex.X j
  let δ : ∀ i j, P i →ₗ[A] P j := fun i j => (R.complex.d i j).hom
  let δk : ∀ i j, ((IsLocalRing.ResidueField A) ⊗[A] P i) →ₗ[(IsLocalRing.ResidueField A)] ((IsLocalRing.ResidueField A) ⊗[A] P j) := fun i j => (δ i j).baseChange (IsLocalRing.ResidueField A)
  -- extension of a map to `k`
  let up : ∀ j, (P j →ₗ[A] (IsLocalRing.ResidueField A)) → ((IsLocalRing.ResidueField A) ⊗[A] P j →ₗ[(IsLocalRing.ResidueField A)] (IsLocalRing.ResidueField A)) := fun j f =>
    LinearMap.liftBaseChange (IsLocalRing.ResidueField A) f
  have hup : ∀ j f (c : (IsLocalRing.ResidueField A)) x, up j f (c ⊗ₜ x) = c * f x := fun j f c x => by simp [up]
  constructor
  · intro h
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨f, hf, rfl⟩ := R.extMk_surjective x (n + 2) rfl
    rw [R.extMk_eq_zero_iff f _ rfl hf n rfl]
    have hf' : ∀ x, f.hom (δ (n + 2) (n + 1) x) = 0 := fun x =>
      congrArg (fun g => g.hom x) hf
    have hk : LinearMap.ker (δk (n + 1) n) ≤ LinearMap.ker (up (n + 1) f.hom) := by
      intro t ht
      obtain ⟨s, rfl⟩ := (h t).mp ht
      change up (n + 1) f.hom ((δ (n + 2) (n + 1)).lTensor (IsLocalRing.ResidueField A) s) = 0
      clear ht
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul c x => rw [LinearMap.lTensor_tmul, hup, hf', mul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    obtain ⟨l, hl⟩ := LinearMap.exists_extend
      ((LinearMap.ker (δk (n + 1) n)).liftQ (up (n + 1) f.hom) hk ∘ₗ
        (LinearMap.quotKerEquivRange (δk (n + 1) n)).symm.toLinearMap)
    have hl' : ∀ t, l (δk (n + 1) n t) = up (n + 1) f.hom t := by
      intro t
      have := LinearMap.congr_fun hl ⟨δk (n + 1) n t, LinearMap.mem_range_self _ t⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply] at this
      rw [this, LinearMap.comp_apply]
      have h3 : (LinearMap.quotKerEquivRange (δk (n + 1) n)).symm
          ⟨δk (n + 1) n t, LinearMap.mem_range_self _ t⟩ = Submodule.Quotient.mk t := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      change (LinearMap.ker (δk (n + 1) n)).liftQ (up (n + 1) f.hom) hk
        ((LinearMap.quotKerEquivRange (δk (n + 1) n)).symm _) = _
      rw [h3]; rfl
    refine ⟨ModuleCat.ofHom ((l.restrictScalars A) ∘ₗ (TensorProduct.mk A (IsLocalRing.ResidueField A) (P n) 1)), ?_⟩
    ext x
    have := hl' (1 ⊗ₜ x)
    rw [hup, one_mul] at this
    exact this
  · intro h t
    constructor
    · intro ht
      by_contra hnt
      have hnt' : t ∉ LinearMap.range (δk (n + 2) (n + 1)) := hnt
      obtain ⟨θ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hnt'
      let f : P (n + 1) →ₗ[A] (IsLocalRing.ResidueField A) := (θ.restrictScalars A) ∘ₗ (TensorProduct.mk A (IsLocalRing.ResidueField A) (P (n + 1)) 1)
      have hf : R.complex.d (n + 2) (n + 1) ≫ ModuleCat.ofHom f = 0 := by
        ext x
        exact h2 ⟨1 ⊗ₜ x, rfl⟩
      obtain ⟨g, hg⟩ := (R.extMk_eq_zero_iff (ModuleCat.ofHom f) (n + 2) rfl hf n rfl).mp
        (Subsingleton.elim _ _)
      have hg' : ∀ x, g.hom (δ (n + 1) n x) = f x := fun x => congrArg (fun q => q.hom x) hg
      have key : ∀ s, θ s = up n g.hom (δk (n + 1) n s) := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul c x =>
          have e1 : (c ⊗ₜ[A] x : (IsLocalRing.ResidueField A) ⊗[A] P (n + 1)) = c • ((1 : (IsLocalRing.ResidueField A)) ⊗ₜ[A] x) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have e2 : δk (n + 1) n (c ⊗ₜ x) = c ⊗ₜ (δ (n + 1) n x) := rfl
          rw [e2, hup, hg', e1, map_smul]; rfl
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      apply h1
      rw [key t]
      exact (congrArg _ ht).trans (map_zero _)
    · rintro ⟨s, rfl⟩
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have : (R.complex.d (n + 1) n).hom ∘ₗ (R.complex.d (n + 2) (n + 1)).hom = 0 :=
        congrArg ModuleCat.Hom.hom (R.complex.d_comp_d (n + 2) (n + 1) n)
      rw [this, LinearMap.lTensor_zero, LinearMap.zero_apply]

lemma pd_of_ext [IsNoetherianRing A] (n : ℕ) : ∀ (M : ModuleCat.{u} A) [Module.Finite A M],
    Subsingleton (Ext M (ModuleCat.of A (IsLocalRing.ResidueField A)) (n + 1)) → HasProjectiveDimensionLT M (n + 1) := by
  induction n with
  | zero =>
    intro M _ h
    obtain ⟨a, q, hq⟩ := Module.Finite.exists_fin' A M
    have hS : q.shortComplexKer.ShortExact := LinearMap.shortExact_shortComplexKer hq
    have hinj : Function.Injective ((LinearMap.ker q).subtype.lTensor (IsLocalRing.ResidueField A)) := by
      let l : ((IsLocalRing.ResidueField A) ⊗[A] LinearMap.ker q) →ₗ[(IsLocalRing.ResidueField A)] ((IsLocalRing.ResidueField A) ⊗[A] (Fin a → A)) :=
        (LinearMap.ker q).subtype.baseChange (IsLocalRing.ResidueField A)
      change Function.Injective l
      rw [injective_iff_map_eq_zero]
      intro t ht
      by_contra hne
      have hnt' : t ∉ (⊥ : Submodule (IsLocalRing.ResidueField A) ((IsLocalRing.ResidueField A) ⊗[A] LinearMap.ker q)) := hne
      obtain ⟨θ, h1, -⟩ := Submodule.exists_le_ker_of_notMem hnt'
      let f : LinearMap.ker q →ₗ[A] (IsLocalRing.ResidueField A) :=
        (θ.restrictScalars A) ∘ₗ (TensorProduct.mk A (IsLocalRing.ResidueField A) (LinearMap.ker q) 1)
      let f' : q.shortComplexKer.X₁ ⟶ ModuleCat.of A (IsLocalRing.ResidueField A) := ModuleCat.ofHom f
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of A (IsLocalRing.ResidueField A)) (Ext.mk₀ f')
        (n₁ := 0 + 1) rfl (@Subsingleton.elim _ h _ _)
      obtain ⟨ψ, rfl⟩ := Ext.homEquiv₀.symm.surjective y
      simp only [Ext.homEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] at hy
      have h2 : q.shortComplexKer.f ≫ ψ = f' :=
        Ext.homEquiv₀.symm.injective (by simpa using hy)
      let ψ' : (Fin a → A) →ₗ[A] (IsLocalRing.ResidueField A) := ψ.hom
      have h3 : ∀ x : LinearMap.ker q, ψ' x = f x := fun x => congrArg (fun q => q.hom x) h2
      have key : ∀ s, θ s = LinearMap.liftBaseChange (IsLocalRing.ResidueField A) ψ' (l s) := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul c x =>
          have e1 : (c ⊗ₜ[A] x : (IsLocalRing.ResidueField A) ⊗[A] LinearMap.ker q) = c • ((1 : (IsLocalRing.ResidueField A)) ⊗ₜ[A] x) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have e2 : l (c ⊗ₜ x) = c ⊗ₜ (x : Fin a → A) := rfl
          rw [e2, LinearMap.liftBaseChange_tmul, h3, e1, map_smul]; rfl
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      apply h1
      rw [key t, ht, map_zero]
    have hex : Function.Exact (LinearMap.ker q).subtype q := q.exact_subtype_ker_map
    have : Module.Free A M := Module.free_of_lTensor_residueField_injective _ _ hq hex hinj
    have : Projective M := by
      have : Module.Projective A M := inferInstance
      exact (IsProjective.iff_projective M).mp this
    exact inferInstanceAs (HasProjectiveDimensionLT M 1)
  | succ n ih =>
    intro M _ h
    obtain ⟨a, q, hq⟩ := Module.Finite.exists_fin' A M
    have hS : q.shortComplexKer.ShortExact := LinearMap.shortExact_shortComplexKer hq
    have hP : Projective q.shortComplexKer.X₂ := by
      change Projective (ModuleCat.of A (Fin a → A))
      infer_instance
    have : Module.Finite A q.shortComplexKer.X₁ := by
      change Module.Finite A (LinearMap.ker q)
      infer_instance
    have h1 := ih q.shortComplexKer.X₁ (by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS _ x (n₁ := n + 1 + 1) (by omega)
        (@Subsingleton.elim _ h _ _)
      rw [← hy, Ext.eq_zero_of_projective y, Ext.comp_zero])
    exact (hS.hasProjectiveDimensionLT_X₃_iff n hP).mpr h1

end TorPart
section Bass

open Abelian

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- dévissage over an ideal -/
lemma devissage (𝔟 : Ideal A) (N : ModuleCat.{u} A) (j : ℕ)
    (h : ∀ q : Ideal A, q.IsPrime → 𝔟 ≤ q → Subsingleton (Ext (ModuleCat.of A (A ⧸ q)) N j))
    (L : Type u) [AddCommGroup L] [Module A L] [hL : Module.Finite A L] :
    (∀ a ∈ 𝔟, ∀ x : L, a • x = 0) → Subsingleton (Ext (ModuleCat.of A L) N j) := by
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A (M := L)
    (motive := fun L _ _ _ => (∀ a ∈ 𝔟, ∀ x : L, a • x = 0) →
      Subsingleton (Ext (ModuleCat.of A L) N j)) hL ?_ ?_ ?_
  · intro L _ _ _ _ _
    have : Limits.IsZero (ModuleCat.of A L) := ModuleCat.isZero_of_subsingleton _
    refine subsingleton_of_forall_eq 0 fun x => ?_
    rw [← x.mk₀_id_comp, this.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
  · intro L _ _ _ p e hn
    refine ext_iso_sub e.toModuleIso N j (h p.asIdeal p.2 fun a ha => ?_)
    have := hn a ha (e.symm (Ideal.Quotient.mk _ 1))
    rw [← map_smul, LinearEquiv.map_eq_zero_iff] at this
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [Algebra.smul_def] using this
  · intro L₁ _ _ _ L₂ _ _ _ L₃ _ _ _ f g hf hg hfg h1 h3 hn
    let S := ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hfg hf hg
    refine ext_mid_sub hS N j (h1 fun a ha x => hf ?_) (h3 fun a ha x => ?_)
    · rw [map_smul, hn a ha, map_zero]
    · obtain ⟨y, rfl⟩ := hg x
      rw [← map_smul, hn a ha, map_zero]


lemma mk0_smul_comp {X Y : ModuleCat.{u} A} {j : ℕ} (e : Ext X Y j) (x : A) :
    (Ext.mk₀ (x • 𝟙 X)).comp e (zero_add j) = x • e := by
  simp [Ext.mk₀_smul]

lemma bass_prime (M : ModuleCat.{u} A) [Module.Finite A M] (i : ℕ)
    (h : ∀ j ≥ i, Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M j)) (p : Ideal A) :
    p.IsPrime → ∀ j ≥ i, Subsingleton (Ext (ModuleCat.of A (A ⧸ p)) M j) := by
  induction p using WellFoundedGT.induction with
  | ind p ih =>
    intro hp j hj
    by_cases hpm : p = (IsLocalRing.maximalIdeal A)
    · subst hpm; exact h j hj
    obtain ⟨x, hxm, hxp⟩ : ∃ x ∈ (IsLocalRing.maximalIdeal A), x ∉ p := by
      by_contra hh
      push Not at hh
      exact hpm (le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top) hh)
    have hreg : IsSMulRegular (A ⧸ p) x := by
      rw [isSMulRegular_iff_right_eq_zero_of_smul]
      intro y hy
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have : x * y ∈ p := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hy
      exact (hp.mem_or_mem this).resolve_left hxp
    have hS := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of A (A ⧸ p)) hreg
    have h3 : Subsingleton (Ext ((ModuleCat.of A (A ⧸ p)).smulShortComplex x).X₃ M (1 + j)) := by
      refine devissage (p ⊔ Ideal.span {x}) M (1 + j) (fun q hq hle => ?_)
        (QuotSMulTop x (A ⧸ p)) ?_
      · refine ih q (lt_of_le_of_ne (le_sup_left.trans hle) ?_) hq (1 + j) (by omega)
        rintro rfl
        exact hxp (hle (le_sup_right (a := p) (Ideal.mem_span_singleton_self x)))
      · intro a ha y
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_smul]
        refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
        obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
        obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hc
        have : (b + d * x) • (Ideal.Quotient.mk p y) = x • (Ideal.Quotient.mk p (d * y)) := by
          change Ideal.Quotient.mk p ((b + d * x) * y) = Ideal.Quotient.mk p (x * (d * y))
          rw [Ideal.Quotient.eq]
          have : (b + d * x) * y - x * (d * y) = b * y := by ring
          rw [this]; exact p.mul_mem_right _ hb
        rw [this]
        exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
    -- Nakayama
    have hN : (⊤ : Submodule A (Ext (ModuleCat.of A (A ⧸ p)) M j)) ≤
        (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A (Ext (ModuleCat.of A (A ⧸ p)) M j)) := by
      intro e _
      obtain ⟨e', he'⟩ := Ext.contravariant_sequence_exact₁ hS M (n₁ := 1 + j) e rfl
        (@Subsingleton.elim _ h3 _ _)
      have : x • (show Ext (ModuleCat.of A (A ⧸ p)) M j from e') = e := by
        rw [← he']
        exact (mk0_smul_comp (X := ModuleCat.of A (A ⧸ p)) e' x).symm
      rw [← this]
      exact Submodule.smul_mem_smul hxm trivial
    have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal A) ⊤ (Module.Finite.fg_top) hN
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    exact subsingleton_of_forall_eq 0 fun x => (Submodule.mem_bot A).mp (this ▸ Submodule.mem_top)

lemma id_of_ideals (n : ℕ) : ∀ (M : ModuleCat.{u} A),
    (∀ I : Ideal A, Subsingleton (Ext (ModuleCat.of A (A ⧸ I)) M (n + 1))) →
      HasInjectiveDimensionLT M (n + 1) := by
  induction n with
  | zero =>
    intro M h
    have : Module.Injective A M := by
      apply Module.Baer.injective
      intro I g
      have hq : Function.Surjective (Submodule.mkQ I) := Submodule.mkQ_surjective _
      let S := ModuleCat.shortComplexOfCompEqZero (Submodule.subtype I) (Submodule.mkQ I)
        (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero I).mpr x.2)
      have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
        (LinearMap.exact_subtype_mkQ I) I.injective_subtype hq
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS M (n₁ := 0 + 1)
        (Ext.mk₀ (show S.X₁ ⟶ M from ModuleCat.ofHom g)) rfl (@Subsingleton.elim _ (h I) _ _)
      obtain ⟨ψ, rfl⟩ := Ext.homEquiv₀.symm.surjective y
      simp only [Ext.homEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] at hy
      have h2 : S.f ≫ ψ = (show S.X₁ ⟶ M from ModuleCat.ofHom g) :=
        Ext.homEquiv₀.symm.injective (by simpa using hy)
      exact ⟨ψ.hom, fun x hx => congrArg (fun q => q.hom (⟨x, hx⟩ : I)) h2⟩
    have : Injective M := Module.injective_object_of_injective_module (R := A) (M := M)
    exact inferInstanceAs (HasInjectiveDimensionLT M 1)
  | succ n ih =>
    intro M h
    let S := ShortComplex.mk _ _ (Limits.cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel S.f) }
    have h2 : Injective S.X₂ := by
      change Injective (Injective.under M); infer_instance
    refine (hS.hasInjectiveDimensionLT_X₃_iff n h2).mp (ih _ fun I => ?_)
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of A (A ⧸ I)) hS x
      (n₁ := n + 1 + 1) rfl (@Subsingleton.elim _ (h I) _ _)
    rw [← hy, Ext.eq_zero_of_injective y, Ext.zero_comp]

lemma bass (M : ModuleCat.{u} A) [Module.Finite A M] (i : ℕ)
    (h : ∀ j ≥ i, Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M j)) : HasInjectiveDimensionLT M i := by
  have h1 : ∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Finite A L],
      ∀ j ≥ i, Subsingleton (Ext (ModuleCat.of A L) M j) := fun L _ _ _ j hj =>
    devissage ⊥ M j (fun q hq _ => bass_prime M i h q hq j hj) L (fun a ha x => by
      rw [Ideal.mem_bot.mp ha, zero_smul])
  rcases i with _ | i
  · rw [hasInjectiveDimensionLT_zero_iff_isZero, Limits.IsZero.iff_id_eq_zero]
    apply Ext.homEquiv₀.symm.injective
    exact @Subsingleton.elim _ (h1 M 0 le_rfl) _ _
  · exact id_of_ideals i M fun I => h1 _ _ le_rfl

lemma smul_lt (M : ModuleCat.{u} A) [Module.Finite A M] [Nontrivial M] :
    (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A M) < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun h => ?_
  have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal A) (⊤ : Submodule A M)
    (Module.Finite.fg_top) h.ge (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  exact top_ne_bot this

lemma supp_kk : Module.support A (ModuleCat.of A (IsLocalRing.ResidueField A)) = PrimeSpectrum.zeroLocus ((IsLocalRing.maximalIdeal A) : Set A) := by
  change Module.support A (A ⧸ (IsLocalRing.maximalIdeal A)) = _
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]

lemma depth_le_iff (M : ModuleCat.{u} A) [Module.Finite A M] [Nontrivial M] (i : ℕ) :
    depth A M ≤ i ↔ ∃ j ≤ i, ¬ Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M j) := by
  have : Module.Finite A (ModuleCat.of A (IsLocalRing.ResidueField A)) := inferInstanceAs (Module.Finite A (A ⧸ (IsLocalRing.maximalIdeal A)))
  constructor
  · intro h
    by_contra hh
    push Not at hh
    obtain ⟨rs, h1, h2, h3⟩ := ModuleCat.exists_isRegular_of_exists_subsingleton_ext (IsLocalRing.maximalIdeal A) (i + 1) M
      (smul_lt M) (ModuleCat.of A (IsLocalRing.ResidueField A)) supp_kk (fun j hj => hh j (by omega))
    have : ((i + 1 : ℕ) : ℕ∞) ≤ depth A M := by
      rw [← h1]
      exact le_iSup_of_le rs (le_iSup_of_le h2 (le_iSup_of_le h3 le_rfl))
    have := Nat.cast_le.mp (this.trans h)
    omega
  · rintro ⟨j, hj, hne⟩
    refine iSup_le fun rs => iSup_le fun h2 => iSup_le fun h3 => ?_
    refine Nat.cast_le.mpr ?_
    by_contra hlt
    exact hne (ModuleCat.subsingleton_ext_of_exists_isRegular (IsLocalRing.maximalIdeal A) (ModuleCat.of A (IsLocalRing.ResidueField A)) supp_kk.le M
      (smul_lt M) rs h2 h3 j (by omega))

lemma no_gap (M : ModuleCat.{u} A) [Module.Finite A M] (i b c : ℕ) (hbi : b < i) (hic : i < c)
    (hb : ¬ Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M b))
    (hc : ¬ Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M c)) :
    ¬ Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M i) := by
  classical
  intro hi
  have hcx : ∃ n, i < n ∧ ¬ Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M n) := ⟨c, hic, hc⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hcx
  have h3 : ∀ n, i < n → n < Nat.find hcx → Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M n) :=
    fun n hn hn' => by
      by_contra hh
      exact Nat.find_min hcx hn' ⟨hn, hh⟩
  set c' := Nat.find hcx
  let P : ℕ → Prop := fun n => ¬ Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M n)
  have h4 : P (Nat.findGreatest P i) := Nat.findGreatest_spec hbi.le hb
  have h5 : Nat.findGreatest P i ≤ i := Nat.findGreatest_le i
  have h6 : ∀ n, Nat.findGreatest P i < n → n ≤ i → Subsingleton (Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M n) :=
    fun n hn hn' => by
      by_contra hh
      exact Nat.findGreatest_is_greatest hn hn' hh
  set b' := Nat.findGreatest P i
  have h7 : b' ≠ i := fun h => h4 (h ▸ hi)
  obtain ⟨s, hs⟩ : ∃ s, c' = s + 1 + 1 + b' := ⟨c' - 2 - b', by omega⟩
  have hcomp : IsAdicComplete (IsLocalRing.maximalIdeal A) (ModuleCat.of A (AdicCompletion (IsLocalRing.maximalIdeal A) M)) :=
    AdicCompletion.isAdicComplete (I := (IsLocalRing.maximalIdeal A)) (M := M) (IsNoetherian.noetherian _)
  refine gap (ModuleCat.of A (AdicCompletion (IsLocalRing.maximalIdeal A) M)) s b' ?_ ?_ ?_
  · rw [ext_completion]; exact h4
  · rw [ext_completion, ← hs]; exact h2
  · intro j hj1 hj2
    rw [ext_completion]
    rcases le_or_gt j i with h | h
    · exact h6 j hj1 h
    · exact h3 j h (hs ▸ hj2)

end Bass

theorem dictionary :
    ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      (M : ModuleCat.{u} A) [Module.Finite A M] [Nontrivial M],
      -- `j^! 𝓜` has nonzero cohomology exactly in degrees `[depth M, id M]`
      (∀ i : ℕ,
        Nontrivial (Abelian.Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M i) ↔
          (depth A M ≤ i ∧ ((i : ℕ∞) : WithBot ℕ∞) ≤ injectiveDimension M)) ∧
      -- `L j^* 𝓜` has nonzero cohomology exactly in degrees `[-pd M, -width M]`
      (∀ i : ℕ,
        ¬ Limits.IsZero (torRes A M i) ↔
          (width A M ≤ i ∧ ((i : ℕ∞) : WithBot ℕ∞) ≤ projectiveDimension M)) := by
  intro A _ _ _ M _ _
  constructor
  · intro i
    rw [← not_subsingleton_iff_nontrivial, depth_le_iff,
      show ((i : ℕ∞) : WithBot ℕ∞) = ((i : ℕ) : WithBot ℕ∞) from rfl, injectiveDimension_ge_iff]
    constructor
    · intro h
      exact ⟨⟨i, le_rfl, h⟩, fun hlt => h (HasInjectiveDimensionLT.subsingleton M i i le_rfl _)⟩
    · rintro ⟨⟨b, hb, hb'⟩, hid⟩ hi
      obtain ⟨c, hc, hc'⟩ : ∃ c ≥ i, ¬ Subsingleton
          (Abelian.Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M c) := by
        by_contra hh
        push Not at hh
        exact hid (bass M i hh)
      have h1 : b ≠ i := by rintro rfl; exact hb' hi
      have h2 : c ≠ i := by rintro rfl; exact hc' hi
      exact no_gap M i b c (by omega) (by omega) hb' hc' hi
  · intro i
    rw [show ((i : ℕ∞) : WithBot ℕ∞) = ((i : ℕ) : WithBot ℕ∞) from rfl, projectiveDimension_ge_iff]
    have hw : width A M = 0 :=
      le_antisymm (iInf_le_of_le 0 (iInf_le_of_le (tor_zero M) (by simp))) (zero_le)
    rw [hw]
    constructor
    · intro h
      refine ⟨zero_le, fun hlt => ?_⟩
      rcases i with _ | i
      · have hz := (hasProjectiveDimensionLT_zero_iff_isZero (X := M)).mp hlt
        exact not_subsingleton M (ModuleCat.subsingleton_of_isZero hz)
      · exact h ((tor_ext M i).mpr
          (HasProjectiveDimensionLT.subsingleton M (i + 1) (i + 1) le_rfl _))
    · rintro ⟨-, h⟩ hz
      rcases i with _ | i
      · exact tor_zero M hz
      · exact h (pd_of_ext i M ((tor_ext M i).mp hz))

end MO258652

theorem OMA.solution : type_of% @OMA.S_mo_258652.main := @MO258652.dictionary
