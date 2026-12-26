import OMAStatements.S_mo_207383
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_207383 Topology PresentedGroup

lemma tripleMap_comp {A B C : Type} (g : B → C) (f : A → B) (z : Bar3 A) :
    tripleMap g (tripleMap f z) = tripleMap (fun x => g (f x)) z := by
  unfold tripleMap
  rw [← FreeAbelianGroup.map_comp_apply]
  rfl

lemma general : generalCriterion := by
  intro n R hR z M X _ _ _ π hπ hT φ
  constructor
  · rintro ⟨w, v, hrel, hinv, hab, hsign⟩
    let F := toGroup (hrel · · |>.1)
    let H := toGroup (hrel · · |>.2)
    have hFi : ∀ i, F (of i) = mk R (w i) := fun i => toGroup.of _
    have hHi : ∀ i, H (of i) = mk R (v i) := fun i => toGroup.of _
    exact ⟨F.toMulEquiv H (ext fun i => (congrArg H (hFi i)).trans (hinv i).1)
      (ext fun i => (congrArg F (hHi i)).trans (hinv i).2),
      DFunLike.congr_fun (ext fun i => (congrArg Abelianization.of (hFi i)).trans (hab i) :
        Abelianization.of.comp F = φ.toMonoidHom.comp Abelianization.of),
      (hT _).2 (by rwa [tripleMap_comp])⟩
  · rintro ⟨β, hm, ha⟩
    choose σ hσ using mk_surjective R
    have K : ∀ (γ : PresentedGroup R ≃* PresentedGroup R) x,
        subWords R (fun i => σ (γ (of i))) x = γ (mk R x) := fun γ x =>
      (FreeGroup.lift_unique (γ.toMonoidHom.comp (mk R)) fun i => (hσ _).symm).symm
    exact ⟨fun i => σ (β (of i)), fun i => σ (β.symm (of i)), fun r hr => by
      simp [K, one_of_mem hr], fun i => by simp [K, hσ], fun i => by rw [hσ]; exact hm _,
      by simpa only [tripleMap_comp, ← K] using (hT β).1 ha⟩

def PP {G : Type} [Group G] (q : G → G) (u : ℕ → G) : ℕ → G
  | 0 => 1
  | k+1 => PP q u k * q ((u k)⁻¹ * u (k+1))

section
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]

lemma memB {p : X} {r : ℝ} {g : G} : g ∈ band G p r ↔ dist p (g • p) ≤ r := Iff.rfl

lemma symmA (β : G ≃* G) (A : X ≃ᵢ X) (hA : ∀ (g : G) x, A (g • x) = β g • A x) (s : G)
    (x : X) : A.symm (s • x) = β.symm s • A.symm x := by
  apply A.injective; rw [hA]; simp

lemma descend {M : Type} [TopologicalSpace M] (π : X → M) (hπ : IsQuotientMap π)
    (ho : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) (β : G ≃* G)
    (A : X ≃ᵢ X) (hA : ∀ (g : G) x, A (g • x) = β g • A x) : ∃ e : M ≃ₜ M, lifts π β e := by
  choose σ hσ using hπ.surjective
  have K : ∀ (γ : G ≃* G) (B : X ≃ᵢ X), (∀ (g : G) x, B (g • x) = γ g • B x) →
      ∀ x, π (B (σ (π x))) = π (B x) := fun γ B hB x =>
    let ⟨g, hg⟩ := (ho _ _).1 (hσ (π x)); (ho _ _).2 ⟨γ g, by rw [← hB, hg]⟩
  have k1 := K β A hA
  have k2 := K _ _ (symmA β A hA)
  exact ⟨{ toFun := fun m => π (A (σ m)), invFun := fun m => π (A.symm (σ m)),
             left_inv := fun m => by simp [k2, hσ], right_inv := fun m => by simp [k1, hσ],
             continuous_toFun := hπ.continuous_iff.2
               ((hπ.continuous.comp A.continuous).congr fun x => (k1 x).symm),
             continuous_invFun := hπ.continuous_iff.2
               ((hπ.continuous.comp A.symm.continuous).congr fun x => (k2 x).symm) },
    A, A.continuous, fun x => (k1 x).symm, hA⟩

variable [IsIsometricSMul G X]

lemma len (p : X) (a b : G) : dist p ((a⁻¹ * b) • p) = dist (a • p) (b • p) := by
  rw [← dist_smul a p, smul_smul]; simp

lemma split {p : X} {D : ℝ} (hg : Geometry G p D) (s : G) : ∃ a b : G, a * b = s ∧
    dist p (a • p) ≤ dist p (s • p) / 2 + D ∧ dist p (b • p) ≤ dist p (s • p) / 2 + D := by
  obtain ⟨m, h1, h2⟩ := hg.mid p (s • p)
  obtain ⟨g, h3⟩ := hg.dense m
  exact ⟨g, g⁻¹ * s, mul_inv_cancel_left g s,
    by linarith [dist_triangle p m (g • p), dist_comm m (g • p)],
    by rw [len]; linarith [dist_triangle (g • p) m (s • p)]⟩

lemma gen {p : X} {D : ℝ} (hg : Geometry G p D) :
    Submonoid.closure (band G p (6*D+2)) = ⊤ := by
  have hD := hg.nonneg
  have key : ∀ n : ℕ, ∀ s : G, dist p (s • p) ≤ n + 6*D+2 →
      s ∈ Submonoid.closure (band G p (6*D+2)) := by
    intro n
    induction n with
    | zero => exact fun s hs => Submonoid.subset_closure (memB.2 (by simpa using hs))
    | succ n ih =>
      intro s hs
      obtain ⟨a, b, rfl, ha, hb⟩ := split hg s
      have : (0:ℝ) ≤ n := n.cast_nonneg
      push_cast at hs
      exact mul_mem (ih a (by linarith)) (ih b (by linarith))
  exact (Submonoid.eq_top_iff' _).2 fun g =>
    key ⌈dist p (g • p)⌉₊ g (by linarith [Nat.le_ceil (dist p (g • p))])

lemma extend {p : X} {D : ℝ} (hg : Geometry G p D) (q : G → G)
    (hq : ∀ a b, dist p (a • p) ≤ 6*D+2 → dist p (b • p) ≤ 6*D+2 →
      dist p ((a*b) • p) ≤ 6*D+2 → q a * q b = q (a * b)) :
    ∃ F : G →* G, ∀ s, dist p (s • p) ≤ 6*D+2 → F s = q s := by
  have hD := hg.nonneg
  obtain ⟨R⟩ := hg.radial
  choose c hc using hg.dense
  have q1 := hq 1 1 (by simp; linarith) (by simp; linarith) (by simp; linarith)
  simp at q1
  -- composing two short segments
  have tri : ∀ a b d : G, dist (a • p) (b • p) ≤ 6*D+2 → dist (b • p) (d • p) ≤ 6*D+2 →
      dist (a • p) (d • p) ≤ 6*D+2 → q (a⁻¹ * b) * q (b⁻¹ * d) = q (a⁻¹ * d) := by
    intro a b d h1 h2 h3
    have e : a⁻¹ * b * (b⁻¹ * d) = a⁻¹ * d := by group
    rw [hq _ _ (by rwa [len]) (by rwa [len]) (by rwa [e, len]), e]
  have cc : ∀ x y, dist (c x • p) (c y • p) ≤ 2*D + dist x y := fun x y => by
    linarith [dist_triangle4 (c x • p) x y (c y • p), hc x, hc y, dist_comm y (c y • p)]
  let P := fun k x => PP q (fun j => c (R.proj j x)) k
  have Ps : ∀ k x, P (k+1) x = P k x * q ((c (R.proj k x))⁻¹ * c (R.proj (k+1) x)) :=
    fun k x => rfl
  have Pxy : ∀ x y, dist x y ≤ 4*D+1 → ∀ k,
      P k y = P k x * q ((c (R.proj k x))⁻¹ * c (R.proj k y)) := by
    intro x y hxy k
    induction k with
    | zero => simp [P, PP, R.start, q1]
    | succ k ih =>
      rw [Ps, Ps, ih, mul_assoc, mul_assoc, tri, tri] <;> linarith [R.step k x, R.step k y,
        (R.contract k x y).trans hxy, (R.contract (k+1) x y).trans hxy,
        dist_triangle (R.proj k x) (R.proj k y) (R.proj (k+1) y),
        cc (R.proj k x) (R.proj k y), cc (R.proj k y) (R.proj (k+1) y),
        cc (R.proj k x) (R.proj (k+1) y), cc (R.proj k x) (R.proj (k+1) x),
        cc (R.proj (k+1) x) (R.proj (k+1) y)]
  let Ψ := fun x => P ⌈dist p x⌉₊ x
  have PΨ : ∀ x k, ⌈dist p x⌉₊ ≤ k → P k x = Ψ x := by
    intro x k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [Ps, ih, R.fix k x (Nat.ceil_le.1 hk),
        R.fix (k+1) x (by push_cast; linarith [Nat.ceil_le.1 hk])]
      simp [q1]
  have Ψxy : ∀ x y, dist x y ≤ 4*D+1 → Ψ y = Ψ x * q ((c x)⁻¹ * c y) := by
    intro x y hxy
    have h := Pxy x y hxy (max ⌈dist p x⌉₊ ⌈dist p y⌉₊)
    rwa [PΨ x _ (le_max_left _ _), PΨ y _ (le_max_right _ _),
      R.fix _ x (Nat.ceil_le.1 (le_max_left _ _)),
      R.fix _ y (Nat.ceil_le.1 (le_max_right _ _))] at h
  let E : G → G := fun g => Ψ (g • p) * q ((c (g • p))⁻¹ * g)
  have E1 : ∀ g s, dist p (s • p) ≤ 4*D+1 → E (g * s) = E g * q s := by
    intro g s hs
    have hd : dist (g • p) ((g * s) • p) ≤ 4*D+1 := by rw [← len]; simpa using hs
    change Ψ _ * _ = Ψ _ * _ * _
    rw [Ψxy _ _ hd, mul_assoc, mul_assoc, show q s = q (g⁻¹ * (g * s)) by simp, tri, tri] <;>
      linarith [cc (g • p) ((g*s) • p), hc (g • p), hc ((g*s) • p),
        dist_triangle (c (g • p) • p) (g • p) ((g*s) • p)]
  have E2 : ∀ g s, dist p (s • p) ≤ 6*D+2 → E (g * s) = E g * q s := by
    intro g s hs
    obtain ⟨a, b, rfl, ha, hb⟩ := split hg s
    rw [← mul_assoc, E1, E1, mul_assoc, hq] <;> linarith
  have hE : ∀ s, dist p (s • p) ≤ 6*D+2 → E s = E 1 * q s := fun s hs => by
    simpa using E2 1 s hs
  exact ⟨MonoidHom.ofClosureMEqTopRight (fun g => (E 1)⁻¹ * E g) (gen hg) (inv_mul_cancel _)
    fun g s hs => by simp [E2 g s hs, hE s hs, mul_assoc], fun s hs => by simp [hE s hs]⟩

lemma extTable {p : X} {D : ℝ} (hg : Geometry G p D) (f : Table G p D) (hf : triangles f) :
    ∃ F : G →* G, ∀ s : ↥(band G p (6*D+2)), F s.val = (f s).val := by
  obtain ⟨F, hF⟩ := extend hg (fun g => if h : dist p (g • p) ≤ 6*D+2 then (f ⟨g, h⟩).val else 1)
    fun a b ha hb hab => by simp only [dif_pos ha, dif_pos hb, dif_pos hab]; exact hf _ _ _ rfl
  exact ⟨F, fun s => (hF s s.2).trans (dif_pos s.2)⟩

lemma homExt {N : Type} [Monoid N] {p : X} {D : ℝ} (hg : Geometry G p D) (F H : G →* N)
    (h : ∀ s : ↥(band G p (6*D+2)), F s.val = H s.val) : F = H :=
  MonoidHom.eq_of_eqOn_denseM (gen hg) (fun s hs => h ⟨s, hs⟩)

lemma test_to {p : X} {D : ℝ} (hg : Geometry G p D)
    (φ : Abelianization G ≃* Abelianization G) (h : tableTest p D φ) :
    ∃ β : G ≃* G, marks β φ := by
  obtain ⟨f, h, tf, th, u1, u2, hm⟩ := h
  obtain ⟨F, hF⟩ := extTable hg f tf
  obtain ⟨H, hH⟩ := extTable hg h th
  exact ⟨F.toMulEquiv H (homExt hg _ _ fun s => by
      obtain ⟨a, b, e1, e2⟩ := u1 s; simp [hF, hH, e1, e2])
    (homExt hg _ _ fun s => by obtain ⟨a, b, e1, e2⟩ := u2 s; simp [hF, hH, e1, e2]),
    DFunLike.congr_fun (homExt hg (Abelianization.of.comp F)
      (φ.toMonoidHom.comp Abelianization.of) fun s => by simp [hF, hm])⟩

lemma bound {p : X} {D : ℝ} (β : G ≃* G) (A : X ≃ᵢ X)
    (hA : ∀ (g : G) x, A (g • x) = β g • A x) (hp : dist p (A p) ≤ D) (s : G) :
    dist p (β s • p) ≤ dist p (s • p) + 2 * D := by
  have h := dist_triangle4 p (A p) (A (s • p)) (β s • p)
  rw [A.dist_eq, hA, dist_smul, dist_comm (A p) p] at h
  linarith

lemma to_test {p : X} {D : ℝ} (hg : Geometry G p D)
    (φ : Abelianization G ≃* Abelianization G) (β₀ : G ≃* G) (hm : marks β₀ φ)
    (A : X ≃ᵢ X) (hA : ∀ (g : G) x, A (g • x) = β₀ g • A x) : tableTest p D φ := by
  have hD := hg.nonneg
  obtain ⟨g, hgA⟩ := hg.dense (A p)
  let β : G ≃* G := β₀.trans (MulAut.conj g⁻¹)
  have hβ : ∀ s, β s = g⁻¹ * β₀ s * g := fun s => by simp [β]
  let A' : X ≃ᵢ X := A.trans (IsometryEquiv.constSMul g⁻¹)
  have hA'0 : ∀ x, A' x = g⁻¹ • A x := fun x => rfl
  have hA' : ∀ (s : G) x, A' (s • x) = β s • A' x := by
    intro s x
    rw [hA'0, hA'0, hA, hβ, smul_smul, smul_smul]; simp
  have hp : dist p (A' p) ≤ D := by
    rw [hA'0, ← dist_smul g, smul_smul]; simpa using hgA
  have b1 := bound β A' hA' hp
  have b2 := bound β.symm A'.symm (symmA β A' hA')
    (by rwa [← A'.dist_eq, dist_comm, A'.apply_symm_apply] : dist p (A'.symm p) ≤ D)
  let f : Table G p D := fun s => ⟨β s.val, memB.2 (by linarith [b1 s.val, memB.1 s.2])⟩
  let h : Table G p D := fun s => ⟨β.symm s.val, memB.2 (by linarith [b2 s.val, memB.1 s.2])⟩
  have U : ∀ (f h : Table G p D) (γ : G ≃* G), (∀ s, (f s).val = γ s.val) →
      (∀ s, (h s).val = γ.symm s.val) → triangles f ∧ undoOnBall f h :=
    fun f h γ hf hh => ⟨fun a b c e => by simp [hf, ← e], fun s => by
      obtain ⟨a, b, e, ha, hb⟩ := split hg (f s).val
      have := memB.1 (f s).2
      exact ⟨⟨a, memB.2 (by linarith)⟩, ⟨b, memB.2 (by linarith)⟩, e.symm,
        by simp [hh, hf, ← map_mul, e]⟩⟩
  obtain ⟨t1, u1⟩ := U f h β (fun _ => rfl) (fun _ => rfl)
  obtain ⟨t2, u2⟩ := U h f β.symm (fun _ => rfl) (fun _ => rfl)
  exact ⟨f, h, t1, t2, u1, u2, fun s => by simp [f, hβ, ← hm s]⟩

end

lemma bounded : boundedCriterion := by
  intro G X M _ _ _ _ _ π hπ ho mostow p D hg
  have := (hg.proper (6*D+2)).to_subtype
  have := (hg.proper (8*D+2)).to_subtype
  refine ⟨inferInstance, fun f hf => let ⟨F, hF⟩ := extTable hg f hf;
    ⟨F, hF, fun H hH => homExt hg _ _ fun s => (hH s).trans (hF s).symm⟩, fun φ => ?_⟩
  have key : ∀ β : G ≃* G, ∃ e : M ≃ₜ M, lifts π β e := fun β =>
    let ⟨A, hA⟩ := mostow β; descend π hπ ho β A hA
  have h1 : tableTest p D φ ↔ ∃ β, marks β φ :=
    ⟨test_to hg φ, fun ⟨β, hm⟩ => let ⟨A, hA⟩ := mostow β; to_test hg φ β hm A hA⟩
  exact ⟨h1, h1.trans ⟨fun ⟨β, hm⟩ => ⟨β, hm, let ⟨e, he⟩ := key β; ⟨e.toHomotopyEquiv, he⟩⟩,
    fun ⟨β, hm, _⟩ => ⟨β, hm⟩⟩, h1.trans ⟨fun ⟨β, hm⟩ => ⟨β, hm, key β⟩, fun ⟨β, hm, _⟩ => ⟨β, hm⟩⟩⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_207383.main := by
  exact ⟨OMA_Helpers.general, OMA_Helpers.bounded⟩
