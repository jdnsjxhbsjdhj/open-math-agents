import OMAStatements.S_mo_309868
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_309868

lemma quot {A P : Type} [CommRing A] [AddCommGroup P] (f : A →+ (Fin 3 → A))
    (g : (Fin 3 → A) →+ P) (hf : ∀ a k, f a k = a * f 1 k) (h : Ex f g)
    (hg : Function.Surjective g) (hu : ∃ i, IsUnit (f 1 i)) : Nonempty (P ≃+ (Fin 2 → A)) := by
  obtain ⟨i, u, hu⟩ := hu
  let s : (Fin 2 → A) →+ (Fin 3 → A) :=
    { toFun := fun v => i.insertNth (0 : A) v
      map_zero' := by
        ext k
        refine Fin.succAboveCases i ?_ (fun l => ?_) k <;> simp
      map_add' := by
        intro v w
        ext k
        refine Fin.succAboveCases i ?_ (fun l => ?_) k <;> simp }
  have s0 : ∀ v, s v i = 0 := fun v => by simp [s]
  have s1 : ∀ v l, s v (i.succAbove l) = v l := fun v l => by simp [s]
  refine ⟨(AddEquiv.ofBijective (g.comp s) ⟨?_, ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨a, ha⟩ := (h (s v)).1 hv
    have h1 : a * (u : A) = 0 := by rw [hu, ← hf, ha, s0]
    have h2 : a = 0 := by simpa using h1
    ext l
    rw [← s1 v l, ← ha, h2]
    simp
  · intro p
    obtain ⟨b, rfl⟩ := hg p
    have h0 : g (f (b i * ↑u⁻¹)) = 0 := (h _).2 ⟨_, rfl⟩
    refine ⟨fun l => (b - f (b i * ↑u⁻¹)) (i.succAbove l), ?_⟩
    have : s (fun l => (b - f (b i * ↑u⁻¹)) (i.succAbove l)) = b - f (b i * ↑u⁻¹) := by
      ext k
      refine Fin.succAboveCases i ?_ (fun l => ?_) k
      · rw [s0, Pi.sub_apply, hf, ← hu]; simp
      · rw [s1]
    rw [AddMonoidHom.comp_apply, this, map_sub, h0, sub_zero]

lemma homZ (f : ℤ →+ (Fin 3 → ℤ)) (a : ℤ) (k) : f a k = a * f 1 k := by
  have : f a = a • f 1 := by rw [← map_zsmul]; simp
  rw [this]; simp

lemma hom6 (f : ZMod 6 →+ (Fin 3 → ZMod 6)) (a : ZMod 6) (k) : f a k = a * f 1 k := by
  have : f a = a.val • f 1 := by rw [← map_nsmul]; simp
  rw [this]; simp

lemma split (n : ℕ) (hn : 1 < n) :
    (∃ (f : ℤ →+ (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) →+ (Fin 2 → ℤ) × ZMod n),
        Function.Injective f ∧ Ex f g ∧ Function.Surjective g) ∧
      IsEmpty ((Fin 2 → ℤ) × ZMod n ≃+ (Fin 2 → ℤ)) := by
  constructor
  · refine ⟨⟨⟨fun a => ![n * a, 0, 0], by ext k; fin_cases k <;> simp⟩, ?_⟩,
      ⟨⟨fun v => (![v 1, v 2], (v 0 : ZMod n)), ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · intro a b; ext k; fin_cases k <;> simp [mul_add]
    · ext k
      · fin_cases k <;> simp
      · simp
    · intro a b
      ext k
      · fin_cases k <;> simp
      · simp
    · intro a b h
      have h0 := congrFun h 0
      simp at h0
      omega
    · intro b
      constructor
      · intro h
        have h1 : (![b 1, b 2] : Fin 2 → ℤ) = 0 := congrArg Prod.fst h
        have h2 : ((b 0 : ℤ) : ZMod n) = 0 := congrArg Prod.snd h
        obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
        have h3 := congrFun h1 0
        have h4 := congrFun h1 1
        simp at h3 h4
        refine ⟨c, ?_⟩
        ext k
        fin_cases k <;> simp [hc, h3, h4]
      · rintro ⟨a, rfl⟩
        ext k
        · fin_cases k <;> simp
        · simp
    · rintro ⟨v, c⟩
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
      refine ⟨![m, v 0, v 1], ?_⟩
      ext k
      · fin_cases k <;> simp
      · simp
  · refine ⟨fun e => ?_⟩
    have h1 : n • ((0, 1) : (Fin 2 → ℤ) × ZMod n) = 0 := by ext <;> simp
    have h2 : n • e (0, 1) = 0 := by rw [← map_nsmul, h1, map_zero]
    have h3 : e (0, 1) = 0 := (smul_eq_zero.1 h2).resolve_left (by omega)
    have h4 := (map_eq_zero_iff e e.injective).1 h3
    have h5 : (1 : ZMod n) = 0 := congrArg Prod.snd h4
    haveI : Fact (1 < n) := ⟨hn⟩
    exact one_ne_zero h5

lemma ext2 {P : Type} [AddCommGroup P] (t x : P) (k m : ℤ) (ht : ∀ n : ℤ, n • t = 0 → n = 0)
    (hx : x + x = m • t) (hs : ∀ y, ∃ n : ℤ, y = n • t ∨ y = n • t + x)
    (hn : ∀ n : ℤ, x ≠ n • t) :
    (m = 2 * k + 1 → Nonempty (ℤ ≃+ P)) ∧ (m = 2 * k → Nonempty (ℤ × ZMod 2 ≃+ P)) := by
  constructor
  · rintro rfl
    have hz : (2 : ℤ) • (x - k • t) = t := by
      have : (2 : ℤ) • (x - k • t) = (x + x) - (2 * k) • t := by module
      rw [this, hx]; module
    refine ⟨AddEquiv.ofBijective (zmultiplesHom P (x - k • t)) ⟨?_, ?_⟩⟩
    · rw [injective_iff_map_eq_zero]
      intro n h
      apply ht
      rw [← hz, smul_comm]
      rw [zmultiplesHom_apply] at h
      rw [h, smul_zero]
    · intro y
      obtain ⟨n, rfl | rfl⟩ := hs y
      · refine ⟨2 * n, ?_⟩
        rw [zmultiplesHom_apply, mul_comm, mul_smul, hz]
      · refine ⟨2 * (n + k) + 1, ?_⟩
        rw [zmultiplesHom_apply, add_smul, mul_comm, mul_smul, hz]
        module
  · rintro rfl
    have hz : (2 : ℤ) • (x - k • t) = 0 := by
      have : (2 : ℤ) • (x - k • t) = (x + x) - (2 * k) • t := by module
      rw [this, hx]; module
    let l : ZMod 2 →+ P := ZMod.lift 2 ⟨zmultiplesHom P (x - k • t), by simpa using hz⟩
    have l1 : l 1 = x - k • t := by
      have := ZMod.lift_coe 2 ⟨zmultiplesHom P (x - k • t), by simpa using hz⟩ 1
      simpa using this
    have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    refine ⟨AddEquiv.ofBijective ((zmultiplesHom P t).coprod l) ⟨?_, ?_⟩⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨n, c⟩ h
      rw [AddMonoidHom.coprod_apply, zmultiplesHom_apply] at h
      rcases h2 c with rfl | rfl
      · rw [map_zero, add_zero] at h
        rw [ht n h]; rfl
      · exfalso
        simp only [l1] at h
        apply hn (k - n)
        rw [sub_smul, ← sub_eq_zero, ← h]; abel
    · intro y
      obtain ⟨n, rfl | rfl⟩ := hs y
      · exact ⟨(n, 0), by simp⟩
      · refine ⟨(n + k, 1), ?_⟩
        rw [AddMonoidHom.coprod_apply, zmultiplesHom_apply]
        simp only [l1]
        module

lemma pi1 (N : ℕ) [NeZero N] (P : Type) [AddGroup P] (i : ZMod N →+ ℤ × ZMod N)
      (j : ℤ × ZMod N →+ P) (del : P →+ ZMod 2)
      (hi : Function.Injective i) (h1 : Ex i j) (h2 : Ex j del)
      (hc : ∀ a x, j a + x = x + j a) :
        (∀ x y : P, x + y = y + x) ∧
        ∀ x, del x ≠ 0 → ∃ a : ℤ × ZMod N, j a = x + x ∧
          (Odd a.1 → Nonempty (ℤ ≃+ P)) ∧ (Even a.1 → Nonempty (ℤ × ZMod 2 ≃+ P)) := by
  have i1 : ∀ c, (i c).1 = 0 := by
    intro c
    have h : N • i c = 0 := by rw [← map_nsmul]; simp
    have h' : N • (i c).1 = 0 := congrArg Prod.fst h
    exact (smul_eq_zero.1 h').resolve_left (NeZero.ne N)
  have i2 : Function.Injective (fun c => (i c).2) := fun a b h =>
    hi (Prod.ext (by rw [i1, i1]) h)
  have i3 := Finite.surjective_of_injective i2
  have j0 : ∀ a, j a = 0 ↔ a.1 = 0 := by
    intro a
    rw [h1 a]
    constructor
    · rintro ⟨c, rfl⟩; exact i1 c
    · intro h
      obtain ⟨c, hc⟩ := i3 a.2
      exact ⟨c, Prod.ext (by rw [i1, h]) hc⟩
  have d2 : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a - b = 0 := by decide
  have d3 : ∀ a : ZMod 2, a + a = 0 := by decide
  have key : ∀ x y, del x ≠ 0 → del y ≠ 0 → ∃ a, y = j a + x := by
    intro x y hx hy
    obtain ⟨a, ha⟩ := (h2 (y - x)).1 (by rw [map_sub]; exact d2 _ _ hy hx)
    exact ⟨a, by rw [ha, sub_add_cancel]⟩
  have hcomm : ∀ x y : P, x + y = y + x := by
    intro x y
    by_cases hx : del x = 0
    · obtain ⟨a, rfl⟩ := (h2 x).1 hx
      exact hc a y
    by_cases hy : del y = 0
    · obtain ⟨a, rfl⟩ := (h2 y).1 hy
      exact (hc a x).symm
    obtain ⟨a, rfl⟩ := key x y hx hy
    rw [← add_assoc, ← hc a x]
  refine ⟨hcomm, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := (h2 (x + x)).1 (by rw [map_add]; exact d3 _)
  refine ⟨a, ha, ?_⟩
  letI : AddCommGroup P := { ‹AddGroup P› with add_comm := hcomm }
  have jt : ∀ b, j b = b.1 • j (1, 0) := by
    intro b
    rw [← map_zsmul, ← sub_eq_zero, ← map_sub, j0]
    simp
  have H := fun k => ext2 (P := P) (j (1, 0)) x k a.1
    (by intro n h; rw [← map_zsmul, j0] at h; simpa using h)
    (by rw [← ha]; exact jt a)
    (by
      intro y
      by_cases hy : del y = 0
      · obtain ⟨b, rfl⟩ := (h2 y).1 hy
        exact ⟨b.1, Or.inl (jt b)⟩
      · obtain ⟨b, rfl⟩ := key x y hx hy
        exact ⟨b.1, Or.inr (by rw [← jt b])⟩)
    (by
      intro n h
      apply hx
      rw [h2 x]
      exact ⟨n • (1, 0), by rw [map_zsmul]; exact h.symm⟩)
  constructor
  · rintro ⟨k, hk⟩
    exact (H k).1 hk
  · rintro ⟨k, hk⟩
    exact (H k).2 (by omega)

lemma central (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [ConnectedSpace E] (D : Subgroup E) [hD : D.Normal] [DiscreteTopology D] :
    D ≤ Subgroup.center E := by
  intro d hd
  rw [Subgroup.mem_center_iff]
  intro e
  let φ : E → D := fun e => ⟨e * d * e⁻¹, hD.conj_mem d hd e⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    fun_prop
  have h := congrArg Subtype.val (PreconnectedSpace.constant inferInstance hφ (x := e) (y := 1))
  simp only [φ, one_mul, inv_one, mul_one] at h
  exact mul_inv_eq_iff_eq_mul.1 h

end OMA_Helpers

open OMA_Helpers OMA.S_mo_309868 in
theorem OMA.solution : type_of% @OMA.S_mo_309868.main := by
  refine ⟨fun P _ f g h hg hu => quot f g (homZ f) h hg hu, ?_, split, ?_, ?_⟩
  · intro P5 P6 _ _ f6 g6 del f5 g5 e1 e2 e3 e4 hg u6 u5
    refine ⟨quot f6 g6 (hom6 f6) e1 (fun p => (e2 p).1 ?_) u6, quot f5 g5 (homZ f5) e4 hg u5⟩
    obtain ⟨k, hk⟩ := u5
    have h : f5 (del p) = 0 := (e3 _).2 ⟨p, rfl⟩
    have h' := congrFun h k
    rw [homZ] at h'
    exact (mul_eq_zero.1 h').resolve_right hk.ne_zero
  · intro N _ P _ i j del hi h1 h2 _ hc
    exact pi1 N P i j del hi h1 h2 hc
  · intro E _ _ _ _ D _ _
    exact central E D
