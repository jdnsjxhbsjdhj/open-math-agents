import OMAStatements.S_mo_453118

open OMA.S_mo_453118
open scoped TensorProduct

universe u

theorem OMA.mo453118_splitLemma (A B C : Type u) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (α : A →+ B) (σ : B →+ C)
    (hi : Function.Injective α) (hk : σ.ker = α.range) (hs : Function.Surjective σ) :
    ((∃ r : B →+ A, r.comp α = AddMonoidHom.id A) ↔
      (∃ s : C →+ B, σ.comp s = AddMonoidHom.id C)) ∧
    (∀ s : C →+ B, σ.comp s = AddMonoidHom.id C →
      ∃! r : B →+ A, ∀ b : B, α (r b) + s (σ b) = b) ∧
    (∀ (r : B →+ A) (s : C →+ B), (∀ b : B, α (r b) + s (σ b) = b) →
      r.comp α = AddMonoidHom.id A ∧ σ.comp s = AddMonoidHom.id C ∧
      (∃ e : B ≃+ A × C, (∀ b, e b = (r b, σ b)) ∧
        ∀ p, e.symm p = α p.1 + s p.2) ∧
      ∀ b : B, σ b = 0 ↔ α (r b) = b) ∧
    (∀ s₀ : C →+ B, σ.comp s₀ = AddMonoidHom.id C →
      ∃ e : (C →+ A) ≃ { s : C →+ B // σ.comp s = AddMonoidHom.id C },
        ∀ f c, (e f).1 c = s₀ c + α (f c)) := by
  classical
  have hzero (a : A) : σ (α a) = 0 :=
    show α a ∈ σ.ker from hk ▸ (show α a ∈ α.range from ⟨a, rfl⟩)
  let ea : A ≃+ σ.ker := AddEquiv.ofBijective
    (α.codRestrict σ.ker hzero)
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun ⟨b, hb⟩ => by
      rw [hk] at hb
      obtain ⟨a, ha⟩ := hb
      exact ⟨a, Subtype.ext ha⟩⟩
  have fac {D : Type u} [AddCommGroup D] (f : D →+ B) (hf : ∀ x, σ (f x) = 0) :
      ∃ g : D →+ A, ∀ x, α (g x) = f x := by
    refine ⟨ea.symm.toAddMonoidHom.comp (f.codRestrict σ.ker hf), fun x => ?_⟩
    exact congrArg Subtype.val (ea.apply_symm_apply ⟨f x, hf x⟩)
  have split (s : C →+ B) (h : σ.comp s = AddMonoidHom.id C) :
      ∃! r : B →+ A, ∀ b : B, α (r b) + s (σ b) = b := by
    have hc (c : C) : σ (s c) = c := DFunLike.congr_fun h c
    obtain ⟨r, hr⟩ := fac (AddMonoidHom.id B - s.comp σ) (fun b => by
      change σ (b - s (σ b)) = 0
      rw [map_sub, hc, sub_self])
    have he (b : B) : α (r b) + s (σ b) = b := by
      have hb : α (r b) = b - s (σ b) := hr b
      rw [hb, sub_add_cancel]
    refine ⟨r, he, fun t ht => ?_⟩
    ext b
    exact hi (add_right_cancel ((ht b).trans (he b).symm))
  have structureOf (r : B →+ A) (s : C →+ B) (h : ∀ b, α (r b) + s (σ b) = b) :
      r.comp α = AddMonoidHom.id A ∧ σ.comp s = AddMonoidHom.id C ∧
      (∃ e : B ≃+ A × C, (∀ b, e b = (r b, σ b)) ∧
        ∀ p, e.symm p = α p.1 + s p.2) ∧
      ∀ b : B, σ b = 0 ↔ α (r b) = b := by
    have hr (a : A) : r (α a) = a := hi (by simpa [hzero] using h (α a))
    have hc (c : C) : σ (s c) = c := by
      obtain ⟨b, rfl⟩ := hs c
      simpa [map_add, hzero] using congrArg σ (h b)
    have hrs (c : C) : r (s c) = 0 := by
      have hh := h (s c)
      rw [hc] at hh
      exact hi ((add_right_cancel (hh.trans (zero_add (s c)).symm)).trans (map_zero α).symm)
    refine ⟨AddMonoidHom.ext hr, AddMonoidHom.ext hc, ⟨
      { toFun := fun b => (r b, σ b)
        invFun := fun p => α p.1 + s p.2
        left_inv := h
        right_inv := fun ⟨a, c⟩ => by simp [map_add, hr, hc, hrs, hzero]
        map_add' := fun a b => by simp [map_add] }, fun _ => rfl, fun _ => rfl⟩,
      fun b => ⟨fun hb => by simpa [hb] using h b,
        fun hb => by rw [← hb, hzero]⟩⟩
  refine ⟨⟨?_, ?_⟩, split, structureOf, ?_⟩
  · rintro ⟨r, hr⟩
    have hra (a : A) : r (α a) = a := DFunLike.congr_fun hr a
    let ek : r.ker ≃+ C := AddEquiv.ofBijective (σ.comp r.ker.subtype) (by
      constructor
      · intro x y h
        apply Subtype.ext
        have hxy : (x : B) - y ∈ σ.ker := by
          change σ ((x : B) - y) = 0
          exact (map_sub σ _ _).trans (sub_eq_zero.mpr h)
        rw [hk] at hxy
        obtain ⟨a, ha⟩ := hxy
        have ha0 : a = 0 := by
          rw [← hra a, ha, map_sub]
          exact sub_eq_zero.mpr (x.property.trans y.property.symm)
        exact sub_eq_zero.mp (by rw [← ha, ha0, map_zero])
      · intro c
        obtain ⟨b, rfl⟩ := hs c
        exact ⟨⟨b - α (r b), by change r (b - α (r b)) = 0; rw [map_sub, hra, sub_self]⟩,
          by change σ (b - α (r b)) = σ b; rw [map_sub, hzero, sub_zero]⟩)
    exact ⟨r.ker.subtype.comp ek.symm.toAddMonoidHom,
      AddMonoidHom.ext (fun c => ek.apply_symm_apply c)⟩
  · rintro ⟨s, hc⟩
    obtain ⟨r, hr, _⟩ := split s hc
    exact ⟨r, (structureOf r s hr).1⟩
  · intro s₀ h
    have hc (c : C) : σ (s₀ c) = c := DFunLike.congr_fun h c
    let F (f : C →+ A) : { s : C →+ B // σ.comp s = AddMonoidHom.id C } :=
      ⟨s₀ + α.comp f, AddMonoidHom.ext (fun c => by
        change σ (s₀ c + α (f c)) = c
        rw [map_add, hc, hzero, add_zero])⟩
    refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, fun _ _ => rfl⟩
    · intro f g hfg
      ext c
      exact hi (add_left_cancel (congrArg (fun s => s.val c) hfg))
    · rintro ⟨s, hs'⟩
      have hsc (c : C) : σ (s c) = c := DFunLike.congr_fun hs' c
      obtain ⟨f, hf⟩ := fac (s - s₀) (fun c => by
        change σ (s c - s₀ c) = 0
        rw [map_sub, hsc, hc, sub_self])
      exact ⟨f, Subtype.ext (AddMonoidHom.ext (fun c => by
        change s₀ c + α (f c) = s c
        rw [hf]
        change s₀ c + (s c - s₀ c) = s c
        rw [add_comm, sub_add_cancel]))⟩

theorem OMA.mo453118_tensorCyclic (m n : ℕ) :
    Nonempty (TensorProduct ℤ (ZMod m) (ZMod n) ≃+ ZMod (Nat.gcd m n)) := by
  let d := Nat.gcd m n
  let T := TensorProduct ℤ (ZMod m) (ZMod n)
  let t : T := (1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)
  let f : ZMod m →+* ZMod d := ZMod.castHom (Nat.gcd_dvd_left m n) _
  let g : ZMod n →+* ZMod d := ZMod.castHom (Nat.gcd_dvd_right m n) _
  let L := (LinearMap.mul ℤ (ZMod d)).compl₂ (g.toAddMonoidHom.toIntLinearMap) ∘ₗ
      f.toAddMonoidHom.toIntLinearMap
  let F := TensorProduct.lift L
  have ht (a : ZMod m) (b : ZMod n) : ∃ k : ℤ, a ⊗ₜ[ℤ] b = k • t := by
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective b
    refine ⟨i * j, ?_⟩
    rw [← zsmul_one i, ← zsmul_one j]
    exact TensorProduct.smul_tmul_smul i j (1 : ZMod m) (1 : ZMod n)
  have hspan (x : T) : ∃ k : ℤ, x = k • t := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (zero_smul ℤ t).symm⟩
    | tmul a b => exact ht a b
    | add x y hx hy =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact ⟨i + j, (add_smul i j t).symm⟩
  have hF : F t = 1 := by
    calc
      F t = L (1 : ZMod m) (1 : ZMod n) := rfl
      _ = 1 := by
        change f 1 * g 1 = 1
        simp
  have hFt (i : ℤ) : F (i • t) = (i : ZMod d) := by
    rw [F.map_smul, hF, zsmul_one]
  have hm : (m : ℤ) • t = 0 := by
    dsimp only [t]
    rw [TensorProduct.smul_tmul', zsmul_one, Int.cast_natCast, ZMod.natCast_self,
      TensorProduct.zero_tmul]
  have hn : (n : ℤ) • t = 0 := by
    dsimp only [t]
    rw [← TensorProduct.tmul_smul, zsmul_one, Int.cast_natCast, ZMod.natCast_self,
      TensorProduct.tmul_zero]
  have hd : (d : ℤ) • t = 0 := by
    change ((Nat.gcd m n : ℕ) : ℤ) • t = 0
    rw [Nat.gcd_eq_gcd_ab, add_smul, mul_comm (m : ℤ),
      mul_comm (n : ℤ), mul_smul, mul_smul, hm, hn, smul_zero, smul_zero, add_zero]
  refine ⟨AddEquiv.ofBijective F.toAddMonoidHom ⟨?_, ?_⟩⟩
  · intro x y h
    obtain ⟨i, rfl⟩ := hspan x
    obtain ⟨j, rfl⟩ := hspan y
    have hzero : ((i - j : ℤ) : ZMod d) = 0 := by
      change F (i • t) = F (j • t) at h
      rw [hFt, hFt] at h
      rw [Int.cast_sub, h, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (i - j) d).mp hzero
    apply sub_eq_zero.mp
    rw [← sub_smul, hk, mul_comm, mul_smul, hd, smul_zero]
  · intro x
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨i • t, hFt i⟩

theorem OMA.solution : type_of% @OMA.S_mo_453118.main := by
  refine ⟨OMA.mo453118_splitLemma, OMA.mo453118_tensorCyclic, ?_⟩
  have hi : Function.Injective mul2Mod4 := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction
  have hk : redMod2.ker = mul2Mod4.range := by
    ext b
    change redMod2 b = 0 ↔ ∃ a, mul2Mod4 a = b
    fin_cases b
    · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    · constructor
      · intro h
        contradiction
      · rintro ⟨a, ha⟩
        have hv := congrArg (fun x : ZMod 4 => x.val) ha
        fin_cases a
        · change (0 : ℕ) = 1 at hv
          contradiction
        · change (2 : ℕ) = 1 at hv
          contradiction
    · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => rfl⟩
    · constructor
      · intro h
        contradiction
      · rintro ⟨a, ha⟩
        have hv := congrArg (fun x : ZMod 4 => x.val) ha
        fin_cases a
        · change (0 : ℕ) = 3 at hv
          contradiction
        · change (2 : ℕ) = 3 at hv
          contradiction
  have hs : Function.Surjective redMod2 := by
    intro b
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  refine ⟨hi, hk, hs, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have h : r (mul2Mod4 1) = 1 := DFunLike.congr_fun hr 1
    have he : mul2Mod4 1 = (1 : ZMod 4) + 1 := by decide
    rw [he, map_add] at h
    generalize r 1 = b at h
    fin_cases b <;> contradiction
  · rintro ⟨s, hsec⟩
    have h₁ : redMod2 (s 1) = 1 := DFunLike.congr_fun hsec 1
    have h₂ : s 1 + s 1 = 0 := by
      rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
    generalize s 1 = b at h₁ h₂
    fin_cases b <;> contradiction
