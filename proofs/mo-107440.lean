import OMAStatements.S_mo_107440
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_107440

section pages
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

lemma pageDiff {d : M →ₗ[R] M} {F : ℤ → Submodule R M} (h : IsFiltered d F) (r s : ℤ) :
    ∃! D, IsPageDiff d F r s (s + r) D := by
  obtain ⟨hd, hF, hdF⟩ := h
  have h1 : ∀ x ∈ Z d F r s, d x ∈ Z d F r (s + r) := fun x hx =>
    ⟨hx.2, by show d (d x) ∈ F (s + r + r); rw [hd]; exact zero_mem _⟩
  have h2 : (Bd d F r s).submoduleOf (Z d F r s) ≤
      ((Bd d F r (s + r)).submoduleOf (Z d F r (s + r))).comap (d.restrict h1) := by
    rintro ⟨x, hx⟩ hb
    change x ∈ Bd d F r s at hb
    change d x ∈ Bd d F r (s + r)
    obtain ⟨u, hu, w, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
    rw [map_add, hd, add_zero]
    refine Submodule.mem_sup_right ⟨u, ?_, rfl⟩
    have e : s + r - r + 1 = s + 1 := by ring
    rw [e]
    exact hu
  refine ⟨Submodule.mapQ _ _ (d.restrict h1) h2, fun x hx hy => rfl, ?_⟩
  intro D hD
  apply LinearMap.ext
  intro x
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact hD x hx (h1 x hx)

lemma exists_desc {G X Y : Type} [AddCommGroup G] [Module R G] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (f : G →ₗ[R] X) (g : G →ₗ[R] Y)
    (hf : Function.Surjective f) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ k : X →ₗ[R] Y, ∀ x, k (f x) = g x := by
  refine ⟨((LinearMap.ker f).liftQ g (fun x hx => h x hx)) ∘ₗ
    (f.quotKerEquivOfSurjective hf).symm.toLinearMap, fun x => ?_⟩
  have : (f.quotKerEquivOfSurjective hf).symm (f x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this]
  rfl
end pages

section boundary
variable {R A B C : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
  {dA : A →ₗ[R] A} {FA : ℤ → Submodule R A} {dB : B →ₗ[R] B} {FB : ℤ → Submodule R B}
  {dC : C →ₗ[R] C} {FC : ℤ → Submodule R C} {i : A →ₗ[R] B} {q : B →ₗ[R] C}

lemma lift1 (h : IsShortExact dA FA dB FB dC FC i q) {s : ℤ} {c : C} (hc : c ∈ Z dC FC 1 s) :
    ∃ b ∈ Z dB FB 1 s, q b = c := by
  obtain ⟨-, ⟨hdB, hFB, hdFB⟩, -, -, hq, -, -, -, hmap, h1⟩ := h
  obtain ⟨b, hb, hbc⟩ := h1 s c hc
  obtain ⟨u, hu, w, ⟨v, hv, rfl⟩, huv⟩ := Submodule.mem_sup.1 hbc
  have hu1 := hu.1
  have hv1 := hv.1
  change u ∈ FC (s + 1) at hu1
  change v ∈ FC (s - 1 + 1) at hv1
  rw [sub_add_cancel] at hv1
  rw [← hmap] at hu1 hv1
  obtain ⟨u', hu', rfl⟩ := hu1
  obtain ⟨v', hv', rfl⟩ := hv1
  refine ⟨b - u' - dB v', ⟨?_, ?_⟩, ?_⟩
  · exact sub_mem (sub_mem hb.1 (hFB (by omega) hu')) (hdFB _ _ hv')
  · change dB (b - u' - dB v') ∈ FB (s + 1)
    rw [map_sub, map_sub, hdB, sub_zero]
    exact sub_mem hb.2 (hdFB _ _ hu')
  · rw [map_sub, map_sub, hq, sub_sub, huv, sub_sub_cancel]

lemma lift (h : IsShortExact dA FA dB FB dC FC i q) {r s : ℤ} (hr : 1 ≤ r) {c : C}
    (hc : c ∈ Z dC FC r s) :
    ∃ b ∈ FB s, ∃ a ∈ FA (s + 1), ∃ b' ∈ Z dB FB 1 (s + r), dB b = i a + b' ∧ q b = c ∧
      q b' = dC c := by
  obtain ⟨b, hb, hbc⟩ := lift1 h (s := s) (c := c) ⟨hc.1, h.2.2.1.2.1 (by omega) hc.2⟩
  obtain ⟨b', hb', hbc'⟩ := lift1 h (s := s + r) (c := dC c)
    ⟨hc.2, by show dC (dC c) ∈ FC (s + r + 1); rw [h.2.2.1.1]; exact zero_mem _⟩
  obtain ⟨-, ⟨hdB, hFB, hdFB⟩, -, -, hq, -, hex, hst, -, -⟩ := h
  obtain ⟨a, ha⟩ := (hex (dB b - b')).1 (by rw [map_sub, hq, hbc, hbc', sub_self])
  refine ⟨b, hb.1, a, ?_, b', hb', by rw [ha]; abel, hbc, hbc'⟩
  rw [← hst, ha]
  exact sub_mem hb.2 (hFB (by omega) hb'.1)

lemma mems (h : IsShortExact dA FA dB FB dC FC i q) {r s : ℤ} {b : B} {a : A}
    (hb : b ∈ FB s) (ha : a ∈ FA (s + 1)) (hab : dB b - i a ∈ Z dB FB 1 (s + r)) :
    q b ∈ Z dC FC r s ∧ a ∈ Z dA FA r (s + 1) := by
  obtain ⟨-, ⟨hdB, hFB, hdFB⟩, -, hi, hq, -, hex, hst, hmap, -⟩ := h
  refine ⟨⟨?_, ?_⟩, ha, ?_⟩
  · change q b ∈ FC s
    rw [← hmap]; exact ⟨b, hb, rfl⟩
  · change dC (q b) ∈ FC (s + r)
    rw [← hmap]
    refine ⟨_, hab.1, ?_⟩
    rw [map_sub, (hex (i a)).2 ⟨a, rfl⟩, sub_zero, hq]
  · change dA a ∈ FA (s + 1 + r)
    rw [← hst, hi]
    have := hab.2
    change dB (dB b - i a) ∈ FB (s + r + 1) at this
    rw [map_sub, hdB, zero_sub, neg_mem_iff] at this
    exact hFB (by omega) this

lemma wd (h : IsShortExact dA FA dB FB dC FC i q) {r s : ℤ} (hr : 2 ≤ r) {b : B} {a : A}
    (hb : b ∈ FB s) (ha : a ∈ FA (s + 1)) (hab : dB b - i a ∈ Z dB FB 1 (s + r))
    (h0 : q b ∈ Bd dC FC r s) : a ∈ Bd dA FA r (s + 1) := by
  obtain ⟨u, hu, w, ⟨v, hv, rfl⟩, huv⟩ := Submodule.mem_sup.1 h0
  obtain ⟨ub, hub, au, hau, bu, hbu, e1, e2, -⟩ := lift h (by omega) hu
  obtain ⟨vb, hvb, av, hav, bv, hbv, e3, -, e4⟩ := lift h (by omega) hv
  obtain ⟨⟨hdA, hFA, hdFA⟩, ⟨hdB, hFB, hdFB⟩, -, hi, hq, hinj, hex, hst, hmap, -⟩ := h
  have hbv1 : bv ∈ FB s := hFB (by omega) hbv.1
  have hbv2 : dB bv ∈ FB (s + 1) := hFB (by omega) hbv.2
  have hbu1 : bu ∈ FB (s + r) := hFB (by omega) hbu.1
  have hbu2 : dB bu ∈ FB (s + r + 1) := hFB (by omega) hbu.2
  have hab1 : dB b - i a ∈ FB (s + r) := hab.1
  have hab2 : dB (dB b - i a) ∈ FB (s + r + 1) := hab.2
  obtain ⟨e, he⟩ := (hex (b - ub - bv)).1 (by
    rw [map_sub, map_sub, e2, e4, ← huv]; abel)
  have he1 : e ∈ FA s := by
    rw [← hst, he]
    exact sub_mem (sub_mem hb (hFB (by omega) hub)) hbv1
  have e5 : dB bv = - i (dA av) := by
    have := congrArg dB e3
    rw [hdB, map_add, ← hi] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have e6 : i (a - au + dA av - dA e) = bu - (dB b - i a) := by
    rw [map_sub, map_add, map_sub, hi e, he, map_sub, map_sub, e1, e5]; abel
  set f := a - au + dA av - dA e with hf
  have hf1 : f ∈ FA (s + r) := by rw [← hst, e6]; exact sub_mem hbu1 hab1
  have hav1 : dA av ∈ FA (s + 1) := by
    rw [← hst, ← neg_mem_iff, ← e5]; exact hbv2
  have hau2 : dA au ∈ FA (s + r + 1) := by
    have := congrArg dB e1
    rw [hdB, map_add, ← hi] at this
    rw [← hst, ← neg_mem_iff, neg_eq_of_add_eq_zero_right this.symm]
    exact hbu2
  have he2 : dA e ∈ FA (s + 1) := by
    have : dA e = a - au + dA av - f := by rw [hf]; abel
    rw [this]
    exact sub_mem (add_mem (sub_mem ha (hFA (by omega) hau)) hav1) (hFA (by omega) hf1)
  have key : a = (au + f) + dA (e - av) := by rw [hf, map_sub]; abel
  rw [key]
  refine Submodule.add_mem_sup ⟨?_, ?_⟩ ⟨e - av, ⟨?_, ?_⟩, rfl⟩
  · exact add_mem hau (hFA (by omega) hf1)
  · change dA (au + f) ∈ FA (s + 1 + 1 + (r - 1))
    rw [map_add]
    refine add_mem (hFA (by omega) hau2) ?_
    rw [← hst, hi, e6, map_sub]
    exact hFB (by omega) (sub_mem hbu2 hab2)
  · exact sub_mem (hFA (by omega) he1) (hFA (by omega) hav)
  · change dA (e - av) ∈ FA (s + 1 - r + 1 + (r - 1))
    rw [map_sub]
    exact hFA (by omega) (sub_mem he2 hav1)

lemma bdry (h : IsShortExact dA FA dB FB dC FC i q) {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    ∃! δ, IsBoundary dA FA dB FB dC FC i q r s (s + 1) δ := by
  let G : Submodule R (B × A) :=
    ((FB s).prod (FA (s + 1))) ⊓ (Z dB FB 1 (s + r)).comap
      (dB ∘ₗ LinearMap.fst R B A - i ∘ₗ LinearMap.snd R B A)
  have hG : ∀ x : G, x.1.1 ∈ FB s ∧ x.1.2 ∈ FA (s + 1) ∧
      dB x.1.1 - i x.1.2 ∈ Z dB FB 1 (s + r) := fun x => ⟨x.2.1.1, x.2.1.2, x.2.2⟩
  have hm := fun x : G => mems h (hG x).1 (hG x).2.1 (hG x).2.2
  let f : G →ₗ[R] Page dC FC r s := (Submodule.mkQ _) ∘ₗ
    LinearMap.codRestrict (Z dC FC r s) (q ∘ₗ LinearMap.fst R B A ∘ₗ G.subtype) (fun x => (hm x).1)
  let g : G →ₗ[R] Page dA FA r (s + 1) := (Submodule.mkQ _) ∘ₗ
    LinearMap.codRestrict (Z dA FA r (s + 1)) (LinearMap.snd R B A ∘ₗ G.subtype) (fun x => (hm x).2)
  obtain ⟨k, hk⟩ := exists_desc f g (by
    intro x
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, hb, a, ha, b', hb', e1, rfl, -⟩ := lift h (by omega) hc
    exact ⟨⟨(b, a), ⟨hb, ha⟩, by
      change dB b - i a ∈ Z dB FB 1 (s + r)
      rw [e1, add_sub_cancel_left]; exact hb'⟩, rfl⟩) (by
    intro x hx
    have hx' := (Submodule.Quotient.mk_eq_zero _).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2 (wd h hr (hG x).1 (hG x).2.1 (hG x).2.2 hx'))
  refine ⟨k, fun b hb a ha hab => ?_, fun k' hk' => ?_⟩
  · have := mems h hb ha hab
    exact ⟨this.1, this.2, hk ⟨(b, a), ⟨hb, ha⟩, hab⟩⟩
  · apply LinearMap.ext
    intro x
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, hb, a, ha, b', hb', e1, rfl, -⟩ := lift h (by omega) hc
    have hab : dB b - i a ∈ Z dB FB 1 (s + r) := by
      rw [e1, add_sub_cancel_left]; exact hb'
    obtain ⟨_, _, h3⟩ := hk' b hb a ha hab
    exact h3.trans (hk ⟨(b, a), ⟨hb, ha⟩, hab⟩).symm

lemma anti (h : IsShortExact dA FA dB FB dC FC i q) {r : ℤ} (hr : 2 ≤ r) (s : ℤ)
    {δ δ' D D'} (h1 : IsBoundary dA FA dB FB dC FC i q r s (s + 1) δ)
    (h2 : IsBoundary dA FA dB FB dC FC i q r (s + r) (s + r + 1) δ')
    (h3 : IsPageDiff dA FA r (s + 1) (s + r + 1) D) (h4 : IsPageDiff dC FC r s (s + r) D')
    (x) : D (δ x) = -δ' (D' x) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, hb, a, ha, b', hb', e1, rfl, e2⟩ := lift h (by omega) hc
  obtain ⟨_, ha2, e3⟩ := h1 b hb a ha (by rw [e1, add_sub_cancel_left]; exact hb')
  have e4 : dB b' = i (-dA a) := by
    have := congrArg dB e1
    rw [h.2.1.1, map_add, ← h.2.2.2.1] at this
    rw [map_neg]
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hda : -dA a ∈ FA (s + r + 1) := by
    rw [← h.2.2.2.2.2.2.2.1, ← e4]; exact hb'.2
  obtain ⟨hc3, ha3, e5⟩ := h2 b' hb'.1 (-dA a) hda (by rw [e4, sub_self]; exact zero_mem _)
  have e6 : D' (cls dC FC r s (q b) hc) = cls dC FC r (s + r) (q b') hc3 := by
    rw [h4 (q b) hc (e2 ▸ hc3)]
    congr 1
    exact e2.symm
  change D (δ (cls dC FC r s (q b) hc)) = -δ' (D' (cls dC FC r s (q b) hc))
  rw [e6, e5, e3, h3 a ha2 (neg_mem_iff.1 ha3)]
  exact (neg_neg _).symm

lemma conn (h : IsShortExact dA FA dB FB dC FC i q) {r : ℤ} (s : ℤ)
    {δ} (h1 : IsBoundary dA FA dB FB dC FC i q r s (s + 1) δ) (c : C) (hc : c ∈ FC s)
    (h0 : dC c = 0) :
    ∃ b ∈ FB s, ∃ a ∈ FA (s + 1), q b = c ∧ dB b = i a ∧ dA a = 0 ∧
      ∃ (hc : c ∈ Z dC FC r s) (ha : a ∈ Z dA FA r (s + 1)),
        δ (cls dC FC r s c hc) = cls dA FA r (s + 1) a ha := by
  obtain ⟨b, hb, rfl⟩ := lift1 h (s := s) (c := c)
    ⟨hc, by show dC c ∈ FC (s + 1); rw [h0]; exact zero_mem _⟩
  obtain ⟨-, ⟨hdB, -, -⟩, -, hi, hq, hinj, hex, hst, -, -⟩ := h
  obtain ⟨a, ha⟩ := (hex (dB b)).1 (by rw [hq, h0])
  have ha1 : a ∈ FA (s + 1) := by rw [← hst, ha]; exact hb.2
  refine ⟨b, hb.1, a, ha1, rfl, ha.symm, hinj ?_, h1 b hb.1 a ha1 ?_⟩
  · rw [hi, ha, hdB, map_zero]
  · rw [ha, sub_self]; exact zero_mem _
end boundary

lemma five (P V : Type) [Ring P] [AddCommGroup V] [Module P V] (D : P →+ P) (dV : V →+ V)
      (δ : V →+ P) (Δ α β : P) (v₁ α' : V) (ε : ℤ)
      (c1 : ∀ x, Commute Δ x) (c2 : ∀ x, Commute β x)
      (l1 : ∀ x, D (Δ * x) = D Δ * x + Δ * D x) (l2 : ∀ x, D (β * x) = D β * x + β * D x)
      (m1 : ∀ v, δ (Δ • v) = Δ * δ v) (m2 : ∀ v, δ (β • v) = β * δ v)
      (g1 : δ v₁ = α) (g2 : δ α' = β) (g3 : D Δ = ε • (α * β ^ 2)) (g4 : D β = 0)
      (hd : ∀ v, D (δ v) = -δ (dV v))
      (k : ℕ) (T : AddSubgroup V) (hT : Set.InjOn δ T) (h1 : dV (Δ ^ (k + 1) • β • α') ∈ T)
      (h2 : Δ ^ k • β ^ 4 • v₁ ∈ T) :
        dV (Δ ^ (k + 1) • β • α') = -((ε * (k + 1)) • (Δ ^ k • β ^ 4 • v₁)) ∧
        ((3 : ℤ) • (Δ ^ k • β ^ 4 • v₁) = 0 → 3 ∣ k + 1 →
          dV (Δ ^ (k + 1) • β • α') = 0) := by
  have p1 : ∀ (n : ℕ) v, δ (Δ ^ n • v) = Δ ^ n * δ v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [pow_succ', mul_smul, m1, ih, mul_assoc]
  have p2 : ∀ (n : ℕ) v, δ (β ^ n • v) = β ^ n * δ v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [pow_succ', mul_smul, m2, ih, mul_assoc]
  have q0 : D (β * β) = 0 := by rw [l2, g4]; simp
  have q1 : ∀ n : ℕ, D (Δ ^ (n + 1) * (β * β)) = (ε * (n + 1)) • (Δ ^ n * (β ^ 4 * α)) := by
    have e0 : ∀ n : ℕ, D Δ * (Δ ^ n * (β * β)) = ε • (Δ ^ n * (β ^ 4 * α)) := by
      intro n
      rw [g3, smul_mul_assoc]
      congr 1
      have a1 : Commute (Δ ^ n) (α * β ^ 2) := (c1 _).pow_left n
      have a2 : Commute (β ^ 4) α := (c2 _).pow_left 4
      rw [← mul_assoc, ← a1.eq, a2.eq, mul_assoc, mul_assoc]
      congr 2
      rw [← pow_two, ← pow_add]
    intro n
    induction n with
    | zero => 
      rw [zero_add, pow_one, l1, q0, mul_zero, add_zero]
      have := e0 0
      rw [pow_zero, one_mul] at this
      rw [this]; simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, l1, e0, ih, mul_smul_comm, ← mul_assoc Δ, ← pow_succ', ← add_smul]
      congr 1
      push_cast; ring
  have main : dV (Δ ^ (k + 1) • β • α') = -((ε * (k + 1)) • (Δ ^ k • β ^ 4 • v₁)) := by
    apply hT h1 (T.neg_mem (T.zsmul_mem h2 _))
    rw [map_neg, map_zsmul, p1, p2, g1, ← q1, ← neg_eq_iff_eq_neg, ← hd, p1, m2, g2]
  refine ⟨main, fun h3 ⟨m, hm⟩ => ?_⟩
  have : ε * ((k : ℤ) + 1) = (ε * m) * 3 := by
    have : (k : ℤ) + 1 = 3 * m := by exact_mod_cast hm
    rw [this]; ring
  rw [main, this, mul_smul, h3, smul_zero, neg_zero]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_107440.main := by
  refine ⟨?_, ?_⟩
  · intro R A B C _ _ _ _ _ _ _ dA FA dB FB dC FC i q h r hr
    refine ⟨pageDiff h.1 r, pageDiff h.2.2.1 r, bdry h hr, ?_, fun s δ h1 c hc h0 =>
      conn h s h1 c hc h0⟩
    rintro s t u v rfl rfl rfl δ δ' D D' h1 h2 h3 h4
    have key := anti h hr s h1 h2 h3 h4
    refine ⟨key, fun hinj x y z hy hz => hinj ?_⟩
    rw [map_neg, ← hz, ← hy, key, neg_neg]
  · intro P V _ _ _ D dV δ Δ α β v₁ α' ε c1 c2 l1 l2 m1 m2 g1 g2 g3 g4 hd k T hT h1 h2
    exact five P V D dV δ Δ α β v₁ α' ε c1 c2 l1 l2 m1 m2 g1 g2 g3 g4 hd k T hT h1 h2
