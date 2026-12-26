import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3

/-!
Fix a residue class containing at least `c` elements, and choose a pivot
in a `c`-element subset of that class. Pivot-normalized subset sums of a
valid set are distinct. Each outside subset in a given residue class uses
a disjoint block of `2^(c-1)` points in the corresponding fiber.
-/

-- Credit: @DTitovAI
-- The weighted-sum replacement in normalizedSubsetEq
-- follows https://github.com/lefttosolve2/open-math-agents/pull/285784 by @L-account0.

open Finset Arxiv.«2607.08366»

private theorem normalizedSubsetEq {N : ℕ} {A : Finset (ZMod N)} (valid : IsValidMod A)
    {a : ZMod N} (ha : a ∈ A) {S T : Finset (ZMod N)}
    (hs : S ⊆ A.erase a) (ht : T ⊆ A.erase a) (le : S.card ≤ T.card)
    (eq : ∑ x ∈ S, (x - a) = ∑ x ∈ T, (x - a)) : S = T := by
  classical
  have s := hs.trans (erase_subset _ _)
  have t := ht.trans (erase_subset _ _)
  let m (x : ZMod N) := (if x ∉ T then 1 else 0) + (if x ∈ S then 1 else 0) +
    (if x = a then T.card - S.card else 0)
  have total {G : Type} [AddCommMonoid G] (f : ZMod N → G) :
      ∑ x ∈ A, m x • f x =
        (∑ x ∈ A \ T, f x) + (∑ x ∈ S, f x) + (T.card - S.card) • f a := by
    have keep : A.filter (· ∈ S) = S := by ext x; simp; grind
    have rest : A.filter (· ∉ T) = A \ T := by ext x; simp
    simp only [m, add_smul, ite_smul, one_smul, zero_smul, sum_add_distrib]
    rw [← sum_filter, ← sum_filter, rest, keep, sum_ite_eq']
    simp [ha]
  have size : ∑ x ∈ A, m x = A.card := by
    have h := total (fun _ => (1 : ℕ))
    simp [card_sdiff_of_subset t] at h
    have := card_le_card t
    omega
  have weight : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    simp_rw [← nsmul_eq_mul]
    rw [total (fun x => x), add_assoc, ← sum_sdiff t (f := fun x => x)]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at eq
    rw [nsmul_eq_mul, Nat.cast_sub le]
    linear_combination eq
  have h := valid m size weight
  ext x
  by_cases hx : x ∈ A.erase a
  · have one := h x (mem_erase.mp hx).2
    simp only [m, if_neg (mem_erase.mp hx).1] at one
    grind
  · exact iff_of_false (mt (@hs x) hx) (mt (@ht x) hx)

private theorem normalizedSubsetsInjective {N : ℕ} {A : Finset (ZMod N)}
    (valid : IsValidMod A) {a : ZMod N} (ha : a ∈ A) :
    Set.InjOn (fun S : Finset (ZMod N) ↦ ∑ x ∈ S, (x - a)) (A.erase a).powerset := by
  intro S hS T hT heq
  have hSA := mem_powerset.mp hS
  have hTA := mem_powerset.mp hT
  rcases le_total S.card T.card with h | h
  · exact normalizedSubsetEq valid ha hSA hTA h heq
  · exact (normalizedSubsetEq valid ha hTA hSA h heq.symm).symm

private theorem residueFiberBound {d M : ℕ} (hd : 0 < d) (hM : 0 < M)
    (r : ZMod d) (S : Finset (ZMod (d * M)))
    (hS : ∀ x ∈ S, ZMod.castHom (dvd_mul_right d M) (ZMod d) x = r) :
    S.card ≤ M := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (d * M) := ⟨(Nat.mul_pos hd hM).ne'⟩
  let quotient (x : ↥S) : Fin M := ⟨x.val.val / d, by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    simpa only [mul_comm] using x.val.val_lt⟩
  have rem (x : ↥S) : x.val.val % d = r.val := by
    have hx := congrArg ZMod.val (hS x.val x.property)
    rwa [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at hx
  have hinj : Function.Injective quotient := by
    intro x y h
    have hdv : x.val.val / d = y.val.val / d := congrArg Fin.val h
    apply Subtype.ext
    apply ZMod.val_injective (d * M)
    calc
      x.val.val = x.val.val % d + d * (x.val.val / d) := (Nat.mod_add_div _ _).symm
      _ = y.val.val % d + d * (y.val.val / d) := by rw [rem x, rem y, hdv]
      _ = y.val.val := Nat.mod_add_div _ _
  calc
    S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin M) := Fintype.card_le_of_injective quotient hinj
    _ = M := Fintype.card_fin M

private theorem unionRecoverLeft {α : Type*} [DecidableEq α]
    {B L S T : Finset α} (hBL : Disjoint B L) (hS : S ⊆ B) (hT : T ⊆ L) :
    (S ∪ T) ∩ B = S := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hB⟩
    · exact hx
    · exact False.elim (Finset.disjoint_left.mp hBL hB (hT hx))
  · exact fun hx ↦ ⟨Or.inl hx, hS hx⟩

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3.H1 := by
  intro n N hN A hAn valid d c hd hdvd hc hsize
  classical
  obtain ⟨M, rfl⟩ := hdvd
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hN)
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (d * M) := ⟨hN.ne'⟩
  let reduce : ZMod (d * M) →+* ZMod d := ZMod.castHom (dvd_mul_right d M) (ZMod d)
  have largeClass : ∃ r : ZMod d, c ≤ (A.filter (fun x ↦ reduce x = r)).card := by
    by_contra! hall
    have hsum : A.card = ∑ r : ZMod d, (A.filter fun x ↦ reduce x = r).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
    have hupper : (∑ r : ZMod d, (A.filter fun x ↦ reduce x = r).card) ≤
        ∑ _r : ZMod d, (c - 1) := by
      apply Finset.sum_le_sum
      intro r _
      have := hall r
      omega
    simp only [sum_const, card_univ, ZMod.card, Nat.nsmul_eq_mul] at hupper
    omega
  obtain ⟨r₀, hr₀⟩ := largeClass
  obtain ⟨C, hC, hCc⟩ := Finset.exists_subset_card_eq hr₀
  have hCA : C ⊆ A := hC.trans (filter_subset _ _)
  have hCne : C.Nonempty := card_pos.mp (by simpa [hCc] using hc)
  obtain ⟨a, ha⟩ := hCne
  let B := A \ C
  let L := C.erase a
  have hB : B ⊆ A.erase a := by
    intro x hx
    refine mem_erase.mpr ⟨?_, (mem_sdiff.mp hx).1⟩
    intro h
    exact (mem_sdiff.mp hx).2 (h.symm ▸ ha)
  have hL : L ⊆ A.erase a := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1, hCA (mem_erase.mp hx).2⟩
  have hdisj : Disjoint B L := Finset.disjoint_left.mpr fun _ hx hy ↦
    (mem_sdiff.mp hx).2 ((mem_erase.mp hy).2)
  let value (S : Finset (ZMod (d * M))) : ZMod (d * M) := ∑ x ∈ S, (x - a)
  let bucket (r : ZMod d) := B.powerset.filter (fun S ↦ reduce (value S) = r)
  have hzero (T : Finset (ZMod (d * M))) (hT : T ⊆ L) : reduce (value T) = 0 := by
    change reduce (∑ x ∈ T, (x - a)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro x hx
    rw [map_sub, (mem_filter.mp (hC ((mem_erase.mp (hT hx)).2))).2,
      (mem_filter.mp (hC ha)).2, sub_self]
  have capacity (r : ZMod d) : (bucket r).card ≤ M / 2 ^ (c - 1) := by
    let pairs := bucket r ×ˢ L.powerset
    let fiber := (univ : Finset (ZMod (d * M))).filter (fun x ↦ reduce x = r)
    let send (p : Finset (ZMod (d * M)) × Finset (ZMod (d * M))) := value (p.1 ∪ p.2)
    have left (p) (hp : p ∈ pairs) : p.1 ⊆ B :=
      mem_powerset.mp (mem_filter.mp (mem_product.mp hp).1).1
    have right (p) (hp : p ∈ pairs) : p.2 ⊆ L := mem_powerset.mp (mem_product.mp hp).2
    have hsend : Set.MapsTo send pairs fiber := by
      intro p hp
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hdj := hdisj.mono (left p hp) (right p hp)
      have hadd : send p = value p.1 + value p.2 := Finset.sum_union hdj
      rw [hadd, map_add, hzero _ (right p hp), add_zero]
      exact (mem_filter.mp (mem_product.mp hp).1).2
    have hinj : Set.InjOn send pairs := by
      intro p hp q hq heq
      have hu (v) (hv : v ∈ pairs) : v.1 ∪ v.2 ⊆ A.erase a :=
        union_subset ((left v hv).trans hB) ((right v hv).trans hL)
      have he : p.1 ∪ p.2 = q.1 ∪ q.2 := normalizedSubsetsInjective valid (hCA ha)
        (mem_powerset.mpr (hu p hp)) (mem_powerset.mpr (hu q hq)) heq
      apply Prod.ext
      · simpa only [unionRecoverLeft hdisj (left p hp) (right p hp),
          unionRecoverLeft hdisj (left q hq) (right q hq)] using congrArg (fun S ↦ S ∩ B) he
      · have he' : p.2 ∪ p.1 = q.2 ∪ q.1 := by simpa only [union_comm] using he
        simpa only [unionRecoverLeft hdisj.symm (right p hp) (left p hp),
          unionRecoverLeft hdisj.symm (right q hq) (left q hq)] using congrArg (fun S ↦ S ∩ L) he'
    have hle := Finset.card_le_card_of_injOn send hsend hinj
    have hf : fiber.card ≤ M :=
      residueFiberBound hd hM r fiber (fun _ hx ↦ (mem_filter.mp hx).2)
    have hlc : L.card = c - 1 := by simp [L, card_erase_of_mem ha, hCc]
    have hprod : (bucket r).card * 2 ^ (c - 1) ≤ M := by
      simpa only [pairs, card_product, card_powerset, hlc] using hle.trans hf
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hprod
  have hBc : B.card = n - c := by simp [B, card_sdiff_of_subset hCA, hAn, hCc]
  have hsum : 2 ^ (n - c) = ∑ r : ZMod d, (bucket r).card := by
    have hcount : B.powerset.card = ∑ r : ZMod d, (bucket r).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
    simpa only [card_powerset, hBc] using hcount
  rw [Nat.mul_div_cancel_left M hd, hsum]
  calc
    _ ≤ ∑ _r : ZMod d, M / 2 ^ (c - 1) := Finset.sum_le_sum (fun r _ ↦ capacity r)
    _ = _ := by simp only [sum_const, card_univ, ZMod.card, Nat.nsmul_eq_mul]
