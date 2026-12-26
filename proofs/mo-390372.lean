import OMAStatements.S_mo_390372
import Mathlib

namespace OMA.P_mo_390372

open OMA.S_mo_390372

private lemma filtClamp_mono {K : ℤ → Type u} [∀ m, AddCommGroup (K m)] {n : ℕ}
    {F : ℕ → ∀ m, AddSubgroup (K m)}
    (hmono : ∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → F p₁ m ≤ F p₂ m)
    {p₁ p₂ : ℤ} (m : ℤ) (hp : p₁ ≤ p₂) :
    filtClamp (n := n) F p₁ m ≤ filtClamp (n := n) F p₂ m := by
  unfold filtClamp
  by_cases h1 : p₁ ≤ 0
  · rw [if_pos h1]; exact bot_le
  · rw [if_neg h1]
    have h3 : ¬ p₂ ≤ 0 := by omega
    rw [if_neg h3]
    by_cases h4 : (n : ℤ) ≤ p₂
    · rw [if_pos h4]; exact le_top
    · rw [if_neg h4]
      have h2 : ¬ (n : ℤ) ≤ p₁ := by omega
      rw [if_neg h2]
      exact hmono m (Int.toNat_le_toNat hp)

private lemma filtClamp_d {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)}
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1))
    (p m : ℤ) {x : K m} (hx : x ∈ filtClamp (n := n) F p m) :
    d m x ∈ filtClamp (n := n) F p (m + 1) := by
  unfold filtClamp at hx ⊢
  split_ifs at hx ⊢ with h1 h2
  · rw [AddSubgroup.mem_bot] at hx; rw [hx, map_zero]; exact zero_mem _
  · trivial
  · exact hdF p.toNat m x hx

private lemma d_dPrev {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    (m : ℤ) (y : K (m - 1)) : d m (dPrev d m y) = 0 := by
  have heq : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
      d m₂ (idxCast h z) =
        idxCast (congrArg (· + 1) h) (d m₁ z) := by
    intro m₁ m₂ h z; subst h; rfl
  change d m (idxCast (show m - 1 + 1 = m by omega) (d (m - 1) y)) = 0
  rw [heq (m - 1 + 1) m (show m - 1 + 1 = m by omega) (d (m - 1) y), hdd (m - 1) y, map_zero]

private lemma dPrev_mem_filt {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)}
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1))
    (p m : ℤ) {y : K (m - 1)} (hy : y ∈ filtClamp (n := n) F p (m - 1)) :
    dPrev d m y ∈ filtClamp (n := n) F p m := by
  have h1 : d (m - 1) y ∈ filtClamp (n := n) F p (m - 1 + 1) := filtClamp_d hdF p (m - 1) hy
  have hcast : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
      z ∈ filtClamp (n := n) F p m₁ →
        idxCast h z ∈ filtClamp (n := n) F p m₂ := by
    intro m₁ m₂ h z hz; subst h; exact hz
  exact hcast (m - 1 + 1) m (by omega) (d (m - 1) y) h1

private lemma ssZ_zero_eq {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)}
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)) (p m : ℤ) :
    ssZ (n := n) d F 0 p m = filtClamp (n := n) F p m := by
  ext x
  change (x ∈ filtClamp (n := n) F p m ∧ d m x ∈ filtClamp (n := n) F (p - (0 : ℕ)) (m + 1)) ↔ _
  simp only [Nat.cast_zero, sub_zero]
  exact ⟨And.left, fun hx => ⟨hx, filtClamp_d hdF p m hx⟩⟩

private lemma ssB_le_ssZ {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)} (r : ℕ) (p m : ℤ) :
    ssB (n := n) d F r p m ≤ ssZ (n := n) d F r p m := by
  unfold ssB
  split_ifs with hr
  · exact bot_le
  · intro x hx
    obtain ⟨hxF, y, -, rfl⟩ := hx
    exact ⟨hxF, by rw [d_dPrev hdd]; exact zero_mem _⟩

private lemma d_mem_ssZ_shift {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)} (r : ℕ) (p m : ℤ)
    {x : K m} (hx : x ∈ ssZ (n := n) d F r p m) :
    d m x ∈ ssZ (n := n) d F r (p - r) (m + 1) :=
  ⟨hx.2, by rw [hdd]; exact zero_mem _⟩

private lemma d_mem_ssD_shift {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)}
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)) (r : ℕ) (p m : ℤ)
    {x : K m} (hx : x ∈ ssD (n := n) d F r p m) :
    d m x ∈ ssD (n := n) d F r (p - r) (m + 1) := by
  unfold ssD at hx ⊢
  rw [AddSubgroup.mem_sup] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  rw [map_add]
  refine add_mem ?_ ?_
  · split_ifs at ha with hr
    · subst hr
      simp only [Nat.cast_zero, sub_zero, ↓reduceIte]
      exact AddSubgroup.mem_sup_left (filtClamp_d hdF (p - 1) m ha)
    · rw [if_neg hr]
      have hd_mem : d m a ∈ filtClamp (n := n) F (p - r) (m + 1) := by
        have h := ha.2
        have heq : (p - 1) - ((r - 1 : ℕ) : ℤ) = p - (r : ℤ) := by omega
        rwa [heq] at h
      have hcast_eq : ∃ y : K (m + 1 - 1), y ∈ filtClamp (n := n) F ((p - r) + r - 1) (m + 1 - 1) ∧
          dPrev d (m + 1) y = d m a := by
        refine ⟨idxCast (show m = m + 1 - 1 by omega) a, ?_, ?_⟩
        · have heq : (p - (r : ℤ)) + (r : ℤ) - 1 = p - 1 := by omega
          rw [heq]
          have hcast : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
              z ∈ filtClamp (n := n) F (p - 1) m₁ →
                idxCast h z ∈ filtClamp (n := n) F (p - 1) m₂ := by
            intro m₁ m₂ h z hz; subst h; exact hz
          exact hcast m (m + 1 - 1) (by omega) a ha.1
        · have hdp : ∀ (k₁ k₂ : ℤ) (h : k₁ = k₂) (z : K k₁),
              idxCast (K := K) (congrArg (· + 1) h.symm)
                (d k₂ (idxCast (K := K) h z)) =
                d k₁ z := by
            intro k₁ k₂ h z; subst h; rfl
          exact hdp m (m + 1 - 1) (by omega) a
      refine AddSubgroup.mem_sup_right ?_
      unfold ssB
      rw [if_neg hr]
      exact ⟨hd_mem, hcast_eq⟩
  · have hb0 : d m b = 0 := by
      unfold ssB at hb
      split_ifs at hb with hr
      · rw [AddSubgroup.mem_bot] at hb; rw [hb, map_zero]
      · obtain ⟨-, y, -, rfl⟩ := hb; exact d_dPrev hdd m y
    rw [hb0]; exact zero_mem _

private noncomputable def ssDr {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    (d : ∀ m, K m →+ K (m + 1)) (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} (F : ℕ → ∀ m, AddSubgroup (K m))
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)) (r : ℕ) (p m : ℤ) :
    ssE (n := n) d F r p m →+ ssE (n := n) d F r (p - r) (m + 1) :=
  QuotientAddGroup.lift ((ssD (n := n) d F r p m).addSubgroupOf (ssZ (n := n) d F r p m))
    ((QuotientAddGroup.mk' ((ssD (n := n) d F r (p - r) (m + 1)).addSubgroupOf
      (ssZ (n := n) d F r (p - r) (m + 1)))).comp
      (AddMonoidHom.mk' (fun x : ssZ (n := n) d F r p m =>
        (⟨d m x.1, d_mem_ssZ_shift hdd r p m x.2⟩ : ssZ (n := n) d F r (p - r) (m + 1)))
        (fun x y => Subtype.ext (map_add (d m) x.1 y.1))))
    (fun x hx => by
      change QuotientAddGroup.mk (s := (ssD (n := n) d F r (p - r) (m + 1)).addSubgroupOf _)
        ⟨d m x.1, d_mem_ssZ_shift hdd r p m x.2⟩ = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact d_mem_ssD_shift hdd hdF r p m hx)

private lemma cast_ssE_mk {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    {d : ∀ m, K m →+ K (m + 1)} {n : ℕ} {F : ℕ → ∀ m, AddSubgroup (K m)}
    (r : ℕ) {p₁ p₂ m₁ m₂ : ℤ} (hp : p₁ = p₂) (hm : m₁ = m₂)
    (x : ssZ (n := n) d F r p₁ m₁) :
    ssECast (n := n) d F r hp hm (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨idxCast hm x.1, by
        subst hp; subst hm; exact x.2⟩ := by
  subst hp; subst hm; rfl

private lemma thirdIso {G : Type u} [AddCommGroup G]
    (Z₁ Z₂ D₁ D₂ : AddSubgroup G)
    (hZ : Z₂ ≤ Z₁) (_hD₂ : D₂ ≤ Z₂) (_hD₁ : D₁ ≤ Z₁)
    (hinter : Z₂ ⊓ (D₁ ⊔ D₂) = D₂)
    (Hker Him : AddSubgroup (Z₁ ⧸ D₁.addSubgroupOf Z₁))
    (hker_mem : ∀ x : Z₁, QuotientAddGroup.mk (s := D₁.addSubgroupOf Z₁) x ∈ Hker ↔ x.1 ∈ Z₂ ⊔ D₁)
    (him_mem : ∀ x : Z₁, QuotientAddGroup.mk (s := D₁.addSubgroupOf Z₁) x ∈ Him ↔ x.1 ∈ D₂ ⊔ D₁) :
    Nonempty ((Hker ⧸ Him.addSubgroupOf Hker) ≃+ (Z₂ ⧸ D₂.addSubgroupOf Z₂)) := by
  let φ : Z₂ →+ (Hker ⧸ Him.addSubgroupOf Hker) :=
    (QuotientAddGroup.mk' (Him.addSubgroupOf Hker)).comp
      (AddMonoidHom.mk'
        (fun x : Z₂ => (⟨QuotientAddGroup.mk ⟨x.1, hZ x.2⟩,
          (hker_mem ⟨x.1, hZ x.2⟩).mpr (AddSubgroup.mem_sup_left x.2)⟩ : Hker))
        (fun _ _ => Subtype.ext rfl))
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨c, hc⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hxmem : x.1 ∈ Z₂ ⊔ D₁ := (hker_mem x).mp hc
    rw [AddSubgroup.mem_sup] at hxmem
    obtain ⟨z, hz, d₁, hd₁, hsum⟩ := hxmem
    refine ⟨⟨z, hz⟩, ?_⟩
    change QuotientAddGroup.mk (s := Him.addSubgroupOf Hker)
      ⟨QuotientAddGroup.mk ⟨z, hZ hz⟩, _⟩ =
      QuotientAddGroup.mk (s := Him.addSubgroupOf Hker) ⟨QuotientAddGroup.mk x, hc⟩
    rw [QuotientAddGroup.eq]
    change QuotientAddGroup.mk (s := D₁.addSubgroupOf Z₁) (⟨-z, neg_mem (hZ hz)⟩ + x) ∈ Him
    rw [him_mem]
    have hdiff : -z + x.1 = d₁ := by rw [← hsum]; abel
    change -z + x.1 ∈ D₂ ⊔ D₁
    rw [hdiff]
    exact AddSubgroup.mem_sup_right hd₁
  have hker : φ.ker = D₂.addSubgroupOf Z₂ := by
    ext x
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk (s := Him.addSubgroupOf Hker)
      ⟨QuotientAddGroup.mk ⟨x.1, hZ x.2⟩, _⟩ = 0 ↔ x.1 ∈ D₂
    rw [QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk (s := D₁.addSubgroupOf Z₁) ⟨x.1, hZ x.2⟩ ∈ Him ↔ x.1 ∈ D₂
    rw [him_mem]
    constructor
    · intro hx
      have hmem : x.1 ∈ Z₂ ⊓ (D₁ ⊔ D₂) := ⟨x.2, by rw [sup_comm]; exact hx⟩
      rwa [hinter] at hmem
    · intro hx
      exact AddSubgroup.mem_sup_left hx
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)).symm⟩

private lemma ss_page_transition {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    (d : ∀ m, K m →+ K (m + 1)) (hdd : ∀ m x, d (m + 1) (d m x) = 0)
    {n : ℕ} (F : ℕ → ∀ m, AddSubgroup (K m))
    (hmono : ∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → F p₁ m ≤ F p₂ m)
    (hdF : ∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)) (r : ℕ) (p m : ℤ) :
    Nonempty (((ssDr d hdd F hdF r p m).ker ⧸
      ((ssECast (n := n) d F r (show (p + r) - r = p by omega)
        (show m - 1 + 1 = m by omega)).toAddMonoidHom.comp
        (ssDr d hdd F hdF r (p + r) (m - 1))).range.addSubgroupOf _) ≃+
      ssE (n := n) d F (r + 1) p m) := by
  have hZ : ssZ (n := n) d F (r + 1) p m ≤ ssZ (n := n) d F r p m := fun x hx =>
    ⟨hx.1, filtClamp_mono hmono (m + 1) (by omega) hx.2⟩
  have hD₁ : ssD (n := n) d F r p m ≤ ssZ (n := n) d F r p m := by
    unfold ssD
    refine sup_le ?_ (ssB_le_ssZ hdd r p m)
    split_ifs with hr
    · subst hr; rw [ssZ_zero_eq hdF]; exact filtClamp_mono hmono m (by omega)
    · intro x hx
      refine ⟨filtClamp_mono hmono m (by omega) hx.1, ?_⟩
      have heq : (p - 1) - ((r - 1 : ℕ) : ℤ) = p - (r : ℤ) := by omega
      rw [← heq]; exact hx.2
  have hD₂ : ssD (n := n) d F (r + 1) p m ≤ ssZ (n := n) d F (r + 1) p m := by
    unfold ssD
    refine sup_le ?_ (ssB_le_ssZ hdd (r + 1) p m)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    intro x hx
    refine ⟨filtClamp_mono hmono m (by omega) hx.1, ?_⟩
    have heq : (p - 1) - (r : ℤ) = p - ((r + 1 : ℕ) : ℤ) := by omega
    rw [← heq]; exact hx.2
  have hinter : ssZ (n := n) d F (r + 1) p m ⊓ (ssD (n := n) d F r p m ⊔ ssD (n := n) d F (r + 1) p m) =
      ssD (n := n) d F (r + 1) p m := by
    apply le_antisymm
    · intro x ⟨hxZ, hxU⟩
      have hB_le : ssB (n := n) d F r p m ≤ ssB (n := n) d F (r + 1) p m := by
        unfold ssB
        by_cases hr : r = 0
        · subst hr; simp
        · simp only [hr, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          intro y ⟨hy1, z, hz, hzy⟩
          exact ⟨hy1, z, filtClamp_mono hmono (m - 1) (by omega) hz, hzy⟩
      have hU_le : ssD (n := n) d F r p m ⊔ ssD (n := n) d F (r + 1) p m ≤
          (if r = 0 then filtClamp (n := n) F (p - 1) m else ssZ (n := n) d F (r - 1) (p - 1) m) ⊔
          ssB (n := n) d F (r + 1) p m := by
        unfold ssD
        refine sup_le (sup_le le_sup_left (hB_le.trans le_sup_right)) ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        refine sup_le ?_ le_sup_right
        split_ifs with hr
        · subst hr
          exact le_trans (show ssZ (n := n) d F 0 (p - 1) m ≤ filtClamp (n := n) F (p - 1) m
            from fun _ hy => hy.1) le_sup_left
        · exact le_trans (show ssZ (n := n) d F r (p - 1) m ≤ ssZ (n := n) d F (r - 1) (p - 1) m
            from fun _ hy => ⟨hy.1, filtClamp_mono hmono (m + 1) (by omega) hy.2⟩) le_sup_left
      have hx' := hU_le hxU
      rw [AddSubgroup.mem_sup] at hx'
      obtain ⟨a, ha, b, hb, rfl⟩ := hx'
      have hbZ : b ∈ ssZ (n := n) d F (r + 1) p m := ssB_le_ssZ hdd (r + 1) p m hb
      have haZ : a ∈ ssZ (n := n) d F (r + 1) p m := by
        have hsub := (ssZ (n := n) d F (r + 1) p m).sub_mem hxZ hbZ
        rwa [add_sub_cancel_right] at hsub
      have haZ' : a ∈ ssZ (n := n) d F r (p - 1) m := by
        have haF : a ∈ filtClamp (n := n) F (p - 1) m := by
          split_ifs at ha with hr
          · exact ha
          · exact ha.1
        have heq : (p - 1) - (r : ℤ) = p - ((r + 1 : ℕ) : ℤ) := by omega
        exact ⟨haF, by rw [heq]; exact haZ.2⟩
      unfold ssD
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact add_mem (AddSubgroup.mem_sup_left haZ') (AddSubgroup.mem_sup_right hb)
    · exact le_inf hD₂ le_sup_right
  have hker_mem : ∀ x : ssZ (n := n) d F r p m,
      QuotientAddGroup.mk (s := (ssD (n := n) d F r p m).addSubgroupOf _) x ∈
        (ssDr d hdd F hdF r p m).ker ↔
        x.1 ∈ ssZ (n := n) d F (r + 1) p m ⊔ ssD (n := n) d F r p m := by
    intro x
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk (s := (ssD (n := n) d F r (p - r) (m + 1)).addSubgroupOf _)
      ⟨d m x.1, _⟩ = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · intro hdx
      change d m x.1 ∈ ssD (n := n) d F r (p - r) (m + 1) at hdx
      unfold ssD at hdx
      rw [AddSubgroup.mem_sup] at hdx
      obtain ⟨a, ha, b, hb, hab⟩ := hdx
      by_cases hr : r = 0
      · subst hr
        unfold ssB at hb
        simp only [↓reduceIte, AddSubgroup.mem_bot] at hb
        rw [hb, add_zero] at hab
        have hx1 : x.1 ∈ ssZ (n := n) d F 1 p m := by
          refine ⟨x.2.1, ?_⟩
          rw [← hab]
          simp only [↓reduceIte] at ha
          have heq : p - ((1 : ℕ) : ℤ) = p - 1 := by omega
          rw [heq]; simpa using ha
        exact AddSubgroup.mem_sup_left hx1
      · unfold ssB at hb
        rw [if_neg hr] at hb
        obtain ⟨-, y, hy, rfl⟩ := hb
        let y' : K m := idxCast (show m + 1 - 1 = m by omega) y
        have hdy : d m y' = dPrev d (m + 1) y := by
          change d m (idxCast (show m + 1 - 1 = m by omega) y) =
            idxCast (show m + 1 - 1 + 1 = m + 1 by omega) (d (m + 1 - 1) y)
          have hgen : ∀ (k₁ k₂ : ℤ) (h : k₁ = k₂) (z : K k₁),
              d k₂ (idxCast h z) =
                idxCast (congrArg (· + 1) h) (d k₁ z) := by
            intro k₁ k₂ h z; subst h; rfl
          exact hgen (m + 1 - 1) m (by omega) y
        have hy'F : y' ∈ filtClamp (n := n) F (p - 1) m := by
          have heq : (p - (r : ℤ)) + (r : ℤ) - 1 = p - 1 := by omega
          rw [heq] at hy
          have hcast : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
              z ∈ filtClamp (n := n) F (p - 1) m₁ →
                idxCast h z ∈ filtClamp (n := n) F (p - 1) m₂ := by
            intro m₁ m₂ h z hz; subst h; exact hz
          exact hcast (m + 1 - 1) m (by omega) y hy
        have haF : a ∈ filtClamp (n := n) F (p - ((r + 1 : ℕ) : ℤ)) (m + 1) := by
          rw [if_neg hr] at ha
          have heq : (p - (r : ℤ)) - 1 = p - ((r + 1 : ℕ) : ℤ) := by omega
          rw [← heq]; exact ha.1
        have hxb : x.1 - y' ∈ ssZ (n := n) d F (r + 1) p m := by
          refine ⟨sub_mem x.2.1 (filtClamp_mono hmono m (by omega) hy'F), ?_⟩
          rw [map_sub, hdy]
          have : d m x.1 - dPrev d (m + 1) y = a := by rw [← hab]; abel
          rw [this]; exact haF
        have hyD : y' ∈ ssD (n := n) d F r p m := by
          unfold ssD; rw [if_neg hr]
          refine AddSubgroup.mem_sup_left ⟨hy'F, ?_⟩
          rw [hdy]
          have : dPrev d (m + 1) y = d m x.1 - a := by rw [← hab]; abel
          rw [this]
          have heq : (p - 1) - ((r - 1 : ℕ) : ℤ) = p - (r : ℤ) := by omega
          rw [heq]
          exact sub_mem x.2.2 (filtClamp_mono hmono (m + 1) (by omega) haF)
        have : x.1 = (x.1 - y') + y' := by abel
        rw [this]
        exact add_mem (AddSubgroup.mem_sup_left hxb) (AddSubgroup.mem_sup_right hyD)
    · intro hx
      change d m x.1 ∈ ssD (n := n) d F r (p - r) (m + 1)
      rw [AddSubgroup.mem_sup] at hx
      obtain ⟨z, hz, w, hw, hzw⟩ := hx
      rw [← hzw, map_add]
      refine add_mem ?_ (d_mem_ssD_shift hdd hdF r p m hw)
      unfold ssD
      refine AddSubgroup.mem_sup_left ?_
      split_ifs with hr
      · subst hr
        have heq : p - ((1 : ℕ) : ℤ) = (p - (0 : ℕ)) - 1 := by omega
        rw [← heq]; exact hz.2
      · have heq : p - ((r + 1 : ℕ) : ℤ) = ((p - (r : ℤ)) - 1) := by omega
        exact ⟨by rw [← heq]; exact hz.2, by rw [hdd]; exact zero_mem _⟩
  have him_mem : ∀ x : ssZ (n := n) d F r p m,
      QuotientAddGroup.mk (s := (ssD (n := n) d F r p m).addSubgroupOf _) x ∈
        ((ssECast (n := n) d F r (show (p + r) - r = p by omega)
          (show m - 1 + 1 = m by omega)).toAddMonoidHom.comp
          (ssDr d hdd F hdF r (p + r) (m - 1))).range ↔
        x.1 ∈ ssD (n := n) d F (r + 1) p m ⊔ ssD (n := n) d F r p m := by
    intro x
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hcast := cast_ssE_mk (d := d) (F := F) r
        (show (p + r) - r = p by omega) (show m - 1 + 1 = m by omega)
        ⟨d (m - 1) y.1, d_mem_ssZ_shift hdd r (p + r) (m - 1) y.2⟩
      change ssECast (n := n) d F r _ _ (QuotientAddGroup.mk ⟨d (m - 1) y.1, _⟩) =
        QuotientAddGroup.mk x at hq
      rw [hcast, QuotientAddGroup.eq] at hq
      have hdiff : -dPrev d m y.1 + x.1 ∈ ssD (n := n) d F r p m := hq
      have hdyB : dPrev d m y.1 ∈ ssB (n := n) d F (r + 1) p m := by
        unfold ssB
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have heq1 : p + ((r + 1 : ℕ) : ℤ) - 1 = p + (r : ℤ) := by omega
        have hdpF : dPrev d m y.1 ∈ filtClamp (n := n) F p m := by
          have hy2 := y.2.2
          have hcast' : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
              z ∈ filtClamp (n := n) F ((p + r) - r) m₁ →
                idxCast h z ∈ filtClamp (n := n) F p m₂ := by
            intro m₁ m₂ h z hz; subst h
            have hp' : (p + (r : ℤ)) - (r : ℤ) = p := by omega
            rwa [← hp']
          exact hcast' (m - 1 + 1) m (by omega) (d (m - 1) y.1) hy2
        exact ⟨hdpF, y.1, by rw [heq1]; exact y.2.1, rfl⟩
      have : x.1 = dPrev d m y.1 + (-dPrev d m y.1 + x.1) := by abel
      rw [this]
      exact add_mem (AddSubgroup.mem_sup_left (by unfold ssD; exact AddSubgroup.mem_sup_right hdyB))
        (AddSubgroup.mem_sup_right hdiff)
    · intro hx
      rw [AddSubgroup.mem_sup] at hx
      obtain ⟨w₂, hw₂, w₁, hw₁, hwsum⟩ := hx
      have hsplit : ∃ b ∈ ssB (n := n) d F (r + 1) p m, ∃ d₁ ∈ ssD (n := n) d F r p m,
          x.1 = b + d₁ := by
        unfold ssD at hw₂
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hw₂
        rw [AddSubgroup.mem_sup] at hw₂
        obtain ⟨a, ha, b, hb, rfl⟩ := hw₂
        have haD : a ∈ ssD (n := n) d F r p m := by
          unfold ssD
          refine AddSubgroup.mem_sup_left ?_
          split_ifs with hr
          · subst hr; exact ha.1
          · exact ⟨ha.1, filtClamp_mono hmono (m + 1) (by omega) ha.2⟩
        exact ⟨b, hb, a + w₁, add_mem haD hw₁, by rw [← hwsum]; abel⟩
      obtain ⟨b, hb, d₁, hd₁, hxbd⟩ := hsplit
      unfold ssB at hb
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hb
      obtain ⟨hbF, y, hy, rfl⟩ := hb
      have heq1 : p + ((r + 1 : ℕ) : ℤ) - 1 = p + (r : ℤ) := by omega
      rw [heq1] at hy
      have hyZ : y ∈ ssZ (n := n) d F r (p + r) (m - 1) := by
        refine ⟨hy, ?_⟩
        have hcast' : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : K m₁),
            idxCast h z ∈ filtClamp (n := n) F p m₂ →
              z ∈ filtClamp (n := n) F ((p + r) - r) m₁ := by
          intro m₁ m₂ h z hz; subst h
          have hp' : (p + (r : ℤ)) - (r : ℤ) = p := by omega
          rwa [hp']
        exact hcast' (m - 1 + 1) m (by omega) (d (m - 1) y) hbF
      refine ⟨QuotientAddGroup.mk ⟨y, hyZ⟩, ?_⟩
      change ssECast (n := n) d F r _ _ (QuotientAddGroup.mk ⟨d (m - 1) y, _⟩) = QuotientAddGroup.mk x
      rw [cast_ssE_mk, QuotientAddGroup.eq]
      change -dPrev d m y + x.1 ∈ ssD (n := n) d F r p m
      have : -dPrev d m y + x.1 = d₁ := by rw [hxbd]; abel
      rw [this]; exact hd₁
  exact thirdIso (ssZ d F r p m) (ssZ d F (r + 1) p m) (ssD d F r p m) (ssD d F (r + 1) p m)
    hZ hD₂ hD₁ hinter _ _ hker_mem him_mem

end OMA.P_mo_390372

theorem OMA.solution : type_of% @OMA.S_mo_390372.main := by
  refine ⟨?_, ?_⟩
  · intro X _ n T hT0 hTn hcl hmono
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k W ι V hVW hcov s hcomp
      let f : W → ℤ := fun x =>
        let i := (hcov x.1 x.2).choose
        (s i).1 ⟨x.1, (hcov x.1 x.2).choose_spec⟩
      have hf_eq : ∀ i (x : X) (hx : x ∈ V i), f ⟨x, hVW i hx⟩ = (s i).1 ⟨x, hx⟩ := fun i x hx =>
        hcomp _ i x (hcov x (hVW i hx)).choose_spec hx
      have hlc : IsLocallyConstant f := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        let i := (hcov x.1 x.2).choose
        have hxi : x.1 ∈ V i := (hcov x.1 x.2).choose_spec
        have hloc := (s i).1.isLocallyConstant
        rw [IsLocallyConstant.iff_eventually_eq] at hloc
        have hlocx := hloc ⟨x.1, hxi⟩
        rw [eventually_nhds_iff] at hlocx ⊢
        obtain ⟨O, hO, hOopen, hxO⟩ := hlocx
        rw [isOpen_induced_iff] at hOopen
        obtain ⟨U, hUopen, rfl⟩ := hOopen
        refine ⟨Subtype.val ⁻¹' (U ∩ (V i).1), ?_,
          (hUopen.inter (V i).isOpen).preimage continuous_subtype_val, ⟨hxO, hxi⟩⟩
        intro y ⟨hyU, hyV⟩
        change f y = f x
        rw [hf_eq i y.1 hyV, hf_eq i x.1 hxi]
        exact hO ⟨y.1, hyV⟩ hyU
      have hvan : ∀ x : W, x.1 ∉ (T k)ᶜ → f x = 0 := fun x hx => by
        let i := (hcov x.1 x.2).choose
        have hxi : x.1 ∈ V i := (hcov x.1 x.2).choose_spec
        exact (s i).2 ⟨x.1, hxi⟩ hx
      refine ⟨⟨⟨f, hlc⟩, hvan⟩, hf_eq, fun t ht => Subtype.ext (LocallyConstant.ext fun x => ?_)⟩
      let i := (hcov x.1 x.2).choose
      have hxi : x.1 ∈ V i := (hcov x.1 x.2).choose_spec
      exact (ht i x.1 hxi).trans (hf_eq i x.1 hxi).symm
    · intro W
      refine ⟨?_, ?_, ?_⟩
      · ext s; simp only [OMA.S_mo_390372.ZSub, AddSubgroup.mem_mk, AddSubgroup.mem_bot,
          hTn, Set.compl_univ, Set.mem_empty_iff_false, not_false_eq_true,
          forall_true_left]
        exact ⟨fun h => LocallyConstant.ext fun x => h x, fun h x => by rw [h]; rfl⟩
      · ext s; simp [OMA.S_mo_390372.ZSub, hT0]
      · intro k₁ k₂ hk s hs x hx
        exact hs x (fun hnot => hnot (hmono (Nat.sub_le_sub_left hk n) (not_not.mp hx)))
    · intro k x
      refine ⟨fun hx => ?_, fun hx W s hxW => s.2 ⟨x, hxW⟩ (not_not.mpr hx)⟩
      refine ⟨⟨(T k)ᶜ, (hcl k).isOpen_compl⟩, hx, fun c =>
        ⟨⟨LocallyConstant.const _ c, fun y hy => absurd y.2 hy⟩, fun _ => rfl⟩⟩
    · intro p hp x
      refine ⟨fun ⟨hx1, hx2⟩ => ?_,
        fun hx W s hxW => s.2 ⟨x, hxW⟩ (not_not.mpr (hmono (by omega) hx)),
        fun hx => ⟨⟨(T (n - p))ᶜ, (hcl _).isOpen_compl⟩, hx,
          fun s y hy => absurd y.2 hy⟩⟩
      refine ⟨⟨(T (n - p - 1))ᶜ, (hcl _).isOpen_compl⟩, hx2,
        fun c => ⟨⟨LocallyConstant.const _ c, fun y hy => by
          rw [show n - (p + 1) = n - p - 1 by omega] at hy
          exact absurd y.2 hy⟩, rfl⟩,
        fun s => s.2 ⟨x, hx2⟩ (not_not.mpr hx1)⟩
  · intro K _ d hdd n F hF0 hFn hmono hdF
    refine ⟨?_, ?_, ?_⟩
    · intro p m
      have hZ : OMA.S_mo_390372.ssZ (n := n) d F 0 p m = OMA.S_mo_390372.filtClamp (n := n) F p m :=
        OMA.P_mo_390372.ssZ_zero_eq hdF p m
      have hD : OMA.S_mo_390372.ssD (n := n) d F 0 p m =
          OMA.S_mo_390372.filtClamp (n := n) F (p - 1) m := by
        simp [OMA.S_mo_390372.ssD, OMA.S_mo_390372.ssB]
      let subEq : OMA.S_mo_390372.ssZ (n := n) d F 0 p m →+
          OMA.S_mo_390372.filtClamp (n := n) F p m :=
        AddMonoidHom.mk' (fun x => ⟨x.1, (SetLike.ext_iff.mp hZ x.1).mp x.2⟩) (fun _ _ => rfl)
      let φ : OMA.S_mo_390372.ssZ (n := n) d F 0 p m →+
          (OMA.S_mo_390372.filtClamp (n := n) F p m ⧸
            (OMA.S_mo_390372.filtClamp (n := n) F (p - 1) m).addSubgroupOf
              (OMA.S_mo_390372.filtClamp (n := n) F p m)) :=
        (QuotientAddGroup.mk' _).comp subEq
      have hsurj : Function.Surjective φ := fun q => by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact ⟨⟨y.1, (SetLike.ext_iff.mp hZ y.1).mpr y.2⟩, rfl⟩
      have hker : φ.ker = (OMA.S_mo_390372.ssD (n := n) d F 0 p m).addSubgroupOf
          (OMA.S_mo_390372.ssZ (n := n) d F 0 p m) := by
        ext x
        rw [AddMonoidHom.mem_ker]
        change QuotientAddGroup.mk (s := (OMA.S_mo_390372.filtClamp (n := n) F (p - 1) m).addSubgroupOf _)
          ⟨x.1, _⟩ = 0 ↔ x.1 ∈ OMA.S_mo_390372.ssD (n := n) d F 0 p m
        rw [QuotientAddGroup.eq_zero_iff]
        change x.1 ∈ OMA.S_mo_390372.filtClamp (n := n) F (p - 1) m ↔ _
        rw [hD]
      exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩
    · refine ⟨fun r p m => OMA.P_mo_390372.ssDr d hdd F hdF r p m,
        fun r p m x => ?_,
        fun r p m => OMA.P_mo_390372.ss_page_transition d hdd F hmono hdF r p m⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      change QuotientAddGroup.mk (s := (OMA.S_mo_390372.ssD (n := n) d F r ((p - r) - r) (m + 1 + 1)).addSubgroupOf _)
        ⟨d (m + 1) (d m y.1), _⟩ = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      simp only [hdd, zero_mem]
    · intro r hr p m hp1 hpn
      have hZ_eq : OMA.S_mo_390372.ssZ (n := n) d F r p m =
          OMA.S_mo_390372.filtClamp (n := n) F p m ⊓ (d m).ker := by
        ext x
        change (x ∈ OMA.S_mo_390372.filtClamp (n := n) F p m ∧
          d m x ∈ OMA.S_mo_390372.filtClamp (n := n) F (p - r) (m + 1)) ↔
          (x ∈ OMA.S_mo_390372.filtClamp (n := n) F p m ∧ d m x = 0)
        simp [OMA.S_mo_390372.filtClamp, show p - (r : ℤ) ≤ 0 by omega]
      have hD_eq : OMA.S_mo_390372.ssD (n := n) d F r p m =
          (OMA.S_mo_390372.filtClamp (n := n) F (p - 1) m ⊓ (d m).ker) ⊔
          (OMA.S_mo_390372.filtClamp (n := n) F p m ⊓ (OMA.S_mo_390372.dPrev d m).range) := by
        unfold OMA.S_mo_390372.ssD OMA.S_mo_390372.ssB
        have hr0 : r ≠ 0 := by omega
        rw [if_neg hr0, if_neg hr0]
        congr 1
        · ext x
          change (x ∈ OMA.S_mo_390372.filtClamp (n := n) F (p - 1) m ∧
            d m x ∈ OMA.S_mo_390372.filtClamp (n := n) F ((p - 1) - ((r - 1 : ℕ) : ℤ)) (m + 1)) ↔
            (x ∈ OMA.S_mo_390372.filtClamp (n := n) F (p - 1) m ∧ d m x = 0)
          simp [OMA.S_mo_390372.filtClamp, show (p - 1) - ((r - 1 : ℕ) : ℤ) ≤ 0 by omega]
        · congr 1
          have htop : OMA.S_mo_390372.filtClamp (n := n) F (p + r - 1) (m - 1) = ⊤ := by
            unfold OMA.S_mo_390372.filtClamp
            rw [if_neg (by omega), if_pos (by omega)]
          rw [htop, ← AddMonoidHom.range_eq_map]
      let φ : OMA.S_mo_390372.ssZ (n := n) d F r p m →+
          ((OMA.S_mo_390372.filtClamp (n := n) F p m).addSubgroupOf (d m).ker ⧸
            (((OMA.S_mo_390372.filtClamp (n := n) F (p - 1) m).addSubgroupOf (d m).ker ⊔
              (OMA.S_mo_390372.dPrev d m).range.addSubgroupOf (d m).ker).addSubgroupOf
              ((OMA.S_mo_390372.filtClamp (n := n) F p m).addSubgroupOf (d m).ker))) :=
        (QuotientAddGroup.mk' _).comp
          (AddMonoidHom.mk' (fun x =>
            have hx : x.1 ∈ OMA.S_mo_390372.filtClamp (n := n) F p m ⊓ (d m).ker :=
              (SetLike.ext_iff.mp hZ_eq x.1).mp x.2
            ⟨⟨x.1, hx.2⟩, hx.1⟩) (fun _ _ => rfl))
      have hsurj : Function.Surjective φ := fun q => by
        obtain ⟨⟨⟨x, hxker⟩, hxF⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact ⟨⟨x, (SetLike.ext_iff.mp hZ_eq x).mpr ⟨hxF, hxker⟩⟩, rfl⟩
      have hker : φ.ker = (OMA.S_mo_390372.ssD (n := n) d F r p m).addSubgroupOf
          (OMA.S_mo_390372.ssZ (n := n) d F r p m) := by
        ext x
        rw [AddMonoidHom.mem_ker]
        have hx : x.1 ∈ OMA.S_mo_390372.filtClamp (n := n) F p m ⊓ (d m).ker :=
          (SetLike.ext_iff.mp hZ_eq x.1).mp x.2
        change QuotientAddGroup.mk (s := (((OMA.S_mo_390372.filtClamp (n := n) F (p - 1) m).addSubgroupOf (d m).ker ⊔
          (OMA.S_mo_390372.dPrev d m).range.addSubgroupOf (d m).ker).addSubgroupOf _))
          ⟨⟨x.1, hx.2⟩, hx.1⟩ = 0 ↔ x.1 ∈ OMA.S_mo_390372.ssD (n := n) d F r p m
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, hD_eq]
        rw [AddSubgroup.mem_sup, AddSubgroup.mem_sup]
        constructor
        · rintro ⟨⟨a, ha⟩, haF, ⟨b, hb⟩, hbR, hab⟩
          have hsum : a + b = x.1 := congrArg Subtype.val hab
          refine ⟨a, ⟨haF, ha⟩, b, ⟨?_, hbR⟩, hsum⟩
          have hb' : b = x.1 - a := by rw [← hsum]; abel
          rw [hb']
          exact (OMA.S_mo_390372.filtClamp (n := n) F p m).sub_mem hx.1
            (OMA.P_mo_390372.filtClamp_mono hmono m (by omega) haF)
        · rintro ⟨a, ⟨haF, haK⟩, b, ⟨hbF, hbR⟩, hsum⟩
          have hbK : b ∈ (d m).ker := by
            obtain ⟨y, rfl⟩ := hbR; exact OMA.P_mo_390372.d_dPrev hdd m y
          exact ⟨⟨a, haK⟩, haF, ⟨b, hbK⟩, hbR, Subtype.ext hsum⟩
      exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩
