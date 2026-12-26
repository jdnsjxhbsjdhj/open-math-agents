import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3

namespace OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3_H2_R1

open Filter Finset

/-- Sliding a fixed positive length window strictly increases its prime sum. -/
def H1 : Prop :=
  let total (b : ℕ) := ∑ i ∈ range b, Nat.nth Nat.Prime (i+1)
  let weight (p : ℕ × ℕ) := total p.2 - total p.1
  let blocks (x : ℕ) := ((range x) ×ˢ (range x)).filter fun p => p.1 < p.2 ∧ weight p < x
  let code (p : ℕ × ℕ) := (weight p, p.2 - p.1)
  ∀ x : ℕ, Set.InjOn code (blocks x : Set (ℕ × ℕ))

/-- A uniform correlation estimate for two dyadic length bands.
Only distinct lengths count, even when the bands coincide. -/
def H2 : Prop :=
  let total (b : ℕ) := ∑ i ∈ range b, Nat.nth Nat.Prime (i+1)
  let weight (p : ℕ × ℕ) := total p.2 - total p.1
  let blocks (x : ℕ) := ((range x) ×ˢ (range x)).filter fun p => p.1 < p.2 ∧ weight p < x
  let code (p : ℕ × ℕ) := (weight p, p.2 - p.1)
  let spectrum (k : ℕ) := (blocks (2^k)).image code
  let bin (k : ℕ) (ij : ℕ × ℕ) := ((spectrum k) ×ˢ (spectrum k)).filter fun q =>
    q.1.1 = q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ (Nat.log 2 q.1.2, Nat.log 2 q.2.2) = ij
  ∃ C : ℕ, ∃ᶠ k : ℕ in atTop, ∀ ij ∈ (range k) ×ˢ (range k),
    (bin k ij).card ≤ C * 2^k / (k*k)

theorem main : H1 → H2 → OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3.H2 := by
  intro hinj h
  let total (b : ℕ) := ∑ i ∈ range b, Nat.nth Nat.Prime (i+1)
  let weight (p : ℕ × ℕ) := total p.2 - total p.1
  let blocks (x : ℕ) := ((range x) ×ˢ (range x)).filter fun p => p.1 < p.2 ∧ weight p < x
  let code (p : ℕ × ℕ) := (weight p, p.2 - p.1)
  let spectrum (k : ℕ) := (blocks (2^k)).image code
  let bin (k : ℕ) (ij : ℕ × ℕ) := ((spectrum k) ×ˢ (spectrum k)).filter fun q =>
    q.1.1 = q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ (Nat.log 2 q.1.2, Nat.log 2 q.2.2) = ij
  let sep (x : ℕ) := ((blocks x) ×ˢ (blocks x)).filter fun q =>
    q.1.2 < q.2.1 ∧ total q.1.1 + total q.2.2 = total q.1.2 + total q.2.1
  change ∀ x : ℕ, Set.InjOn code (blocks x : Set (ℕ × ℕ)) at hinj
  change ∃ C : ℕ, ∃ᶠ k : ℕ in atTop, ∀ ij ∈ (range k) ×ˢ (range k),
    (bin k ij).card ≤ C * 2^k / (k*k) at h
  obtain ⟨C,hC⟩ := h
  change ∃ C : ℕ, ∃ᶠ x : ℕ in atTop, (sep x).card ≤ C*x
  refine ⟨C, frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨k,hk,hbound⟩ := frequently_atTop.mp hC N
  refine ⟨2^k, hk.trans (Nat.lt_two_pow_self).le, ?_⟩
  let bands := (range k) ×ˢ (range k)
  have hu := card_biUnion_le_card_mul bands (bin k) _ hbound
  simp only [bands, card_product, card_range] at hu
  refine le_trans ?_ (hu.trans (Nat.mul_div_le _ _))
  have hlog (p : ℕ × ℕ) (hp : p ∈ blocks (2^k)) :
      Nat.log 2 (code p).2 ∈ range k := by
    obtain ⟨hm,hl,_⟩ := mem_filter.mp hp
    have hr := mem_range.mp (mem_product.mp hm).2
    exact mem_range.mpr (Nat.log_lt_of_lt_pow (Nat.sub_ne_zero_of_lt hl)
      ((Nat.sub_le _ _).trans_lt hr))
  apply card_le_card_of_injOn (Prod.map code code)
  · intro q hq
    obtain ⟨hm,hs,he⟩ := mem_filter.mp hq
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    have hw : (code q.1).1 = (code q.2).1 := by
      dsimp only [code, weight]
      omega
    have hd : (code q.1).2 ≠ (code q.2).2 := by
      intro hl
      have eq := hinj _ ha hb (Prod.ext hw hl)
      have lt := (mem_filter.mp ha).2.1
      rw [← eq] at hs
      omega
    apply mem_biUnion.mpr
    refine ⟨(Nat.log 2 (code q.1).2, Nat.log 2 (code q.2).2), mem_product.mpr ⟨hlog _ ha,hlog _ hb⟩, mem_filter.mpr ?_⟩
    exact ⟨mem_product.mpr ⟨mem_image_of_mem code ha,mem_image_of_mem code hb⟩,hw,hd,rfl⟩
  · intro q hq r hr he
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hq).1
    obtain ⟨hc,hd⟩ := mem_product.mp (mem_filter.mp hr).1
    exact Prod.ext (hinj _ ha hc (congrArg Prod.fst he)) (hinj _ hb hd (congrArg Prod.snd he))

end OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3_H2_R1
