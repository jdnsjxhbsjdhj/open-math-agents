import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1

-- Reduction Erdos813.erdos_813.variants.erdos_hajnal.R1.H1.R1.H2.R1 of step Erdos813.erdos_813.variants.erdos_hajnal.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

/-!
# From the diamond-tip construction to square orders

Abhigita Kalaiyarasan and her team give a construction at orders q^10
with a power saving in the independence number.
https://erdosproblemaday.com/submission/228abt

H1 asks only for the weaker integer estimate. T records pairs of tips of
two triangles sharing a base. It can overestimate the set of such pairs.
H2 is the finite obstruction lemma, for arbitrary labels even when some
coincide. In particular the two hypotheses rule out both obstructions in the target
of @mfmiami's reduction. No external construction is imported here.
-/

namespace OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ (G : SimpleGraph (Fin (q ^ 10)))
      (T : Fin (q ^ 10) → Fin (q ^ 10) → Prop),
    (∀ i, T i i) ∧
    (∀ a b x y, G.Adj a b → G.Adj a x → G.Adj b x →
      G.Adj a y → G.Adj b y → T x y) ∧
    (∀ x y z, G.Adj y z → T y x → T z x → False) ∧
    G.indepNum ≤ q ^ 5

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (T : Fin n → Fin n → Prop),
    (∀ a b x y, G.Adj a b → G.Adj a x → G.Adj b x →
      G.Adj a y → G.Adj b y → T x y) →
    (∀ x y z, G.Adj y z → T y x → T z x → False) →
    ∀ a b c d x y z, G.Adj a b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y →
      G.Adj c d → G.Adj c x → G.Adj d x → G.Adj c z → G.Adj d z → G.Adj y z → False

lemma fifth_cover (m : ℕ) (hm : 1 ≤ m) :
    ∃ q : ℕ, m ≤ q ^ 5 ∧ q ^ 5 ≤ 32 * m := by
  have hex : ∃ q : ℕ, m ≤ q ^ 5 := ⟨m, Nat.le_self_pow (by decide) m⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  generalize h : Nat.find hex = q
  cases q with
  | zero => simp
  | succ k =>
    by_cases hk : k = 0
    · subst k
      simp only [zero_add, one_pow]
      omega
    have hlo := Nat.find_min hex (show k < Nat.find hex by omega)
    calc
      (k + 1) ^ 5 ≤ (2 * k) ^ 5 := Nat.pow_le_pow_left (by omega) _
      _ = 32 * k ^ 5 := by rw [mul_pow]; rfl
      _ ≤ 32 * m := Nat.mul_le_mul_left _ (by omega)

lemma square_embedding (q m : ℕ) (hm : m ≤ q ^ 5) :
    Nonempty (Fin (m ^ 2) ↪ Fin (q ^ 10)) := by
  have h := Nat.pow_le_pow_left hm 2
  rw [← pow_mul] at h
  exact ⟨Fin.castLEEmb h⟩

theorem main : H1 → H2 → OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1.H2 := by
  rintro ⟨q₀, hq₀⟩ hspindle
  refine ⟨32, q₀ ^ 5 + 1, by decide, ?_⟩
  intro m hm
  obtain ⟨q, hmq, hqm⟩ := fifth_cover m (by omega)
  have hgt : q₀ < q := by
    by_contra! h
    have := Nat.pow_le_pow_left h 5
    omega
  obtain ⟨G,T,hrefl,htip,havoid,hs⟩ := hq₀ q hgt.le
  obtain ⟨ι⟩ := square_embedding q m hmq
  refine ⟨G.comap ι, ?_, ?_, ?_⟩
  · intro s hc
    let f := s.orderEmbOfFin hc.card_eq
    have e : ∀ i j : Fin 4, i ≠ j → G.Adj (ι (f i)) (ι (f j)) :=
      fun i j hij => hc.isClique (s.orderEmbOfFin_mem hc.card_eq i)
        (s.orderEmbOfFin_mem hc.card_eq j) (f.injective.ne hij)
    exact havoid _ _ _ (e 2 3 (by decide))
      (htip _ _ _ _ (e 0 1 (by decide)) (e 0 2 (by decide)) (e 1 2 (by decide))
        (e 0 3 (by decide)) (e 1 3 (by decide))) (hrefl _)
  · rintro f ⟨a,b,c,d,e,g,h,i,j,k,l⟩
    exact hspindle _ G T htip havoid _ _ _ _ _ _ _ c a.symm b.symm d e i g.symm h.symm j k l
  · intro s hs'
    have hh : Gᶜ.IsClique (s.map ι : Finset _) := by
      intro x hx y hy hxy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
      have he := hs'.isClique hu hv (fun h => hxy (congrArg ι h))
      exact (G.compl_adj _ _).mpr ⟨hxy, ((G.comap ι).compl_adj _ _ |>.mp he).2⟩
    have hcard := hh.card_le_cliqueNum
    rw [Finset.card_map, hs'.card_eq, SimpleGraph.cliqueNum_compl] at hcard
    omega

end OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1_H2_R1
