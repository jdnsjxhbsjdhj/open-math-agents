import OMAStatements.S_mo_421580
import Mathlib

namespace OMA.P_mo_421580

open OMA.S_mo_421580

end OMA.P_mo_421580

open OMA.P_mo_421580 OMA.S_mo_421580 in
theorem OMA.solution : type_of% @OMA.S_mo_421580.main := by
  intro L _ B v v₁ v₂ w δ C n g hsym hadd h0 hsmul
  have h0l : ∀ x : L, B 0 x = 0 := fun x => by rw [hsym, h0]
  have haddr : ∀ x y z : L, B x (y + z) = B x y + B x z := fun x y z => by
    rw [hsym, hadd, hsym y x, hsym z x]
  have hsmulr : ∀ (k : ℤ) (x y : L), B x (k • y) = k * B x y := fun k x y => by
    rw [hsym, hsmul, hsym y x]
  have hpair_sym : ∀ a b : MukaiVec L, mukaiPair B a b = mukaiPair B b a := fun a b => by
    unfold mukaiPair; rw [hsym]; ring
  have hpair_add : ∀ a b c : MukaiVec L,
      mukaiPair B (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) c =
        mukaiPair B a c + mukaiPair B b c := fun a b c => by
    unfold mukaiPair; rw [hadd]; ring
  have hpair_smul : ∀ (k : ℤ) (a b : MukaiVec L),
      mukaiPair B (k * a.1, k • a.2.1, k * a.2.2) b = k * mukaiPair B a b := fun k a b => by
    unfold mukaiPair; rw [hsmul]; ring
  refine ⟨hpair_sym v w, hpair_add v₁ v₂ w, ?_, by omega, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro heven
    rcases heven v.2.1 with ⟨m, hm⟩
    refine ⟨⟨m - v.1 * v.2.2, ?_⟩, ⟨m - v.1 * v.2.2 + 1, ?_⟩⟩ <;>
      (unfold mukaiPair; linarith)
  · unfold mukaiPair; rw [h0]; constructor <;> ring
  · unfold mukaiPair; rw [h0]; constructor <;> ring
  · intro hC; unfold mukaiPair; rw [hC]; ring
  · intro hδ
    have hk_flip : mukaiPair B (sphericalRefl B δ v) δ = -mukaiPair B v δ := by
      unfold sphericalRefl
      have := hpair_add v (mukaiPair B v δ * δ.1, mukaiPair B v δ • δ.2.1, mukaiPair B v δ * δ.2.2) δ
      change mukaiPair B (v.1 + mukaiPair B v δ * δ.1, v.2.1 + mukaiPair B v δ • δ.2.1,
        v.2.2 + mukaiPair B v δ * δ.2.2) δ = _
      rw [this, hpair_smul, hδ]; ring
    constructor
    · unfold sphericalRefl
      dsimp only
      have hk_eq : mukaiPair B (v.1 + mukaiPair B v δ * δ.1, v.2.1 + mukaiPair B v δ • δ.2.1,
          v.2.2 + mukaiPair B v δ * δ.2.2) δ = -mukaiPair B v δ := hk_flip
      rw [hk_eq]
      refine Prod.ext (by dsimp only; ring) (Prod.ext ?_ (by dsimp only; ring))
      dsimp only
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    · unfold sphericalRefl
      dsimp only
      set kv := mukaiPair B v δ
      set kw := mukaiPair B w δ
      have h1 := hpair_add v (kv * δ.1, kv • δ.2.1, kv * δ.2.2)
        (w.1 + kw * δ.1, w.2.1 + kw • δ.2.1, w.2.2 + kw * δ.2.2)
      rw [h1, hpair_smul]
      rw [hpair_sym v (w.1 + kw * δ.1, w.2.1 + kw • δ.2.1, w.2.2 + kw * δ.2.2),
        hpair_add w (kw * δ.1, kw • δ.2.1, kw * δ.2.2) v, hpair_smul, hpair_sym w v, hpair_sym δ v]
      rw [hpair_sym δ (w.1 + kw * δ.1, w.2.1 + kw • δ.2.1, w.2.2 + kw * δ.2.2),
        hpair_add w (kw * δ.1, kw • δ.2.1, kw * δ.2.2) δ, hpair_smul, hδ]
      change mukaiPair B v w + kw * kv + kv * (kw + kw * -2) = mukaiPair B v w
      ring
