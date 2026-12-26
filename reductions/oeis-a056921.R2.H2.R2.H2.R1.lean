import OMAReductions.R_oeis_a056921_R2_H2_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a056921_R2_H2_R2_H2_R1

open Matrix OMA.S_oeis_a056921

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 4 = 3 →
    (((List.range' 1 ((p - 1) / 2)).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod *
     ((List.range' 1 p).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod) 0 1 ≠ 0

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 4 = 3 →
    (((List.range' 1 ((p - 1) / 2)).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod *
     ((List.range' 1 p).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod) 0 1 ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a056921_R2_H2_R2.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a056921_R2_H2_R2_H2_R1
