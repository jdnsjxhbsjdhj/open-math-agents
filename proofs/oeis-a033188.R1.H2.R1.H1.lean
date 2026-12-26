import OMAReductions.R_oeis_a033188_R1_H2_R1

/-! Each row is a list of sieving primes. The kernel checks its covering
property for every positive multiplier smaller than the progression length. -/

namespace PrimorialGapCertificate

private def row (p : ℕ) : List ℕ := match p with
  | 101 => [103, 107]
  | 103 => [107, 109]
  | 107 => [109, 113]
  | 109 => [113, 127]
  | 113 => [127, 131, 137]
  | 127 => [131, 137]
  | 131 => [137, 139]
  | 137 => [139, 149]
  | 139 => [149, 151]
  | 149 => [151, 157]
  | 151 => [157, 163]
  | 157 => [163, 167]
  | 163 => [167, 173]
  | 167 => [173, 179]
  | 173 => [179, 181]
  | 179 => [181, 191]
  | 181 => [191, 193]
  | 191 => [193, 197]
  | 193 => [197, 199]
  | 197 => [199, 211]
  | 199 => [211, 223, 227]
  | _ => []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked : ∀ p : Fin 200, 97 < p.val → p.val.Prime →
    ∀ j : Fin p.val, 0 < j.val → ∃ q ∈ row p.val,
      q.Prime ∧ p.val < q ∧ q < p.val + primorial (p.val-1) ∧
      ∀ t : Fin (q-p.val), ((t.val+1) * ((primorial (p.val-1) % q) * j.val)) % q ≠ p.val % q := by
  decide +kernel

theorem bounded : OMA.R_oeis_a033188_R1_H2_R1.H1 := by
  intro p hp97 hp j hj
  obtain ⟨q,_,hq,hlo,hhi,hmiss⟩ := checked p hp97 hp j hj
  refine ⟨q,hq,hlo,hhi,?_⟩
  intro s hs hb equal
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := hmiss ⟨t,by omega⟩
  apply h
  change ((t+1) * (primorial (p.val-1) * j.val)) % q = p.val % q at equal
  simpa only [Nat.mul_mod, Nat.mod_mod] using equal

end PrimorialGapCertificate

theorem OMA.solution : OMA.R_oeis_a033188_R1_H2_R1.H1 :=
  PrimorialGapCertificate.bounded
