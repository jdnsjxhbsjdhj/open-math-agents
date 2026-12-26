import OMAReductions.R_oeis_a230121_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230121.R1.H2.R1.H2.R1 at n = 330 (cases in [181, 330]). -/

namespace OMA.R_oeis_a230121_R1_H2_R1_H2_R1_H2_R1

private theorem exists_181 (hm : 181 % 10 = 7) (h2 : 181 % 11 ≠ 2) (h9 : 181 % 11 ≠ 9) (h10 : 181 % 11 ≠ 10) (h13 : 181 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 181))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 181 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_182 (hm : 182 % 10 = 7) (h2 : 182 % 11 ≠ 2) (h9 : 182 % 11 ≠ 9) (h10 : 182 % 11 ≠ 10) (h13 : 182 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 182))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 182 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_183 (hm : 183 % 10 = 7) (h2 : 183 % 11 ≠ 2) (h9 : 183 % 11 ≠ 9) (h10 : 183 % 11 ≠ 10) (h13 : 183 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 183))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 183 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_184 (hm : 184 % 10 = 7) (h2 : 184 % 11 ≠ 2) (h9 : 184 % 11 ≠ 9) (h10 : 184 % 11 ≠ 10) (h13 : 184 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 184))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 184 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_185 (hm : 185 % 10 = 7) (h2 : 185 % 11 ≠ 2) (h9 : 185 % 11 ≠ 9) (h10 : 185 % 11 ≠ 10) (h13 : 185 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 185))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 185 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_186 (hm : 186 % 10 = 7) (h2 : 186 % 11 ≠ 2) (h9 : 186 % 11 ≠ 9) (h10 : 186 % 11 ≠ 10) (h13 : 186 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 186))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 186 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_187 (hm : 187 % 10 = 7) (h2 : 187 % 11 ≠ 2) (h9 : 187 % 11 ≠ 9) (h10 : 187 % 11 ≠ 10) (h13 : 187 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 187))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 187 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨12, 70, 105, 127, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_188 (hm : 188 % 10 = 7) (h2 : 188 % 11 ≠ 2) (h9 : 188 % 11 ≠ 9) (h10 : 188 % 11 ≠ 10) (h13 : 188 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 188))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 188 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_189 (hm : 189 % 10 = 7) (h2 : 189 % 11 ≠ 2) (h9 : 189 % 11 ≠ 9) (h10 : 189 % 11 ≠ 10) (h13 : 189 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 189))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 189 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_190 (hm : 190 % 10 = 7) (h2 : 190 % 11 ≠ 2) (h9 : 190 % 11 ≠ 9) (h10 : 190 % 11 ≠ 10) (h13 : 190 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 190))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 190 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_191 (hm : 191 % 10 = 7) (h2 : 191 % 11 ≠ 2) (h9 : 191 % 11 ≠ 9) (h10 : 191 % 11 ≠ 10) (h13 : 191 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 191))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 191 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_192 (hm : 192 % 10 = 7) (h2 : 192 % 11 ≠ 2) (h9 : 192 % 11 ≠ 9) (h10 : 192 % 11 ≠ 10) (h13 : 192 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 192))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 192 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_193 (hm : 193 % 10 = 7) (h2 : 193 % 11 ≠ 2) (h9 : 193 % 11 ≠ 9) (h10 : 193 % 11 ≠ 10) (h13 : 193 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 193))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 193 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_194 (hm : 194 % 10 = 7) (h2 : 194 % 11 ≠ 2) (h9 : 194 % 11 ≠ 9) (h10 : 194 % 11 ≠ 10) (h13 : 194 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 194))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 194 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_195 (hm : 195 % 10 = 7) (h2 : 195 % 11 ≠ 2) (h9 : 195 % 11 ≠ 9) (h10 : 195 % 11 ≠ 10) (h13 : 195 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 195))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 195 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_196 (hm : 196 % 10 = 7) (h2 : 196 % 11 ≠ 2) (h9 : 196 % 11 ≠ 9) (h10 : 196 % 11 ≠ 10) (h13 : 196 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 196))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 196 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_197 (hm : 197 % 10 = 7) (h2 : 197 % 11 ≠ 2) (h9 : 197 % 11 ≠ 9) (h10 : 197 % 11 ≠ 10) (h13 : 197 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 197))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 197 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h10
private theorem exists_198 (hm : 198 % 10 = 7) (h2 : 198 % 11 ≠ 2) (h9 : 198 % 11 ≠ 9) (h10 : 198 % 11 ≠ 10) (h13 : 198 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 198))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 198 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_199 (hm : 199 % 10 = 7) (h2 : 199 % 11 ≠ 2) (h9 : 199 % 11 ≠ 9) (h10 : 199 % 11 ≠ 10) (h13 : 199 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 199))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 199 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_200 (hm : 200 % 10 = 7) (h2 : 200 % 11 ≠ 2) (h9 : 200 % 11 ≠ 9) (h10 : 200 % 11 ≠ 10) (h13 : 200 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 200))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 200 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_201 (hm : 201 % 10 = 7) (h2 : 201 % 11 ≠ 2) (h9 : 201 % 11 ≠ 9) (h10 : 201 % 11 ≠ 10) (h13 : 201 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 201))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 201 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_202 (hm : 202 % 10 = 7) (h2 : 202 % 11 ≠ 2) (h9 : 202 % 11 ≠ 9) (h10 : 202 % 11 ≠ 10) (h13 : 202 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 202))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 202 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_203 (hm : 203 % 10 = 7) (h2 : 203 % 11 ≠ 2) (h9 : 203 % 11 ≠ 9) (h10 : 203 % 11 ≠ 10) (h13 : 203 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 203))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 203 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_204 (hm : 204 % 10 = 7) (h2 : 204 % 11 ≠ 2) (h9 : 204 % 11 ≠ 9) (h10 : 204 % 11 ≠ 10) (h13 : 204 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 204))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 204 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_205 (hm : 205 % 10 = 7) (h2 : 205 % 11 ≠ 2) (h9 : 205 % 11 ≠ 9) (h10 : 205 % 11 ≠ 10) (h13 : 205 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 205))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 205 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_206 (hm : 206 % 10 = 7) (h2 : 206 % 11 ≠ 2) (h9 : 206 % 11 ≠ 9) (h10 : 206 % 11 ≠ 10) (h13 : 206 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 206))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 206 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_207 (hm : 207 % 10 = 7) (h2 : 207 % 11 ≠ 2) (h9 : 207 % 11 ≠ 9) (h10 : 207 % 11 ≠ 10) (h13 : 207 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 207))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 207 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h9
private theorem exists_208 (hm : 208 % 10 = 7) (h2 : 208 % 11 ≠ 2) (h9 : 208 % 11 ≠ 9) (h10 : 208 % 11 ≠ 10) (h13 : 208 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 208))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 208 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_209 (hm : 209 % 10 = 7) (h2 : 209 % 11 ≠ 2) (h9 : 209 % 11 ≠ 9) (h10 : 209 % 11 ≠ 10) (h13 : 209 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 209))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 209 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_210 (hm : 210 % 10 = 7) (h2 : 210 % 11 ≠ 2) (h9 : 210 % 11 ≠ 9) (h10 : 210 % 11 ≠ 10) (h13 : 210 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 210))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 210 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_211 (hm : 211 % 10 = 7) (h2 : 211 % 11 ≠ 2) (h9 : 211 % 11 ≠ 9) (h10 : 211 % 11 ≠ 10) (h13 : 211 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 211))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 211 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_212 (hm : 212 % 10 = 7) (h2 : 212 % 11 ≠ 2) (h9 : 212 % 11 ≠ 9) (h10 : 212 % 11 ≠ 10) (h13 : 212 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 212))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 212 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_213 (hm : 213 % 10 = 7) (h2 : 213 % 11 ≠ 2) (h9 : 213 % 11 ≠ 9) (h10 : 213 % 11 ≠ 10) (h13 : 213 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 213))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 213 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_214 (hm : 214 % 10 = 7) (h2 : 214 % 11 ≠ 2) (h9 : 214 % 11 ≠ 9) (h10 : 214 % 11 ≠ 10) (h13 : 214 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 214))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 214 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_215 (hm : 215 % 10 = 7) (h2 : 215 % 11 ≠ 2) (h9 : 215 % 11 ≠ 9) (h10 : 215 % 11 ≠ 10) (h13 : 215 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 215))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 215 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_216 (hm : 216 % 10 = 7) (h2 : 216 % 11 ≠ 2) (h9 : 216 % 11 ≠ 9) (h10 : 216 % 11 ≠ 10) (h13 : 216 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 216))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 216 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_217 (hm : 217 % 10 = 7) (h2 : 217 % 11 ≠ 2) (h9 : 217 % 11 ≠ 9) (h10 : 217 % 11 ≠ 10) (h13 : 217 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 217))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 217 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (3 ^ 2 + 5 * 3 + 7) ∣ 217 by norm_num) (hd 3 (by norm_num))
private theorem exists_218 (hm : 218 % 10 = 7) (h2 : 218 % 11 ≠ 2) (h9 : 218 % 11 ≠ 9) (h10 : 218 % 11 ≠ 10) (h13 : 218 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 218))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 218 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_219 (hm : 219 % 10 = 7) (h2 : 219 % 11 ≠ 2) (h9 : 219 % 11 ≠ 9) (h10 : 219 % 11 ≠ 10) (h13 : 219 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 219))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 219 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_220 (hm : 220 % 10 = 7) (h2 : 220 % 11 ≠ 2) (h9 : 220 % 11 ≠ 9) (h10 : 220 % 11 ≠ 10) (h13 : 220 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 220))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 220 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_221 (hm : 221 % 10 = 7) (h2 : 221 % 11 ≠ 2) (h9 : 221 % 11 ≠ 9) (h10 : 221 % 11 ≠ 10) (h13 : 221 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 221))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 221 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_222 (hm : 222 % 10 = 7) (h2 : 222 % 11 ≠ 2) (h9 : 222 % 11 ≠ 9) (h10 : 222 % 11 ≠ 10) (h13 : 222 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 222))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 222 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_223 (hm : 223 % 10 = 7) (h2 : 223 % 11 ≠ 2) (h9 : 223 % 11 ≠ 9) (h10 : 223 % 11 ≠ 10) (h13 : 223 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 223))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 223 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_224 (hm : 224 % 10 = 7) (h2 : 224 % 11 ≠ 2) (h9 : 224 % 11 ≠ 9) (h10 : 224 % 11 ≠ 10) (h13 : 224 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 224))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 224 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_225 (hm : 225 % 10 = 7) (h2 : 225 % 11 ≠ 2) (h9 : 225 % 11 ≠ 9) (h10 : 225 % 11 ≠ 10) (h13 : 225 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 225))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 225 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_226 (hm : 226 % 10 = 7) (h2 : 226 % 11 ≠ 2) (h9 : 226 % 11 ≠ 9) (h10 : 226 % 11 ≠ 10) (h13 : 226 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 226))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 226 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_227 (hm : 227 % 10 = 7) (h2 : 227 % 11 ≠ 2) (h9 : 227 % 11 ≠ 9) (h10 : 227 % 11 ≠ 10) (h13 : 227 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 227))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 227 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 83, 140, 163, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_228 (hm : 228 % 10 = 7) (h2 : 228 % 11 ≠ 2) (h9 : 228 % 11 ≠ 9) (h10 : 228 % 11 ≠ 10) (h13 : 228 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 228))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 228 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_229 (hm : 229 % 10 = 7) (h2 : 229 % 11 ≠ 2) (h9 : 229 % 11 ≠ 9) (h10 : 229 % 11 ≠ 10) (h13 : 229 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 229))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 229 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_230 (hm : 230 % 10 = 7) (h2 : 230 % 11 ≠ 2) (h9 : 230 % 11 ≠ 9) (h10 : 230 % 11 ≠ 10) (h13 : 230 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 230))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 230 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_231 (hm : 231 % 10 = 7) (h2 : 231 % 11 ≠ 2) (h9 : 231 % 11 ≠ 9) (h10 : 231 % 11 ≠ 10) (h13 : 231 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 231))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 231 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_232 (hm : 232 % 10 = 7) (h2 : 232 % 11 ≠ 2) (h9 : 232 % 11 ≠ 9) (h10 : 232 % 11 ≠ 10) (h13 : 232 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 232))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 232 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_233 (hm : 233 % 10 = 7) (h2 : 233 % 11 ≠ 2) (h9 : 233 % 11 ≠ 9) (h10 : 233 % 11 ≠ 10) (h13 : 233 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 233))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 233 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_234 (hm : 234 % 10 = 7) (h2 : 234 % 11 ≠ 2) (h9 : 234 % 11 ≠ 9) (h10 : 234 % 11 ≠ 10) (h13 : 234 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 234))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 234 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_235 (hm : 235 % 10 = 7) (h2 : 235 % 11 ≠ 2) (h9 : 235 % 11 ≠ 9) (h10 : 235 % 11 ≠ 10) (h13 : 235 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 235))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 235 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_236 (hm : 236 % 10 = 7) (h2 : 236 % 11 ≠ 2) (h9 : 236 % 11 ≠ 9) (h10 : 236 % 11 ≠ 10) (h13 : 236 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 236))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 236 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_237 (hm : 237 % 10 = 7) (h2 : 237 % 11 ≠ 2) (h9 : 237 % 11 ≠ 9) (h10 : 237 % 11 ≠ 10) (h13 : 237 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 237))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 237 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 75, 159, 176, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_238 (hm : 238 % 10 = 7) (h2 : 238 % 11 ≠ 2) (h9 : 238 % 11 ≠ 9) (h10 : 238 % 11 ≠ 10) (h13 : 238 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 238))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 238 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_239 (hm : 239 % 10 = 7) (h2 : 239 % 11 ≠ 2) (h9 : 239 % 11 ≠ 9) (h10 : 239 % 11 ≠ 10) (h13 : 239 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 239))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 239 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_240 (hm : 240 % 10 = 7) (h2 : 240 % 11 ≠ 2) (h9 : 240 % 11 ≠ 9) (h10 : 240 % 11 ≠ 10) (h13 : 240 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 240))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 240 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_241 (hm : 241 % 10 = 7) (h2 : 241 % 11 ≠ 2) (h9 : 241 % 11 ≠ 9) (h10 : 241 % 11 ≠ 10) (h13 : 241 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 241))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 241 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_242 (hm : 242 % 10 = 7) (h2 : 242 % 11 ≠ 2) (h9 : 242 % 11 ≠ 9) (h10 : 242 % 11 ≠ 10) (h13 : 242 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 242))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 242 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_243 (hm : 243 % 10 = 7) (h2 : 243 % 11 ≠ 2) (h9 : 243 % 11 ≠ 9) (h10 : 243 % 11 ≠ 10) (h13 : 243 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 243))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 243 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_244 (hm : 244 % 10 = 7) (h2 : 244 % 11 ≠ 2) (h9 : 244 % 11 ≠ 9) (h10 : 244 % 11 ≠ 10) (h13 : 244 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 244))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 244 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_245 (hm : 245 % 10 = 7) (h2 : 245 % 11 ≠ 2) (h9 : 245 % 11 ≠ 9) (h10 : 245 % 11 ≠ 10) (h13 : 245 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 245))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 245 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_246 (hm : 246 % 10 = 7) (h2 : 246 % 11 ≠ 2) (h9 : 246 % 11 ≠ 9) (h10 : 246 % 11 ≠ 10) (h13 : 246 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 246))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 246 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_247 (hm : 247 % 10 = 7) (h2 : 247 % 11 ≠ 2) (h9 : 247 % 11 ≠ 9) (h10 : 247 % 11 ≠ 10) (h13 : 247 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 247))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 247 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (1 ^ 2 + 5 * 1 + 7) ∣ 247 by norm_num) (hd 1 (by norm_num))
private theorem exists_248 (hm : 248 % 10 = 7) (h2 : 248 % 11 ≠ 2) (h9 : 248 % 11 ≠ 9) (h10 : 248 % 11 ≠ 10) (h13 : 248 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 248))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 248 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_249 (hm : 249 % 10 = 7) (h2 : 249 % 11 ≠ 2) (h9 : 249 % 11 ≠ 9) (h10 : 249 % 11 ≠ 10) (h13 : 249 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 249))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 249 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_250 (hm : 250 % 10 = 7) (h2 : 250 % 11 ≠ 2) (h9 : 250 % 11 ≠ 9) (h10 : 250 % 11 ≠ 10) (h13 : 250 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 250))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 250 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_251 (hm : 251 % 10 = 7) (h2 : 251 % 11 ≠ 2) (h9 : 251 % 11 ≠ 9) (h10 : 251 % 11 ≠ 10) (h13 : 251 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 251))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 251 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_252 (hm : 252 % 10 = 7) (h2 : 252 % 11 ≠ 2) (h9 : 252 % 11 ≠ 9) (h10 : 252 % 11 ≠ 10) (h13 : 252 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 252))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 252 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_253 (hm : 253 % 10 = 7) (h2 : 253 % 11 ≠ 2) (h9 : 253 % 11 ≠ 9) (h10 : 253 % 11 ≠ 10) (h13 : 253 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 253))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 253 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_254 (hm : 254 % 10 = 7) (h2 : 254 % 11 ≠ 2) (h9 : 254 % 11 ≠ 9) (h10 : 254 % 11 ≠ 10) (h13 : 254 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 254))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 254 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_255 (hm : 255 % 10 = 7) (h2 : 255 % 11 ≠ 2) (h9 : 255 % 11 ≠ 9) (h10 : 255 % 11 ≠ 10) (h13 : 255 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 255))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 255 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_256 (hm : 256 % 10 = 7) (h2 : 256 % 11 ≠ 2) (h9 : 256 % 11 ≠ 9) (h10 : 256 % 11 ≠ 10) (h13 : 256 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 256))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 256 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_257 (hm : 257 % 10 = 7) (h2 : 257 % 11 ≠ 2) (h9 : 257 % 11 ≠ 9) (h10 : 257 % 11 ≠ 10) (h13 : 257 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 257))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 257 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨5, 45, 207, 212, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_258 (hm : 258 % 10 = 7) (h2 : 258 % 11 ≠ 2) (h9 : 258 % 11 ≠ 9) (h10 : 258 % 11 ≠ 10) (h13 : 258 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 258))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 258 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_259 (hm : 259 % 10 = 7) (h2 : 259 % 11 ≠ 2) (h9 : 259 % 11 ≠ 9) (h10 : 259 % 11 ≠ 10) (h13 : 259 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 259))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 259 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_260 (hm : 260 % 10 = 7) (h2 : 260 % 11 ≠ 2) (h9 : 260 % 11 ≠ 9) (h10 : 260 % 11 ≠ 10) (h13 : 260 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 260))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 260 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_261 (hm : 261 % 10 = 7) (h2 : 261 % 11 ≠ 2) (h9 : 261 % 11 ≠ 9) (h10 : 261 % 11 ≠ 10) (h13 : 261 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 261))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 261 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_262 (hm : 262 % 10 = 7) (h2 : 262 % 11 ≠ 2) (h9 : 262 % 11 ≠ 9) (h10 : 262 % 11 ≠ 10) (h13 : 262 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 262))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 262 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_263 (hm : 263 % 10 = 7) (h2 : 263 % 11 ≠ 2) (h9 : 263 % 11 ≠ 9) (h10 : 263 % 11 ≠ 10) (h13 : 263 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 263))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 263 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_264 (hm : 264 % 10 = 7) (h2 : 264 % 11 ≠ 2) (h9 : 264 % 11 ≠ 9) (h10 : 264 % 11 ≠ 10) (h13 : 264 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 264))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 264 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_265 (hm : 265 % 10 = 7) (h2 : 265 % 11 ≠ 2) (h9 : 265 % 11 ≠ 9) (h10 : 265 % 11 ≠ 10) (h13 : 265 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 265))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 265 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_266 (hm : 266 % 10 = 7) (h2 : 266 % 11 ≠ 2) (h9 : 266 % 11 ≠ 9) (h10 : 266 % 11 ≠ 10) (h13 : 266 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 266))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 266 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_267 (hm : 267 % 10 = 7) (h2 : 267 % 11 ≠ 2) (h9 : 267 % 11 ≠ 9) (h10 : 267 % 11 ≠ 10) (h13 : 267 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 267))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 267 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 30, 234, 236, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_268 (hm : 268 % 10 = 7) (h2 : 268 % 11 ≠ 2) (h9 : 268 % 11 ≠ 9) (h10 : 268 % 11 ≠ 10) (h13 : 268 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 268))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 268 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_269 (hm : 269 % 10 = 7) (h2 : 269 % 11 ≠ 2) (h9 : 269 % 11 ≠ 9) (h10 : 269 % 11 ≠ 10) (h13 : 269 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 269))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 269 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_270 (hm : 270 % 10 = 7) (h2 : 270 % 11 ≠ 2) (h9 : 270 % 11 ≠ 9) (h10 : 270 % 11 ≠ 10) (h13 : 270 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 270))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 270 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_271 (hm : 271 % 10 = 7) (h2 : 271 % 11 ≠ 2) (h9 : 271 % 11 ≠ 9) (h10 : 271 % 11 ≠ 10) (h13 : 271 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 271))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 271 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_272 (hm : 272 % 10 = 7) (h2 : 272 % 11 ≠ 2) (h9 : 272 % 11 ≠ 9) (h10 : 272 % 11 ≠ 10) (h13 : 272 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 272))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 272 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_273 (hm : 273 % 10 = 7) (h2 : 273 % 11 ≠ 2) (h9 : 273 % 11 ≠ 9) (h10 : 273 % 11 ≠ 10) (h13 : 273 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 273))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 273 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_274 (hm : 274 % 10 = 7) (h2 : 274 % 11 ≠ 2) (h9 : 274 % 11 ≠ 9) (h10 : 274 % 11 ≠ 10) (h13 : 274 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 274))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 274 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_275 (hm : 275 % 10 = 7) (h2 : 275 % 11 ≠ 2) (h9 : 275 % 11 ≠ 9) (h10 : 275 % 11 ≠ 10) (h13 : 275 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 275))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 275 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_276 (hm : 276 % 10 = 7) (h2 : 276 % 11 ≠ 2) (h9 : 276 % 11 ≠ 9) (h10 : 276 % 11 ≠ 10) (h13 : 276 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 276))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 276 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_277 (hm : 277 % 10 = 7) (h2 : 277 % 11 ≠ 2) (h9 : 277 % 11 ≠ 9) (h10 : 277 % 11 ≠ 10) (h13 : 277 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 277))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 277 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h2
private theorem exists_278 (hm : 278 % 10 = 7) (h2 : 278 % 11 ≠ 2) (h9 : 278 % 11 ≠ 9) (h10 : 278 % 11 ≠ 10) (h13 : 278 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 278))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 278 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_279 (hm : 279 % 10 = 7) (h2 : 279 % 11 ≠ 2) (h9 : 279 % 11 ≠ 9) (h10 : 279 % 11 ≠ 10) (h13 : 279 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 279))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 279 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_280 (hm : 280 % 10 = 7) (h2 : 280 % 11 ≠ 2) (h9 : 280 % 11 ≠ 9) (h10 : 280 % 11 ≠ 10) (h13 : 280 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 280))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 280 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_281 (hm : 281 % 10 = 7) (h2 : 281 % 11 ≠ 2) (h9 : 281 % 11 ≠ 9) (h10 : 281 % 11 ≠ 10) (h13 : 281 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 281))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 281 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_282 (hm : 282 % 10 = 7) (h2 : 282 % 11 ≠ 2) (h9 : 282 % 11 ≠ 9) (h10 : 282 % 11 ≠ 10) (h13 : 282 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 282))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 282 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_283 (hm : 283 % 10 = 7) (h2 : 283 % 11 ≠ 2) (h9 : 283 % 11 ≠ 9) (h10 : 283 % 11 ≠ 10) (h13 : 283 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 283))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 283 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_284 (hm : 284 % 10 = 7) (h2 : 284 % 11 ≠ 2) (h9 : 284 % 11 ≠ 9) (h10 : 284 % 11 ≠ 10) (h13 : 284 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 284))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 284 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_285 (hm : 285 % 10 = 7) (h2 : 285 % 11 ≠ 2) (h9 : 285 % 11 ≠ 9) (h10 : 285 % 11 ≠ 10) (h13 : 285 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 285))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 285 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_286 (hm : 286 % 10 = 7) (h2 : 286 % 11 ≠ 2) (h9 : 286 % 11 ≠ 9) (h10 : 286 % 11 ≠ 10) (h13 : 286 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 286))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 286 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_287 (hm : 287 % 10 = 7) (h2 : 287 % 11 ≠ 2) (h9 : 287 % 11 ≠ 9) (h10 : 287 % 11 ≠ 10) (h13 : 287 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 287))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 287 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨8, 30, 249, 251, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_288 (hm : 288 % 10 = 7) (h2 : 288 % 11 ≠ 2) (h9 : 288 % 11 ≠ 9) (h10 : 288 % 11 ≠ 10) (h13 : 288 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 288))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 288 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_289 (hm : 289 % 10 = 7) (h2 : 289 % 11 ≠ 2) (h9 : 289 % 11 ≠ 9) (h10 : 289 % 11 ≠ 10) (h13 : 289 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 289))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 289 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_290 (hm : 290 % 10 = 7) (h2 : 290 % 11 ≠ 2) (h9 : 290 % 11 ≠ 9) (h10 : 290 % 11 ≠ 10) (h13 : 290 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 290))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 290 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_291 (hm : 291 % 10 = 7) (h2 : 291 % 11 ≠ 2) (h9 : 291 % 11 ≠ 9) (h10 : 291 % 11 ≠ 10) (h13 : 291 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 291))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 291 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_292 (hm : 292 % 10 = 7) (h2 : 292 % 11 ≠ 2) (h9 : 292 % 11 ≠ 9) (h10 : 292 % 11 ≠ 10) (h13 : 292 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 292))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 292 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_293 (hm : 293 % 10 = 7) (h2 : 293 % 11 ≠ 2) (h9 : 293 % 11 ≠ 9) (h10 : 293 % 11 ≠ 10) (h13 : 293 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 293))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 293 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_294 (hm : 294 % 10 = 7) (h2 : 294 % 11 ≠ 2) (h9 : 294 % 11 ≠ 9) (h10 : 294 % 11 ≠ 10) (h13 : 294 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 294))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 294 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_295 (hm : 295 % 10 = 7) (h2 : 295 % 11 ≠ 2) (h9 : 295 % 11 ≠ 9) (h10 : 295 % 11 ≠ 10) (h13 : 295 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 295))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 295 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_296 (hm : 296 % 10 = 7) (h2 : 296 % 11 ≠ 2) (h9 : 296 % 11 ≠ 9) (h10 : 296 % 11 ≠ 10) (h13 : 296 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 296))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 296 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_297 (hm : 297 % 10 = 7) (h2 : 297 % 11 ≠ 2) (h9 : 297 % 11 ≠ 9) (h10 : 297 % 11 ≠ 10) (h13 : 297 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 297))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 297 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 108, 188, 217, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_298 (hm : 298 % 10 = 7) (h2 : 298 % 11 ≠ 2) (h9 : 298 % 11 ≠ 9) (h10 : 298 % 11 ≠ 10) (h13 : 298 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 298))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 298 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_299 (hm : 299 % 10 = 7) (h2 : 299 % 11 ≠ 2) (h9 : 299 % 11 ≠ 9) (h10 : 299 % 11 ≠ 10) (h13 : 299 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 299))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 299 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_300 (hm : 300 % 10 = 7) (h2 : 300 % 11 ≠ 2) (h9 : 300 % 11 ≠ 9) (h10 : 300 % 11 ≠ 10) (h13 : 300 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 300))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 300 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_301 (hm : 301 % 10 = 7) (h2 : 301 % 11 ≠ 2) (h9 : 301 % 11 ≠ 9) (h10 : 301 % 11 ≠ 10) (h13 : 301 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 301))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 301 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_302 (hm : 302 % 10 = 7) (h2 : 302 % 11 ≠ 2) (h9 : 302 % 11 ≠ 9) (h10 : 302 % 11 ≠ 10) (h13 : 302 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 302))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 302 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_303 (hm : 303 % 10 = 7) (h2 : 303 % 11 ≠ 2) (h9 : 303 % 11 ≠ 9) (h10 : 303 % 11 ≠ 10) (h13 : 303 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 303))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 303 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_304 (hm : 304 % 10 = 7) (h2 : 304 % 11 ≠ 2) (h9 : 304 % 11 ≠ 9) (h10 : 304 % 11 ≠ 10) (h13 : 304 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 304))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 304 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_305 (hm : 305 % 10 = 7) (h2 : 305 % 11 ≠ 2) (h9 : 305 % 11 ≠ 9) (h10 : 305 % 11 ≠ 10) (h13 : 305 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 305))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 305 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_306 (hm : 306 % 10 = 7) (h2 : 306 % 11 ≠ 2) (h9 : 306 % 11 ≠ 9) (h10 : 306 % 11 ≠ 10) (h13 : 306 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 306))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 306 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_307 (hm : 307 % 10 = 7) (h2 : 307 % 11 ≠ 2) (h9 : 307 % 11 ≠ 9) (h10 : 307 % 11 ≠ 10) (h13 : 307 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 307))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 307 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h10
private theorem exists_308 (hm : 308 % 10 = 7) (h2 : 308 % 11 ≠ 2) (h9 : 308 % 11 ≠ 9) (h10 : 308 % 11 ≠ 10) (h13 : 308 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 308))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 308 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_309 (hm : 309 % 10 = 7) (h2 : 309 % 11 ≠ 2) (h9 : 309 % 11 ≠ 9) (h10 : 309 % 11 ≠ 10) (h13 : 309 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 309))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 309 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_310 (hm : 310 % 10 = 7) (h2 : 310 % 11 ≠ 2) (h9 : 310 % 11 ≠ 9) (h10 : 310 % 11 ≠ 10) (h13 : 310 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 310))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 310 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_311 (hm : 311 % 10 = 7) (h2 : 311 % 11 ≠ 2) (h9 : 311 % 11 ≠ 9) (h10 : 311 % 11 ≠ 10) (h13 : 311 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 311))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 311 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_312 (hm : 312 % 10 = 7) (h2 : 312 % 11 ≠ 2) (h9 : 312 % 11 ≠ 9) (h10 : 312 % 11 ≠ 10) (h13 : 312 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 312))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 312 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_313 (hm : 313 % 10 = 7) (h2 : 313 % 11 ≠ 2) (h9 : 313 % 11 ≠ 9) (h10 : 313 % 11 ≠ 10) (h13 : 313 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 313))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 313 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_314 (hm : 314 % 10 = 7) (h2 : 314 % 11 ≠ 2) (h9 : 314 % 11 ≠ 9) (h10 : 314 % 11 ≠ 10) (h13 : 314 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 314))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 314 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_315 (hm : 315 % 10 = 7) (h2 : 315 % 11 ≠ 2) (h9 : 315 % 11 ≠ 9) (h10 : 315 % 11 ≠ 10) (h13 : 315 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 315))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 315 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_316 (hm : 316 % 10 = 7) (h2 : 316 % 11 ≠ 2) (h9 : 316 % 11 ≠ 9) (h10 : 316 % 11 ≠ 10) (h13 : 316 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 316))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 316 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_317 (hm : 317 % 10 = 7) (h2 : 317 % 11 ≠ 2) (h9 : 317 % 11 ≠ 9) (h10 : 317 % 11 ≠ 10) (h13 : 317 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 317))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 317 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h9
private theorem exists_318 (hm : 318 % 10 = 7) (h2 : 318 % 11 ≠ 2) (h9 : 318 % 11 ≠ 9) (h10 : 318 % 11 ≠ 10) (h13 : 318 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 318))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 318 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_319 (hm : 319 % 10 = 7) (h2 : 319 % 11 ≠ 2) (h9 : 319 % 11 ≠ 9) (h10 : 319 % 11 ≠ 10) (h13 : 319 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 319))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 319 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_320 (hm : 320 % 10 = 7) (h2 : 320 % 11 ≠ 2) (h9 : 320 % 11 ≠ 9) (h10 : 320 % 11 ≠ 10) (h13 : 320 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 320))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 320 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_321 (hm : 321 % 10 = 7) (h2 : 321 % 11 ≠ 2) (h9 : 321 % 11 ≠ 9) (h10 : 321 % 11 ≠ 10) (h13 : 321 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 321))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 321 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_322 (hm : 322 % 10 = 7) (h2 : 322 % 11 ≠ 2) (h9 : 322 % 11 ≠ 9) (h10 : 322 % 11 ≠ 10) (h13 : 322 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 322))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 322 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_323 (hm : 323 % 10 = 7) (h2 : 323 % 11 ≠ 2) (h9 : 323 % 11 ≠ 9) (h10 : 323 % 11 ≠ 10) (h13 : 323 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 323))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 323 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_324 (hm : 324 % 10 = 7) (h2 : 324 % 11 ≠ 2) (h9 : 324 % 11 ≠ 9) (h10 : 324 % 11 ≠ 10) (h13 : 324 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 324))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 324 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_325 (hm : 325 % 10 = 7) (h2 : 325 % 11 ≠ 2) (h9 : 325 % 11 ≠ 9) (h10 : 325 % 11 ≠ 10) (h13 : 325 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 325))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 325 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_326 (hm : 326 % 10 = 7) (h2 : 326 % 11 ≠ 2) (h9 : 326 % 11 ≠ 9) (h10 : 326 % 11 ≠ 10) (h13 : 326 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 326))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 326 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_327 (hm : 327 % 10 = 7) (h2 : 327 % 11 ≠ 2) (h9 : 327 % 11 ≠ 9) (h10 : 327 % 11 ≠ 10) (h13 : 327 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 327))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 327 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h13
private theorem exists_328 (hm : 328 % 10 = 7) (h2 : 328 % 11 ≠ 2) (h9 : 328 % 11 ≠ 9) (h10 : 328 % 11 ≠ 10) (h13 : 328 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 328))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 328 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_329 (hm : 329 % 10 = 7) (h2 : 329 % 11 ≠ 2) (h9 : 329 % 11 ≠ 9) (h10 : 329 % 11 ≠ 10) (h13 : 329 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 329))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 329 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_330 (hm : 330 % 10 = 7) (h2 : 330 % 11 ≠ 2) (h9 : 330 % 11 ≠ 9) (h10 : 330 % 11 ≠ 10) (h13 : 330 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 330))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 330 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)

private theorem block_181_205 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 205) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_181 h0 h1 h2 h3 h4 h5
  · exact exists_182 h0 h1 h2 h3 h4 h5
  · exact exists_183 h0 h1 h2 h3 h4 h5
  · exact exists_184 h0 h1 h2 h3 h4 h5
  · exact exists_185 h0 h1 h2 h3 h4 h5
  · exact exists_186 h0 h1 h2 h3 h4 h5
  · exact exists_187 h0 h1 h2 h3 h4 h5
  · exact exists_188 h0 h1 h2 h3 h4 h5
  · exact exists_189 h0 h1 h2 h3 h4 h5
  · exact exists_190 h0 h1 h2 h3 h4 h5
  · exact exists_191 h0 h1 h2 h3 h4 h5
  · exact exists_192 h0 h1 h2 h3 h4 h5
  · exact exists_193 h0 h1 h2 h3 h4 h5
  · exact exists_194 h0 h1 h2 h3 h4 h5
  · exact exists_195 h0 h1 h2 h3 h4 h5
  · exact exists_196 h0 h1 h2 h3 h4 h5
  · exact exists_197 h0 h1 h2 h3 h4 h5
  · exact exists_198 h0 h1 h2 h3 h4 h5
  · exact exists_199 h0 h1 h2 h3 h4 h5
  · exact exists_200 h0 h1 h2 h3 h4 h5
  · exact exists_201 h0 h1 h2 h3 h4 h5
  · exact exists_202 h0 h1 h2 h3 h4 h5
  · exact exists_203 h0 h1 h2 h3 h4 h5
  · exact exists_204 h0 h1 h2 h3 h4 h5
  · exact exists_205 h0 h1 h2 h3 h4 h5
private theorem block_206_230 (n : ℕ) (hlo : 206 ≤ n) (hhi : n ≤ 230) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_206 h0 h1 h2 h3 h4 h5
  · exact exists_207 h0 h1 h2 h3 h4 h5
  · exact exists_208 h0 h1 h2 h3 h4 h5
  · exact exists_209 h0 h1 h2 h3 h4 h5
  · exact exists_210 h0 h1 h2 h3 h4 h5
  · exact exists_211 h0 h1 h2 h3 h4 h5
  · exact exists_212 h0 h1 h2 h3 h4 h5
  · exact exists_213 h0 h1 h2 h3 h4 h5
  · exact exists_214 h0 h1 h2 h3 h4 h5
  · exact exists_215 h0 h1 h2 h3 h4 h5
  · exact exists_216 h0 h1 h2 h3 h4 h5
  · exact exists_217 h0 h1 h2 h3 h4 h5
  · exact exists_218 h0 h1 h2 h3 h4 h5
  · exact exists_219 h0 h1 h2 h3 h4 h5
  · exact exists_220 h0 h1 h2 h3 h4 h5
  · exact exists_221 h0 h1 h2 h3 h4 h5
  · exact exists_222 h0 h1 h2 h3 h4 h5
  · exact exists_223 h0 h1 h2 h3 h4 h5
  · exact exists_224 h0 h1 h2 h3 h4 h5
  · exact exists_225 h0 h1 h2 h3 h4 h5
  · exact exists_226 h0 h1 h2 h3 h4 h5
  · exact exists_227 h0 h1 h2 h3 h4 h5
  · exact exists_228 h0 h1 h2 h3 h4 h5
  · exact exists_229 h0 h1 h2 h3 h4 h5
  · exact exists_230 h0 h1 h2 h3 h4 h5
private theorem block_231_255 (n : ℕ) (hlo : 231 ≤ n) (hhi : n ≤ 255) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_231 h0 h1 h2 h3 h4 h5
  · exact exists_232 h0 h1 h2 h3 h4 h5
  · exact exists_233 h0 h1 h2 h3 h4 h5
  · exact exists_234 h0 h1 h2 h3 h4 h5
  · exact exists_235 h0 h1 h2 h3 h4 h5
  · exact exists_236 h0 h1 h2 h3 h4 h5
  · exact exists_237 h0 h1 h2 h3 h4 h5
  · exact exists_238 h0 h1 h2 h3 h4 h5
  · exact exists_239 h0 h1 h2 h3 h4 h5
  · exact exists_240 h0 h1 h2 h3 h4 h5
  · exact exists_241 h0 h1 h2 h3 h4 h5
  · exact exists_242 h0 h1 h2 h3 h4 h5
  · exact exists_243 h0 h1 h2 h3 h4 h5
  · exact exists_244 h0 h1 h2 h3 h4 h5
  · exact exists_245 h0 h1 h2 h3 h4 h5
  · exact exists_246 h0 h1 h2 h3 h4 h5
  · exact exists_247 h0 h1 h2 h3 h4 h5
  · exact exists_248 h0 h1 h2 h3 h4 h5
  · exact exists_249 h0 h1 h2 h3 h4 h5
  · exact exists_250 h0 h1 h2 h3 h4 h5
  · exact exists_251 h0 h1 h2 h3 h4 h5
  · exact exists_252 h0 h1 h2 h3 h4 h5
  · exact exists_253 h0 h1 h2 h3 h4 h5
  · exact exists_254 h0 h1 h2 h3 h4 h5
  · exact exists_255 h0 h1 h2 h3 h4 h5
private theorem block_256_280 (n : ℕ) (hlo : 256 ≤ n) (hhi : n ≤ 280) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_256 h0 h1 h2 h3 h4 h5
  · exact exists_257 h0 h1 h2 h3 h4 h5
  · exact exists_258 h0 h1 h2 h3 h4 h5
  · exact exists_259 h0 h1 h2 h3 h4 h5
  · exact exists_260 h0 h1 h2 h3 h4 h5
  · exact exists_261 h0 h1 h2 h3 h4 h5
  · exact exists_262 h0 h1 h2 h3 h4 h5
  · exact exists_263 h0 h1 h2 h3 h4 h5
  · exact exists_264 h0 h1 h2 h3 h4 h5
  · exact exists_265 h0 h1 h2 h3 h4 h5
  · exact exists_266 h0 h1 h2 h3 h4 h5
  · exact exists_267 h0 h1 h2 h3 h4 h5
  · exact exists_268 h0 h1 h2 h3 h4 h5
  · exact exists_269 h0 h1 h2 h3 h4 h5
  · exact exists_270 h0 h1 h2 h3 h4 h5
  · exact exists_271 h0 h1 h2 h3 h4 h5
  · exact exists_272 h0 h1 h2 h3 h4 h5
  · exact exists_273 h0 h1 h2 h3 h4 h5
  · exact exists_274 h0 h1 h2 h3 h4 h5
  · exact exists_275 h0 h1 h2 h3 h4 h5
  · exact exists_276 h0 h1 h2 h3 h4 h5
  · exact exists_277 h0 h1 h2 h3 h4 h5
  · exact exists_278 h0 h1 h2 h3 h4 h5
  · exact exists_279 h0 h1 h2 h3 h4 h5
  · exact exists_280 h0 h1 h2 h3 h4 h5
private theorem block_281_305 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 305) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_281 h0 h1 h2 h3 h4 h5
  · exact exists_282 h0 h1 h2 h3 h4 h5
  · exact exists_283 h0 h1 h2 h3 h4 h5
  · exact exists_284 h0 h1 h2 h3 h4 h5
  · exact exists_285 h0 h1 h2 h3 h4 h5
  · exact exists_286 h0 h1 h2 h3 h4 h5
  · exact exists_287 h0 h1 h2 h3 h4 h5
  · exact exists_288 h0 h1 h2 h3 h4 h5
  · exact exists_289 h0 h1 h2 h3 h4 h5
  · exact exists_290 h0 h1 h2 h3 h4 h5
  · exact exists_291 h0 h1 h2 h3 h4 h5
  · exact exists_292 h0 h1 h2 h3 h4 h5
  · exact exists_293 h0 h1 h2 h3 h4 h5
  · exact exists_294 h0 h1 h2 h3 h4 h5
  · exact exists_295 h0 h1 h2 h3 h4 h5
  · exact exists_296 h0 h1 h2 h3 h4 h5
  · exact exists_297 h0 h1 h2 h3 h4 h5
  · exact exists_298 h0 h1 h2 h3 h4 h5
  · exact exists_299 h0 h1 h2 h3 h4 h5
  · exact exists_300 h0 h1 h2 h3 h4 h5
  · exact exists_301 h0 h1 h2 h3 h4 h5
  · exact exists_302 h0 h1 h2 h3 h4 h5
  · exact exists_303 h0 h1 h2 h3 h4 h5
  · exact exists_304 h0 h1 h2 h3 h4 h5
  · exact exists_305 h0 h1 h2 h3 h4 h5
private theorem block_306_330 (n : ℕ) (hlo : 306 ≤ n) (hhi : n ≤ 330) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_306 h0 h1 h2 h3 h4 h5
  · exact exists_307 h0 h1 h2 h3 h4 h5
  · exact exists_308 h0 h1 h2 h3 h4 h5
  · exact exists_309 h0 h1 h2 h3 h4 h5
  · exact exists_310 h0 h1 h2 h3 h4 h5
  · exact exists_311 h0 h1 h2 h3 h4 h5
  · exact exists_312 h0 h1 h2 h3 h4 h5
  · exact exists_313 h0 h1 h2 h3 h4 h5
  · exact exists_314 h0 h1 h2 h3 h4 h5
  · exact exists_315 h0 h1 h2 h3 h4 h5
  · exact exists_316 h0 h1 h2 h3 h4 h5
  · exact exists_317 h0 h1 h2 h3 h4 h5
  · exact exists_318 h0 h1 h2 h3 h4 h5
  · exact exists_319 h0 h1 h2 h3 h4 h5
  · exact exists_320 h0 h1 h2 h3 h4 h5
  · exact exists_321 h0 h1 h2 h3 h4 h5
  · exact exists_322 h0 h1 h2 h3 h4 h5
  · exact exists_323 h0 h1 h2 h3 h4 h5
  · exact exists_324 h0 h1 h2 h3 h4 h5
  · exact exists_325 h0 h1 h2 h3 h4 h5
  · exact exists_326 h0 h1 h2 h3 h4 h5
  · exact exists_327 h0 h1 h2 h3 h4 h5
  · exact exists_328 h0 h1 h2 h3 h4 h5
  · exact exists_329 h0 h1 h2 h3 h4 h5
  · exact exists_330 h0 h1 h2 h3 h4 h5

private theorem of_range (n : ℕ) (hlo : 181 ≤ n) (hN : n ≤ 330) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  rcases Nat.lt_or_ge n 206 with h206 | h206
  · exact block_181_205 n hlo (Nat.lt_succ_iff.mp h206) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 231 with h231 | h231
  · exact block_206_230 n h206 (Nat.lt_succ_iff.mp h231) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 256 with h256 | h256
  · exact block_231_255 n h231 (Nat.lt_succ_iff.mp h256) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact block_256_280 n h256 (Nat.lt_succ_iff.mp h281) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 306 with h306 | h306
  · exact block_281_305 n h281 (Nat.lt_succ_iff.mp h306) h0 h1 h2 h3 h4 h5
  exact block_306_330 n h306 hN h0 h1 h2 h3 h4 h5

def H1 : Prop := ∀ n : ℕ, 180 < n → n ≤ 330 → n % 10 = 7 → n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

def H2 : Prop := ∀ n : ℕ, 330 < n → n % 10 = 7 → n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4 h5
  have hl : 181 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4 h5

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4 a5
  by_cases hle : n ≤ 330
  · exact h1 n hlo hle a0 a1 a2 a3 a4 a5
  · exact h2 n (by omega) a0 a1 a2 a3 a4 a5

end OMA.R_oeis_a230121_R1_H2_R1_H2_R1_H2_R1
