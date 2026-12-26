import OMAReductions.R_oeis_a230121_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230121.R1.H1.R1.H2.R1 at n = 310 (cases in [161, 310]). -/

namespace OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1

private theorem exists_161 (hm : 161 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 161))) (h9 : 161 % 11 ≠ 9) (h10 : 161 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 161 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_162 (hm : 162 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 162))) (h9 : 162 % 11 ≠ 9) (h10 : 162 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 162 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_163 (hm : 163 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 163))) (h9 : 163 % 11 ≠ 9) (h10 : 163 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 163 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_164 (hm : 164 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 164))) (h9 : 164 % 11 ≠ 9) (h10 : 164 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 164 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_165 (hm : 165 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 165))) (h9 : 165 % 11 ≠ 9) (h10 : 165 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 165 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 16, 145, 146, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_166 (hm : 166 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 166))) (h9 : 166 % 11 ≠ 9) (h10 : 166 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 166 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_167 (hm : 167 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 167))) (h9 : 167 % 11 ≠ 9) (h10 : 167 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 167 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_168 (hm : 168 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 168))) (h9 : 168 % 11 ≠ 9) (h10 : 168 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 168 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_169 (hm : 169 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 169))) (h9 : 169 % 11 ≠ 9) (h10 : 169 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 169 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_170 (hm : 170 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 170))) (h9 : 170 % 11 ≠ 9) (h10 : 170 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 170 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_171 (hm : 171 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 171))) (h9 : 171 % 11 ≠ 9) (h10 : 171 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 171 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_172 (hm : 172 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 172))) (h9 : 172 % 11 ≠ 9) (h10 : 172 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 172 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_173 (hm : 173 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 173))) (h9 : 173 % 11 ≠ 9) (h10 : 173 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 173 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_174 (hm : 174 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 174))) (h9 : 174 % 11 ≠ 9) (h10 : 174 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 174 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_175 (hm : 175 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 175))) (h9 : 175 % 11 ≠ 9) (h10 : 175 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 175 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h10
private theorem exists_176 (hm : 176 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 176))) (h9 : 176 % 11 ≠ 9) (h10 : 176 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 176 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_177 (hm : 177 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 177))) (h9 : 177 % 11 ≠ 9) (h10 : 177 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 177 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_178 (hm : 178 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 178))) (h9 : 178 % 11 ≠ 9) (h10 : 178 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 178 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_179 (hm : 179 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 179))) (h9 : 179 % 11 ≠ 9) (h10 : 179 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 179 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_180 (hm : 180 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 180))) (h9 : 180 % 11 ≠ 9) (h10 : 180 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 180 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_181 (hm : 181 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 181))) (h9 : 181 % 11 ≠ 9) (h10 : 181 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 181 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_182 (hm : 182 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 182))) (h9 : 182 % 11 ≠ 9) (h10 : 182 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 182 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_183 (hm : 183 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 183))) (h9 : 183 % 11 ≠ 9) (h10 : 183 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 183 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_184 (hm : 184 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 184))) (h9 : 184 % 11 ≠ 9) (h10 : 184 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 184 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_185 (hm : 185 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 185))) (h9 : 185 % 11 ≠ 9) (h10 : 185 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 185 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h9
private theorem exists_186 (hm : 186 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 186))) (h9 : 186 % 11 ≠ 9) (h10 : 186 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 186 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_187 (hm : 187 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 187))) (h9 : 187 % 11 ≠ 9) (h10 : 187 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 187 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_188 (hm : 188 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 188))) (h9 : 188 % 11 ≠ 9) (h10 : 188 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 188 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_189 (hm : 189 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 189))) (h9 : 189 % 11 ≠ 9) (h10 : 189 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 189 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_190 (hm : 190 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 190))) (h9 : 190 % 11 ≠ 9) (h10 : 190 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 190 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_191 (hm : 191 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 191))) (h9 : 191 % 11 ≠ 9) (h10 : 191 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 191 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_192 (hm : 192 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 192))) (h9 : 192 % 11 ≠ 9) (h10 : 192 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 192 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_193 (hm : 193 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 193))) (h9 : 193 % 11 ≠ 9) (h10 : 193 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 193 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_194 (hm : 194 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 194))) (h9 : 194 % 11 ≠ 9) (h10 : 194 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 194 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_195 (hm : 195 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 195))) (h9 : 195 % 11 ≠ 9) (h10 : 195 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 195 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (1 ^ 2 + 5 * 1 + 7) ∣ 195 from ⟨15, by norm_num⟩) (hd 1 (by norm_num))
private theorem exists_196 (hm : 196 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 196))) (h9 : 196 % 11 ≠ 9) (h10 : 196 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 196 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_197 (hm : 197 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 197))) (h9 : 197 % 11 ≠ 9) (h10 : 197 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 197 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_198 (hm : 198 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 198))) (h9 : 198 % 11 ≠ 9) (h10 : 198 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 198 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_199 (hm : 199 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 199))) (h9 : 199 % 11 ≠ 9) (h10 : 199 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 199 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_200 (hm : 200 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 200))) (h9 : 200 % 11 ≠ 9) (h10 : 200 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 200 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_201 (hm : 201 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 201))) (h9 : 201 % 11 ≠ 9) (h10 : 201 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 201 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_202 (hm : 202 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 202))) (h9 : 202 % 11 ≠ 9) (h10 : 202 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 202 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_203 (hm : 203 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 203))) (h9 : 203 % 11 ≠ 9) (h10 : 203 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 203 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_204 (hm : 204 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 204))) (h9 : 204 % 11 ≠ 9) (h10 : 204 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 204 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_205 (hm : 205 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 205))) (h9 : 205 % 11 ≠ 9) (h10 : 205 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 205 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨6, 88, 111, 142, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_206 (hm : 206 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 206))) (h9 : 206 % 11 ≠ 9) (h10 : 206 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 206 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_207 (hm : 207 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 207))) (h9 : 207 % 11 ≠ 9) (h10 : 207 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 207 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_208 (hm : 208 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 208))) (h9 : 208 % 11 ≠ 9) (h10 : 208 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 208 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_209 (hm : 209 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 209))) (h9 : 209 % 11 ≠ 9) (h10 : 209 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 209 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_210 (hm : 210 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 210))) (h9 : 210 % 11 ≠ 9) (h10 : 210 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 210 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_211 (hm : 211 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 211))) (h9 : 211 % 11 ≠ 9) (h10 : 211 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 211 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_212 (hm : 212 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 212))) (h9 : 212 % 11 ≠ 9) (h10 : 212 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 212 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_213 (hm : 213 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 213))) (h9 : 213 % 11 ≠ 9) (h10 : 213 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 213 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_214 (hm : 214 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 214))) (h9 : 214 % 11 ≠ 9) (h10 : 214 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 214 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_215 (hm : 215 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 215))) (h9 : 215 % 11 ≠ 9) (h10 : 215 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 215 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (4 ^ 2 + 5 * 4 + 7) ∣ 215 from ⟨5, by norm_num⟩) (hd 4 (by norm_num))
private theorem exists_216 (hm : 216 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 216))) (h9 : 216 % 11 ≠ 9) (h10 : 216 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 216 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_217 (hm : 217 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 217))) (h9 : 217 % 11 ≠ 9) (h10 : 217 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 217 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_218 (hm : 218 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 218))) (h9 : 218 % 11 ≠ 9) (h10 : 218 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 218 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_219 (hm : 219 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 219))) (h9 : 219 % 11 ≠ 9) (h10 : 219 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 219 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_220 (hm : 220 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 220))) (h9 : 220 % 11 ≠ 9) (h10 : 220 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 220 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_221 (hm : 221 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 221))) (h9 : 221 % 11 ≠ 9) (h10 : 221 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 221 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_222 (hm : 222 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 222))) (h9 : 222 % 11 ≠ 9) (h10 : 222 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 222 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_223 (hm : 223 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 223))) (h9 : 223 % 11 ≠ 9) (h10 : 223 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 223 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_224 (hm : 224 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 224))) (h9 : 224 % 11 ≠ 9) (h10 : 224 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 224 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_225 (hm : 225 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 225))) (h9 : 225 % 11 ≠ 9) (h10 : 225 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 225 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 52, 169, 177, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_226 (hm : 226 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 226))) (h9 : 226 % 11 ≠ 9) (h10 : 226 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 226 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_227 (hm : 227 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 227))) (h9 : 227 % 11 ≠ 9) (h10 : 227 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 227 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_228 (hm : 228 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 228))) (h9 : 228 % 11 ≠ 9) (h10 : 228 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 228 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_229 (hm : 229 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 229))) (h9 : 229 % 11 ≠ 9) (h10 : 229 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 229 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_230 (hm : 230 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 230))) (h9 : 230 % 11 ≠ 9) (h10 : 230 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 230 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_231 (hm : 231 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 231))) (h9 : 231 % 11 ≠ 9) (h10 : 231 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 231 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_232 (hm : 232 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 232))) (h9 : 232 % 11 ≠ 9) (h10 : 232 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 232 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_233 (hm : 233 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 233))) (h9 : 233 % 11 ≠ 9) (h10 : 233 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 233 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_234 (hm : 234 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 234))) (h9 : 234 % 11 ≠ 9) (h10 : 234 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 234 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_235 (hm : 235 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 235))) (h9 : 235 % 11 ≠ 9) (h10 : 235 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 235 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨5, 56, 174, 183, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_236 (hm : 236 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 236))) (h9 : 236 % 11 ≠ 9) (h10 : 236 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 236 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_237 (hm : 237 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 237))) (h9 : 237 % 11 ≠ 9) (h10 : 237 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 237 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_238 (hm : 238 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 238))) (h9 : 238 % 11 ≠ 9) (h10 : 238 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 238 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_239 (hm : 239 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 239))) (h9 : 239 % 11 ≠ 9) (h10 : 239 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 239 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_240 (hm : 240 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 240))) (h9 : 240 % 11 ≠ 9) (h10 : 240 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 240 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_241 (hm : 241 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 241))) (h9 : 241 % 11 ≠ 9) (h10 : 241 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 241 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_242 (hm : 242 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 242))) (h9 : 242 % 11 ≠ 9) (h10 : 242 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 242 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_243 (hm : 243 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 243))) (h9 : 243 % 11 ≠ 9) (h10 : 243 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 243 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_244 (hm : 244 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 244))) (h9 : 244 % 11 ≠ 9) (h10 : 244 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 244 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_245 (hm : 245 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 245))) (h9 : 245 % 11 ≠ 9) (h10 : 245 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 245 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 44, 197, 202, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_246 (hm : 246 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 246))) (h9 : 246 % 11 ≠ 9) (h10 : 246 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 246 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_247 (hm : 247 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 247))) (h9 : 247 % 11 ≠ 9) (h10 : 247 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 247 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_248 (hm : 248 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 248))) (h9 : 248 % 11 ≠ 9) (h10 : 248 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 248 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_249 (hm : 249 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 249))) (h9 : 249 % 11 ≠ 9) (h10 : 249 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 249 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_250 (hm : 250 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 250))) (h9 : 250 % 11 ≠ 9) (h10 : 250 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 250 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_251 (hm : 251 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 251))) (h9 : 251 % 11 ≠ 9) (h10 : 251 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 251 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_252 (hm : 252 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 252))) (h9 : 252 % 11 ≠ 9) (h10 : 252 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 252 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_253 (hm : 253 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 253))) (h9 : 253 % 11 ≠ 9) (h10 : 253 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 253 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_254 (hm : 254 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 254))) (h9 : 254 % 11 ≠ 9) (h10 : 254 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 254 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_255 (hm : 255 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 255))) (h9 : 255 % 11 ≠ 9) (h10 : 255 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 255 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 41, 213, 217, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_256 (hm : 256 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 256))) (h9 : 256 % 11 ≠ 9) (h10 : 256 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 256 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_257 (hm : 257 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 257))) (h9 : 257 % 11 ≠ 9) (h10 : 257 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 257 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_258 (hm : 258 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 258))) (h9 : 258 % 11 ≠ 9) (h10 : 258 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 258 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_259 (hm : 259 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 259))) (h9 : 259 % 11 ≠ 9) (h10 : 259 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 259 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_260 (hm : 260 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 260))) (h9 : 260 % 11 ≠ 9) (h10 : 260 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 260 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_261 (hm : 261 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 261))) (h9 : 261 % 11 ≠ 9) (h10 : 261 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 261 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_262 (hm : 262 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 262))) (h9 : 262 % 11 ≠ 9) (h10 : 262 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 262 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_263 (hm : 263 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 263))) (h9 : 263 % 11 ≠ 9) (h10 : 263 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 263 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_264 (hm : 264 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 264))) (h9 : 264 % 11 ≠ 9) (h10 : 264 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 264 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_265 (hm : 265 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 265))) (h9 : 265 % 11 ≠ 9) (h10 : 265 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 265 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 21, 240, 241, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_266 (hm : 266 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 266))) (h9 : 266 % 11 ≠ 9) (h10 : 266 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 266 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_267 (hm : 267 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 267))) (h9 : 267 % 11 ≠ 9) (h10 : 267 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 267 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_268 (hm : 268 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 268))) (h9 : 268 % 11 ≠ 9) (h10 : 268 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 268 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_269 (hm : 269 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 269))) (h9 : 269 % 11 ≠ 9) (h10 : 269 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 269 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_270 (hm : 270 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 270))) (h9 : 270 % 11 ≠ 9) (h10 : 270 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 270 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_271 (hm : 271 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 271))) (h9 : 271 % 11 ≠ 9) (h10 : 271 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 271 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_272 (hm : 272 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 272))) (h9 : 272 % 11 ≠ 9) (h10 : 272 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 272 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_273 (hm : 273 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 273))) (h9 : 273 % 11 ≠ 9) (h10 : 273 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 273 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_274 (hm : 274 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 274))) (h9 : 274 % 11 ≠ 9) (h10 : 274 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 274 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_275 (hm : 275 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 275))) (h9 : 275 % 11 ≠ 9) (h10 : 275 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 275 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨2, 84, 189, 207, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_276 (hm : 276 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 276))) (h9 : 276 % 11 ≠ 9) (h10 : 276 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 276 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_277 (hm : 277 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 277))) (h9 : 277 % 11 ≠ 9) (h10 : 277 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 277 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_278 (hm : 278 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 278))) (h9 : 278 % 11 ≠ 9) (h10 : 278 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 278 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_279 (hm : 279 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 279))) (h9 : 279 % 11 ≠ 9) (h10 : 279 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 279 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_280 (hm : 280 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 280))) (h9 : 280 % 11 ≠ 9) (h10 : 280 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 280 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_281 (hm : 281 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 281))) (h9 : 281 % 11 ≠ 9) (h10 : 281 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 281 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_282 (hm : 282 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 282))) (h9 : 282 % 11 ≠ 9) (h10 : 282 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 282 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_283 (hm : 283 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 283))) (h9 : 283 % 11 ≠ 9) (h10 : 283 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 283 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_284 (hm : 284 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 284))) (h9 : 284 % 11 ≠ 9) (h10 : 284 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 284 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_285 (hm : 285 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 285))) (h9 : 285 % 11 ≠ 9) (h10 : 285 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 285 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h10
private theorem exists_286 (hm : 286 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 286))) (h9 : 286 % 11 ≠ 9) (h10 : 286 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 286 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_287 (hm : 287 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 287))) (h9 : 287 % 11 ≠ 9) (h10 : 287 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 287 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_288 (hm : 288 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 288))) (h9 : 288 % 11 ≠ 9) (h10 : 288 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 288 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_289 (hm : 289 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 289))) (h9 : 289 % 11 ≠ 9) (h10 : 289 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 289 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_290 (hm : 290 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 290))) (h9 : 290 % 11 ≠ 9) (h10 : 290 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 290 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_291 (hm : 291 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 291))) (h9 : 291 % 11 ≠ 9) (h10 : 291 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 291 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_292 (hm : 292 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 292))) (h9 : 292 % 11 ≠ 9) (h10 : 292 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 292 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_293 (hm : 293 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 293))) (h9 : 293 % 11 ≠ 9) (h10 : 293 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 293 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_294 (hm : 294 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 294))) (h9 : 294 % 11 ≠ 9) (h10 : 294 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 294 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_295 (hm : 295 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 295))) (h9 : 295 % 11 ≠ 9) (h10 : 295 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 295 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h9
private theorem exists_296 (hm : 296 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 296))) (h9 : 296 % 11 ≠ 9) (h10 : 296 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 296 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_297 (hm : 297 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 297))) (h9 : 297 % 11 ≠ 9) (h10 : 297 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 297 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_298 (hm : 298 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 298))) (h9 : 298 % 11 ≠ 9) (h10 : 298 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 298 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_299 (hm : 299 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 299))) (h9 : 299 % 11 ≠ 9) (h10 : 299 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 299 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_300 (hm : 300 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 300))) (h9 : 300 % 11 ≠ 9) (h10 : 300 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 300 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_301 (hm : 301 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 301))) (h9 : 301 % 11 ≠ 9) (h10 : 301 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 301 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_302 (hm : 302 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 302))) (h9 : 302 % 11 ≠ 9) (h10 : 302 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 302 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_303 (hm : 303 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 303))) (h9 : 303 % 11 ≠ 9) (h10 : 303 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 303 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_304 (hm : 304 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 304))) (h9 : 304 % 11 ≠ 9) (h10 : 304 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 304 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_305 (hm : 305 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 305))) (h9 : 305 % 11 ≠ 9) (h10 : 305 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 305 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 80, 224, 238, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_306 (hm : 306 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 306))) (h9 : 306 % 11 ≠ 9) (h10 : 306 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 306 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_307 (hm : 307 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 307))) (h9 : 307 % 11 ≠ 9) (h10 : 307 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 307 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_308 (hm : 308 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 308))) (h9 : 308 % 11 ≠ 9) (h10 : 308 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 308 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_309 (hm : 309 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 309))) (h9 : 309 % 11 ≠ 9) (h10 : 309 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 309 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_310 (hm : 310 % 10 = 5) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 310))) (h9 : 310 % 11 ≠ 9) (h10 : 310 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 310 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)

private theorem block_161_185 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 185) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_161 h0 h1 h2 h3
  · exact exists_162 h0 h1 h2 h3
  · exact exists_163 h0 h1 h2 h3
  · exact exists_164 h0 h1 h2 h3
  · exact exists_165 h0 h1 h2 h3
  · exact exists_166 h0 h1 h2 h3
  · exact exists_167 h0 h1 h2 h3
  · exact exists_168 h0 h1 h2 h3
  · exact exists_169 h0 h1 h2 h3
  · exact exists_170 h0 h1 h2 h3
  · exact exists_171 h0 h1 h2 h3
  · exact exists_172 h0 h1 h2 h3
  · exact exists_173 h0 h1 h2 h3
  · exact exists_174 h0 h1 h2 h3
  · exact exists_175 h0 h1 h2 h3
  · exact exists_176 h0 h1 h2 h3
  · exact exists_177 h0 h1 h2 h3
  · exact exists_178 h0 h1 h2 h3
  · exact exists_179 h0 h1 h2 h3
  · exact exists_180 h0 h1 h2 h3
  · exact exists_181 h0 h1 h2 h3
  · exact exists_182 h0 h1 h2 h3
  · exact exists_183 h0 h1 h2 h3
  · exact exists_184 h0 h1 h2 h3
  · exact exists_185 h0 h1 h2 h3
private theorem block_186_210 (n : ℕ) (hlo : 186 ≤ n) (hhi : n ≤ 210) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_186 h0 h1 h2 h3
  · exact exists_187 h0 h1 h2 h3
  · exact exists_188 h0 h1 h2 h3
  · exact exists_189 h0 h1 h2 h3
  · exact exists_190 h0 h1 h2 h3
  · exact exists_191 h0 h1 h2 h3
  · exact exists_192 h0 h1 h2 h3
  · exact exists_193 h0 h1 h2 h3
  · exact exists_194 h0 h1 h2 h3
  · exact exists_195 h0 h1 h2 h3
  · exact exists_196 h0 h1 h2 h3
  · exact exists_197 h0 h1 h2 h3
  · exact exists_198 h0 h1 h2 h3
  · exact exists_199 h0 h1 h2 h3
  · exact exists_200 h0 h1 h2 h3
  · exact exists_201 h0 h1 h2 h3
  · exact exists_202 h0 h1 h2 h3
  · exact exists_203 h0 h1 h2 h3
  · exact exists_204 h0 h1 h2 h3
  · exact exists_205 h0 h1 h2 h3
  · exact exists_206 h0 h1 h2 h3
  · exact exists_207 h0 h1 h2 h3
  · exact exists_208 h0 h1 h2 h3
  · exact exists_209 h0 h1 h2 h3
  · exact exists_210 h0 h1 h2 h3
private theorem block_211_235 (n : ℕ) (hlo : 211 ≤ n) (hhi : n ≤ 235) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_211 h0 h1 h2 h3
  · exact exists_212 h0 h1 h2 h3
  · exact exists_213 h0 h1 h2 h3
  · exact exists_214 h0 h1 h2 h3
  · exact exists_215 h0 h1 h2 h3
  · exact exists_216 h0 h1 h2 h3
  · exact exists_217 h0 h1 h2 h3
  · exact exists_218 h0 h1 h2 h3
  · exact exists_219 h0 h1 h2 h3
  · exact exists_220 h0 h1 h2 h3
  · exact exists_221 h0 h1 h2 h3
  · exact exists_222 h0 h1 h2 h3
  · exact exists_223 h0 h1 h2 h3
  · exact exists_224 h0 h1 h2 h3
  · exact exists_225 h0 h1 h2 h3
  · exact exists_226 h0 h1 h2 h3
  · exact exists_227 h0 h1 h2 h3
  · exact exists_228 h0 h1 h2 h3
  · exact exists_229 h0 h1 h2 h3
  · exact exists_230 h0 h1 h2 h3
  · exact exists_231 h0 h1 h2 h3
  · exact exists_232 h0 h1 h2 h3
  · exact exists_233 h0 h1 h2 h3
  · exact exists_234 h0 h1 h2 h3
  · exact exists_235 h0 h1 h2 h3
private theorem block_236_260 (n : ℕ) (hlo : 236 ≤ n) (hhi : n ≤ 260) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_236 h0 h1 h2 h3
  · exact exists_237 h0 h1 h2 h3
  · exact exists_238 h0 h1 h2 h3
  · exact exists_239 h0 h1 h2 h3
  · exact exists_240 h0 h1 h2 h3
  · exact exists_241 h0 h1 h2 h3
  · exact exists_242 h0 h1 h2 h3
  · exact exists_243 h0 h1 h2 h3
  · exact exists_244 h0 h1 h2 h3
  · exact exists_245 h0 h1 h2 h3
  · exact exists_246 h0 h1 h2 h3
  · exact exists_247 h0 h1 h2 h3
  · exact exists_248 h0 h1 h2 h3
  · exact exists_249 h0 h1 h2 h3
  · exact exists_250 h0 h1 h2 h3
  · exact exists_251 h0 h1 h2 h3
  · exact exists_252 h0 h1 h2 h3
  · exact exists_253 h0 h1 h2 h3
  · exact exists_254 h0 h1 h2 h3
  · exact exists_255 h0 h1 h2 h3
  · exact exists_256 h0 h1 h2 h3
  · exact exists_257 h0 h1 h2 h3
  · exact exists_258 h0 h1 h2 h3
  · exact exists_259 h0 h1 h2 h3
  · exact exists_260 h0 h1 h2 h3
private theorem block_261_285 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 285) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_261 h0 h1 h2 h3
  · exact exists_262 h0 h1 h2 h3
  · exact exists_263 h0 h1 h2 h3
  · exact exists_264 h0 h1 h2 h3
  · exact exists_265 h0 h1 h2 h3
  · exact exists_266 h0 h1 h2 h3
  · exact exists_267 h0 h1 h2 h3
  · exact exists_268 h0 h1 h2 h3
  · exact exists_269 h0 h1 h2 h3
  · exact exists_270 h0 h1 h2 h3
  · exact exists_271 h0 h1 h2 h3
  · exact exists_272 h0 h1 h2 h3
  · exact exists_273 h0 h1 h2 h3
  · exact exists_274 h0 h1 h2 h3
  · exact exists_275 h0 h1 h2 h3
  · exact exists_276 h0 h1 h2 h3
  · exact exists_277 h0 h1 h2 h3
  · exact exists_278 h0 h1 h2 h3
  · exact exists_279 h0 h1 h2 h3
  · exact exists_280 h0 h1 h2 h3
  · exact exists_281 h0 h1 h2 h3
  · exact exists_282 h0 h1 h2 h3
  · exact exists_283 h0 h1 h2 h3
  · exact exists_284 h0 h1 h2 h3
  · exact exists_285 h0 h1 h2 h3
private theorem block_286_310 (n : ℕ) (hlo : 286 ≤ n) (hhi : n ≤ 310) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_286 h0 h1 h2 h3
  · exact exists_287 h0 h1 h2 h3
  · exact exists_288 h0 h1 h2 h3
  · exact exists_289 h0 h1 h2 h3
  · exact exists_290 h0 h1 h2 h3
  · exact exists_291 h0 h1 h2 h3
  · exact exists_292 h0 h1 h2 h3
  · exact exists_293 h0 h1 h2 h3
  · exact exists_294 h0 h1 h2 h3
  · exact exists_295 h0 h1 h2 h3
  · exact exists_296 h0 h1 h2 h3
  · exact exists_297 h0 h1 h2 h3
  · exact exists_298 h0 h1 h2 h3
  · exact exists_299 h0 h1 h2 h3
  · exact exists_300 h0 h1 h2 h3
  · exact exists_301 h0 h1 h2 h3
  · exact exists_302 h0 h1 h2 h3
  · exact exists_303 h0 h1 h2 h3
  · exact exists_304 h0 h1 h2 h3
  · exact exists_305 h0 h1 h2 h3
  · exact exists_306 h0 h1 h2 h3
  · exact exists_307 h0 h1 h2 h3
  · exact exists_308 h0 h1 h2 h3
  · exact exists_309 h0 h1 h2 h3
  · exact exists_310 h0 h1 h2 h3

private theorem of_range (n : ℕ) (hlo : 161 ≤ n) (hN : n ≤ 310) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  rcases Nat.lt_or_ge n 186 with h186 | h186
  · exact block_161_185 n hlo (Nat.lt_succ_iff.mp h186) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 211 with h211 | h211
  · exact block_186_210 n h186 (Nat.lt_succ_iff.mp h211) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 236 with h236 | h236
  · exact block_211_235 n h211 (Nat.lt_succ_iff.mp h236) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact block_236_260 n h236 (Nat.lt_succ_iff.mp h261) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 286 with h286 | h286
  · exact block_261_285 n h261 (Nat.lt_succ_iff.mp h286) h0 h1 h2 h3
  exact block_286_310 n h286 hN h0 h1 h2 h3

def H1 : Prop := ∀ n : ℕ, 160 < n → n ≤ 310 → n % 10 = 5 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → n % 11 ≠ 9 → n % 11 ≠ 10 → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

def H2 : Prop := ∀ n : ℕ, 310 < n → n % 10 = 5 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → n % 11 ≠ 9 → n % 11 ≠ 10 → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3
  have hl : 161 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3
  by_cases hle : n ≤ 310
  · exact h1 n hlo hle a0 a1 a2 a3
  · exact h2 n (by omega) a0 a1 a2 a3

end OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1
