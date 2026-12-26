import OMAReductions.R_oeis_a300139_R2_H3_R1
import Mathlib

/-! Threshold split for H2 of oeis-a300139.R2.H3.R1 at n = 300 (cases in [151, 300]). -/

namespace OMA.R_oeis_a300139_R2_H3_R1_H2_R1

private theorem exists_151 (hc : ¬ (16 ∣ 151)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=151 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 7, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_152 (hc : ¬ (16 ∣ 152)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=152 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨6, 0, 4, 10, by norm_num, ⟨3, by norm_num⟩, Or.inr ⟨0, by norm_num⟩⟩
private theorem exists_153 (hc : ¬ (16 ∣ 153)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=153 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 12, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_154 (hc : ¬ (16 ∣ 154)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=154 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 12, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_155 (hc : ¬ (16 ∣ 155)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=155 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_156 (hc : ¬ (16 ∣ 156)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=156 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 6, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_157 (hc : ¬ (16 ∣ 157)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=157 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 11, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_158 (hc : ¬ (16 ∣ 158)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=158 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 2, 12, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_159 (hc : ¬ (16 ∣ 159)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=159 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 6, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_160 (hc : ¬ (16 ∣ 160)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=160 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_161 (hc : ¬ (16 ∣ 161)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=161 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨6, 0, 2, 11, by norm_num, ⟨3, by norm_num⟩, Or.inr ⟨0, by norm_num⟩⟩
private theorem exists_162 (hc : ¬ (16 ∣ 162)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=162 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 9, 9, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_163 (hc : ¬ (16 ∣ 163)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=163 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 3, 12, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_164 (hc : ¬ (16 ∣ 164)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=164 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 8, 10, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_165 (hc : ¬ (16 ∣ 165)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=165 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 1, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_166 (hc : ¬ (16 ∣ 166)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=166 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 8, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_167 (hc : ¬ (16 ∣ 167)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=167 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 6, 11, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_168 (hc : ¬ (16 ∣ 168)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=168 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 2, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_169 (hc : ¬ (16 ∣ 169)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=169 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 13, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_170 (hc : ¬ (16 ∣ 170)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=170 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 13, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_171 (hc : ¬ (16 ∣ 171)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=171 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_172 (hc : ¬ (16 ∣ 172)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=172 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_173 (hc : ¬ (16 ∣ 173)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=173 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 13, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_174 (hc : ¬ (16 ∣ 174)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=174 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 8, 10, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_175 (hc : ¬ (16 ∣ 175)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=175 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_176 (hc : ¬ (16 ∣ 176)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=176 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_177 (hc : ¬ (16 ∣ 177)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=177 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 6, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_178 (hc : ¬ (16 ∣ 178)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=178 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 13, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_179 (hc : ¬ (16 ∣ 179)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=179 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 13, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_180 (hc : ¬ (16 ∣ 180)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=180 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 12, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_181 (hc : ¬ (16 ∣ 181)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=181 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 9, 10, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_182 (hc : ¬ (16 ∣ 182)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=182 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 6, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_183 (hc : ¬ (16 ∣ 183)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=183 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 9, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_184 (hc : ¬ (16 ∣ 184)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=184 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 8, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_185 (hc : ¬ (16 ∣ 185)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=185 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 13, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_186 (hc : ¬ (16 ∣ 186)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=186 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨11, 1, 0, 8, by norm_num, ⟨4, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_187 (hc : ¬ (16 ∣ 187)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=187 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_188 (hc : ¬ (16 ∣ 188)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=188 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 3, 13, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_189 (hc : ¬ (16 ∣ 189)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=189 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 0, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_190 (hc : ¬ (16 ∣ 190)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=190 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 1, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_191 (hc : ¬ (16 ∣ 191)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=191 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 9, 10, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_192 (hc : ¬ (16 ∣ 192)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=192 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_193 (hc : ¬ (16 ∣ 193)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=193 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 7, 12, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_194 (hc : ¬ (16 ∣ 194)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=194 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 13, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_195 (hc : ¬ (16 ∣ 195)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=195 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 7, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_196 (hc : ¬ (16 ∣ 196)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=196 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_197 (hc : ¬ (16 ∣ 197)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=197 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_198 (hc : ¬ (16 ∣ 198)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=198 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 14, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_199 (hc : ¬ (16 ∣ 199)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=199 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 14, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_200 (hc : ¬ (16 ∣ 200)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=200 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_201 (hc : ¬ (16 ∣ 201)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=201 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 9, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_202 (hc : ¬ (16 ∣ 202)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=202 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 9, 11, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_203 (hc : ¬ (16 ∣ 203)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=203 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 7, 12, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_204 (hc : ¬ (16 ∣ 204)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=204 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 9, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_205 (hc : ¬ (16 ∣ 205)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=205 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_206 (hc : ¬ (16 ∣ 206)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=206 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 14, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_207 (hc : ¬ (16 ∣ 207)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=207 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 14, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_208 (hc : ¬ (16 ∣ 208)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=208 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_209 (hc : ¬ (16 ∣ 209)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=209 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨6, 0, 2, 13, by norm_num, ⟨3, by norm_num⟩, Or.inr ⟨0, by norm_num⟩⟩
private theorem exists_210 (hc : ¬ (16 ∣ 210)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=210 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 8, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_211 (hc : ¬ (16 ∣ 211)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=211 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 9, 0, 11, by norm_num, ⟨0, by norm_num⟩, Or.inr ⟨3, by norm_num⟩⟩
private theorem exists_212 (hc : ¬ (16 ∣ 212)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=212 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_213 (hc : ¬ (16 ∣ 213)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=213 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 7, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_214 (hc : ¬ (16 ∣ 214)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=214 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 14, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_215 (hc : ¬ (16 ∣ 215)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=215 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 3, 14, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_216 (hc : ¬ (16 ∣ 216)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=216 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 0, 14, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_217 (hc : ¬ (16 ∣ 217)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=217 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 1, 14, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_218 (hc : ¬ (16 ∣ 218)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=218 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 7, 13, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_219 (hc : ¬ (16 ∣ 219)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=219 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨5, 7, 1, 12, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨5, by norm_num⟩⟩
private theorem exists_220 (hc : ¬ (16 ∣ 220)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=220 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 7, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_221 (hc : ¬ (16 ∣ 221)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=221 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_222 (hc : ¬ (16 ∣ 222)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=222 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 9, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_223 (hc : ¬ (16 ∣ 223)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=223 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 5, 14, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_224 (hc : ¬ (16 ∣ 224)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=224 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_225 (hc : ¬ (16 ∣ 225)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=225 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 15, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_226 (hc : ¬ (16 ∣ 226)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=226 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 15, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_227 (hc : ¬ (16 ∣ 227)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=227 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_228 (hc : ¬ (16 ∣ 228)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=228 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_229 (hc : ¬ (16 ∣ 229)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=229 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 15, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_230 (hc : ¬ (16 ∣ 230)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=230 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨5, 13, 0, 6, by norm_num, ⟨1, by norm_num⟩, Or.inl ⟨5, by norm_num⟩⟩
private theorem exists_231 (hc : ¬ (16 ∣ 231)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=231 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_232 (hc : ¬ (16 ∣ 232)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=232 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_233 (hc : ¬ (16 ∣ 233)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=233 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 8, 13, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_234 (hc : ¬ (16 ∣ 234)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=234 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 15, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_235 (hc : ¬ (16 ∣ 235)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=235 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 8, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_236 (hc : ¬ (16 ∣ 236)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=236 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_237 (hc : ¬ (16 ∣ 237)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=237 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 3, 14, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_238 (hc : ¬ (16 ∣ 238)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=238 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 7, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_239 (hc : ¬ (16 ∣ 239)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=239 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 2, 15, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_240 (hc : ¬ (16 ∣ 240)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=240 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_241 (hc : ¬ (16 ∣ 241)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=241 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 15, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_242 (hc : ¬ (16 ∣ 242)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=242 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 11, 11, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_243 (hc : ¬ (16 ∣ 243)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=243 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_244 (hc : ¬ (16 ∣ 244)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=244 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 10, 12, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_245 (hc : ¬ (16 ∣ 245)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=245 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 7, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_246 (hc : ¬ (16 ∣ 246)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=246 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 10, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_247 (hc : ¬ (16 ∣ 247)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=247 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 7, 14, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_248 (hc : ¬ (16 ∣ 248)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=248 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨6, 0, 4, 14, by norm_num, ⟨3, by norm_num⟩, Or.inr ⟨0, by norm_num⟩⟩
private theorem exists_249 (hc : ¬ (16 ∣ 249)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=249 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 2, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_250 (hc : ¬ (16 ∣ 250)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=250 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 15, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_251 (hc : ¬ (16 ∣ 251)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=251 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 4, 15, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_252 (hc : ¬ (16 ∣ 252)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=252 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 5, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_253 (hc : ¬ (16 ∣ 253)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=253 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 8, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_254 (hc : ¬ (16 ∣ 254)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=254 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 3, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_255 (hc : ¬ (16 ∣ 255)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=255 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 7, 14, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_256 (hc : ¬ (16 ∣ 256)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=256 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_257 (hc : ¬ (16 ∣ 257)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=257 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 16, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_258 (hc : ¬ (16 ∣ 258)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=258 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 16, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_259 (hc : ¬ (16 ∣ 259)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=259 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 16, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_260 (hc : ¬ (16 ∣ 260)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=260 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 16, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_261 (hc : ¬ (16 ∣ 261)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=261 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 15, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_262 (hc : ¬ (16 ∣ 262)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=262 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 16, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_263 (hc : ¬ (16 ∣ 263)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=263 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 6, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_264 (hc : ¬ (16 ∣ 264)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=264 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 10, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_265 (hc : ¬ (16 ∣ 265)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=265 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 16, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_266 (hc : ¬ (16 ∣ 266)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=266 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 16, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_267 (hc : ¬ (16 ∣ 267)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=267 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 16, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_268 (hc : ¬ (16 ∣ 268)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=268 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 9, 3, 13, by norm_num, ⟨0, by norm_num⟩, Or.inr ⟨3, by norm_num⟩⟩
private theorem exists_269 (hc : ¬ (16 ∣ 269)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=269 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 10, 13, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_270 (hc : ¬ (16 ∣ 270)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=270 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 5, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_271 (hc : ¬ (16 ∣ 271)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=271 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 10, 13, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_272 (hc : ¬ (16 ∣ 272)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=272 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_273 (hc : ¬ (16 ∣ 273)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=273 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 4, 15, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_274 (hc : ¬ (16 ∣ 274)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=274 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 7, 15, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_275 (hc : ¬ (16 ∣ 275)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=275 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 3, 16, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_276 (hc : ¬ (16 ∣ 276)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=276 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 7, 15, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_277 (hc : ¬ (16 ∣ 277)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=277 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 9, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_278 (hc : ¬ (16 ∣ 278)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=278 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨6, 0, 11, 11, by norm_num, ⟨3, by norm_num⟩, Or.inr ⟨0, by norm_num⟩⟩
private theorem exists_279 (hc : ¬ (16 ∣ 279)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=279 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 9, 14, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_280 (hc : ¬ (16 ∣ 280)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=280 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 2, 16, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_281 (hc : ¬ (16 ∣ 281)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=281 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 16, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_282 (hc : ¬ (16 ∣ 282)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=282 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 4, 16, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_283 (hc : ¬ (16 ∣ 283)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=283 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 5, 16, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_284 (hc : ¬ (16 ∣ 284)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=284 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 7, 15, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_285 (hc : ¬ (16 ∣ 285)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=285 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 3, 16, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_286 (hc : ¬ (16 ∣ 286)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=286 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 9, 0, 14, by norm_num, ⟨0, by norm_num⟩, Or.inr ⟨3, by norm_num⟩⟩
private theorem exists_287 (hc : ¬ (16 ∣ 287)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=287 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 9, 14, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_288 (hc : ¬ (16 ∣ 288)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=288 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_289 (hc : ¬ (16 ∣ 289)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=289 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 17, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_290 (hc : ¬ (16 ∣ 290)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=290 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 17, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_291 (hc : ¬ (16 ∣ 291)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=291 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 17, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_292 (hc : ¬ (16 ∣ 292)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=292 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 16, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_293 (hc : ¬ (16 ∣ 293)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=293 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 17, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_294 (hc : ¬ (16 ∣ 294)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=294 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 6, 16, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_295 (hc : ¬ (16 ∣ 295)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=295 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 17, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_296 (hc : ¬ (16 ∣ 296)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=296 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 10, 14, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_297 (hc : ¬ (16 ∣ 297)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=297 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 9, 14, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_298 (hc : ¬ (16 ∣ 298)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=298 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 17, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_299 (hc : ¬ (16 ∣ 299)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=299 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 17, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_300 (hc : ¬ (16 ∣ 300)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=300 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 17, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩

private theorem block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) (h0 : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_151 h0
  · exact exists_152 h0
  · exact exists_153 h0
  · exact exists_154 h0
  · exact exists_155 h0
  · exact exists_156 h0
  · exact exists_157 h0
  · exact exists_158 h0
  · exact exists_159 h0
  · exact exists_160 h0
  · exact exists_161 h0
  · exact exists_162 h0
  · exact exists_163 h0
  · exact exists_164 h0
  · exact exists_165 h0
  · exact exists_166 h0
  · exact exists_167 h0
  · exact exists_168 h0
  · exact exists_169 h0
  · exact exists_170 h0
  · exact exists_171 h0
  · exact exists_172 h0
  · exact exists_173 h0
  · exact exists_174 h0
  · exact exists_175 h0
private theorem block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) (h0 : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_176 h0
  · exact exists_177 h0
  · exact exists_178 h0
  · exact exists_179 h0
  · exact exists_180 h0
  · exact exists_181 h0
  · exact exists_182 h0
  · exact exists_183 h0
  · exact exists_184 h0
  · exact exists_185 h0
  · exact exists_186 h0
  · exact exists_187 h0
  · exact exists_188 h0
  · exact exists_189 h0
  · exact exists_190 h0
  · exact exists_191 h0
  · exact exists_192 h0
  · exact exists_193 h0
  · exact exists_194 h0
  · exact exists_195 h0
  · exact exists_196 h0
  · exact exists_197 h0
  · exact exists_198 h0
  · exact exists_199 h0
  · exact exists_200 h0
private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (h0 : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_201 h0
  · exact exists_202 h0
  · exact exists_203 h0
  · exact exists_204 h0
  · exact exists_205 h0
  · exact exists_206 h0
  · exact exists_207 h0
  · exact exists_208 h0
  · exact exists_209 h0
  · exact exists_210 h0
  · exact exists_211 h0
  · exact exists_212 h0
  · exact exists_213 h0
  · exact exists_214 h0
  · exact exists_215 h0
  · exact exists_216 h0
  · exact exists_217 h0
  · exact exists_218 h0
  · exact exists_219 h0
  · exact exists_220 h0
  · exact exists_221 h0
  · exact exists_222 h0
  · exact exists_223 h0
  · exact exists_224 h0
  · exact exists_225 h0
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (h0 : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_226 h0
  · exact exists_227 h0
  · exact exists_228 h0
  · exact exists_229 h0
  · exact exists_230 h0
  · exact exists_231 h0
  · exact exists_232 h0
  · exact exists_233 h0
  · exact exists_234 h0
  · exact exists_235 h0
  · exact exists_236 h0
  · exact exists_237 h0
  · exact exists_238 h0
  · exact exists_239 h0
  · exact exists_240 h0
  · exact exists_241 h0
  · exact exists_242 h0
  · exact exists_243 h0
  · exact exists_244 h0
  · exact exists_245 h0
  · exact exists_246 h0
  · exact exists_247 h0
  · exact exists_248 h0
  · exact exists_249 h0
  · exact exists_250 h0
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (h0 : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_251 h0
  · exact exists_252 h0
  · exact exists_253 h0
  · exact exists_254 h0
  · exact exists_255 h0
  · exact exists_256 h0
  · exact exists_257 h0
  · exact exists_258 h0
  · exact exists_259 h0
  · exact exists_260 h0
  · exact exists_261 h0
  · exact exists_262 h0
  · exact exists_263 h0
  · exact exists_264 h0
  · exact exists_265 h0
  · exact exists_266 h0
  · exact exists_267 h0
  · exact exists_268 h0
  · exact exists_269 h0
  · exact exists_270 h0
  · exact exists_271 h0
  · exact exists_272 h0
  · exact exists_273 h0
  · exact exists_274 h0
  · exact exists_275 h0
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (h0 : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_276 h0
  · exact exists_277 h0
  · exact exists_278 h0
  · exact exists_279 h0
  · exact exists_280 h0
  · exact exists_281 h0
  · exact exists_282 h0
  · exact exists_283 h0
  · exact exists_284 h0
  · exact exists_285 h0
  · exact exists_286 h0
  · exact exists_287 h0
  · exact exists_288 h0
  · exact exists_289 h0
  · exact exists_290 h0
  · exact exists_291 h0
  · exact exists_292 h0
  · exact exists_293 h0
  · exact exists_294 h0
  · exact exists_295 h0
  · exact exists_296 h0
  · exact exists_297 h0
  · exact exists_298 h0
  · exact exists_299 h0
  · exact exists_300 h0

private theorem of_range (n : ℕ) (hlo : 151 ≤ n) (hN : n ≤ 300) (h0 : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  rcases Nat.lt_or_ge n 176 with h176 | h176
  · exact block_151_175 n hlo (Nat.lt_succ_iff.mp h176) h0
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact block_176_200 n h176 (Nat.lt_succ_iff.mp h201) h0
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact block_201_225 n h201 (Nat.lt_succ_iff.mp h226) h0
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact block_226_250 n h226 (Nat.lt_succ_iff.mp h251) h0
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact block_251_275 n h251 (Nat.lt_succ_iff.mp h276) h0
  exact block_276_300 n h276 hN h0

def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 300 → ¬ (16 ∣ n) → ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y)

def H2 : Prop := ∀ n : ℕ, 300 < n → ¬ (16 ∣ n) → ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 151 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a300139_R2_H3_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a300139_R2_H3_R1_H2_R1
