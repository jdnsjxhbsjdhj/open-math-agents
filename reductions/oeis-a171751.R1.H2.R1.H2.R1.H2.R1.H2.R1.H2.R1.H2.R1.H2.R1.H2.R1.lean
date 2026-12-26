import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4270 (cases in [4121, 4270]). -/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4121 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4121 ∧ (4121 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4122 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4122 ∧ (4122 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4123 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4123 ∧ (4123 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4124 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4124 ∧ (4124 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4125 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4125 ∧ (4125 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4126 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4126 ∧ (4126 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4127 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4127 ∧ (4127 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4128 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4128 ∧ (4128 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4129 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4129 ∧ (4129 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4130 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4130 ∧ (4130 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4131 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4131 ∧ (4131 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4132 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4132 ∧ (4132 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4133 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4133 ∧ (4133 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4134 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4134 ∧ (4134 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4135 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4135 ∧ (4135 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4136 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4136 ∧ (4136 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4137 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4137 ∧ (4137 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4138 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4138 ∧ (4138 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4139 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4139 ∧ (4139 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4140 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4140 ∧ (4140 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4141 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4141 ∧ (4141 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4142 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4142 ∧ (4142 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4143 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4143 ∧ (4143 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4144 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4144 ∧ (4144 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4145 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4145 ∧ (4145 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4146 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4146 ∧ (4146 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4147 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4147 ∧ (4147 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4148 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4148 ∧ (4148 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4149 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4149 ∧ (4149 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4150 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4150 ∧ (4150 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4151 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4151 ∧ (4151 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4152 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4152 ∧ (4152 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4153 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4153 ∧ (4153 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4154 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4154 ∧ (4154 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4155 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4155 ∧ (4155 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4156 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4156 ∧ (4156 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4157 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4157 ∧ (4157 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4158 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4158 ∧ (4158 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4159 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4159 ∧ (4159 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4160 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4160 ∧ (4160 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4161 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4161 ∧ (4161 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4162 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4162 ∧ (4162 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4163 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4163 ∧ (4163 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4164 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4164 ∧ (4164 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4165 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4165 ∧ (4165 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4166 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4166 ∧ (4166 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4167 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4167 ∧ (4167 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4168 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4168 ∧ (4168 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4169 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4169 ∧ (4169 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4170 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4170 ∧ (4170 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4171 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4171 ∧ (4171 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4172 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4172 ∧ (4172 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4173 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4173 ∧ (4173 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4174 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4174 ∧ (4174 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4175 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4175 ∧ (4175 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4176 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4176 ∧ (4176 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4177 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4177 ∧ (4177 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4178 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4178 ∧ (4178 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4179 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4179 ∧ (4179 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4180 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4180 ∧ (4180 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4181 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4181 ∧ (4181 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4182 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4182 ∧ (4182 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4183 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4183 ∧ (4183 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4184 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4184 ∧ (4184 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4185 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4185 ∧ (4185 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4186 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4186 ∧ (4186 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4187 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4187 ∧ (4187 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4188 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4188 ∧ (4188 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4189 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4189 ∧ (4189 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4190 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4190 ∧ (4190 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4191 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4191 ∧ (4191 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4192 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4192 ∧ (4192 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4193 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4193 ∧ (4193 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4194 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4194 ∧ (4194 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4195 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4195 ∧ (4195 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4196 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4196 ∧ (4196 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4197 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4197 ∧ (4197 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4198 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4198 ∧ (4198 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4199 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4199 ∧ (4199 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4200 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4200 ∧ (4200 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4201 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4201 ∧ (4201 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4202 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4202 ∧ (4202 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4203 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4203 ∧ (4203 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4204 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4204 ∧ (4204 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4205 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4205 ∧ (4205 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4206 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4206 ∧ (4206 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4207 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4207 ∧ (4207 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4208 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4208 ∧ (4208 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4209 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4209 ∧ (4209 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4210 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4210 ∧ (4210 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4211 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4211 ∧ (4211 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4212 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4212 ∧ (4212 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4213 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4213 ∧ (4213 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4214 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4214 ∧ (4214 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4215 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4215 ∧ (4215 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4216 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4216 ∧ (4216 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4217 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4217 ∧ (4217 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4218 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4218 ∧ (4218 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4219 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4219 ∧ (4219 * k + 1).Prime :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4220 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4220 ∧ (4220 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4221 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4221 ∧ (4221 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4222 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4222 ∧ (4222 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4223 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4223 ∧ (4223 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4224 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4224 ∧ (4224 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4225 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4225 ∧ (4225 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4226 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4226 ∧ (4226 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4227 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4227 ∧ (4227 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4228 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4228 ∧ (4228 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4229 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4229 ∧ (4229 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4230 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4230 ∧ (4230 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4231 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4231 ∧ (4231 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4232 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4232 ∧ (4232 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4233 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4233 ∧ (4233 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4234 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4234 ∧ (4234 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4235 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4235 ∧ (4235 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4236 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4236 ∧ (4236 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4237 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4237 ∧ (4237 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4238 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4238 ∧ (4238 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4239 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4239 ∧ (4239 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4240 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4240 ∧ (4240 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4241 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4241 ∧ (4241 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4242 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4242 ∧ (4242 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4243 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4243 ∧ (4243 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4244 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4244 ∧ (4244 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4245 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4245 ∧ (4245 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4246 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4246 ∧ (4246 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4247 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4247 ∧ (4247 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4248 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4248 ∧ (4248 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4249 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4249 ∧ (4249 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4250 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4250 ∧ (4250 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4251 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4251 ∧ (4251 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4252 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4252 ∧ (4252 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4253 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4253 ∧ (4253 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4254 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4254 ∧ (4254 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4255 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4255 ∧ (4255 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4256 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4256 ∧ (4256 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4257 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4257 ∧ (4257 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4258 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4258 ∧ (4258 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4259 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4259 ∧ (4259 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4260 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4260 ∧ (4260 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4261 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4261 ∧ (4261 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4262 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4262 ∧ (4262 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4263 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4263 ∧ (4263 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4264 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4264 ∧ (4264 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4265 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4265 ∧ (4265 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4266 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4266 ∧ (4266 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4267 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4267 ∧ (4267 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4268 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4268 ∧ (4268 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4269 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4269 ∧ (4269 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4270 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4270 ∧ (4270 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩

private theorem block_4121_4145 (n : ℕ) (hlo : 4121 ≤ n) (hhi : n ≤ 4145) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4121
  · exact exists_4122
  · exact exists_4123
  · exact exists_4124
  · exact exists_4125
  · exact exists_4126
  · exact exists_4127
  · exact exists_4128
  · exact exists_4129
  · exact exists_4130
  · exact exists_4131
  · exact exists_4132
  · exact exists_4133
  · exact exists_4134
  · exact exists_4135
  · exact exists_4136
  · exact exists_4137
  · exact exists_4138
  · exact exists_4139
  · exact exists_4140
  · exact exists_4141
  · exact exists_4142
  · exact exists_4143
  · exact exists_4144
  · exact exists_4145
private theorem block_4146_4170 (n : ℕ) (hlo : 4146 ≤ n) (hhi : n ≤ 4170) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4146
  · exact exists_4147
  · exact exists_4148
  · exact exists_4149
  · exact exists_4150
  · exact exists_4151
  · exact exists_4152
  · exact exists_4153
  · exact exists_4154
  · exact exists_4155
  · exact exists_4156
  · exact exists_4157
  · exact exists_4158
  · exact exists_4159
  · exact exists_4160
  · exact exists_4161
  · exact exists_4162
  · exact exists_4163
  · exact exists_4164
  · exact exists_4165
  · exact exists_4166
  · exact exists_4167
  · exact exists_4168
  · exact exists_4169
  · exact exists_4170
private theorem block_4171_4195 (n : ℕ) (hlo : 4171 ≤ n) (hhi : n ≤ 4195) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4171
  · exact exists_4172
  · exact exists_4173
  · exact exists_4174
  · exact exists_4175
  · exact exists_4176
  · exact exists_4177
  · exact exists_4178
  · exact exists_4179
  · exact exists_4180
  · exact exists_4181
  · exact exists_4182
  · exact exists_4183
  · exact exists_4184
  · exact exists_4185
  · exact exists_4186
  · exact exists_4187
  · exact exists_4188
  · exact exists_4189
  · exact exists_4190
  · exact exists_4191
  · exact exists_4192
  · exact exists_4193
  · exact exists_4194
  · exact exists_4195
private theorem block_4196_4220 (n : ℕ) (hlo : 4196 ≤ n) (hhi : n ≤ 4220) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4196
  · exact exists_4197
  · exact exists_4198
  · exact exists_4199
  · exact exists_4200
  · exact exists_4201
  · exact exists_4202
  · exact exists_4203
  · exact exists_4204
  · exact exists_4205
  · exact exists_4206
  · exact exists_4207
  · exact exists_4208
  · exact exists_4209
  · exact exists_4210
  · exact exists_4211
  · exact exists_4212
  · exact exists_4213
  · exact exists_4214
  · exact exists_4215
  · exact exists_4216
  · exact exists_4217
  · exact exists_4218
  · exact exists_4219
  · exact exists_4220
private theorem block_4221_4245 (n : ℕ) (hlo : 4221 ≤ n) (hhi : n ≤ 4245) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4221
  · exact exists_4222
  · exact exists_4223
  · exact exists_4224
  · exact exists_4225
  · exact exists_4226
  · exact exists_4227
  · exact exists_4228
  · exact exists_4229
  · exact exists_4230
  · exact exists_4231
  · exact exists_4232
  · exact exists_4233
  · exact exists_4234
  · exact exists_4235
  · exact exists_4236
  · exact exists_4237
  · exact exists_4238
  · exact exists_4239
  · exact exists_4240
  · exact exists_4241
  · exact exists_4242
  · exact exists_4243
  · exact exists_4244
  · exact exists_4245
private theorem block_4246_4270 (n : ℕ) (hlo : 4246 ≤ n) (hhi : n ≤ 4270) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4246
  · exact exists_4247
  · exact exists_4248
  · exact exists_4249
  · exact exists_4250
  · exact exists_4251
  · exact exists_4252
  · exact exists_4253
  · exact exists_4254
  · exact exists_4255
  · exact exists_4256
  · exact exists_4257
  · exact exists_4258
  · exact exists_4259
  · exact exists_4260
  · exact exists_4261
  · exact exists_4262
  · exact exists_4263
  · exact exists_4264
  · exact exists_4265
  · exact exists_4266
  · exact exists_4267
  · exact exists_4268
  · exact exists_4269
  · exact exists_4270

private theorem of_range (n : ℕ) (hlo : 4121 ≤ n) (hN : n ≤ 4270) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 4146 with h4146 | h4146
  · exact block_4121_4145 n hlo (Nat.lt_succ_iff.mp h4146)
  rcases Nat.lt_or_ge n 4171 with h4171 | h4171
  · exact block_4146_4170 n h4146 (Nat.lt_succ_iff.mp h4171)
  rcases Nat.lt_or_ge n 4196 with h4196 | h4196
  · exact block_4171_4195 n h4171 (Nat.lt_succ_iff.mp h4196)
  rcases Nat.lt_or_ge n 4221 with h4221 | h4221
  · exact block_4196_4220 n h4196 (Nat.lt_succ_iff.mp h4221)
  rcases Nat.lt_or_ge n 4246 with h4246 | h4246
  · exact block_4221_4245 n h4221 (Nat.lt_succ_iff.mp h4246)
  exact block_4246_4270 n h4246 hN

def H1 : Prop := ∀ n : ℕ, 4120 < n → n ≤ 4270 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 4270 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4121 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4270
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
