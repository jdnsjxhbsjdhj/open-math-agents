import OMAReductions.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a047160.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4250 (cases in [4101, 4250]). -/

namespace OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4101 : ∃ m : ℕ, m ≤ 4101 ∧ (4101 - m).Prime ∧ (4101 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4102 : ∃ m : ℕ, m ≤ 4102 ∧ (4102 - m).Prime ∧ (4102 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4103 : ∃ m : ℕ, m ≤ 4103 ∧ (4103 - m).Prime ∧ (4103 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4104 : ∃ m : ℕ, m ≤ 4104 ∧ (4104 - m).Prime ∧ (4104 + m).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4105 : ∃ m : ℕ, m ≤ 4105 ∧ (4105 - m).Prime ∧ (4105 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4106 : ∃ m : ℕ, m ≤ 4106 ∧ (4106 - m).Prime ∧ (4106 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4107 : ∃ m : ℕ, m ≤ 4107 ∧ (4107 - m).Prime ∧ (4107 + m).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4108 : ∃ m : ℕ, m ≤ 4108 ∧ (4108 - m).Prime ∧ (4108 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4109 : ∃ m : ℕ, m ≤ 4109 ∧ (4109 - m).Prime ∧ (4109 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4110 : ∃ m : ℕ, m ≤ 4110 ∧ (4110 - m).Prime ∧ (4110 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4111 : ∃ m : ℕ, m ≤ 4111 ∧ (4111 - m).Prime ∧ (4111 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4112 : ∃ m : ℕ, m ≤ 4112 ∧ (4112 - m).Prime ∧ (4112 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4113 : ∃ m : ℕ, m ≤ 4113 ∧ (4113 - m).Prime ∧ (4113 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4114 : ∃ m : ℕ, m ≤ 4114 ∧ (4114 - m).Prime ∧ (4114 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4115 : ∃ m : ℕ, m ≤ 4115 ∧ (4115 - m).Prime ∧ (4115 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4116 : ∃ m : ℕ, m ≤ 4116 ∧ (4116 - m).Prime ∧ (4116 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4117 : ∃ m : ℕ, m ≤ 4117 ∧ (4117 - m).Prime ∧ (4117 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4118 : ∃ m : ℕ, m ≤ 4118 ∧ (4118 - m).Prime ∧ (4118 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4119 : ∃ m : ℕ, m ≤ 4119 ∧ (4119 - m).Prime ∧ (4119 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4120 : ∃ m : ℕ, m ≤ 4120 ∧ (4120 - m).Prime ∧ (4120 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4121 : ∃ m : ℕ, m ≤ 4121 ∧ (4121 - m).Prime ∧ (4121 + m).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4122 : ∃ m : ℕ, m ≤ 4122 ∧ (4122 - m).Prime ∧ (4122 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4123 : ∃ m : ℕ, m ≤ 4123 ∧ (4123 - m).Prime ∧ (4123 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4124 : ∃ m : ℕ, m ≤ 4124 ∧ (4124 - m).Prime ∧ (4124 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4125 : ∃ m : ℕ, m ≤ 4125 ∧ (4125 - m).Prime ∧ (4125 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4126 : ∃ m : ℕ, m ≤ 4126 ∧ (4126 - m).Prime ∧ (4126 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4127 : ∃ m : ℕ, m ≤ 4127 ∧ (4127 - m).Prime ∧ (4127 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4128 : ∃ m : ℕ, m ≤ 4128 ∧ (4128 - m).Prime ∧ (4128 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4129 : ∃ m : ℕ, m ≤ 4129 ∧ (4129 - m).Prime ∧ (4129 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4130 : ∃ m : ℕ, m ≤ 4130 ∧ (4130 - m).Prime ∧ (4130 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4131 : ∃ m : ℕ, m ≤ 4131 ∧ (4131 - m).Prime ∧ (4131 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4132 : ∃ m : ℕ, m ≤ 4132 ∧ (4132 - m).Prime ∧ (4132 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4133 : ∃ m : ℕ, m ≤ 4133 ∧ (4133 - m).Prime ∧ (4133 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4134 : ∃ m : ℕ, m ≤ 4134 ∧ (4134 - m).Prime ∧ (4134 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4135 : ∃ m : ℕ, m ≤ 4135 ∧ (4135 - m).Prime ∧ (4135 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4136 : ∃ m : ℕ, m ≤ 4136 ∧ (4136 - m).Prime ∧ (4136 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4137 : ∃ m : ℕ, m ≤ 4137 ∧ (4137 - m).Prime ∧ (4137 + m).Prime :=
  ⟨64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4138 : ∃ m : ℕ, m ≤ 4138 ∧ (4138 - m).Prime ∧ (4138 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4139 : ∃ m : ℕ, m ≤ 4139 ∧ (4139 - m).Prime ∧ (4139 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4140 : ∃ m : ℕ, m ≤ 4140 ∧ (4140 - m).Prime ∧ (4140 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4141 : ∃ m : ℕ, m ≤ 4141 ∧ (4141 - m).Prime ∧ (4141 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4142 : ∃ m : ℕ, m ≤ 4142 ∧ (4142 - m).Prime ∧ (4142 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4143 : ∃ m : ℕ, m ≤ 4143 ∧ (4143 - m).Prime ∧ (4143 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4144 : ∃ m : ℕ, m ≤ 4144 ∧ (4144 - m).Prime ∧ (4144 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4145 : ∃ m : ℕ, m ≤ 4145 ∧ (4145 - m).Prime ∧ (4145 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4146 : ∃ m : ℕ, m ≤ 4146 ∧ (4146 - m).Prime ∧ (4146 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4147 : ∃ m : ℕ, m ≤ 4147 ∧ (4147 - m).Prime ∧ (4147 + m).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4148 : ∃ m : ℕ, m ≤ 4148 ∧ (4148 - m).Prime ∧ (4148 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4149 : ∃ m : ℕ, m ≤ 4149 ∧ (4149 - m).Prime ∧ (4149 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4150 : ∃ m : ℕ, m ≤ 4150 ∧ (4150 - m).Prime ∧ (4150 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4151 : ∃ m : ℕ, m ≤ 4151 ∧ (4151 - m).Prime ∧ (4151 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4152 : ∃ m : ℕ, m ≤ 4152 ∧ (4152 - m).Prime ∧ (4152 + m).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4153 : ∃ m : ℕ, m ≤ 4153 ∧ (4153 - m).Prime ∧ (4153 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4154 : ∃ m : ℕ, m ≤ 4154 ∧ (4154 - m).Prime ∧ (4154 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4155 : ∃ m : ℕ, m ≤ 4155 ∧ (4155 - m).Prime ∧ (4155 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4156 : ∃ m : ℕ, m ≤ 4156 ∧ (4156 - m).Prime ∧ (4156 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4157 : ∃ m : ℕ, m ≤ 4157 ∧ (4157 - m).Prime ∧ (4157 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4158 : ∃ m : ℕ, m ≤ 4158 ∧ (4158 - m).Prime ∧ (4158 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4159 : ∃ m : ℕ, m ≤ 4159 ∧ (4159 - m).Prime ∧ (4159 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4160 : ∃ m : ℕ, m ≤ 4160 ∧ (4160 - m).Prime ∧ (4160 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4161 : ∃ m : ℕ, m ≤ 4161 ∧ (4161 - m).Prime ∧ (4161 + m).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4162 : ∃ m : ℕ, m ≤ 4162 ∧ (4162 - m).Prime ∧ (4162 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4163 : ∃ m : ℕ, m ≤ 4163 ∧ (4163 - m).Prime ∧ (4163 + m).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4164 : ∃ m : ℕ, m ≤ 4164 ∧ (4164 - m).Prime ∧ (4164 + m).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4165 : ∃ m : ℕ, m ≤ 4165 ∧ (4165 - m).Prime ∧ (4165 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4166 : ∃ m : ℕ, m ≤ 4166 ∧ (4166 - m).Prime ∧ (4166 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4167 : ∃ m : ℕ, m ≤ 4167 ∧ (4167 - m).Prime ∧ (4167 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4168 : ∃ m : ℕ, m ≤ 4168 ∧ (4168 - m).Prime ∧ (4168 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4169 : ∃ m : ℕ, m ≤ 4169 ∧ (4169 - m).Prime ∧ (4169 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4170 : ∃ m : ℕ, m ≤ 4170 ∧ (4170 - m).Prime ∧ (4170 + m).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4171 : ∃ m : ℕ, m ≤ 4171 ∧ (4171 - m).Prime ∧ (4171 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4172 : ∃ m : ℕ, m ≤ 4172 ∧ (4172 - m).Prime ∧ (4172 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4173 : ∃ m : ℕ, m ≤ 4173 ∧ (4173 - m).Prime ∧ (4173 + m).Prime :=
  ⟨44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4174 : ∃ m : ℕ, m ≤ 4174 ∧ (4174 - m).Prime ∧ (4174 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4175 : ∃ m : ℕ, m ≤ 4175 ∧ (4175 - m).Prime ∧ (4175 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4176 : ∃ m : ℕ, m ≤ 4176 ∧ (4176 - m).Prime ∧ (4176 + m).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4177 : ∃ m : ℕ, m ≤ 4177 ∧ (4177 - m).Prime ∧ (4177 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4178 : ∃ m : ℕ, m ≤ 4178 ∧ (4178 - m).Prime ∧ (4178 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4179 : ∃ m : ℕ, m ≤ 4179 ∧ (4179 - m).Prime ∧ (4179 + m).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4180 : ∃ m : ℕ, m ≤ 4180 ∧ (4180 - m).Prime ∧ (4180 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4181 : ∃ m : ℕ, m ≤ 4181 ∧ (4181 - m).Prime ∧ (4181 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4182 : ∃ m : ℕ, m ≤ 4182 ∧ (4182 - m).Prime ∧ (4182 + m).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4183 : ∃ m : ℕ, m ≤ 4183 ∧ (4183 - m).Prime ∧ (4183 + m).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4184 : ∃ m : ℕ, m ≤ 4184 ∧ (4184 - m).Prime ∧ (4184 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4185 : ∃ m : ℕ, m ≤ 4185 ∧ (4185 - m).Prime ∧ (4185 + m).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4186 : ∃ m : ℕ, m ≤ 4186 ∧ (4186 - m).Prime ∧ (4186 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4187 : ∃ m : ℕ, m ≤ 4187 ∧ (4187 - m).Prime ∧ (4187 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4188 : ∃ m : ℕ, m ≤ 4188 ∧ (4188 - m).Prime ∧ (4188 + m).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4189 : ∃ m : ℕ, m ≤ 4189 ∧ (4189 - m).Prime ∧ (4189 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4190 : ∃ m : ℕ, m ≤ 4190 ∧ (4190 - m).Prime ∧ (4190 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4191 : ∃ m : ℕ, m ≤ 4191 ∧ (4191 - m).Prime ∧ (4191 + m).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4192 : ∃ m : ℕ, m ≤ 4192 ∧ (4192 - m).Prime ∧ (4192 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4193 : ∃ m : ℕ, m ≤ 4193 ∧ (4193 - m).Prime ∧ (4193 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4194 : ∃ m : ℕ, m ≤ 4194 ∧ (4194 - m).Prime ∧ (4194 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4195 : ∃ m : ℕ, m ≤ 4195 ∧ (4195 - m).Prime ∧ (4195 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4196 : ∃ m : ℕ, m ≤ 4196 ∧ (4196 - m).Prime ∧ (4196 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4197 : ∃ m : ℕ, m ≤ 4197 ∧ (4197 - m).Prime ∧ (4197 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4198 : ∃ m : ℕ, m ≤ 4198 ∧ (4198 - m).Prime ∧ (4198 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4199 : ∃ m : ℕ, m ≤ 4199 ∧ (4199 - m).Prime ∧ (4199 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4200 : ∃ m : ℕ, m ≤ 4200 ∧ (4200 - m).Prime ∧ (4200 + m).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4201 : ∃ m : ℕ, m ≤ 4201 ∧ (4201 - m).Prime ∧ (4201 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4202 : ∃ m : ℕ, m ≤ 4202 ∧ (4202 - m).Prime ∧ (4202 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4203 : ∃ m : ℕ, m ≤ 4203 ∧ (4203 - m).Prime ∧ (4203 + m).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4204 : ∃ m : ℕ, m ≤ 4204 ∧ (4204 - m).Prime ∧ (4204 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4205 : ∃ m : ℕ, m ≤ 4205 ∧ (4205 - m).Prime ∧ (4205 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4206 : ∃ m : ℕ, m ≤ 4206 ∧ (4206 - m).Prime ∧ (4206 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4207 : ∃ m : ℕ, m ≤ 4207 ∧ (4207 - m).Prime ∧ (4207 + m).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4208 : ∃ m : ℕ, m ≤ 4208 ∧ (4208 - m).Prime ∧ (4208 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4209 : ∃ m : ℕ, m ≤ 4209 ∧ (4209 - m).Prime ∧ (4209 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4210 : ∃ m : ℕ, m ≤ 4210 ∧ (4210 - m).Prime ∧ (4210 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4211 : ∃ m : ℕ, m ≤ 4211 ∧ (4211 - m).Prime ∧ (4211 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4212 : ∃ m : ℕ, m ≤ 4212 ∧ (4212 - m).Prime ∧ (4212 + m).Prime :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4213 : ∃ m : ℕ, m ≤ 4213 ∧ (4213 - m).Prime ∧ (4213 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4214 : ∃ m : ℕ, m ≤ 4214 ∧ (4214 - m).Prime ∧ (4214 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4215 : ∃ m : ℕ, m ≤ 4215 ∧ (4215 - m).Prime ∧ (4215 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4216 : ∃ m : ℕ, m ≤ 4216 ∧ (4216 - m).Prime ∧ (4216 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4217 : ∃ m : ℕ, m ≤ 4217 ∧ (4217 - m).Prime ∧ (4217 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4218 : ∃ m : ℕ, m ≤ 4218 ∧ (4218 - m).Prime ∧ (4218 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4219 : ∃ m : ℕ, m ≤ 4219 ∧ (4219 - m).Prime ∧ (4219 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4220 : ∃ m : ℕ, m ≤ 4220 ∧ (4220 - m).Prime ∧ (4220 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4221 : ∃ m : ℕ, m ≤ 4221 ∧ (4221 - m).Prime ∧ (4221 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4222 : ∃ m : ℕ, m ≤ 4222 ∧ (4222 - m).Prime ∧ (4222 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4223 : ∃ m : ℕ, m ≤ 4223 ∧ (4223 - m).Prime ∧ (4223 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4224 : ∃ m : ℕ, m ≤ 4224 ∧ (4224 - m).Prime ∧ (4224 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4225 : ∃ m : ℕ, m ≤ 4225 ∧ (4225 - m).Prime ∧ (4225 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4226 : ∃ m : ℕ, m ≤ 4226 ∧ (4226 - m).Prime ∧ (4226 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4227 : ∃ m : ℕ, m ≤ 4227 ∧ (4227 - m).Prime ∧ (4227 + m).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4228 : ∃ m : ℕ, m ≤ 4228 ∧ (4228 - m).Prime ∧ (4228 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4229 : ∃ m : ℕ, m ≤ 4229 ∧ (4229 - m).Prime ∧ (4229 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4230 : ∃ m : ℕ, m ≤ 4230 ∧ (4230 - m).Prime ∧ (4230 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4231 : ∃ m : ℕ, m ≤ 4231 ∧ (4231 - m).Prime ∧ (4231 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4232 : ∃ m : ℕ, m ≤ 4232 ∧ (4232 - m).Prime ∧ (4232 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4233 : ∃ m : ℕ, m ≤ 4233 ∧ (4233 - m).Prime ∧ (4233 + m).Prime :=
  ⟨56, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4234 : ∃ m : ℕ, m ≤ 4234 ∧ (4234 - m).Prime ∧ (4234 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4235 : ∃ m : ℕ, m ≤ 4235 ∧ (4235 - m).Prime ∧ (4235 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4236 : ∃ m : ℕ, m ≤ 4236 ∧ (4236 - m).Prime ∧ (4236 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4237 : ∃ m : ℕ, m ≤ 4237 ∧ (4237 - m).Prime ∧ (4237 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4238 : ∃ m : ℕ, m ≤ 4238 ∧ (4238 - m).Prime ∧ (4238 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4239 : ∃ m : ℕ, m ≤ 4239 ∧ (4239 - m).Prime ∧ (4239 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4240 : ∃ m : ℕ, m ≤ 4240 ∧ (4240 - m).Prime ∧ (4240 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4241 : ∃ m : ℕ, m ≤ 4241 ∧ (4241 - m).Prime ∧ (4241 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4242 : ∃ m : ℕ, m ≤ 4242 ∧ (4242 - m).Prime ∧ (4242 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4243 : ∃ m : ℕ, m ≤ 4243 ∧ (4243 - m).Prime ∧ (4243 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4244 : ∃ m : ℕ, m ≤ 4244 ∧ (4244 - m).Prime ∧ (4244 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4245 : ∃ m : ℕ, m ≤ 4245 ∧ (4245 - m).Prime ∧ (4245 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4246 : ∃ m : ℕ, m ≤ 4246 ∧ (4246 - m).Prime ∧ (4246 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4247 : ∃ m : ℕ, m ≤ 4247 ∧ (4247 - m).Prime ∧ (4247 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4248 : ∃ m : ℕ, m ≤ 4248 ∧ (4248 - m).Prime ∧ (4248 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4249 : ∃ m : ℕ, m ≤ 4249 ∧ (4249 - m).Prime ∧ (4249 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4250 : ∃ m : ℕ, m ≤ 4250 ∧ (4250 - m).Prime ∧ (4250 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩

private theorem block_4101_4125 (n : ℕ) (hlo : 4101 ≤ n) (hhi : n ≤ 4125) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4101
  · exact exists_4102
  · exact exists_4103
  · exact exists_4104
  · exact exists_4105
  · exact exists_4106
  · exact exists_4107
  · exact exists_4108
  · exact exists_4109
  · exact exists_4110
  · exact exists_4111
  · exact exists_4112
  · exact exists_4113
  · exact exists_4114
  · exact exists_4115
  · exact exists_4116
  · exact exists_4117
  · exact exists_4118
  · exact exists_4119
  · exact exists_4120
  · exact exists_4121
  · exact exists_4122
  · exact exists_4123
  · exact exists_4124
  · exact exists_4125
private theorem block_4126_4150 (n : ℕ) (hlo : 4126 ≤ n) (hhi : n ≤ 4150) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4146
  · exact exists_4147
  · exact exists_4148
  · exact exists_4149
  · exact exists_4150
private theorem block_4151_4175 (n : ℕ) (hlo : 4151 ≤ n) (hhi : n ≤ 4175) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4171
  · exact exists_4172
  · exact exists_4173
  · exact exists_4174
  · exact exists_4175
private theorem block_4176_4200 (n : ℕ) (hlo : 4176 ≤ n) (hhi : n ≤ 4200) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4196
  · exact exists_4197
  · exact exists_4198
  · exact exists_4199
  · exact exists_4200
private theorem block_4201_4225 (n : ℕ) (hlo : 4201 ≤ n) (hhi : n ≤ 4225) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4221
  · exact exists_4222
  · exact exists_4223
  · exact exists_4224
  · exact exists_4225
private theorem block_4226_4250 (n : ℕ) (hlo : 4226 ≤ n) (hhi : n ≤ 4250) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4246
  · exact exists_4247
  · exact exists_4248
  · exact exists_4249
  · exact exists_4250

private theorem of_range (n : ℕ) (hlo : 4101 ≤ n) (hN : n ≤ 4250) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  rcases Nat.lt_or_ge n 4126 with h4126 | h4126
  · exact block_4101_4125 n hlo (Nat.lt_succ_iff.mp h4126)
  rcases Nat.lt_or_ge n 4151 with h4151 | h4151
  · exact block_4126_4150 n h4126 (Nat.lt_succ_iff.mp h4151)
  rcases Nat.lt_or_ge n 4176 with h4176 | h4176
  · exact block_4151_4175 n h4151 (Nat.lt_succ_iff.mp h4176)
  rcases Nat.lt_or_ge n 4201 with h4201 | h4201
  · exact block_4176_4200 n h4176 (Nat.lt_succ_iff.mp h4201)
  rcases Nat.lt_or_ge n 4226 with h4226 | h4226
  · exact block_4201_4225 n h4201 (Nat.lt_succ_iff.mp h4226)
  exact block_4226_4250 n h4226 hN

def H1 : Prop := ∀ n : ℕ, 4100 < n → n ≤ 4250 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

def H2 : Prop := ∀ n : ℕ, 4250 < n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4101 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4250
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
