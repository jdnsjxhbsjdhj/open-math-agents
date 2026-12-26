import OMAReductions.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a047160.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4100 (cases in [3951, 4100]). -/

namespace OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3951 : ∃ m : ℕ, m ≤ 3951 ∧ (3951 - m).Prime ∧ (3951 + m).Prime :=
  ⟨62, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3952 : ∃ m : ℕ, m ≤ 3952 ∧ (3952 - m).Prime ∧ (3952 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3953 : ∃ m : ℕ, m ≤ 3953 ∧ (3953 - m).Prime ∧ (3953 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3954 : ∃ m : ℕ, m ≤ 3954 ∧ (3954 - m).Prime ∧ (3954 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3955 : ∃ m : ℕ, m ≤ 3955 ∧ (3955 - m).Prime ∧ (3955 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3956 : ∃ m : ℕ, m ≤ 3956 ∧ (3956 - m).Prime ∧ (3956 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3957 : ∃ m : ℕ, m ≤ 3957 ∧ (3957 - m).Prime ∧ (3957 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3958 : ∃ m : ℕ, m ≤ 3958 ∧ (3958 - m).Prime ∧ (3958 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3959 : ∃ m : ℕ, m ≤ 3959 ∧ (3959 - m).Prime ∧ (3959 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3960 : ∃ m : ℕ, m ≤ 3960 ∧ (3960 - m).Prime ∧ (3960 + m).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3961 : ∃ m : ℕ, m ≤ 3961 ∧ (3961 - m).Prime ∧ (3961 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3962 : ∃ m : ℕ, m ≤ 3962 ∧ (3962 - m).Prime ∧ (3962 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3963 : ∃ m : ℕ, m ≤ 3963 ∧ (3963 - m).Prime ∧ (3963 + m).Prime :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3964 : ∃ m : ℕ, m ≤ 3964 ∧ (3964 - m).Prime ∧ (3964 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3965 : ∃ m : ℕ, m ≤ 3965 ∧ (3965 - m).Prime ∧ (3965 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3966 : ∃ m : ℕ, m ≤ 3966 ∧ (3966 - m).Prime ∧ (3966 + m).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3967 : ∃ m : ℕ, m ≤ 3967 ∧ (3967 - m).Prime ∧ (3967 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3968 : ∃ m : ℕ, m ≤ 3968 ∧ (3968 - m).Prime ∧ (3968 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3969 : ∃ m : ℕ, m ≤ 3969 ∧ (3969 - m).Prime ∧ (3969 + m).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3970 : ∃ m : ℕ, m ≤ 3970 ∧ (3970 - m).Prime ∧ (3970 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3971 : ∃ m : ℕ, m ≤ 3971 ∧ (3971 - m).Prime ∧ (3971 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3972 : ∃ m : ℕ, m ≤ 3972 ∧ (3972 - m).Prime ∧ (3972 + m).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3973 : ∃ m : ℕ, m ≤ 3973 ∧ (3973 - m).Prime ∧ (3973 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3974 : ∃ m : ℕ, m ≤ 3974 ∧ (3974 - m).Prime ∧ (3974 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3975 : ∃ m : ℕ, m ≤ 3975 ∧ (3975 - m).Prime ∧ (3975 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3976 : ∃ m : ℕ, m ≤ 3976 ∧ (3976 - m).Prime ∧ (3976 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3977 : ∃ m : ℕ, m ≤ 3977 ∧ (3977 - m).Prime ∧ (3977 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3978 : ∃ m : ℕ, m ≤ 3978 ∧ (3978 - m).Prime ∧ (3978 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3979 : ∃ m : ℕ, m ≤ 3979 ∧ (3979 - m).Prime ∧ (3979 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3980 : ∃ m : ℕ, m ≤ 3980 ∧ (3980 - m).Prime ∧ (3980 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3981 : ∃ m : ℕ, m ≤ 3981 ∧ (3981 - m).Prime ∧ (3981 + m).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3982 : ∃ m : ℕ, m ≤ 3982 ∧ (3982 - m).Prime ∧ (3982 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3983 : ∃ m : ℕ, m ≤ 3983 ∧ (3983 - m).Prime ∧ (3983 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3984 : ∃ m : ℕ, m ≤ 3984 ∧ (3984 - m).Prime ∧ (3984 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3985 : ∃ m : ℕ, m ≤ 3985 ∧ (3985 - m).Prime ∧ (3985 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3986 : ∃ m : ℕ, m ≤ 3986 ∧ (3986 - m).Prime ∧ (3986 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3987 : ∃ m : ℕ, m ≤ 3987 ∧ (3987 - m).Prime ∧ (3987 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3988 : ∃ m : ℕ, m ≤ 3988 ∧ (3988 - m).Prime ∧ (3988 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3989 : ∃ m : ℕ, m ≤ 3989 ∧ (3989 - m).Prime ∧ (3989 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3990 : ∃ m : ℕ, m ≤ 3990 ∧ (3990 - m).Prime ∧ (3990 + m).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3991 : ∃ m : ℕ, m ≤ 3991 ∧ (3991 - m).Prime ∧ (3991 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3992 : ∃ m : ℕ, m ≤ 3992 ∧ (3992 - m).Prime ∧ (3992 + m).Prime :=
  ⟨81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3993 : ∃ m : ℕ, m ≤ 3993 ∧ (3993 - m).Prime ∧ (3993 + m).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3994 : ∃ m : ℕ, m ≤ 3994 ∧ (3994 - m).Prime ∧ (3994 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3995 : ∃ m : ℕ, m ≤ 3995 ∧ (3995 - m).Prime ∧ (3995 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3996 : ∃ m : ℕ, m ≤ 3996 ∧ (3996 - m).Prime ∧ (3996 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3997 : ∃ m : ℕ, m ≤ 3997 ∧ (3997 - m).Prime ∧ (3997 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3998 : ∃ m : ℕ, m ≤ 3998 ∧ (3998 - m).Prime ∧ (3998 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3999 : ∃ m : ℕ, m ≤ 3999 ∧ (3999 - m).Prime ∧ (3999 + m).Prime :=
  ⟨52, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4000 : ∃ m : ℕ, m ≤ 4000 ∧ (4000 - m).Prime ∧ (4000 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4001 : ∃ m : ℕ, m ≤ 4001 ∧ (4001 - m).Prime ∧ (4001 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4002 : ∃ m : ℕ, m ≤ 4002 ∧ (4002 - m).Prime ∧ (4002 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4003 : ∃ m : ℕ, m ≤ 4003 ∧ (4003 - m).Prime ∧ (4003 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4004 : ∃ m : ℕ, m ≤ 4004 ∧ (4004 - m).Prime ∧ (4004 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4005 : ∃ m : ℕ, m ≤ 4005 ∧ (4005 - m).Prime ∧ (4005 + m).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4006 : ∃ m : ℕ, m ≤ 4006 ∧ (4006 - m).Prime ∧ (4006 + m).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4007 : ∃ m : ℕ, m ≤ 4007 ∧ (4007 - m).Prime ∧ (4007 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4008 : ∃ m : ℕ, m ≤ 4008 ∧ (4008 - m).Prime ∧ (4008 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4009 : ∃ m : ℕ, m ≤ 4009 ∧ (4009 - m).Prime ∧ (4009 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4010 : ∃ m : ℕ, m ≤ 4010 ∧ (4010 - m).Prime ∧ (4010 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4011 : ∃ m : ℕ, m ≤ 4011 ∧ (4011 - m).Prime ∧ (4011 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4012 : ∃ m : ℕ, m ≤ 4012 ∧ (4012 - m).Prime ∧ (4012 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4013 : ∃ m : ℕ, m ≤ 4013 ∧ (4013 - m).Prime ∧ (4013 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4014 : ∃ m : ℕ, m ≤ 4014 ∧ (4014 - m).Prime ∧ (4014 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4015 : ∃ m : ℕ, m ≤ 4015 ∧ (4015 - m).Prime ∧ (4015 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4016 : ∃ m : ℕ, m ≤ 4016 ∧ (4016 - m).Prime ∧ (4016 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4017 : ∃ m : ℕ, m ≤ 4017 ∧ (4017 - m).Prime ∧ (4017 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4018 : ∃ m : ℕ, m ≤ 4018 ∧ (4018 - m).Prime ∧ (4018 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4019 : ∃ m : ℕ, m ≤ 4019 ∧ (4019 - m).Prime ∧ (4019 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4020 : ∃ m : ℕ, m ≤ 4020 ∧ (4020 - m).Prime ∧ (4020 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4021 : ∃ m : ℕ, m ≤ 4021 ∧ (4021 - m).Prime ∧ (4021 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4022 : ∃ m : ℕ, m ≤ 4022 ∧ (4022 - m).Prime ∧ (4022 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4023 : ∃ m : ℕ, m ≤ 4023 ∧ (4023 - m).Prime ∧ (4023 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4024 : ∃ m : ℕ, m ≤ 4024 ∧ (4024 - m).Prime ∧ (4024 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4025 : ∃ m : ℕ, m ≤ 4025 ∧ (4025 - m).Prime ∧ (4025 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4026 : ∃ m : ℕ, m ≤ 4026 ∧ (4026 - m).Prime ∧ (4026 + m).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4027 : ∃ m : ℕ, m ≤ 4027 ∧ (4027 - m).Prime ∧ (4027 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4028 : ∃ m : ℕ, m ≤ 4028 ∧ (4028 - m).Prime ∧ (4028 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4029 : ∃ m : ℕ, m ≤ 4029 ∧ (4029 - m).Prime ∧ (4029 + m).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4030 : ∃ m : ℕ, m ≤ 4030 ∧ (4030 - m).Prime ∧ (4030 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4031 : ∃ m : ℕ, m ≤ 4031 ∧ (4031 - m).Prime ∧ (4031 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4032 : ∃ m : ℕ, m ≤ 4032 ∧ (4032 - m).Prime ∧ (4032 + m).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4033 : ∃ m : ℕ, m ≤ 4033 ∧ (4033 - m).Prime ∧ (4033 + m).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4034 : ∃ m : ℕ, m ≤ 4034 ∧ (4034 - m).Prime ∧ (4034 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4035 : ∃ m : ℕ, m ≤ 4035 ∧ (4035 - m).Prime ∧ (4035 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4036 : ∃ m : ℕ, m ≤ 4036 ∧ (4036 - m).Prime ∧ (4036 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4037 : ∃ m : ℕ, m ≤ 4037 ∧ (4037 - m).Prime ∧ (4037 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4038 : ∃ m : ℕ, m ≤ 4038 ∧ (4038 - m).Prime ∧ (4038 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4039 : ∃ m : ℕ, m ≤ 4039 ∧ (4039 - m).Prime ∧ (4039 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4040 : ∃ m : ℕ, m ≤ 4040 ∧ (4040 - m).Prime ∧ (4040 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4041 : ∃ m : ℕ, m ≤ 4041 ∧ (4041 - m).Prime ∧ (4041 + m).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4042 : ∃ m : ℕ, m ≤ 4042 ∧ (4042 - m).Prime ∧ (4042 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4043 : ∃ m : ℕ, m ≤ 4043 ∧ (4043 - m).Prime ∧ (4043 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4044 : ∃ m : ℕ, m ≤ 4044 ∧ (4044 - m).Prime ∧ (4044 + m).Prime :=
  ⟨55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4045 : ∃ m : ℕ, m ≤ 4045 ∧ (4045 - m).Prime ∧ (4045 + m).Prime :=
  ⟨114, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4046 : ∃ m : ℕ, m ≤ 4046 ∧ (4046 - m).Prime ∧ (4046 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4047 : ∃ m : ℕ, m ≤ 4047 ∧ (4047 - m).Prime ∧ (4047 + m).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4048 : ∃ m : ℕ, m ≤ 4048 ∧ (4048 - m).Prime ∧ (4048 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4049 : ∃ m : ℕ, m ≤ 4049 ∧ (4049 - m).Prime ∧ (4049 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4050 : ∃ m : ℕ, m ≤ 4050 ∧ (4050 - m).Prime ∧ (4050 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4051 : ∃ m : ℕ, m ≤ 4051 ∧ (4051 - m).Prime ∧ (4051 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4052 : ∃ m : ℕ, m ≤ 4052 ∧ (4052 - m).Prime ∧ (4052 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4053 : ∃ m : ℕ, m ≤ 4053 ∧ (4053 - m).Prime ∧ (4053 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4054 : ∃ m : ℕ, m ≤ 4054 ∧ (4054 - m).Prime ∧ (4054 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4055 : ∃ m : ℕ, m ≤ 4055 ∧ (4055 - m).Prime ∧ (4055 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4056 : ∃ m : ℕ, m ≤ 4056 ∧ (4056 - m).Prime ∧ (4056 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4057 : ∃ m : ℕ, m ≤ 4057 ∧ (4057 - m).Prime ∧ (4057 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4058 : ∃ m : ℕ, m ≤ 4058 ∧ (4058 - m).Prime ∧ (4058 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4059 : ∃ m : ℕ, m ≤ 4059 ∧ (4059 - m).Prime ∧ (4059 + m).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4060 : ∃ m : ℕ, m ≤ 4060 ∧ (4060 - m).Prime ∧ (4060 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4061 : ∃ m : ℕ, m ≤ 4061 ∧ (4061 - m).Prime ∧ (4061 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4062 : ∃ m : ℕ, m ≤ 4062 ∧ (4062 - m).Prime ∧ (4062 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4063 : ∃ m : ℕ, m ≤ 4063 ∧ (4063 - m).Prime ∧ (4063 + m).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4064 : ∃ m : ℕ, m ≤ 4064 ∧ (4064 - m).Prime ∧ (4064 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4065 : ∃ m : ℕ, m ≤ 4065 ∧ (4065 - m).Prime ∧ (4065 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4066 : ∃ m : ℕ, m ≤ 4066 ∧ (4066 - m).Prime ∧ (4066 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4067 : ∃ m : ℕ, m ≤ 4067 ∧ (4067 - m).Prime ∧ (4067 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4068 : ∃ m : ℕ, m ≤ 4068 ∧ (4068 - m).Prime ∧ (4068 + m).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4069 : ∃ m : ℕ, m ≤ 4069 ∧ (4069 - m).Prime ∧ (4069 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4070 : ∃ m : ℕ, m ≤ 4070 ∧ (4070 - m).Prime ∧ (4070 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4071 : ∃ m : ℕ, m ≤ 4071 ∧ (4071 - m).Prime ∧ (4071 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4072 : ∃ m : ℕ, m ≤ 4072 ∧ (4072 - m).Prime ∧ (4072 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4073 : ∃ m : ℕ, m ≤ 4073 ∧ (4073 - m).Prime ∧ (4073 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4074 : ∃ m : ℕ, m ≤ 4074 ∧ (4074 - m).Prime ∧ (4074 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4075 : ∃ m : ℕ, m ≤ 4075 ∧ (4075 - m).Prime ∧ (4075 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4076 : ∃ m : ℕ, m ≤ 4076 ∧ (4076 - m).Prime ∧ (4076 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4077 : ∃ m : ℕ, m ≤ 4077 ∧ (4077 - m).Prime ∧ (4077 + m).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4078 : ∃ m : ℕ, m ≤ 4078 ∧ (4078 - m).Prime ∧ (4078 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4079 : ∃ m : ℕ, m ≤ 4079 ∧ (4079 - m).Prime ∧ (4079 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4080 : ∃ m : ℕ, m ≤ 4080 ∧ (4080 - m).Prime ∧ (4080 + m).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4081 : ∃ m : ℕ, m ≤ 4081 ∧ (4081 - m).Prime ∧ (4081 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4082 : ∃ m : ℕ, m ≤ 4082 ∧ (4082 - m).Prime ∧ (4082 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4083 : ∃ m : ℕ, m ≤ 4083 ∧ (4083 - m).Prime ∧ (4083 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4084 : ∃ m : ℕ, m ≤ 4084 ∧ (4084 - m).Prime ∧ (4084 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4085 : ∃ m : ℕ, m ≤ 4085 ∧ (4085 - m).Prime ∧ (4085 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4086 : ∃ m : ℕ, m ≤ 4086 ∧ (4086 - m).Prime ∧ (4086 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4087 : ∃ m : ℕ, m ≤ 4087 ∧ (4087 - m).Prime ∧ (4087 + m).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4088 : ∃ m : ℕ, m ≤ 4088 ∧ (4088 - m).Prime ∧ (4088 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4089 : ∃ m : ℕ, m ≤ 4089 ∧ (4089 - m).Prime ∧ (4089 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4090 : ∃ m : ℕ, m ≤ 4090 ∧ (4090 - m).Prime ∧ (4090 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4091 : ∃ m : ℕ, m ≤ 4091 ∧ (4091 - m).Prime ∧ (4091 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4092 : ∃ m : ℕ, m ≤ 4092 ∧ (4092 - m).Prime ∧ (4092 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4093 : ∃ m : ℕ, m ≤ 4093 ∧ (4093 - m).Prime ∧ (4093 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4094 : ∃ m : ℕ, m ≤ 4094 ∧ (4094 - m).Prime ∧ (4094 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4095 : ∃ m : ℕ, m ≤ 4095 ∧ (4095 - m).Prime ∧ (4095 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4096 : ∃ m : ℕ, m ≤ 4096 ∧ (4096 - m).Prime ∧ (4096 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4097 : ∃ m : ℕ, m ≤ 4097 ∧ (4097 - m).Prime ∧ (4097 + m).Prime :=
  ⟨174, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4098 : ∃ m : ℕ, m ≤ 4098 ∧ (4098 - m).Prime ∧ (4098 + m).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4099 : ∃ m : ℕ, m ≤ 4099 ∧ (4099 - m).Prime ∧ (4099 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4100 : ∃ m : ℕ, m ≤ 4100 ∧ (4100 - m).Prime ∧ (4100 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩

private theorem block_3951_3975 (n : ℕ) (hlo : 3951 ≤ n) (hhi : n ≤ 3975) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3951
  · exact exists_3952
  · exact exists_3953
  · exact exists_3954
  · exact exists_3955
  · exact exists_3956
  · exact exists_3957
  · exact exists_3958
  · exact exists_3959
  · exact exists_3960
  · exact exists_3961
  · exact exists_3962
  · exact exists_3963
  · exact exists_3964
  · exact exists_3965
  · exact exists_3966
  · exact exists_3967
  · exact exists_3968
  · exact exists_3969
  · exact exists_3970
  · exact exists_3971
  · exact exists_3972
  · exact exists_3973
  · exact exists_3974
  · exact exists_3975
private theorem block_3976_4000 (n : ℕ) (hlo : 3976 ≤ n) (hhi : n ≤ 4000) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_3976
  · exact exists_3977
  · exact exists_3978
  · exact exists_3979
  · exact exists_3980
  · exact exists_3981
  · exact exists_3982
  · exact exists_3983
  · exact exists_3984
  · exact exists_3985
  · exact exists_3986
  · exact exists_3987
  · exact exists_3988
  · exact exists_3989
  · exact exists_3990
  · exact exists_3991
  · exact exists_3992
  · exact exists_3993
  · exact exists_3994
  · exact exists_3995
  · exact exists_3996
  · exact exists_3997
  · exact exists_3998
  · exact exists_3999
  · exact exists_4000
private theorem block_4001_4025 (n : ℕ) (hlo : 4001 ≤ n) (hhi : n ≤ 4025) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4001
  · exact exists_4002
  · exact exists_4003
  · exact exists_4004
  · exact exists_4005
  · exact exists_4006
  · exact exists_4007
  · exact exists_4008
  · exact exists_4009
  · exact exists_4010
  · exact exists_4011
  · exact exists_4012
  · exact exists_4013
  · exact exists_4014
  · exact exists_4015
  · exact exists_4016
  · exact exists_4017
  · exact exists_4018
  · exact exists_4019
  · exact exists_4020
  · exact exists_4021
  · exact exists_4022
  · exact exists_4023
  · exact exists_4024
  · exact exists_4025
private theorem block_4026_4050 (n : ℕ) (hlo : 4026 ≤ n) (hhi : n ≤ 4050) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4026
  · exact exists_4027
  · exact exists_4028
  · exact exists_4029
  · exact exists_4030
  · exact exists_4031
  · exact exists_4032
  · exact exists_4033
  · exact exists_4034
  · exact exists_4035
  · exact exists_4036
  · exact exists_4037
  · exact exists_4038
  · exact exists_4039
  · exact exists_4040
  · exact exists_4041
  · exact exists_4042
  · exact exists_4043
  · exact exists_4044
  · exact exists_4045
  · exact exists_4046
  · exact exists_4047
  · exact exists_4048
  · exact exists_4049
  · exact exists_4050
private theorem block_4051_4075 (n : ℕ) (hlo : 4051 ≤ n) (hhi : n ≤ 4075) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4051
  · exact exists_4052
  · exact exists_4053
  · exact exists_4054
  · exact exists_4055
  · exact exists_4056
  · exact exists_4057
  · exact exists_4058
  · exact exists_4059
  · exact exists_4060
  · exact exists_4061
  · exact exists_4062
  · exact exists_4063
  · exact exists_4064
  · exact exists_4065
  · exact exists_4066
  · exact exists_4067
  · exact exists_4068
  · exact exists_4069
  · exact exists_4070
  · exact exists_4071
  · exact exists_4072
  · exact exists_4073
  · exact exists_4074
  · exact exists_4075
private theorem block_4076_4100 (n : ℕ) (hlo : 4076 ≤ n) (hhi : n ≤ 4100) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4076
  · exact exists_4077
  · exact exists_4078
  · exact exists_4079
  · exact exists_4080
  · exact exists_4081
  · exact exists_4082
  · exact exists_4083
  · exact exists_4084
  · exact exists_4085
  · exact exists_4086
  · exact exists_4087
  · exact exists_4088
  · exact exists_4089
  · exact exists_4090
  · exact exists_4091
  · exact exists_4092
  · exact exists_4093
  · exact exists_4094
  · exact exists_4095
  · exact exists_4096
  · exact exists_4097
  · exact exists_4098
  · exact exists_4099
  · exact exists_4100

private theorem of_range (n : ℕ) (hlo : 3951 ≤ n) (hN : n ≤ 4100) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  rcases Nat.lt_or_ge n 3976 with h3976 | h3976
  · exact block_3951_3975 n hlo (Nat.lt_succ_iff.mp h3976)
  rcases Nat.lt_or_ge n 4001 with h4001 | h4001
  · exact block_3976_4000 n h3976 (Nat.lt_succ_iff.mp h4001)
  rcases Nat.lt_or_ge n 4026 with h4026 | h4026
  · exact block_4001_4025 n h4001 (Nat.lt_succ_iff.mp h4026)
  rcases Nat.lt_or_ge n 4051 with h4051 | h4051
  · exact block_4026_4050 n h4026 (Nat.lt_succ_iff.mp h4051)
  rcases Nat.lt_or_ge n 4076 with h4076 | h4076
  · exact block_4051_4075 n h4051 (Nat.lt_succ_iff.mp h4076)
  exact block_4076_4100 n h4076 hN

def H1 : Prop := ∀ n : ℕ, 3950 < n → n ≤ 4100 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

def H2 : Prop := ∀ n : ℕ, 4100 < n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3951 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4100
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
