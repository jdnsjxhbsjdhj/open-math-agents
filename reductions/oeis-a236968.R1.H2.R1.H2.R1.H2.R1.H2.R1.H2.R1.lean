import OMAReductions.R_oeis_a236968_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a236968.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2101 (cases in [1952, 2101]). -/

namespace OMA.R_oeis_a236968_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1952 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1952 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1953 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1953 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1948, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1954 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1954 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨135, 1819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1955 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1955 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1954, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1956 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1956 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1955, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1957 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1957 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1950, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1958 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1958 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1935, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1959 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1959 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1958, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1960 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1960 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1961 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1961 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1960, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1962 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1962 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1963 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1963 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1964 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1964 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1965 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1965 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1960, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1966 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1966 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1967 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1967 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1966, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1968 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1968 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1969 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1969 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1968, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1970 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1970 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1971 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1971 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1968, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1972 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1972 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1973 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1973 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1970, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1974 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1974 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1975 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1975 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1968, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1976 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1976 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1977 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1977 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨77, 1900, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1978 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1978 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1979 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1979 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1974, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1980 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1980 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1981 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1981 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1964, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1982 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1982 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1983 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1983 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1982, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1984 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1984 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1985 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1985 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨77, 1908, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1986 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1986 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1987 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1987 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1988 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1988 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1989 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1989 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1982, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1990 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1990 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1991 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1991 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1984, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1992 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1992 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1993 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1993 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1976, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1994 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1994 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1995 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1995 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1994, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1996 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1996 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1997 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1997 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1998 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1998 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1999 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1999 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1976, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2000 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2000 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2001 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2001 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1984, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2002 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2002 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1985, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2003 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2003 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1998, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2004 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2004 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2005 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2005 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1988, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2006 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2006 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2005, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2007 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2007 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2006, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2008 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2008 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1985, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2009 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2009 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 2002, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2010 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2010 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1985, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2011 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2011 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1994, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2012 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2012 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2013 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2013 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2014 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2014 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2015 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2015 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2014, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2016 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2016 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨77, 1939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2017 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2017 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2016, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2018 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2018 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2019 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2019 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2020 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2020 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨215, 1805, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2021 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2021 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1996, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2022 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2022 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2023 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2023 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2024 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2024 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨77, 1947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2025 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2025 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2024, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2026 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2026 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 2009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2027 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2027 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2026, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2028 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2028 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2029 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2029 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 2012, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2030 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2030 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2031 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2031 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2030, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2032 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2032 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 2025, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2033 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2033 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2032, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2034 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2034 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨77, 1957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2035 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2035 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2034, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2036 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2036 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 2019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2037 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2037 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2032, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2038 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2038 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2039 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2039 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2038, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2040 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2040 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2041 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2041 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 2038, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2042 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2042 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2043 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2043 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2042, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2044 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2044 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨175, 1869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2045 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2045 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 2028, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2046 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2046 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2047 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2047 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2046, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2048 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2048 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2049 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2049 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨45, 2004, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2050 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2050 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2051 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2051 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 2028, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2052 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2052 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2053 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2053 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 2046, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2054 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2054 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2055 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2055 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2056 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2056 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 2033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2057 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2057 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2058 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2058 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 2055, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2059 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2059 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2060 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2060 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2055, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2061 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2061 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 2044, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2062 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2062 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨47, 2015, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2063 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2063 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2062, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2064 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2064 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2065 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2065 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2064, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2066 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2066 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2067 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2067 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2066, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2068 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2068 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2069 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2069 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2064, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2070 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2070 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2071 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2071 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 2054, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2072 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2072 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 2065, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2073 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2073 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 2066, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2074 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2074 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2075 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2075 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨283, 1792, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2076 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2076 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2077 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2077 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 2052, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2078 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2078 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 2071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2079 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2079 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2080 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2080 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 2057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2081 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2081 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2080, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2082 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2082 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2083 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2083 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 2066, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2084 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2084 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2085 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2085 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2080, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2086 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2086 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 2079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2087 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2087 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨87, 2000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2088 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2088 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2089 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2089 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2088, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2090 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2090 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2091 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2091 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 2074, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2092 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2092 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 2075, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2093 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2093 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2088, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2094 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2094 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 2091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2095 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2095 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 2072, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2096 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2096 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 2079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2097 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2097 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 2092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2098 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2098 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 2075, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2099 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2099 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2100 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2100 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 2099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_2101 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 2101 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 2098, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩

private theorem block_1952_1976 (n : ℕ) (hlo : 1952 ≤ n) (hhi : n ≤ 1976) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
  · exact exists_1952
  · exact exists_1953
  · exact exists_1954
  · exact exists_1955
  · exact exists_1956
  · exact exists_1957
  · exact exists_1958
  · exact exists_1959
  · exact exists_1960
  · exact exists_1961
  · exact exists_1962
  · exact exists_1963
  · exact exists_1964
  · exact exists_1965
  · exact exists_1966
  · exact exists_1967
  · exact exists_1968
  · exact exists_1969
  · exact exists_1970
  · exact exists_1971
  · exact exists_1972
  · exact exists_1973
  · exact exists_1974
  · exact exists_1975
  · exact exists_1976
private theorem block_1977_2001 (n : ℕ) (hlo : 1977 ≤ n) (hhi : n ≤ 2001) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
  · exact exists_1977
  · exact exists_1978
  · exact exists_1979
  · exact exists_1980
  · exact exists_1981
  · exact exists_1982
  · exact exists_1983
  · exact exists_1984
  · exact exists_1985
  · exact exists_1986
  · exact exists_1987
  · exact exists_1988
  · exact exists_1989
  · exact exists_1990
  · exact exists_1991
  · exact exists_1992
  · exact exists_1993
  · exact exists_1994
  · exact exists_1995
  · exact exists_1996
  · exact exists_1997
  · exact exists_1998
  · exact exists_1999
  · exact exists_2000
  · exact exists_2001
private theorem block_2002_2026 (n : ℕ) (hlo : 2002 ≤ n) (hhi : n ≤ 2026) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
  · exact exists_2002
  · exact exists_2003
  · exact exists_2004
  · exact exists_2005
  · exact exists_2006
  · exact exists_2007
  · exact exists_2008
  · exact exists_2009
  · exact exists_2010
  · exact exists_2011
  · exact exists_2012
  · exact exists_2013
  · exact exists_2014
  · exact exists_2015
  · exact exists_2016
  · exact exists_2017
  · exact exists_2018
  · exact exists_2019
  · exact exists_2020
  · exact exists_2021
  · exact exists_2022
  · exact exists_2023
  · exact exists_2024
  · exact exists_2025
  · exact exists_2026
private theorem block_2027_2051 (n : ℕ) (hlo : 2027 ≤ n) (hhi : n ≤ 2051) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
  · exact exists_2027
  · exact exists_2028
  · exact exists_2029
  · exact exists_2030
  · exact exists_2031
  · exact exists_2032
  · exact exists_2033
  · exact exists_2034
  · exact exists_2035
  · exact exists_2036
  · exact exists_2037
  · exact exists_2038
  · exact exists_2039
  · exact exists_2040
  · exact exists_2041
  · exact exists_2042
  · exact exists_2043
  · exact exists_2044
  · exact exists_2045
  · exact exists_2046
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050
  · exact exists_2051
private theorem block_2052_2076 (n : ℕ) (hlo : 2052 ≤ n) (hhi : n ≤ 2076) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
  · exact exists_2052
  · exact exists_2053
  · exact exists_2054
  · exact exists_2055
  · exact exists_2056
  · exact exists_2057
  · exact exists_2058
  · exact exists_2059
  · exact exists_2060
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
  · exact exists_2064
  · exact exists_2065
  · exact exists_2066
  · exact exists_2067
  · exact exists_2068
  · exact exists_2069
  · exact exists_2070
  · exact exists_2071
  · exact exists_2072
  · exact exists_2073
  · exact exists_2074
  · exact exists_2075
  · exact exists_2076
private theorem block_2077_2101 (n : ℕ) (hlo : 2077 ≤ n) (hhi : n ≤ 2101) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
  · exact exists_2077
  · exact exists_2078
  · exact exists_2079
  · exact exists_2080
  · exact exists_2081
  · exact exists_2082
  · exact exists_2083
  · exact exists_2084
  · exact exists_2085
  · exact exists_2086
  · exact exists_2087
  · exact exists_2088
  · exact exists_2089
  · exact exists_2090
  · exact exists_2091
  · exact exists_2092
  · exact exists_2093
  · exact exists_2094
  · exact exists_2095
  · exact exists_2096
  · exact exists_2097
  · exact exists_2098
  · exact exists_2099
  · exact exists_2100
  · exact exists_2101

private theorem of_range (n : ℕ) (hlo : 1952 ≤ n) (hN : n ≤ 2101) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  rcases Nat.lt_or_ge n 1977 with h1977 | h1977
  · exact block_1952_1976 n hlo (Nat.lt_succ_iff.mp h1977)
  rcases Nat.lt_or_ge n 2002 with h2002 | h2002
  · exact block_1977_2001 n h1977 (Nat.lt_succ_iff.mp h2002)
  rcases Nat.lt_or_ge n 2027 with h2027 | h2027
  · exact block_2002_2026 n h2002 (Nat.lt_succ_iff.mp h2027)
  rcases Nat.lt_or_ge n 2052 with h2052 | h2052
  · exact block_2027_2051 n h2027 (Nat.lt_succ_iff.mp h2052)
  rcases Nat.lt_or_ge n 2077 with h2077 | h2077
  · exact block_2052_2076 n h2052 (Nat.lt_succ_iff.mp h2077)
  exact block_2077_2101 n h2077 hN

def H1 : Prop := ∀ n : ℕ, 1951 < n → n ≤ 2101 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

def H2 : Prop := ∀ n : ℕ, 2101 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1952 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a236968_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2101
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a236968_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
