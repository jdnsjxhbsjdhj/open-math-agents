import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 2120 (cases in [1971, 2120]). -/

namespace OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1971 (ho : 1971 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1971 = p + q * 2 ^ 2 :=
  ⟨1951, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 (ho : 1972 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1972 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1973 (ho : 1973 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1973 = p + q * 2 ^ 2 :=
  ⟨1801, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 (ho : 1974 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1974 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1975 (ho : 1975 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1975 = p + q * 2 ^ 2 :=
  ⟨1931, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 (ho : 1976 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1976 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1977 (ho : 1977 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1977 = p + q * 2 ^ 2 :=
  ⟨1949, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 (ho : 1978 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1978 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1979 (ho : 1979 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1979 = p + q * 2 ^ 2 :=
  ⟨1951, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 (ho : 1980 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1980 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1981 (ho : 1981 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1981 = p + q * 2 ^ 2 :=
  ⟨1973, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 (ho : 1982 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1982 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1983 (ho : 1983 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1983 = p + q * 2 ^ 2 :=
  ⟨1931, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 (ho : 1984 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1984 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1985 (ho : 1985 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1985 = p + q * 2 ^ 2 :=
  ⟨1973, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 (ho : 1986 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1986 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1987 (ho : 1987 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1987 = p + q * 2 ^ 2 :=
  ⟨1979, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 (ho : 1988 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1988 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1989 (ho : 1989 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1989 = p + q * 2 ^ 2 :=
  ⟨1913, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 (ho : 1990 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1990 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1991 (ho : 1991 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1991 = p + q * 2 ^ 2 :=
  ⟨1979, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 (ho : 1992 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1992 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1993 (ho : 1993 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1993 = p + q * 2 ^ 2 :=
  ⟨1973, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 (ho : 1994 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1994 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1995 (ho : 1995 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1995 = p + q * 2 ^ 2 :=
  ⟨1987, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 (ho : 1996 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1996 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1997 (ho : 1997 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1997 = p + q * 2 ^ 2 :=
  ⟨1873, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 (ho : 1998 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1998 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_1999 (ho : 1999 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1999 = p + q * 2 ^ 2 :=
  ⟨1987, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 (ho : 2000 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2000 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2001 (ho : 2001 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2001 = p + q * 2 ^ 2 :=
  ⟨1993, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 (ho : 2002 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2002 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2003 (ho : 2003 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2003 = p + q * 2 ^ 2 :=
  ⟨1951, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 (ho : 2004 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2004 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2005 (ho : 2005 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2005 = p + q * 2 ^ 2 :=
  ⟨1997, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 (ho : 2006 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2006 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2007 (ho : 2007 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2007 = p + q * 2 ^ 2 :=
  ⟨1999, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 (ho : 2008 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2008 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2009 (ho : 2009 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2009 = p + q * 2 ^ 2 :=
  ⟨1997, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 (ho : 2010 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2010 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2011 (ho : 2011 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2011 = p + q * 2 ^ 2 :=
  ⟨2003, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 (ho : 2012 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2012 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2013 (ho : 2013 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2013 = p + q * 2 ^ 2 :=
  ⟨1993, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 (ho : 2014 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2014 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2015 (ho : 2015 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2015 = p + q * 2 ^ 2 :=
  ⟨2003, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 (ho : 2016 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2016 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2017 (ho : 2017 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2017 = p + q * 2 ^ 2 :=
  ⟨1997, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 (ho : 2018 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2018 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2019 (ho : 2019 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2019 = p + q * 2 ^ 2 :=
  ⟨2011, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 (ho : 2020 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2020 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2021 (ho : 2021 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2021 = p + q * 2 ^ 2 :=
  ⟨1993, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 (ho : 2022 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2022 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2023 (ho : 2023 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2023 = p + q * 2 ^ 2 :=
  ⟨2011, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 (ho : 2024 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2024 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2025 (ho : 2025 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2025 = p + q * 2 ^ 2 :=
  ⟨2017, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 (ho : 2026 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2026 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2027 (ho : 2027 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2027 = p + q * 2 ^ 2 :=
  ⟨1999, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 (ho : 2028 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2028 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2029 (ho : 2029 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2029 = p + q * 2 ^ 2 :=
  ⟨2017, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 (ho : 2030 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2030 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2031 (ho : 2031 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2031 = p + q * 2 ^ 2 :=
  ⟨2011, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 (ho : 2032 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2032 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2033 (ho : 2033 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2033 = p + q * 2 ^ 2 :=
  ⟨1861, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 (ho : 2034 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2034 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2035 (ho : 2035 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2035 = p + q * 2 ^ 2 :=
  ⟨2027, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 (ho : 2036 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2036 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2037 (ho : 2037 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2037 = p + q * 2 ^ 2 :=
  ⟨2029, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 (ho : 2038 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2038 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2039 (ho : 2039 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2039 = p + q * 2 ^ 2 :=
  ⟨2027, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 (ho : 2040 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2040 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2041 (ho : 2041 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2041 = p + q * 2 ^ 2 :=
  ⟨2029, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 (ho : 2042 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2042 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2043 (ho : 2043 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2043 = p + q * 2 ^ 2 :=
  ⟨1999, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 (ho : 2044 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2044 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2045 (ho : 2045 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2045 = p + q * 2 ^ 2 :=
  ⟨2017, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 (ho : 2046 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2046 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2047 (ho : 2047 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2047 = p + q * 2 ^ 2 :=
  ⟨2039, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 (ho : 2048 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2048 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2049 (ho : 2049 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2049 = p + q * 2 ^ 2 :=
  ⟨2029, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 (ho : 2050 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2050 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2051 (ho : 2051 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2051 = p + q * 2 ^ 2 :=
  ⟨2039, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 (ho : 2052 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2052 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2053 (ho : 2053 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2053 = p + q * 2 ^ 2 :=
  ⟨1889, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 (ho : 2054 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2054 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2055 (ho : 2055 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2055 = p + q * 2 ^ 2 :=
  ⟨2027, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 (ho : 2056 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2056 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2057 (ho : 2057 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2057 = p + q * 2 ^ 2 :=
  ⟨2029, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 (ho : 2058 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2058 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2059 (ho : 2059 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2059 = p + q * 2 ^ 2 :=
  ⟨2039, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 (ho : 2060 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2060 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2061 (ho : 2061 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2061 = p + q * 2 ^ 2 :=
  ⟨2053, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 (ho : 2062 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2062 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2063 (ho : 2063 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2063 = p + q * 2 ^ 2 :=
  ⟨2011, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 (ho : 2064 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2064 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2065 (ho : 2065 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2065 = p + q * 2 ^ 2 :=
  ⟨2053, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 (ho : 2066 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2066 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2067 (ho : 2067 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2067 = p + q * 2 ^ 2 :=
  ⟨2039, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 (ho : 2068 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2068 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2069 (ho : 2069 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2069 = p + q * 2 ^ 2 :=
  ⟨2017, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 (ho : 2070 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2070 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2071 (ho : 2071 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2071 = p + q * 2 ^ 2 :=
  ⟨2063, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 (ho : 2072 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2072 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2073 (ho : 2073 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2073 = p + q * 2 ^ 2 :=
  ⟨2053, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 (ho : 2074 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2074 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2075 (ho : 2075 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2075 = p + q * 2 ^ 2 :=
  ⟨2063, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 (ho : 2076 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2076 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2077 (ho : 2077 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2077 = p + q * 2 ^ 2 :=
  ⟨2069, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 (ho : 2078 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2078 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2079 (ho : 2079 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2079 = p + q * 2 ^ 2 :=
  ⟨2027, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 (ho : 2080 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2080 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2081 (ho : 2081 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2081 = p + q * 2 ^ 2 :=
  ⟨2069, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 (ho : 2082 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2082 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2083 (ho : 2083 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2083 = p + q * 2 ^ 2 :=
  ⟨2063, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 (ho : 2084 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2084 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2085 (ho : 2085 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2085 = p + q * 2 ^ 2 :=
  ⟨2017, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 (ho : 2086 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2086 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2087 (ho : 2087 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2087 = p + q * 2 ^ 2 :=
  ⟨2011, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 (ho : 2088 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2088 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2089 (ho : 2089 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2089 = p + q * 2 ^ 2 :=
  ⟨2081, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 (ho : 2090 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2090 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2091 (ho : 2091 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2091 = p + q * 2 ^ 2 :=
  ⟨2083, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 (ho : 2092 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2092 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2093 (ho : 2093 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2093 = p + q * 2 ^ 2 :=
  ⟨2081, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 (ho : 2094 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2094 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2095 (ho : 2095 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2095 = p + q * 2 ^ 2 :=
  ⟨2087, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 (ho : 2096 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2096 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2097 (ho : 2097 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2097 = p + q * 2 ^ 2 :=
  ⟨2089, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 (ho : 2098 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2098 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2099 (ho : 2099 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2099 = p + q * 2 ^ 2 :=
  ⟨2087, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 (ho : 2100 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2100 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2101 (ho : 2101 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2101 = p + q * 2 ^ 2 :=
  ⟨2089, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 (ho : 2102 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2102 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2103 (ho : 2103 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2103 = p + q * 2 ^ 2 :=
  ⟨2083, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 (ho : 2104 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2104 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2105 (ho : 2105 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2105 = p + q * 2 ^ 2 :=
  ⟨2053, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 (ho : 2106 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2106 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2107 (ho : 2107 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2107 = p + q * 2 ^ 2 :=
  ⟨2099, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 (ho : 2108 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2108 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2109 (ho : 2109 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2109 = p + q * 2 ^ 2 :=
  ⟨2089, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 (ho : 2110 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2110 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2111 (ho : 2111 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2111 = p + q * 2 ^ 2 :=
  ⟨2099, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 (ho : 2112 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2112 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2113 (ho : 2113 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2113 = p + q * 2 ^ 2 :=
  ⟨2069, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 (ho : 2114 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2114 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2115 (ho : 2115 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2115 = p + q * 2 ^ 2 :=
  ⟨2087, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 (ho : 2116 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2116 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2117 (ho : 2117 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2117 = p + q * 2 ^ 2 :=
  ⟨2089, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 (ho : 2118 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2118 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2119 (ho : 2119 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2119 = p + q * 2 ^ 2 :=
  ⟨2111, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 (ho : 2120 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2120 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)

private theorem block_1971_1995 (n : ℕ) (hlo : 1971 ≤ n) (hhi : n ≤ 1995) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1971 h0
  · exact exists_1972 h0
  · exact exists_1973 h0
  · exact exists_1974 h0
  · exact exists_1975 h0
  · exact exists_1976 h0
  · exact exists_1977 h0
  · exact exists_1978 h0
  · exact exists_1979 h0
  · exact exists_1980 h0
  · exact exists_1981 h0
  · exact exists_1982 h0
  · exact exists_1983 h0
  · exact exists_1984 h0
  · exact exists_1985 h0
  · exact exists_1986 h0
  · exact exists_1987 h0
  · exact exists_1988 h0
  · exact exists_1989 h0
  · exact exists_1990 h0
  · exact exists_1991 h0
  · exact exists_1992 h0
  · exact exists_1993 h0
  · exact exists_1994 h0
  · exact exists_1995 h0
private theorem block_1996_2020 (n : ℕ) (hlo : 1996 ≤ n) (hhi : n ≤ 2020) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_1996 h0
  · exact exists_1997 h0
  · exact exists_1998 h0
  · exact exists_1999 h0
  · exact exists_2000 h0
  · exact exists_2001 h0
  · exact exists_2002 h0
  · exact exists_2003 h0
  · exact exists_2004 h0
  · exact exists_2005 h0
  · exact exists_2006 h0
  · exact exists_2007 h0
  · exact exists_2008 h0
  · exact exists_2009 h0
  · exact exists_2010 h0
  · exact exists_2011 h0
  · exact exists_2012 h0
  · exact exists_2013 h0
  · exact exists_2014 h0
  · exact exists_2015 h0
  · exact exists_2016 h0
  · exact exists_2017 h0
  · exact exists_2018 h0
  · exact exists_2019 h0
  · exact exists_2020 h0
private theorem block_2021_2045 (n : ℕ) (hlo : 2021 ≤ n) (hhi : n ≤ 2045) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2021 h0
  · exact exists_2022 h0
  · exact exists_2023 h0
  · exact exists_2024 h0
  · exact exists_2025 h0
  · exact exists_2026 h0
  · exact exists_2027 h0
  · exact exists_2028 h0
  · exact exists_2029 h0
  · exact exists_2030 h0
  · exact exists_2031 h0
  · exact exists_2032 h0
  · exact exists_2033 h0
  · exact exists_2034 h0
  · exact exists_2035 h0
  · exact exists_2036 h0
  · exact exists_2037 h0
  · exact exists_2038 h0
  · exact exists_2039 h0
  · exact exists_2040 h0
  · exact exists_2041 h0
  · exact exists_2042 h0
  · exact exists_2043 h0
  · exact exists_2044 h0
  · exact exists_2045 h0
private theorem block_2046_2070 (n : ℕ) (hlo : 2046 ≤ n) (hhi : n ≤ 2070) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2046 h0
  · exact exists_2047 h0
  · exact exists_2048 h0
  · exact exists_2049 h0
  · exact exists_2050 h0
  · exact exists_2051 h0
  · exact exists_2052 h0
  · exact exists_2053 h0
  · exact exists_2054 h0
  · exact exists_2055 h0
  · exact exists_2056 h0
  · exact exists_2057 h0
  · exact exists_2058 h0
  · exact exists_2059 h0
  · exact exists_2060 h0
  · exact exists_2061 h0
  · exact exists_2062 h0
  · exact exists_2063 h0
  · exact exists_2064 h0
  · exact exists_2065 h0
  · exact exists_2066 h0
  · exact exists_2067 h0
  · exact exists_2068 h0
  · exact exists_2069 h0
  · exact exists_2070 h0
private theorem block_2071_2095 (n : ℕ) (hlo : 2071 ≤ n) (hhi : n ≤ 2095) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2071 h0
  · exact exists_2072 h0
  · exact exists_2073 h0
  · exact exists_2074 h0
  · exact exists_2075 h0
  · exact exists_2076 h0
  · exact exists_2077 h0
  · exact exists_2078 h0
  · exact exists_2079 h0
  · exact exists_2080 h0
  · exact exists_2081 h0
  · exact exists_2082 h0
  · exact exists_2083 h0
  · exact exists_2084 h0
  · exact exists_2085 h0
  · exact exists_2086 h0
  · exact exists_2087 h0
  · exact exists_2088 h0
  · exact exists_2089 h0
  · exact exists_2090 h0
  · exact exists_2091 h0
  · exact exists_2092 h0
  · exact exists_2093 h0
  · exact exists_2094 h0
  · exact exists_2095 h0
private theorem block_2096_2120 (n : ℕ) (hlo : 2096 ≤ n) (hhi : n ≤ 2120) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2096 h0
  · exact exists_2097 h0
  · exact exists_2098 h0
  · exact exists_2099 h0
  · exact exists_2100 h0
  · exact exists_2101 h0
  · exact exists_2102 h0
  · exact exists_2103 h0
  · exact exists_2104 h0
  · exact exists_2105 h0
  · exact exists_2106 h0
  · exact exists_2107 h0
  · exact exists_2108 h0
  · exact exists_2109 h0
  · exact exists_2110 h0
  · exact exists_2111 h0
  · exact exists_2112 h0
  · exact exists_2113 h0
  · exact exists_2114 h0
  · exact exists_2115 h0
  · exact exists_2116 h0
  · exact exists_2117 h0
  · exact exists_2118 h0
  · exact exists_2119 h0
  · exact exists_2120 h0

private theorem of_range (n : ℕ) (hlo : 1971 ≤ n) (hN : n ≤ 2120) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  rcases Nat.lt_or_ge n 1996 with h1996 | h1996
  · exact block_1971_1995 n hlo (Nat.lt_succ_iff.mp h1996) h0
  rcases Nat.lt_or_ge n 2021 with h2021 | h2021
  · exact block_1996_2020 n h1996 (Nat.lt_succ_iff.mp h2021) h0
  rcases Nat.lt_or_ge n 2046 with h2046 | h2046
  · exact block_2021_2045 n h2021 (Nat.lt_succ_iff.mp h2046) h0
  rcases Nat.lt_or_ge n 2071 with h2071 | h2071
  · exact block_2046_2070 n h2046 (Nat.lt_succ_iff.mp h2071) h0
  rcases Nat.lt_or_ge n 2096 with h2096 | h2096
  · exact block_2071_2095 n h2071 (Nat.lt_succ_iff.mp h2096) h0
  exact block_2096_2120 n h2096 hN h0

def H1 : Prop := ∀ n : ℕ, 1970 < n → n ≤ 2120 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop := ∀ n : ℕ, 2120 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1971 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2120
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
