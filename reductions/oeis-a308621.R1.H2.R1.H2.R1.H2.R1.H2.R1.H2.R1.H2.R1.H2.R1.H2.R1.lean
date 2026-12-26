import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a308621.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2070 (cases in [1921, 2070]). -/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1921 : ∃ a b c d : ℕ, 1921 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 54, 0, 0, by norm_num⟩
private theorem exists_1922 : ∃ a b c d : ℕ, 1922 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 60, 0, 0, by norm_num⟩
private theorem exists_1923 : ∃ a b c d : ℕ, 1923 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 60, 1, 0, by norm_num⟩
private theorem exists_1924 : ∃ a b c d : ℕ, 1924 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 59, 0, 0, by norm_num⟩
private theorem exists_1925 : ∃ a b c d : ℕ, 1925 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 59, 1, 0, by norm_num⟩
private theorem exists_1926 : ∃ a b c d : ℕ, 1926 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 55, 3, 0, by norm_num⟩
private theorem exists_1927 : ∃ a b c d : ℕ, 1927 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 59, 2, 0, by norm_num⟩
private theorem exists_1928 : ∃ a b c d : ℕ, 1928 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 61, 0, 0, by norm_num⟩
private theorem exists_1929 : ∃ a b c d : ℕ, 1929 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 49, 0, 0, by norm_num⟩
private theorem exists_1930 : ∃ a b c d : ℕ, 1930 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 57, 0, 0, by norm_num⟩
private theorem exists_1931 : ∃ a b c d : ℕ, 1931 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 57, 1, 0, by norm_num⟩
private theorem exists_1932 : ∃ a b c d : ℕ, 1932 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 49, 2, 0, by norm_num⟩
private theorem exists_1933 : ∃ a b c d : ℕ, 1933 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 57, 2, 0, by norm_num⟩
private theorem exists_1934 : ∃ a b c d : ℕ, 1934 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 55, 4, 0, by norm_num⟩
private theorem exists_1935 : ∃ a b c d : ℕ, 1935 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 61, 3, 0, by norm_num⟩
private theorem exists_1936 : ∃ a b c d : ℕ, 1936 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 60, 0, 0, by norm_num⟩
private theorem exists_1937 : ∃ a b c d : ℕ, 1937 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 61, 0, 0, by norm_num⟩
private theorem exists_1938 : ∃ a b c d : ℕ, 1938 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 61, 1, 0, by norm_num⟩
private theorem exists_1939 : ∃ a b c d : ℕ, 1939 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 45, 0, 0, by norm_num⟩
private theorem exists_1940 : ∃ a b c d : ℕ, 1940 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 52, 0, 0, by norm_num⟩
private theorem exists_1941 : ∃ a b c d : ℕ, 1941 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 52, 1, 0, by norm_num⟩
private theorem exists_1942 : ∃ a b c d : ℕ, 1942 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 59, 0, 0, by norm_num⟩
private theorem exists_1943 : ∃ a b c d : ℕ, 1943 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 58, 0, 0, by norm_num⟩
private theorem exists_1944 : ∃ a b c d : ℕ, 1944 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 58, 1, 0, by norm_num⟩
private theorem exists_1945 : ∃ a b c d : ℕ, 1945 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 59, 2, 0, by norm_num⟩
private theorem exists_1946 : ∃ a b c d : ℕ, 1946 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 58, 2, 0, by norm_num⟩
private theorem exists_1947 : ∃ a b c d : ℕ, 1947 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 61, 0, 0, by norm_num⟩
private theorem exists_1948 : ∃ a b c d : ℕ, 1948 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 56, 0, 0, by norm_num⟩
private theorem exists_1949 : ∃ a b c d : ℕ, 1949 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 47, 0, 0, by norm_num⟩
private theorem exists_1950 : ∃ a b c d : ℕ, 1950 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 47, 1, 0, by norm_num⟩
private theorem exists_1951 : ∃ a b c d : ℕ, 1951 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 60, 0, 0, by norm_num⟩
private theorem exists_1952 : ∃ a b c d : ℕ, 1952 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 60, 1, 0, by norm_num⟩
private theorem exists_1953 : ∃ a b c d : ℕ, 1953 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 60, 5, 0, by norm_num⟩
private theorem exists_1954 : ∃ a b c d : ℕ, 1954 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 62, 0, 0, by norm_num⟩
private theorem exists_1955 : ∃ a b c d : ℕ, 1955 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 62, 0, 0, by norm_num⟩
private theorem exists_1956 : ∃ a b c d : ℕ, 1956 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 62, 1, 0, by norm_num⟩
private theorem exists_1957 : ∃ a b c d : ℕ, 1957 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 62, 0, 0, by norm_num⟩
private theorem exists_1958 : ∃ a b c d : ℕ, 1958 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 61, 0, 0, by norm_num⟩
private theorem exists_1959 : ∃ a b c d : ℕ, 1959 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 61, 1, 0, by norm_num⟩
private theorem exists_1960 : ∃ a b c d : ℕ, 1960 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 62, 0, 0, by norm_num⟩
private theorem exists_1961 : ∃ a b c d : ℕ, 1961 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 59, 0, 0, by norm_num⟩
private theorem exists_1962 : ∃ a b c d : ℕ, 1962 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 59, 1, 0, by norm_num⟩
private theorem exists_1963 : ∃ a b c d : ℕ, 1963 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 62, 2, 0, by norm_num⟩
private theorem exists_1964 : ∃ a b c d : ℕ, 1964 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 62, 0, 0, by norm_num⟩
private theorem exists_1965 : ∃ a b c d : ℕ, 1965 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 58, 0, 0, by norm_num⟩
private theorem exists_1966 : ∃ a b c d : ℕ, 1966 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 58, 1, 0, by norm_num⟩
private theorem exists_1967 : ∃ a b c d : ℕ, 1967 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 60, 0, 0, by norm_num⟩
private theorem exists_1968 : ∃ a b c d : ℕ, 1968 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 60, 1, 0, by norm_num⟩
private theorem exists_1969 : ∃ a b c d : ℕ, 1969 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 62, 0, 0, by norm_num⟩
private theorem exists_1970 : ∃ a b c d : ℕ, 1970 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 61, 0, 0, by norm_num⟩
private theorem exists_1971 : ∃ a b c d : ℕ, 1971 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 61, 1, 0, by norm_num⟩
private theorem exists_1972 : ∃ a b c d : ℕ, 1972 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 62, 2, 0, by norm_num⟩
private theorem exists_1973 : ∃ a b c d : ℕ, 1973 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 61, 2, 0, by norm_num⟩
private theorem exists_1974 : ∃ a b c d : ℕ, 1974 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 52, 0, 0, by norm_num⟩
private theorem exists_1975 : ∃ a b c d : ℕ, 1975 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 62, 0, 0, by norm_num⟩
private theorem exists_1976 : ∃ a b c d : ℕ, 1976 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 55, 0, 0, by norm_num⟩
private theorem exists_1977 : ∃ a b c d : ℕ, 1977 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 55, 1, 0, by norm_num⟩
private theorem exists_1978 : ∃ a b c d : ℕ, 1978 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 62, 2, 0, by norm_num⟩
private theorem exists_1979 : ∃ a b c d : ℕ, 1979 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 57, 0, 0, by norm_num⟩
private theorem exists_1980 : ∃ a b c d : ℕ, 1980 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 57, 1, 0, by norm_num⟩
private theorem exists_1981 : ∃ a b c d : ℕ, 1981 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 59, 0, 0, by norm_num⟩
private theorem exists_1982 : ∃ a b c d : ℕ, 1982 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 62, 0, 0, by norm_num⟩
private theorem exists_1983 : ∃ a b c d : ℕ, 1983 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 61, 0, 0, by norm_num⟩
private theorem exists_1984 : ∃ a b c d : ℕ, 1984 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 60, 0, 0, by norm_num⟩
private theorem exists_1985 : ∃ a b c d : ℕ, 1985 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 46, 0, 0, by norm_num⟩
private theorem exists_1986 : ∃ a b c d : ℕ, 1986 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 46, 1, 0, by norm_num⟩
private theorem exists_1987 : ∃ a b c d : ℕ, 1987 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 60, 2, 0, by norm_num⟩
private theorem exists_1988 : ∃ a b c d : ℕ, 1988 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 58, 0, 0, by norm_num⟩
private theorem exists_1989 : ∃ a b c d : ℕ, 1989 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 58, 1, 0, by norm_num⟩
private theorem exists_1990 : ∃ a b c d : ℕ, 1990 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 62, 0, 0, by norm_num⟩
private theorem exists_1991 : ∃ a b c d : ℕ, 1991 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 62, 1, 0, by norm_num⟩
private theorem exists_1992 : ∃ a b c d : ℕ, 1992 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 46, 3, 0, by norm_num⟩
private theorem exists_1993 : ∃ a b c d : ℕ, 1993 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 53, 0, 0, by norm_num⟩
private theorem exists_1994 : ∃ a b c d : ℕ, 1994 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 53, 1, 0, by norm_num⟩
private theorem exists_1995 : ∃ a b c d : ℕ, 1995 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 58, 3, 0, by norm_num⟩
private theorem exists_1996 : ∃ a b c d : ℕ, 1996 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 53, 2, 0, by norm_num⟩
private theorem exists_1997 : ∃ a b c d : ℕ, 1997 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 61, 0, 0, by norm_num⟩
private theorem exists_1998 : ∃ a b c d : ℕ, 1998 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 61, 1, 0, by norm_num⟩
private theorem exists_1999 : ∃ a b c d : ℕ, 1999 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 62, 0, 0, by norm_num⟩
private theorem exists_2000 : ∃ a b c d : ℕ, 2000 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 62, 1, 0, by norm_num⟩
private theorem exists_2001 : ∃ a b c d : ℕ, 2001 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 61, 5, 0, by norm_num⟩
private theorem exists_2002 : ∃ a b c d : ℕ, 2002 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 60, 0, 0, by norm_num⟩
private theorem exists_2003 : ∃ a b c d : ℕ, 2003 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 56, 0, 0, by norm_num⟩
private theorem exists_2004 : ∃ a b c d : ℕ, 2004 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 56, 1, 0, by norm_num⟩
private theorem exists_2005 : ∃ a b c d : ℕ, 2005 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 57, 0, 0, by norm_num⟩
private theorem exists_2006 : ∃ a b c d : ℕ, 2006 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 55, 0, 0, by norm_num⟩
private theorem exists_2007 : ∃ a b c d : ℕ, 2007 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 55, 1, 0, by norm_num⟩
private theorem exists_2008 : ∃ a b c d : ℕ, 2008 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 57, 2, 0, by norm_num⟩
private theorem exists_2009 : ∃ a b c d : ℕ, 2009 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 62, 0, 0, by norm_num⟩
private theorem exists_2010 : ∃ a b c d : ℕ, 2010 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 62, 1, 0, by norm_num⟩
private theorem exists_2011 : ∃ a b c d : ℕ, 2011 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 56, 6, 0, by norm_num⟩
private theorem exists_2012 : ∃ a b c d : ℕ, 2012 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 61, 0, 0, by norm_num⟩
private theorem exists_2013 : ∃ a b c d : ℕ, 2013 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 61, 1, 0, by norm_num⟩
private theorem exists_2014 : ∃ a b c d : ℕ, 2014 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 54, 0, 0, by norm_num⟩
private theorem exists_2015 : ∃ a b c d : ℕ, 2015 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 54, 1, 0, by norm_num⟩
private theorem exists_2016 : ∃ a b c d : ℕ, 2016 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 62, 3, 0, by norm_num⟩
private theorem exists_2017 : ∃ a b c d : ℕ, 2017 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 63, 0, 0, by norm_num⟩
private theorem exists_2018 : ∃ a b c d : ℕ, 2018 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 63, 0, 0, by norm_num⟩
private theorem exists_2019 : ∃ a b c d : ℕ, 2019 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 63, 1, 0, by norm_num⟩
private theorem exists_2020 : ∃ a b c d : ℕ, 2020 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 63, 0, 0, by norm_num⟩
private theorem exists_2021 : ∃ a b c d : ℕ, 2021 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 60, 0, 0, by norm_num⟩
private theorem exists_2022 : ∃ a b c d : ℕ, 2022 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 60, 1, 0, by norm_num⟩
private theorem exists_2023 : ∃ a b c d : ℕ, 2023 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 63, 0, 0, by norm_num⟩
private theorem exists_2024 : ∃ a b c d : ℕ, 2024 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 59, 0, 0, by norm_num⟩
private theorem exists_2025 : ∃ a b c d : ℕ, 2025 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 59, 1, 0, by norm_num⟩
private theorem exists_2026 : ∃ a b c d : ℕ, 2026 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨44, 45, 0, 0, by norm_num⟩
private theorem exists_2027 : ∃ a b c d : ℕ, 2027 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 63, 0, 0, by norm_num⟩
private theorem exists_2028 : ∃ a b c d : ℕ, 2028 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 61, 0, 0, by norm_num⟩
private theorem exists_2029 : ∃ a b c d : ℕ, 2029 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 61, 1, 0, by norm_num⟩
private theorem exists_2030 : ∃ a b c d : ℕ, 2030 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 51, 0, 0, by norm_num⟩
private theorem exists_2031 : ∃ a b c d : ℕ, 2031 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 51, 1, 0, by norm_num⟩
private theorem exists_2032 : ∃ a b c d : ℕ, 2032 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 63, 0, 0, by norm_num⟩
private theorem exists_2033 : ∃ a b c d : ℕ, 2033 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 63, 1, 0, by norm_num⟩
private theorem exists_2034 : ∃ a b c d : ℕ, 2034 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 63, 3, 0, by norm_num⟩
private theorem exists_2035 : ∃ a b c d : ℕ, 2035 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 63, 2, 0, by norm_num⟩
private theorem exists_2036 : ∃ a b c d : ℕ, 2036 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 60, 4, 0, by norm_num⟩
private theorem exists_2037 : ∃ a b c d : ℕ, 2037 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 58, 0, 0, by norm_num⟩
private theorem exists_2038 : ∃ a b c d : ℕ, 2038 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 63, 0, 0, by norm_num⟩
private theorem exists_2039 : ∃ a b c d : ℕ, 2039 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 63, 1, 0, by norm_num⟩
private theorem exists_2040 : ∃ a b c d : ℕ, 2040 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 58, 2, 0, by norm_num⟩
private theorem exists_2041 : ∃ a b c d : ℕ, 2041 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 60, 0, 0, by norm_num⟩
private theorem exists_2042 : ∃ a b c d : ℕ, 2042 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 60, 1, 0, by norm_num⟩
private theorem exists_2043 : ∃ a b c d : ℕ, 2043 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 61, 4, 0, by norm_num⟩
private theorem exists_2044 : ∃ a b c d : ℕ, 2044 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 60, 2, 0, by norm_num⟩
private theorem exists_2045 : ∃ a b c d : ℕ, 2045 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 63, 0, 0, by norm_num⟩
private theorem exists_2046 : ∃ a b c d : ℕ, 2046 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 49, 0, 0, by norm_num⟩
private theorem exists_2047 : ∃ a b c d : ℕ, 2047 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 59, 0, 0, by norm_num⟩
private theorem exists_2048 : ∃ a b c d : ℕ, 2048 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 59, 1, 0, by norm_num⟩
private theorem exists_2049 : ∃ a b c d : ℕ, 2049 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 49, 2, 0, by norm_num⟩
private theorem exists_2050 : ∃ a b c d : ℕ, 2050 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 59, 2, 0, by norm_num⟩
private theorem exists_2051 : ∃ a b c d : ℕ, 2051 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 63, 5, 0, by norm_num⟩
private theorem exists_2052 : ∃ a b c d : ℕ, 2052 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 63, 3, 0, by norm_num⟩
private theorem exists_2053 : ∃ a b c d : ℕ, 2053 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 63, 0, 0, by norm_num⟩
private theorem exists_2054 : ∃ a b c d : ℕ, 2054 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 63, 1, 0, by norm_num⟩
private theorem exists_2055 : ∃ a b c d : ℕ, 2055 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 59, 5, 0, by norm_num⟩
private theorem exists_2056 : ∃ a b c d : ℕ, 2056 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 50, 0, 0, by norm_num⟩
private theorem exists_2057 : ∃ a b c d : ℕ, 2057 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 50, 1, 0, by norm_num⟩
private theorem exists_2058 : ∃ a b c d : ℕ, 2058 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 63, 5, 0, by norm_num⟩
private theorem exists_2059 : ∃ a b c d : ℕ, 2059 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 62, 0, 0, by norm_num⟩
private theorem exists_2060 : ∃ a b c d : ℕ, 2060 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 57, 0, 0, by norm_num⟩
private theorem exists_2061 : ∃ a b c d : ℕ, 2061 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 57, 1, 0, by norm_num⟩
private theorem exists_2062 : ∃ a b c d : ℕ, 2062 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 63, 0, 0, by norm_num⟩
private theorem exists_2063 : ∃ a b c d : ℕ, 2063 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 61, 0, 0, by norm_num⟩
private theorem exists_2064 : ∃ a b c d : ℕ, 2064 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 61, 1, 0, by norm_num⟩
private theorem exists_2065 : ∃ a b c d : ℕ, 2065 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 63, 2, 0, by norm_num⟩
private theorem exists_2066 : ∃ a b c d : ℕ, 2066 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 61, 2, 0, by norm_num⟩
private theorem exists_2067 : ∃ a b c d : ℕ, 2067 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 57, 3, 0, by norm_num⟩
private theorem exists_2068 : ∃ a b c d : ℕ, 2068 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 51, 0, 0, by norm_num⟩
private theorem exists_2069 : ∃ a b c d : ℕ, 2069 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 55, 0, 0, by norm_num⟩
private theorem exists_2070 : ∃ a b c d : ℕ, 2070 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 55, 1, 0, by norm_num⟩

private theorem block_1921_1945 (n : ℕ) (hlo : 1921 ≤ n) (hhi : n ≤ 1945) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1921
  · exact exists_1922
  · exact exists_1923
  · exact exists_1924
  · exact exists_1925
  · exact exists_1926
  · exact exists_1927
  · exact exists_1928
  · exact exists_1929
  · exact exists_1930
  · exact exists_1931
  · exact exists_1932
  · exact exists_1933
  · exact exists_1934
  · exact exists_1935
  · exact exists_1936
  · exact exists_1937
  · exact exists_1938
  · exact exists_1939
  · exact exists_1940
  · exact exists_1941
  · exact exists_1942
  · exact exists_1943
  · exact exists_1944
  · exact exists_1945
private theorem block_1946_1970 (n : ℕ) (hlo : 1946 ≤ n) (hhi : n ≤ 1970) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1946
  · exact exists_1947
  · exact exists_1948
  · exact exists_1949
  · exact exists_1950
  · exact exists_1951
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
private theorem block_1971_1995 (n : ℕ) (hlo : 1971 ≤ n) (hhi : n ≤ 1995) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1971
  · exact exists_1972
  · exact exists_1973
  · exact exists_1974
  · exact exists_1975
  · exact exists_1976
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
private theorem block_1996_2020 (n : ℕ) (hlo : 1996 ≤ n) (hhi : n ≤ 2020) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1996
  · exact exists_1997
  · exact exists_1998
  · exact exists_1999
  · exact exists_2000
  · exact exists_2001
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
private theorem block_2021_2045 (n : ℕ) (hlo : 2021 ≤ n) (hhi : n ≤ 2045) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2021
  · exact exists_2022
  · exact exists_2023
  · exact exists_2024
  · exact exists_2025
  · exact exists_2026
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
private theorem block_2046_2070 (n : ℕ) (hlo : 2046 ≤ n) (hhi : n ≤ 2070) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2046
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050
  · exact exists_2051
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

private theorem of_range (n : ℕ) (hlo : 1921 ≤ n) (hN : n ≤ 2070) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 1946 with h1946 | h1946
  · exact block_1921_1945 n hlo (Nat.lt_succ_iff.mp h1946)
  rcases Nat.lt_or_ge n 1971 with h1971 | h1971
  · exact block_1946_1970 n h1946 (Nat.lt_succ_iff.mp h1971)
  rcases Nat.lt_or_ge n 1996 with h1996 | h1996
  · exact block_1971_1995 n h1971 (Nat.lt_succ_iff.mp h1996)
  rcases Nat.lt_or_ge n 2021 with h2021 | h2021
  · exact block_1996_2020 n h1996 (Nat.lt_succ_iff.mp h2021)
  rcases Nat.lt_or_ge n 2046 with h2046 | h2046
  · exact block_2021_2045 n h2021 (Nat.lt_succ_iff.mp h2046)
  exact block_2046_2070 n h2046 hN

def H1 : Prop := ∀ n : ℕ, 1920 < n → n ≤ 2070 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop := ∀ n : ℕ, 2070 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1921 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2070
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
