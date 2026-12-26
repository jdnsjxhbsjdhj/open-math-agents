import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219026.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2050 (cases in [1901, 2050]). -/

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1901 (ho : Odd 1901) : ∃ p : ℕ, p ≤ 1901 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1901 - p) ∧ Nat.Prime (2 * 1901 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 (ho : Odd 1902) : ∃ p : ℕ, p ≤ 1902 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1902 - p) ∧ Nat.Prime (2 * 1902 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1903 (ho : Odd 1903) : ∃ p : ℕ, p ≤ 1903 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1903 - p) ∧ Nat.Prime (2 * 1903 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 (ho : Odd 1904) : ∃ p : ℕ, p ≤ 1904 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1904 - p) ∧ Nat.Prime (2 * 1904 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1905 (ho : Odd 1905) : ∃ p : ℕ, p ≤ 1905 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1905 - p) ∧ Nat.Prime (2 * 1905 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 (ho : Odd 1906) : ∃ p : ℕ, p ≤ 1906 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1906 - p) ∧ Nat.Prime (2 * 1906 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1907 (ho : Odd 1907) : ∃ p : ℕ, p ≤ 1907 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1907 - p) ∧ Nat.Prime (2 * 1907 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 (ho : Odd 1908) : ∃ p : ℕ, p ≤ 1908 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1908 - p) ∧ Nat.Prime (2 * 1908 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1909 (ho : Odd 1909) : ∃ p : ℕ, p ≤ 1909 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1909 - p) ∧ Nat.Prime (2 * 1909 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 (ho : Odd 1910) : ∃ p : ℕ, p ≤ 1910 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1910 - p) ∧ Nat.Prime (2 * 1910 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1911 (ho : Odd 1911) : ∃ p : ℕ, p ≤ 1911 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1911 - p) ∧ Nat.Prime (2 * 1911 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 (ho : Odd 1912) : ∃ p : ℕ, p ≤ 1912 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1912 - p) ∧ Nat.Prime (2 * 1912 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1913 (ho : Odd 1913) : ∃ p : ℕ, p ≤ 1913 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1913 - p) ∧ Nat.Prime (2 * 1913 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 (ho : Odd 1914) : ∃ p : ℕ, p ≤ 1914 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1914 - p) ∧ Nat.Prime (2 * 1914 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1915 (ho : Odd 1915) : ∃ p : ℕ, p ≤ 1915 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1915 - p) ∧ Nat.Prime (2 * 1915 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 (ho : Odd 1916) : ∃ p : ℕ, p ≤ 1916 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1916 - p) ∧ Nat.Prime (2 * 1916 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1917 (ho : Odd 1917) : ∃ p : ℕ, p ≤ 1917 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1917 - p) ∧ Nat.Prime (2 * 1917 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 (ho : Odd 1918) : ∃ p : ℕ, p ≤ 1918 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1918 - p) ∧ Nat.Prime (2 * 1918 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1919 (ho : Odd 1919) : ∃ p : ℕ, p ≤ 1919 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1919 - p) ∧ Nat.Prime (2 * 1919 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 (ho : Odd 1920) : ∃ p : ℕ, p ≤ 1920 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1920 - p) ∧ Nat.Prime (2 * 1920 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1921 (ho : Odd 1921) : ∃ p : ℕ, p ≤ 1921 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1921 - p) ∧ Nat.Prime (2 * 1921 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 (ho : Odd 1922) : ∃ p : ℕ, p ≤ 1922 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1922 - p) ∧ Nat.Prime (2 * 1922 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1923 (ho : Odd 1923) : ∃ p : ℕ, p ≤ 1923 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1923 - p) ∧ Nat.Prime (2 * 1923 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 (ho : Odd 1924) : ∃ p : ℕ, p ≤ 1924 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1924 - p) ∧ Nat.Prime (2 * 1924 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1925 (ho : Odd 1925) : ∃ p : ℕ, p ≤ 1925 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1925 - p) ∧ Nat.Prime (2 * 1925 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 (ho : Odd 1926) : ∃ p : ℕ, p ≤ 1926 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1926 - p) ∧ Nat.Prime (2 * 1926 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1927 (ho : Odd 1927) : ∃ p : ℕ, p ≤ 1927 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1927 - p) ∧ Nat.Prime (2 * 1927 + p - 2) :=
  ⟨241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 (ho : Odd 1928) : ∃ p : ℕ, p ≤ 1928 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1928 - p) ∧ Nat.Prime (2 * 1928 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1929 (ho : Odd 1929) : ∃ p : ℕ, p ≤ 1929 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1929 - p) ∧ Nat.Prime (2 * 1929 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 (ho : Odd 1930) : ∃ p : ℕ, p ≤ 1930 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1930 - p) ∧ Nat.Prime (2 * 1930 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1931 (ho : Odd 1931) : ∃ p : ℕ, p ≤ 1931 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1931 - p) ∧ Nat.Prime (2 * 1931 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 (ho : Odd 1932) : ∃ p : ℕ, p ≤ 1932 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1932 - p) ∧ Nat.Prime (2 * 1932 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1933 (ho : Odd 1933) : ∃ p : ℕ, p ≤ 1933 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1933 - p) ∧ Nat.Prime (2 * 1933 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 (ho : Odd 1934) : ∃ p : ℕ, p ≤ 1934 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1934 - p) ∧ Nat.Prime (2 * 1934 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1935 (ho : Odd 1935) : ∃ p : ℕ, p ≤ 1935 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1935 - p) ∧ Nat.Prime (2 * 1935 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 (ho : Odd 1936) : ∃ p : ℕ, p ≤ 1936 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1936 - p) ∧ Nat.Prime (2 * 1936 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1937 (ho : Odd 1937) : ∃ p : ℕ, p ≤ 1937 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1937 - p) ∧ Nat.Prime (2 * 1937 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 (ho : Odd 1938) : ∃ p : ℕ, p ≤ 1938 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1938 - p) ∧ Nat.Prime (2 * 1938 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1939 (ho : Odd 1939) : ∃ p : ℕ, p ≤ 1939 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1939 - p) ∧ Nat.Prime (2 * 1939 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 (ho : Odd 1940) : ∃ p : ℕ, p ≤ 1940 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1940 - p) ∧ Nat.Prime (2 * 1940 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1941 (ho : Odd 1941) : ∃ p : ℕ, p ≤ 1941 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1941 - p) ∧ Nat.Prime (2 * 1941 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 (ho : Odd 1942) : ∃ p : ℕ, p ≤ 1942 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1942 - p) ∧ Nat.Prime (2 * 1942 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1943 (ho : Odd 1943) : ∃ p : ℕ, p ≤ 1943 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1943 - p) ∧ Nat.Prime (2 * 1943 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 (ho : Odd 1944) : ∃ p : ℕ, p ≤ 1944 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1944 - p) ∧ Nat.Prime (2 * 1944 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1945 (ho : Odd 1945) : ∃ p : ℕ, p ≤ 1945 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1945 - p) ∧ Nat.Prime (2 * 1945 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 (ho : Odd 1946) : ∃ p : ℕ, p ≤ 1946 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1946 - p) ∧ Nat.Prime (2 * 1946 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1947 (ho : Odd 1947) : ∃ p : ℕ, p ≤ 1947 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1947 - p) ∧ Nat.Prime (2 * 1947 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 (ho : Odd 1948) : ∃ p : ℕ, p ≤ 1948 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1948 - p) ∧ Nat.Prime (2 * 1948 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1949 (ho : Odd 1949) : ∃ p : ℕ, p ≤ 1949 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1949 - p) ∧ Nat.Prime (2 * 1949 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 (ho : Odd 1950) : ∃ p : ℕ, p ≤ 1950 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1950 - p) ∧ Nat.Prime (2 * 1950 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1951 (ho : Odd 1951) : ∃ p : ℕ, p ≤ 1951 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1951 - p) ∧ Nat.Prime (2 * 1951 + p - 2) :=
  ⟨193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 (ho : Odd 1952) : ∃ p : ℕ, p ≤ 1952 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1952 - p) ∧ Nat.Prime (2 * 1952 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1953 (ho : Odd 1953) : ∃ p : ℕ, p ≤ 1953 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1953 - p) ∧ Nat.Prime (2 * 1953 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 (ho : Odd 1954) : ∃ p : ℕ, p ≤ 1954 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1954 - p) ∧ Nat.Prime (2 * 1954 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1955 (ho : Odd 1955) : ∃ p : ℕ, p ≤ 1955 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1955 - p) ∧ Nat.Prime (2 * 1955 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 (ho : Odd 1956) : ∃ p : ℕ, p ≤ 1956 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1956 - p) ∧ Nat.Prime (2 * 1956 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1957 (ho : Odd 1957) : ∃ p : ℕ, p ≤ 1957 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1957 - p) ∧ Nat.Prime (2 * 1957 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 (ho : Odd 1958) : ∃ p : ℕ, p ≤ 1958 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1958 - p) ∧ Nat.Prime (2 * 1958 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1959 (ho : Odd 1959) : ∃ p : ℕ, p ≤ 1959 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1959 - p) ∧ Nat.Prime (2 * 1959 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 (ho : Odd 1960) : ∃ p : ℕ, p ≤ 1960 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1960 - p) ∧ Nat.Prime (2 * 1960 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1961 (ho : Odd 1961) : ∃ p : ℕ, p ≤ 1961 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1961 - p) ∧ Nat.Prime (2 * 1961 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 (ho : Odd 1962) : ∃ p : ℕ, p ≤ 1962 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1962 - p) ∧ Nat.Prime (2 * 1962 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1963 (ho : Odd 1963) : ∃ p : ℕ, p ≤ 1963 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1963 - p) ∧ Nat.Prime (2 * 1963 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 (ho : Odd 1964) : ∃ p : ℕ, p ≤ 1964 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1964 - p) ∧ Nat.Prime (2 * 1964 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1965 (ho : Odd 1965) : ∃ p : ℕ, p ≤ 1965 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1965 - p) ∧ Nat.Prime (2 * 1965 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 (ho : Odd 1966) : ∃ p : ℕ, p ≤ 1966 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1966 - p) ∧ Nat.Prime (2 * 1966 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1967 (ho : Odd 1967) : ∃ p : ℕ, p ≤ 1967 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1967 - p) ∧ Nat.Prime (2 * 1967 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 (ho : Odd 1968) : ∃ p : ℕ, p ≤ 1968 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1968 - p) ∧ Nat.Prime (2 * 1968 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1969 (ho : Odd 1969) : ∃ p : ℕ, p ≤ 1969 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1969 - p) ∧ Nat.Prime (2 * 1969 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 (ho : Odd 1970) : ∃ p : ℕ, p ≤ 1970 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1970 - p) ∧ Nat.Prime (2 * 1970 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1971 (ho : Odd 1971) : ∃ p : ℕ, p ≤ 1971 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1971 - p) ∧ Nat.Prime (2 * 1971 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 (ho : Odd 1972) : ∃ p : ℕ, p ≤ 1972 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1972 - p) ∧ Nat.Prime (2 * 1972 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1973 (ho : Odd 1973) : ∃ p : ℕ, p ≤ 1973 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1973 - p) ∧ Nat.Prime (2 * 1973 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 (ho : Odd 1974) : ∃ p : ℕ, p ≤ 1974 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1974 - p) ∧ Nat.Prime (2 * 1974 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1975 (ho : Odd 1975) : ∃ p : ℕ, p ≤ 1975 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1975 - p) ∧ Nat.Prime (2 * 1975 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 (ho : Odd 1976) : ∃ p : ℕ, p ≤ 1976 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1976 - p) ∧ Nat.Prime (2 * 1976 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1977 (ho : Odd 1977) : ∃ p : ℕ, p ≤ 1977 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1977 - p) ∧ Nat.Prime (2 * 1977 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 (ho : Odd 1978) : ∃ p : ℕ, p ≤ 1978 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1978 - p) ∧ Nat.Prime (2 * 1978 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1979 (ho : Odd 1979) : ∃ p : ℕ, p ≤ 1979 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1979 - p) ∧ Nat.Prime (2 * 1979 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 (ho : Odd 1980) : ∃ p : ℕ, p ≤ 1980 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1980 - p) ∧ Nat.Prime (2 * 1980 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1981 (ho : Odd 1981) : ∃ p : ℕ, p ≤ 1981 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1981 - p) ∧ Nat.Prime (2 * 1981 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 (ho : Odd 1982) : ∃ p : ℕ, p ≤ 1982 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1982 - p) ∧ Nat.Prime (2 * 1982 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1983 (ho : Odd 1983) : ∃ p : ℕ, p ≤ 1983 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1983 - p) ∧ Nat.Prime (2 * 1983 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 (ho : Odd 1984) : ∃ p : ℕ, p ≤ 1984 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1984 - p) ∧ Nat.Prime (2 * 1984 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1985 (ho : Odd 1985) : ∃ p : ℕ, p ≤ 1985 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1985 - p) ∧ Nat.Prime (2 * 1985 + p - 2) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 (ho : Odd 1986) : ∃ p : ℕ, p ≤ 1986 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1986 - p) ∧ Nat.Prime (2 * 1986 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1987 (ho : Odd 1987) : ∃ p : ℕ, p ≤ 1987 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1987 - p) ∧ Nat.Prime (2 * 1987 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 (ho : Odd 1988) : ∃ p : ℕ, p ≤ 1988 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1988 - p) ∧ Nat.Prime (2 * 1988 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1989 (ho : Odd 1989) : ∃ p : ℕ, p ≤ 1989 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1989 - p) ∧ Nat.Prime (2 * 1989 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 (ho : Odd 1990) : ∃ p : ℕ, p ≤ 1990 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1990 - p) ∧ Nat.Prime (2 * 1990 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1991 (ho : Odd 1991) : ∃ p : ℕ, p ≤ 1991 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1991 - p) ∧ Nat.Prime (2 * 1991 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 (ho : Odd 1992) : ∃ p : ℕ, p ≤ 1992 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1992 - p) ∧ Nat.Prime (2 * 1992 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1993 (ho : Odd 1993) : ∃ p : ℕ, p ≤ 1993 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1993 - p) ∧ Nat.Prime (2 * 1993 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 (ho : Odd 1994) : ∃ p : ℕ, p ≤ 1994 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1994 - p) ∧ Nat.Prime (2 * 1994 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1995 (ho : Odd 1995) : ∃ p : ℕ, p ≤ 1995 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1995 - p) ∧ Nat.Prime (2 * 1995 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 (ho : Odd 1996) : ∃ p : ℕ, p ≤ 1996 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1996 - p) ∧ Nat.Prime (2 * 1996 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1997 (ho : Odd 1997) : ∃ p : ℕ, p ≤ 1997 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1997 - p) ∧ Nat.Prime (2 * 1997 + p - 2) :=
  ⟨227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 (ho : Odd 1998) : ∃ p : ℕ, p ≤ 1998 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1998 - p) ∧ Nat.Prime (2 * 1998 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1999 (ho : Odd 1999) : ∃ p : ℕ, p ≤ 1999 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1999 - p) ∧ Nat.Prime (2 * 1999 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 (ho : Odd 2000) : ∃ p : ℕ, p ≤ 2000 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2000 - p) ∧ Nat.Prime (2 * 2000 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2001 (ho : Odd 2001) : ∃ p : ℕ, p ≤ 2001 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2001 - p) ∧ Nat.Prime (2 * 2001 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 (ho : Odd 2002) : ∃ p : ℕ, p ≤ 2002 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2002 - p) ∧ Nat.Prime (2 * 2002 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2003 (ho : Odd 2003) : ∃ p : ℕ, p ≤ 2003 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2003 - p) ∧ Nat.Prime (2 * 2003 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 (ho : Odd 2004) : ∃ p : ℕ, p ≤ 2004 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2004 - p) ∧ Nat.Prime (2 * 2004 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2005 (ho : Odd 2005) : ∃ p : ℕ, p ≤ 2005 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2005 - p) ∧ Nat.Prime (2 * 2005 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 (ho : Odd 2006) : ∃ p : ℕ, p ≤ 2006 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2006 - p) ∧ Nat.Prime (2 * 2006 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2007 (ho : Odd 2007) : ∃ p : ℕ, p ≤ 2007 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2007 - p) ∧ Nat.Prime (2 * 2007 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 (ho : Odd 2008) : ∃ p : ℕ, p ≤ 2008 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2008 - p) ∧ Nat.Prime (2 * 2008 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2009 (ho : Odd 2009) : ∃ p : ℕ, p ≤ 2009 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2009 - p) ∧ Nat.Prime (2 * 2009 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 (ho : Odd 2010) : ∃ p : ℕ, p ≤ 2010 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2010 - p) ∧ Nat.Prime (2 * 2010 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2011 (ho : Odd 2011) : ∃ p : ℕ, p ≤ 2011 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2011 - p) ∧ Nat.Prime (2 * 2011 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 (ho : Odd 2012) : ∃ p : ℕ, p ≤ 2012 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2012 - p) ∧ Nat.Prime (2 * 2012 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2013 (ho : Odd 2013) : ∃ p : ℕ, p ≤ 2013 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2013 - p) ∧ Nat.Prime (2 * 2013 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 (ho : Odd 2014) : ∃ p : ℕ, p ≤ 2014 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2014 - p) ∧ Nat.Prime (2 * 2014 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2015 (ho : Odd 2015) : ∃ p : ℕ, p ≤ 2015 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2015 - p) ∧ Nat.Prime (2 * 2015 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 (ho : Odd 2016) : ∃ p : ℕ, p ≤ 2016 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2016 - p) ∧ Nat.Prime (2 * 2016 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2017 (ho : Odd 2017) : ∃ p : ℕ, p ≤ 2017 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2017 - p) ∧ Nat.Prime (2 * 2017 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 (ho : Odd 2018) : ∃ p : ℕ, p ≤ 2018 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2018 - p) ∧ Nat.Prime (2 * 2018 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2019 (ho : Odd 2019) : ∃ p : ℕ, p ≤ 2019 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2019 - p) ∧ Nat.Prime (2 * 2019 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 (ho : Odd 2020) : ∃ p : ℕ, p ≤ 2020 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2020 - p) ∧ Nat.Prime (2 * 2020 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2021 (ho : Odd 2021) : ∃ p : ℕ, p ≤ 2021 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2021 - p) ∧ Nat.Prime (2 * 2021 + p - 2) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 (ho : Odd 2022) : ∃ p : ℕ, p ≤ 2022 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2022 - p) ∧ Nat.Prime (2 * 2022 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2023 (ho : Odd 2023) : ∃ p : ℕ, p ≤ 2023 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2023 - p) ∧ Nat.Prime (2 * 2023 + p - 2) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 (ho : Odd 2024) : ∃ p : ℕ, p ≤ 2024 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2024 - p) ∧ Nat.Prime (2 * 2024 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2025 (ho : Odd 2025) : ∃ p : ℕ, p ≤ 2025 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2025 - p) ∧ Nat.Prime (2 * 2025 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 (ho : Odd 2026) : ∃ p : ℕ, p ≤ 2026 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2026 - p) ∧ Nat.Prime (2 * 2026 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2027 (ho : Odd 2027) : ∃ p : ℕ, p ≤ 2027 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2027 - p) ∧ Nat.Prime (2 * 2027 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 (ho : Odd 2028) : ∃ p : ℕ, p ≤ 2028 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2028 - p) ∧ Nat.Prime (2 * 2028 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2029 (ho : Odd 2029) : ∃ p : ℕ, p ≤ 2029 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2029 - p) ∧ Nat.Prime (2 * 2029 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 (ho : Odd 2030) : ∃ p : ℕ, p ≤ 2030 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2030 - p) ∧ Nat.Prime (2 * 2030 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2031 (ho : Odd 2031) : ∃ p : ℕ, p ≤ 2031 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2031 - p) ∧ Nat.Prime (2 * 2031 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 (ho : Odd 2032) : ∃ p : ℕ, p ≤ 2032 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2032 - p) ∧ Nat.Prime (2 * 2032 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2033 (ho : Odd 2033) : ∃ p : ℕ, p ≤ 2033 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2033 - p) ∧ Nat.Prime (2 * 2033 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 (ho : Odd 2034) : ∃ p : ℕ, p ≤ 2034 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2034 - p) ∧ Nat.Prime (2 * 2034 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2035 (ho : Odd 2035) : ∃ p : ℕ, p ≤ 2035 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2035 - p) ∧ Nat.Prime (2 * 2035 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 (ho : Odd 2036) : ∃ p : ℕ, p ≤ 2036 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2036 - p) ∧ Nat.Prime (2 * 2036 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2037 (ho : Odd 2037) : ∃ p : ℕ, p ≤ 2037 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2037 - p) ∧ Nat.Prime (2 * 2037 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 (ho : Odd 2038) : ∃ p : ℕ, p ≤ 2038 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2038 - p) ∧ Nat.Prime (2 * 2038 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2039 (ho : Odd 2039) : ∃ p : ℕ, p ≤ 2039 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2039 - p) ∧ Nat.Prime (2 * 2039 + p - 2) :=
  ⟨167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 (ho : Odd 2040) : ∃ p : ℕ, p ≤ 2040 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2040 - p) ∧ Nat.Prime (2 * 2040 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2041 (ho : Odd 2041) : ∃ p : ℕ, p ≤ 2041 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2041 - p) ∧ Nat.Prime (2 * 2041 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 (ho : Odd 2042) : ∃ p : ℕ, p ≤ 2042 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2042 - p) ∧ Nat.Prime (2 * 2042 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2043 (ho : Odd 2043) : ∃ p : ℕ, p ≤ 2043 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2043 - p) ∧ Nat.Prime (2 * 2043 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 (ho : Odd 2044) : ∃ p : ℕ, p ≤ 2044 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2044 - p) ∧ Nat.Prime (2 * 2044 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2045 (ho : Odd 2045) : ∃ p : ℕ, p ≤ 2045 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2045 - p) ∧ Nat.Prime (2 * 2045 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 (ho : Odd 2046) : ∃ p : ℕ, p ≤ 2046 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2046 - p) ∧ Nat.Prime (2 * 2046 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2047 (ho : Odd 2047) : ∃ p : ℕ, p ≤ 2047 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2047 - p) ∧ Nat.Prime (2 * 2047 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 (ho : Odd 2048) : ∃ p : ℕ, p ≤ 2048 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2048 - p) ∧ Nat.Prime (2 * 2048 + p - 2) :=
  absurd ho (by decide)
private theorem exists_2049 (ho : Odd 2049) : ∃ p : ℕ, p ≤ 2049 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2049 - p) ∧ Nat.Prime (2 * 2049 + p - 2) :=
  ⟨277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 (ho : Odd 2050) : ∃ p : ℕ, p ≤ 2050 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2050 - p) ∧ Nat.Prime (2 * 2050 + p - 2) :=
  absurd ho (by decide)

private theorem block_1901_1925 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1925) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1901 h1
  · exact exists_1902 h1
  · exact exists_1903 h1
  · exact exists_1904 h1
  · exact exists_1905 h1
  · exact exists_1906 h1
  · exact exists_1907 h1
  · exact exists_1908 h1
  · exact exists_1909 h1
  · exact exists_1910 h1
  · exact exists_1911 h1
  · exact exists_1912 h1
  · exact exists_1913 h1
  · exact exists_1914 h1
  · exact exists_1915 h1
  · exact exists_1916 h1
  · exact exists_1917 h1
  · exact exists_1918 h1
  · exact exists_1919 h1
  · exact exists_1920 h1
  · exact exists_1921 h1
  · exact exists_1922 h1
  · exact exists_1923 h1
  · exact exists_1924 h1
  · exact exists_1925 h1
private theorem block_1926_1950 (n : ℕ) (hlo : 1926 ≤ n) (hhi : n ≤ 1950) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1926 h1
  · exact exists_1927 h1
  · exact exists_1928 h1
  · exact exists_1929 h1
  · exact exists_1930 h1
  · exact exists_1931 h1
  · exact exists_1932 h1
  · exact exists_1933 h1
  · exact exists_1934 h1
  · exact exists_1935 h1
  · exact exists_1936 h1
  · exact exists_1937 h1
  · exact exists_1938 h1
  · exact exists_1939 h1
  · exact exists_1940 h1
  · exact exists_1941 h1
  · exact exists_1942 h1
  · exact exists_1943 h1
  · exact exists_1944 h1
  · exact exists_1945 h1
  · exact exists_1946 h1
  · exact exists_1947 h1
  · exact exists_1948 h1
  · exact exists_1949 h1
  · exact exists_1950 h1
private theorem block_1951_1975 (n : ℕ) (hlo : 1951 ≤ n) (hhi : n ≤ 1975) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1951 h1
  · exact exists_1952 h1
  · exact exists_1953 h1
  · exact exists_1954 h1
  · exact exists_1955 h1
  · exact exists_1956 h1
  · exact exists_1957 h1
  · exact exists_1958 h1
  · exact exists_1959 h1
  · exact exists_1960 h1
  · exact exists_1961 h1
  · exact exists_1962 h1
  · exact exists_1963 h1
  · exact exists_1964 h1
  · exact exists_1965 h1
  · exact exists_1966 h1
  · exact exists_1967 h1
  · exact exists_1968 h1
  · exact exists_1969 h1
  · exact exists_1970 h1
  · exact exists_1971 h1
  · exact exists_1972 h1
  · exact exists_1973 h1
  · exact exists_1974 h1
  · exact exists_1975 h1
private theorem block_1976_2000 (n : ℕ) (hlo : 1976 ≤ n) (hhi : n ≤ 2000) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1976 h1
  · exact exists_1977 h1
  · exact exists_1978 h1
  · exact exists_1979 h1
  · exact exists_1980 h1
  · exact exists_1981 h1
  · exact exists_1982 h1
  · exact exists_1983 h1
  · exact exists_1984 h1
  · exact exists_1985 h1
  · exact exists_1986 h1
  · exact exists_1987 h1
  · exact exists_1988 h1
  · exact exists_1989 h1
  · exact exists_1990 h1
  · exact exists_1991 h1
  · exact exists_1992 h1
  · exact exists_1993 h1
  · exact exists_1994 h1
  · exact exists_1995 h1
  · exact exists_1996 h1
  · exact exists_1997 h1
  · exact exists_1998 h1
  · exact exists_1999 h1
  · exact exists_2000 h1
private theorem block_2001_2025 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2025) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2001 h1
  · exact exists_2002 h1
  · exact exists_2003 h1
  · exact exists_2004 h1
  · exact exists_2005 h1
  · exact exists_2006 h1
  · exact exists_2007 h1
  · exact exists_2008 h1
  · exact exists_2009 h1
  · exact exists_2010 h1
  · exact exists_2011 h1
  · exact exists_2012 h1
  · exact exists_2013 h1
  · exact exists_2014 h1
  · exact exists_2015 h1
  · exact exists_2016 h1
  · exact exists_2017 h1
  · exact exists_2018 h1
  · exact exists_2019 h1
  · exact exists_2020 h1
  · exact exists_2021 h1
  · exact exists_2022 h1
  · exact exists_2023 h1
  · exact exists_2024 h1
  · exact exists_2025 h1
private theorem block_2026_2050 (n : ℕ) (hlo : 2026 ≤ n) (hhi : n ≤ 2050) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2026 h1
  · exact exists_2027 h1
  · exact exists_2028 h1
  · exact exists_2029 h1
  · exact exists_2030 h1
  · exact exists_2031 h1
  · exact exists_2032 h1
  · exact exists_2033 h1
  · exact exists_2034 h1
  · exact exists_2035 h1
  · exact exists_2036 h1
  · exact exists_2037 h1
  · exact exists_2038 h1
  · exact exists_2039 h1
  · exact exists_2040 h1
  · exact exists_2041 h1
  · exact exists_2042 h1
  · exact exists_2043 h1
  · exact exists_2044 h1
  · exact exists_2045 h1
  · exact exists_2046 h1
  · exact exists_2047 h1
  · exact exists_2048 h1
  · exact exists_2049 h1
  · exact exists_2050 h1

private theorem of_range (n : ℕ) (hlo : 1901 ≤ n) (hN : n ≤ 2050) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  rcases Nat.lt_or_ge n 1926 with h1926 | h1926
  · exact block_1901_1925 n hlo (Nat.lt_succ_iff.mp h1926) h0 h1
  rcases Nat.lt_or_ge n 1951 with h1951 | h1951
  · exact block_1926_1950 n h1926 (Nat.lt_succ_iff.mp h1951) h0 h1
  rcases Nat.lt_or_ge n 1976 with h1976 | h1976
  · exact block_1951_1975 n h1951 (Nat.lt_succ_iff.mp h1976) h0 h1
  rcases Nat.lt_or_ge n 2001 with h2001 | h2001
  · exact block_1976_2000 n h1976 (Nat.lt_succ_iff.mp h2001) h0 h1
  rcases Nat.lt_or_ge n 2026 with h2026 | h2026
  · exact block_2001_2025 n h2001 (Nat.lt_succ_iff.mp h2026) h0 h1
  exact block_2026_2050 n h2026 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1900 < n → n ≤ 2050 → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

def H2 : Prop := ∀ n : ℕ, 2050 < n → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1901 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 2050
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
