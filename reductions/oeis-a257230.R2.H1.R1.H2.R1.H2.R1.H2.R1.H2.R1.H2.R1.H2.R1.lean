import OMAReductions.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 2050 (cases in [1901, 2050]). -/

namespace OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1901 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1901^2 ∧ 1901^2 < q ∧ q-p < 1901 :=
  ⟨3611941, 3613807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1902^2 ∧ 1902^2 < q ∧ q-p < 1902 :=
  ⟨3615709, 3617609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1903^2 ∧ 1903^2 < q ∧ q-p < 1903 :=
  ⟨3619571, 3621461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1904^2 ∧ 1904^2 < q ∧ q-p < 1904 :=
  ⟨3623353, 3625229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1905^2 ∧ 1905^2 < q ∧ q-p < 1905 :=
  ⟨3627139, 3629027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1906^2 ∧ 1906^2 < q ∧ q-p < 1906 :=
  ⟨3630983, 3632879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1907^2 ∧ 1907^2 < q ∧ q-p < 1907 :=
  ⟨3634777, 3636667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1908^2 ∧ 1908^2 < q ∧ q-p < 1908 :=
  ⟨3638573, 3640471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1909 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1909^2 ∧ 1909^2 < q ∧ q-p < 1909 :=
  ⟨3642427, 3644297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1910^2 ∧ 1910^2 < q ∧ q-p < 1910 :=
  ⟨3646219, 3648101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1911^2 ∧ 1911^2 < q ∧ q-p < 1911 :=
  ⟨3650051, 3651929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1912^2 ∧ 1912^2 < q ∧ q-p < 1912 :=
  ⟨3653851, 3655747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1913^2 ∧ 1913^2 < q ∧ q-p < 1913 :=
  ⟨3657677, 3659587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1914^2 ∧ 1914^2 < q ∧ q-p < 1914 :=
  ⟨3661507, 3663419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1915^2 ∧ 1915^2 < q ∧ q-p < 1915 :=
  ⟨3665317, 3667231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1916^2 ∧ 1916^2 < q ∧ q-p < 1916 :=
  ⟨3669163, 3671069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1917^2 ∧ 1917^2 < q ∧ q-p < 1917 :=
  ⟨3672997, 3674897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1918^2 ∧ 1918^2 < q ∧ q-p < 1918 :=
  ⟨3676831, 3678743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1919 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1919^2 ∧ 1919^2 < q ∧ q-p < 1919 :=
  ⟨3680657, 3682571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1920^2 ∧ 1920^2 < q ∧ q-p < 1920 :=
  ⟨3684487, 3686401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1921^2 ∧ 1921^2 < q ∧ q-p < 1921 :=
  ⟨3688331, 3690251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1922^2 ∧ 1922^2 < q ∧ q-p < 1922 :=
  ⟨3692177, 3694091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1923^2 ∧ 1923^2 < q ∧ q-p < 1923 :=
  ⟨3696019, 3697933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1924^2 ∧ 1924^2 < q ∧ q-p < 1924 :=
  ⟨3699869, 3701779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1925^2 ∧ 1925^2 < q ∧ q-p < 1925 :=
  ⟨3703723, 3705629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1926^2 ∧ 1926^2 < q ∧ q-p < 1926 :=
  ⟨3707573, 3709487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1927^2 ∧ 1927^2 < q ∧ q-p < 1927 :=
  ⟨3711473, 3713387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1928^2 ∧ 1928^2 < q ∧ q-p < 1928 :=
  ⟨3715307, 3717209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1929 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1929^2 ∧ 1929^2 < q ∧ q-p < 1929 :=
  ⟨3719153, 3721049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1930^2 ∧ 1930^2 < q ∧ q-p < 1930 :=
  ⟨3723001, 3724907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1931^2 ∧ 1931^2 < q ∧ q-p < 1931 :=
  ⟨3726871, 3728779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1932^2 ∧ 1932^2 < q ∧ q-p < 1932 :=
  ⟨3730703, 3732629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1933^2 ∧ 1933^2 < q ∧ q-p < 1933 :=
  ⟨3734569, 3736501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1934^2 ∧ 1934^2 < q ∧ q-p < 1934 :=
  ⟨3738451, 3740371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1935^2 ∧ 1935^2 < q ∧ q-p < 1935 :=
  ⟨3742301, 3744227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1936^2 ∧ 1936^2 < q ∧ q-p < 1936 :=
  ⟨3746167, 3748099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1937 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1937^2 ∧ 1937^2 < q ∧ q-p < 1937 :=
  ⟨3750079, 3752009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1938^2 ∧ 1938^2 < q ∧ q-p < 1938 :=
  ⟨3753913, 3755849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1939 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1939^2 ∧ 1939^2 < q ∧ q-p < 1939 :=
  ⟨3757807, 3759727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1940^2 ∧ 1940^2 < q ∧ q-p < 1940 :=
  ⟨3761669, 3763601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1941 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1941^2 ∧ 1941^2 < q ∧ q-p < 1941 :=
  ⟨3765547, 3767483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1942^2 ∧ 1942^2 < q ∧ q-p < 1942 :=
  ⟨3769439, 3771377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1943 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1943^2 ∧ 1943^2 < q ∧ q-p < 1943 :=
  ⟨3773359, 3775297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1944^2 ∧ 1944^2 < q ∧ q-p < 1944 :=
  ⟨3777217, 3779159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1945 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1945^2 ∧ 1945^2 < q ∧ q-p < 1945 :=
  ⟨3781117, 3783041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1946^2 ∧ 1946^2 < q ∧ q-p < 1946 :=
  ⟨3784987, 3786919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1947 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1947^2 ∧ 1947^2 < q ∧ q-p < 1947 :=
  ⟨3788963, 3790889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1948^2 ∧ 1948^2 < q ∧ q-p < 1948 :=
  ⟨3792773, 3794711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1949 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1949^2 ∧ 1949^2 < q ∧ q-p < 1949 :=
  ⟨3796693, 3798629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1950^2 ∧ 1950^2 < q ∧ q-p < 1950 :=
  ⟨3800579, 3802511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1951 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1951^2 ∧ 1951^2 < q ∧ q-p < 1951 :=
  ⟨3804473, 3806423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1952^2 ∧ 1952^2 < q ∧ q-p < 1952 :=
  ⟨3808397, 3810319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1953 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1953^2 ∧ 1953^2 < q ∧ q-p < 1953 :=
  ⟨3812261, 3814211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1954^2 ∧ 1954^2 < q ∧ q-p < 1954 :=
  ⟨3816173, 3818123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1955 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1955^2 ∧ 1955^2 < q ∧ q-p < 1955 :=
  ⟨3820097, 3822029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1956^2 ∧ 1956^2 < q ∧ q-p < 1956 :=
  ⟨3824017, 3825947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1957 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1957^2 ∧ 1957^2 < q ∧ q-p < 1957 :=
  ⟨3827897, 3829853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1958^2 ∧ 1958^2 < q ∧ q-p < 1958 :=
  ⟨3831827, 3833777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1959 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1959^2 ∧ 1959^2 < q ∧ q-p < 1959 :=
  ⟨3835747, 3837689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1960^2 ∧ 1960^2 < q ∧ q-p < 1960 :=
  ⟨3839651, 3841603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1961 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1961^2 ∧ 1961^2 < q ∧ q-p < 1961 :=
  ⟨3843577, 3845537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1962^2 ∧ 1962^2 < q ∧ q-p < 1962 :=
  ⟨3847549, 3849467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1963 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1963^2 ∧ 1963^2 < q ∧ q-p < 1963 :=
  ⟨3851423, 3853379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1964^2 ∧ 1964^2 < q ∧ q-p < 1964 :=
  ⟨3855359, 3857297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1965 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1965^2 ∧ 1965^2 < q ∧ q-p < 1965 :=
  ⟨3859277, 3861233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1966^2 ∧ 1966^2 < q ∧ q-p < 1966 :=
  ⟨3863201, 3865157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1967 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1967^2 ∧ 1967^2 < q ∧ q-p < 1967 :=
  ⟨3867137, 3869101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1968^2 ∧ 1968^2 < q ∧ q-p < 1968 :=
  ⟨3871081, 3873041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1969 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1969^2 ∧ 1969^2 < q ∧ q-p < 1969 :=
  ⟨3875041, 3876973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1970^2 ∧ 1970^2 < q ∧ q-p < 1970 :=
  ⟨3878947, 3880901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1971 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1971^2 ∧ 1971^2 < q ∧ q-p < 1971 :=
  ⟨3882877, 3884843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1972^2 ∧ 1972^2 < q ∧ q-p < 1972 :=
  ⟨3886867, 3888823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1973 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1973^2 ∧ 1973^2 < q ∧ q-p < 1973 :=
  ⟨3890771, 3892741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1974^2 ∧ 1974^2 < q ∧ q-p < 1974 :=
  ⟨3894707, 3896677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1975 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1975^2 ∧ 1975^2 < q ∧ q-p < 1975 :=
  ⟨3898717, 3900649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1976^2 ∧ 1976^2 < q ∧ q-p < 1976 :=
  ⟨3902641, 3904591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1977 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1977^2 ∧ 1977^2 < q ∧ q-p < 1977 :=
  ⟨3906563, 3908537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1978^2 ∧ 1978^2 < q ∧ q-p < 1978 :=
  ⟨3910513, 3912487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1979 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1979^2 ∧ 1979^2 < q ∧ q-p < 1979 :=
  ⟨3914503, 3916453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1980^2 ∧ 1980^2 < q ∧ q-p < 1980 :=
  ⟨3918443, 3920401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1981 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1981^2 ∧ 1981^2 < q ∧ q-p < 1981 :=
  ⟨3922433, 3924409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1982^2 ∧ 1982^2 < q ∧ q-p < 1982 :=
  ⟨3926423, 3928361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1983 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1983^2 ∧ 1983^2 < q ∧ q-p < 1983 :=
  ⟨3930323, 3932303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1984^2 ∧ 1984^2 < q ∧ q-p < 1984 :=
  ⟨3934289, 3936271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1985 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1985^2 ∧ 1985^2 < q ∧ q-p < 1985 :=
  ⟨3938251, 3940231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1986^2 ∧ 1986^2 < q ∧ q-p < 1986 :=
  ⟨3942241, 3944219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1987 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1987^2 ∧ 1987^2 < q ∧ q-p < 1987 :=
  ⟨3946211, 3948173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1988^2 ∧ 1988^2 < q ∧ q-p < 1988 :=
  ⟨3950179, 3952163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1989 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1989^2 ∧ 1989^2 < q ∧ q-p < 1989 :=
  ⟨3954199, 3956143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1990^2 ∧ 1990^2 < q ∧ q-p < 1990 :=
  ⟨3958147, 3960101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1991 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1991^2 ∧ 1991^2 < q ∧ q-p < 1991 :=
  ⟨3962107, 3964087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1992^2 ∧ 1992^2 < q ∧ q-p < 1992 :=
  ⟨3966089, 3968071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1993 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1993^2 ∧ 1993^2 < q ∧ q-p < 1993 :=
  ⟨3970097, 3972071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1994^2 ∧ 1994^2 < q ∧ q-p < 1994 :=
  ⟨3974053, 3976043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1995 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1995^2 ∧ 1995^2 < q ∧ q-p < 1995 :=
  ⟨3978043, 3980027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1996^2 ∧ 1996^2 < q ∧ q-p < 1996 :=
  ⟨3982037, 3984031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1997 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1997^2 ∧ 1997^2 < q ∧ q-p < 1997 :=
  ⟨3986033, 3988021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1998^2 ∧ 1998^2 < q ∧ q-p < 1998 :=
  ⟨3990029, 3992011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1999 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1999^2 ∧ 1999^2 < q ∧ q-p < 1999 :=
  ⟨3994021, 3996007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2000^2 ∧ 2000^2 < q ∧ q-p < 2000 :=
  ⟨3998041, 4000037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2001 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2001^2 ∧ 2001^2 < q ∧ q-p < 2001 :=
  ⟨4002013, 4004009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2002^2 ∧ 2002^2 < q ∧ q-p < 2002 :=
  ⟨4006019, 4008013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2003^2 ∧ 2003^2 < q ∧ q-p < 2003 :=
  ⟨4010021, 4012013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2004^2 ∧ 2004^2 < q ∧ q-p < 2004 :=
  ⟨4014047, 4016021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2005^2 ∧ 2005^2 < q ∧ q-p < 2005 :=
  ⟨4018039, 4020031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2006^2 ∧ 2006^2 < q ∧ q-p < 2006 :=
  ⟨4022041, 4024037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2007^2 ∧ 2007^2 < q ∧ q-p < 2007 :=
  ⟨4026073, 4028069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2008^2 ∧ 2008^2 < q ∧ q-p < 2008 :=
  ⟨4030069, 4032071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2009^2 ∧ 2009^2 < q ∧ q-p < 2009 :=
  ⟨4034089, 4036091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2010^2 ∧ 2010^2 < q ∧ q-p < 2010 :=
  ⟨4038113, 4040119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2011^2 ∧ 2011^2 < q ∧ q-p < 2011 :=
  ⟨4042211, 4044179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2012^2 ∧ 2012^2 < q ∧ q-p < 2012 :=
  ⟨4046173, 4048171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2013^2 ∧ 2013^2 < q ∧ q-p < 2013 :=
  ⟨4050161, 4052173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2014^2 ∧ 2014^2 < q ∧ q-p < 2014 :=
  ⟨4054207, 4056209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2015^2 ∧ 2015^2 < q ∧ q-p < 2015 :=
  ⟨4058227, 4060237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2016^2 ∧ 2016^2 < q ∧ q-p < 2016 :=
  ⟨4062287, 4064299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2017^2 ∧ 2017^2 < q ∧ q-p < 2017 :=
  ⟨4066289, 4068301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2018^2 ∧ 2018^2 < q ∧ q-p < 2018 :=
  ⟨4070321, 4072337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2019^2 ∧ 2019^2 < q ∧ q-p < 2019 :=
  ⟨4074347, 4076363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2020^2 ∧ 2020^2 < q ∧ q-p < 2020 :=
  ⟨4078387, 4080403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2021^2 ∧ 2021^2 < q ∧ q-p < 2021 :=
  ⟨4082513, 4084517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2022^2 ∧ 2022^2 < q ∧ q-p < 2022 :=
  ⟨4086503, 4088521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2023^2 ∧ 2023^2 < q ∧ q-p < 2023 :=
  ⟨4090531, 4092547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2024^2 ∧ 2024^2 < q ∧ q-p < 2024 :=
  ⟨4094561, 4096579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2025^2 ∧ 2025^2 < q ∧ q-p < 2025 :=
  ⟨4098607, 4100627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2026^2 ∧ 2026^2 < q ∧ q-p < 2026 :=
  ⟨4102663, 4104677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2027^2 ∧ 2027^2 < q ∧ q-p < 2027 :=
  ⟨4106743, 4108757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2028^2 ∧ 2028^2 < q ∧ q-p < 2028 :=
  ⟨4110781, 4112807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2029^2 ∧ 2029^2 < q ∧ q-p < 2029 :=
  ⟨4114843, 4116857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2030^2 ∧ 2030^2 < q ∧ q-p < 2030 :=
  ⟨4118893, 4120903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2031^2 ∧ 2031^2 < q ∧ q-p < 2031 :=
  ⟨4122941, 4124971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2032^2 ∧ 2032^2 < q ∧ q-p < 2032 :=
  ⟨4127003, 4129031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2033^2 ∧ 2033^2 < q ∧ q-p < 2033 :=
  ⟨4131089, 4133113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2034^2 ∧ 2034^2 < q ∧ q-p < 2034 :=
  ⟨4135127, 4137157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2035^2 ∧ 2035^2 < q ∧ q-p < 2035 :=
  ⟨4139209, 4141243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2036^2 ∧ 2036^2 < q ∧ q-p < 2036 :=
  ⟨4143281, 4145299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2037^2 ∧ 2037^2 < q ∧ q-p < 2037 :=
  ⟨4147357, 4149373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2038^2 ∧ 2038^2 < q ∧ q-p < 2038 :=
  ⟨4151423, 4153447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2039^2 ∧ 2039^2 < q ∧ q-p < 2039 :=
  ⟨4155533, 4157563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2040^2 ∧ 2040^2 < q ∧ q-p < 2040 :=
  ⟨4159583, 4161607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2041^2 ∧ 2041^2 < q ∧ q-p < 2041 :=
  ⟨4163659, 4165699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2042^2 ∧ 2042^2 < q ∧ q-p < 2042 :=
  ⟨4167731, 4169771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2043^2 ∧ 2043^2 < q ∧ q-p < 2043 :=
  ⟨4171813, 4173853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2044^2 ∧ 2044^2 < q ∧ q-p < 2044 :=
  ⟨4175933, 4177939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2045^2 ∧ 2045^2 < q ∧ q-p < 2045 :=
  ⟨4180051, 4182037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2046^2 ∧ 2046^2 < q ∧ q-p < 2046 :=
  ⟨4184087, 4186123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2047^2 ∧ 2047^2 < q ∧ q-p < 2047 :=
  ⟨4188187, 4190231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2048^2 ∧ 2048^2 < q ∧ q-p < 2048 :=
  ⟨4192273, 4194319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2049^2 ∧ 2049^2 < q ∧ q-p < 2049 :=
  ⟨4196363, 4198409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2050^2 ∧ 2050^2 < q ∧ q-p < 2050 :=
  ⟨4200481, 4202501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1901_1925 (k : ℕ) (hlo : 1901 ≤ k) (hhi : k ≤ 1925) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1901
  · exact exists_1902
  · exact exists_1903
  · exact exists_1904
  · exact exists_1905
  · exact exists_1906
  · exact exists_1907
  · exact exists_1908
  · exact exists_1909
  · exact exists_1910
  · exact exists_1911
  · exact exists_1912
  · exact exists_1913
  · exact exists_1914
  · exact exists_1915
  · exact exists_1916
  · exact exists_1917
  · exact exists_1918
  · exact exists_1919
  · exact exists_1920
  · exact exists_1921
  · exact exists_1922
  · exact exists_1923
  · exact exists_1924
  · exact exists_1925
private theorem block_1926_1950 (k : ℕ) (hlo : 1926 ≤ k) (hhi : k ≤ 1950) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
  · exact exists_1946
  · exact exists_1947
  · exact exists_1948
  · exact exists_1949
  · exact exists_1950
private theorem block_1951_1975 (k : ℕ) (hlo : 1951 ≤ k) (hhi : k ≤ 1975) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
  · exact exists_1971
  · exact exists_1972
  · exact exists_1973
  · exact exists_1974
  · exact exists_1975
private theorem block_1976_2000 (k : ℕ) (hlo : 1976 ≤ k) (hhi : k ≤ 2000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
  · exact exists_1996
  · exact exists_1997
  · exact exists_1998
  · exact exists_1999
  · exact exists_2000
private theorem block_2001_2025 (k : ℕ) (hlo : 2001 ≤ k) (hhi : k ≤ 2025) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
  · exact exists_2021
  · exact exists_2022
  · exact exists_2023
  · exact exists_2024
  · exact exists_2025
private theorem block_2026_2050 (k : ℕ) (hlo : 2026 ≤ k) (hhi : k ≤ 2050) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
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
  · exact exists_2046
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050

private theorem of_range (k : ℕ) (hlo : 1901 ≤ k) (hN : k ≤ 2050) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 1926 with h1926 | h1926
  · exact block_1901_1925 k hlo (Nat.lt_succ_iff.mp h1926)
  rcases Nat.lt_or_ge k 1951 with h1951 | h1951
  · exact block_1926_1950 k h1926 (Nat.lt_succ_iff.mp h1951)
  rcases Nat.lt_or_ge k 1976 with h1976 | h1976
  · exact block_1951_1975 k h1951 (Nat.lt_succ_iff.mp h1976)
  rcases Nat.lt_or_ge k 2001 with h2001 | h2001
  · exact block_1976_2000 k h1976 (Nat.lt_succ_iff.mp h2001)
  rcases Nat.lt_or_ge k 2026 with h2026 | h2026
  · exact block_2001_2025 k h2001 (Nat.lt_succ_iff.mp h2026)
  exact block_2026_2050 k h2026 hN

def H1 : Prop := ∀ k : ℕ, 1900 < k → k ≤ 2050 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 2050 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1901 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2050
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
