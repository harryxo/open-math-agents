import Mathlib

/-!
# Linear dependence of sin(πc), sin(πd) and 1 over ℚ (Question 2)

Source: https://mathoverflow.net/questions/193974

For which rational values of $c$ and $d$ are the numbers $\sin(\pi c)$, $\sin(\pi d)$ and $1$
linearly dependent over $\mathbb{Q}$? The question singles out:

Question 2. If we restrict to rational values $0 < c, d < 1/2$ and demand $c, d \neq 1/6$, do we
achieve such a rational dependence only if $c = d$?

`main` states that the answer to Question 2 is no: it is not true that for all rationals
`0 < c, d < 1/2` with `c, d ≠ 1/6`, linear dependence of `sin (π c)`, `sin (π d)`, `1` over `ℚ`
forces `c = d`. A disproof of `main` would show that the answer to Question 2 is yes.

Formalization notes:
* `c` and `d` range over `ℚ` and are cast to `ℝ`; the hypotheses `0 < c < 1/2`, `0 < d < 1/2`,
  `c ≠ 1/6`, `d ≠ 1/6` are exactly the restrictions of Question 2.
* Linear dependence over `ℚ` of the three real numbers is `¬ LinearIndependent ℚ` of the family
  `![sin (π c), sin (π d), 1] : Fin 3 → ℝ`, where `ℝ` is a `ℚ`-vector space in the standard way.
  (For `c = d` the family repeats an entry, so it is dependent, matching the question.)
* Question 1 (the special case `d = 1/18`) and the general classification are not formalized.
-/

namespace OMA.S_mo_193974

theorem main : ¬ ∀ c d : ℚ, 0 < c → c < 1 / 2 → 0 < d → d < 1 / 2 → c ≠ 1 / 6 → d ≠ 1 / 6 →
    ¬ LinearIndependent ℚ ![Real.sin (Real.pi * c), Real.sin (Real.pi * d), 1] → c = d := by
  sorry

end OMA.S_mo_193974
