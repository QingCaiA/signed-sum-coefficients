# Coefficients of products of signed sums

> **Lean 4 kernel verification passed.** The [claim-by-claim ledger](CLAIMS.md) maps the 15 research items in the original note to their proofs. The [verification guide](FORMAL.md) gives the pinned environment and commands. Inspect the [statements and their axioms](verification/axioms.txt) or the [kernel replay](verification/run.txt).

[Six-page proof (PDF)](proof.pdf) · [中文说明](README.zh-CN.md) · [Typesetting source](proof.typ) · [Exact calculator](coefficients.py) · [Independent checks](verify.py)

How do we extract one coefficient from a product containing every choice of signs? This note gives a proof of the terminating ${}_7F_6(1)$ formula conjectured by [PalmTopTigerMO on MathOverflow](https://mathoverflow.net/questions/413703/a-generalization-of-the-difference-of-squares-identity), a five-variable convolution and a formula for any number of variables.

**Status, 12 December 2026.** The [Stack Exchange API](https://api.stackexchange.com/2.3/questions/413703?site=mathoverflow) reported zero answers on the original thread when checked. That does not establish priority. The original post already gives the proposed four-entry expression. This research note was prepared with OpenAI Codex and has not undergone peer review.

## The result

For $n\ge3$, let $N=2^{n-2}$ and take nonnegative integers $\lambda_i$ summing to $N$. The target is

$$
A_n(\lambda)=[x_1^{2\lambda_1}\cdots x_n^{2\lambda_n}]
\prod_{\varepsilon\in\{-1,1\}^{n-1}}
\left(x_n+\sum_{i=1}^{n-1}\varepsilon_i x_i\right).
$$

Call the product $Q_n$. If exactly four entries are positive, retain those entries. Then $A_n$ is a coefficient of $Q_4^m$ for $m=N/4$. **The same formula works for every positive integer $m$** and every nonnegative four-tuple summing to $4m$. Let $a=-2m-1/2$, $b=a+1$, and use rising factorials. The coefficient of $x^{2\lambda}$ in $Q_4^m$ equals

$$
\frac{(4m)!\,(b)_{4m}}{\prod_{i=1}^4 \lambda_i!\,(b)_{\lambda_i}}
\sum_{r=0}^{\min_i\lambda_i}
\frac{(a)_r(1+a/2)_r(-m)_r}{r!\,(a/2)_r(1+a+m)_r}
\prod_{i=1}^4 \frac{(-\lambda_i)_r}{(1+a+\lambda_i)_r}.
$$

The proof starts with $y_i=x_i^2$, $H=2\sum y_i^2-(\sum y_i)^2$ and $P=\prod y_i$. Pairing the eight factors gives $Q_4=H^2-64P$. Expand $(z^2-1)^m$ in monic Legendre polynomials and substitute $z=H/(8\sqrt P)$. After clearing the common power of $8\sqrt P$, each basis polynomial has explicit coefficients. The ratio of consecutive contributions gives the displayed sum.

| Part of the question | Result | PDF pages |
| --- | --- | --- |
| Two, three and four positive entries | Step-two factorial and terminating hypergeometric identities | 1–3 |
| Five positive entries | Convolution of two four-variable answers with a binomial sum, valid for any chosen pair | 4 |
| Arbitrary support | Finite sum over vector partitions, with an integer recurrence for computation | 4, 6 |
| Further observation | A termwise bound on the powers of two dividing the vector-partition contributions | 5–6 |

## Reproduce the formal verification

With Git, elan and Python 3.10 or later installed, run `python verify_lean.py --fetch` from the repository root. The proof imports are in [Signed.lean](Signed.lean). The checks include arbitrary powers in the four-variable identity, arbitrary dimension in the vector-partition formula and all positive precision parameters in the truncation bound.

## Reproduce the numerical checks

Use Python 3.10 or later. Only the standard library is needed. Run these commands from the repository root.

```sh
python verify.py
python coefficients.py 1 1 1 1
python coefficients.py 1 1 1 1 4
```

The calculator takes the **half-exponents**. The two examples return **−40** and **−752**. An incorrect total degree gives zero. For a concrete check, in $Q_4$ the coefficient of $y_1y_2y_3y_4$ in $H^2$ is 24. Subtracting $64P$ gives $-40$.

The verifier starts by multiplying the original linear forms using integer arithmetic. It compares every ordered exponent vector in the indicated ranges. The tests overlap, so their counts should be read separately.

| Check | Scope | Count |
| --- | --- | ---: |
| Direct product against log recurrence | $n=3,4,5,6$ | 20,885 |
| Individual summands and binary precision, including empty families | Symmetry classes and all pivot positions for $n=3,4,5$ | 9,328 |
| Three-variable formula | $Q_3^m$ for $1\le m\le9$ | 714 |
| Four-variable formula | $Q_4^m$ for $1\le m\le12$ | 75,880 |
| Five-variable convolution | $Q_5^m$ for $m=1,2$ | 5,340 |

The Python functions `four(parts)` and `five(parts)` evaluate powers with four and five coordinates. For general `coefficient(parts)` the length determines $n$. Its optional zero-based `pivot` selects a variable to set to one and forces the recurrence. Its default uses the short formulas when possible. The box of subindices grows quickly for balanced large inputs.

### Optional PDF build

The checked-in PDF was built with the Python package `typst==0.15.2` (embedded Typst compiler 0.15.1) and bundled fonts. With that package installed, run the following in the repository root.

```sh
python -c "import typst; typst.compile('proof.typ', output='proof.pdf', ignore_system_fonts=True, timestamp=1797033600)"
```

## Relation to existing work

- [MathOverflow 413703](https://mathoverflow.net/q/413703) states the conjectured identities. The same author gave [explicit small polynomials](https://mathoverflow.net/q/337088) and a [related hypergeometric transformation](https://mathoverflow.net/q/440406). Here the proof connects the polynomial coefficient directly to the series.
- The [Lean file merged for this question](https://github.com/lefttosolve2/open-math-agents/blob/5784a635549f5c68f42e6ec827a77b36dc16ff9b/proofs/mo-413703.lean) establishes symmetry and evenness for three and four variables. Its final theorem does not address the general coefficient identity.
- [Stanley’s question and te4’s answer](https://mathoverflow.net/q/456340) discuss the power sums used in the general formula.
- [Wang and Zhang, *On immanants of Cayley tables*](https://arxiv.org/abs/2605.05117), Theorem 2.1 and the proof of Theorem 1.3, already imply nonvanishing and the valuation of the full coefficient. Page 5 gives a bound for **each grouped summand**, which also controls truncation.
