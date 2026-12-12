#set document(title: "Coefficients of products of signed sums", date: none)
#let ink = rgb("#172838")
#let teal = rgb("#006b69")
#let slate = rgb("#496277")
#let thin = rgb("#b7cfd0")
#let mono = "DejaVu Sans Mono"
#let label(body) = text(font: mono, size: 8.2pt, fill: teal, body)
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 23mm),
  header: [
    #label[COMBINATORICS  /  RESEARCH NOTE] #h(1fr) #label[MATHOVERFLOW  413703]
    #v(3pt)
    #line(length: 100%, stroke: 0.5pt + thin)
  ],
  footer: [
    #line(length: 100%, stroke: 0.5pt + thin)
    #v(3pt)
    #label[12 DEC 2026   /   PREPRINT] #h(1fr) #label[QingCaiA   /   #context counter(page).display("01 / 01", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 11.6pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.65em, spacing: 0.8em)
#set math.equation(numbering: none)
#show math.equation.where(block: true): set block(above: 0.85em, below: 0.85em)
#show link: set text(fill: teal)
#let title(body) = block(above: 0pt, below: 10pt)[#text(size: 22pt, weight: "bold", fill: ink, body)]
#let sub(body) = block(above: 13pt, below: 5pt)[#text(size: 14pt, weight: "bold", fill: teal, body)]
#let panel(body) = block(width: 100%, inset: (x: 11pt, y: 9pt), above: 10pt, below: 10pt, fill: rgb("#ecf6f4"), stroke: (left: 2pt + teal), body)
#let next(number, body) = {
  pagebreak()
  title[#text(fill: teal)[#number] #h(4pt) #body]
}
#let F = $attach(F, bl: 7)_6$


#title[Coefficients of products of signed sums]
#text(size: 14pt, fill: teal)[A Legendre expansion for a terminating #F identity]

#v(5pt)
The coefficient formulas proposed by PalmTopTigerMO in #link("https://mathoverflow.net/q/413703")[MathOverflow 413703] involve a striking change at four positive exponents. We prove the proposed identities, derive a five-variable convolution, and give an explicit sum in arbitrary dimension. The main step is a change of basis that turns powers of a quartic into a one-variable Legendre expansion.

#sub[1. The coefficient problem]
Let $n >= 3$, $N = 2^(n-2)$, $s = N/2$, and $lambda in ZZ_(>=0)^n$ with $|lambda| = sum_i lambda_i = N$. Write $y_i = x_i^2$ and define
$ Q_n (x) = product_(epsilon in {plus.minus 1}^(n-1)) (x_n + sum_(i=1)^(n-1) epsilon_i x_i), quad
  A_n (lambda) = [x^(2 lambda)] Q_n (x). $
The factors represent antipodal sign pairs. Changing the coordinate fixed to $+1$ reverses exactly $N$ factors. As $N$ is even, the product is symmetric. Each free sign runs through both choices, so symmetry makes the product even in every variable. To extract a given coefficient we may set all variables of exponent zero to zero.

#sub[Theorem 1 · Up to four positive entries]
Pad the positive entries of $lambda$ to a four-tuple with zeros. For rising factorials $(a)_k = product_(h=0)^(k-1) (a+h)$, with $(a)_0=1$, put
$ b_t = 1/2 - t, quad
  C_t (mu) = frac((2t)! (b_t)_(2t), product_(i=1)^4 mu_i! (b_t)_(mu_i)), quad |mu| = 2t. $
With at most three positive entries, $A_n (lambda) = C_s (lambda)$. This is the proposed step-two factorial formula because $product_(h=0)^(k-1) (N-1-2h) = (-2)^k (b_s)_k$.

With four positive entries let $m = s/2$, $a = -s - 1/2$ and $L = min_i lambda_i$. Then
#panel[
$ A_n (lambda) = C_s (lambda) sum_(r=0)^L
 frac((a)_r (1 + a/2)_r (-m)_r, r! (a/2)_r (1+a+m)_r)
 product_(i=1)^4 frac((-lambda_i)_r, (1+a+lambda_i)_r). $
]
This is exactly the proposed #F at unity. Here $L <= m$, and all lower parameters are nonintegral, so the finite sum is well defined. We prove the stronger identity for every positive integer power $Q_4^m$ when $|lambda|=4m$, including zero entries. The original four-entry case uses $m=2^(n-4)$.

#sub[The first interior coefficient]
When $n=4$ and $lambda=(1,1,1,1)$, the prefactor is $C_2 (lambda)=8/3$ and the two terms of the series are $1$ and $-16$. Multiplying their sum by the prefactor gives $-40$. In the quartic on page 2, the same number appears as $24-64$. This illustrates why retaining just the prefactor stops working at four entries.

#next[2][A basis adapted to the coefficients]
Set $S = sum_(i=1)^4 y_i$, $H = 2 sum_(i=1)^4 y_i^2 - S^2$ and $P = y_1 y_2 y_3 y_4$. Pairing factors gives $Q_3 = H|_(y_4=0)$ and
$ Q_4 = product_(sigma,tau in {plus.minus 1}) ((x_1+sigma x_2)^2 - (x_3+tau x_4)^2) = H^2 - 64 P. $
Indeed $H=(y_1+y_2-y_3-y_4)^2-4y_1 y_2-4y_3 y_4$. On keeping $k>=3$ variables, the original product becomes $Q_k^(2^(n-k))$ because each factor repeats equally often.

#sub[An explicit homogeneous polynomial]
For integers $t>=0$ form $B_t = sum_(|mu|=2t) C_t (mu) y^mu$. We claim
#panel[
$ B_t = sum_(j=0)^floor(t/2) c_(t,j) P^j H^(t-2j), quad
c_(t,j) = frac(16^j t!, (t-2j)! j! (b_t)_j). $
]
Put $partial_i = partial / (partial y_i)$ and $D_i (b)=y_i partial_i^2 + b partial_i$. The coefficient of $y^nu$, $|nu|=2t-1$, in $D_i (b_t) B_t$ is independent of $i$, since
$ (nu_i + 1) (nu_i + b_t) C_t (nu + e_i)
= frac((2t)! (b_t)_(2t), product_k nu_k! (b_t)_(nu_k)). $
Here $e_i$ is the $i$th unit vector. In degree $2t$ these relations and the coefficient $1$ at $y_1^(2t)$ determine the whole polynomial. Each relation moves one unit between coordinates, and no multiplier is zero. For $t=0$ only the normalization is needed.

#sub[Cancellation under differentiation]
For $i != k$ let $R_(i k) = product_(ell != i,k) y_ell$ denote the product of the other two variables. Since $partial_i H = 4y_i - 2S$ and $partial_i^2 H=2$, we obtain
$ (D_i (b_d)-D_k (b_d)) H^d
= 16d(d-1)(y_i-y_k) R_(i k) H^(d-2). $
The right side is zero for $d=0,1$. For $d>=2$ use
$ y_i (4y_i-2S)^2 - y_k (4y_k-2S)^2 = 4 (y_i-y_k)(H+4R_(i k)). $
Also, omitting the second term at $j=0$, the product rule gives
$ D_i (b_t)(P^j f) = P^j D_i (b_t+2j)f + j(j-1+b_t) (P^j/y_i) f. $
Take $d=t-2j$, so $b_t+2j=b_d$. In the difference of the two operators, the first contribution at $j-1$ cancels the second at $j$ because
$ 16(d+2)(d+1)c_(t,j-1) = j(j-1+b_t)c_(t,j). $
At the final index, $d=0$ or $1$ makes the remaining derivative term zero. The normalization is correct, proving the claim. Setting $y_4=0$ yields $B_s=H^s$ there and proves the cases with at most three positive entries.

#next[3][Why a terminating series appears]
Define the monic Legendre polynomial by Rodrigues’ formula. Expanding the power before differentiation gives
$ p_t (z) = frac(t!, (2t)!) frac(d^t, d z^t) (z^2-1)^t
 = sum_(j=0)^floor(t/2) frac(t! z^(t-2j), 4^j (t-2j)! j! (b_t)_j). $
With $w^2=64P$, the formula for $B_t$ reads $B_t = w^t p_t (H/w)$. This is polynomial notation since only nonnegative even powers of $w$ survive. Set $s=2m$ and write
$ F(z)=(z^2-1)^m=sum_(r=0)^m u_r p_(s-2r)(z), quad u_0=1. $

#sub[The expansion coefficients]
The operator $M_s = (z^2-1) d/(d z) - s z$ kills $F$. For $d>=1$ we have
$ M_s p_d = (d-s)p_(d+1) - frac(d^2(d+s+1), (2d-1)(2d+1)) p_(d-1). $
Indeed $p_d$ is orthogonal on $[-1,1]$ to polynomials of degree below $d$, by $d$ integrations by parts. All boundary terms vanish by the endpoint zeros of $(z^2-1)^d$. If $deg q <= d-2$, then
$ integral_(-1)^1 q M_s p_d dif z =
- integral_(-1)^1 p_d ((z^2-1)q' + (s+2) z q) dif z = 0. $
Degree and parity leave just $p_(d+1)$ and $p_(d-1)$. The first coefficient is $d-s$. Write $A_d=-d(d-1)/(2(2d-1))$ for the coefficient of $z^(d-2)$ in $p_d$, taking $A_1=0$. Then the second coefficient is $(d-2-s)A_d-d-(d-s)A_(d+1)$, as claimed. Also $M_s p_0 = -s p_1$. Comparing $p_(t+1)$ in $M_s F=0$ for $t=s-2r$, $1<=r<=m$, gives
$ frac(u_r, u_(r-1)) = -frac((t+2)^2 (t+s+3), 2r(2t+3)(2t+5)). $

#sub[Matching the summands]
Multiplying $F(H/w)$ by $w^s$ gives $Q_4^m = sum_(r=0)^m 64^r u_r P^r B_(s-2r)$. Thus at $y^lambda$ we add $T_r=64^r u_r C_t (mu)$ for $0<=r<=L$, where $mu_i=lambda_i-r$. Put $b=b_t$. Using $b_(t+2)=b-2$ and $(b-2)_(mu_i+1)/(b)_(mu_i)=(b-2)(b-1)/(b+mu_i-1)$ gives
$ frac(C_t (mu), C_(t+2)(mu+bold(1))) = frac((2t+1)(2t+3), 64(t+1)(t+2))
 product_i frac(mu_i+1, b+mu_i-1). $
Thus
$ frac(T_r,T_(r-1)) = -frac((2t+1)(t+2)(t+s+3),2r(2t+5)(t+1)) product_i frac(mu_i+1,b+mu_i-1). $
Substitute $a=-s-1/2$, $m=s/2$. Since $b+mu_i-1=a+lambda_i+r$, the four sign changes in the product cancel, giving
$ frac(T_r,T_(r-1)) = frac((a+r-1)(a/2+r)(-m+r-1), r(a/2+r-1)(a+m+r)) product_i frac(-lambda_i+r-1, a+lambda_i+r). $
This is the ratio in Theorem 1, and $T_0 = C_s (lambda)$. The proof is complete.

#next[4][Five entries and the general formula]
#sub[Theorem 2 · A convolution for five entries]
Let $|lambda|=8m$ in five variables, $m>=1$. In the original problem $m=2^(n-5)$. Write $lambda=(alpha_1,alpha_2,alpha_3,u,v)=(alpha,u,v)$. Let $D_m$ denote the four-entry answer for $Q_4^m$ from Theorem 1, and set
$ K_v (r,t) = sum_(j=0)^(2v) (-1)^j binom(2t,j) binom(2r,2v-j), $
using zero for out-of-range binomials. For each split $mu+nu=alpha$ into nonnegative triples put $r=4m-|mu|$, $t=4m-|nu|$. Omit terms with $r<0$ or $t<0$. Then
#panel[
$ [x^(2 lambda)] Q_5^m = sum_(mu+nu=alpha) D_m (mu,r) D_m (nu,t) K_v (r,t). $
]
To see this, put $X=(x_1,x_2,x_3)$ and separate the sign of $x_5$ with $x_4$ fixed positive. The result is
$ Q_5^m = Q_4 (X,x_4+x_5)^m Q_4 (X,x_4-x_5)^m. $
After choosing $mu,nu$, the remaining product is $(x_4+x_5)^(2r)(x_4-x_5)^(2t)$. Since $r+t=u+v$, the desired coefficient is $K_v (r,t)$. Any pair can be the last two positions. Swapping them leaves the kernel unchanged because both powers are even. Averaging the displayed sum over the ten unordered pairs gives a manifestly symmetric formula.

#sub[Theorem 3 · An explicit sum for every support size]
For $|lambda|=N$, delete any one entry $lambda_j$ to obtain $alpha$. For nonzero vectors $beta$ of nonnegative integers of length $n-1$ define
$ W(beta) = frac((2|beta|)!, product_i (2 beta_i)!), quad L_beta = -frac(N,|beta|) W(beta). $
Then the sum below runs over families of nonnegative multiplicities $m_beta$. Only $0<|beta|<=|alpha|$ with $beta<=alpha$ componentwise can occur. The empty family contributes $1$ at $alpha=0$.
#panel[
$ A_n (lambda) = sum_(sum_beta m_beta beta = alpha) product_(beta: m_beta>0) frac(L_beta^(m_beta), m_beta!). $
]
Fix coordinate $j$ positive, set $x_j=1$, and use homogeneity to recover the deleted exponent. Write $G(y)$ for the resulting polynomial in the remaining squares. In the formal logarithm of each factor $1+sum_i epsilon_i x_i$, summing over all signs kills every term with an odd exponent. At $x^(2beta)$ the contribution is $-2^(n-1) W(beta)/(2|beta|)$. Hence $log G=sum_beta L_beta y^beta$. Exponentiating gives the formula. It is independent of $j$, so averaging over $j$ also gives a symmetric expression.

#next[5][Binary precision of the finite sum]
Write $h(k)$ for the number of ones in the binary expansion of $k$, with $h(0)=0$, and $V = sum_i h(lambda_i) - 1$. For nonzero rationals, $v_2$ denotes the exponent of two in the numerator minus that in the denominator.

#sub[Proposition · A bound for each summand]
Suppose $alpha != 0$. For a single term $U$ in Theorem 3, let $q=sum_beta m_beta$ be the number of vectors counted with multiplicity. Then
#panel[
$ v_2 (U) >= V + q - 1, quad "with equality for " q=1. $
]
There is just one term with $q=1$, namely $L_alpha$. Consequently $v_2 (A_n (lambda))=V$, and the coefficient never vanishes. The same conclusion holds for $alpha=0$, with coefficient $1$. More precisely, to compute $frac(A_n (lambda), 2^V)$ modulo $2^p$ for $p>=1$, retain only $q<=p$ and divide by $2^V$. The resulting denominators are odd after reduction.

#sub[Proof by counting carries]
For $k=|beta|$, $1<=k<=N$, write $N=2^a$. Counting factors of two in a factorial gives $v_2(k!)=sum_(i>=1) floor(k/2^i)=k-h(k)$. Also $h(N-k)=a-h(k-1)=a-h(k)+1-v_2 (k)$ by binary complementation. Since $h(2k)=h(k)$,
$ v_2 (L_beta) = sum_i h(beta_i) + h(N-|beta|)-1. $

First account for repeated vectors. Digit sums are subadditive, and $h(m b)<=h(m)h(b)$ by writing the product as a sum of binary shifts. Thus
$ sum_beta m_beta sum_i h(beta_i) - sum_i h(alpha_i)
 >= sum_beta (m_beta-h(m_beta)) sum_i h(beta_i)
 >= sum_beta v_2 (m_beta!). $
The last inequality uses $sum_i h(beta_i)>=1$. This bounds the valuation lost to the multiplicity factorials.

Now list the $q$ vectors with repetition as $beta^((1)),dots,beta^((q))$. The complementary integers $d_l = N-|beta^((l))|$ are below $N$ and sum to $(q-1)N+lambda_j$, with $lambda_j<N$. Add them one by one, keeping the running residue modulo $N$. There are exactly $q-1$ overflows. If $u,v<N$ and $u+v>=N$, at least one binary carry occurs, so
$ h(u)+h(v) >= 1+h(u+v)=2+h(u+v-N). $
Without overflow the digit sum cannot increase. Hence $sum_l h(d_l) >= h(lambda_j)+2(q-1)$. Combining both estimates gives $v_2 (U) >= sum_i h(lambda_i)+2(q-1)-q = V+q-1$. The expression for $v_2 (L_alpha)$ gives equality at $q=1$.

#sub[The first two bits in an example]
For $lambda=(1,1,1,1,4)$ and $n=5$, group the terms by $q$ as on the next page. Keeping the contributions with $q<=2$ gives $frac(-5040+9408,16)=273 equiv 1 (mod 4)$. The exact normalized answer is $-47$, also $1$ modulo $4$.

#next[6][Examples, verification and prior work]
#sub[A five-variable calculation by hand]
Take $n=5$ and $lambda=(1,1,1,1,4)$. Delete the last entry. Now $N=8$ and $alpha=(1,1,1,1)$. A vector $beta$ selects a nonempty subset of the four positions. Its weight for subset size $k$ is $-8(2k)!/(k 2^k)$, giving $-8,-24,-240,-5040$ in order. Disjoint subsets give ordinary set partitions. Grouping them by block count,
#v(3pt)
#table(
  columns: (0.68fr, 1.42fr, 3fr, 1fr), inset: 5pt, align: (center,left,left,right),
  stroke: (x,y) => (bottom: 0.45pt + thin), fill: (x,y) => if y==0 {rgb("#ecf6f4")},
  table.header([*$q$*],[*Block sizes*],[*Contribution*],[*Value*]),
  [1],[$4$],[$-5040$],[$-5040$],
  [2],[$3+1$, $2+2$],[$4(-240)(-8)+3(-24)^2$],[$9408$],
  [3],[$2+1+1$],[$6(-24)(-8)^2$],[$-9216$],
  [4],[$1+1+1+1$],[$(-8)^4$],[$4096$],
)
The sum is $-752=-47 dot 2^4$, as predicted by $V=4$. This is the coefficient of $x_1^2 x_2^2 x_3^2 x_4^2 x_5^8$.

#sub[Reproducing the checks]
For efficient evaluation within small boxes put $g_alpha=[y^alpha]G$, $g_0=1$. Apply $sum_i y_i partial_i$ to $G=exp(log G)$ and compare coefficients. For $alpha!=0$ this gives
$ |alpha| g_alpha = -N sum_(0<|beta|, beta<=alpha) W(beta) g_(alpha-beta). $
The accompanying #text(font: mono, size: 9.6pt)[verify.py] also multiplies the defining linear forms directly. It compares all 20,885 coefficients for $3<=n<=6$ with the recurrence, checks 75,880 ordered coefficients of $Q_4^m$ for $1<=m<=12$, and tests the five-entry convolution for $m=1,2$. A separate check enumerates 9,328 terms of the multiplicity sum, including empty families. These finite tests supplement the proofs.

#sub[Sources and scope]
#set text(size: 10.7pt)
#link("https://mathoverflow.net/q/413703")[1. PalmTopTigerMO, MathOverflow 413703] (2022, revised 2025). Source of the three questions and the conjectured #F formula. The author’s #link("https://mathoverflow.net/q/440406")[related transformation] (2025) gives the same series parameters in a hypergeometric identity. The proof here derives the coefficient directly from the product. See also the author’s #link("https://mathoverflow.net/q/337088")[four- and five-variable polynomials] (2019).

#link("https://mathoverflow.net/q/456340")[2. R. Stanley, MathOverflow 456340] (2023), and the answer by te4. The sign cancellation in Theorem 3 is the same power-sum calculation.

#link("https://arxiv.org/abs/2605.05117")[3. X. Wang and H. Zhang, On immanants of Cayley tables] (2026), Theorem 2.1 and proof of Theorem 1.3. The valuation of the full coefficient also follows there. In the group determinant of $bold(F)_2^(n-1)$ keep just the identity and basis variables. The character factors give $Q_n$, and the multiplicities $2lambda_i$ give a zero sum. Their unique lowest-order term has valuation $v_2 ((2N)!)$ before division by $product_i (2lambda_i)!$.

#text(fill: slate, size: 9.6pt)[Prepared with OpenAI Codex. This research note has not undergone peer review. No priority claim is made.]
