# Counting rectangular tableaux with exceptional runs

## 1. Result and scope

A standard Young tableau of a $k$ by $n$ rectangle fills the cells with the integers from $1$ through $kn$, once each, increasing along rows from left to right and down columns. A **run** is a maximal interval of consecutive labels in one row. Fix a positive integer $d$. An exceptional run has length not divisible by $d$. Write $C_{k,d,b}(n)$ for the count with exactly $b$ such runs. The empty rectangle contributes one when $b=0$, zero otherwise.

**Counting theorem.** For all integers $k,n,b\ge0$ and $d\ge1$, the count is given by the finite sum of products in Section 4. There are $b+1$ gap factors in each term, even when some gaps are empty. The number of ordinary runs is unrestricted.

**Consequence for fixed parameters.** Fix $k,d,b$ as above. The series $\sum_{n\ge0}C_{k,d,b}(n)t^n$ is a diagonal of a rational power series over $\mathbb Q$. In particular, there exist $r\ge0$ and polynomials $p_0,\ldots,p_r\in\mathbb Q[n]$, not all zero, such that

$$
\sum_{j=0}^r p_j(n)C_{k,d,b}(n+j)=0
$$

for all sufficiently large $n$. The same statements hold when at most $b$ exceptional runs are allowed.

[Tong Niu, Question 16](https://arxiv.org/pdf/2610.03038#page=11) asks where run restrictions preserve such recurrences. The counting theorem supplies a positive family where the exceptions can occur anywhere. [Kauers and Zeilberger](https://arxiv.org/abs/2006.10205) studied restrictions on every run. [Zhu](https://arxiv.org/abs/2612.33707) proves non-P-recursiveness for three rows if every run is odd or if runs of length one are forbidden. A fixed budget of exceptions to divisibility is a different condition. The general boundary remains open.

**A check on maximality.** For $k=n=d=2$ the only row words are $1122$ and $1212$. They have zero and four odd runs. Counting the first two letters of $1122$ as two touching exceptions would give a spurious contribution at $b=2$.

## 2. The data at a cut

Record each label by the row in which it occurs. If $x_i$ is the number of occurrences of row $i$ so far, then every prefix satisfies $x_1\ge\cdots\ge x_k\ge0$. The final vector is $(n,\ldots,n)$. Conversely, put each label into the leftmost vacancy of its recorded row. The prefix inequalities say exactly that the cell above, if present, is already occupied. This proves a bijection and preserves maximal runs.

Remove the exceptional runs in order. For each remember its row $i$, its length $h\in\{1,\ldots,n\}$ with $d\nmid h$, and the shape $z\in\{0,\ldots,n\}^k$ immediately before it. The shape immediately after is $z+h e_i$, where $e_i$ is the coordinate vector for row $i$. Between consecutive cuts, and at both ends, each good run splits uniquely into blocks of $d$ identical letters. Consecutive blocks of the same color are allowed. Here a color is a row index.

The **plan** records these $b$ ordered triples and one of the following descriptions for each of the $b+1$ gaps.

* No blocks.
* One block, with its row specified.
* At least two blocks, with first row $i$, last row $j$ and number $m$ of interior blocks specified, $0\le m\le kn$. In particular $m=0$ describes two blocks.

Each gap has a start $x$ and an end $y$ determined by the plan, the origin and the final rectangle. Test maximality on the ordered string of exceptional runs and retained boundary blocks, with no interiors inserted. Every adjacent pair of equal colors must consist of two ordinary blocks. Thus an empty gap forces adjacent exceptions to have different colors. A single block must meet both neighboring restrictions. A longer gap keeps both boundary colors, so inserting any string of interior blocks leaves the test unchanged. Call a plan passing the length and maximality tests **allowed**.

Every qualifying tableau determines a unique allowed plan and its interior words. Conversely, expand each chosen block into $d$ identical letters and insert the specified exceptions. The boundary test ensures that precisely those exceptions are maximal runs of nonmultiple length. Every other maximal run consists solely of whole blocks. Prefix feasibility remains to be imposed. For any constant row segment, each adjacent coordinate difference varies monotonically, so its two endpoints suffice.

## 3. Reducing a gap to ordinary walks

Write $x,y$ for the shapes at the ends of a gap. If their coordinate residues modulo $d$ differ, the gap contributes zero. Otherwise denote the common vector of least nonnegative residues by $\rho$. At every block boundary $v$ in this gap set

$$
Z_i(v)=\frac{v_i-\rho_i}{d}-\sum_{\ell<i}\mathbf 1_{\rho_\ell\ge\rho_{\ell+1}}.
$$

With $v_i=dq_i+\rho_i$, the inequality $v_i\ge v_{i+1}$ is equivalent to $q_i\ge q_{i+1}$ when $\rho_i\ge\rho_{i+1}$, and to $q_i>q_{i+1}$ otherwise. Both become $Z_i(v)>Z_{i+1}(v)$. Each block adds one unit to exactly one shifted coordinate. The residues and shifted vector determine $v$ uniquely. Thus gap words correspond exactly to unit-step walks from $s=Z(x)$ to $t=Z(y)$ that stay strictly decreasing at every vertex. Shifted coordinates may be negative. The original path is nonnegative because it starts at the origin and only increases.

Write $K_m(s,t)=0$ if either endpoint fails strict decrease. Otherwise let

$$
K_m(s,t)=\sum_{\pi\in S_k}\operatorname{sgn}(\pi)
\binom{m}{t_{\pi(1)}-s_1,\ldots,t_{\pi(k)}-s_k}.
$$

A multinomial is zero if any lower entry is negative or the entries do not sum to $m$. In all other cases it is $m!$ divided by the product of the lower factorials.

**Reflection.** Count all $m$-step words starting at $s$ and ending at a permutation of $t$, weighted by that permutation's sign. At a first collision, exactly one pair of coordinates becomes equal because a single coordinate increased by one from a distinct configuration. Exchange their step labels throughout the suffix after the collision. The path still starts at $s$, and its endpoint is transposed. The first collision is unchanged, so the operation is an involution. Its two terms cancel. A walk avoiding collisions cannot change coordinate order and hence ends at $t$ with positive sign. This proves the formula. Lean uses the equivalent recurrence in which the signed sum from a collision wall is zero.

## 4. The counting formula

For each gap take $s,t$ from Section 3. A residue mismatch or a non-strict shifted endpoint gives score zero in every case. Otherwise assign the gap the following score $G$.

* For no blocks, use $\mathbf 1_{s=t}$.
* For a single block of color $i$, use $\mathbf 1_{s+e_i=t}$.
* For outer colors $i,j$ and $m$ interior blocks, use $K_m(s+e_i,t-e_j)$. Its own endpoint tests check the vertices just inside the two boundary blocks, including the case $m=0$.

Let $\mathcal P_{k,d,b}(n)$ be the finite set of allowed plans. With gaps numbered from $0$ to $b$, the answer is

$$
C_{k,d,b}(n)=\sum_{P\in\mathcal P_{k,d,b}(n)}\prod_{g=0}^b G_g(P).
$$

**Proof.** Each factor counts all choices for one gap by Section 3. Once the cut data are fixed, a choice in one gap has no influence on the interior of another. The endpoints of every exceptional segment are tested by its two neighboring gaps, even if they are empty. Thus the product enforces the entire prefix condition. Feasible plans stay between zero and $n$ in every coordinate because all displacements are nonnegative. They have at most $kn$ blocks, so all the bounds in Section 2 suffice. No feasible plan is omitted. The two inverse constructions of Section 2 imply that every restricted row word contributes exactly once. This proves the identity.

**Examples.** With three rows, width six and $d=2$, there are $42$ tableaux with no odd runs, $324$ with two and $2405$ with four. For $b=0$ in any positive height, grouping the blocks gives ordinary tableaux of width $n/d$ if $d$ divides $n$, and gives no tableaux otherwise. When $d=1$ no exception can occur. When $k=0$ there is only the empty word.

**Why the number of cuts matters.** Each allowed plan keeps at most two boundary blocks per gap and $b$ distinguished runs. For fixed $k,d,b$ the number of integer coordinates needed to specify one term stays bounded as $n$ grows. The arbitrarily long walks inside the gaps have been replaced by multinomials.

## 5. The generating function

Fix $k,d,b$. We show that the count is a binomial sum in the sense of [Bostan, Lairez and Salvy, Definition 1.1](https://arxiv.org/pdf/1510.07487#page=7). The empty alphabet and $d=1$ with positive budget are immediate. For the other cases, first fix the finitely many gap types, boundary colors, exception colors and permutations. The cut coordinates, lengths and interior sizes vary in boxes with bounds $n$ or $kn$. Distinct choices give distinct plans before expansion of the permutation sums. In particular, no dummy length index is attached to an empty or single-block gap.

**Removing division and residue tests.** Write each cut coordinate as $d u+\rho$, $0\le\rho<d$, and each exception length as $d v+r$, $1\le r<d$. Use $0\le u,v\le n$ and enforce the original upper bounds. Choose the endpoint residues, including those of the final rectangle, from their finite ranges. Impose the final width by $d u+\rho=n$. At a jump in one row the carry is the fixed integer $\lfloor(\rho+r)/d\rfloor$, so the post-jump quotient is again affine. These choices are unique for each plan, including the carry. All remaining equality, inequality, residue compatibility and boundary tests use fixed data or integer affine forms. Shifted endpoints and multinomial arguments are affine as well.

**Closure.** Use the Kronecker delta for equality. The indicator of $a\ge0$ is the directed sum of $\delta_{j,0}$ from $j=0$ to $a$. If $a<0$ the reversed interval omits zero. Use these indicators to enforce nonnegative multinomial arguments and their prescribed sum. For valid arguments $a_i$, replace the multinomial by

$$
\prod_{i=1}^{k}\binom{m-\sum_{j<i}a_j}{a_i}.
$$

The class is closed under affine substitution, addition, multiplication and bounded summation. Extending by zero for $n<0$ using the same indicator, the entire expression is a univariate binomial sum over $\mathbb Q$.

By [Theorem 3.5 and Corollary 3.6](https://arxiv.org/pdf/1510.07487#page=17) of the same paper the generating function is a rational diagonal, and its coefficients are P-recursive. Here diagonal means that $C_{k,d,b}(n)$ is the coefficient with all exponents equal to $n$ in one fixed multivariate rational power series. Summing the binomial sums for budgets $0$ through $b$ proves the at-most version. This reasoning supplies no uniform order bound for growing budgets.

## Verification boundary

The Lean theorem `RunShift.bounded_exception_formula` proves Section 4 for the ballot words of Section 2, using only $d>0$ in addition to natural-number parameters. The row-word interpretation of fillings and the application of the binomial-sum theorem in Section 5 are written arguments. No claim is made that Lean has formalized the rational-diagonal theorem or produced a recurrence of minimal order.

Released by @Fierthraix under MIT. OpenAI Codex developed the argument, formalization, exposition and checks. No independent human peer review or verified claim of priority.
