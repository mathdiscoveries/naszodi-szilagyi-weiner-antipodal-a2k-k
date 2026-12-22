## 1. Exact Definition (from `arXiv:2307.16857v3`, Section 1, p. 2)

A set $S \subset \mathbb{R}^d$ is **antipodal of rank $k$** if for every $(k+1)$-element subset $\{q_1, \dots, q_{k+1}\} \subset S$, there exists an affine map $\varphi : \operatorname{conv}(S) \to \Delta_k$ mapping $q_1, \dots, q_{k+1}$ bijectively onto the $k+1$ vertices $e_1, \dots, e_{k+1}$ of the standard $k$-simplex $\Delta_k = \{x \in \mathbb{R}_{\ge 0}^{k+1} : \sum_{r=1}^{k+1} x_r = 1\}$. Let $A(d, k)$ denote the maximum cardinality of a rank-$k$ antipodal set in $\mathbb{R}^d$.

- Note: This is the non-strict (Klee-type) notion; points of $S \setminus \{q_1, \dots, q_{k+1}\}$ are permitted to map onto vertices of $\Delta_k$.
- In `arXiv:2307.16857v3`:
  - Theorem 1 gives $A(d, k) \le k ((k+1)/k)^d$ (so $A(4, 2) \le 2 (3/2)^4 = 10.125 \implies \le 10$).
  - Theorem 8 proves $\operatorname{conv}(S)$ is a $k$-neighborly convex polytope when $|S| \ge k + 1$ (which forces $\dim(\operatorname{aff}(S)) \ge k$), yielding Theorem 2: $A(d, k) = d + 1$ whenever $d/2 < k \le d$. (Under the universal $(k + 1)$-subset quantifier, sets of size at most $k$ satisfy rank-$k$ antipodality vacuously when $k > d$, e.g. $A(1, 3) \ge 3$.)
  - Page 3 remarks that for $k = 2, d_0 = 4$, neither Theorem 1 nor Theorem 2 rules out a rank-2 antipodal set of size $6$ in $\mathbb{R}^4$ (which via Theorem 3 + Körner–Marton would beat the simplex-based $1.085^d$ lower bound for $A(d, 2)$).

---

## 2. Alternate Gale-Diagram Proof of $A(2k, k) = 2k + 2$ for Every Integer $k \ge 1$

### Theorem
For every integer $k \ge 1$, $A(2k, k) = 2k + 2$. (Affine uniqueness of maximizers is not proved in this note and is not formalized in the Lean 4 package.)

### Part A: Lower bound $A(2k, k) \ge 2k + 2$ (for all $k \ge 1$)

Let $v_1, \dots, v_{k+1} \in \mathbb{R}^k \times \{0\} \subset \mathbb{R}^{2k}$ be the vertices of a $k$-simplex centered at the origin ($\sum_{i=1}^{k+1} v_i = 0$, any $k$ of them linearly independent in $\mathbb{R}^k \times \{0\}$), and let $w_1, \dots, w_{k+1} \in \{0\} \times \mathbb{R}^k \subset \mathbb{R}^{2k}$ be the vertices of a $k$-simplex centered at the origin ($\sum_{j=1}^{k+1} w_j = 0$, any $k$ of them linearly independent in $\{0\} \times \mathbb{R}^k$). Set $V = \{v_1, \dots, v_{k+1}\}$, $W = \{w_1, \dots, w_{k+1}\}$, and $S = V \cup W \subset \mathbb{R}^{2k}$ ($|S| = 2k + 2$).

Since $\operatorname{aff}(S) = \mathbb{R}^{2k}$ and $|S| = 2k + 2$, the space of affine dependences among $S$ is $1$-dimensional, spanned by the single relation
$$\sum_{i=1}^{k+1} v_i - \sum_{j=1}^{k+1} w_j = 0.$$
Consequently, any assignment of targets $y(v_i), y(w_j) \in \mathbb{R}^{k+1}$ extends uniquely to an affine map $\varphi : \mathbb{R}^{2k} \to \mathbb{R}^{k+1}$ if and only if
$$\sum_{i=1}^{k+1} y(v_i) = \sum_{j=1}^{k+1} y(w_j).$$

Let $Q \subset S$ be any $(k+1)$-subset, and write $V_0 = Q \cap V$ ($|V_0| = a$) and $W_0 = Q \cap W$ ($|W_0| = b$), where $a + b = k + 1$. Then $|V \setminus V_0| = k + 1 - a = b$ and $|W \setminus W_0| = k + 1 - b = a$. Assign targets in the vertex set $\{e_1, \dots, e_{k+1}\}$ of $\Delta_k$ by choosing any bijections:
- $V_0 \to \{e_1, \dots, e_a\}$,
- $W_0 \to \{e_{a+1}, \dots, e_{k+1}\}$,
- $V \setminus V_0 \to \{e_{a+1}, \dots, e_{k+1}\}$,
- $W \setminus W_0 \to \{e_1, \dots, e_a\}$.

Then both $V$ and $W$ map bijectively onto $\{e_1, \dots, e_{k+1}\}$, so $\sum_{v \in V} y(v) = \mathbf{1} = \sum_{w \in W} y(w)$. Therefore $y$ extends to an affine map $\varphi : \mathbb{R}^{2k} \to \mathbb{R}^{k+1}$ with $\varphi(S) \subset \{e_1, \dots, e_{k+1}\} \subset \Delta_k$ (hence $\varphi(\operatorname{conv}(S)) \subset \Delta_k$) that maps $Q = V_0 \cup W_0$ bijectively onto $\{e_1, \dots, e_{k+1}\}$. Thus $S$ is rank-$k$ antipodal, proving $A(2k, k) \ge 2k + 2$.

*(Unformalized remark on non-strictness of $\Delta_k \oplus \Delta_k$: for $S = V \cup W$ constructed above with $Q = \{v_1, \dots, v_k, w_1\}$ and the balanced affine dependence $\sum \alpha_i v_i = \sum \beta_j w_j$ ($\alpha_i = \beta_j = 1/(k+1)$), coordinate $k+1$ of $\sum \alpha_i \varphi(v_i) = \sum \beta_j \varphi(w_j)$ forces $\varphi(v_{k+1}) = e_{k+1}$, showing that $\Delta_k \oplus \Delta_k$ is non-strictly antipodal. Showing that an arbitrary $(2k+2)$-point rank-$k$ antipodal maximizer decomposes into two simplex blocks is not proved here and is outside the Lean 4 formalization.)*

### Part B: Upper bound $A(2k, k) \le 2k + 2$ (for all $k \ge 1$)

Suppose for contradiction that there exists a rank-$k$ antipodal set in $\mathbb{R}^{2k}$ of cardinality at least $2k + 3$. Since rank-$k$ antipodality is hereditary (restricting $\varphi : \operatorname{conv}(S) \to \Delta_k$ to $\operatorname{conv}(S')$ preserves the property), pass to a subset $S = \{v_0, \dots, v_{2k+2}\} \subset \mathbb{R}^{2k}$ of cardinality $n = 2k + 3$.

1. **Full dimension and vertex set:** Since $|S| = 2k + 3 \ge k + 1$, picking any $(k + 1)$-subset $Q \subset S$ and an affine map $\varphi$ sending $Q$ bijectively onto the $k + 1$ affinely independent vertices of $\Delta_k$ forces $d' = \dim(\operatorname{aff}(S)) \ge \dim(\operatorname{aff}(Q)) \ge k$. If $d' < 2k$, then $d'/2 < k \le d'$, so Theorem 2 of Naszódi–Szilágyi–Weiner applies on $\operatorname{aff}(S) \cong \mathbb{R}^{d'}$ and gives $|S| \le d' + 1 \le 2k < 2k + 3$, a contradiction. Thus $\operatorname{aff}(S) = \mathbb{R}^{2k}$. By Theorem 8 (and for $k = 1$, the same argument applied to $0$-faces), $P = \operatorname{conv}(S)$ is a $k$-neighborly $(2k)$-polytope whose vertex set is all of $S$ (for every $k$-subset $A \subset S$, $\operatorname{conv}(A)$ is a face of $P$ with $\operatorname{conv}(A) \cap S = A$).

2. **Two-dimensional Gale diagram:** Let $V \in \mathbb{R}^{(2k+1) \times (2k+3)}$ have columns $(1, v_i^\top)^\top$. Since $\operatorname{aff}(S) = \mathbb{R}^{2k}$, $\operatorname{rank}(V) = 2k + 1$, so $\dim \ker(V) = 2$. Pick a basis $\{c^{(1)}, c^{(2)}\}$ of $\ker(V)$ and define the Gale vectors $g_i = (c^{(1)}_i, c^{(2)}_i)^\top \in \mathbb{R}^2$ ($i = 0, \dots, 2k+2$). Then $\sum_{i=0}^{2k+2} g_i = 0$ and $\operatorname{span}\{g_0, \dots, g_{2k+2}\} = \mathbb{R}^2$. Moreover, for EVERY affine functional $f : \mathbb{R}^{2k} \to \mathbb{R}$,
   $$\sum_{i=0}^{2k+2} f(v_i) g_i = 0.$$

3. **Strictly alternating cyclic order of the Gale rays:** For every $k$-subset $A \subset \{0, \dots, 2k+2\}$, because $\operatorname{conv}\{v_i : i \in A\}$ is a face of $P$ meeting $S$ only at $A$, there exists a supporting affine functional $f$ of $P$ with $f(v_i) = 0$ for $i \in A$ and $f(v_j) > 0$ for $j \notin A$, whence $\sum_{j \notin A} w_j g_j = 0$ with $w_j = f(v_j) > 0$.
   Suppose an open half-plane $U = \{x \in \mathbb{R}^2 : \langle a, x \rangle > 0\}$ ($a \neq 0$) contains at most $k$ of the vectors $g_0, \dots, g_{2k+2}$. Since $\operatorname{span}\{g_0, \dots, g_{2k+2}\} = \mathbb{R}^2$ and $\sum_{i=0}^{2k+2} g_i = 0$, there exists at least one index $j_0$ with $\langle a, g_{j_0} \rangle < 0$. Because $|\{i : g_i \in U\}| \le k$ and $j_0 \notin \{i : g_i \in U\}$, choose a $k$-subset $A \subset \{0, \dots, 2k+2\} \setminus \{j_0\}$ containing $\{i : g_i \in U\}$. Then $\langle a, g_j \rangle \le 0$ for every $j \notin A$, with strict inequality $\langle a, g_{j_0} \rangle < 0$ for $j_0 \notin A$. Since $w_j > 0$ for all $j \notin A$, this forces $\sum_{j \notin A} w_j \langle a, g_j \rangle < 0$, contradicting $\sum_{j \notin A} w_j g_j = 0$. (The direct proof implemented in Lean does not use this Gale-diagram step.)
   Therefore, **every open half-plane through $0$ contains at least $k + 1$ of the $2k + 3$ vectors $g_i$.**
   Consequently, any line $L$ through $0$ has complementary open half-planes each containing at least $k + 1$ vectors, so $|L \cap \{g_0, \dots, g_{2k+2}\}| \le (2k+3) - 2(k+1) = 1$. Hence every $g_i \neq 0$, no two $g_i, g_j$ are collinear (neither positively nor negatively proportional), and ordering the rays $\mathbb{R}_{>0} g_i$ counter-clockwise around $S^1$ as $g_0, g_1, \dots, g_{2k+2}$ (indices modulo $n = 2k + 3$), for every $i \in \mathbb{Z}/n\mathbb{Z}$:
   $$\det(g_i, g_{i+r}) > 0 \quad (1 \le r \le k + 1), \qquad \det(g_i, g_{i+r}) < 0 \quad (k + 2 \le r \le 2k + 2).$$

4. **Two determinant inequalities from rank-$k$ antipodality:** Fix any $i \in \mathbb{Z}/n\mathbb{Z}$.
   - **First inequality:** Apply rank-$k$ antipodality to the $(k+1)$-subset $Q = \{i - k, \dots, i - 1\} \cup \{i + 1\}$ (indices mod $n$). Let $y_j = \varphi_{i+1}(v_j) \in [0, 1]$ be the coordinate of the affine map $\varphi : \operatorname{conv}(S) \to \Delta_k$ corresponding to $v_{i+1}$. Then $y_{i+1} = 1$, $y_s = 0$ for $s \in \{i - k, \dots, i - 1\}$, and $0 \le y_j \le 1$ for $j \in \{i, i + 2, \dots, i + k + 2\}$. From $\sum_{j=0}^{2k+2} y_j g_j = 0$, applying $\det(g_i, \cdot)$ gives:
     $$\det(g_i, g_{i+1}) + \sum_{j=i+2}^{i+k+1} y_j \underbrace{\det(g_i, g_j)}_{> 0} + y_{i+k+2} \underbrace{\det(g_i, g_{i+k+2})}_{< 0} = 0.$$
     Since $y_j \ge 0$ ($j = i+2, \dots, i+k+1$) and $y_{i+k+2} \le 1$,
     $$\det(g_i, g_{i+1}) \le y_{i+k+2} \big(-\det(g_i, g_{i+k+2})\big) \le \det(g_{i+k+2}, g_i).$$
   - **Second inequality:** Apply rank-$k$ antipodality to $Q' = \{i\} \cup \{i + 2, \dots, i + k + 1\}$ and take the coordinate $y'_j = \varphi'_i(v_j) \in [0, 1]$ corresponding to $v_i$. Then $y'_i = 1$, $y'_s = 0$ for $s \in \{i + 2, \dots, i + k + 1\}$, and the remaining indices are $\{i + 1, i + k + 2, \dots, i + 2k + 2\}$. Applying $\det(\cdot, g_{i+1})$ to $\sum_j y'_j g_j = 0$:
     $$\det(g_i, g_{i+1}) + \sum_{j=i+k+3}^{i+2k+2} y'_j \underbrace{\det(g_j, g_{i+1})}_{> 0} + y'_{i+k+2} \underbrace{\det(g_{i+k+2}, g_{i+1})}_{< 0} = 0,$$
     where $\det(g_j, g_{i+1}) = -\det(g_{i+1}, g_j)$ is strictly positive for $j \in \{i+k+3, \dots, i+2k+2\}$ and strictly negative for $j = i + k + 2$. Since $y'_j \ge 0$ and $y'_{i+k+2} \le 1$,
     $$\det(g_i, g_{i+1}) \le y'_{i+k+2} \big(-\det(g_{i+k+2}, g_{i+1})\big) \le \det(g_{i+1}, g_{i+k+2}).$$

5. **Three-line algebraic contradiction:** Because $\det(g_i, g_{i+1}) > 0$, $(g_i, g_{i+1})$ is a basis of $\mathbb{R}^2$. By Cramer's rule, for every $i \in \mathbb{Z}/n\mathbb{Z}$,
   $$-g_{i+k+2} = p_i g_i + q_i g_{i+1},$$
   where by Step 4,
   $$p_i = \frac{\det(-g_{i+k+2}, g_{i+1})}{\det(g_i, g_{i+1})} = \frac{\det(g_{i+1}, g_{i+k+2})}{\det(g_i, g_{i+1})} \ge 1, \qquad q_i = \frac{\det(g_i, -g_{i+k+2})}{\det(g_i, g_{i+1})} = \frac{\det(g_{i+k+2}, g_i)}{\det(g_i, g_{i+1})} \ge 1.$$
   Evaluating this identity at $i = 0$, $i = k + 1$, and $i = k + 2$ (modulo $n = 2k + 3$, so $(k+1)+(k+2) \equiv 0$ and $(k+2)+(k+2) \equiv 1$):
   $$-g_{k+2} = p_0 g_0 + q_0 g_1, \qquad -g_0 = p_{k+1} g_{k+1} + q_{k+1} g_{k+2}, \qquad -g_1 = p_{k+2} g_{k+2} + q_{k+2} g_{k+3}.$$
   Substituting the second and third equations into $g_{k+2} = p_0(-g_0) + q_0(-g_1)$ and rearranging yields
   $$p_0 p_{k+1} g_{k+1} + (p_0 q_{k+1} + q_0 p_{k+2} - 1) g_{k+2} + q_0 q_{k+2} g_{k+3} = 0.$$
   Applying $\det(g_{k+1}, \cdot)$ gives
   $$(p_0 q_{k+1} + q_0 p_{k+2} - 1) \det(g_{k+1}, g_{k+2}) + q_0 q_{k+2} \det(g_{k+1}, g_{k+3}) = 0.$$
   For EVERY integer $k \ge 1$, we have $k + 1 \ge 2$, so BOTH $g_{k+2}$ and $g_{k+3}$ lie in the left open half-plane of $g_{k+1}$: $\det(g_{k+1}, g_{k+2}) > 0$ and $\det(g_{k+1}, g_{k+3}) > 0$. Moreover $p_0 q_{k+1} + q_0 p_{k+2} - 1 \ge 1 + 1 - 1 = 1 > 0$ and $q_0 q_{k+2} \ge 1 > 0$. Hence the left-hand side is strictly positive, a contradiction.

Thus $A(2k, k) \le 2k + 2$, completing the proof that **$A(2k, k) = 2k + 2$ for every $k \ge 1$**. $\blacksquare$
