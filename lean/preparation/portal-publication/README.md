# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Infinite Paths Through Visible Lattice Points with a Composite Coordinate (Erdős Problem 1212)

## Original statement

    Is there a path to infinity in the graph of visible lattice points such that every vertex on the path has both coordinates greater than $1$ and at least one composite coordinate? The path consists of pairwise distinct vertices $(x_n,y_n)_{n\ge 0}$ with $x_n+y_n\to+\infty$ as $n\to\infty$.

## Source or original work

    Paul Erdős, A survey of problems in combinatorial number theory, Annals of Discrete Mathematics 6 (1980), pp. 89–115. See p. 114, the question beginning “Perhaps I should have asked” in the paragraph on visible lattice points.

## Definitions and assumptions

    A visible lattice point is a pair of positive integers $(x,y)$ with $\gcd(x,y)=1$. Two visible lattice points are adjacent exactly when one coordinate is the same and the other differs by $1$.

## Source attribution

Authors: Paul Erdős

Location: A survey of problems in combinatorial number theory, p. 114, question beginning “Perhaps I should have asked” in the paragraph on visible lattice points.

Paul Erdős posed the strengthened question on p. 114 and credited Stewart with settling the earlier version that excludes coordinate one. Formal Conjectures supplied the baseline formal statement. Alex Chengyu Li answered the strengthened existence question affirmatively in Theorem 1.1 of Infinite paths in the composite-restricted visible lattice, with a companion Lean formalization giving a simple ray with a limiting coordinate ratio.

Previous manuscript commit: `727bb8a3c9efb8a17317f5b5fd150c9a294d798c`

## 中文题名

经过至少一坐标为合数的可见格点的无穷路径（Erdős 问题 1212）

## 中文题面

在可见格点图中，是否存在一条趋于无穷的路径，使路径上每个点的两个坐标都大于 $1$，且至少一个坐标为合数？路径由两两不同的顶点 $(x_n,y_n)_{n\ge 0}$ 组成，且当 $n\to\infty$ 时，$x_n+y_n\to+\infty$。

## 中文假设

可见格点是满足 $\gcd(x,y)=1$ 的正整数对 $(x,y)$。两个可见格点相邻，当且仅当一个坐标相同、另一个坐标相差 $1$。

## 中文来源说明

Paul Erdős，《组合数论问题综述》，Annals of Discrete Mathematics 第 6 卷（1980 年），第 89–115 页。原问见第 114 页可见格点一段中以“Perhaps I should have asked”开头的句子。
