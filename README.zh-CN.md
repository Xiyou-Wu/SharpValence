# 几何理想三角剖分的最优价数界

**Ke Feng、Aijin Lin 和 Longxiang Wu**

本仓库用 Lean 4 形式化证明了论文 *The sharp valence bound for geometric ideal triangulations*（`CFMP-A-R2-revised-en.tex`）中的数学结论。[论文索引](docs/Results.md)列出了全部 27 条编号结论及其证明。[English](README.md)

## 摘要

我们证明，若一个有非空边界的紧连通三维流形的理想三角剖分中，每条边的价数都至少为七，则该剖分具有几何实现，且这一界是最优的。为证明几何实现的存在性，我们估计绕每条提升边的转角，并通过计算边界上的有向面积确定转角的符号。我们还利用每个四面体中六条边的价数给出体积下界，并导出边长和体积的渐近展开。当最小价数趋于无穷时，这些展开对三角剖分和各边的价数都是一致的。对于每个 $n \ge 2$，我们构造一族由 $3n$ 个四面体组成的极小三角剖分。各剖分中对应四面体的边价数多重集相同，但体积恰有 $n+1$ 个不同取值。将这些体积从小到大排列，相邻两项之差严格递减。我们还确定了每个体积对应的同胚类型数。

## 主要结论

**定理 1.1**　设 $\mathcal T$ 是一个紧连通三维流形的有限理想三角剖分，且该流形的边界非空。若每条边的价数至少为 $7$，则可以用双曲空间 $\mathbb H^3$ 中的紧截断超理想四面体几何实现 $\mathcal T$。给定的面配对均为等距映射，每条边周围的二面角之和均为 $2\pi$。即使流形不可定向，各条边的长度也唯一确定。

**推论 1.2**　即使要求流形可定向、边界连通，且三角剖分具有严格角结构，价数下界 $7$ 仍然最优。证明所用的[反例](docs/Example175.md)由 175 个四面体组成，最小边价数为 $6$。

## 证明入口

- [`Review/Expected.lean`](Review/Expected.lean#L50) 用面配对和边长表述主定理。
- [`CFMPA/Main.lean`](CFMPA/Main.lean#L33) 证明几何实现的存在性和边长的唯一性。[`Review/Manifold.lean`](Review/Manifold.lean#L73) 从流形假设推出主定理。
- [`Review/Witness175.lean`](Review/Witness175.lean#L16) 验证[最优性证明](CFMPA/Sharp/Expanded.lean#L13)所用的反例。
- [`CFMPA.lean`](CFMPA.lean) 导入整个证明库。
- [`Tests/Acceptance.lean`](Tests/Acceptance.lean#L28) 用独立写出的定理陈述核对证明结果。

## 构建

安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
lake env lean Tests/Acceptance.lean
```

项目使用 Lean 4.28.0，Mathlib 版本由 [`lake-manifest.json`](lake-manifest.json) 锁定。[验收记录](evidence/README.md)包含完整的公理审计与内核回放结果。[证明范围](docs/Scope.md)说明了形式化采用的数学约定。
