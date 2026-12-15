# 几何理想三角剖分的最优价数界

**Ke Feng、Aijin Lin 和 Longxiang Wu**

本仓库用 Lean 4 形式化证明了论文 *The sharp valence bound for geometric ideal triangulations*（`CFMP-A-R2-revised-en.tex`）中的数学结论。[论文索引](docs/Results.md)列出了全部 27 条编号结论及其证明。[English](README.md)

## 摘要

我们证明，若一个有非空边界的紧连通三维流形的理想三角剖分中，每条边的价数都至少为七，则该剖分具有几何实现，且这一界是最优的。为证明几何实现的存在性，我们估计绕每条提升边的转角，并通过计算边界上的有向面积确定转角的符号。我们还利用每个四面体中六条边的价数给出体积下界，并导出边长和体积的渐近展开。当最小价数趋于无穷时，这些展开对三角剖分和各边的价数都是一致的。对于每个 $n \ge 2$，我们构造一族由 $3n$ 个四面体组成的极小三角剖分。各剖分中对应四面体的边价数多重集相同，但体积恰有 $n+1$ 个不同取值。将这些体积从小到大排列，相邻两项之差严格递减。我们还确定了每个体积对应的同胚类型数。

## 主要结论

设 $\mathcal T$ 是边界非空的紧连通三维流形 $M$ 的一个理想三角剖分，记 $m$ 为 $\mathcal T$ 的最小边价数。

**定理 1.1**　若 $m \ge 7$，则 $\mathcal T$ 是几何的。可以将其中的四面体实现为双曲空间 $\mathbb H^3$ 中的非退化紧截断超理想四面体，使得给定的配对均为侧面之间的等距映射，且每条边周围的二面角之和均为 $2\pi$。无论 $M$ 是否可定向，所得边长都唯一确定。

**推论 1.2**　即使只考虑边界连通的可定向流形，并要求三角剖分具有严格角结构，保证 $\mathcal T$ 是几何的最小边价数下界仍为 $7$。

**证明**　姊妹论文中[由 175 个四面体组成的反例](docs/Example175.md)给出了一个边界连通的可定向流形的非几何理想三角剖分。该剖分具有严格角结构，边价数为 $6$、$20$ 和 $83$。因此下界 $6$ 不足以保证几何性，而由定理 1.1 可知下界 $7$ 已经足够。$\square$

## 从哪里开始读

| 文件 | 内容 |
| --- | --- |
| [`Showcase.lean`](Showcase.lean) | 定理 1.1 和推论 1.2 的 Lean 命题 |
| [`Showcase_WithProofs.lean`](Showcase_WithProofs.lean) | 这两个命题的证明及公理依赖 |
| [`Lean_Code.lean`](Lean_Code.lean) | 导入[完整证明库](Lean_Code) |
| [`docs/Results.md`](docs/Results.md) | 论文全部 27 个编号结果及其 Lean 声明链接 |

[定理 1.1](Lean_Code/MainTheorem.lean#L33) 的证明将定向覆盖上的存在性、下降论证和唯一性结合起来。[流形版本](Lean_Code/Interfaces/Manifold.lean#L73)从流形假设推出展示文件中的边条件。[推论 1.2](Lean_Code/Proofs/Sharp/Expanded.lean#L13) 使用了 [175 个四面体的反例](Lean_Code/Interfaces/Witness175.lean#L16)。

## 构建

安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令。

```sh
lake exe cache get
lake build
lake env lean Showcase_WithProofs.lean
```

项目使用 Lean 4.28.0，Mathlib 版本由 [`lake-manifest.json`](lake-manifest.json) 锁定。最后一条命令会打印两个展示定理所依赖的公理。

运行 `python3 verification/verify.py --full --frozen` 可执行完整的内核回放与公理审计。[服务器验收记录](verification/evidence/README.md)包含从空项目缓存开始的构建日志和离线核对方法。[证明范围](docs/Scope.md)介绍了源码组织及形式化所用的数学约定。
