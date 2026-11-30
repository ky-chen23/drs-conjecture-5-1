# 松弛 Douglas–Rachford 分裂法的精确末次迭代收敛率

[![Exact Verification & Lean 4 Build](https://github.com/ky-chen23/drs-conjecture-5-1/actions/workflows/verify.yml/badge.svg)](https://github.com/ky-chen23/drs-conjecture-5-1/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24658664.svg)](https://doi.org/10.5281/zenodo.24658664)

**Abbaszadehpeivasti–Zamani 猜想 5.1（PDF 版猜想 2）的自包含精确有理计算机辅助证明**

[English README](./README.md) · [英文技术报告 (PDF)](./paper/drs_conjecture_5_1.pdf) · [统一数学证明 (English)](./proof/01_main_theorem_and_proof.md) · [紧性与结构性障碍 (English)](./proof/02_tightness_and_obstacles.md) · [文献定位与声明 (English)](./proof/03_literature_and_scope.md)

---

## 主定理概述

设 $`\mathcal{H}`$ 为任意实 Hilbert 空间（特别地，对任意有限维 $`d \ge 1`$ 包含 $`\mathcal{H} = \mathbb{R}^d`$），$`f : \mathcal{H} \to \mathbb{R}`$ 为凸且 $`L`$-光滑函数（$`L > 0`$），$`g : \mathcal{H} \to \mathbb{R} \cup \lbrace +\infty\rbrace`$ 为真闭凸函数，且极小点集非空，$`s \in \arg\min_{x \in \mathcal{H}} \lbrace F(x) := f(x) + g(x)\rbrace`$。对任意初始点 $`w_1 \in \mathcal{H}`$、步长 $`\gamma > 0`$ 与松弛因子 $`\lambda > 0`$，考虑**先 $`f`$ 后 $`g`$ 的松弛 Douglas–Rachford 分裂法（DRS）**：

```math
x_k = \mathrm{prox}_{\gamma f}(w_k), \qquad
y_k = \mathrm{prox}_{\gamma g}(2x_k - w_k), \qquad
w_{k+1} = w_k + \lambda(y_k - x_k).
```

**定理（解决 `arXiv:2509.06676v2` 之 [Conjecture 5.1](https://arxiv.org/html/2509.06676v2#S5) / PDF Conjecture 2，并覆盖两个无理正上端点）**  
当无量纲步长积与松弛参数满足

```math
0 < \gamma L \le 2\sqrt{2} - 1, \qquad 0 < \lambda \le \frac{1 + \sqrt{5}}{2}
```

时，对任意初始点 $`w_1 \in \mathcal{H}`$ 及**任意整数迭代轮数 $`N \ge 1`$**，恒有精确非遍历（末次输出）函数值界

```math
F(y_N) - F(s) \le \frac{\|w_1 - s - \gamma\nabla f(s)\|^2}{4\gamma\big[1 + (N - 1)\lambda\big]}.
```

- **全局逐点紧性**：在参数域内每一组 $`(\gamma, L, \lambda, N)`$ 上，一维实例 $`f \equiv 0,\; g(z) = \frac{R}{2\gamma[1 + (N-1)\lambda]}|z|,\; w_1 = R,\; s = 0`$ 严格取等。
- **双上界不可再放宽**：若 $`\gamma L > 2\sqrt{2}-1`$，二维“单轴二次 + 斜子空间指示函数”在 $`N = 1`$ 即给出最坏比值 $`\frac{(1+\gamma L)^2}{8} > 1`$；若 $`\lambda > \frac{1+\sqrt{5}}{2}`$，即使 $`f \equiv 0`$，一维折线反射在 $`N = 2`$ 即突破该界。
- **一般维松弛邻近点算法（RPPA）推论**：令 $`f \equiv 0`$（对任意 $`L > 0`$ 皆 $`L`$-光滑，从而消去步长上界），立即得到任意实 Hilbert 空间中常松弛邻近点法在整个 $`0 < \lambda \le \frac{1+\sqrt{5}}{2}`$ 及全体 $`N \ge 1`$ 上的精确末次目标值界，将 Wang–Ma–Yang–Zhou（2024，`arXiv:2410.08890`）的一般维 $`\lambda \le \sqrt{2}`$ 结果完整推进至黄金分割终点。

---

## 一键精确复算

本仓库**零第三方 Python 依赖，不依赖任何半正定规划（SDP）求解器，也不使用任何浮点容差**。所有凸性/余强制性乘子非负性、多元多项式恒等式（`MVPoly`）、Bernstein 控制矩阵、小松弛外向有理包络求和以及主元置换 $`P M P^\top = L D L^\top`$ 半正定分解，均**完全基于 Python 标准库无限精度有理数 `fractions.Fraction`** 严格核验。

### 环境依赖

- Python `>= 3.10`（**仅需标准库**；见 [`requirements.txt`](./requirements.txt)）
- 可选（Lean 4 形式化工程）：Lean 4 `v4.28.0` + Mathlib `v4.28.0`（见 [`./lean/README.md`](./lean/README.md)）

### 方式一：零依赖极简微内核（`tiny_kernel.py`，约 163 秒）

单独用约 260 行纯标准库脚本独立重放 [`./certificates/`](./certificates/) 中的每一张有理证书：

```bash
python -B tiny_kernel.py
```

实测输出：`Verified 275 certificates, 763 PSD matrices, 13522 exact pivots via pure LDL^T`（耗时 `162.68s`）。

### 方式二：全量端到端主核验器（`verify_all.py`，约 257 秒）

```bash
python -B verify_all.py
```

运行后将依次完成 6 个精确核验阶段（耗时 `256.66s`），并在根目录输出确定性的机器可读审计摘要 [`audit_summary.json`](./audit_summary.json)：

1. **全局参数拼接与有理步长帽审计**：精确核验 11 个 $`\lambda`$ 子区间无缝覆盖 $`(0, \frac{1+\sqrt{5}}{2}]`$，且三组有理光滑帽 $`\rho \in \lbrace \frac{64}{35}, \frac{11}{6}, \frac{373}{204}\rbrace`$ 均严格满足 $`(1 + \rho)^2 > 8`$（即 $`\rho > 2\sqrt{2}-1`$）。
2. **$`N = 1`$ 全局恒等式与二维紧界检验**（基于精确多元多项式 `MVPoly` 检验闭式 6 松弛 + 3 平方分解）。
3. **小欠松弛 $`(0, \frac{1}{3}]`$**：$`(0, \frac{1}{64}]`$ 外向积分包络 + 精确 $`r_*`$ 末端不等式、$`[\frac{1}{64}, \frac{1}{20}]`$ 与 $`[\frac{1}{20}, \frac{1}{14}]`$ 上三角有理包络，以及 $`[\frac{1}{14}, \frac{1}{3}]`$ 上 2,978 个有限步格元 + 33 个二次 Bernstein 变分星形起步区间（**全部 100 个控制矩阵**已统一为纯有理主元 `LDL^T` 严格半正定证明）+ 精确多项式平移尾段。
4. **中段欠松弛与收口区间 $`[\frac{1}{3}, 1]`$**：$`[\frac{1}{3}, \frac{2}{3}]`$ 缩放势 $`V_i`$、$`[\frac{2}{3}, \frac{7}{9}]`$ 平移势 $`W_i`$、三点末端 Schur 补，以及 $`[\frac{7}{9}, \frac{8}{9}]`$ 与 $`[\frac{8}{9}, 1]`$ 上消除线性轨道漂移与折点跳变的函数值重分配二参数相容势 $`U_k^{(p, q)}`$。
5. **过松弛与黄金角区 $`[1, \frac{1+\sqrt{5}}{2}]`$**：$`[1, \frac{6}{5}]`$ 与 $`[\frac{6}{5}, \frac{7}{5}]`$ 七特征过松弛势 $`U_k^{\text{over}}`$、$`[\frac{37}{25}, \frac{1+\sqrt{5}}{2}]`$ 上 $`N = 2`$ 精确黄金因子块分解，以及 $`[\frac{7}{5}, \frac{81}{50}] \supset [\frac{7}{5}, \frac{1+\sqrt{5}}{2}]`$ 上四子格反向梯度桥（$`k = 10 \to 45 \to 64`$）与 $`k \ge 64`$ 统一下降。（*补充试探说明*：我们在 $`[7/5, 81/50]`$ 全区间、二等分与四等分子区间上进行了锥 SDP 搜索，测试能否由 7 特征仿射势函数在 $`m \le 32`$ 实现直接统一下降，结果在全部 7 个区间上均不可行，因此完整保留 `07`/`08` 中已由纯有理 `LDL^T` 严格核验的全部 159 座桥梁。）
6. **独立具象轨道与故障注入自检**：350 组紧性取等轨道、二维非单调与共轭 ADMM 不占优反例、15 组 Huber + $`|z|`$ 折点轨道及不定/非对称矩阵拒真自检。

---

## Lean 4 形式化

Lean 与 Mathlib v4.28.0 已编通两个顶层定理。`DrsConjecture.conjecture_5_1`
给出任意实 Hilbert 空间中，全部 `0 < γL ≤ 2√2−1`、`0 < λ ≤ (1+√5)/2`
及整数 `N ≥ 1` 的末次目标值界。`DrsConjecture.rppa_golden_ratio_bound` 取光滑函数恒为零，
适用于任意正的邻近步长。[顶层 Lean 陈述](./lean/DrsConjecture/MainTheorem.lean)

论文的第 `N` 步对应 Lean 的 `O.y (N-1)`。小松弛区的证明用到端点网格、两个中间区间、
2,978 个有限前缀格元和 100 个 Bernstein 控制矩阵。黄金比例区间通过 159 座有限桥梁接入无穷下降段。
解析证明与证书健全性引理使用 Lean 标准公理，具体整数和有理格元使用 `native_decide`。[构建与公理审计](./lean/README.md)

---

## 目录结构说明

- [`tiny_kernel.py`](./tiny_kernel.py)：零依赖独立微内核（~260 行纯标准库重放全部 275 份 JSON 证书 / 763 个 PSD 矩阵）。
- [`verify_all.py`](./verify_all.py)：端到端 6 阶段全量复算脚本，输出 [`audit_summary.json`](./audit_summary.json)。
- [`.github/workflows/verify.yml`](./.github/workflows/verify.yml)：自动运行 `tiny_kernel.py`、`verify_all.py` 与 Lean 4 编译审计的 GitHub Actions 工作流。
- [`paper/drs_conjecture_5_1.pdf`](./paper/drs_conjecture_5_1.pdf)（源码 [`drs_conjecture_5_1.tex`](./paper/drs_conjecture_5_1.tex)）：英文学术技术报告 PDF 及可编译 LaTeX 源码。
- [`proof/01_main_theorem_and_proof.md`](./proof/01_main_theorem_and_proof.md)：主定理、Hilbert 空间与 RPPA 推论、四大证明引擎与 12 行全覆盖拼接总表（英文）。
- [`proof/02_tightness_and_obstacles.md`](./proof/02_tightness_and_obstacles.md)：全部紧性取等构造、边界反例及为何需要两套势函数与子格拆分的代数障碍证明（英文）。
- [`proof/03_literature_and_scope.md`](./proof/03_literature_and_scope.md)：`arXiv:2509.06676v2` HTML/PDF 双编号对照、相关文献逐项排重与计算机辅助证明边界声明（英文）。
- [`verifier/`](./verifier/)：零外部耦合的纯 Python 标准库有理 / `MVPoly` 复算模块。
- [`lean/`](./lean/)：完整的 Lean 4 + Mathlib `v4.28.0` 全域形式化证明工程（991 个 `.lean` 文件、零 `sorry`，导出顶层定理 `DrsConjecture.conjecture_5_1` 与 `rppa_golden_ratio_bound`，详见 [`./lean/README.md`](./lean/README.md)）。
- [`certificates/`](./certificates/)：8 份零冗余精确有理证书 JSON（每个键均直接用于主定理证明）。

---

## 方法论、AI 协作透明声明与引用

- **零数值容差与零求解器信任**：数值 SDP 仅用于前期启发式搜索候选势函数模板与稀疏乘子结构；最终仓库不依赖任何数值求解器或浮点容差，每一步数学证明均在 $`\mathbb{Q}`$（及两处无理端点处的 $`\mathbb{Q}(\sqrt{2}), \mathbb{Q}(\sqrt{5})`$）上由确定性纯标准库精确算术与 Lean 4 核验。
- **署名责任与 AI 协作透明声明**：遵循数学界新兴规范（包括《莱顿人工智能与数学宣言》），**人类作者承担唯一署名与全部学术责任**。本项目在证明探索、Lyapunov 模板迭代、有理化脚本、文档起草与 Lean 4 形式化工程中借助了生成式 AI 工具作为研究与编程助手；但**证明的任何一步均不依赖对 AI 推理的信任**——任何人均可独立运行 `tiny_kernel.py`、`verify_all.py` 与 `lake build DrsConjecture` 从零复核全部结果。
- **同期独立工作说明**：YiFan Wang 于 `2026-11-28 17:10 UTC` 在 Zenodo 独立归档了 Conjecture 5.1 的计算机辅助证明（[`10.5281/zenodo.24632906`](https://doi.org/10.5281/zenodo.24632906)，[GitHub](https://github.com/XiaTiaoQAQ/drs-last-shadow-bounds)），较本仓库 `v1.0.0` 归档（`2026-11-29 17:41 UTC`）早约一天。两项工作独立完成、方法与侧重点互补：Wang (2026) 在有限维下通过解析与 46 份有理张量 Bernstein 证书证明了 Conjecture 5.1，并给出 Conjecture 5.6/5.7 的反例及对应 Lean 4 验证；本仓库则通过四引擎 Lyapunov 体系、单文件 `LDL^T` 微内核以及任意实内积空间上的完整 Lean 4 + Mathlib 形式化证明了 Conjecture 5.1 与黄金分割 RPPA 推论（`v2.0.0`，`2026-11-30 00:17 UTC`）。详见 [`proof/03_literature_and_scope.md`](./proof/03_literature_and_scope.md)。
- **引用与永久归档**：标准引用元数据见 [`CITATION.cff`](./CITATION.cff)，Zenodo 永久归档 DOI 如下：
  - 概念 DOI（永久指向最新版本）：[`10.5281/zenodo.24658664`](https://doi.org/10.5281/zenodo.24658664)
  - `v2.0.0`（完整 Lean 4 + Mathlib 全域形式化版，`2026-11-30 00:17 UTC`）：[`10.5281/zenodo.24666339`](https://doi.org/10.5281/zenodo.24666339)
  - `v1.0.0`（首发精确有理证明 + Lean 核心版，`2026-11-29 17:41 UTC`）：[`10.5281/zenodo.24658665`](https://doi.org/10.5281/zenodo.24658665)

```bibtex
@software{chen2026drs,
  author       = {Chen, Keyu},
  title        = {{Exact Non-Ergodic Convergence Rate of Relaxed Douglas--Rachford Splitting: A Computer-Assisted Proof of Abbaszadehpeivasti--Zamani Conjecture 5.1}},
  year         = {2026},
  month        = nov,
  version      = {v2.0.1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24658664},
  url          = {https://doi.org/10.5281/zenodo.24658664}
}
```

- **审稿状态**：本成果为可一键独立复核的计算机辅助证明，正式外部同行评审以学术界后续独立审阅为准。
- **联系方式**：如有数学讨论、复核反馈或学术交流，欢迎提交 [GitHub Issue](https://github.com/ky-chen23/drs-conjecture-5-1/issues) 或通过个人主页 [`@ky-chen23`](https://github.com/ky-chen23) 联系作者。
