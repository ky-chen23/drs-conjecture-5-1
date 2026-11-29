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

## Lean 4 + Mathlib 形式化进度（`./lean/`）

除完整覆盖整个参数域 $`(0, 2\sqrt{2}-1] \times (0, \frac{1+\sqrt{5}}{2}]`$ 的纯 Python 标准库精确有理证明外，仓库还在 [`./lean/`](./lean/) 下持续推进 **`leanprover/lean4:v4.28.0` + Mathlib `v4.28.0`** 形式化证明（全部已合入模块**零 `sorry`**，详见 [`./lean/README.md`](./lean/README.md)）：

| 层级 | 已验证内容与核心定理 | 公理审计（`#print axioms`） |
| :--- | :--- | :--- |
| **核心理论与通用引擎**（9 个模块：`Basic`、`Normalization`、`GramKernel`、`OneStep`、`TwoStepGolden`、`Sharpness`、`TailDeterminant`、`IntLdlt`、`CertEngine`） | Hilbert 空间 DRS/RPPA 定义、规范化规约、Gram/Bernstein/Positivstellensatz 健全性、全局 $`N=1`$ 定理、$`N=2`$ 黄金分割角区定理、一维全局紧性与二维 $`N=1`$ 阈值锐度比、三组无穷尾段下降与数学归纳，以及纯内核无分数 Bareiss 与整数 Bernstein 证书回放健全性（`fixedCert_sound`、`correctedCert_sound_V/W`）。 | **仅标准公理**：`[propext, Classical.choice, Quot.sound]` |
| **全步长区间端到端闭环**（`Certs/Interval_1_3_to_2_3`、`Certs/Interval_2_3_to_7_9`） | 在 Lean 4 中端到端证完整个 $`\lambda \in [\frac{1}{3}, \frac{2}{3}]`$（`drs_bound_interval_1_3_to_2_3`，回放 `01` 全部 15 张证书）与 $`\lambda \in [\frac{2}{3}, \frac{7}{9}]`$（`drs_bound_interval_2_3_to_7_9`，回放 `02` 全部 5 张证书）上对**任意 $`N \ge 1`$** 的 Conjecture 5.1。 | 标准公理 + `Lean.ofReduceBool`、`Lean.trustCompiler`（仅用于具体整数证书叶子检验的 `native_decide`） |
| **其余参数区间**（$`(0, \frac{1}{3}]`$ 与 $`[\frac{7}{9}, \varphi]`$） | 已在 [`tiny_kernel.py`](./tiny_kernel.py) 与 [`verify_all.py`](./verify_all.py) 中通过精确有理算术全域核验；Lean 4 证书回放与顶层总定理拼接正在推进中（计划在后续版本发布）。 | 纯标准库精确有理核验（零浮点、零求解器） |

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
- [`lean/`](./lean/)：Lean 4 + Mathlib `v4.28.0` 形式化工程（9 个纯内核模块 + 2 个全 $`N`$ 区间定理，详见 [`./lean/README.md`](./lean/README.md)）。
- [`certificates/`](./certificates/)：8 份零冗余精确有理证书 JSON（每个键均直接用于主定理证明）。

---

## 方法论、AI 协作透明声明与引用

- **零数值容差与零求解器信任**：数值 SDP 仅用于前期启发式搜索候选势函数模板与稀疏乘子结构；最终仓库不依赖任何数值求解器或浮点容差，每一步数学证明均在 $`\mathbb{Q}`$（及两处无理端点处的 $`\mathbb{Q}(\sqrt{2}), \mathbb{Q}(\sqrt{5})`$）上由确定性纯标准库精确算术与 Lean 4 核验。
- **署名责任与 AI 协作透明声明**：遵循数学界新兴规范（包括《莱顿人工智能与数学宣言》），**人类作者承担唯一署名与全部学术责任**。本项目在证明探索、Lyapunov 模板迭代、有理化脚本、文档起草与 Lean 4 形式化工程中借助了生成式 AI 工具作为研究与编程助手；但**证明的任何一步均不依赖对 AI 推理的信任**——任何人均可独立运行 `tiny_kernel.py`、`verify_all.py` 与 `lake build DrsConjecture` 从零复核全部结果。
- **引用与永久归档**：标准引用元数据见 [`CITATION.cff`](./CITATION.cff)；如需引用本项目，建议注明对应的 GitHub Release 版本号及关联的 Zenodo 永久 DOI。
- **审稿状态**：本成果为可一键独立复核的计算机辅助证明，正式外部同行评审以学术界后续独立审阅为准。
