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
0 \lt \gamma L \le 2\sqrt{2} - 1, \qquad 0 \lt \lambda \le \frac{1 + \sqrt{5}}{2}
```

时，对任意初始点 $`w_1 \in \mathcal{H}`$ 及**任意整数迭代轮数 $`N \ge 1`$**，恒有精确非遍历（末次输出）函数值界

```math
F(y_N) - F(s) \le \frac{\|w_1 - s - \gamma\nabla f(s)\|^2}{4\gamma\big[1 + (N - 1)\lambda\big]}.
```

- **全局逐点紧性**：在参数域内每一组 $`(\gamma, L, \lambda, N)`$ 上，一维实例 $`f \equiv 0,\; g(z) = \frac{R}{2\gamma[1 + (N-1)\lambda]}|z|,\; w_1 = R,\; s = 0`$ 严格取等。
- **双上界不可再放宽**：若 $`\gamma L > 2\sqrt{2}-1`$，二维“单轴二次 + 斜子空间指示函数”在 $`N = 1`$ 即违界；若 $`\lambda > \frac{1+\sqrt{5}}{2}`$，即使 $`f \equiv 0`$，一维折线反射在 $`N = 2`$ 即突破该界。
- **一般维松弛邻近点算法（RPPA）推论**：令 $`f \equiv 0`$（对任意 $`L > 0`$ 皆 $`L`$-光滑，从而消去步长上界），立即得到任意实 Hilbert 空间中常松弛邻近点法在整个 $`0 \lt \lambda \le \frac{1+\sqrt{5}}{2}`$ 及全体 $`N \ge 1`$ 上的精确末次目标值界，将 Wang–Ma–Yang–Zhou（2024，`arXiv:2410.08890`）的一般维 $`\lambda \le \sqrt{2}`$ 结果完整推进至黄金分割终点。

---

## v3 证明结构

| 适用范围 | 证明机制 | 矩阵证书 |
|---|---|---:|
| $`N=1`$，任意正松弛 | 显式恒等式；二维反例锁定 $`2\sqrt2-1`$ | 0 |
| $`N=2`$，$`(0,\varphi]`$ | 显式平方项与一维反例共享因子 $`1+\lambda-\lambda^2`$ | 0 |
| $`(0,1/3]`$ | 单立方体上六个前缀符号检验、四个星形起步多项式、解析偏移尾段 | 0 |
| $`[1/3,1]`$ | $`N=3,\ldots,7`$ 直接核验，第八步起用重分配势 $`W_k`$ | 8 |
| $`[1,\varphi]`$ | $`N=3,\ldots,6`$ 直接核验，第七步起用 $`x_{k+1}`$ 锚定势 $`V_k`$ | 7 |

以上五项均已在 Lean 4 中完成形式化验证；两套势函数各自只需起步、下降与末端三条不等式，全程不含任何有限桥接证书。附录 A 另基于三对角矩阵求逆与标量凹性给出了纯 RPPA 的无证书直接证明，并得到仅限 $`N\ge3`$ 时的统一临界松弛界 $`13/8\le\Lambda_{\ge3}\le(3+\sqrt{17})/4`$（详见[附录推导](proof/04_rppa_adjacent.md)）。

## 复算

在仓库根目录运行以下三条纯 Python 标准库命令即可独立复核：

```bash
python -B tiny_kernel.py
python -B verify_all.py
python -B -m verifier.rppa_adjacent
```

独立微内核共 429 行，重放两份 JSON 证书包（合计 127,625 字节，约 128 KB）中的 15 份矩阵证书与 64 个 PSD 矩阵。参考环境下，微内核约耗时 7–9 秒，主核验器约耗时 9 秒并同步生成[审计摘要](audit_summary.json)；第三条命令独立复核附录 A 的全部代数恒等式。

```bash
cd lean
lake exe cache get
python tools/build_shards.py
lake --wfail build DrsConjecture
lake env lean -DwarningAsError=true DrsConjecture/CheckAxioms.lean
```

形式化库基于 Lean/Mathlib v4.28.0，从主入口可达 75 个模块；计入独立公理审计后共 76 个 Lean 源文件、1,004,292 字节（1.00 MB）。全库仅保留 17 处 `native_decide`（15 份矩阵证书与 2 张前缀多项式），较旧版（991 文件 / 20.04 MB / 1,291 处）源码体积缩减约 95%，原生核验调用减少 98.7%。在已缓存 Mathlib 的环境中，三区间主证明库的冷构建耗时约 14.5 分钟（峰值内存 4.48 GiB），随后新增变分桥接与反例模块的增量构建仅耗时约 37 秒。

标准 Mathlib 凸性、Lipschitz 梯度与变分近端假设通过桥接定理接入主定理。全部桥接引理、逐点取等构造及两个临界反例均仅依赖三条标准公理，组装后的主定理另继承证书与前缀多项式核验的反射公理（[MathlibBridge.lean](lean/DrsConjecture/MathlibBridge.lean) · [Sharpness.lean](lean/DrsConjecture/Sharpness.lean) · [Lean 审计清单](lean/PROGRESS.md)）。

## 仓库目录

```text
paper/          drs_conjecture_5_1.tex, drs_conjecture_5_1.pdf
proof/          01–05, 07, 09–12
certificates/   01_underrelaxed_1_3_to_1.json, 02_overrelaxed_1_to_phi.json
verifier/       精确核验器与附录 A 核验
lean/           DrsConjecture.lean, DrsConjecture/, tools/
tiny_kernel.py
verify_all.py
audit_summary.json
```

## 方法论、AI 协作透明声明与引用

- **零数值容差与零求解器信任**：数值 SDP 仅用于前期启发式搜索候选势函数模板与稀疏乘子结构；最终仓库不依赖任何数值求解器或浮点容差，每一步数学证明均在 $`\mathbb{Q}`$（及两处无理端点处的 $`\mathbb{Q}(\sqrt{2}), \mathbb{Q}(\sqrt{5})`$）上由确定性纯标准库精确算术与 Lean 4 核验。
- **署名责任与 AI 协作透明声明**：遵循数学界新兴规范（包括《莱顿人工智能与数学宣言》），**人类作者承担唯一署名与全部学术责任**。本项目在证明探索、Lyapunov 模板迭代、有理化脚本、文档起草与 Lean 4 形式化工程中借助了生成式 AI 工具作为研究与编程助手；但**证明的任何一步均不依赖对 AI 推理的信任**——任何人均可独立运行 `tiny_kernel.py`、`verify_all.py` 与 `lake build DrsConjecture` 从零复核全部结果。
- **同期独立工作说明**：YiFan Wang 于 `2026-11-28 17:10 UTC` 在 Zenodo 独立归档了 Conjecture 5.1 的计算机辅助证明（[`10.5281/zenodo.24632906`](https://doi.org/10.5281/zenodo.24632906)，[GitHub](https://github.com/XiaTiaoQAQ/drs-last-shadow-bounds)），较本仓库 `v1.0.0` 归档（`2026-11-29 17:41 UTC`）早约一天。两项工作独立完成、方法与侧重点互补：Wang (2026) 在有限维下通过解析与 46 份有理张量 Bernstein 证书证明了 Conjecture 5.1，并给出 Conjecture 5.6/5.7 的反例及对应 Lean 4 验证；本仓库则在任意实内积空间上给出上述三块证明及其 Lean 形式化。详见 [`proof/03_literature_and_scope.md`](./proof/03_literature_and_scope.md)。
- **引用与永久归档**：标准引用元数据见 [`CITATION.cff`](./CITATION.cff)，Zenodo 永久归档 DOI 如下：
  - 概念 DOI（永久指向最新版本）：[`10.5281/zenodo.24658664`](https://doi.org/10.5281/zenodo.24658664)
  - `v3.0.0`（三区间证明、15 份证书、75 模块 Lean 4 形式化，`2026-12-03 05:02 UTC`）：[`10.5281/zenodo.24769752`](https://doi.org/10.5281/zenodo.24769752)
  - `v2.0.0`（完整 Lean 4 + Mathlib 全域形式化版，`2026-11-30 00:17 UTC`）：[`10.5281/zenodo.24666339`](https://doi.org/10.5281/zenodo.24666339)
  - `v1.0.0`（首发精确有理证明 + Lean 核心版，`2026-11-29 17:41 UTC`）：[`10.5281/zenodo.24658665`](https://doi.org/10.5281/zenodo.24658665)

以下条目通过概念 DOI 引用 v3.0.0 版本：

```bibtex
@software{chen2026drs,
  author       = {Chen, Keyu},
  title        = {{Exact Non-Ergodic Convergence Rate of Relaxed Douglas--Rachford Splitting: A Computer-Assisted Proof of Abbaszadehpeivasti--Zamani Conjecture 5.1}},
  year         = {2026},
  month        = dec,
  version      = {v3.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24658664},
  url          = {https://doi.org/10.5281/zenodo.24658664}
}
```

- **审稿状态**：本成果为可一键独立复核的计算机辅助证明，正式外部同行评审以学术界后续独立审阅为准。
- **联系方式**：如有数学讨论、复核反馈或学术交流，欢迎提交 [GitHub Issue](https://github.com/ky-chen23/drs-conjecture-5-1/issues) 或通过个人主页 [`@ky-chen23`](https://github.com/ky-chen23) 联系作者。
