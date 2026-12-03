# Lean 4 formalization of Conjecture 5.1

For paper horizon N ≥ 1, the Lean shadow is O.y (N−1). The objective gap is bounded by ‖O.w 0 − O.wStar‖² / (4γ(1+(N−1)λ)) in an arbitrary real inner product space. The public bounds are `conjecture_5_1` and `rppa_golden_ratio_bound`. [Main theorems](DrsConjecture/MainTheorem.lean)

The orbit model uses `ConvexSmooth` for smooth interpolation and `IsSubgradOn` for a subgradient on the effective domain. The theorem `conjecture_5_1_of_mathlib` takes a complete real inner product space, a real-valued representative of g on its effective domain, `ConvexOn`, `HasGradientAt`, `LipschitzWith` and variational proximal minimizers (`IsMinOn`). The equality construction and both threshold violations are actual orbits. [Definitions](DrsConjecture/Basic.lean) · [Variational interface](DrsConjecture/MathlibBridge.lean) · [Sharpness](DrsConjecture/Sharpness.lean)

| Range | Lean entry | Argument |
|---|---|---|
| N=1 | [OneStep](DrsConjecture/OneStep.lean) | Sharp stepsize identity |
| N=2 | [TwoStep](DrsConjecture/TwoStep.lean) | Global decomposition and golden factor |
| (0,1/3] | [SmallRelaxation](DrsConjecture/SmallRelaxation.lean) | [Prefix rows](DrsConjecture/SmallPrefixRows.lean), [star startup](DrsConjecture/SmallStarAnalytic.lean) and [shifted tail](DrsConjecture/TailDeterminant.lean) |
| [1/3,1] | [Under-relaxation](DrsConjecture/Certs/Interval_1_3_to_1.lean) | Five fixed horizons and three potential certificates |
| [1,φ] | [Over-relaxation](DrsConjecture/Certs/Interval_1_to_phi.lean) | Four fixed horizons and three potential certificates |

## Build and audit

From the repository root, with elan installed, use the pinned Lean/Mathlib v4.28.0.

```bash
cd lean
lake exe cache get
python tools/build_shards.py
lake --wfail build DrsConjecture
lake env lean -DwarningAsError=true DrsConjecture/CheckAxioms.lean
```

The entry reaches 75 modules. Together with `CheckAxioms` this is 76 sources, 1,004,292 bytes. The 17 native checks consist of 15 matrix replays and two prefix polynomials. With Mathlib cached, a cold build of the three-interval proof library took 866.233 s and peaked at 4.479 GiB of process-tree RSS. Adding the variational bridge and counterexamples took 36.962 s in an incremental build. [Complete module inventory, timings and axiom boundary](PROGRESS.md)
