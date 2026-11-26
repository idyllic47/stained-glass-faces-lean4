# Maximum Number of Sides of Faces in Two-Row Stained Glass Windows

**idyllic47 · November 27, 2026** · [Repository](https://github.com/idyllic47/stained-glass-faces-lean4) · [Paper (PDF)](paper/stained_glass_faces.pdf) · [LaTeX source](paper/stained_glass_faces.tex)

Join every pair of boundary lattice points of the rectangle by a segment. A side is a maximal straight segment on the boundary of a face. For one row, a midpoint construction on pairs of intercepts gives a direct geometric proof that every face has at most four sides, answering Blomberg, Shannon and Sloane's Open Problem 3.2. For two rows, every face has at most eight sides, and every face has at most six for widths **n ≥ 19**. This proves their Conjecture 6.2.

The octagon containing (9/2, 2/5) at width 9 attains eight. The heptagon containing (87/10, 2/5) at width 18 shows that 19 is the earliest uniform threshold. At width 19 the lower half has 35 hexagons. Figure 3 of the paper labels each side of both witnesses and gives the exact vertex cycles in the adjoining text. [Original problem, §§3 and 6](https://math.colgate.edu/~integers/graham5/graham5.pdf)

### Proof and computation

The [main proof](StainedGlassFaces/Main.lean) works with integer representatives of rational points. Section 2 of the paper identifies realizable strict sign vectors with open Euclidean faces and explains the positive-length side test. The [finite checker and data](StainedGlassFaces/FiniteCertificates.lean) cover widths 19 through 361 by interval certificates. The [Python programs](scripts/) regenerate these data and independently enumerate faces and fan corners.

| Result | Lean declaration |
|---|---|
| One-row bound | `StainedGlassFaces.oneRowSegmentBound` |
| Chord classification | `StainedGlassFaces.boundaryChord_iff` |
| Universal eight-side bound | `StainedGlassFaces.boundarySegmentBound` |
| Horizontal side implies at most six sides | `StainedGlassFaces.horizontalBoundarySix` |
| Reduction to consecutive rays | `StainedGlassFaces.exceedsSix_has_fanCorner` |
| Large-width reduction | `StainedGlassFaces.largeEndpointTwo` |
| Five residue families and their side bound | `StainedGlassFaces.twoColumnResidues`, `StainedGlassFaces.FanCorner.twoColumnSix` |
| Finite endpoint exclusion | `StainedGlassFaces.Finite.noEndpoint` |
| Six-side bound from nineteen | `StainedGlassFaces.twoRowSixFromNineteen` |
| Octagon and heptagon lower bounds | `StainedGlassFaces.eightAtNine`, `StainedGlassFaces.sevenAtEighteen`, `StainedGlassFaces.physicalSharpExamples` |
| Both bounds and both sharpness statements | `StainedGlassFaces.conjecture6_2` |

### Reproduce

Run in the repository root, using Lean 4.36.0, Python 3.9 or later, and TeX Live with TikZ. On Windows with the pinned toolchain installed, prepend its binary directory before the elan directory in PowerShell.

```powershell
$env:PATH="$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin;$env:USERPROFILE\.elan\bin;$env:PATH"
lake build
lake env lean StainedGlassFaces/FiniteCertificates.lean
lake env lean StainedGlassFaces/Main.lean
lake env leanchecker --fresh StainedGlassFaces.Main
```

Each direct Lean invocation also runs the embedded `#print axioms` audit. The output uses only `propext`, `Classical.choice` and `Quot.sound`. The following scan exits with an error on any forbidden whole token in the project sources.

```powershell
$leanFiles = Get-Item StainedGlassFaces.lean, StainedGlassFaces/*.lean
$hits = Select-String -Path $leanFiles.FullName -Pattern '\b(sorry|admit|axiom|unsafe|native_decide)\b' -CaseSensitive
if ($hits) { throw ($hits -join [Environment]::NewLine) }
```

```powershell
python -B scripts/finite_pinches.py
python -B scripts/two_column_certificates.py
python -B scripts/parametric_corners.py --cross-check 362 363 500
python -B scripts/enumerate_faces.py --through 18
python -B scripts/fan_corners.py 9 18
```

The expected totals are 23,274 two-chord and 65 zero-column obstructions, 43 affine pinches, and 4,881 parameter intervals including 4,686 infinite tails. The enumeration prints lower-half counts. Its default width-107 sample covers four narrow bands. To reproduce all full-width rows of the paper, run `python -B scripts/enumerate_faces.py --through 35 --width 107 --sample 0`.

```powershell
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/stained_glass_faces.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/stained_glass_faces.tex
```

With GNU Make, `make -B -C paper` also runs both passes.

**Acknowledgments.** The author acknowledges Lean 4 and AI-assisted mathematical derivation and formalization. All geometric reductions in the integer model, infinite residue families, sharpness witnesses and finite width certificates for 19 ≤ n ≤ 361 are formally verified with Lean 4.36.0, the standard library `Std` only, and zero custom axioms. The Lean 4 kernel independently checks every formal theorem and finite certificate.

## 中文说明

在矩形边界上标出全部整点，每两点之间画一条线段。每个面的边数按其边界上的极大直线段计数。一行时，取两条端点对称的弦即可证明每个面至多四边，回答了 Open Problem 3.2。两行时，每个面至多八边；宽度达到 19 后，每个面至多六边，由此证明 Conjecture 6.2。

宽度 9 时，点 (9/2, 2/5) 所在的八边形取到八边上界。宽度 18 时，点 (87/10, 2/5) 所在的七边形说明阈值 19 最优。宽度 19 的下半部有 35 个六边形，取到了六边上界。[英文论文](paper/stained_glass_faces.pdf) · [论文源码](paper/stained_glass_faces.tex)

上表给出定理和 Lean 声明的逐项对应，论文第 7 节列出各步引理。主证明用整数坐标表达面的各条弦位于代表点的哪一侧。论文第 2 节说明这组符号为何能确定实平面中的面，以及怎样判定某条弦在面边界上占有正长度。[主证明](StainedGlassFaces/Main.lean) · [有限宽度证书](StainedGlassFaces/FiniteCertificates.lean)

在仓库根目录按上方命令依次构建项目、逐文件检查证明、重放内核验证并运行 Python 复算。有限证书脚本重新生成证书块并与 Lean 源文件比较。参数脚本另行检查覆盖无穷多个宽度的等差数列。多边形枚举脚本按有理交点高度扫描，逐面计数。[复算脚本](scripts/)

**致谢。** 感谢 Lean 4 开发者。数学推导与形式化工作使用了 AI 辅助。整数模型中的全部几何归约、覆盖无穷宽度的剩余类、锐性见证及宽度 19 至 361 的有限证书，均已在 Lean 4.36.0 中形式化验证，仅依赖标准库 `Std`，自定义公理为零。每个形式化定理与有限证书均由 Lean 4 内核独立检查。
