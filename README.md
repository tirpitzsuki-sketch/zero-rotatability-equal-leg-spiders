# Zero-Rotatability of Equal-Leg Spiders

**等长蜘蛛树的 0-可旋转性** · 久远寺有珠（笔名 / pen name）

[English paper](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf) · [alphaXiv AI Track preprint](https://www.alphaxiv.org/abs/2611.zero-rotatability-equal-leg-spiders)

Join one endpoint from each of $k$ paths of length $\ell$ at a common center. For all positive integers $k,\ell$ and every prescribed vertex, there is a bijection from the vertices to the integers from 0 through $k\ell$ that assigns 0 to that vertex. The absolute edge differences are exactly the integers from 1 through $k\ell$, each occurring once.

把 $k$ 条长度均为 $\ell$ 的路径的一端合并为中心。对任意正整数 $k,\ell$ 和任意指定顶点，都存在一套优美标号使该顶点取 0。不同顶点可以使用不同的标号。

## The proof in Lean / 形式化证明

| File | Contents |
| --- | --- |
| [Spider/Main.lean](Spider/Main.lean) | The main theorem, `Spider.equal_leg_prescribed_zero`. |
| [Spider/Definitions.lean](Spider/Definitions.lean) | Vertices, edges, graceful labelings and zero-rotatability. |
| [Spider/Assembly.lean](Spider/Assembly.lean) and [Spider/HoleComplete.lean](Spider/HoleComplete.lean) | Assembly of the proof for all leg counts and lengths, and the path construction it uses. |
| [Audit.lean](Audit.lean) | Theorem statements, axiom checks and an example applying the main theorem. |

Section 6 of the paper gives 106 radial edge positions. For each position, the accompanying data give the leg length, the edge index counted from the center, the cut and the full two-leg labeling. The Lean proof checks 1,216 small-core witnesses and 108 bridge witnesses in its own construction. [Section 6 data](paper/finite_alpha_certificates.json) · [Small-core certificates](Spider/CertificateData.lean) · [Bridge certificates](Spider/BridgeCertificates.lean)

## Check the proof / 本地核验

Use Python 3 and the Lean 4.24.0 toolchain pinned in [lean-toolchain](lean-toolchain). From the root of the repository run

```sh
python -X utf8 build.py --jobs 2
```

这条命令先分批编译证书模块，再构建整个 `Spider` 库，最后运行 `Audit.lean`。构建完成后，可以单独查看定理声明与公理依赖。

```sh
lake env lean Audit.lean
```

For the main theorem the audit reports `propext`, `Classical.choice` and `Quot.sound`.

## Author and AI contributions / 署名与贡献

久远寺有珠（笔名）负责选题。文献检索、证明构造与分析、证书与程序生成、Lean 形式化和论文写作由 AI 完成。原始研究使用 ChatGPT，OpenAI Codex 整理了中英文论文并复核了证明材料。

The author, writing under the pen name 久远寺有珠, selected the problem. AI performed the literature review, developed and analyzed the constructions, generated the certificates and code, formalized the proof, and wrote the paper. The original research used ChatGPT. OpenAI Codex prepared the English and Chinese editions and checked the proof materials.
