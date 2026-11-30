# P03 proof dependency review / P03 证明依赖复核

The graph follows the manuscript from Definition 2.3 through Theorems 1.1 and 1.2, Corollary 1.3 and the extension immediately after the corollary. Xiong Wang confirmed the five comparisons at proof revision `5db582153375fcf4415042cef704b2625ecca6f0`. The TeX SHA-256 is `2486ef8174f6a8e67752d9b541c6712746b3493fad6c2952b298e011e6f9cf64`. The manifest connects this sign-off to the exact Lean interfaces by comparing the elaborated declarations.

本图覆盖定义 2.3、定理 1.1 和 1.2、推论 1.3 及其后未编号的延拓。八个根保留了同一给定噪声、逐点平方可积相等、弱初速度和共享变分常数的量词。延拓分别记录解的存在性、唯一解的存在性、联合矩极限和两个固定参数极限。区分前两项可以明确表达阈值及以下不存在任何候选解。每对固定参数极限共用一个变分常数。作者已确认的版本及五项内容见[签认记录](../PHASED_FORMALIZATION_PLAN.md#p03-signoff)。

| Artifact / 文件 | How to read it / 用途 |
|---|---|
| [Frozen anchors / 根声明清单](FROZEN_ANCHORS.json) | Each entry identifies a single-declaration file and its Lean export and ABI hash. 每个条目给出独立声明文件、导出名和接口哈希。 |
| [Source graph / 正式依赖图](DEPGRAPH.md) | Start at a root and follow each `EDGE` to the lines where the consumer uses its prerequisite. 从根沿边查看消费该前置结论的论文行号和理由。 |
| [Coverage inventory / 源文覆盖清单](DEPGRAPH_COVERAGE.md) | Each unit maps to one or more nodes or carries a reason for exclusion. 每项都有节点映射或排除理由。 |
| [Working graph comparison / 旧工作图对照](WORKING_GRAPH_CROSSWALK.tsv) | Disposition of every prerequisite in the original engineering table. 逐边说明原工作表在论文中的依据或适用范围。 |
| [Review record / 独立复核记录](REVIEW.md) | Slice and global findings, corrections and remaining source questions. 分段和全图审阅、修订及原文尚待展开之处。 |

`SOURCE_GAP` identifies a bridge the manuscript uses without giving all the intermediate arguments. For the extension to \(1/2\le H<1\), Balan, Chen and Chen's Theorem 1.6 supplies the white-noise and Riesz results in its own solution convention. The transfer of solution definitions and the change of variational normalization can be inspected separately. [Manuscript](../../WXZ26_HAM_main.tex#L793-L798) · [BCC22, Theorem 1.6 and Definition 2.1](https://arxiv.org/pdf/2007.10203#page=5)

`SOURCE_GAP` 标明原文使用了某一步，而相应论证只在文中简述或省略。读者可查看该节点的使用位置、缺少的具体步骤以及签认版本中的 Lean 声明。图内的 Lean 状态字段采用 Armstrong 源码图规范规定的初始值。项目实际的证明状态见[双语验收表](../WXZ_Source_Point_Classification_and_Acceptance_Status.md)。

The eight files under `anchors/` reproduce the signed exports in isolated Lean environments. The solution structure is sealed. The seven theorem files use the exact `by sorry` draft bodies specified by the graph protocol. The verifier compares their elaborated interfaces with the original exports and audits the signed proof providers separately. The production package imports none of the draft declarations.

八个独立文件仅用于固定接口。七个定理锚点中的占位证明按 Armstrong 规范隔离，正式证明仍取自签认提交。接口验证同时检查解结构的构造子、投影和相关定义。

## Reproduce the validation / 复验

Run from a Git checkout containing proof commit `5db5821` and its unchanged production sources, with Python 3 and the pinned Lean 4.35.0 toolchain on PATH. 接口验证从 Git 读取签认提交的声明。请在保留该提交及对应证明源码的仓库根目录运行，使用 Python 3 和项目固定版本的 Lean、Lake。

```sh
python3 lean/p03/anchors/verify.py
python3 lean/p03/tools/check_inventory.py .
python3 lean/p03/tools/proof_depgraph.py \
  --db lean/p03/DEPGRAPH.md --manifest lean/p03/DEPGRAPH_COVERAGE.md \
  --source-root . --require-reviewed --require-complete-coverage \
  --require-initial-lean-status --require-all-reachable --check
```

The dashboard at the end of the database is generated with `--write-dashboard` in place of `--check`. The strict check verifies the manifest hash and bindings, independence fields, coverage, edge locators, reachability from the roots and consistency of the dashboard. The signed TeX inventory has a separate reproducibility check. 审阅者的数学判断与结构检查分别记录，二者缺一不可。

`tools/proof_depgraph.py` is an unmodified copy from Scott N. Armstrong's *LeanAutoformalizationSkills*, revision `1837b95b3d5a9fd8d311367603902ad7fe261adf`, distributed under CC BY 4.0. File SHA-256 `9919757b86ada5758c3635b521f73ebf8057fa8ae09762f5cf4b63387b6e20ee`. [Upstream script](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/1837b95b3d5a9fd8d311367603902ad7fe261adf/skills/build-proof-dependency-graph/scripts/proof_depgraph.py) · [License](https://creativecommons.org/licenses/by/4.0/)
