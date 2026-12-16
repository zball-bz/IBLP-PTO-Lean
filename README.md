# iBLP、三阶算术与 Y 序列

本仓库用 Lean 4.33.1 比较良序的严格初段与理论的可证良序序型。主结果可从 [Equality.lean](lean/ZThree/Equality.lean) 和 [AllLevels.lean](lean/ZThree/AllLevels.lean) 读起。

设 $D=030$，$D[k]$ 表示原版 `IBLP.op D k`，$R(X)$ 是标准图 $X$ 以下的严格初段序型。令 $T_n=\Pi^2_n\text{-}\mathsf{CA}_0$。记 $|T|_{\mathrm{WO}}$ 为理论可证良序的序型上确界。

$$
\begin{aligned}
 |Z_3|_{\mathrm{WO}} &= R(030),\\
 |T_n|_{\mathrm{WO}} &= R(D[n+1]) \quad(n\ge 1),\\
 |T_0|_{\mathrm{WO}} &= |Z_2|_{\mathrm{WO}}=R(01).
\end{aligned}
$$

| 理论或序 | iBLP 位置 | Lean 入口 |
|---|---|---|
| $Z_3$ | $030$ | [`z3`、`z3_order`](lean/ZThree/Equality.lean#L28) |
| $\Pi^2_1,\Pi^2_2,\Pi^2_3$ 概括 | $0302,0303,0304$ | [`pi2_ca`](lean/ZThree/Equality.lean#L23) |
| $\Delta^2_{n+1}$ 双重定义概括，$n\ge1$ | 与 $T_n$ 同一位置 | [序型](lean/ZThree/DoubleEquality.lean)、[同一程序的保守性](lean/ZThree/DoubleConservative.lean) |
| $W_0$，沿一份数域良序递归 | 严格位于 $01$ 与 $022$ 之间 | [`scale`](lean/JointNext/Clocks.lean) |
| $S_0$，沿全部可数序数的通常顺序递归 | $02$ | [`strong_at_two`](lean/JointNext/Clocks.lean)、[逐程序刻画](lean/Strong/Exact.lean) |
| 整个 1-Y 生成序 | $02$ | [`two`](lean/YNext/OneYExact.lean) |
| 1-Y 词 $(1,n+2)$，$n\ge2$ | $02[n]$ | [`at_integer`、`interleave`](lean/JointNext/Integer.lean) |

在原版操作编号中，$0301$ 位于 $02$ 与 $0302$ 之间。1-Y 中的 $(1,4)$ 位于 $022$，弱 $\omega$-Y 中同样写成 $(1,4)$ 的种子位于 $02$。

## 等式的读法

[三类语言](lean/ThreeSort/Syntax.lean)区分数、实数和实数族。[概括](lean/ThreeSort/Tower.lean)允许三类参数，底座有数集归纳及外延性，未添加选择公理。族量词按全称开始的交替块计级，数与实数量词留在低型矩阵。良序句及其解释见 [Arithmetic](lean/ThreeSort/Arithmetic.lean) 和 [Henkin](lean/ThreeSort/Henkin.lean)。

主等式对本原递归呈示和较宽的递归呈示均成立。[`ca_threshold`](lean/ZThree/AllLevels.lean#L26) 还证明了对每个外部自然数 $r$，存在一份固定的本原递归程序，序型恰为 $|T_r|_{\mathrm{WO}}$，$T_k$ 能证明它良序当且仅当 $r<k$。这是对程序的存在性断言。真实序型相同的两份给定程序可以有不同的可证性。

## 证明导读

- [主等式与严格初段谱](z3-next/equality.md)说明上界与下界如何合并，另有[逐级纸面稿](paper/proof.zh-CN.md)。论文稿和形式化实现的差别见[上界修订](main-next/upper.md)。
- [下界的几何构造](main-next/lower.md)、[上界的有限反驳](main-next/force.md)和[双重定义概括](z3-next/double.md)分别给出具体模块和证明路径。
- [可数良序递归](gap-next/weak.md)和全体可数序数递归的[下界](main-next/fixed.md)、[上界](z3-next/strong.md)解释了两种时钟的差别。[严格区间](gap-next/upper.md)给出区分两者的程序。
- [1-Y 的整体序型](y-next/02.md)与[整数点](y-next/integer.md)使用不同的操作下标。[有限块](gap-next/integers.md)说明开放截断与统一有界版本的差别。

## 复验

使用 Python 3.10 或更高版本、Git、curl 和 Lean 4.33.1。第一次运行从固定提交取得外部源码，在仓库根目录执行下列命令。

~~~sh
set -eu
mkdir -p .external
git clone https://github.com/Phyrion1343/WO-PTO-Lean.git .external/pto
git -C .external/pto checkout --detach b4dc2463930f30eea58652e6055ad94e9380e1be
(cd .external/pto && lake build OrdinalPTO)
curl --fail --location --output .external/IBLP030.lean \
  https://raw.githubusercontent.com/hzyhhzy/laver-table-results/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean
python3 verify.py --pto .external/pto --iblp .external/IBLP030.lean --jobs 4 --with-upstream
~~~

只检查三阶主定理时，在最后一条命令后追加 `--module ZThree.AllLevels`。多次使用 `--module` 可合并若干目标。`python3 verify.py --audit` 只核对本地 Lean 源码与记录的模块清单、摘要。`python3 verify.py --list` 可列出本地依赖。

[核验日志](checks/fixed-clock.log)和[入口清单](checks/fixed-clock.modules)对应同一份快照。本地 1,960 个模块从空目录重编，第二轮重放计入指定的上游依赖，共 4,105 个模块、97,329 个不同声明。重放器报告 376 个 `unsafe` 或 `partial` 运行时辅助项不参与内核重放。数学库及 Lean 基础环境在重放范围之外。主定理的 `#print axioms` 只列出 `propext`、`Classical.choice`、`Quot.sound`。

## 上游与来源

- [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b4dc2463930f30eea58652e6055ad94e9380e1be) 提供程序、演算、Y 序列及 Thin、Bare Gap 的基础结果。相关改写保留来源说明与 [Apache-2.0 许可](lean/LICENSE-WO-PTO-Lean)。
- [hzyhhzy/laver-table-results](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean) 提供原版 iBLP 操作、良序及相关引理。抽取脚本保存在 [main-next](main-next) 与 [y-next](y-next)。
- [lean/dependencies](lean/dependencies) 是本研究早期阶段中本次核验实际导入的本地模块。上游版本、清单和源码摘要由[复验脚本](lean/verify2.py)检查。
