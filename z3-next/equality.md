# 三阶概括的逐级等式与完整良序谱

令 $D=I[0][3][0]$，$R(X)$ 为原版 iBLP 在标准图 $X$ 以下的严格初段序型。用 $T_r$ 表示允许三类参数、数集和族两种输出的 $\Pi^2_r\text{-}\mathsf{CA}_0$。低型矩阵允许任意数和数集量词。归纳采用数集归纳，不增加选择公理。$Z_3$ 允许任意公式的两种概括。具体公理和演算见[三阶公理](../lean/ThreeSort/Tower.lean)、[算术与良序句](../lean/ThreeSort/Arithmetic.lean)以及[语义等价](../lean/ThreeSort/Henkin.lean)。

[Equality](../lean/ZThree/Equality.lean) 中的 `GapStudy.Joint.pi2_ca` 和 `GapStudy.Joint.z3` 给出

$$
|T_{j+1}|_{\mathrm{WO}}=R(D[j+2])\quad(j\in\mathbb N),\qquad
|Z_3|_{\mathrm{WO}}=R(D).
$$

两式分别对本原递归域与比较程序、递归可判定域与域内比较程序成立。两种口径都允许数域的子集。用 `pi2_ca_order`、`z3_order` 可直接读到按原字典序比较的严初段序型。$D$ 自身不计入该初段。

| 理论或界 | 原操作位置 | Lean 入口 |
|---|---|---|
| $T_0$ | $01$，与 $Z_2$ 一致 | [one_zero](../lean/JointNext/First.lean)、[ca_all](../lean/ZThree/AllLevels.lean) |
| 零级和第一级之间 | $01<02<0301<0302$ | [between_zero_and_one](../lean/ZThree/AllLevels.lean) |
| $T_1,T_2,T_3$ | $0302,0303,0304$ | [pi2_ca](../lean/ZThree/Equality.lean) 取 $j=0,1,2$ |
| 任意正级 $T_r$ | $030[r+1]$ | [pi2_ca_order](../lean/ZThree/Equality.lean) |
| $Z_3$ | $030$ | [z3_order](../lean/ZThree/Equality.lean) |

在独立的[固定时钟递归](strong.md)中，$02$ 进一步被校准为沿所有可数序数同时作低型递归的 $S_0$。$0301$ 的这组不等式只决定它落在 $02$ 与第一级概括之间。

[双重定义概括](double.md)还给出 $|\Delta^2_{r+1}\text{-}\mathsf{CA}_0|_{\mathrm{WO}}=|T_r|_{\mathrm{WO}}$，其中 $r\ge1$。两边对每个递归呈示的同一良序句有相同的可证性。

## 如何检查下界

1. 固定外部的 $j,u$。目标子图为 $X=D[j+2][u]$。先在可数的 Henkin 模型内作算术。可数允许在外部选取满足全部已列稠密条件的泛滤子。模型中的数仍可非标准。这里只在下界中间步骤允许加上标准真算术，见 [Compiled](../lean/ZThree/Compiled.lean) 和 [Countable](../lean/IBLPHistory/Countable.lean)。
2. [Prepared](../lean/ZThree/Prepared.lean) 在同一算术上构造带第一不可数位置 $\kappa$ 的工作域。[GoodSet](../lean/ZThree/GoodSet.lean) 取由所有无死点集合的并所给出的坏态，再取补集 $G$。$G$ 的成员满足一步进展的充要条件，$G$ 的后继关系可在域内坍塌。[NoPath](../lean/ZThree/NoPath.lean) 和 [Transfer](../lean/ZThree/Transfer.lean) 由坍塌图排除原 Henkin 模型的实数所编码的无限路径。这一步尤其处理了外部实数未必全在工作域的问题。
3. [LowTurns](../lean/ZThree/LowTurns.lean) 的 `actual_reflection` 给出此 $G$ 上真正的试验方程 $\Gamma$、请求和高位置链。初两格稳定性利用待接图的值域界。接力图允许是规范初段上的映射。裁窄时必须保留每个闭合射线到达旧出口的整张复合图。细节见[反射与费用](progress.md)、[ProjectedWin](../lean/ZThree/ProjectedWin.lean)、[ClipTip](../lean/ZThree/ClipTip.lean) 和 [Authorize](../lean/ZThree/Authorize.lean)。
4. [AllParameters](../lean/ZThree/AllParameters.lean) 对整个棋盘作反射。[SameCut](../lean/ZThree/SameCut.lean)、[LongSingle](../lean/ZThree/LongSingle.lean)、[UsableSingle](../lean/ZThree/UsableSingle.lean) 给出二点行、三点长行和一般配对行的 $G$ 消去规则。它们都覆盖模型内部每个展开次数。三点长行在 $\kappa$ 先压低再提升，在高段先提升再按第 1 格反射。
5. [SeatDefense](../lean/ZThree/SeatDefense.lean) 用同一个带参数的有界断言处理两种闭合阶梯。只新增一个标记，整座阶梯的物理行都写入。挑战转到旧棋盘，取得一份答复后重建整座阶梯。A 型允许新长度改变，[SeatEntry](../lean/ZThree/SeatEntry.lean) 和 [PanelFlight/Seat](../lean/PanelFlight/Seat.lean) 用纵向反射和内部增长归纳取得整表的 $G$。B 型的 [same_length](../lean/PanelStair/Budget.lean) 由末槽守恒保证长度完全不变，因而经过任意多次挑战，所需的高位反射格数仍受同一外部整数所限。
6. 对有 $m+1$ 行的 B 型阶梯，提升旧末点至下一高位置。由 [BlueBand](../lean/ZThree/BlueBand.lean) 的论证，旧末点之前自锚点起保留原高位置，之后的点都在新位置。首点的配对像槽号为零，故不能在旧蓝段。这样每个单元的两端标签都已确定，既能读闭合阶梯，也能读只开了一部分的阶梯。第 $i$ 行枢轴需要的格号正是 $i+1$。完整阶梯只将最后一行消去，开放段最后一行也能向前接。[BluePass](../lean/ZThree/BluePass.lean) 由此只要求 $m+1\le j+1$，无需反射棋盘上出现的所有更大槽号。
7. [InitialBoard](../lean/ZThree/InitialBoard.lean) 在 $\kappa$ 处建立空盘，接二点和三点行，再提升至首个高位置。[Peak](../lean/ZThree/Peak.lean) 保持当前段锚和末点的同位性。[Construction](../lean/ZThree/Construction.lean) 的 `complete_build` 证明每条满足预算的实际构造都在 $G$。独立的 [PanelPlan/Cycle](../lean/PanelPlan/Cycle.lean) 和 [PanelRoot/Family](../lean/PanelRoot/Family.lean) 用原始操作对每个标准 $j,u$ 生成以 $X$ 为前缀的构造。[PanelRoot/Transfer](../lean/PanelRoot/Transfer.lean) 逐步搬运每个标准数码的算术断言，[GoodPrefix](../lean/ZThree/GoodPrefix.lean) 从整表取回前缀。
8. [IBLPHistory/Lower](../lean/IBLPHistory/Lower.lean) 把内部终止读为历史序的良基性。[Guard](../lean/IBLPHistory/Guard.lean) 取出用过的有限个真算术句，给可能的下降携带核验证据，得到原系统可证的本原递归程序。此处允许更换程序，且不会损失所需的严格序型下界。最终 `child_witness` 的量词次序是
   $$
   \forall j,u\ \exists Q\quad
   T_{j+1}\vdash \mathrm{WO}(Q),\qquad
   R(D[j+2][u])<\operatorname{ot}(Q)<R(D[j+2]).
   $$
   不要求某个固定片段在其内部统一证明所有子图的终止，也没有把消去真算术前后的程序说成同一个。

[上界](../main-next/upper.md) 来自针对每份证明的严格界。它与下界在 [Readout](../lean/ZThree/Readout.lean) 合并。该中间文件保留的纯数前提 `rowFamily` 已由 [Equality](../lean/ZThree/Equality.lean) 中的 `all_rows` 无条件证明。完整理论再用每份证明的有限支持以及 $R(D)=\sup_j R(D[j+2])$。

## 比上确界更强的结论

[CutCode](../lean/ZThree/CutCode.lean) 和 [CutProof](../lean/ZThree/CutProof.lean) 给每个已证本原递归呈示 $Q$ 和一个标准数 $x$ 构造严格初段。比较程序不改。域程序把原测试与“早于 $x$”的测试取合取。任意非标准算术模型中，新域仍包含于旧域。对给定已存在数集，与新域取交后用原有的极小元判据。因此原程序的可证性传给截取后的程序。标准模型中，取 $x$ 为目标序数在 $Q$ 中的对应点，就得到准确序型。

由 [CutSpectrum](../lean/ZThree/CutSpectrum.lean) 及 [Steps](../lean/ZThree/Steps.lean)，对上述任一理论和相应图 $X$，序数 $\alpha$ 是某个可证程序的序型，当且仅当在 $X$ 的标准严格初段中有唯一的图 $Y$ 满足 $R(Y)=\alpha$。两类程序的可证序型集都等于整个严初段。该命题中的程序是存在量词，对给定的任意编号不作由真实序型推断可证性的断言。

[AllLevels](../lean/ZThree/AllLevels.lean) 的 `ca_threshold` 进一步给出
$$
\forall r\ \exists P_r\quad
 \operatorname{ot}(P_r)=|T_r|_{\mathrm{WO}},\quad
 Z_3\vdash\mathrm{WO}(P_r),\qquad
 \forall k\; (T_k\vdash\mathrm{WO}(P_r)\iff r<k).
$$
每个 $r$ 对应同一个固定的本原递归程序供全部 $k$ 比较。结论不声称有从 $r$ 求该程序的统一算法。

## 复查

工具链为 Lean 4.33.1。采用[核验脚本](../lean/verify2.py)指定的两个上游版本。在本目录的上一级进入 `lean`，使用已编译的 WO-PTO-Lean 源树和固定版本的 IBLP030 源文件，即可分别核验正级入口和含零级的入口。

~~~sh
python3 -B verify2.py --module ZThree.Equality --pto "$pto" --iblp "$iblp" --jobs 4 --with-upstream
python3 -B verify2.py --module ZThree.AllLevels --pto "$pto" --iblp "$iblp" --jobs 4 --with-upstream
~~~

两个入口定理没有附加的数学假设。`#print axioms` 给出 `propext`、`Classical.choice`、`Quot.sound`。这是 Lean 元理论用到的基础公理。没有在对象理论中加入族选择。以上仅对这里明确写出的算术基底、概括规则与良序呈示作出校准。[双重定义的同程序守恒性](double.md)另有独立的证明。
