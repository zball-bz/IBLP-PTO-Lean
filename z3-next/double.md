# 双重定义概括保持同一良序程序

取外部正整数 $r$。沿用[主定理](equality.md)的三类演算和算术基底。数或实数作输入，输出分别为数集或族。允许三类参数。$\Delta^2_{r+1}$ 概括的一个实例由 $\Sigma^2_{r+1}$ 式 $p$ 与 $\Pi^2_{r+1}$ 式 $q$ 给出。若二者逐个输入等价，就有一个对应的输出对象。这里把等价条件保留在每条公理内部。

[公理的实际编码](../lean/ZThree/DoubleTheory.lean)使用两个存在开头的前束式，第二个定义补集。[DoubleFormulation](../lean/ZThree/DoubleFormulation.lean) 的 `standard_iff`、`conventional_models` 核实这与上述一存在一全称的表述等同。量词块数界允许空块。指标 `Double.theory d` 直接对应 $\Delta^2_d$，语义谓词 `DeltaCA M r` 则验证 $d=r+1$。

[DoubleConservative](../lean/ZThree/DoubleConservative.lean) 中的 `same_wo` 与 `same_primitive` 证明
$$
 \Delta^2_{r+1}\text{-}\mathsf{CA}_0\vdash\mathrm{WO}(Q)
 \quad\Longleftrightarrow\quad
 \Pi^2_r\text{-}\mathsf{CA}_0\vdash\mathrm{WO}(Q).
$$
域号和关系号保持相同，覆盖本原递归和递归两种呈示。取 $j=r-1$，[DoubleEquality](../lean/ZThree/DoubleEquality.lean) 的 `delta2_ca j` 和 `delta2_ca_spectrum j` 进一步给出
$$
 |\Delta^2_{r+1}\text{-}\mathsf{CA}_0|_{\mathrm{WO}}
 = |\Pi^2_r\text{-}\mathsf{CA}_0|_{\mathrm{WO}}
 = R(030[r+1])
$$
以及相同的整个可证序型集。不把 $r=0$ 代入这些式子。下述证明不涉及另加实数指标选择、依赖选择或全域实数良序的扩张。

## 1　把内部长链改为外部稠密链

逐级稿 §24 通过紧致性取得一串内部非标准长度的层，再二分指标区间。本证明把索引换为外部有理数。对每个 $i\in\mathbb Q$ 引入一个族域标记 $P_i$。数域和实数域根本不截取。额外要求共有四类。

1. 每个 $P_i$ 非空。
2. 若 $i\le j$ 则 $P_i\subseteq P_j$。
3. 当族参数在 $P_i$ 中，至多 $r$ 个族量词块的公式在该层与全域同真。两种首块极性都包括。
4. 若 $i<j$，把任意固定前束式的族量词全部限于 $P_i$，其参数也在该层，则所得外延在 $P_j$ 中有输出。数输入的输出在共同实数域。

这些都是普通一阶句的外部模式。标记只需在族变量上读。将三种对象放在不交的三份域中后，用原本只在数对上有指定解释的二元符号，在族的对角线上表示各个标记。数对上的任何程序解释都没有变化，见 [DoubleAssignment](../lean/ZThree/DoubleAssignment.lean) 和 [DoubleRequests](../lean/ZThree/DoubleRequests.lean)。

## 2　选择一条截断

在满足上述所有要求的可数模型中，对每一对 $\Sigma^2_{r+1}$ 公式 $p,q$、每个输入类型和每份有限参数，记 $C(i)$ 为在 $P_i$ 内每个输入至少满足 $p,q$ 中的一个。此处 $q$ 是定义补集的一侧。公式实际读取的参数槽有有限上界，所以检查清单可数，见 [DoubleParams](../lean/ZThree/DoubleParams.lean)。

从任一非空有理开区间开始，每次选取内部点 $i$ 检查一个要求。若成立，就把下端移到 $i$ 右边，同时保留原上端。若失败，以上述 $i$ 为新上端，把下端严格右移且仍留在 $i$ 左侧。通过配对枚举，使每份要求在任意指定的阶段以后都有一次检查。所得下端 $l_n$ 严格增加。一次成功的检查点位于某个以后下端之前，失败点严格大于所有下端。[DoubleCut](../lean/ZThree/DoubleCut.lean) 不要求参数还未进入时 $C$ 单调。

取 $P=\bigcup_n P_{l_n}$。对前束归纳，[DoubleLimit](../lean/ZThree/DoubleLimit.lean) 证明至多 $r$ 块的真值在该并域和全域相同。对存在开头的 $r+1$ 块公式，保留从小域向大域的传递。证明逐个保留最外存在块的见证，其余部分已在 $r$ 块内。

现在假设并域中 $p,q$ 逐输入互补。等其参数全部进入，再检查一次。若失败，取在该上端没有任何一侧见证的输入。这个输入属于共同的数域或实数域。并域的见证能向上传到此上端，产生矛盾。因此检查成功。由小域向上传递和并域中的互斥性，检查层内的 $p$ 与并域的 $p$ 逐输入同真。第四项给出所需输出，且位于某个更晚下端之内。见 [DoubleCoverage](../lean/ZThree/DoubleCoverage.lean)、[DoubleSubmodel](../lean/ZThree/DoubleSubmodel.lean)。原有的反良序见证全部保留。

## 3　有限要求怎样实现

利用可数完备性与有限证明支持，[DoubleFinite](../lean/ZThree/DoubleFinite.lean) 从一份双重定义理论中的良序证明提取有限张要求。任意满足它们的辅助结构均满足同一良序句。因而只需从给定的 $T_r$ 模型构造满足这些有限要求的结构，并把良序性传回。

令 $W$ 为 [Prepared](../lean/ZThree/Prepared.lean) 给出的工作域。取原数域，实数取 $W$ 内的 $\omega$ 的子集，族取 $W$ 内实数集的子集。这个结构的全部数值关系仍是原关系。[DoubleArithmetic](../lean/ZThree/DoubleArithmetic.lean) 证明所需算术公理。[DoubleRanks](../lean/ZThree/DoubleRanks.lean) 处理看似可能丢失的反例。若新结构判断某程序良序，其域和比较在 $W$ 中有解释，而且每个已有非空子集有极小元。在 $W$ 内取坍塌图，对原模型任意数集取其域内元素的秩像，用低型谓词的最小元定理得最小秩，回到原数集即得极小元。故只要原模型有反例，新结构也必有反例。

[部分公式的费用](../lean/ZThree/DoubleGrade.lean) 直接从低型解释归纳。由于 $W$ 有实数全体这个集合，数和实数量词都有集合界，族变量的合类型检验也是有界的。于是一个族量词块只用一个无界块。[DoubleReflect](../lean/ZThree/DoubleReflect.lean) 对存在式捕获见证，对全称式捕获反例，得到第 3 类要求。[DoubleWritten](../lean/ZThree/DoubleWritten.lean) 把所有族量词限制到一个已给的集合后，在 $W$ 中分离得到外延。[DoubleRequirements](../lean/ZThree/DoubleRequirements.lean) 在后层中捕获该输出，取得第 4 类要求。长度和参数个数均按给定标准公式计算。

[DoubleChain](../lean/ZThree/DoubleChain.lean) 将有限清单中小于给定有理标签的源标签个数用作其链下标。对任何要求严格次序的标签对，左标签本身已记录，所以下标严格增加。有限次高处反射遂能同时满足整份有限清单。这样得到双重定义理论到 $T_r$ 的同程序蕴涵。反向由空块以及取补给出。此处没有使用 iBLP 与三阶算术的序数等式来证明守恒性。

## 复查

单独检查同程序结论可指定 `--module ZThree.DoubleConservative`。将序数等式一并检查时指定 `--module ZThree.DoubleEquality --module ZThree.DoubleFormulation`。完整命令行见[主定理复查说明](equality.md)。
