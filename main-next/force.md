# 从逐级概括证明到图上的局部条件

本节给出[逐级稿 §19–23](../paper/proof.zh-CN.md)的一种替代证明。以下逻辑推导已用 Lean 核验，入口为 [Refutation.upper](../lean/Capacity/Bound.lean)。它把断言 B 化为图上的条件。仅有该归约还不能宣布 B 成立。

## 1　究竟要构造什么

固定 $m\ge0$，设 $P$ 是一个本原递归域上的本原递归良序，$\beta=R(030[m+2])$。若 $\beta\le\operatorname{ot}(P)$，要用图给出 [Realization](../lean/Capacity/Bound.lean) 的一个实例。其逻辑结论是
$$
 T_{m+1}\not\vdash\mathrm{WO}(P).
$$
输入程序与证明中使用的域程序、关系程序逐一相同。$T_{m+1}$ 用三类自由参数和族量词块计数。对 $P$ 及 $\beta$ 任意取值，逻辑定理也适用。

一个具体位置 $u$ 有长度 $b(u)$。从 $u$ 到 $v$ 的一次传递要指定数、实数名、族名如何读取。传递可复合，数不动。允许新实数和新族出现，允许不同的传递把同一参数读到不同的地方。实数成员、原始族成员和其他正资料沿传递保存。另有一项外部高度 $\alpha(u)$，传递不增加高度。任给输出长度要求 $s$，只要出发长度足够，就能传递到长度至少 $s$ 且高度严格下降的位置。任意长度都有高度小于 $\beta$ 的起始位置。

## 2　去掉对整棵反驳树的预估

[Sequence](../lean/Capacity/Sequence.lean) 以位置列 $x=(u_i)$ 为条件，要求 $b(u_i)\ge i$。从 $x$ 到 $y=(v_j)$ 的箭头指定函数 $k(j)\ge j$，并逐项指定 $u_{k(j)}\to v_j$。箭头不必可逆，也不要求两个后继有共同延长。条件上的数、实数、族分别由各坐标上的名字列给出。

正资料 $P$ 在所有坐标上均存在，记为 $\operatorname{At}_x(P)$。在任一延长后都能再次延长到 $\operatorname{At}(P)$，记为 $\operatorname{Hit}_x(P)$。在任何延长都不可能 $\operatorname{Hit}(P)$，记为 $\operatorname{Miss}_x(P)$。以下量词都对带指定映射的延长取值。

**统一界引理。** 对随传递保存的 $P$，
$$
\operatorname{Miss}_x(P)\iff
\exists s\ \forall i\ge s\ \forall(f:u_i\to v)\
  (b(v)\ge s\ \Rightarrow\ \neg P(f_*a_i)).
$$
若右式不成立，对每个 $j$ 选反例 $i\ge j$ 和 $v$，这些选择合成一个箭头，其目标逐项持有正资料。反向只需把一个反例列读到第 $s$ 项。见 [Hit.miss_iff 所在文件](../lean/Capacity/Hit.lean)。

**一次建立和一次打开。** 固定有权使用的声明 $V$、正资料 $P$、挑战 $Q$。在有权时若同一位置不可能同时有 $P,Q$，且
$$
\forall s\ \exists d\ \forall u\quad
 V(u)\land b(u)\ge d\land
 \big[\forall v\gets u\ (b(v)\ge s\Rightarrow\neg Q(v))\big]
 \ \Longrightarrow\ \exists v\gets u\ (b(v)\ge s\land P(v)),
$$
则在各延长有声明权的条件上
$\operatorname{Hit}(P)\iff\operatorname{Miss}(Q)$。
向右由依次显露两条正资料可同时持有。向左对目标第 $j$ 项使用统一界与 $j$ 之最大值作 $s$，挑更晚的源项满足 $d$ 即可。见 [Duel.decide](../lean/Capacity/Duel.lean)。这一步只要求能保存一次有限备用区。没有从“将来有反例”推断“现在已有反例”。

## 3　从公式回到程序

用双重否定封闭的语义解释原演算。合取逐项解释，否定要求每个未来位置都没有原公式，存在量词要求在每个未来位置再延长即可拿到见证。原子是正资料的 $\operatorname{Hit}$。等号使用未来均成立的外延等价。对命题重言式，依次延长到决定全部有限个原子，再使用原演算的真值表测试。量词、替换、任意有限推理全部逐条核验，见 [Sound](../lean/Refutation/Sound.lean)。三类变量在带标记的一阶部分，额外的集合变量可都读为空集。按原稿 (53)，原始族关系先对实数等价饱和，见 [Saturation](../lean/Refutation/Saturation.lean)。

所有纯数值公式都恰好在普通自然数上最终成立。否定用坏坐标的任意晚子列，全称量词失败时逐项挑一个反例。见 [Numerical](../lean/Capacity/Numerical.lean)。对数集归纳，先把零点成员读成各项正资料。由后继闭性和统一界可取固定 $s$，使每个足够晚、长度至少 $s$ 的后继位置中，只要持有 $X(i)$，就能再传到一个持有 $X(i+1)$ 的位置。后一个位置已经可以耗光长度。

为到达任意实际 $n$，在足够长的位置一次造出反向编号的 $n+1$ 个组。它们均能接收原环境，每组有 $s$ 长度。每从第 $i$ 组某个后继取得 $X(i+1)$，须能把这一项带到第 $i+1$ 组一个仍有 $s$ 长度的后继。按 $i$ 作普通归纳即可。此条件允许相邻组之间没有普通箭头，见 [Batch 和 through](../lean/Capacity/Induction.lean)。在三阶演算的普通模型中，零点与后继归纳对每个数集都成立，加上低型概括和数值真理，就推出原来要求的强归纳。为此对 $Y$ 改用数集 $\{n:\forall j<n\ Y(j)\}$。高层的实数概括以及低型的数集概括共同推出两种输出的全部要求，见 [Reduction](../lean/Refutation/Reduction.lean) 和 [Comprehension](../lean/Refutation/Comprehension.lean)。

将族前束化为 $D_{j+1}=\forall\vec F\neg D_j$，底为低型矩阵。存在族量词开头时补一个空全称块，空前束可用一块。计数见 [Block](../lean/Refutation/Block.lean)。矩阵编成与非和禁止存在的门。先为全部固定族参数准备足够多的位置。门接受任意数和实数实参，故改换这些实参无须重建固定参数。由一次建立和打开的引理对门归纳，就得到[低型真值引理](../lean/Capacity/LowerTruth.lean)。最内层的一次挑战同时带该组族参数、已准备的门表和根门的正证据。外面每层只传该组族参数和少一层的正命令，详见 [Command](../lean/Capacity/Command.lean)。主声明把成员证据和当前定义体的挑战配对，同一引理给出双向概括，见 [Declaration](../lean/Capacity/Declaration.lean)。

## 4　良序反例

把普通实数名 $E$ 的正资料定义为 $n\in\operatorname{dom}(P)$ 且 $\operatorname{otp}(P\upharpoonright n)>\alpha(u)$。位置高度不增，故正资料保持。起点高度小于 $\beta\le\operatorname{ot}(P)$，取序位恰为当前高度的元素，严格下降一次后它已是 $E$ 的成员。给定一个 $E$ 成员，同样操作给出更小的成员。见 [OrdinalBound](../lean/Capacity/OrdinalBound.lean) 和 [Opponent](../lean/Capacity/Opponent.lean)。

若原系统证明该程序良序，普通模型的最小元判据和已核验的完备性给出一条推导。它断言每个只含域内元素且每项都有更小成员的数集必空。前面的可靠性把这条推导传到条件语义上，与 $E$ 矛盾，见 [Obstruction](../lean/Refutation/Obstruction.lean)。这也说明 $\operatorname{Hit}$ 并不在理论中假定各程序有集合大小的真实序位表。

