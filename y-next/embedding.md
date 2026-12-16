# 1-Y 全段的可计算互译及其漏区

记 $\Phi$ 为译图，$\Psi$ 为反查。源端取 Phyrion 生成域的实际词，$s<t$ 为原词字典序。目标端取原版 $B=02$ 的严格初段，行键和嵌套字典序均沿用原定义。$R$ 和 $\rho$ 分别是这两个良序中的严格初段秩。仍令 $P_1=01$，$P_s=02[s]$（$s\ge2$）。下文的下标 $d=s-1$。

## 结论

在 [Translate](../lean/YNext/Translate.lean) 和 [Retract](../lean/YNext/Retract.lean) 中，`YNext.Book.embedding`、`translate_seed`、`galois`、`decode_encode`、`cofinal` 与 `inImage_iff` 给出

$$
\begin{aligned}
 u<v&\iff\Phi(u)<\Phi(v),\\
 \Phi(1,d+3)&=P_{d+1},\\
 \Psi(X)\le u&\iff X\le\Phi(u),\\
 \Psi(\Phi(u))&=u.
\end{aligned}
$$

$\Psi(X)$ 对每个实际的 $X<02$ 都有定义，返回使 $\Phi(u)\ge X$ 的**最小**词。故 $\Phi$ 严格共尾，$\Psi$ 单调满射。在像内的判定只需计算 $\Phi(\Psi(X))=X$。两个算法只使用列表、自然数运算、有限图、字典序和有终止证明的搜索。秩用在证明里。

这也精确保持第一轮的 $\varepsilon_0$ 段。$u<(1,2,4)$ 时使用原有单父扫描，$u=(1,2,4)$ 时译到 $01$ 的前两行。此处[反查](../lean/YCompare/Iso.lean)也是相同的逐行扫描。

**尚不能由这个嵌入推出上界。** 甚至对每个 $T\in\{P_s:s\ge1\}\cup\{02\}$，已经证明
$$
 \operatorname{otp}\{X<T:X\notin\operatorname{im}\Phi\}=R(T).
$$
见 [Complement](../lean/YNext/Complement.lean) 的 `complementary`。这个结论约束的是特定的译图，和 $R(01)=\rho(1,3)$ 相容。

## 一　同一初始化内的计算

一份 [Panel](../lean/YNext/Panels.lean) 含当前数值词、深度、最高带容量、真实物理表和[下界证明](1Y-lower.md)中的槽地址表。对每个完整列 $j$，存到该列末护点为止的物理前缀，称为第 $j$ 列的快照。输出取末个完整列的快照，空词输出空表。下一列若尚未完成，不把它的残片计入输出。

给定当前词 $v$ 的一份展示，要读 $u\le v$。若 $u=v$，直接返回。否则取最小 $n$ 使 $u\le v[n]$。无坏根时删去末列。有坏根时在其物理付款地址截取控制前缀 $C$，实际作 $n$ 块复制，得到展示 $v[n]$ 所需的列。递归读取 $u$。由 [Snapshots](../lean/YNext/Snapshots.lean) 与 [Turns](../lean/YNext/Turns.lean)，任意一步有以下性质。

* 新输出是旧输出的真后代。
* $m\le n$ 时，$v[m]$ 是 $v[n]$ 的词前缀，其全部完整快照相同。
* 除旧末列以外的旧快照原样保留。

最后两点给出严格分离。若两个读取在此首次选择了 $m<n$，右边的目标词严格大于 $v[m]$。在右支后续每一步，$v[m]$ 的快照都不能丢失。因为它始终是现有词的真前缀，涉及的列均在现有末列以前。右边的最终输出因此严格延伸了 $v[m]$ 的输出。左边的最终输出至多等于后者。详见 [Route](../lean/YNext/Route.lean) 和 [LocalOrder](../lean/YNext/LocalOrder.lean)。

**反查如何保证停机。** 设当前第 $n$ 支输出为 $D_n$。有坏根时
$$
 (\exists n\, R(X)\le R(D_n))\iff R(X)<R(C).
$$
每个 $D_n$ 是 $\operatorname{expand}(C,n)$ 的前缀。完整列数严格随 $n$ 增加，故 $D_n$ 的行数无界。任取 $m$，让 $n\ge m$ 大到 $D_n$ 至少有 $\operatorname{expand}(C,m)$ 那么多行。两者都是同一大展开的前缀，故后者是 $D_n$ 的前缀。由基本列共尾性即得等价。无坏根时只比较唯一的删尾结果。

由此可以先作一次有限比较。如果没有分支可覆盖输入图，直接返回当前词。否则搜索最小覆盖分支并递归。较早分支的输出本身可以在晚支内读到，因为保留的全列前缀，在读取同一个词时所有快照必相同。因此递归答案也已越过较早的分界。详见 [Horizon](../lean/YNext/Horizon.lean)、[Detect](../lean/YNext/Detect.lean) 和 [Ceiling](../lean/YNext/Ceiling.lean)。

## 二　把各幂和各层拼起来

令 $t_{d,h}=(1,d+3)[h]$。启动图取 $A_{d,h}=P_{d+1}[d+2h+6]$。起点轨道右侧前两个地址恰在 $P_{d+1}[d+2h+4]$、$P_{d+1}[d+2h+5]$ 之后一行。每轮对低带的扩宽保持这两个地址。所有非空读词都保留第一列快照，故它们的输出都严格延伸了后一张表。参见 [Web](../lean/YNext/Web.lean)、[GrowWeb](../lean/YNext/GrowWeb.lean)、[SeedPanel](../lean/YNext/SeedPanel.lean) 和 [SecondMark](../lean/YNext/SecondMark.lean)。这里 $d=0$ 的两条起始轨道也已直接给出，无需另加假设。

超过 $\varepsilon_0$ 后，译图先选最小 $d$ 使 $u\le(1,d+3)$。若取到等号便输出 $P_{d+1}$。否则取最小 $h$ 使 $u\le t_{d,h}$，按第一节读取。幂间由上面的物理前缀隔开。层间由 $P_d$ 是 $P_{d+1}$ 去末行的前缀隔开。

反向也选择能覆盖输入图的最小端点。这里有一步必要的修正。设选到了第 $n>0$ 段，在整张局部表反查所得 $v$ 可能落在第 $n-1$ 段。此时必须取上一段末词与 $v$ 的关系来决定是否修正，将答案下界设为上一段末词的**后继**。在 [NextWord](../lean/YNext/NextWord.lean) 中证明了任意生成词尾添一个 $1$ 仍是生成词且秩恰加一。证明先在生成良序中取该词的直接后继。后继若有坏根，则展开支严格递增且共尾，矛盾。因此它无坏根，末项必为 $1$，删尾必为原词。拼接逻辑见 [Lane](../lean/YNext/Lane.lean)、[ReadLane](../lean/YNext/ReadLane.lean)、[Crown](../lean/YNext/Crown.lean)、[PowerPage](../lean/YNext/PowerPage.lean) 和 [AllPages](../lean/YNext/AllPages.lean)。

## 三　漏掉的图有多大

取 $h\ge 2$ 当 $d=0$，$h\ge1$ 当 $d>0$。记 $t=t_{d,h}$，$a=d+2h+6$，$T=P_{d+1}$。由 [PowerImages](../lean/YNext/PowerImages.lean) 与 [Skipped](../lean/YNext/Skipped.lean)，有
$$
   \Phi(t)<T[a]<T[a+1]<\Phi(t\mathbin{{}^\frown}(1)).
$$
这四项都是实际生成图。中间整个闭区间不在像中，且反查恒为 $t\mathbin{{}^\frown}(1)$。左端首个例子 $t=(1,2,4)$，故 $01[10]$ 与 $01[11]$ 同时落在漏区。下一层首个例子 $t=(1,3)$，其中 $022[9]$ 与 $022[10]$ 均在漏区。

更强的结论由以下显式自嵌入得到。给 $X<02$，取最小层 $T=P_{d+1}$ 使 $X<T$，再取最小的上述 $h$ 使 $X\le A=T[a]$。把 $A$ 接在前面，将旧 $X$ 的每行中地址 $0$ 改为 $1$，每个正地址加上 $A$ 的行数，星号也同样搬运。得到 $J(X)$。先用原有的 `next_inside` 从 $T[a+1]$ 降到 $A$ 的 $\varepsilon$ 扩张，接着取完整的第一块，再沿 $A$ 到 $X$ 的路径逐步下降。删尾时也搬运为删尾。这样得到
$$
  A\le J(X)\le T[a+1], \qquad
  R(J(X))=R(A)\,\omega^{R(X)}.
$$
同一段内的严格保序由这个公式给出。跨段时，较早的整个闭区间都在较晚的闭区间以前。又有 $X<J(X)$，且 $X<P_s\iff J(X)<P_s$。把 $J$ 限制到任一严格截面，和包含映射合用就得到上述补集序型。详见 [Join](../lean/YNext/Join.lean)、[Locate](../lean/YNext/Locate.lean) 与 [Complement](../lean/YNext/Complement.lean)。

## 四　实际运行

从上级项目的 Lean 环境运行 `lean -j2 -DautoImplicit=false --run y-next/demo.lean`。示例文件为 [demo.lean](demo.lean)，需要通编至 `YNext.Complement`。本次实际读取如下。

| 源词 | 输出行数 | 回译 |
|---|---:|---|
| $(1,2,3,4,5,6)$ | 6 | 原词 |
| $(1,2,4)$ | 2 | 原词 |
| $(1,2,4,1)$ | 175 | 原词 |
| $(1,2,4,8)$ | 175 | 原词 |
| $(1,3)$ | 4 | 原词 |
| $(1,3,9)$ | 262 | 原词 |
| $(1,4)$ | 8 | 原词 |
| $(1,5)$ | 14 | 原词 |

另有 $01[10]$ 的 57 行反查到 $(1,2,4,1)$，$022[9]$ 的 67 行反查到 $(1,3,1)$，均判定在像外。行数相等并不代表原图相等。

[FastSite](../lean/YNext/FastSite.lean) 与 [FastWords](../lean/YNext/FastWords.lean) 给出逐输入相等的较快实现。前者在有限条件满足时只扫描所需副本的前缀，后者遇到首个坏根便停止寻找，并用上游已证的恢复公式从活动层向下重建。编译器只在本目录相关模块内使用这些经过证明的替换。原始定义与证明对象都保持原样。算法尚未针对大词作运行时间估计。

