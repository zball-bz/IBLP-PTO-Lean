# 两带位置的无条件下界

记 $B=I[0][2]$，$P_2=B[2]=022$，$R$ 取严格初段序型。$w_n$ 表示上游实际 1-Y 种子 $Y(1,4)$ 的第 $n$ 次数展开，长度为 $n+1$。已用 Lean 证明

$$
 \rho(w_n)\le R(P_2[n+4])<R(P_2),\qquad
 \rho(Y(1,4))\le R(P_2)<R(B).
$$

[TwoLower](../lean/YNext/TwoLower.lean) 中的 `finite_two` 和 `lower_two` 是主定理。[TwoAnchors](../lean/YNext/TwoAnchors.lean) 把后者转为 `Geometry 1` 的读入方向，而且对任意自然数 $m$ 都有 $\mathrm{roundRank}_2(m)<R(022)$。由上游 Thin Gap 的两个整数点定理又得到两种 `Bare.pto` 的第 2 个整数点都不超过 $R(022)$。这些定理尚未给出 $R(022)\le \rho(Y(1,4))$。

整个下界直接使用原始 1-Y 词的父图及原始 iBLP 的允许路径。构造的直行和带内位置借鉴 02 纸面下界 与末带有界稿。证明使用新的初始化和任意块号的终端展开，绕开了通用分数表脚本、任意祖先直行的拼接与备用长度。关于 030 通用补全公式和加强重放见 [几何说明](geometry.md)。

## 一、如何读图

对数值词的第 $j$ 列，记下层原生高度为 $h_j$，上层高度不超过固定容量 $M$。编号始于 0，设
$$
 B(t)=2t+2,\quad A(t)=B(t)+1,\quad H(t)=B(t)+2.
$$
此处 $B(t)$ 只是列内编号。第 $j$ 列对应图中一条从槽 $0$ 到 $H(h_j+1)+M$ 的连续父链 $F_j$。两列之间可有任意未选中的物理行。各槽用途如下。

| 位置 | 用途 |
|---|---|
| $0,1,2$ | 列起点、第二点、蓝点 |
| $A(t),B(t+1)$，$0\le t<h_j$ | 有父的下带位置，成对使用 |
| $A(h_j), B(h_j+1)$ | 没有入父的最后一对，仍可向后供给 |
| $B(h_j+1)+1$ | 下带护点 |
| $H(h_j+1)+t$，$0\le t<M$ | 上带位置 |
| $H(h_j+1)+M$ | 上带护点 |

若下层第 $t$ 位的直接父为 $i$，则 $j$ 列的两个位置都要求有来自 $i$ 列同号位置的直行。直行 `Face` 从来源列起点读到切点，逐格配对，中央点为切点的紧后点。上层第 $t$ 位有直接父时，下层高度满足 $h_i<h_j$，且在第 $h_i$ 层的下层父图中，$j$ 的根为 $i$。上层直行越过下带时，配对位置按下式调整
$$
 \theta_{m,n}(t)=\begin{cases}t&t<B(m),\\t+2(n-m)&t\ge B(m),\end{cases}
 \qquad m=h_i+1,\ n=h_j+1.
$$
第二点、蓝点、下带末对、下带护点和全部上带位置另有一个弱约束。来源点数至多 2，或切点早于整张表，或切点落在更早列的第二点、蓝点、下带护点、上带位置或上护点。这保证没有直接父的闲置槽也不会被错误加宽。[Sheet](../lean/YNext/Sheet.lean) 给出完整定义。

## 二、一次准备全部初始列

[First](../lean/YNext/First.lean) 证明，$P_2[m+2]$ 的最后阶梯有两条可用轨道 $f,g$。每个 $1\le i\le m+3$ 都有从 $f$ 到 $g$ 的同号直行；$g(m+4)$ 为当前末点。前五个来源点为 $0,1,2,3,4$。令 $m=M+2$。

[Blue](../lean/YNext/Blue.lean) 通过单用 $[1]$ 的复读走到 $g(4)$ 行。该行切点为 $4$，第 4 行是 $(2,3,4)/1$。再一次复读就在当前末点得到 $(g(2),g(3),N)/1$。作 $[3]$，将原 $g(2),g(3)$ 后方拉开两点，截到需要的上端控制行。这给出 [Twin](../lean/YNext/Twin.lean) 的两条路径，左列的下带高度为 0，右列为 1。所有需要的上端直行都按 $\theta_{0,1}$ 配对。这里的左右列高度用含末对的物理高度计。

此时只需一次任意块数的完整展开。第 $b$ 个右列的下带高度为 $b+1$。进入左列蓝点的父边在第 $b+1$ 块加宽 $2(b+1)$，它恰是右列第二点的中央边，因此原生族补出需要的全部新下带直行。其余边按 [精确父边递推](geometry.md) 处理。所有上端直行同时从 $\theta_{0,1}$ 变为 $\theta_{b+1,b+2}$。证明在 [Fan](../lean/YNext/Fan.lean) 和 [FanRows](../lean/YNext/FanRows.lean)。

取 $M=n$，用 $n$ 个复制块，连同旧右列共 $n+1$ 列。[Initialized](../lean/YNext/Initialized.lean) 调用上游的 `power_height`、`power_parent`，得到 $w_n$ 的全部上下层父图。容量 $n=0$ 也包括在内。此时已经得到某个真实的 $X\le P_2[n+4]$。

## 三、保留任意次展开

设当前词末列为 $u$，实际计算出的坏根选择第 $s$ 位的直接父列 $c$。首层付款截到 $A(s)$，次层付款截到 $H(h_u+1)+s$。由两列间的直行，截得的末行正把对应的旧左列位置送到旧右列位置。若本步参数为 $m$，只需在截得的图上做默认基本列的第 $m$ 项，整次下降即完成。无父的情况删掉一列即可。

[Plan](../lean/YNext/Plan.lean) 到 [Window](../lean/YNext/Window.lean) 把无穷复制模板限制到第 $b$ 块。令 $E_b(i)=i$（若 $i<c$），否则 $E_b(i)=i+b(u-c)$。保留到 $E_b(u)$ 的付款点以前，最后一列只存必要前缀。由于 $E_{b+1}(c)=E_b(u)$，下一块正好继承这个前缀。下层付款时各列均不增高。上层付款时，设
$$
 C=\{j\mid \operatorname{rootAt}(h_c,j)=c\},\quad
 d_b(j)=\begin{cases}b(h_u-h_c)&j\in C,\\0&j\notin C.\end{cases}
$$
旧位置 $i$ 若小于 $B(h_c+1)$ 便不动，否则移到 $i+2d_b(j)$。

[Stitch](../lean/YNext/Stitch.lean) 在接缝列证明新旧两种读法吻合。[Rates](../lean/YNext/Rates.lean) 对原列号归纳，证明每个已选位置的入边仅在 $i=B(h_c+1)$ 时可能有增长，增长量恰为 $2d_b(j)$。关键是判定下层第 $h_c$ 位的父边是否属于 $C$，上游的根相容性保证其两端同时属于或同时不属于这个集合。[Ordered](../lean/YNext/Ordered.lean) 和 [Clear](../lean/YNext/Clear.lean) 证明各条链仍按序分离，闲置槽的弱约束保持。

[LowMove](../lean/YNext/LowMove.lean) 用原生族填入所有新增位置。下带的旧 $A(h_c)$ 行贡献交替成对的新增行，旧 $B(h_c+1)$ 行给出新段最后一点。[HighMove](../lean/YNext/HighMove.lean) 处理上层直行，使用 [Slots](../lean/YNext/Slots.lean) 的交换式
$$
 \sigma_j\circ\theta_{m,n}
 =\theta_{m+d_b(i),\,n+d_b(j)}\circ\sigma_i .
$$
其中 $\sigma$ 为本块对旧位置的移动。来源增高时，目标同量增高；只有目标增高时，来源高度必须低于分界。这正是交换式所需的两个条件。

[NativeRules](../lean/YNext/NativeRules.lean) 和 [Actual](../lean/YNext/Actual.lean) 核验以上模板适用于 [WO-PTO-Lean 的实际数值展开](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneY/ExpansionCanonical.lean)。映射覆盖活动层、较低层与较高层，删除从未保留的工作列，再由上游的重建定理比对每一个留存父指针。所有模板条件在这些引理内均已解除。最后沿真实可达树用秩归纳，先取每个 $n$ 的不等式，再对首步取上确界。

这个读入关系把任意给定的真实下降步骤送到严格下降的图。它没有给出一张与到达历史无关的全段逆译表。

