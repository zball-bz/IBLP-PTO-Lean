# 完整 1-Y 的下界与任意层父图读入

所有编号都指原始 iBLP 操作。对 $s\ge1$，置 $P_1=I[0][1]$，$P_s=I[0][2][s]$（$s\ge2$）。记 $R$ 为 iBLP 的严格初段序型，$\rho$ 为原版 1-Y 的严格初段序型。记 $Y_s=Y(1,s+2)$，$w_{s,n}$ 为这个真实种子的 $n$ 次数展开。

## 已证明的范围

[OneYLower](../lean/YNext/OneYLower.lean) 给出下列无条件 Lean 结论。

* `Tower.levels` 对每个 $s\ge1$ 证明 $\rho(Y_s)\le R(P_s)$。
* `Tower.power_bound` 对 $s\ge2$、$n\ge0$ 证明
$$
\rho(w_{s,n})\le R\bigl(P_s[s+2n+5]\bigr)<R(P_s).
$$
  两带特例还有[更短的地址](022-lower.md) $P_2[n+4]$。
* `Tower.all_widths` 对任意初宽 $m$ 证明 $\mathrm{roundRank}_s(m)<R(P_s)$。所以 [Geometry](../lean/dependencies/Carry/MatchRank.lean) 的 `read` 字段在所有层同时成立。
* `Tower.thin` 由已有的整数点校准，推出 `Bare.minus s` 和 `Bare.plus s` 的 `pto` 均不超过 $R(P_s)$ 且严格小于 $R(02)$。
* `Tower.alphabet` 取上确界，得到
$$
  \operatorname{otp}(1\text{-Y})\le R(I[0][2]).
$$

上文的 `OneY.PairPTO.alpha` 是 1-Y 全段序型。Lean 文件中的 $d=s-1$ 只数需要动态增高的带。`Bands.X d` 在 $d=0$ 时是四行图 $01$，在 $d>0$ 时为 $02[d+1]$。$s=1$ 的[两边比较](01.md)已经完结。此处不由下界推断其余层的反向等式。

## 一、层与位置

每列的每一层使用一条有限父链，保持图中原来的物理地址。令第 $i$ 层的实际原生高度为 $h_i(j)$。在宽度为 $n+1$ 的初词 $w_{s,n}$ 及其所有后代中，最高层实际高度始终不超过 $n$。令
$$
 m_j(i)=\begin{cases}
    h_i(j)+1&i<d,\\
    n+1&i=d.
 \end{cases}
$$
在该层分配 $2m_j(i)+2$ 个槽。在其之前另有两个列头。令 $b_j(0)=0$，$b_j(i+1)=b_j(i)+2m_j(i)+2$。把本地位置 $t$ 解释为绝对槽号 $b_j(i)+t$。本地 1 是前带的护点或列头第二点，2 是蓝点，$A(r)=2r+3$、$B(r+1)=2r+4$ 是第 $r$ 对，$B(m_j(i))+1$ 是护点。这里 $B(r)=2r+2$。

若第 $i$ 层第 $r$ 位在列 $y$ 有直接父 $x$，就要求 $A(r)$、$B(r+1)$ 两处都有从 $x$ 到 $y$ 的实际直行。它们在本层同号配对。在前面完整经过的每一个低层，来源带长参数 $m$ 和目标带长参数 $n'$ 满足 $m<n'$，本地配对为
$$
 t\longmapsto t+2(n'-m)\,\mathbf1_{B(m)\le t}.
$$
所有位置依次串起来便得到 [Weave](../lean/YNext/Weave.lean) 的 `crossing`。相邻带共用的护点只有一个实际地址。

还要防止在没有直接父的最后一对位置误加宽。第二点、蓝点、护点、每个低层的最后一对和最高层全部位置，要求来源点数至多为 2，或切点在整张表之前，或切点指向更早列的第二点、蓝点、护点或最高层。具体见 [Dormant](../lean/YNext/Dormant.lean) 与 [Table](../lean/YNext/Table.lean)。

## 二、所有低层同时伸长

设末列 $u$ 的坏根在第 $k$ 层第 $t$ 位，直接父列为 $c$。在第 $k$ 层的 $A(t)$ 位置截取真实末行。做 $b$ 份完整复制。旧列 $j$ 的新编号在 $j<c$ 时不变，否则是 $j+b(u-c)$。

每个 $i<k$ 设 $r_i=h_i(c)$，并以原生父图中第 $r_i$ 位的根判定
$$
 D_i(j)=\begin{cases}
 b(h_i(u)-r_i)&\operatorname{rootAt}_i(r_i,j)=c,\\
 0&\text{其他}.
 \end{cases}
$$
对于 $i\ge k$ 一律取 0。每条旧列的槽序重新编号。先把各个更早的带加长 $2D_\ell(j)$，再在当前带的 $B(r_i+1)$ 之前一次插入 $2D_i(j)$ 个位置。计数用的是**原槽号**。目的是每一份都直接对应原始 iBLP 实际复制块，不能把已补全的物理块当作下一块的裸母本。

[Cones](../lean/YNext/Cones.lean) 证明，若一条直行完整经过第 $i$ 带，且来源在增长锥内，目标也在锥内并同量增高。若只目标增高，来源高度严格低于分界。[Paired](../lean/YNext/Paired.lean) 据此逐带证明配对与重编号的交换式，同时覆盖新增的每个内点。对于一条落在付款层或其下层的实际父边，若当前本地位置已经触及分界，则原生父图的嵌套性保证两端也具有相同增长量。

[JointColumn](../lean/YNext/JointColumn.lean) 处理第 $b+1$ 块的第一个复制列。它恰好与第 $b$ 块尚未补到付款端口的末列重合。在每个低带分别验证配对后增长与下次增长的合成公式。付款点前继承旧末列，付款点后用新根一侧。由此给出接缝列每个旧槽的实际地址。

[AllRates](../lean/YNext/AllRates.lean) 对列号归纳。由[原版父边公式](geometry.md)，某槽入边在高区加宽多少，恰等于指向的切点入边加宽多少；细行的增量为零。在非接缝列，沿下层的直接父向前追溯，得到上面的 $2D_i(j)$。闲置槽的增量一律为零。[AllClear](../lean/YNext/AllClear.lean) 证明复制之后仍满足闲置约束。

[WarpFace](../lean/YNext/WarpFace.lean) 和 [ArrowMove](../lean/YNext/ArrowMove.lean) 逐项搬运直行，调用真实补全和真实原生行族定理。若第 $r_i$ 位增加了若干对，旧 $A(r_i)$ 行产生的行族恰好提供所需的新增交替位置，原来的 $B(r_i+1)$ 行成为末端的那一行。[TowerRules](../lean/YNext/TowerRules.lean) 与 [StepAll](../lean/YNext/StepAll.lean) 将它们和 Phyrion 的实际活动层、低层、上层复制公式逐项核对，最后删掉未完成的末列。公式通过上游的 `expandValues_parent_of_badRoot`、`expandValues_height_of_badRoot` 与实际词一致。故 [ReadAll](../lean/YNext/ReadAll.lean) 对任意层数、任意后代、任意复制次数都得到严格下降模拟。

## 三、初表只需要两条轨道

先设 $d>0$。从 $P_{d+1}[d+2n+6]$ 开始。[Launch](../lean/YNext/Launch.lean) 和 [Rise](../lean/YNext/Rise.lean) 重建出左右两条轨道 $f,g$，每个正位置都有逐格配对直行。对 $0\le i<d$，
$$
 \operatorname{line}(f(2i+4))=
 (f(2i+2),f(2i+3),f(2i+4))/1.
$$
这来自原始阶梯和长行的交错。左列的动态带均取空，即长度参数为 0。最高带一次放好容量 $n+1$。

在已经处理 $a$ 带时，右列这 $a$ 带各有一对。后方各槽偏移 $2a$。利用上述第 $a$ 个三点行，沿 $[1]$ 复读后在原末点取得前三个相关地址的像。做一次 $[3]$，就在右列第 $a$ 带加入一对。[Expose](../lean/YNext/Expose.lean)、[WidenOne](../lean/YNext/WidenOne.lean) 与 [WidenRows](../lean/YNext/WidenRows.lean) 证明原来的直行、后方还有待使用的三点行、已有带的蓝点行和每个末对的切点仍满足要求。每次只需在最后端留一个额外位置，故总共预留 $d$ 个位置。重复 $d$ 次得到一列空带和一列单位带。

然后作一次完整的 $n$ 块展开。第 $b$ 列的每个低带长参数都是 $b+1$。所有动态带的增长在此处发生于进入蓝点的那条边。由蓝点之前的旧行族和蓝点副本，恰好得到下一列全部需要的直行。[Matrix](../lean/YNext/Matrix.lean)、[Trace](../lean/YNext/Trace.lean)、[NewRows](../lean/YNext/NewRows.lean) 和 [Power](../lean/YNext/Power.lean) 核验了每个需要的地址。上游 `power_height` 与 `power_parent` 给出的父图恰是这 $n+1$ 列的初图。

这一构造直接模拟数值词的下降，不要求读出任意分数表的整轮准备，也不要求每次达到相同的物理长度。它给出完整的单向比较，反方向还需独立证明。

