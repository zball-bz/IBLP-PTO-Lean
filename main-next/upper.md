# 逐级概括及 $Z_3$ 的严格上界

[JointNext/Upper.lean](../lean/JointNext/Upper.lean) 已给出不带下界、几何操作或模型存在性假设的 Lean 定理。令 $D=030$， $T_r=\Pi^2_r\text{-}\mathsf{CA}_0$，$m=r-1$。正级接受数、数集、族参数，前束的首块为族全称，允许空块，低型矩阵中允许数和数集量词。概括有数集、族两种输出。沿用数集归纳，不加选择。实际演算见 [ThreeSort/Tower](../lean/ThreeSort/Tower.lean) 和 [ThreeSort/Arithmetic](../lean/ThreeSort/Arithmetic.lean)。

对每个 $r\ge1$ 及每个允许的真实良序表示 $P$，
$$
 T_r\vdash{\rm WO}(P)\ \Longrightarrow\
 {\rm ot}(P)<R({\rm op}(D,r+1)),\qquad
 Z_3\vdash{\rm WO}(P)\ \Longrightarrow\ {\rm ot}(P)<R(D).
$$
因此 $|T_r|_{\rm WO}\le R(030[r+1])$，$|Z_3|_{\rm WO}\le R(030)$。对单个程序是严格小于，对上确界则取不严格不等号。首三个正级分别给出 $0302,0303,0304$ 作为上界。零级另见[第一处等式](first.md)。

* `finite_bound`、`full_primitive` 处理本原递归域和关系的表示。
* `finite_recursive`、`full_bound` 处理可递归判定域及域上比较的声明程序。由 [Recode.strict](../lean/Recode/Equivalence.lean)，若理论能证某递归程序良序，就能证另一本原递归表示良序，且后者的序型严格大于前者。这一步允许更换程序。
* `finite_size` 和 `full_size` 合并两种上确界。完整理论用有限证明支持和实际展开的共尾性，每一有限证明所需的级数可以不同。
* `fragment_from_reading` 与 `total_from_reading` 分别陈述还需怎样的下界。它们单独不能证明等式。

## 实际几何如何给出上界

[逻辑部分](force.md)把一个足够大的可证程序化成图上不可能的反例。以下给出需要的位置及传递。与逐级稿 §§15–23 约定相同，每个位置都带一个真实图 $X$，并带从根出发的有分段的父链。站宽 $w=m+3$，站界偏移 $2+iw$，普通格 $s$ 偏移 $2+iw+1+s$，末格为 $s=m+1$。站号 0 仅辅助。活动站及后面的 $n$ 个备用站逐对有同映射的 $H_m$。高度取整个 $R(X)$，支持只延至最后备用站的最后普通格。

1. [Station/Initial](../lean/Station/Initial.lean) 由原操作 $D[m+2]$ 及同一控制的一次多块展开得到任意有限预算的起点，高度严格低于 $R(D[m+2])$。[Reserve](../lean/Station/Reserve.lean)、[NewSegment](../lean/Station/NewSegment.lean)、[Groups](../lean/Station/Groups.lean) 和 [Batch](../lean/Station/Batch.lean) 处理截短、换段、任意多组及数集归纳所用的下降。
2. [Station/Seek](../lean/Station/Seek.lean) 把推导树转换成真实的删尾和读前行操作。横向换段可产生短暂的辅助站读法，只有合法原箭头才能用来取限制。[Repoint](../lean/Station/Repoint.lean) 允许在较长的物理前缀暴露同一来源，第 0 格回退无需从较早标记站到当前工作站有横箭头。
3. [ReplayBlock/Complete](../lean/ReplayBlock/Complete.lean) 完成任意段数、任意插入宽度的逐段复制。原地址 $x$ 在它所属的段中经同一个站号映射扩张，映到实际族底 $\phi(x)$。起段的切点以下按原控制映射读，切点以后平移；后续段在每个整站结尾加上实际增量。前两点和所有站内普通格、末格的增量为零。站界增量由前一末格和 (40) 向更早段递归，故是 $w$ 的倍数。共同前缀上算法只读该前缀，见 [Address](../lean/ReplayBlock/Address.lean)。
4. [Mapping](../lean/ReplayBlock/Mapping.lean) 保证所有旧站的身份、上下段关系、相应格的推导一并搬运。保存位置 $p$ 只须最后支持行早于调用者的首格，两图在这段物理前缀相同，且调用者高度不超过保存时高度。允许两条路在共同原站的普通格以后立刻分叉。[Trigger](../lean/ReplayBlock/Trigger.lean) 说明同一块同时适合每个这样的分支，并且预算原数保留。
5. [Carry](../lean/ReplayBlock/Carry.lean) 对被保存位置的首格行号作良基归纳。若某个旧来源严格早于切站，保存位置可不动，取该来源上的限制箭头，再接搬运后的箭头。若来源等于或晚于切站，该位置同在可复制范围内，归纳取它的副本。上一份资料的末行严格早于下一份的首格，所以前者的整族也严格早于后者的新首格。由此得一份同时保持旧声明、命令和标记的传递。
6. [Returns](../lean/ReplayBlock/Returns.lean) 用同一定理分别处理普通调用和第 0 格回退。后者允许同一原站或由纵箭头来到旧标记站。两种情况都让新环境严格下降，并保留调用者在接缝以前所需的全部资料。再由 [Station/Initial](../lean/Station/Initial.lean) 的 `upper_if` 接入 [Stamps](../lean/Stamps/Bound.lean)、[Tickets](../lean/Tickets/Bound.lean) 和 [Capacity](../lean/Capacity/Bound.lean)，即得结论。

## 对逐级稿 §16.3 的补充

§15.3 的 (42) 只保证源站号 $k<i$ 的限制。假设原来有从 $U.i$ 到 $V.j$ 的末格直接纵向，站号映射为 $f$。若在 $i$ 后插入第一站，则该新站要求的严格前站包括原来的 $i$。此处 (42) 本身没有给出 $i$ 的所有普通格。旧末格的一条单格箭头也不能直接用作各普通格的推导。

可在 §15.2 的末格纵向条款中加以下不变量。每当末格为直接纵向，除该末格和 (40) 外，**这一对源站及目标站本身在每一普通格都已有同一 $f$ 的推导**。推导形状任意。见 [Station.Trail 的 Last](../lean/Station/Trail.lean)。

* 初始小行满足第一种条款。换段建立纵向时同时生成各普通格，截短和换前缀则把原证明一并限制。首段接缝处用 `Seam.drift.through` 搬运这些推导。
* 同一物理末行若有另一纵向读法，来源物理点、其所在段、站号及各个在先像均唯一。由直接行的配对和严格父链读出，见 [Unique](../lean/ReplayBlock/Unique.lean)。故可以变更推导而保留同一映射。
* 先对目标物理偏移归纳，再对推导树归纳。遇到末格时，同站的各普通格目标都较小，可先用归纳结论搬运它们，再与末格合起来。对第 $l$ 个插入站，其严格前站分三类。原先严格在前的站用旧限制，原站本身用刚搬运的同站全格推导，本间隙更早的插入站用同一族内成员。见 [Edges](../lean/ReplayBlock/Edges.lean) 和 [Insertion](../lean/ReplayBlock/Insertion.lean)。
* 插入站的普通格和末格均为同一站号映射下的直接纵向，故加强条件在新站继续成立。最后一个新站之后的站界取原站界的族底，其余站界取族内成员，见 [Walls](../lean/ReplayBlock/Walls.lean)。

这一补充只收紧归纳时选用的标记路，未改动原始图的操作、次序、概括理论或目标上界。
