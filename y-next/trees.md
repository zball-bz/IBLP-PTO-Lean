# 有限树下界的逻辑部分

本节把有限树篇 §§1–3 和代表列篇 §§1–6 变为 Lean 证明。目标的**最后一步**是把有限树动作编译到原版 iBLP 的行，下面的结果仅到有限树为止。

## 已证明的接口

令 $K>0$ 为键长，$r\ge0$。[TreeSentinel](../lean/YNext/TreeSentinel.lean) 的 `YNext.TreeBook.play` 证明，Phyrion 仓库的真实永久名字序 `OmegaY.PTO.Fair.Lt K r` 存在如下下降模拟。

* 开始有 23 列，$2(r+1)+3$ 个带，每带恰一叶，前列的每一叶都指向各后列。当前位置是原名 1。
* 无论已运行到何阶段，给定任一严格更早的名字，可经有限次水平增长、有限次纵切、最后一次含非空截尾的纵切，得到持有这个名字的新状态。原图更新使用 `Fair.address`、`Positive.Program.Play.travel`，一笔原支付执行两笔数表支付。`Play.step` 允许先把尚未出现的名字排入计划。
* `measure` 将模拟读成秩不等式。若这一初态在有限树的 `Down` 关系下可及，则 $\mu(K,r+1)$ 不超过其秩的后继。这一步的可及性参数仍须用具体物理实现消去。

## 构造

1. **列、价格与路径。** [TreeFrame](../lean/YNext/TreeFrame.lean) 用 `OmegaY.Row` 编有序叶地址，列的可见叶是有限集合。第一叶是 1，最高边界另记作 `limit`。地址 $a$ 在第 $d$ 位加一并清空更低位置，就是 `Row.bump a d`。`Path F β x y` 要求 $x$ 有叶能跳到 $\beta$，并且 $x$ 在 $\beta$ 以前的所有叶都连到 $y$。用这一种路径取得下闭、串接与同靶比较，并在 [TreeLast](../lean/YNext/TreeLast.lean) 和 [TreeCover](../lean/YNext/TreeCover.lean) 证明所需末叶性质。这里没有要求有限树是原版 $\omega$-Y 山形的求值结果。
2. **水平增加。** 见 [TreePush](../lean/YNext/TreePush.lean) 至 [TreeProtected](../lean/YNext/TreeProtected.lean)。主列 $c$ 在 $a$ 后允许作级 $l$ 的跳转时，对 $c$ 及其 $a$ 支上的所有列插入新叶。$s<a$ 保持，$s\ge a$ 从 $a+\xi$ 重读为 $(a+\omega^l)+\xi$。同靶关系对 $a$ 的原份和新份分别核对。为支持嵌套登记，受保护记录允许跳转级恰为 $d$。需要保护的每个低位都随新地址一起搬运。[TreeRestore](../lean/YNext/TreeRestore.lean) 从左到右修复缺口。修复一个接收列时，该列以前的所有出边都不改变，缺失叶集合严格变小，所以修复有限次即止。
3. **接缝。** 对 $c\to_b u$ 的真实切口，先用 [TreeAlign](../lean/YNext/TreeAlign.lean) 的 `Forward` 记录逐叶对齐。每次只读原目标列的下一跳，已经有的叶不改，其余由真实水平增加取得。[TreeCredit](../lean/YNext/TreeCredit.lean) 保持一条加强的条件。已过的地址只需要保护落在原目标叶集中的跳转，当前与以后的地址仍保护全部跳转。由此 [TreeProtectBoth](../lean/YNext/TreeProtectBoth.lean) 证明接缝两侧所有旧末叶记录都能保留。同靶的困难情形见 [TreeCompose](../lean/YNext/TreeCompose.lean) 的 `Align.corner`，对应原文式 (21) 左侧旧点、插入区点及右侧副本交叉的情形。最后仅在 $u$ 及其以后作水平修复。
4. **保留上游的真实数表。** [tickets.py](tickets.py) 从固定提交 `b4dc2463930f30eea58652e6055ad94e9380e1be` 的 27 个源文件提取有限表计算，在读入后先逐份核对 SHA256，换用第 1 步的有限树接口。保留 `OmegaY.PTO.Table`、`Payment`、`Ticket` 和原程序。生成的文件为普通 Lean 证明。可用 `python3 -B tickets.py /path/to/WO-PTO-Lean --check` 确认再生成一致。入口包括 [TicketPrepared](../lean/YNext/TicketPrepared.lean) 的前驱分类、[TicketCombine](../lean/YNext/TicketCombine.lean) 的混合代表相容性、[TicketRowLedger](../lean/YNext/TicketRowLedger.lean) 的右侧搬运。
5. **补前驱。** [LeafBookRig](../lean/YNext/LeafBookRig.lean) 允许底带、顶带也有 $K$ 个坐标。每个语义列的底带末叶 $g_x$ 连到所有更晚的列，唯独不要求连到最后的指示列。每个有登记的头 $T$ 后有专用列 $X,Y$。若缺少 $q-1$ 的代表，先按 $X\to_{g_q}Y$ 切两次，在 $T$ 后留下最早的两份 $X$。它们以 $g_{q-1}$ 相连，因为 $g_{q-1}<g_q$。再用 $T$ 至最右 $X$ 的顶带边切一次。左侧 $T$ 及早两份 $X$ 供新登记使用，原登记及专用对已经搬到右侧。由 [LeafBookDouble](../lean/YNext/LeafBookDouble.lean)、[LeafBookThird](../lean/YNext/LeafBookThird.lean) 保证全部后续资源及标签不冲突。主切割中逻辑列跨度未必等于实际列跨度，见 [LeafBookBridge](../lean/YNext/LeafBookBridge.lean) 及 [LeafBookPrincipal](../lean/YNext/LeafBookPrincipal.lean)。
6. **严格下降。** 语义列取 $3x+1$，$0\le x\le6$，各留两列。第 22 列作指示列。底带 1 连到指示列，底带 2 从标记及其以前的所有语义列连到指示列。换成更小的逻辑名字时，在旧标记至指示列的第 2 叶切一次，保留到接缝，严格截去后段。[TreeClose](../lean/YNext/TreeClose.lean) 保证确有至少一列被舍弃，[LeafBookReset](../lean/YNext/LeafBookReset.lean) 证明留下的列可继续进行任意有限准备。

## 重放

用 [verify2.py](../lean/verify2.py) 取 `--module YNext.TreeSentinel --with-upstream` 的固定快照，Lean 4.33.1 重编译和联合重放通过。78 个本地模块、1593 条不同声明，含固定上游为 1295 模块、30930 条不同声明。`Replay` 分别跳过 2 和 102 项编译生成的 `unsafe` 或 `partial` 分支。该快照的本地源码摘要为 `37352e45a311600a3368a7de3625e2873bd22436ec0b1dd93796caa28d466c87`。
