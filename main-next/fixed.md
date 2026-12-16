# 从全体可数序数递归到每个标准有限块

记 $S_0$ 为[固定时钟公理](../lean/Strong/Scheme.lean)，$N_n^+$ 为带共同头部的第 $n$ 个整体截断。对每一份原来的声明域和比较程序 $Q$，有
$$
 (\exists n\ge1\;N_n^+\vdash\mathrm{WO}(Q))\ \Longrightarrow\
 S_0\vdash\mathrm{WO}(Q).
$$
下文解释为什么一次递归能处理一整块。反向证明和两种度量见[固定时钟的上界](../z3-next/strong.md)。

## 哪些时刻可以读取

[Clock](../lean/Strong/Clock.lean) 中，时刻是一份数域良序的呈示 $(I,E)$。早于另一份呈示 $(J,L)$ 要求有实数编码的同构，像为 $J$ 中某个元素以下的严格初段。同一序型的不同呈示可以在同一时刻输出不同的值。限制历史时，两者都看不到对方。

把一个时刻和一个实数参数装进单个实数地址。用低型式形成递归步骤，允许任意给定的族参数。[Theory](../lean/Strong/Theory.lean) 的 `Step.code` 验证这样的步骤可以用公理模式中的实际公式表达，`strong_wo` 给出对任意三类模型的良序判据。

## 一个时刻怎样容纳内部语法

在这一方向上，旧头部取内部良基有点图所表示的遗传可数可构部分。若它只占有界部分，上游的有界情形直接给出需要的放置。其余情形按以下步骤处理。

1. 要给一个旧序数 $p$ 编码，在头部取足够长的可数枚举。对每个 $x<p$ 选首次命中的数作为它的名字。只为当前 $p$ 取一份呈示。由 [Tickets](../lean/Strong/Tickets.lean) 和 [Codes](../lean/Strong/Codes.lean)，每个 $p$ 都有合格代码。由 [Compare](../lean/Strong/Compare.lean)，若 $p<q$，两份任意合格代码之间都有旧段到真初段的同构。用最小反例排除一份代码同构到自身真初段的情形，即得同一码不能表示两个旧序数。
2. 计算中的每个时刻还有两个内部自然数计数器。把 $p,i,j$ 送到 $\omega\cdot(\omega\cdot p+i)+j$。[Phase](../lean/Strong/Phase.lean) 证明在同一块内严格保序，且定义这项运算只需查询头部。即使模型中的自然数对外部而言不标准，仍然可用同一公式确定时刻。
3. 把已经算出的所有旧块作为参数，对新块使用一次 $S_0$。[Request](../lean/Strong/Request.lean) 的 `mask_eq` 核对真实的历史限制。对一个严格更早的查询，每份代表码都确实可读。由 `row_equation` 得到原调度要求的方程。这个论证没有把任意递归体公式强行改成只依赖时钟的序型。
4. [Iterate](../lean/Strong/Iterate.lean) 按外部自然数重复上述步骤。对每个固定块数都得到一张可读的完整调度表。[Lower](../lean/Strong/Lower.lean) 由此取得具名头部、所需层和原程序的秩转移。每一份原良序证明只用到其中一个有限块数。

## 可直接复核的结论

[Exact](../lean/Strong/Exact.lean) 的 `exact_blocks`、`exact_local`、`exact_open` 同时处理整体、局部和开放截断的外部并。[Clocks](../lean/JointNext/Clocks.lean) 给出 $\lvert S_0\rvert=R(02)$、严格初段谱，以及一份序型恰为 $R(02)$ 的本原递归程序。$T_1$ 证明这份程序良序，$S_0$ 不证明。
