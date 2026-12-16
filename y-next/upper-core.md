# 02 上界的标记、试验与反射

这是对 02 纸面上界 中间部分的一种独立实现。用 [Phyrion 的原仓库](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b4dc2463930f30eea58652e6055ad94e9380e1be) 已有的全局 Bare 截断校准代替原稿后半的相对可构宇宙论证。下文出现的几何对象都来自真实数码表。数域和序数轴在外部可以不良基。

## 1　严格上界的接口

[OuterReal](../lean/YNext/OuterReal.lean) 中的 `YNext.Inside.upper` 已证明，对可达且音健的原表 $X$ 和外部固定的正整数 $n$，
$$
 \left[\forall B:\mathrm{Case}(n)\ \forall T:\mathrm{Table}(B),\
  T.\mathrm{good}(\ulcorner X\urcorner_B)\right]
  \implies R(X)<\rho(1,n+2).
$$
`Case` 由 `Bare.Ground`、`Bare.Global`、命名和真算术给出。真算术通过 [BarePort](../lean/YNext/BarePort.lean) 的 `Reglue.larger_in` 在比较前消去。`T.good` 是旧域里逆展开关系的良基部分。用旧域内部的秩坍塌和外层有界分离，已证明即使展开反例是外层的实数，也不能和该良基部分相交。由此可在 [WorldSteps](../lean/YNext/WorldSteps.lean) 直接用逐步闭包和物理前缀闭包。

## 2　递归资源

对 $0\le k\le m$ 取
$$
  U=(b,k,d,i),\qquad d\le b\le\Omega,\quad i=0,1,2,
$$
按字典序排。$\Omega$ 是原模型的序数轴上端点。`Moment.time` 在 $b<\Omega$ 时用一个旧轴编码全部坐标。$b=\Omega$ 时每带分活动数字和顶数字两部分。用 [SolveMoment](../lean/YNext/SolveMoment.lean) 的 `Script.solve`，在 $2(m+1)+1<n$ 时可沿这个全序求解统一的有界公式递归，调用严格受较早时刻保护。证明由 [ClockGate](../lean/YNext/ClockGate.lean)、[ClockHistory](../lean/YNext/ClockHistory.lean) 和 [ClockSolve](../lean/YNext/ClockSolve.lean) 在给定的层次内写出每段历史，并证明历史重叠处相同。已求得的表只需一个外层参数即可在有界公式中读取。

标记用旧域里的有序对和有限稀疏函数表示。`Writes` 在每个可见地址恰有一行，在其余地址无残留。[MakeTable](../lean/YNext/MakeTable.lean) 用模型内数归纳证明可制表。[Recognize](../lean/YNext/Recognize.lean) 只按公式首符号选用已经证明的引入规则，生成项由 Lean 内核复核。

## 3　对原试验的两项改动

1. **让所有合格供应都可试验。** [Failure](../lean/YNext/Failure.lean) 中，`Fault` 是一条反向存储的模型内有限串。串中记录每次切点、完整的供应和每张实际输出表。末态若不在 $G$ 中，或存在一次合格询问却无合法应答，便算失败。特别是，这里从未假设任意 `Gate` 和 `Supply` 都可填补为 `Step`。
2. **插点按闭合目的地写入。** 设 $i$ 的热出口指向 $\rho(i)$，在 $\phi(i)+j$ 加入的实点保留 $i$ 的段号，带、数字和格取自 $\rho(i)$ 入边像路的第 $j$ 个点。[Repeat](../lean/YNext/Repeat.lean) 的 `Use.ray` 证明改取任一落在移动区的闭合目的地仍得同一批数字。对固定询问和供应，数码步和这些标记一起至多有一个结果。`Use.unique` 用到每一次读出的地址均已在当前输出地址之前。

[Within](../lean/YNext/Within.lean) 的 `Use.deadline` 证明所有上界同时保持。实点要求严格低于上界。待接热出口只要求 $(b_{\rm tip},k_{\rho},d_{\rho},0)\le U$。出现新点时，新增数字严格小于 $d_{\rho}$，所以此处的等号可以保留。

[Unroll](../lean/YNext/Unroll.lean) 的 `game_exists` 在上述层数内给出表 $\Gamma$。时刻保护能从整条已核的试验串中消去。实际方程为
$$
 \Gamma_U(s)\quad\Longleftrightarrow\quad
 \operatorname{Under}(U,s)\land\operatorname{Clear}(s),
$$
其中 `Clear` 是合法且无失败串。`Clear.play` 给出每次合格询问的真实应答且输出仍有 `Clear`。[Invariant](../lean/YNext/Invariant.lean) 用反向数归纳得到不变量规则。一个可用有界公式表达的类，若每个成员均在 $G$ 中、且每个合格询问至少有一个仍在该类中的合法应答，则其所有合法成员均有 `Clear`。这里使用应答唯一性。

## 4　投影和改变末点

[TrimCall](../lean/YNext/TrimCall.lean) 的 `Offer.bound` 证明指定供应的实点界和待接界已由旧父的标签及旧 $\rho$ 决定。结合 [PanelCut.Back](../lean/PanelCut/Back.lean) 的物理截路和 `Use.ray` 的闭合链同值，得到 [Project](../lean/YNext/Project.lean) 的 `Cut.extend` 与 [Shrink](../lean/YNext/Shrink.lean) 的 `Cut.clear`。任意保留到祖先的投影、删除待接、把待接改到更早的闭合目的地，都保持 `Clear`。物理全表不随截路缩短。

[Repoint](../lean/YNext/Repoint.lean) 支持把末点格 1 改为同带更大数字的格 0，或把末点改为更大段号的段首。对无待接的格 0 续段末点，`Clear.increase` 允许单独提高数字。此前各带的参数无需小于原末点的数字。

## 5　整段反射

[GameRequests](../lean/YNext/GameRequests.lean) 的 `Game.lock` 在任给旧参数上方找到闭合轴点 $x<\Omega$。只要求两类请求有界。

* 给定标记，取一条完整失败串。
* 给定上界、数码表和一张稀疏的指定标签表，取一份满足要求的 $\Gamma$ 见证。

[GameStored](../lean/YNext/GameStored.lean) 证明对合法标记，落在闭包内恰好表示每个序数坐标均 $<x$ 或为 $\Omega$。所有自然数、有限数组、配对、分量和默认值均已处理，包含非标准长度的数组。

令 $J$ 把 $x$ 换为 $\Omega$，固定小于 $x$ 的值。对 $b_U\le x$ 与已配对的标记， [GameVertical](../lean/YNext/GameVertical.lean) 的 `Locked.vertical` 给出
$$
 \Gamma_U(s)\quad\Longleftrightarrow\quad\Gamma_{JU}(Js).
$$
归纳用 [GameEarlier](../lean/YNext/GameEarlier.lean) 把反例放回已知的内部时钟。由大端推小端时，每个小端询问都升到大端。应答所能读到的序数全来自输入和给定供应，故可以逐点降回。反向若大端有失败，先把**整串**收入闭包，再对串中各个询问使用较早时刻的归纳假设。于是没有比较两端最早供应的步骤。

[GameReflect](../lean/YNext/GameReflect.lean) 和 [GameRoof](../lean/YNext/GameRoof.lean) 进一步证明反射时可保留所有切点前指定的 $\phi$ 像。`Locked.call` 可直接从已知大端 `Clear` 的数码供应及其强制标签取得原切点的合格询问。

## 6　长行的末对移动

只取 原文第 8 节 在长行处实际使用的情形。设路末两点 $a,p$ 的格依次为 $0,1$，$a$ 续段，$p$ 无待接。若同时降低这对数字之后仍合法， [GamePairStep](../lean/YNext/GamePairStep.lean) 的 `Dropped.clear` 证明原 `Clear` 传给新标记。若切口早于 $p$，用同一供应。在 $p$ 切时，供应末点为 $\phi(a)$，对该点单独用末点提高引理即可。[GameIncoming](../lean/YNext/GameIncoming.lean) 核验了所有可能插入 $a$ 以前的点及其待接要求。

当该对的段号和数字都为 $\Omega$， [GameHorizontal](../lean/YNext/GameHorizontal.lean) 的 `LastPair.compress` 保证存在可用的共同降低值。再把 $p$ 改为顶数字格 0，得到相应的供应。若 $a$ 开段，则先使用整段反射，再把 $p$ 开为新段。[GameReturn](../lean/YNext/GameReturn.lean) 的 `Clear.long_return` 合并两种情形。在 $a$ 以前的所有实点标签完全保留。

以上水平移动只证明了终对的所需方向。这里没有宣称对所有合法末带格式的任意双向替换。这些规则应用到二点、长行、配对短行、增长短行族和阶梯的证明，以及 $02[h]$ 实际序列的读入，见[等式证明](02.md)。
