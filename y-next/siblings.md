# 同父叶组与弱 $\omega$-Y 的上界

这里的 $F_d$ 是 $01$ 后接 $d$ 条 $(2,3,4,5+j)/2$，$0\le j<d$。$J=030111$。字母 $b_m$ 只表示**弱岩浆、无提取** $\omega$-Y 在种子 $(1,m+2)$ 的严格初段秩。令 $W_d=\operatorname{pto}(\mathrm{Window.single}\ d)$，$G_d$ 表示 Phyrion 现存的 `Original.G d`。用 $R$ 表示原版 iBLP 严格初段秩。

[WeakBounds](../lean/YNext/WeakBounds.lean) 的 `YNext.Omega.F_interval`、`F_strict`、`address_upper` 在 Lean 中证明

$$
\begin{aligned}
R(F_d)&\le W_d\le G_d\le\mu(d+1,7)<b_{d+2},\qquad d>0,\\
R(J)&\le\operatorname{otp}(\omega\text{-Y}_{\rm weak}).
\end{aligned}
$$

$W_d$ 在原始集合语言中的定义见 [Window](../lean/Bridge/Window.lean) 和 [Reflection](../lean/Bridge/Reflection.lean)。$W_d$ 以后的不等式调用 [Bounds](../lean/Tiers/Bounds.lean) 的 `Window.interval`。它同时给出 $b_{d+1}\le W_d$，故单凭以上关系不能推出 $R(F_d)\le b_{d+1}$。

由此 $d=2$ 时有 $R(F_2)\le W_2\le G_2\le\mu(3,7)<b_4$。目标是 $b_3$。在 $d=0,1$ 时已有 $R(F_0)=b_1$、$R(F_1)=b_2$，见 [02](02.md)。

## 一　多坐标递归

对 $F_d[h+2]$ 固定外部自然数 $d>0$、$h\ge0$。旧序数轴的顶端记作 $\Omega$。真实路点按字典序标记为

$$
   (u,k,p,i),\quad u\le\Omega,\quad k\le h+3,\quad
   p\in \bigl([0,u)\cup\{\top\}\bigr)^d_{\uparrow},\quad i=0,1.
$$

用轴顶 $\Omega$ 编码 $\top$。所有真数字都严格小于所在段号 $u$。递归时另准格 2 为界。以 $(k,p)$ 为价格 $A$。铅直变换 $J_\delta$ 改变段号 $\delta\mapsto\Omega$，价格和格完全固定。

[MultiMoment](../lean/YNext/MultiMoment.lean) 至 [MultiRoutes](../lean/YNext/MultiRoutes.lean) 给出了编码、合法性和有界可定义性。新段严格提高段号，取第 0 带全顶价、格 0。续段若取格 0，需要严格增加价格。续段若取格 1，需要前一格为 0 且价格相同。没有按蓝边数量固定带号。

若 $i$ 有热出口，$i$ 和 $p(i)$ 需要同价同格。对实际后继 $j$，若没有开新段，要求

$$
 \forall A'\in\mathcal P_{u(\rho(i))},\quad
 A'<A(\rho(i))\implies A'<A(j).
$$

待接时把右侧的 $j$ 换成上界。新插点取同一段号，价格与格抄自 $\rho$ 段的对应点。插入间隔内允许有蓝点。[MultiWithin](../lean/YNext/MultiWithin.lean) 用终点格为 0 推出每个内部点的价格严格小于终点价格。再用原段号的合法性，就得到所需的严格界。这一步避免了把两个段号下的允许价格集合误当初段。给定供应时更新唯一，缺乏合法应答仍算失败。

[MultiRound](../lean/YNext/MultiRound.lean) 在同一 $(u,k,p)$ 内对三格执行三次有限代入。查询严格更早的地址时才使用前面已算出的整行。每个地址可存任意旧集合上的谓词。允许所有形式地址作最终上界，只对首坐标 $<u$ 或为 $\top$ 的地址要求排时，已包括一切真实切口。全地址归纳另由 [MultiMinimum](../lean/YNext/MultiMinimum.lean) 和 [MultiInduction](../lean/YNext/MultiInduction.lean) 逐坐标取内部最小值证明。

[MultiGraphs](../lean/YNext/MultiGraphs.lean) 至 [MultiSolve](../lean/YNext/MultiSolve.lean) 将以上递归编译到 [Tiers](../lean/Tiers/Position.lean) 的时钟。小段号、有限带和第一坐标压入同一小序数。顶段号每带用一张 $d$ 维窗口。每刻取累计旧图，在其后两层构造正确初段。窗口数可随 $h$ 变化，窗口维度始终是 $d$。`game_exists` 对每个合格模型给出完整 $\Gamma$ 表，未对该模型的真实序数轴假定外部良基。

## 二　两次反射

[MultiVertical](../lean/YNext/MultiVertical.lean) 和 [MultiReflect](../lean/YNext/MultiReflect.lean) 给出整段变换和保留指定字段的反射。当某路段上移或下移时，热出口指向的 $\rho$ 总在严格更早的段。该段号固定，因而上述价格合法域仍相同。

[MultiPrice](../lean/YNext/MultiPrice.lean) 的 `Reserve.next` 给定旧价格 $A$ 和比所有真数字高的闭合高度 $\delta$，将第一个 $\top$ 改成 $\delta$，得到 $A'<A$。任何用 $<\delta$ 的数字与 $\top$ 写成的先前价格依然严格早于 $A'$。这里用到键的非降性，若先前价格也在这一位取顶，便不可能在更靠后的位置首次变小。

末对的同时降价由 [MultiHorizontal](../lean/YNext/MultiHorizontal.lean) 的 `LastPair.compress` 证明。单个冷格 0 末点的降价由 [MultiSoloStep](../lean/YNext/MultiSoloStep.lean) 的 `Single.compress` 证明。后一种尤其重要。若已有某处真数字等于 $\delta$，先用 [MultiSoloFields](../lean/YNext/MultiSoloFields.lean) 的 `Locked.reselect` 保留一份指定的小字段，重选整张低标记表。然后才对重选出的末点使用降价。整个过程严格保留数码表，非指定的价格可以改变。

## 三　同父叶组

给定最后两点 $a,p$ 在同一顶段号，标记为 $(A,0),(A,1)$ 且末点冷。接入长行 $H=(a,p,H)/1$ 和 $j$ 条 $(a,p,H,v)/2$。仅将 $H$ 放在新可见路上，所有行都写入原物理表。$j>0$ 时 $a$ 必为续段。在 $A$ 有至少 $j+1$ 个顶坐标时，$H$ 可以取任意合法的严格较高价格，出口用格 0。

1. [LeafPlain](../lean/YNext/LeafPlain.lean) 的 `copy_leaf` 用原版 `gap` 证明每片叶子复制后恰占一个位置。原因是复制的 $H$ 的父点即复制的 $p$，两者之间没有严格内部点。
2. [LeafTransfer](../lean/YNext/LeafTransfer.lean) 的 `copied`、`cluster_step` 验证真实试验将整组送到同形组。切点可以恰在长行 $H$。新组之前的前缀此时由供应本身给出。可见路径上不能在叶子处切。
3. [LeafSupply](../lean/YNext/LeafSupply.lean) 的 `Plant.supply` 证明用末叶作控制时，上一整块已是合法物理供应。唯一要移动的源点是 $a$，其像是该块的 $H$。从 $a$ 进入 $p$ 的蓝边使 $a$ 冷，无需在此处增加待接热链。
4. 按 $j$ 归纳。无叶时，降末对到 $A'$，再把 $p$ 升为 $A$ 格 0，就能逐块读长行。有叶时，先降末对到 $A'$，用归纳假设接入长行和前 $j-1$ 片叶子，令 $H$ 取价格 $A$。每次为最后一片叶子提供前一整块时，[MultiLeafCall](../lean/YNext/MultiLeafCall.lean) 固定原 $a$ 以前的标记和 $\phi(a)$ 的高价格，重选低见证，再仅把末点 $\phi(a)$ 改到 $A'$。由此得到全部实际一步结果。
5. [MultiSiblings](../lean/YNext/MultiSiblings.lean) 的 `read_siblings` 和 `Clear.visible` 完成任意固定叶数的证明。这里的 $j$ 是叶数，键长是 $j+1$，没有丢失长行本身消耗的一个坐标。

## 四　真实地址和良序证明

从首二行开始，每一步接入一整座 A 阶梯，再以同父叶组收尾。可见末点固定为长行的地址，**当叶数非零时并不是图的总行数**。[LongShape](../lean/YNext/LongShape.lean) 和 [LongStair](../lean/YNext/LongStair.lean) 结合原版的裸复制和阶梯计算，得到 $F_d[h+2]$ 恰含上述 $h+2$ 个完整块，第一块已经读到 $F_{d-1}$。每个块有 $d-1$ 片叶子，末价换到下一带。[MultiFitted](../lean/YNext/MultiFitted.lean) 的 `read_F` 在实际模型内读完整张表。

[MultiUpper](../lean/YNext/MultiUpper.lean) 的 `Prices.witness` 和 [WeakBounds](../lean/YNext/WeakBounds.lean) 的 `F_program` 对每个 $d>0,h\ge0$ 构造一个 `NoSearch` 比较程序，给出 `Window.single d` 内的良序证明以及严格下界 $R(F_d[h+2])<\operatorname{otp}(P)$。算术真理仅用在中间检验，最终在读出证明时已消去。先对 $h$ 取上确界，再由 $J$ 的真实基本列对 $d$ 取上确界，就得到开头的两条上界。

## 五　复核记录

以 `--module YNext.WeakBounds --module YNext.IntegerBands --module YNext.ExactRead --module YNext.OneYPositions --with-upstream` 运行 [verify2.py](../lean/verify2.py)，Lean 4.33.1 重编译并重放通过。本次本地依赖闭包有 1091 模块、26579 条不同声明，合入固定上游后有 3101 模块、77832 条不同声明。`Replay` 分别跳过 103 和 287 项编译器的 `unsafe` 或 `partial` 分支。本次本地源码摘要为 `1ac3796f58286b0b1125dcb0fb7b8dd49174d09cb5f4919b9baff505bf68cfd9`。这个快照覆盖全部同父叶组上界。
