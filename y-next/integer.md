# 1-Y 全部有限整数点在 iBLP 中的等式

令 $P_1=01$，对 $n\ge2$ 令 $P_n=02[n]$。这里 $02[n]$ 表示在 $02$ 上再做一次指标 $n$ 的原版操作。$P_2$ 的实际地址是 $022$。基准对象仍取严格初段，不额外添最大元。

[主定理](../lean/YNext/BandsExact.lean) `YNext.band_exact`、`YNext.integer` 和 [直接地址版](../lean/YNext/IntegerBands.lean) `YNext.Calibration.cuts` 证明

$$
\boxed{\quad R(P_n)=\rho_{1\text{-Y}}(1,n+2)
=\operatorname{pto}(\mathrm{Bare.minus}\ n)
=\operatorname{pto}(\mathrm{Bare.plus}\ n),\quad n\ge1.\quad}
$$

这里 `Bare.minus` 和 `Bare.plus` 是 [WO-PTO-Lean 在 b4dc246 上的原定义](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/BareGap/Theory.lean)。外部整数 $n$ 数的是截止点的总块数。这一等式已消除原纸面整数点公式中两条 iBLP 不等式对纸面几何的依赖。

## 编号与系统

| iBLP | 1-Y | 弱岩浆、无提取 $\omega$-Y |
|---|---|---|
| $01$ | $(1,3)$ | $(1,3)$ |
| $022$ | $(1,4)$ | 严格低于 $(1,4)$ |
| $023$ | $(1,5)$ | 严格低于 $(1,4)$ |
| $02[n]$，$n\ge2$ | $(1,n+2)$ | 严格低于 $(1,4)$ |
| $02$ | 整个标准生成域的序型 | $(1,4)$ |

特别地，两个系统即使印出同一对数字 $(1,n+2)$，$n\ge2$ 时前者的秩也严格小于后者。$R(02)$ 的校准见[总等式](02.md)。`YNext.Calibration.lifted_equal` 证明已有可执行译法在这些整数点逐个保持真实秩，且反向输入 $P_n$ 恰好得到原词。

## 上界证明

下界的有限列模拟见 [1Y-lower](1Y-lower.md)。下面仅写出上界中比[总等式证明](02.md)更紧的部分。为方便对应源码，令 $d=n-1$，则 $P_n=X_d$。对每个外部固定的 $h\ge0$，证明

$$
 R(P_n[h+2])<\rho_{1\text{-Y}}(1,n+2).
$$

再由原操作在正切点处的共尾性取上确界。这一步允许对各个 $h$ 选择不同长度的有限公式。它无需在同一个截断理论中证明对所有内部 $h$ 的统一良序反射。

### 一　旧段不占额外的整段时钟

[模型](../lean/YNext/BarePort.lean) 的旧载体 $A$ 有内部高度 $\Omega$。所有段号 $b<\Omega$ 的递归都可在 $A$ 内求解。证明所用外层语言在旧参量上只含旧常量、$A$、$\Omega$ 和 $\Omega+1$。对一个有界量词分解它的取值，除旧对象外只有 $\Omega$ 本身可能作为取值出现。旧对象属于 $\Omega$ 恰好是它在旧域中为序数。[TightTranslate](../lean/YNext/TightTranslate.lean) 和 [TightReplace](../lean/YNext/TightReplace.lean) 以此逐式翻译出旧域的纯成员公式，取得旧域中的分离和替换。

给定旧段号 $b$，把所有自然数和所有 $\le b$ 的序数放进一份旧集合，再对有序对和添入一个元素的操作取内部有限闭包。[TightLayers](../lean/YNext/TightLayers.lean) 逐个自然数长度建立层，再用替换收成一份集合。[TightBundle](../lean/YNext/TightBundle.lean) 证明它容纳所有合格标记，含非标准长度的稀疏数组。没有使用幂集。

在这些有界输入上，把一份旧的正确初段解存成正答案的集合。以存在这种解作为查询。按旧四元组时间作内部归纳，所有较早时间的解已相容，故可把查询结果代入当前公式，并用上述旧集合上的分离一次写成新的正确初段。[TightOld](../lean/YNext/TightOld.lean) 的 `old_game` 给出了所有 $b<\Omega$ 的统一答案。

### 二　只用 $n-1$ 张整轴

时间记为 $(b,k,a,i)$，$k=0,\ldots,n$，$a\le b$，$i=0,1,2$。在 $b=\Omega$ 时，第 0 带从全顶开始。沿可见路在带号仍为 0 的前提下只有相同数字的格 1 可继续。因而实际路点中没有第 0 带且数字低于 $\Omega$ 的切口。

对 $k=0,\ldots,n-2$，把第 $k$ 带顶数字的三个格放在一张旧轴最初的三刻，再把第 $k+1$ 带的全部非顶数字排在该轴余下的位置。内部的序数三角排名保证字典次序严格保持。[TightTicks](../lean/YNext/TightTicks.lean) 和 [TightActive](../lean/YNext/TightActive.lean) 把这些问题编到 $n-1$ 张整轴上。第 $n-1$ 带末端的三个格和第 $n$ 带的有限多个数字另以有限式逐个代入。

取最终界 $H=(\Omega,n,h+1,2)$。[TightGuard](../lean/YNext/TightGuard.lean) 的 `limited_game` 从 `Bare.Global` 的 $n$ 块得到统一表
$$
 R_U(s)\ \Longleftrightarrow\
 \operatorname{Under}(U,s)\land\operatorname{Clear}_R(s)
 \land\operatorname{Under}(H,s).
$$
其中 `Under` 对实际路点取严格界，对待接义务取允许等号的界。只有实际切口需要递归答案，且整条历史都保持两个界。

[LimitedVertical](../lean/YNext/LimitedVertical.lean) 给出的准确反射式为
$$
 R_{JU}(Js)\iff R_U(s)\land\operatorname{Under}(H,Js)
$$
其前提是 $U$ 的段号不大于闭合高度。后续投影可重用同一份供应。配对行只需它的切点像价在界内。增长族只需末中央点的像价在界内。[LimitedHeat](../lean/YNext/LimitedHeat.lean) 接完任意增长族，[LimitedStair](../lean/YNext/LimitedStair.lean) 开阶梯时所有切点都在旧末点以前，[LimitedSeal](../lean/YNext/LimitedSeal.lean) 可以在任一许可数字上封住。至此已够读到最后一带的起点，给它取数字 0。

### 三　每多一座阶梯只增加一个有限数字

固定原控制长行的数码表。第 0 个前缀是删去这条长行后露出的整座阶梯。设前 $j$ 个完整块已读完，当前末点取 $(\Omega,n,j,1)$。把它改为 $(\Omega,n,j+1,0)$，用末点投影保留 `Clear`。改过出口的数码表恰好是下一块要用的三点行供应。

这里有一个简化。[LimitedCopies](../lean/YNext/LimitedCopies.lean) 的 `repeat_stair` 只用数码层的实际 `Step` 证明再接一座阶梯就是下一完整块。因为切点恰等于原前缀下一行，供应自身就给出所需 `Receipt`。原切点以下所有格 1 的位置都早于控制最小点，故它们没有间隔增长。于是 `Survey.moved` 给出新完整阶梯，`Survey.step` 确认真实输出。新阶梯上的 `Clear` 另由封座定理取得，末点用 $(\Omega,n,j+1,1)$。这允许改变旧段的最后数字，同时仍逐块核对原展开。

[LimitedRead](../lean/YNext/LimitedRead.lean) 完成 $j=0,\dots,h+1$ 的归纳。$h+1$ 个原完整块恰为 $P_n[h+2]$。每一次都在 $H$ 以下。[BandsExact](../lean/YNext/BandsExact.lean) 的 `band_child` 用已有的语义上界接口把它变成严格的秩不等式，至此逐个取上确界即得等式。

### 四　保留比较程序的版本

[IntegerBands](../lean/YNext/IntegerBands.lean) 的 `child_program` 对每个实际子项给出一个 `NoSearch` 比较程序 $P$，其完整良序在原全局 Bare 截断中可证，并满足
$$
 R(P_n[h+2])<\operatorname{otp}(P)<R(P_n).
$$
于是 `integer_covered` 还给出这些具体证明实例的共尾性。这里比较的是良序证明的序型和它们的上确界。对未明确编码的实数间隙公理，仍须另证其翻译。

### 五　精确的可计算互译范围

[ExactTail](../lean/YNext/ExactTail.lean) 证明任意已经等秩的一对，都能同步执行任意多个后继。源词末尾添一个 1。目标图若有 $N$ 行，就在末尾添一条 $(0,N+1)/1$。证明先在 $02$ 以下取秩为后继的图。切点为正会使其秩为极限，因此该图必以切点 0 结尾。由原版行形定理知末行唯一，删去它也必回到原图。

[ExactRead](../lean/YNext/ExactRead.lean) 的 `YNext.Book.Fixed.readWord` 和 `readDiagram` 是这两种语法之间的可执行互逆。输入在
$$
 (1,n+2){}^\frown 1^j \quad\longleftrightarrow\quad
 P_n\text{ 后接 }j\text{ 条上述后继行},\qquad n\ge1,\quad j\ge0
$$
范围外时返回空结果。反查的搜索有明确界，基准图的行数是 $n(n+1)+2$。两个方向都保持秩，且定义域可判定。运行 [integers.lean](integers.lean) 已核验 $(1,3)$ 到 $(1,6)$ 这四个整数点及各自添三个 1 的版本。前四点分别有 4、8、14、22 行。

`YNext.Book.Fixed.changed` 还证明，在每个整数点后只添一个 1，[原先全域译法](embedding.md) 译出的秩就已经严格大于正确值。全段等式给出唯一的等秩同构。要在任意语法输入上计算这个同构，还需要新的构造。原先的全域反查依旧计算最小覆盖词，新方法只在上述子域给出等秩保证。

### 六　复核记录

用 [verify2.py](../lean/verify2.py) 取 `--module YNext.BandsExact --module YNext.OneYPositions --with-upstream`，对固定快照重编译并联合交给内核重放。2026 年 12 月 16 日 UTC 的这次检查通过。Lean 版本 4.33.1。本地依赖闭包共 961 模块，24007 条不同声明，合入上游后为 2971 模块，75260 条不同声明。`Replay` 分别跳过 92 和 276 条 `unsafe` 或 `partial` 生成项。该快照的本地源码摘要为 `7a1f09dcfd82f50d0e57ea5a13040412e3a124c9cca58606f621e0333510c846`。这两个入口覆盖整数等式及总等式。直接地址表述及有限尾程序可分别追加 `--module YNext.IntegerBands` 和 `--module YNext.ExactRead`。
