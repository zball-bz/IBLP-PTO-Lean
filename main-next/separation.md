# 自然数上的分离与实数域良序

记 $K=\mathsf{KP}_\omega+\exists\omega_1$，使用全公式集合归纳。$K^L$ 在 $K$ 上另加 $V=L$。两者的语言与公理见[原始理论](../lean/KPLevels/Theory.lean)。以下的分离允许已有集合参数，输出只是 $\omega$ 的子集。

| 结论 | 入口 |
|---|---|
| $K^L$ 已满足 $\operatorname{Sep}_\omega(\Sigma_1)$ | [`KP.first`](../lean/KPSep/Result.lean) |
| $K$、$K^L$、$K+\operatorname{Sep}_\omega(\Sigma_1)$ 对每份固定递归程序同证良序 | [`same_wo`](../lean/KPLevels/KLower.lean)、[`first_wo`](../lean/KPLevels/FirstSpectrum.lean) |
| $K^L+\operatorname{Sep}_\omega(\Delta_2)$ 中，第一不可数序数的任意已有子域线序有序数排名，当且仅当没有内部下降列 | [`exact_of_constructible`](../lean/KPLevels/Result.lean) |
| 不加 $V=L$ 时，同一分离条件足够恢复内部 $L$ 的相应结论 | [Return](../lean/KPLevels/Return.lean) |
| 任意实数域良序递归的可证良序句可逐程序传给 $K+\operatorname{Sep}_\omega(\Delta_2)$ | [`real_to_delta`](../lean/KPLevels/RealUpper.lean) |

这里的 $\Delta_2$ 指两条严格 $\Sigma_2$ 公式在全部自然数上互补时的条件分离。它允许参数。严格 $\Sigma_2$ 按 $\exists u\,\forall v\,\delta$ 解释，$\delta$ 有界，见[前束形式](../lean/KPSep/Result.lean)。证明以任意模型为对象，数域和序数域都可能从外部看来不良基。

## 第一层怎样取得共同界

给定有界矩阵 $\delta(n,y)$，把 $n$ 首次在某层看见见证的层号称为它的出现阶段。同一阶段可能新增多个 $n$，只选其中最小的作标号。[Stages](../lean/KPLevels/Stages.lean) 从可构性和实际满足表取得每个层的存在性及唯一性。[Appearance](../lean/KPSep/Appearance.lean) 证明出现与首次出现都能用互补的 $\Sigma_1$ 描述。核对所有更早阶段的步骤要用收集。

若带标号的阶段没有集合界，则其按序数次序排列的类包含任意指定序数长度的初段。[Enumerate](../lean/KPSep/Enumerate.lean) 在模型内沿序数归纳。每个已排好的点有唯一序位，反过来同一序位也只能有一个点。对已知存在的较短序位，收集相应的点及其证书，在集合之外选第一个新点，就得到下个初段。取所需长度为第一不可数序数，各点的不同标号便给出到 $\omega$ 的单射，矛盾。

现在把标记阶段放在一个集合内即可。[Projection](../lean/KPSep/Projection.lean) 和 [First](../lean/KPSep/First.lean) 用有界量化配合 $\Delta_1$ 分离，得到所有满足原存在式的 $n$。这项证明还适用于有统一可核验层表且存在更大基数的其他序数域。

## 第二层怎样把坏点变成下降列

在给定线序中，若点 $x$ 以前的严格初段与某个已有的序数同构，就称 $x$ 为好点。好点的断言有 $\Sigma_1$ 形式。[Unique](../lean/KPSep/Unique.lean) 排除了同一初段有两份不同序型的情形。[Collect](../lean/KPSep/Collect.lean) 收集所有前驱的同构，将每个前驱送到它自己以前的初段序型。若前驱全好，$x$ 也好。对全部点应用同一论证可得整序的排名。

因此无排名时有坏点，每个坏点也有坏前驱。按背景的序数顺序选第一个坏点，逐次选第一个坏前驱。负面条件是没有排名，正面条件是所有排在候选前面的合格点都有排名。这些正面证书可以用收集打包。[Process](../lean/KPSep/Process.lean)、[Values](../lean/KPSep/Values.lean) 和 [Bad](../lean/KPSep/Bad.lean) 证明对每个内部自然数 $n$，有限计算到 $n$ 的值唯一且有严格两块前束描述。

最后一步才用到第二层的分离。由[实数命名](../lean/KPLevels/Names.lean)，第一不可数序数的每个位置都有可将它与其他位置区分开的实数码。对“第 $n$ 个值的第 $k$ 位为一”和“该位为零”分别写存在证书。由值的全域性和唯一性，两条定义在自然数对上互补。用[内部数对枚举](../lean/KPSep/Pairing.lean)把全部位收成一个实数，再按给定命名关系取回原来的函数图。由此得到[下降列或排名](../lean/KPSep/RankOrFall.lean)。

## 对证明论强度的含义

第一级分离在 $K^L$ 中已经可证。在 $K$ 上的逐程序保守性来自内部 $L$ 与排名转移。后一个结论本身不表示 $K$ 证明每一条带参分离实例。

第二级分离对排名问题的效力有独立证明。这里给出的实数域递归比较是包含关系，严格性仍须另外验证。固定按全体可数序数计时的 $S_0$ 和允许任意实数子域线序的 $R_{\rm real}$ 也要区分，见[位置与程序比较](../z3-next/kp.md)。
