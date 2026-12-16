# 原生七项词严格早于弱递归

沿用[严格根](strict-roots.md)的 $W_0,O_2,J_m,X_m$ 及低、上两带的记法。令 $x_i$ 为五列初表在公平序 $X_5$ 中的第 $i$ 个点，从零起编号。用 $d(x)$ 记 $X_5$ 中 $x$ 严格以前的序型。

[七项定理](../lean/GapNext/TwinResult.lean)在 Lean 中给出
$$
\begin{aligned}
\rho(1,3,4,2,5,8)
  &<\rho(1,3,4,2,5,8,10)\\
  &\le d(x_1)<J_7<|W_0|=|O_2|.
\end{aligned}
$$

因此七项词 $B=(1,3,4,2,5,8,10)$ 已排除为弱递归的定值。这里尚未把 $|W_0|$ 放在十二项词的任何一边。

## 基本列的几何

记 $h_x=D_0(x,x)$，$x<y$ 时以 $x\to y$ 表示 $D_1(x,y)>0$。第 $m$ 个基本列项在前三列后有 $m+1$ 组三列。每组取列号 $a=3+3i,t=a+1,z=a+2$。上下两行分别记录低带的三角表与全部上带正边。

$$
\begin{array}{c|ccc|c}
 &a&t&z&\text{上带入边}\\\hline
a&2&&&\\
t&2&3&&a\to t\\
z&2&1&3&a\to z
\end{array}
$$

不同组三列之间的每一条低边分数都是 1。前三列有上边 $0\to1$，且 $0$ 在低带连到所有其他列，$1,2$ 在低带接触不到后面的组。见 [TwinNative](../lean/GapNext/TwinNative.lean) 至 [TwinSeven](../lean/GapNext/TwinSeven.lean)。这些计算通过原生展开山对任意 $m$ 完成。

上带在 $z$ 收费时，左份 $t$ 仍可用第一低行连到右边。以后若在 $t$ 付第一低行，就会把 $t$ 自己复制到多处，而这些复制件都有来自 $a$ 的上边。六项词使用的接缝隔断因而不足。

## 真后代子表

若 $a\to t,a\to z,t<z$ 且 $D_0(t,z)>0$，称 $(a,t,z)$ 为一对有低边的兄弟，$z$ 为后者。一般表里同一主列可能有很多个上带子列，术语“后者”只要求存在这样一对。

[TwinLaw](../lean/GapNext/TwinLaw.lean) 的条件包括下列各条。

* 正低边的终点对固定起点构成区间。上边 $a\to y$ 的分数为 1，$h_y=h_a+1$，$y$ 的外出低边至多一行。
* 若 $a\to y$ 且 $a<t<y$ 有 $D_0(t,y)>0$，则 $a\to t$，$h_a>1$，而 $a$ 与 $t$ 之间没有任何列可用低边到达 $t$。因此 $t$ 唯一。高度为 1 的主列另保留六项词的两条限制。
* 每个后者 $z$ 的真低后代 $x$，即 $z<x$ 且 $D_0(z,x)>0$ 的列，都满足 $D_0(p,x)\le1$ 对所有 $p\le z$ 成立。

[TwinShape](../lean/GapNext/TwinShape.lean) 证明每次付款到末列的准备都保持这些条件。把 $z$ 的真后代区间单独读成一张表，起点改为零。对这些表给定一个在准备时不涨、真截短时严格下降的序数秩，记当前读数为 $b_z$。在向末列 $u$ 付款、付款列为 $c$ 的准备中有三种情形。

1. $z<c$ 时，付款或在区间外，或把区间本身作了同样的一次准备。区间外的付款不改变子表。
2. $c\le z$ 时，移到右边的真后代表原样保留。上带收费不会改写这张表的行号，因为真后代对左方只能用第一低行，而本次若牵涉这个后者，付款列低带高度至少为 2。
3. 左边留下的 $z$ 只能保留原表的一个初段。如果 $z=c$，原子表含末列，左份失去它，故 $b_z$ 严格下降。

可逐项复核 [TwinIntervals](../lean/GapNext/TwinIntervals.lean)、[TwinLocal](../lean/GapNext/TwinLocal.lean) 和 [TwinTicks](../lean/GapNext/TwinTicks.lean)。

## 应在何处留多大空位

给 $a\to t$ 的子列分配权重
$$
 M(a,t)=1+\sum_{\substack{t<z,\ a\to z\\D_0(t,z)>0}}\omega^{b_z}.
$$
按列号从小到大作通常的序数加法。若 $z$ 自己付费，左边新增的项 $\omega^{b'_z}$ 满足 $b'_z<b_z$，从而 $\omega^{b'_z}+\omega^{b_z}=\omega^{b_z}$。中间没有该和的其他项，理由是若付款列夹在一对有低边的兄弟之间并且能抵达后者，就违反上面的唯一性。若主列 $a$ 向末列 $z$ 付上带，左份 $t$ 则失去了最后一项 $\omega^{b_z}$，所以 $M(a,t)$ 严格下降。见 [TwinCoins](../lean/GapNext/TwinCoins.lean) 和 [TwinWeights](../lean/GapNext/TwinWeights.lean)。

使用[六项词](strict-roots.md)相同的低行价格规则。对每个满连接 $D_0(a,x)=h_a$，只要求在 $x$ 的第 $h_a$ 行之前留出
$$
 \omega^{M(a,t)}
 \quad\text{对每个}\quad
 a\to t,\quad x\le t\ \text{或}\ D_0(t,x)>0.
$$
所有要求取最大值即可。因此即使 $t$ 自己复制，也不用把重复出现的相同权重相加。[TwinPull](../lean/GapNext/TwinPull.lean) 证明左右两份的各项要求都能由原先的要求覆盖。

在 $a$ 向 $u$ 付上带时，若存在上述唯一的 $t$，取左份的新权重为 $q$，否则取 $q=0$。在移位分支的第 $h_a$ 行插入前一行价格加 $\omega^q$。这严格小于旧的第 $h_a$ 行价格，并在新行以上保留了原本需要的间距。对于从左份 $a$ 越过接缝的满连接，在接缝之后还会提出要求的只能是该 $t$。所以新插入的行也恰有足够的间距。详见 [TwinAccount](../lean/GapNext/TwinAccount.lean)、[TwinRoom](../lean/GapNext/TwinRoom.lean) 与 [TwinPaid](../lean/GapNext/TwinPaid.lean)。

## 所有有限层数共用一个界

取下一级子表的读数上界为 $\lambda<d(x_1)$。则 $M(a,t)<\omega^{\lambda+1}$，初始低行以 $\omega^{\omega^{\lambda+1}}$ 为间距足够。高于所需的一切有限倍的价格和足够多的列点仍能放在 $x_1$ 之前，因为任给 $\delta<d(x_1)$，可在 $x_1$ 之前反射出 $b<p<r<s$，使 $d(b)=\delta$ 且 $R(p,r,s)$。因而此初段对后继及 $\alpha\mapsto\omega^\alpha$ 封闭，也能产生任意有限长度的同价点列。

取所有可行分配的末端点的最小秩。[TwinTransfer](../lean/GapNext/TwinTransfer.lean) 证明此秩仍在准备时不涨、真截短时严格下降。每次这样构造得到一份新秩，它的统一上界仍严格小于 $d(x_1)$。从空定义域起按外部自然数重复。每个后者的真后代表比整表短，所以第 $n+1$ 次时已覆盖宽度 $n$ 的一切合格表。[TwinCeiling](../lean/GapNext/TwinCeiling.lean) 与 [TwinBound](../lean/GapNext/TwinBound.lean) 因此以同一个 $d(x_1)$ 严格界住各个基本列项的原生秩。最后取共尾上确界。

## 复核

接在[前六项的模块](fan.modules)后，按 [33 个新模块](twin.modules)的顺序，以 Lean 4.33.1、`-DautoImplicit=false` 和警告视为错误编译。对本线合计 213 个模块作联合内核重放，共 3,554 个声明，零跳过。上游与相邻工作线的已编译模块作为外部依赖。七项结论的公理报告只含 propext、Classical.choice、Quot.sound。
