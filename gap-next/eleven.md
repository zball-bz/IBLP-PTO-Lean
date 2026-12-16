# 17 处的精确结构分界

令 $S=(1,3,4,2,5,8,10,4,9,14,17,10)$，$S_{11}$ 为其前 11 项。用零起始列号、低高两带的三角分数 $D_0,D_1$，记低高度为 $h_p=D_0(p,p)$。沿用[七项证明](seven.md)的术语，$a\to t$ 表示 $t>a$ 且 $D_1(a,t)>0$。

称 $(z,x,p)$ 为例外，如果有 $a<t<z$ 满足 $a\to t,a\to z,D_0(t,z)>0$，同时
$$
 p\le z<x,\qquad D_0(z,x)>0,\qquad D_0(p,x)>1.
$$
这是[十项证明](ten.md)里的例外。本文称 $p$ 为例外根，$D_0(p,x)$ 为相应分数。根高与分数可能不同。

## 首次出现高度大于 2 的根

[ShutterDescent.before](../lean/GapNext/ShutterDescent.lean) 与 [ShutterLast.first](../lean/GapNext/ShutterLast.lean) 证明以下两点。

* 对任意原生可生成词 $w$，若 $\rho(w)<\rho(S_{11})$，则 $w$ 的所有例外根都满足 $h_p=2$。此时相应分数必为 2。
* 在 $S_{11}$ 自身已有 $(z,x,p)=(9,10,7)$，其中 $h_7=3$，而 $D_0(7,10)=2$。所以按原生字典序，$S_{11}$ 是出现高度大于 2 的例外根的**最小**表达式。

还有一个可用于分解的结论。对第一点中的任意 $w$，任取若干高度至少为 3 的列，按原顺序只保留这些列，分数仍取原位置的读数。所得表一定符合七项证明的全部条件，其局部计时小于六列公平序中首个非零点以前的序型。见 [ShutterProjection](../lean/GapNext/ShutterProjection.lean)。这是对子表的界。复制时删去的列也可能参与付款，因此尚不能直接用来估计整词。

### 证明如何跨过每次准备

从 $S_{11}$ 展开，真正付款是第 7 列付第二低行。首七列保留，从第 7 列开始由任意多个三列组组成。各组高度为 $3,4,4$，组头对另两列上带相连，后两列有分数 1 的低边。不同组之间的所有低边分数为 1。第 3 列向后续每列的低带分数都是 2。由原生数值山求得这些等式，见 [ShutterNative](../lean/GapNext/ShutterNative.lean) 至 [ShutterArms](../lean/GapNext/ShutterArms.lean)。

在[核心条件](../lean/GapNext/TwinLaw.lean)上加三条限制。

1. 给定 $p<t<y$，若 $D_0(p,y)>1$ 且 $D_0(t,y)>0$，则 $D_0(p,t)>1$。
2. 每个例外根 $p$ 高度为 2。
3. 对每个例外 $(z,x,p)$，有 $p<b\le x$，使 $p$ 的上带不能连到 $b$ 及以后。若 $p<i<b\le y$ 且 $D_0(i,y)>0$，须有 $y=b,\ D_0(i,y)\le1,\ h_y>2$。

每个基本列项满足三条，第三条统一取 $b=6$。第一条直接按接缝读数的取小公式传递，见 [ShutterGate](../lean/GapNext/ShutterGate.lean) 和 [ShutterSorted](../lean/GapNext/ShutterSorted.lean)。第三条禁止付款列落在 $p,b$ 之间。若付款到 $b$，那些中间列只能付第一低行，而这个动作要求 $h_b=2$。该限制还能阻止 $p$ 作为上带付款列被升高。见 [ShutterDoor](../lean/GapNext/ShutterDoor.lean) 和 [ShutterLid](../lean/GapNext/ShutterLid.lean)。

最后核对新出现的例外。若一对兄弟的后者 $z$ 在此次复制块内，左份 $z$ 要用低边跨过接缝，它与本次付款列 $c$、原末列 $u$ 自己就构成旧例外 $(z,u,c)$。于是 $h_c=2$，这次付款恰在第二低行，跨接缝的低边至多一行。更早的 $p<c$ 也不能成为这个跨缝三元组的例外根，否则由第一条会有 $D_0(p,c)>1$，违反 $D_0(p,c)<h_c$。其余情况同样逐项回溯。每个例外要么留在旧初段，要么是完整移动的一份。见 [ShutterRoute](../lean/GapNext/ShutterRoute.lean)。结合真截尾、三角表读数的一致性和上游原生字典序与实际下降的等价，得到首次出现结论。

## 上移两项已经没有统一上界

取 $U=(S_{11},9,14)$。它是 $S$ 的复制数为 1 的基本列项的前 13 列，且 $\rho(U)<\rho(S)$。

[ShutterTower.towers](../lean/GapNext/ShutterTower.lean) 给出下述加强。任取自然数 $n$，存在同一原生词 $w$、同一对 $z,x$ 和严格递增的列号 $p_0,\ldots,p_n$，使
$$
\begin{aligned}
 \rho(S_{11})&<\rho(w)<\rho(U),\\
 (z,x,p_i)&\text{ 都是例外},\\
 D_0(p_i,x)&=h_{p_i}=3+i,\\
 D_0(p_i,p_j)&=3+i\quad(i\le j\le n).
\end{aligned}
$$
因此不论把例外分数的常数界设成多大，即使只处理 $U$ 以下的词也不够。

具体构造如下。$U$ 在第 7 列付上带，产生宽 5 的重复组。令 $q_i=7+5i$。从零编号的第 $i$ 组中，$h_{q_i}=3+i$，$q_i$ 的两个上带子列在 $q_i+1,q_i+2$。第 $q_i+3$ 列高度仍为 3，从 $q_i$ 到它的分数仍为 2。另有 $D_0(q_i,q_{i+1})=3+i$，故用低行分数的传递条件可得所有更远的整高连接。见 [ShutterUnit](../lean/GapNext/ShutterUnit.lean) 与 [ShutterLadder](../lean/GapNext/ShutterLadder.lean)。

取复制数 $m=n+1$，截到 $q_m+3$ 列末。它的低带对角为 3，上带对角为 1，两个邻列对它的低边都只付一行。因此算法确实查到 $q_m$ 的第二低行。再展开一次，复制数取 1，新的 $q_m+3$ 列是右移的 $q_m$。取 $z=q_m+2,x=q_m+3,p_i=q_i$。$z$ 跨过接缝仍有第一低行，而每个 $p_i$ 对新 $x$ 保留全部旧高度。该步没有把抽象表中的任意合法收费当作原生操作。见 [ShutterDebt](../lean/GapNext/ShutterDebt.lean)、[ShutterWake](../lean/GapNext/ShutterWake.lean) 与 [ShutterBurst](../lean/GapNext/ShutterBurst.lean)。

本页给出两道结构分界，尚未决定 $\rho(S_{11})$ 或 $\rho(S)$ 与 $|W_0|$ 的比较。

## 复核

按 [20 个模块的次序](shutter.modules) 与七项、十项、16 词和[统一反射](upper.md)的模块联用。Lean 4.33.1 关闭隐式变量并把警告视为错误。本线 328 个模块联合重放，5,738 项声明，零跳过。上述主定理的公理报告至多包含 propext、Classical.choice、Quot.sound。
