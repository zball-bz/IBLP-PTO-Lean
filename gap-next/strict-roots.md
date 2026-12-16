# 从两块开放理论到原生 1‑Y 前六项

沿用[弱递归](weak.md)的 $W_0$、$O_2$ 和良序指标。令 $\rho(s)$ 为原生 1‑Y 可生成表达式按字典序排列时，严格位于 $s$ 之前的表达式的序型。以下均为经过 Lean 核验的结果。

$$
\begin{aligned}
 \rho(1,3)&<\rho(1,3,4)<\rho(1,3,4,2,5)\\
 &<\rho(1,3,4,2,5,8)\le |X_{5,<x_3}|<J_7< |W_0|=|O_2|,\\
 |\mathrm{TBMS}|&<J_7,\qquad \sup_m J_m\le |W_0|.
\end{aligned}
$$

这里的 $J_m$ 只在本文表示下面定义的具体秩。两行没有比较 TBMS 和六项词。七项词 $B=(1,3,4,2,5,8,10)$ 及十二项词 $S=(1,3,4,2,5,8,10,4,9,14,17,10)$ 暂未由这些不等式确定。

## 为什么开放理论足以提供严格较早的根

在宽度 $m$ 的初始表中，动态带的对角项为 $D(x,x)=x+1$，非对角项为 $D(x,y)=x$（$x<y$），另一带只有值为 1 的对角项。因而每条初始收费边的根 $p$ 都满足 $p<x<y$。采用 Carry 的单带自由复制 `Relax.step 1`，一轮允许任意有限次准备再作一次真截短。$J_m$ 是该关系在此初表的秩。见 [JState](../lean/GapNext/JState.lean)。

对任意给定的旧根 $q<a$，第二块只需取算到 $q$ 的局部图。历史的唯一性使两张局部表在共同旧根、共同目标和顶端目标处都有相同的答案。给定旧界 $z<a$，在表上作闭包得到 $y>\max(q,z)$，使 $q$ 可用于从 $y$ 到顶端的收费，并使先前已覆盖的更低根收费在 $y$ 处仍然成立。见 [Protected](../lean/GapNext/Protected.lean)、[InitialPairs](../lean/GapNext/InitialPairs.lean)。将这一步在元理论中重复固定的有限次数，得到递增点列，满足每个 $i<j<l$ 都有 $R(x_i,x_j,x_l)$。不要求一张表同时处理所有可能的根。

[RootSetup](../lean/GapNext/RootSetup.lean) 将这串初值放到实际账本。[JTree](../lean/GapNext/JTree.lean) 至 [JOpen](../lean/GapNext/JOpen.lean) 记录有限脚本，构造本原递归比较的 Kleene–Brouwer 树，证明它的良基性并转去辅助的算术真理前提。[JBound](../lean/GapNext/JBound.lean) 的 `Spines.witness m` 逐个 $m$ 给出 $W_0$ 证明良序的程序 $Q_m$，且 $J_m<\mathrm{otp}(Q_m)$。这里没有推出 $W_0$ 证明全部 $m$ 的统一良基性。

## 有限反射及 TBMS

从同一初表公平调度所有收费请求，保留每个旧点的名字。得线性良序 $X_m$。[DynamicFlag](../lean/GapNext/DynamicFlag.lean) 至 [DynamicWell](../lean/GapNext/DynamicWell.lean) 将全部点和价格右移一列，另添一列作指定点的标记。向左一步时，可先等待调度到相应阶段，再用一次真截短。这样 $X_m$ 中每个初始点前的序型至多 $J_{m+2}$。

[DynamicPartial](../lean/GapNext/DynamicPartial.lean) 给出便于使用的形式。在 $R(p,c,u)$ 处，取任意位于 $u$ 之前且包含 $c$ 的有限支持。有严格保序的映射 $g$ 把它送到 $c$ 以前，固定 $c$ 左方，并且
$$
 R(q,x,y)\Rightarrow R(gq,gx,gy),\qquad
 q<p\ \land\ R(q,x,u)\Rightarrow R(gq,gx,c).
$$
第二式的严格不等号是实质限制。由此在五个初始点的第一非零位置之前，固定所有较小价格，对任意较小的自然数域良序构造上游 TBMS 的 `Static`。由相同的反射再把整个结果压回该位置之前。[DynamicClosure](../lean/GapNext/DynamicClosure.lean) 与上游 [TBMS.PTO.least_closed](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/TBMS/PTO.lean) 给出第二行第一式。

## 从原生收费到单动态带

设 $D_0,D_1$ 为数值式的两带几何分数。用 $h_x=D_0(x,x)$，称 $x<y$ 且 $D_1(x,y)>0$ 为上带边。低行上的真收费 $i\le D_0(x,y)$ 一律从 1 开始编号。每列分配一个点 $f_x$，另给低行分配严格递增的序数标号 $t_x(i)$，按左边足够长的初段识别为价格点。上带另用一个高于所有低行的固定价格。每个真收费都要有对应的 $R$。一次准备只反射所需的有限多个点和实际用到的价格，末端截短时由首个删去点严格降低界。

先看 [LeafResult](../lean/GapNext/LeafResult.lean)。三项词 $(1,3,4)$ 的每个基本列项都是 $(1,3,\ldots,3)$。其上带子列与其他子列没有低带接触。用 $\omega^k$ 为尚有 $k$ 个子列的主列预留行间距，能覆盖任意合法准备。[DormantResult](../lean/GapNext/DormantResult.lean) 把这条路线延伸到 $(1,3,4,2,5)$。去掉暂时不会付费的上带边，先走低带。触及末尾三列中的上带边时，债务要么已经消失，要么下一次真实支付只能取宽度一，随即消失。这时把旧前缀冻结，改用孤立子列的秩，再在真前缀重新启动。两个计数的序数乘积由 [DynamicPower](../lean/GapNext/DynamicPower.lean) 控制。

六项词需要更弱的条件。以下描述 [FanRule](../lean/GapNext/FanRule.lean) 的分离条件和 [FanBound](../lean/GapNext/FanBound.lean) 的证明。

1. 每条上带边 $a\to z$ 分数为 1，$h_z=h_a+1$。若 $a<t<z\le b$，则 $D_0(t,b)=0$。允许子列 $z$ 自己对后面的列收费，但最多一行。高度为 1 的主列还有两个限制。它与每个中间列都有上带边，其子列的外出低边只能连到紧邻的、没有外出低边的列。
2. 低行标号只满足 $t_y(i)\le t_x(i)$（$i\le D_0(x,y)$），只有在 $i<h_x$ 才要求相等。上带在 $c$ 付费时设 $d=h_c$。新复制到左边的块保持全部标号不变。对向右移动的满分支，在第 $d$ 行插入 $t_x(d-1)+1$，原第 $d$ 行以后的标号整体上移。这避免了把同一行所有列绑死。原第 $d$ 行的费用仍可从原来收费的那条边读出。
3. 对满连接 $a\to x$，若有 $a<b\le x$ 使 $a$ 的上带边和从 $a<t<b$ 出发的低边都不能越过 $b$，就不用在 $x$ 的 $h_a$ 行前预留空位。否则预留 $\omega$。已有的隔断对两份复制都保留。每次上带插入都在接缝处产生一个这样的隔断，故新插入的行无需再次预留。上一行间距由 $1+\omega=\omega$ 保留。见 [FanStops](../lean/GapNext/FanStops.lean)、[FanOpen](../lean/GapNext/FanOpen.lean)、[FanRoom](../lean/GapNext/FanRoom.lean)。
4. 低带支付时，跨接缝的收费严格低于付款列的支付行，故正好落在要求标号相等的范围。上带支付时，能跨接缝的复制块内发送列只能是付款列自身。于是可以保留这一列原来的第 $d$ 行价格，利用移位后仍在的真边作传递。见 [FanSeam](../lean/GapNext/FanSeam.lean)、[FanEdges](../lean/GapNext/FanEdges.lean)。
5. 这里只需模拟真正以末列为目标的准备。它们的完整数值式证书在 [DormantFire](../lean/GapNext/DormantFire.lean)。$X_5$ 的第一非零点前可容纳所有初始标号 $\omega i$。在第三个非零点前可生成任意长、具有所有这些低价和高价接触的初始点列。全体分离图有同一个界 $|X_{5,<x_3}|$。
6. [FanNative](../lean/GapNext/FanNative.lean) 至 [FanResult](../lean/GapNext/FanResult.lean) 在原始展开山上对所有复制次数计算。六项词的各基本列项中，上带边只能是 $0\to1$，或 $3+2i\to4+2i$，后者两列的低带高度为 $2+i,3+i$。分离性质遂成立。最后用基本列共尾得到所述严格下界。

在 $B$ 的首个基本列项里，列 $3$ 已向 $4,5$ 两列付上带费用，同时 $D_0(4,5)=1$。在 $3\to5$ 复制后，中间的 $4$ 仍可按第一低行联系右块，从而上面第 3 步的隔断不再成立。这是向七项词和十二项词延伸的明确障碍。

## 复核范围

在 [弱递归的 99 个模块](weak.modules)之后按[严格根与首批原生比较的 59 个模块](j.modules)、[分离图的 22 个模块](fan.modules)顺序，以 Lean 4.33.1 和 `-DautoImplicit=false` 编译。联合内核重放共 180 个模块、2,803 项声明，零跳过。关键定理的 `#print axioms` 至多列出 propext、Classical.choice、Quot.sound。上游使用 b4dc2463930f30eea58652e6055ad94e9380e1be，相关改编处附来源说明。
