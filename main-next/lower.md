# 三阶概括下界的读入证明

这里补充[主定理说明](../z3-next/equality.md)中从一份三阶理论的 Henkin 模型到每个指定子图的关键步骤。全文的根是原版 $D=030$。令 $r=j+1$，$j$ 为外部自然数。要覆盖的是
$$
    X_{ju}=\operatorname{op}(\operatorname{op}(D,j+2),u).
$$
[Family](../lean/PanelRoot/Family.lean) 的 `family` 在每个有真算术的数域 $A$ 给出一张带标记的表 $s$、外部数 $h$ 和起点 $a$，满足
$$
 \operatorname{Build}(A,j+1,h,a,s),\qquad
 X_{ju}\preceq\operatorname{raw}(s).
$$
这里的 $\preceq$ 是实际行表的前缀。每个固定 $u$ 分别有这份证明。没有从对象理论中取一份同时覆盖任意内部 $u$ 的全称断言。

## 一　怎样把算术部分与位置分开

[PanelA](../lean/PanelA/Carry.lean) 用单个数记录物理表、末点、标记、格号、段首位、待接位及待接目的地。只有实际位置和映射表另放在集合域中。用原始递归编译、数论公式定义和真算术转移处理非标准数域。涉及集合的归纳须另证其谓词可由模型内的公式表达。

* 回答必须满足原展开、数值应答、实际指定的低段供应和规范化。成对保留每个旧点和插入列。对一个原本合格的询问，如果应答不存在，它就构成失败的最后一步。[剪枝](../lean/PanelCut/Back.lean)保留真实供应及所有仍必要的复合映射。
* 在旧表 $d$ 上接一个新标号时，可以一并接上未标记的后缀。若问题的切点正是新标号，先前需要的前缀就是供应。若切点更早，把同一询问传回旧表。[接收](../lean/PanelJoin/Receipt.lean)证明两种情形都保留前缀的实际位置、低段、整张复合表和原等级的证明。[拼装](../lean/PanelJoin/Along.lean)把问题缩到新行的末点与射线。
* [逐列取值](../lean/PanelRow/Read.lean)的计算只用输入行的实际单元格。第零列从旧点读出，正列用旧复合图在插入点处的函数值。对新红点，复合表等于原图在该点以前的限制。有蓝边时端点位置相同而格号只差一，实际标签排除了中间插点。[稳定接行](../lean/PanelRow/Stable.lean)由此闭合中心为蓝的情形。

## 二　会长出多行的情况

中心为红色时，单次应答可能要求接入整组新成员。只取这条中心边右端以前的一张图 $g$。在主元处截短它就得到本行用的引导图，整张 $g$ 留给待接标号。每接入一个成员，下一主元变成当前中心。[逐步传递](../lean/PanelFlight/Rise.lean)证明所有较早单元格的图仍一致。

外归纳沿右端的实际**像位置**。在该位置以下，每个原来有证书的前缀都可用一个严格更早的码表示，因而[待证性质](../lean/PanelRow/Goal.lean)属于可在模型内作归纳的公式。[外归纳](../lean/PanelRow/AllRed.lean)只调用内部已有的良序。内归纳沿成员号。[AtStage](../lean/PanelFlight/Stage.lean)同时保留前缀、当前行、主元、已有全部出口与下一步所需的反射条件。[归纳公式](../lean/PanelFlight/Induct.lean)允许模型自身的非标准行号。

在新族的末成员之前，中心位置的像均严格变小，可以调用外归纳。末成员的中心回到原位置，此时把整份回答放回同一个闭合条件。这一步依赖[整列核验](../lean/PanelFlight/Columns.lean)，包括第零列原位和其余列的完整截短图。[Complete](../lean/PanelFlight/Complete.lean)包含两个归纳合成的结论。[Seat](../lean/PanelFlight/Seat.lean)与[实际变位](../lean/ZThree/SeatEntry.lean)把它用于塔式阶梯。纯蓝段由[BluePass](../lean/ZThree/BluePass.lean)另行处理，只动用所需的有限格。

## 三　为什么预算恰好够到 $j+1$

[Build](../lean/PanelRoot/Build.lean)保留四种构造。最初三行通过二点行、三点行、升位和一座完整阶梯建立。其后可接一条三点行，封住一座有 $i+1$ 条成员的完整阶梯，或把旧末点升位后逐条接入 $i+1$ 个蓝色成员。后两项要求 $i+1\le j+1$。封住时只把第一条成员标出，尚未封住时保留所有新成员。[Anchor](../lean/PanelRoot/Anchor.lean)证明一个构造完成后的同段不变量。[Construction](../lean/ZThree/Construction.lean)把每种构造解释为相应的实际证书。外部有限格的限制用在高位间反射，数域中的格号本身仍可以是非标准数。

记 $F(i)=\mathrm{spine}(2+i)$，所以 $F$ 从 $2,3,4,5,\ldots$ 开始。初段只沿父边计步，不用表的总行数代替格数。[Deck](../lean/PanelPlan/Deck.lean)把一座阶梯或它的一段写成实际行的等式。起行号为 $n$，原末点为 $H$，第 $i$ 条行的主元、中心分别为 $F(i+1),F(i+2)$，已有星号依次为 $n,\ldots,n+i-1$。其单元格恰好为
$$
 (F(0),F(1),H),\qquad
 (F(l+1),F(l+2),n+l)\quad(l<i).
$$
[Spine](../lean/PanelPlan/Spine.lean)从原生行族证明这个描述。[Scan](../lean/PanelPlan/Scan.lean)在新表中使用已经建立的逐条父边。这些边没有中间点，所以每条行的中央补全和所有旧单元格的填补都为空。旧星号又有高段内的直接来源，故全部保留。于是 $\varphi(n+i)=\varphi(n)+i$，[Copy](../lean/PanelPlan/Copy.lean)得到上述完整描述在 $\varphi$ 下的像。这个计算也适用于末成员已删去的部分阶梯。

初次读入先取得 $02$，然后封住其后的完整阶梯，最后一座只取前 $j+1$ 个成员，得到从旧末点开始的第 $0,\ldots,j+1$ 格。[Cycle](../lean/PanelPlan/Cycle.lean)证明每加一个整块都能恢复同样的条件。实际接缝由 [BaseCopy](../lean/PanelPlan/BaseCopy.lean) 的 `join` 给出。$j=0$ 时第一步是三点行，后面只有一座一行完整阶梯与末座的一条短行，因而没有借用第二格的高位间反射。

最后用 $\operatorname{op}(X,u)\preceq\operatorname{op}(X,u+2)$ 同时处理空步、首步和整块步。[Transfer](../lean/PanelRoot/Transfer.lean)按外部构造逐个搬运算术子句。由 [Equality](../lean/ZThree/Equality.lean) 的 `child_witness`，对每个 $j,u$，有一份 $T_{j+1}$ 可证的本原递归呈示 $Q$，满足
$$
       R(X_{ju})<\operatorname{ot}(Q)<R(D[j+2]).
$$
由子图共尾性和[上界](upper.md)即可得正级等式，最后对外部有限证明取并。
