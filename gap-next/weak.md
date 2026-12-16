# 弱递归与两块开放理论

## 结论

沿用第一轮札记的具名层图语言。设 $A=L_a$，$a$ 为模型中的第一不可数序数。$O_2$ 要求每一份旧偏移的图存在，$O_2^{\rm cut}$ 再要求这些层穷尽全宇宙。$T_W^*$ 用定义 5.1 的序数加法、类高度与实数回收条件刻画这项截断。取 $W_0$ 为下文的可数指标低型递归。

对每一份固定的声明域递归良序呈示 $Q$，已在 Lean 中证明
$$
\begin{aligned}
 W_0\vdash {\rm WO}(Q)
 &\iff O_2\vdash {\rm WO}(Q)\\
 &\iff O_2^{\rm cut}\vdash {\rm WO}(Q)\\
 &\iff T_W^*\vdash {\rm WO}(Q).
\end{aligned}
$$
结果见 [WeakExact](../lean/GapNext/WeakExact.lean) 和 [Recovery](../lean/GapNext/Recovery.lean)。域程序、比较程序都原样保留。相应的证明论序数相等。对 $O_2^{\rm cut}$ 与 $T_W^*$，还得到同模型和同证所有句子。这里不声称 $O_2$ 与带穷尽的版本同证所有句子。

此处 $a\cdot2$ 是类高度。每个 $q<a$ 都有 $a+q$ 的层和真正的加法图，全部已有序数由这些位置和旧序数穷尽。证明未取贯穿整个第二块的集合大小真值表，也没有给所有局部层的末载体统一添加一个集合界。末层之后是否立即出现新实数属于另一命题。

## 口径

用 [WeakAxiom](../lean/GapNext/WeakAxiom.lean) 和 [WeakTheory](../lean/GapNext/WeakTheory.lean) 定义一阶带类型标记的实际演算。底座是 $T_0$，允许带自由族参数的低型概括。单步 $p(i,x,G,\vec u)$ 允许任意数与实数量词、三类自由参数，不量化族。域 $I$ 和边集 $E$ 是实数。对 $I$ 上每个模型认可的严格线性良序，要求有一份族 $F$，且每个 $i\in I$ 都有一份族 $G_i$，满足
$$
 G_i=F\cap\{\langle j,x\rangle:j\in I,\ j<_E i\},
 \qquad
 \langle i,x\rangle\in F\ \leftrightarrow\ p(i,x,G_i,\vec u).
$$
时钟的良基性按每个非空已有子集都有最小元衡量。通过低型概括把 $I,E$ 合成一份实数的第零、一列，或从一份实数拆出两列。可以要求 $F$ 在所有不合法地址上为空。此时它唯一，因为若两表不同，按已有两表分离出有分歧的行号，取最小行就使两个前缀相同。见 [OneClock](../lean/GapNext/OneClock.lean) 和 [UniqueSolution](../lean/GapNext/UniqueSolution.lean)。

原来的 WO 公式是线性与不存在内部实数编码的无限递降列的合取。上游 [Descent.declared_real](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/Gap/Descent.lean#L274) 和 [ThreeSort.Henkin](../lean/ThreeSort/Henkin.lean) 把它化为可用模型域上的最小元判据。主结果用上游 Declared.Order 的递归域口径。对本原递归的域程序与比较程序，[primitive_height](../lean/GapNext/WeakExact.lean) 给逐程序的特例。两端一同限制到该口径即可再取上确界，未以两个口径的上确界自动相同为前提。[StandardWeak](../lean/GapNext/StandardWeak.lean) 给出了完整标准模型，并对尚未假定良基的任意程序号证明可证 WO 的标准可靠性。

论文第 2.1、5 节使用的具体公理在这里按上述语言固定。层证书采用 WO-PTO-Lean 的内部元组和满足表，头部采用仓库的 Head.Model、选择、遗传可数和内部可构公理。没有对另一套语法编码另证可定义扩张定理。没有加可数选择、实数域的全局良序、全语言自然数分离、任意实数域递归或全公式集合归纳。

## 从两块截断解释弱递归

先按[实数回收](recovery.md)得出旧集合的任何已有子集都在旧头部。数取内部 $\omega$，实数取已有数集，族取已有的实数集合。全体实数由一个集合 $D$ 代表，以后只对这个集合和 $\omega$ 量化。全体族没有作为集合出现。低型概括由 [Joint.Low](../lean/Joint/Low.lean) 给出。

1. 对来自实数的时钟及传递关系，在旧头部内取关系与排名。更一般地，[Ranked](../lean/GapNext/Ranked.lean) 允许旧集合为域、任意有界可定义的传递关系，只要每个非空已有子集有极小元。关系先在旧域的平方内分离出来，回收以后由旧头部构造内部排名，秩上界 $\lambda<a$。
2. 固定单步算子，写出两个有界公式。第一个在已有集合中寻找覆盖某一早期行的正确历史并合并早期位。第二个按得到的历史写当前行。任意两个正确前缀在共同部分相容，因为可以有界地分离首个分歧秩。见 [Recurrence](../lean/GapNext/Recurrence.lean) 和 [Placement](../lean/GapNext/Placement.lean)。
3. 把两个公式的有限参数、目标与积放到一层。取一张更高的实际图，每个秩留四个顺次增加的位置。若存在缺少正确前缀的秩，便可以这张图为参数分离出最小缺失秩。此秩之前的前缀都已存在于本次查询的层，按两项公式取 Def 就补出了这一秩。极限时没有同时选取一列短历史。见 [Margin](../lean/GapNext/Margin.lean) 和 [BoundedTR](../lean/GapNext/BoundedTR.lean)。
4. [Dynamic](../lean/GapNext/Dynamic.lean)、[ClockView](../lean/GapNext/ClockView.lean)、[StepView](../lean/GapNext/StepView.lean) 把真实时钟、前缀和带参数的单步公式解释为上述有界查询，再由 [WeakUpper](../lean/GapNext/WeakUpper.lean) 得出 $W_0$ 的每条可证 WO 在 $T_W^*$ 中可证。

## 从弱递归模型造开放模型

取任意 $W_0$ 的 Henkin 模型，不假设其数域标准或外部良基。先用 SetTree 在已有实数上构造内部良基有点图的商，并考虑其中遗传可数的可构部分。使用上游内部可构的二分。

若有首个被内部可构部分判为不可数的序数，上游有界情形直接给出更长的图。这里 [FamilyFrame](../lean/GapNext/FamilyFrame.lean) 验证该构造所需的概括，未加真算术假设。[OpenTransfer](../lean/GapNext/OpenTransfer.lean) 从这些图取所需的局部图，并传回原程序上的良序断言。

其余情形中，遗传可数可构部分包括有点图商中的所有序数。下面只需构造任意高的局部图。

### 共同的外层结构

[RichPred](../lean/GapNext/RichPred.lean) 至 [RichGround](../lean/GapNext/RichGround.lean) 构造旧头部和一个共同的外层结构。允许低型公式携带任意已有族作为参数。对商中对象作量化时，只量化代表它的实数和结点数，先检验内部良基性。每个有界查询仍是低型公式。向商加入可这样定义的类及其有限配对闭包，只在确实缺少相同外延的旧对象时加入一个新点。分离和集合基础在该外层成立。

若外层有从 $\omega$ 到旧高度的满射，便得到在原模型中低型可读的全序数枚举。把枚举值之间的成员关系收为一份实数，可在每份已有图上内部归纳，得出它本身良基。这一张图又把全体序数收为有点图商中一个集合，矛盾。见 [RichEnumerate](../lean/GapNext/RichEnumerate.lean) 和 [RichNoEnum](../lean/GapNext/RichNoEnum.lean)。这里没有断言所有实数都可构。

### 每个可数窗只用一份递归解

[LocalBudget](../lean/GapNext/LocalBudget.lean) 在旧序数中取任意高的 $\beta<a$，使 $0<\beta$ 且每个 $u<\beta$ 满足 $\omega^2(u+1)<\beta$。选取方法是对一个有界预算函数应用 [Skolem.closure](../lean/RealGap/Witness.lean)，再取所得旧传递集合中的全体序数。

在 $[a,a+\beta)$ 内用三类行分别处理局部满足、生成名字和比较名字。内部公式深度是额外的自然数坐标。第零块直接读取旧可构层。对每个新阶段，时刻由旧偏移、行号及深度组成。

* [RichList](../lean/GapNext/RichList.lean) 至 [RichOrder](../lean/GapNext/RichOrder.lean) 用旧头部枚举 $\beta$，取最小原像，连同行号与深度编成自然数。域和次序都是原模型的实数。给定一个已有非空子集，查询命中该子集的时刻，经 [RichRegister](../lean/GapNext/RichRegister.lean) 变为外层有界定义。由 [PhaseMinimum](../lean/GapNext/PhaseMinimum.lean) 先后最小化阶段、行号与深度，从而证明模型内部的时钟良基性。
* [RichPayload](../lean/GapNext/RichPayload.lean) 允许同一对象有许多有点图表示。每个合法码解出的对象唯一，无须选出每个对象的规范实数名。[RichStep](../lean/GapNext/RichStep.lean) 直接解释上游的单步表查询语言。访问以前的行时把当前族作为变量，仍只需数和实数量词。
* [RichQuestion](../lean/GapNext/RichQuestion.lean) 至 [RichSolved](../lean/GapNext/RichSolved.lean) 实际调用一次 $W_0$，把解在先前行上的限制与真正的时间前缀逐位对应。在旧块直接读旧答案，在本窗以外不写任何新位。这给出本窗整个阶段表的有界可读定义。

### 从表到层，附带加法证书

[WSpan](../lean/GapNext/WSpan.lean) 至 [WQuotient](../lean/GapNext/WQuotient.lean) 从局部表产生名字的外延商。窗外候选名约定为空集，不产生新对象。[WInterior](../lean/GapNext/WInterior.lean) 和 [WHeight](../lean/GapNext/WHeight.lean) 恢复旧头部及其高度。[WWordTruth](../lean/GapNext/WWordTruth.lean) 按原来的内部字长和公式深度处理参数和满足表，保证后继恰取完整 Def。[WHistories](../lean/GapNext/WHistories.lean) 通过本窗内首张缺图的测试，给出每个已有序数的实际历史。$\beta$ 的封闭性使所用位置全部仍在本窗。

仅有模型外的地址次序还不足以给出所需加法图。[WGraph](../lean/GapNext/WGraph.lean) 和 [WAdd](../lean/GapNext/WAdd.lean) 在模型内直接构造它。令 $i$ 为第一个缺加法图的第二块地址。在稍高的一个封闭层中扫描早期证书，以每个较小序数及其前缀证书为条件，把对应的三元组取作新图。较小地址各自的图在此封闭层内。已有前缀证书的唯一性排除伪条目。再过一层即有 $i$ 所需的图，矛盾。由此本窗有每个 $a+u$ 的通常序数加法证书，$u<\beta$，并且这些序数和旧序数穷尽本窗。没有假设本窗的末端是集合序数。

### 取直极限

[PhaseAgreement](../lean/GapNext/PhaseAgreement.lean) 在同一外层用两份局部表作为参数取最早分歧。早期的行全部相同，当前的确定性方程就排除分歧。由此独立选出的局部表在共同部分相容。[Extensions](../lean/GapNext/Extensions.lean) 给出名字商之间的嵌入，每个既有集合的成员恰是原成员的像。

[JointCarrier](../lean/GapNext/JointCarrier.lean) 在元理论中取各商的不交并再取商。任一有限参数组可以放进同一个窗。由此得到有界分离。任一已有集合的成员不再改变，所以可在原窗内找出极小元，并把任何声称覆盖旧高度的函数送回包含它的窗。[JointHead](../lean/GapNext/JointHead.lean) 证明嵌入保留内部语法及历史图，[JointHeight](../lean/GapNext/JointHeight.lean) 给出完整的类高度。笛卡尔积由先前的 [Bridge.Product](../lean/Bridge/Product.lean) 推出。

[JointPlacement](../lean/GapNext/JointPlacement.lean) 将旧头部的秩映射传到直极限。由 [OpenGlue](../lean/GapNext/OpenGlue.lean) 得截止模型。若它认可某个程序为良序，其内部排名也排除原模型中该程序上的反例。一旦原模型违反线序性，原样算术测试直接保留违反。完整方向见 [RichSolved](../lean/GapNext/RichSolved.lean) 与 [WeakExact](../lean/GapNext/WeakExact.lean)。这一反向证明不依赖猜测的 Y 词。

## 核验

[99 个模块的拓扑顺序](weak.modules)包含实数回收、双向解释、单实数规范化和标准模型。固定上游提交 b4dc2463930f30eea58652e6055ad94e9380e1be。Lean 4.33.1 从源码按 `-DautoImplicit=false` 编译，联合重放 1,383 项声明，没有 unsafe 或 partial 声明。上游、第一轮和其他工作线的已编译模块作为导入依赖。关键定理逐项检查的公理依赖仅为 propext、Classical.choice、Quot.sound。改写的上游构造各自保留来源注释，许可证见 [LICENSE-WO-PTO-Lean](../lean/LICENSE-WO-PTO-Lean)。
