# 弱递归严格低于两块裸截止

令 $a$ 为共同头部 $A$ 的序数高度。使用[弱递归与开放理论](weak.md)的符号。程序可以只在给定递归域上构成良序，比较用原来的 `Declared.Order` 口径。

## 主定理

$$
 \boxed{\rho_{1\text{-Y}}(1,3,4,2,5,8,10,4,9,14,16)
       < |W_0|=|O_2|=|O_2^{\rm cut}|=|T_W^*|
       <\rho_{1\text{-Y}}(1,4)=|N_2^-|=|N_2^+|.}
$$

左端另见[基本列的 16](sixteen.md)。右边的严格号是 [CeilingResult](../lean/GapNext/CeilingResult.lean) 的 `weak_strict` 和 `open_strict`。两边同时严格，全程没有调用十二项词的报告等式。

[CeilingSame](../lean/GapNext/CeilingSame.lean) 还给出更细的结果。

1. 对每个给定的良序呈示，$W_0$ 证明其良序就能转到 $N_2^-$ 与 $N_2^+$，程序不变。
2. 有同一份全自然数域程序 $P$，其比较程序不含无界搜索。$N_2^-,N_2^+$ 和 $O_2$ 加指定收集实例都能证明 $P$ 良序，$O_2,W_0$ 均不能，且
$$
            |W_0|<\operatorname{otp}(P)<\rho_{1\text{-Y}}(1,4).
$$

这里的指定收集实例是 [Carry.BareStep](../lean/dependencies/Carry/BareStep.lean) 的 `oneMore 0`。它在两块开放供给上加一条共同界要求。$N_2^+$ 所有满足表只到 $c=a\cdot2$ **严格以前**，在 $c$ 处仅取并集载体。以上区分适用于这个约定。

## 为什么要做统一的良序

先前已有 $W_0$ 的每份可证良序的序型都严格小于 $\rho(1,4)$。单靠这个结论，取上确界后只能保留 $\le$。下面构造一份统一良序 $K$，使每份弱递归可证良序的序型都不超过 $\operatorname{otp}(K)$，并在 $N_2^+$ 加真算术后证明 $K$ 良序。最后对这**一份**证明消去真算术，产生更大的 $P$。

取任意 $N_2^+$ 模型。它的自然数可以在外部看来不标准。在模型中记末载体为 $D_c$，这里 $D$ 表示整层，非实数截面。[CeilingSet](../lean/GapNext/CeilingSet.lean) 将所有末块旧偏移的局部载体之并与 $D_c$ 的成员逐个对齐。正向截取分块序同构到给定的旧偏移，反向先找包含所给对象的早期行，再在末块取严格更晚的行。这样，允许把开放截断的整个对象域用作有界量词的界。证明没有用 $D_c$ 的满足表。

## 一　原集合语言中的有限基

先把正规化的两块高度理论 `cut` 化为同一语言的 **28 个固定公式**。[FiniteList](../lean/GapNext/FiniteList.lean) 与 [FiniteExact](../lean/GapNext/FiniteExact.lean) 证明二者有相同模型、同证所有句子。与 $W_0$ 比较时保留逐程序的 WO 等价。

保留内外各 6 条基本公理、9 条名称与共同头部公理、4 条头部附加公理和 1 条合并后的可构性与高度公理。其余 2 条分别合并下列有限要求。

* **赋值运算。** 笛卡尔积、恒等与常值图、给赋值增添一坐标时的原坐标提升和新坐标读取、等号与成员关系筛选、投影、差与交，以及两参数的共同传递包络。在每个给定的集合大小片段上，以有限赋值为输入，对外部公式作归纳。存在量词先把域扩到积，再投影。对外层有界矩阵先把涉及的有限个参数送入同一个传递包络，再用有界绝对性。见 [FiniteEval](../lean/GapNext/FiniteEval.lean)、[FiniteSeparate](../lean/GapNext/FiniteSeparate.lean)。
* **旧头部上的闭合。** 每个旧集合的已有子集都旧，每份已有函数图把旧域送进旧头部时，其像集合也旧。第一项来自此前的实数回收。第二项对图项查询作一次有界见证闭包，取包含所有输出的旧层，在该层内筛出像，再用第一项收回。在旧头部上使用前一组赋值运算时，任意头部量词都以 $A$ 为界，由此得到完整的头部分离与替换模式。见 [FiniteImage](../lean/GapNext/FiniteImage.lean)、[FiniteHead](../lean/GapNext/FiniteHead.lean)。

全套有限条件都能在任一 `cut` 模型内成立。这里的公式归纳发生在元理论中，未由非标准模型断言所有外部公式能组成某个内部真值表。

## 二　一个固定的反模型检验

对程序号 $e=\langle d,r\rangle$，定义 $E_e(y,x)$ 要求域程序 $d$ 在 $(x,x),(y,y)$ 两处都返回 1，比较程序 $r$ 在 $(y,x)$ 处返回 1。若呈示没有域程序，用恒返 1 的程序代入。

[NumericInterpreter](../lean/GapNext/NumericInterpreter.lean) 至 [NumericTarget](../lean/GapNext/NumericTarget.lean) 构造一个固定的通用测试符号与一条固定的真算术公式。公式写出通用测试在各程序构造子上的方程。满足它的任一算术底座对每个**外部固定**程序号，在全部**内部**输入上读得原程序图。原始递归子句的唯一性在内部自然数上归纳，无界搜索用原来的最小化子句。这样比较程序不需要对所有内部程序号证明总性，也不需要把域外的输入当作有效元素。

把这条算术条件译入集合语言，与有限基合用。指定一列由零和后继表示的名称，要求在 $e$ 的名称上，关于 $E_e$ 的归纳失败。[WitnessObstruction](../lean/GapNext/WitnessObstruction.lean) 证明，每一份 $W_0$ 的 WO 证明都排除了自己编号上的这种反模型。

### 不相容证书

[CheckerSchema](../lean/GapNext/CheckerSchema.lean) 只取有限基、上述算术条件和接口公式的有限子公式闭包。每个公式用独立的标号，有限赋值元组有统一的外部长度。数值地址分成相等位、关系位和满足位。存在子式的肯定方向有专用见证名，否定方向逐个检验所有候选。见证名由子式标号和赋值元组配对后取后继，严格大于它依赖的每个名字。

对所有测试行若同时存在一份位赋值，按相等位取商，各关系位在商上有定义。见证和任意候选两个条件正好给存在量词的双向语义。外部公式归纳遂得真反模型。见 [CheckerRead](../lean/GapNext/CheckerRead.lean)。

故没有反模型时，在某个**有限行界**以下已无共同答案。否则依次决定每一位的真假，每步保留可任意延长的初段，所得总赋值能回答所有行。[CheckerCompact](../lean/GapNext/CheckerCompact.lean) 完成这一标准自然数上的紧致性证明。另取地址界，逐行检验用到的位和见证名都在界内，再对界内全部有限位表作穷举。这给出一份可半判定的测试 $J(e)$。本页的 $J(e)$ 是程序谓词，与严格根序数 $J_m$ 无关。其标准覆盖性质见 [CheckerProof.certified](../lean/GapNext/CheckerProof.lean)。

## 三　为什么任一内部通过的编号都满足归纳

[WitnessReflection](../lean/GapNext/WitnessReflection.lean) 在任意 $N_2^+$ 加真算术模型中证明，若 $J(e)$ 成立，则 $D_c$ 上的解释满足 $E_e$ 的实数集归纳。$e$ 此时也可以非标准。

假设归纳失败，$D_c$ 就给出上述固定条件的一份解释。对任一内部有限长度，逐个名字构造一张表。数码名写入对应的数，见证名在所涉存在句为真时写入一个实际见证。相同见证名对应同一个子式和相同的有限参数，任一新需求都只依赖已完成的严格初段。只要每个内部长度各有一张表。

这一步的关键是可用模型内归纳。见证表作为对象用配对和并集逐项延伸，仍在 $D_c$。检验单个名字时，各个所需子式都是固定的外部公式，量词都限在 $D_c$ 内，故“给定长度有合格表”由外部的有界分离产生一份数集。可以对它作内部归纳，见 [WitnessInterpret](../lean/GapNext/WitnessInterpret.lean)、[WitnessNeed](../lean/GapNext/WitnessNeed.lean)、[WitnessBuild](../lean/GapNext/WitnessBuild.lean)。然后把所需答案位编码成数。这与有限不相容证书矛盾。没有一次选择所有名字的假设，也没有对任一非标准公式或非标准证明使用外部归纳。

## 四　把所有呈示合成一份良序

[UniversalTrace](../lean/GapNext/UniversalTrace.lean) 定义自然数编码的有限串。第一位给程序编号，显式部分给出递降串。串后还附一段不参与字典比较的计算步数，逐项核实 $J(e)$、两次域判断与比较测试都在这些步数内返回 1。故验证一串是本原递归的。采用上游带无效码和同串编号处置的 Kleene–Brouwer 次序。

* 标准良基性独立核验。若编号通过，有限位证书排除反模型。对通常自然数上的标准弱递归模型，取它在开放模型中的放置，再限到开放截断。由两次排名转移，把该关系的归纳拉回通常自然数上的所有子集，得真良基性。见 [WitnessSound](../lean/GapNext/WitnessSound.lean)。
* 对任一弱递归可证的声明域良序，它的每条有限递降串都能附上足够的计算记录。延长串时可以重做见证，不改变原来的显式初段。按原良序归纳，所得节点的秩至少为原串末项的初段秩。由 [UniversalDominates](../lean/GapNext/UniversalDominates.lean) 得 $|W_0|\le\operatorname{otp}(K)$。
* 对任一内部可读的无限分支，首位固定同一个编号，所有相邻显式数值都由真算术转移的有限规则给出 $E_e$ 边。这与上一节的统一归纳矛盾。由上游的无路径引理在截断上得到 $K$ 的归纳，再沿相同的旧头部把秩拉回原背景。见 [UniversalInduction](../lean/GapNext/UniversalInduction.lean) 和 [CeilingUniversal](../lean/GapNext/CeilingUniversal.lean)。

最后用 [Carry 的真算术消去](../lean/dependencies/Carry/OpenGuard.lean) 对这份证明构造 $P$，满足
$$
   |W_0|\le \operatorname{otp}(K)<\operatorname{otp}(P)<\rho_{1\text{-Y}}(1,4).
$$
最后一个严格号来自上游 [global_strict](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/BareGap/Exact.lean)。本证明给出程序的存在性和比较程序不含无界搜索的证书，未提取十进制程序号。

## 范围

本定理解决了两块开放截断与有末载体截止之间的严格区分。它尚未把弱递归的值定为原生十二项表达式，也没有推断实际构造层在末载体之后立即产生新实数。

## 复核

顺序为 [weak](weak.modules)、[j](j.modules)、[fan](fan.modules)、[twin](twin.modules)、[latch](latch.modules)、[broad](broad.modules)、[ceiling](ceiling.modules)。最后一组新增 67 个模块，以 Lean 4.33.1 的 `-DautoImplicit=false` 和 `-DwarningAsError=true` 重编。对本线 308 个模块联合内核重放，共 5,363 个声明，零跳过。相关严格比较的公理报告仅含 propext、Classical.choice、Quot.sound。上游与相邻工作线作为已编译的外部依赖，未计入上述数量。
