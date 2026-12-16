# 第一线第二轮　任意三类模型内的递归和高度

**现状。** 完整三阶等式及逐级概括的两个方向已接通，见[最终定理和复查路径](equality.md)。下面按推导顺序保留各阶段的技术记录。各段末尾的待证项反映当时的依赖，已完成的部分由后文逐步解决。


## 目标和口径

目标是把 [逐级稿](../paper/proof.zh-CN.md) 的两个方向接到 [第一轮](../lean/ThreeSort/Tower.lean) 的正规化和具体 WO 演算。约定 $D=030$，$T_r=\Pi^2_r\text{-}\mathsf{CA}_0$，$r$ 为外部正整数。下界先取 $M$ 为任意满足 Arithmetic.Numeric、LevelCA 以及标准一阶真算术句的 Henkin 结构，数域仍可能非标准。需要证明每个事先固定的 $u$ 所对应的 $\mathrm{KB}(D[r+1][u])$ 无内部反例，再用真算术消去得到原理论中序型足够大的可证表示。历史树的编码、外部秩和真算术消去由共同工作另行处理。

## 已核验的输入

- [LowArithmetic](../lean/ZThree/LowArithmetic.lean) 从 $T_0$ 或任意更高层取得上游 SetTree.Arithmetic。其数域原样保留，可用实数恰好是原模型的实数。可直接使用 SetTree 的可构层、内部序数及遗传可数可构类。
- [BaseModel](../lean/ZThree/BaseModel.lean) 与 [BaseSpectrum](../lean/ZThree/BaseSpectrum.lean) 反向把任意全二阶算术模型按同一数域、实数域扩充为 $T_0$，族取所有带数和实数参数的二阶可定义谓词。这给出每个二阶公式的同码保守性和两种 WO 口径的 $|T_0|=|Z_2|$。此处未使用任何 IBLP 校准。
- [Contexts](../lean/ZThree/Contexts.lean)、[Code](../lean/ZThree/Code.lean)、[Atoms](../lean/ZThree/Atoms.lean)、[Ranked](../lean/ZThree/Ranked.lean) 与 [Comprehension](../lean/ZThree/Comprehension.lean) 把任意带参数的定义构造成实际的前束式。合取或析取将同级量词拼到相应块内，不增加块数。允许任意自由族参数，配合单元素解码，前导同极性的数、实数量词可纳入已有的非空块中。
- [Pairing](../lean/ZThree/Pairing.lean)、[Relations](../lean/ZThree/Relations.lean)、[Recursion](../lean/ZThree/Recursion.lean) 在实际 $T_r$ 模型中给出低型转移的实数域递归。域和前驱关系允许由任意低型谓词指定，每个已有的非空子族须有极小元。转移可读所有更早的行，作用只依赖这些行。取存在一份正确部分表的域与输出，两个谓词都是 $\Sigma^2_1$，已有全表可容许任意非标准行号。用极小遗漏和相容性证明存在及唯一。整表确为模型中的族。
- [OldReal](../lean/ZThree/OldReal.lean)、[COrder](../lean/ZThree/COrder.lean) 用构造序数上的最早描述给构造实数 $C$ 排序。若某个带任意外部族参数的已有子族无首元，每个给定有点图的结点上的反例谓词仍可由低型数集概括形成，于是可用该图自身的内部归纳，排除反例。无需在全体实数上假定选择。
- [FiniteIteration](../lean/ZThree/FiniteIteration.lean)、[OldNumbers](../lean/ZThree/OldNumbers.lean)、[Constructible](../lean/ZThree/Constructible.lean) 用实际可构类里的有限图识别原模型的加、乘和配对。在这些数值运算下，固定的数码、实数配对和分列均保持构造性。
- [Expressions](../lean/ZThree/Expressions.lean)、[Columns](../lean/ZThree/Columns.lean)、[Stream](../lean/ZThree/Stream.lean)、[Descent](../lean/ZThree/Descent.lean)、[Height](../lean/ZThree/Height.lean) 实现逐级稿 §11.2 的高度码。以两个族给出 $C$ 的一个子域与严格线序。若有已存在的非空子族没有极小元，逐步取规范最早的更小者。每个内部数长的前缀用一份实数表示，按数归纳取得，再按列的每一位取并，得到一份编码全部下降列的环境实数。反向取下降列值域。故高度合法性可由不含族量词的实际公式检查。

## 仍须分别验证

有高度及其题设所需的递归不等于已完成反射。尚须验证高位置的形成与坍塌、共同条件下的强迫决定、顶端格号的公式费用、试验更新及实际历史序的良基性。上界和双重定义概括亦需各自的独立证明。

## 高度比较与共同界

[Comparing](../lean/ZThree/Comparing.lean)、[Correspondence](../lean/ZThree/Correspondence.lean)、[Preorder](../lean/ZThree/Preorder.lean)、[Cut](../lean/ZThree/Cut.lean)、[Testing](../lean/ZThree/Testing.lean) 证明初段同构在共同点上一致。以一份实际族表示对应，两端的全域和遗漏都是低型检验。所有可能的对应取并仅需一次存在族块，若两头均遗漏就把两头的最早遗漏配上，得到矛盾。故不同高度的比较在正、负方向都能用一级公式定义。每个更小型由唯一的真初段给出。

[SmallValues](../lean/ZThree/SmallValues.lean)、[Unbounded](../lean/ZThree/Unbounded.lean)、[UniformNames](../lean/ZThree/UniformNames.lean)、[Diagonal](../lean/ZThree/Diagonal.lean) 实现 §11.8 共同界论证最关键的对角步骤。若成功证书可由一个 $\Sigma^2_r$ 关系核验，每个输入在 $C$ 内，同一输入的两份证书给出的高度在模型中同构，则其值不可能覆盖全部高度型。若此外每个已表示值的各真初段都被表示，就存在一个统一的严格上界。证明只在对象理论中取成功域、值比较及每个给定高度的逐点对照表，没有同时选取一族证书。

应用时还必须另外证明所求的见证高度有这些性质。尤其只知道存在一些见证并不足以得出同一输入的高度唯一。

## 以有限操作生成可构层

以有限个关于旧层的固定一阶公式为指令。每次只用两个旧参数，空层的形式参数单独处理。新对象是旧层的子集，旧外延已出现时不再添加。新外延有多个描述时，按操作号、再按两参数在旧层的序，只保留第一份。新名字由阶段和本次的最早描述配对给出。

[Hierarchy](../lean/ZThree/Hierarchy.lean) 对任意给定的内部高度，证明有一份实际的族表保存每个阶段的新名字、全成员和旧于该名的点。出现域的内在顺序相对于所有已有子族良基，并延伸每个早期阶段，成员关系外延且严格向前。关键在于用 [Views](../lean/ZThree/Views.lean) 的低型检验作内部良序归纳。[Menu](../lean/ZThree/Menu.lean) 把上述任意固定指令清单实际代入。没有要求非标准长度的全体公式有真值表。

[Coherence](../lean/ZThree/Coherence.lean) 进一步证明两份内部同型的高度码所生的全部对象、成员与描述序同构。真初段的情况同样成立，映射本身是模型中的一个族。通过在任意数目的初段比较上均可使用的这条结论，可以继续构造不依赖高度名称的公共域。

## 公共解释域上的低阶公理

[Spaces](../lean/ZThree/Spaces.lean)、[Universe](../lean/ZThree/Universe.lean) 取任意高度的完整层史为阶段，以模型内可表示的保序初段嵌入为映射。两个名字在某个共同阶段重合时视为同一对象。嵌入在所有公共点上唯一，故等号、成员和规范先后在任意共同阶段都有同一值。所得域为外延的。每个已有阶段的对象在更高阶段保留原有全部成员。

[Operations](../lean/ZThree/Operations.lean) 给出实际的 14 条指令清单。由此取得全层、旧序数全体、无序对、并、相对差、积、关系合成和投影等。[Separation](../lean/ZThree/Separation.lean) 以参数列的图和投影证明每个固定有界成员公式均有分离。分离的变量界可以依赖先前变量，已接入上游的 Matrix true 和 BoundedDef.Def 两个接口。

[Regular](../lean/ZThree/Regular.lean)、[Ordinals](../lean/ZThree/Ordinals.lean)、[Birth](../lean/ZThree/Birth.lean) 由规范序的内部良基性给出基础。两个序数的可比较性只需要在其后继的积上搜索最小反例。每个阶段的全体序数给出下一阶段的一个序数对象，它在已有阶段以外。反过来，对于任意一个序数，取其首次出现的阶段，其全部成员都在这一时刻之前的层内，这就证明它恰为此前的全体序数。由此高度的同型、真初段分别对应对象序数的相等、属于，且穷尽解释域的序数。[Infinity](../lean/ZThree/Infinity.lean) 则在这套对应下用原数域本身的高度给出最小归纳集。每个内部自然数、包括非标准数，都有唯一对应的有限序数。

## 前束式翻译

[Guards](../lean/ZThree/Guards.lean)、[VisibleSpace](../lean/ZThree/VisibleSpace.lean)、[Move](../lean/ZThree/Move.lean) 检验任意变动的高度码、阶段史与运输图。它们都可以作模型内的参数。[Addresses](../lean/ZThree/Addresses.lean)、[Levy](../lean/ZThree/Levy.lean) 在此基础上证明了逐级稿 (23) 对当前公共域的版本。对有界矩阵，所有已命名的参数都在某个阶段时，只须遍历该阶段的实数名字。对无界存在块，另附一个扩张阶段和参数的映射图，量化其中的名字。两步合起来保留存在块的费用。否定给出全称块。

以上结果还需要与凝聚、共同界和分离收集结合，才能取得整个 Lévy 层级跨越反向块的有界量词闭包。所用的解释域目前按有限指令构造，尚未证明与标准记法中的整个可构类等同。

## 取得第一不可数序数的另一种办法

[Letters](../lean/ZThree/Letters.lean) 将高度使用的字母集抽象为可由低型公式读取、对所有已有子族良序并对单元素数码和配对封闭的实数域。此前的可构实数字母给出第一个无条件实例。以下论证在同一个三类模型中完成，两个解释的数域及算术也相同。

1. 先以可构实数为字母运行前述有限指令层，令 $C'$ 为这次解释里的全部实数。给定一个阶段，判定其对象是否恰好表示某个数集只需低型公式。因而“在某个阶段表示”及“两个实数的代表在某个共同阶段按规范先后排列”均是 $\Sigma^2_1$，可分别取得相应的族。任给已有子族，代表的谓词只多读这个子族参数，故仍可在给定阶段的规范序上取最小元。见 [TraceReals](../lean/ZThree/TraceReals.lean)。
2. [FiniteGraphs](../lean/ZThree/FiniteGraphs.lean) 到 [ArithmeticGraphs](../lean/ZThree/ArithmeticGraphs.lean) 在数域高度的阶段内用有限图表示迭代，按模型允许的数归纳识别原有的加法、乘法和配对。由有界分离，[SecondPass](../lean/ZThree/SecondPass.lean) 证明 $C'$ 本身就是一个合格的字母域。
3. 假定 $C'$ 有一份从原数域出发、可由低型公式读出的部分枚举。每份实码对数域给出一个二元关系。只考虑它恰为某份高度的数值枚举上的弱比较时的情形，允许重码，反身部分标识枚举的定义域。可由同一实码读出的两个高度内部同构。以上条件在给定枚举图后都能低型检查。把成功输入按枚举的数码标记，前述缺型对角给出一份高度，其序型不能由 $C'$ 中任何实码如此读出。若它在解释内有数值枚举，按该枚举从相应序数搬运弱比较，经有界分离便取得 $C'$ 中恰好读出此高度的实码，矛盾。见 [Survey](../lean/ZThree/Survey.lean)、[Exclusion](../lean/ZThree/Exclusion.lean)、[WeakOrder](../lean/ZThree/WeakOrder.lean)。
4. 否则，以 $C'$ 为字母再运行一次前述有限指令层。整个 $C'$ 的规范序本身就是一份可用的高度。若在第二次解释中有数值枚举，按 [ProjectionSurvey](../lean/ZThree/ProjectionSurvey.lean) 把这张图拉回到其高度点，就给出了上一种情形要求的低型枚举。

[Uncountable](../lean/ZThree/Uncountable.lean) 对两个情形合并，再在 [FirstCardinal](../lean/ZThree/FirstCardinal.lean) 按规范序取最早的不可数序数，就得到 $T_1$ 中的一个解释，其内部有第一不可数序数。这一步没有假定可构实数在环境中不可数，也没有使用新的凝聚公理。它没有断言第一遍与第二遍解释的实数相同。正则性、在截断域内保留所需枚举和取得实数全体为集合还须继续证明。

## 规范序及局部闭包

[FirstOrdinal](../lean/ZThree/FirstOrdinal.lean) 采用把序数指令放在第一位的具体指令表。每层的第一个新对象必是相应的序数，故它在规范序中的真前段恰是这一层。于是可直接使用规范前段上的有界量词。[FastQuant](../lean/ZThree/FastQuant.lean) 和 [Links](../lean/ZThree/Links.lean) 已给出适用于整个域和每个非空极限层的有界分离、二元图及部分满射演算。[StageCover](../lean/ZThree/StageCover.lean) 证明，若一组对有序对封闭、至少有两个元素的下标可部分枚举旧层，那么同一组下标可以部分枚举其后继层。新图在包含参数及两层的任何非空极限层中即可取得。

[ClassBound](../lean/ZThree/ClassBound.lean) 把先前对高度名称的共同界提升到对象关系。只要在任意固定阶段的输入上，一个外译成本为 $\Sigma^2_r$ 的关系在序数值上单值，就有共同的界，限制所有被该关系完整覆盖了真前段的序数。这里没有要求为每个输入同时收集一份高度码。

## 用稳定的两个极限层取得收集

以下逐处使用上述已经给出的有限操作层，记作 $J_\alpha$。固定任意非空的极限层 $\mu$ 作下标。它至少有两个不同元素，封闭于配对。可以让 $\mu$ 包含事先指定的任一对象。把“由 $\mu$ 枚举”定义为从其子域到目标集合有部分满射，且图属于所指明的域。

**有层不可枚举。** 设 $J_H$ 在全类中不被 $\mu$ 枚举。在 $H+2$ 上排一列严格递增的极限位置 $U_i$，全部高于 $H+2$ 和 $\mu$。具体地，先取足够高的极限层 $G$，再用 $H+2$ 行、每行次序为 $G+1$ 的字典序。取各行末点之前的截段作为 $U_i$。每个位置及其下的名字都可在这一份大表中统一读取。

若没有两个位置 $U<V$ 与一个 $T<U$ 同时满足下面两条性质，就对 $i$ 归纳，证明每个 $j<i$ 的 $J_j$ 在 $J_{U_i}$ 中被 $\mu$ 枚举。

- 每个 $\beta<T$ 的 $J_\beta$ 在 $J_U$ 中都被 $\mu$ 枚举。
- $J_T$ 在 $J_V$ 中仍不被 $\mu$ 枚举。

归纳步中若有违例 $j<i$，取 $T=j$、$U=U_j$、$V=U_i$ 即得所需两条性质。这个归纳只须低型概括，因为表示枚举的图只在某个序数对象的规范真前段中量化。取最后的 $i$ 就与 $H$ 的选择矛盾。故两条性质确能同时满足。见 [Windows](../lean/ZThree/Windows.lean)、[WindowTest](../lean/ZThree/WindowTest.lean)、[Stability](../lean/ZThree/Stability.lean)。

由后继层可枚举性，$T$ 自身是非空极限，也在下标集 $\mu$ 所在层之后。取 $M=J_T$。若 $a\in M$，每个 $x\in a$ 的见证条件 $R(x,y)$ 在 $J_V$ 中能由有界测试读出，就能在 $M$ 中收集其所有成功输入的见证。事实上，在 $J_V$ 中选取规范最早的合格对 $(y,g)$，其中 $y\in M$ 是见证，$g\in J_U$ 从 $\mu$ 枚举 $y$ 的全部规范前项。每个成功输入都有这种对，因为 $T$ 是极限，$y$ 和它的全部前项均在某个更早层内。若没有统一的见证界，则每个 $z\in M$ 都在某个被选出的 $y$ 之前。在 $J_U$ 枚举输入集 $a$，再把第二个下标送入相应的 $g$，这在 $J_V$ 中给出 $\mu^2$ 对 $M$ 的部分满射，违反第二条性质。见 [CutOff](../lean/ZThree/CutOff.lean) 和 [BoundedCollection](../lean/ZThree/BoundedCollection.lean)。两份极限层的作用是既允许在 $J_V$ 内引用整个 $J_U$ 搜索见证，又保持同一个未被枚举的界。

**没有层不可枚举。** 此时取整个解释类为 $M$。给定 $\Pi_{j-1}$ 的见证条件，仍取规范最早的合格对，但允许枚举图来自任意阶段。候选检验仍为 $\Pi_{j-1}$，首项检验还需 $\Sigma_{j-1}$，合取和最外存在量词一并在 $\Sigma_j$ 内。对于输入 $x$ 和下标 $i\in\mu$，只要相应图在 $i$ 处有序数值，就把这一值与有序对 $(x,i)$ 对应。由唯一性得到单值关系。它的输入有共同的固定阶段。若不能统一界住最早见证，则任一序数的全部成员都由这张关系覆盖，违反 [ClassBound](../lean/ZThree/ClassBound.lean) 取得的界。见 [Unlimited](../lean/ZThree/Unlimited.lean)、[Collection](../lean/ZThree/Collection.lean)。

**逐级归纳。** [Grade](../lean/ZThree/Grade.lean) 用语义正规形登记公式。在第零级有成员、规范先后、等号、布尔运算和两种有界量化。正级正规形是存在一个对象使对偶前一级条件成立，或其全称对偶。每个正规形只要求在正确参数域上成立。[ClassRead](../lean/ZThree/ClassRead.lean) 证明，在整个类上解释保留交替预算，在有界情形则所有固定正规形都能在 $J_V$ 中用 $M$ 作界计算。

假设前一级的分离和有界闭包都已得到。先按两种情形之一取得前一级见证关系的收集。对本级存在式取有界全称时，先收集整个有界域上的见证，然后把每个存在量词限制在所得集合。由前一级有界闭包，最外存在块后仍为前一级对偶公式。同级存在式的合取或连续存在量词用有序对打包，两个分量都严格早于该对，故解码仍有界。对给定集合取得分离时同样先把见证限于已得的界。最后把前一级的收集应用于打包对、对收集集取两次并，就得到本级的部分收集。见 [TupleBlocks](../lean/ZThree/TupleBlocks.lean)、[StepRules](../lean/ZThree/StepRules.lean)、[Schemas](../lean/ZThree/Schemas.lean)。

[Work](../lean/ZThree/Work.lean) 的 same_arithmetic 合并以上各步。给定任一外部正整数 $r$、满足 $T_r$ 的三类模型及给定的上游数值算术结构，可取一个带规范序的解释域，其数值算术保持不变，有内部第一不可数序数，并且对上述正规形有至第 $r$ 级的分离和存在式部分收集。这里取 $\mu$ 足够高，先包含已经取得的不可数序数和 $\omega$，再在选中的域内重新取最小不可数。没有假定截断前后所有可数性见证都相同。

目前不能由此一步声称已得逐级稿命题 11.1 的全部性质。特别是实数全体成集、形成后续所需的相对闭合层、强迫的等级核算、图案更新以及历史无穷下降的排除，均须另证。

## 集合论语法与递推

[Relativize](../lean/ZThree/Relativize.lean)、[FormulaCost](../lean/ZThree/FormulaCost.lean)、[FormulaSchema](../lean/ZThree/FormulaSchema.lean) 把上述正规形接到真正的公式语法上。有界矩阵、同极布尔运算、前导同极的无界量化、任意嵌套的有界量化都在 FormulaAt 内。解释域取全体带成员证明的对象，公式按上游 Formula.Real 的子类型语义读取。每个受支持的公式都有相应分离，正级存在式有部分收集。[Basic](../lean/ZThree/Basic.lean) 给出上游 Basic true 全部实例以及最小归纳集的解释。

[CountableUnion](../lean/ZThree/CountableUnion.lean)、[RegularCardinal](../lean/ZThree/RegularCardinal.lean)、[CardinalStages](../lean/ZThree/CardinalStages.lean) 在这个解释中证明可数个可数集的并可数，内部第一不可数序数没有内部可数共尾集，其下的每个阶段及阶段中的每个集合都在较大解释中可数。图的存在证书先由一级收集作出，再从所收集的集合内按规范顺序逐项取首个合格的图。这里的可数性始终指存在一份模型中的部分满射图。

[SetRecursion](../lean/ZThree/SetRecursion.lean) 证明解释域内的集合递推。输入关系须有带参数的有界定义，且相对于域内集合良基。转移的检验允许一个存在块，并须满足局部一致、输出唯一及可续。对任意下闭部分解，检查正确性仍只需一个存在块。取已能出现的点，收集部分解，对收集集再分离出真解并取并，得到覆盖所有已见点的真解。极小遗漏若存在，即可续一行。[OrderType](../lean/ZThree/OrderType.lean) 用此法取得序位映射及其图。

[NoPath](../lean/ZThree/NoPath.lean) 对真正来自原三类模型的一份实码路径，按其在已得映射下的值取得一个最早值，故内部良基可排除来自解释域以外的路径。无需把每份环境实码误当成解释中的集合。[Transfer](../lean/ZThree/Transfer.lean) 已把这一步接入共同工作中的 History.Semantic。它仍要求在具体图案上给出内部证明，特别是递推的具体更新、反射及所需证书的构造。

## 凝聚及第二次截断

[Mostowski](../lean/ZThree/Mostowski.lean) 和 [Fixed](../lean/ZThree/Fixed.lean) 取得内部外延良基关系的坍塌以及逐点固定传递部分。[OmegaRec](../lean/ZThree/OmegaRec.lean) 证明沿原数域的集合值递推，包括非标准指标。[Hull](../lean/ZThree/Hull.lean) 从给定生成元出发，迭代一组有界的闭包要求，合并所有有限步。若下标集能编码配对和数、生成元可被这组下标枚举、每个闭包步骤都保持这样的枚举，则整个闭包同样可枚举。特别适用于数域和对有序对封闭的层。

[MoreTracks](../lean/ZThree/MoreTracks.lean)、[Skolem](../lean/ZThree/Skolem.lean) 把任意固定有限个参量的见证要求化为闭包步骤。按出现序取最早候选，故每个合法输入只给一个输出。对任意固定指令及其子式，若参数和层号来自闭包，旧层上的存在见证可以在旧层与闭包的交中取得。这同时适用于闭包内出现的所有层号。额外的有限运算与见证要求可以一起加入。

**为何得到整层。** [Strata](../lean/ZThree/Strata.lean) 证明一个对象首次出现的层号恰为在规范序中不晚于它的最大序数。要求闭包保留此号，能区分两个不同外延，在有更早对象时保留一个，并能正向计算术语结果和反向取到最早描述的两个参数。后两项的实际证明见 [ParametersMin](../lean/ZThree/ParametersMin.lean)、[FirstRequest](../lean/ZThree/FirstRequest.lean)。

对闭包内的序数逐级归纳。归纳断言是在该号首次出现的闭包成员，经坍塌后恰好给出对应号的全部新对象，并保持其相互的规范顺序。由更早各号的归纳断言立即合并出整个旧层的对应。旧层非空时，各条指令按旧层对应求值，给出双方新对象的对应。取最早描述的操作号及两个参数也保持，因为任一更早描述都可沿旧层对应取回。空层单独处理。由于比较只需检验一份已有坍塌图和目标层中的对象，这个归纳在模型内部有实际反例集。见 [SendBirth](../lean/ZThree/SendBirth.lean)、[FiberIso](../lean/ZThree/FiberIso.lean)、[FiberTest](../lean/ZThree/FiberTest.lean)。

[Condensation](../lean/ZThree/Condensation.lean) 给出整个坍塌及每个有名层的相容对应。结论适用于上述有限指令层，无需把它先证明成逐层字面相同的标准 $L$。对每个合适的下标集 $\mu$ 及首个不能由它枚举的序数 $\lambda$，[Hereditary](../lean/ZThree/Hereditary.lean) 证明 $J_\lambda$ 恰由拥有一个可由 $\mu$ 枚举的传递容器的对象组成。[ClosureAtCardinal](../lean/ZThree/ClosureAtCardinal.lean) 还证明它对解释内已给的这种大小的子集封闭。以 $\mu=\omega$、$\lambda=\kappa$ 特化就取得遗传可数部分。于是解释中的全体实数以及 $\kappa^\omega$、$J_\kappa^\omega$ 全部为集合，后两者的每个函数图分别在 $J_\kappa$ 中。见 [Powers](../lean/ZThree/Powers.lean) 和 [FunctionSet](../lean/ZThree/FunctionSet.lean)。

第二次截断以下标 $J_\kappa$ 代替 $\kappa$。这样下标本身对有序对封闭，且上述可数列结论已可用。若原解释内有对象不能由它枚举，取最早的相应序数 $\Omega$。属于 $J_\Omega$ 的两个对象之间的枚举图，先限于域与目标的积，就能由遗传大小结论放回 $J_\Omega$。因此第一不可数序数保持不变，更早的层都有枚举图，且可以再次应用稳定截断的分离收集证明。若没有这类对象，保留原解释即可。[Truncate](../lean/ZThree/Truncate.lean) 和 [Prepared](../lean/ZThree/Prepared.lean) 最终在同一算术上取到一个解释，其中每个集合均能由 $J_\kappa$ 部分枚举。长度为可数序数的所有二值条件也组成集合，且逐个在 $J_\kappa$ 之内。

这些结论完成了后续所需的相当一部分工作域性质。尚须在该域上实现高位置、位置强迫、决定与反射，以及具体图案的更新和终止证明。

## 高位置、常域强迫与有限公式反射

[HighDef](../lean/ZThree/HighDef.lean) 已给出高位置的两种一级定义。验证对数列封闭时，只须把一张内域已有的 $J_\kappa$ 到所给层的部分枚举图与 $J_\kappa^\omega$ 中的数列逐一合成。对任意给定的原数列，取每项在这张图下最早的原像就得到所需的下标数列。每个量词都由给定集合界住。

[Higher](../lean/ZThree/Higher.lean) 在任意给定序数之上构造高位置。沿 $\kappa$ 递推一条严格增长链，使每步已经放得下每个更早的层的枚举图。对一份上确界层内的可数对象列，取容纳各项的最早链下标。第一不可数的正则性给出一个公共下标。在后一步取得枚举，配合上述下标数列在上确界层内合成，即证所需封闭。[HighChain](../lean/ZThree/HighChain.lean) 再给出取最早高位置及沿任一集合序数迭代的证明。

[Conditions](../lean/ZThree/Conditions.lean)、[Lengthen](../lean/ZThree/Lengthen.lean)、[Fusion](../lean/ZThree/Fusion.lean) 以可数长二值序列为条件，用图包含定义加强。条件可按指定集合补全新区间的位，解释域内部可数的相容链的并仍是一份条件。[Boolean](../lean/ZThree/Boolean.lean) 给常域强迫的正则开集计算，未假定有条件集的幂集。

**可数初等包。** 对任意给定的高位置、初条件、解释中一份可数的生成元集及外部有限的公式清单，[Decision](../lean/ZThree/Decision.lean) 给出一个可数包和同时决定全部包内参数实例的加强。使用的额外原子符号须以给定集合上的表表示，有稳定强迫值。在给定条件之上的任一加强下，所列公式的强迫真值等于搬运各个原子到小层后的普通真值。存在式须同时把见证放在包内，这由在包中的较早条件上取见证实现。包内的每个可数序数的全体前项仍在包内，故 $X\cap\kappa=\delta$ 是初段，$X\cap J_\kappa=J_\delta$，坍塌在这段上恒等。[Synchronize](../lean/ZThree/Synchronize.lean) 实现条件并的长度恰为 $\delta$，并按大位置在新区间补位，使位置谓词相符。[LocalMaps](../lean/ZThree/LocalMaps.lean) 证明逆坍塌及其用到的各段限制图在指定目标层中，连同局部满射。

**高处反射。** [Partial](../lean/ZThree/Partial.lean) 证明对于由正面成功证书定义的部分运算，能在所属的同一级分离、收集下得到最大成功值表。只在真有输出的地方要求确定性。用 [Terms](../lean/ZThree/Terms.lean) 的项构造时，直接取 $J_\kappa$ 中的对象作项码。除了下标、给定生成元、配对和适用的局部运算外，还允许将任一可数的子项集变成一个项，输出其所有子项的值组成的集合。编码按有序对区分标志及数据。子项都早于母项，未使用外部良基或非标准递归树上的元理论归纳。

[TermPool](../lean/ZThree/TermPool.lean) 用最早成功原像和 $J_\kappa$ 对可数集的封闭，证明结果对解释中已有的任意可数子集封闭。[Saturation](../lean/ZThree/Saturation.lean) 加入取枚举、取值、取规范前段和取更高序数四种要求，结果就恰好是一个整层。该层对内部可数序列封闭，因而是高位置。

[HighSequence](../lean/ZThree/HighSequence.lean) 的 reflecting_sequence 对第 $r$ 级及以下任意固定的成员公式清单，证明可取任意外部有限长度的高位置链，包含指定的集合参数，并对各层中全部赋值与解释域相符。还可以同时要求有限多条成功图可由 $\Sigma_r$ 式检验的单值局部运算封闭。见证的参数元组可由有序对压成单个输入，见 [JointInputs](../lean/ZThree/JointInputs.lean) 和 [LargeWitness](../lean/ZThree/LargeWitness.lean)。这里外部选择所需的各个有限高度，没有把这列选择当作原模型中的集合。

以上两个反射结论均为一般定理。还要对具体标记和试验构造 $\Gamma$ 的表，核对封闭层中的表读值就是所需的实际端点读值，逐一证明图案更新和单行等几何步骤。低处搬运一个给定表的原子值，并不能自动说明它是新端点上按递推重新算出的表。

## 实际程序的读取

[Programs](../lean/ZThree/Programs.lean) 对上游 Raw 的每个数值程序，给出对应的有界集合关系，证明在原模型数域上逐输入相同。包括可能未定义的子程序、非标准长度的有限递归和搜索。在 [GoodSet](../lean/ZThree/GoodSet.lean) 中，读入真正的图案一步指标，取不属于任何内部无死点集的数码，得一份解释内的数集 $G$。它正好满足所有后继均好则本身好、本身好则各后继好。限制在这份集合上的一步关系在解释域内部良基，故前面已证的回译排除原模型实数给出的路径。

[ArithWorld](../lean/ZThree/ArithWorld.lean) 到 [ArithInterpret](../lean/ZThree/ArithInterpret.lean) 实现纯算术语句的两种读取。固定数值程序的定义和一阶性质可以从标准自然数转到任一满足共同工作所加真算术的模型，也可以在其工作域上的集合公式中读取。[ArithDiagram](../lean/ZThree/ArithDiagram.lean) 将原始的行表编码、操作和截尾实际代入。[GoodPrefix](../lean/ZThree/GoodPrefix.lean) 证明 $G$ 在第一不可数层内，任意内部长度的物理前缀都继承 $G$。

## 逐端点逐格的递推与重算

[RankOrder](../lean/ZThree/RankOrder.lean) 以端点、格号为键，按字典序对整个内部时钟 $(\alpha+1)\times\omega$ 作递推。每一行本身是一份集合，恰好包含满足初始位置和本行条件的 $(d,p)$，其中 $d$ 是该层的输入，$p$ 为条件。[Signals](../lean/ZThree/Signals.lean) 给本行公式开放位置、$G$、更低端点、当前端点的更早格以及原数值符号。[RankRec](../lean/ZThree/RankRec.lean)、[RankCompare](../lean/ZThree/RankCompare.lean)、[GammaCost](../lean/ZThree/GammaCost.lean) 和 [RankRegular](../lean/ZThree/RankRegular.lean) 对任一固定的 Query 递推式证明全表存在、各上界的共同部分一致、读值有 $\Delta_1$ 图，每格每个输入的强迫值均正则。先后关系由前两种表调用的定义守卫，无效调用没有将来的表可读。

在随初等包决定这些公式时，必须处理取值于给定层内的所有端点和最顶部的专用端点。两者同时处理，允许所有内部自然数格号。[PanelDecision](../lean/ZThree/PanelDecision.lean) 给出决定条件。[GammaTransport](../lean/ZThree/GammaTransport.lean) 在小层的整个字典时钟上，用可分离的比较谓词重新归纳，证明递推所得的真表等于搬运过去的真表，且在最终条件的任一加强下仍相同。

[ReflectRequest](../lean/ZThree/ReflectRequest.lean) 考虑任一固定请求公式与指定格的递推表的合取。若某个加强在大端点有同时见证且指定参数来自逆坍塌的像，则在小端点有相应见证。原见证不必属于映射的像。[FunctionTransport](../lean/ZThree/FunctionTransport.lean) 对低于临界层的整域函数图证明 $j(g)=j\circ g$。[LowSupply](../lean/ZThree/LowSupply.lean) 据此给出低处供应和跨段供应，允许任意固定有限多个请求公式。

上述递推的时钟、可读符号、表公理、费用和反射均已实例化。行内的固定 Query 公式仍是参数。要把结果应用到目标历史，尚需给出真正的图案标记和任意有限试验的方程，验证更新、端点格号的共同界与接行准则。

## 第零格和第一格的候选上界

[Ceiling](../lean/ZThree/Ceiling.lean) 以数域乘上 $\kappa+1$ 的字典序作为一张表的指标。在每个位置取覆盖原参数及全部先前值的最早高位置，再取一次最早的总上界。证书检验和总上界的图都不超过 $\Delta_1$。[BandGraph](../lean/ZThree/BandGraph.lean) 从第 $n$ 行的首项、各后继项及末项读出
$$
\beta_n < \gamma_{n,\xi} < \beta_n^+ < \beta_{n+1} < h(d)
\qquad (\xi<\kappa).
$$
每一列 $\xi\mapsto\gamma_{n,\xi}$ 是解释内的真图。这个结论对非标准 $n$ 也成立。

[Compression](../lean/ZThree/Compression.lean) 实现逐级稿 (29) 和 (30)。低值原样保留，非低的序数参数对应 $\gamma_{n,\xi}$，其余非低值换为空集。新图属于 $J_{\beta_n^+}$，每个受保护的初段在新目标层中仍有完整限制图和局部枚举。若旧图在一个受保护的序数点读到低值，直到该点之前的整张图保持不变。原复合的全部值已经低时，亦得到整张复合图相等。

尚须专门验证逐级稿 §13.3 的试验历史不变量，才能将这个候选图的替换用于最早的 $\Gamma$ 合格者。单有函数压缩并不能自动给出这一结论。

## 加入可数模型和普通泛读法

共同工作补上了从可数模型到任意模型的真算术判据。这里仅在元理论中数出可数模型的数、实和族三个排序。[ExternallySmall](../lean/ZThree/ExternallySmall.lean) 证明该模型解释的全部对象在外部可数。[Generic](../lean/ZThree/Generic.lean) 从任一给定条件出发，构造外部滤子，使其决定每个工作域内的条件子集，并同时满足指定的任意可数批稠密要求。

[GenericInduction](../lean/ZThree/GenericInduction.lean) 证明以这种方式读出的谓词，只要有工作域中可用一级两侧公式表示的名字，仍可作内部良基归纳。证明是从一个已有见证的条件出发，在原域中取所有可能见证的最小者，选取一个能迫使它的加强。这一加强已经排除全部更早者。所有能如此决定某个最小者的条件本身构成工作域内的集合。所证的归纳规则不会要求滤子本身属于工作域，也未把非标准数的外部序冒充实际良序。

[GenericQuery](../lean/ZThree/GenericQuery.lean) 证明任一固定 Query 在泛读法下的真值引理。[ObservedProgram](../lean/ZThree/ObservedProgram.lean) 因而能把普通谓词编译成一个在所有泛读法中同时实现其方程的固定 Query。[GenericSpan](../lean/ZThree/GenericSpan.lean) 和 [SpanGuides](../lean/ZThree/SpanGuides.lean) 给出低处和跨段反射的普通读法。在同一泛滤子中，对任一高处标记可以取到小端点标记，一张真实的逆坍塌图以及在每个所需初段、任意内部格号上的整组反射。这里仍然允许任意指定的外部有限请求公式清单。

## 接力的初段改写

在尝试另一种接力定义以减少第 0、1 格交界的费用。路的纯数部分沿用原版 Board 的出边标记写法，末点出边可以充当待接点。接力图要求定义域是原指定层的一个规范初段，在整个规范顺序上严格保序，且把序数送到序数。到达出边目标 $\rho$ 的闭合复合须在它的来源层上全定义。要求高于起始处的被保护输入只要有值，直到该输入的整张限制图以及所需的可数枚举就已经在目标层中。实际使用的逆坍塌和恒等映射本身都是全图。

给热切点供应时，原出边图记为 $h$，供应末待接图为 $g$。限制所有 $g$ 的值都严格早于 $h$。已有合格者的图可先按这一条件删去末段。[Segments](../lean/ZThree/Segments.lean) 证明所得仍为初段严格映射。[Pass](../lean/ZThree/Pass.lean) 证明全部保留的受保护输入的初段图都保持不变。[Accessible](../lean/ZThree/Accessible.lean) 还证明旧的接回等式 $g\circ k=h$ 逐点保持。只要从某一闭合来源的复合全域，所能到达的任何插入坐标在缩小的图和原图上仍有同一个值、同一张初段图。[PassBounds](../lean/ZThree/PassBounds.lean) 证明这样限制了输出的整张图已经属于任何包含界参数的高层。[SegmentTransport](../lean/ZThree/SegmentTransport.lean) 证明初段图的域仍在逐点固定区内，故整图搬运的结论亦保持。

此改写能否免去取最早者，还取决于沿试验的可达列、实际图案中的闭合复合、待接投影以及均匀回放。尚未把它作为已经成立的整条下界。旧的全图压缩引理仍单独保留。

## 各格的实际费用和读值

[LabLanguage](../lean/ZThree/LabLanguage.lean) 的每个有界断言同时提供三条证明。第一，它能在任一内部端点上编成同一个固定的查询。第二，端点和参数都允许变化时，存在一份在泛滤子选定前已经给出的 $\Delta_1$ 名字。第三，在高层中，层内参数上的结果和用顶标志读出的结果相同。[LabEnumeration](../lean/ZThree/LabEnumeration.lean) 将上界层中的可数枚举也纳入这个语言。

[EventEngine](../lean/ZThree/EventEngine.lean) 给出一类具体形状的递推。将所有需要在本端点取较早格的肯定调用列成请求关系，其余检验由有界断言承担。对每份失败记录中的所有请求在同一条件下作合取。[EventRead](../lean/ZThree/EventRead.lean) 证明在泛读法下逐个请求成立就有这样一份公共条件，不要求请求的个数是标准数。

[SlotStep](../lean/ZThree/SlotStep.lean) 到 [SlotReflection](../lean/ZThree/SlotReflection.lean) 完成这一类递推的费用及还原。给定初始两格在已覆盖输入的高层稳定，则两格可用一级存在式读出。若 $i\ge2$，用单份完整失败记录及一个公共加强，全部较早正要求的检验至多为 $\Sigma_{i-1}$，取否定后至多为 $\Pi_{i-1}$。只捕获确实存在的失败记录，即可在选定高层还原该格自身的真实递推值。再捕获满足整份请求的标记，在已经构造的第 $r$ 级工作域上可同时得到全部 $i\le r$ 所需的高处包含反射。

这里高层定理的假设已缩小到第一、二格的稳定性和三个具体检验的有界可写性。还须验证真实图案的合法性、失败记录、请求都符合上述条件，并在所得的读法内完成逐行推进。纯数部分由共同工作在 PanelA 下实现。[LabPanel](../lean/ZThree/LabPanel.lean) 已核对其原始数码、路、供应和回复等谓词在本线集合语言中的读法。

## 初两格和整套反射已接入实际棋盘

[LabLegal](../lean/ZThree/LabLegal.lean)、[LabReport](../lean/ZThree/LabReport.lean)、[LabChallenge](../lean/ZThree/LabChallenge.lean)、[LabUpdate](../lean/ZThree/LabUpdate.lean) 和 [LabTrace](../lean/ZThree/LabTrace.lean) 分别给出合法性、投影请求、供应、实际回复和失败串的语法。数值部分直接使用共同工作中的规范化棋盘、可达记录和真实块。另有三张集合表，分存活动位置、热出口接力和非空追溯的复合图。失败串从后往前编号，另附一个关系来列出其中需要本端点早格的所有肯定请求。

这里把有合格供应却无合法更新也直接列入失败。[ReplyBound](../lean/ZThree/ReplyBound.lean) 在旧资料所在的任意极限层内证明，每份回复也在这一层。证明包括非标准有限个位置、整张初段图和所有复合。于是无回复的检验仍有一级两侧定义。[TraceAnswer](../lean/ZThree/TraceAnswer.lean) 用在任一反例串前添一步的办法证明，真实 $\Gamma$ 的每个合格请求都有合法回复，每个合法回复都仍有 $\Gamma$。

**初两格稳定。** [SupplyRoom](../lean/ZThree/SupplyRoom.lean) 证明，在端点第 0 格切时，供应最后一个实点的位置已由旧父点规定。其余实点都不晚于它，普通实边图位于下一个实点的层。若末出口热，则利用候选值域界和可数封闭把整份供应放回包住原棋盘的任一高层。第 0 格以内不能在本端点切。第 1 格以内若在本端点切，所取供应只需第 0 格。由此先后同步任意两高层中的全部失败串，见 [LowTurns](../lean/ZThree/LowTurns.lean)。该文件的 actual_reflection 现在给出固定方程、请求、高位置链和泛低处反射，不再假设初两格稳定性。

[UpdateUnique](../lean/ZThree/UpdateUnique.lean) 处理集合坐标的唯一性。先由目标行号的内部归纳证位置唯一，再证接力图和全部射线表唯一。[PlayDefense](../lean/ZThree/PlayDefense.lean) 给出以每个挑战的一份显式回复来证明 $\Gamma$ 的引入规则。

以上结论适用于此处的初段改写及有完整低前缀的确定更新。还要在接行、剪枝和投影中实际构造图，证明那些具体引入规则的前提。尚不能由反射定理单独得出展开无穷路径的排除。


## 实际接行及反射的闭合

[PhysicalDefense](../lean/ZThree/PhysicalDefense.lean) 把端点内部的显示码与工作域中的实际棋盘分开。投影后要再显示一次，过程不能把标记本身同顶端标志混同。[ProjectedWin](../lean/ZThree/ProjectedWin.lean) 证明逐步投影，[ChangeLast](../lean/ZThree/ChangeLast.lean) 给出末点提升与删减操作。原先借助最早候选的整图压缩路线没有用在最终结论中。初段接力的替换、相应的回复和合法性由 [Authorize](../lean/ZThree/Authorize.lean) 闭合。

[SeatDefense](../lean/ZThree/SeatDefense.lean) 将任意真实挑战送到旧棋盘并读回，适用于同一处标记后接任意物理后缀的两类阶梯。[BlueBand](../lean/ZThree/BlueBand.lean) 和 [BluePass](../lean/ZThree/BluePass.lean) 提供蓝段的共同检验。[AcrossSeat](../lean/ZThree/AcrossSeat.lean) 和 [SeatEntry](../lean/ZThree/SeatEntry.lean) 为纵向段建立首行和全部早中心的严格上界。[PanelFlight/Seat](../lean/PanelFlight/Seat.lean) 给出该段的实际消去。所有数值构造的集合解释、标准构造的逐步搬运、真算术消去和严格初段结果见[最终说明](equality.md)。
