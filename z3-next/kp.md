# KP、第一不可数序数与有限薄截断

采用 [KPLevels.Theory](../lean/KPLevels/Theory.lean) 中的纯集合论公理 $K$ 和 $K^L$。$K$ 为含无穷、全公式集合归纳、$\Delta_0$ 分离、$\Delta_0$ 收集及第一不可数序数存在的 KP。$K^L$ 再要求每个对象出现在一张可核验的构造历史中。公式使用固定上游的实际解析、赋值域和 Tarski 真值表。无外部良基、标准自然数或满幂集假设。

## 在 iBLP 中的位置

取固定的可数序数时钟 $S_0$，补稿 §8 允许沿任意已有实数子域良序递归的系统记为 $R_{\rm real}$。令 $Y_\omega$ 表示上游弱岩浆、无提取的 $\omega$-Y 序型。$R(s)$ 表示 iBLP 在地址 $s$ 的严初段秩。总入口 [Location](../lean/KPLevels/Location.lean) 给出

$$
\begin{gathered}
 |S_0|=R(02)<Y_\omega,\qquad R(030111)\leq Y_\omega,\\
 Y_\omega\leq |K|,\qquad
 Y_\omega\leq |R_{\rm real}|\leq |\Pi^2_1\text{-}\mathrm{CA}_0|=R(0302).
\end{gathered}
$$

其中程序级别的分离见 `Schema.same_separator`。有同一个无搜索比较程序，其序型严格超过 $R(02)$，且 $K$ 与 $R_{\rm real}$ 均证明其良序，$S_0$ 不能证明。这里没有把 $030111$ 认成 $\omega$-Y 的精确值，尚未比较 $K$ 和 $R_{\rm real}$ 的直接大小。

## 不要求 V=L 的结论

[KPLevels.KLower](../lean/KPLevels/KLower.lean) 和 [KPLevels.FirstSpectrum](../lean/KPLevels/FirstSpectrum.lean) 已把以下结果证明到**逐程序**的程度。三份良序证明使用同一个递归域和比较程序。

$$
\mathrm{WOTh}(K)=\mathrm{WOTh}(K^L)=\mathrm{WOTh}(K+\mathrm{Sep}_{\omega}(\Sigma_1)),\qquad
\mathrm{WOTh}(S_0)\subseteq\mathrm{WOTh}(K).
$$

这里的 $K$、$K^L$ 通过 [KNamed](../lean/KPLevels/KNamed.lean) 和 [Theory](../lean/KPLevels/Theory.lean) 的保守命名扩充读取上游良序句。$K$ 中供算术解释使用的旧头部是内部构造宇宙的 $L_{\omega_1^L}$。第一不可数序数公理本身仍在环境中解释。证明允许 $\omega_1^L$ 在环境中可数，也允许环境有不可构实数。严格不等式的证明还要使用所有有限维的薄截断。

以下关系也都保留原来良序句的程序。

$$
\mathrm{WOTh}(S_0)\subseteq\mathrm{WOTh}(R_{\mathrm{real}})
\subseteq\mathrm{WOTh}(\Pi^2_1\text{-}\mathrm{CA}_0),\qquad
\mathrm{WOTh}(R_{\mathrm{real}})\subseteq
\mathrm{WOTh}(K+\mathrm{Sep}_\omega(\Delta_2))
\subseteq \mathrm{WOTh}(K+\mathrm{Sep}_\omega(\Sigma_2)).
$$

语法见 [RealClock](../lean/KPLevels/RealClock.lean) 和 [RealTheory](../lean/KPLevels/RealTheory.lean)。三个传递分别见 [RealLower](../lean/KPLevels/RealLower.lean)、[FirstUpper](../lean/KPLevels/FirstUpper.lean)、[RealUpper](../lean/KPLevels/RealUpper.lean)。分离采用允许集合参数的严格前束定义，见 [SecondSpectrum](../lean/KPLevels/SecondSpectrum.lean)。最左边的包含已由同一份程序见证为严格。对补稿中 $|R_{\rm real}|<|K+\mathrm{Sep}_\omega(\Delta_2)|$ 的严格号，仍需要在目标理论内统一核验所有内部证明，或另找严格性论证。在现有模型内对每个外部固定公式构造解，只足以得到此处的包含。

## 在构造性条件下的中间结论

在 $K^L$ 中，记 $w$ 为自然数集，$a$ 为第一不可数序数，$D$ 为全部已有实数。

* [KPLevels.Stages](../lean/KPLevels/Stages.lean) 与 [KPSep.Result](../lean/KPSep/Result.lean) 给出带任意已有集合参数的 $\Sigma_1$ 在 $w$ 上分离。对每个有界全关系，[KPLevels.Choice](../lean/KPLevels/Choice.lean) 给出集合形式的选择图。[KPLevels.Wellorder](../lean/KPLevels/Wellorder.lean) 为每个已有集合构造内部良序。
* [KPLevels.Names](../lean/KPLevels/Names.lean) 得到一个集合，记录从 $a$ 到实数的单射的各位。[KPLevels.LevelSize](../lean/KPLevels/LevelSize.lean) 得到 $L_a\hookrightarrow a$。[KPLevels.Reals](../lean/KPLevels/Reals.lean) 证明 $D$ 是集合且 $D\subseteq L_a$。[KPLevels.Head](../lean/KPLevels/Head.lean) 更精确地证明 $L_a$ 恰由属于某个可数传递集的对象组成。
* 若另有带参条件式 $\Delta_2$ 在 $w$ 上分离，[KPLevels.Result](../lean/KPLevels/Result.lean) 和 [KPLevels.RealOrder](../lean/KPLevels/RealOrder.lean) 给出所有 $a$ 子域上的线序，以及所有实数子域上的线序，都有一份集合形式的下降列或到某一内部序数的同构。在这些域上，无下降列、每个非空子集有最小元、有序数同构三者等价。两项严格 $\Sigma_2$ 定义的补关系只要求在 $w$ 上成立。这一段尚未把带参模式缩减到单个无参实例。
* [KPLevels.Lower](../lean/KPLevels/Lower.lean) 取 $K^L$ 的保守命名扩充，以便原封不动采用上游的递归呈示和良序句。每个外部固定的正整数薄截断 $N^+_{k+1}$ 的所有可证良序都能逐程序传入此理论。因而
  $$
  R(02)=\alpha_{1\text{-}Y}=|S_0|_{\rm WO}\ \leq\ |K^L|_{\rm WO}.
  $$
  这里 $S_0$ 采用[固定可数序数时钟](strong.md)。同程序包含由 `Schema.from_clock` 给出。这个不等式未断言严格性，也未将任意实数子域良序递归与固定时钟合并。

## 几处证明细节

**内部真值。** 用 [Closure](../lean/KPLevels/Closure.lean) 的自然数轨道取包含指定对象和 $w$、传递并对并与无序对封闭的集合。对任意内部公式码处理它的解析树。子式距离父式四或六次隶属，故把归纳谓词在固定深度上同时加强即可在普通 KP 中归纳。由此得到赋值域、局部真值及历史的绝对性。对每张历史的各层，属于该层的序数都小于层号。取含任一指定序数的历史并限制到该序数，便得到存在且唯一的层表。图的检验可放入一块存在量词后的有界公式中。

**有限定义与选择。** 给定一张包含所需集合的历史，在传递辅助域内，以域中的序数作字母。按内部自然数构造逐深度的三元运算表。标志 $0$ 复制原值，$1$ 添入一个元素，$i+2$ 根据第 $i$ 层的实际真值表和公式、参数取得所定义的子集。按每个对象最小生成三元组排序，从第一份含该候选的深度取见证。每次比较最小三元组只需三次内部最小化。所有公式码和内部有限参数列可由这样的运算产生。这个论证得到集合上的良序，没有使用全宇宙选择类。

**计数。** 对 $a^2$ 按最大坐标、首坐标和末坐标的字典次序排序。若有未获序数排名的点，对三个坐标依次求公式意义下的最小值。所有更早点都已有排名，收集相容排名并拼接，得到矛盾。每个真前段包含于某个 $(\xi+1)^2$，其单射由 $\xi\hookrightarrow w$ 及自然数配对导出，故每个排名都小于 $a$。由此给出叶和三元节点的互斥数码。固定 $L_a$ 的历史，只取小于 $a$ 的序数为字母。把各内部有限深度所得的部分赋值表取并，相容性保证单值。对每个对象取最小有效码，就得所需的反向单射。

**凝聚。** 要使一个实数出现在可数层，只需在一张实际历史上反射一个固定的一阶检验式。对它的每个存在子式登记一项取见证要求。用上一步的有限项方法，在自然数上编码一份包含所需参数及每个自然数的集合，同时满足这些要求，并对配对、取并、识别不同元素的见证和取并的中介见证封闭。对受限隶属关系做集合形式的 Mostowski 坍塌。局部坍塌在交上相合，普通集合归纳和有界收集即足够。坍塌固定自然数和指定实数，检验式的真值也被保留，因此得到可数历史。若指定的是一个属于可数传递集的对象，再把该传递集的每个成员按给定单射加入包，坍塌就固定整个传递集。反向包含通过可数层历史的行域之并为可数传递集证明。

**有限块。** $L_a=\mathrm{HC}$ 导出头部的全分离、替代、选择、可数性和自身可构性。替代时，固定公式在头部的解释在环境中有界；像有可数域作标号，像中对象的可数传递覆盖可同时收集。由此得到上游全部头部公理。用内部字典序求得 $a\cdot n$ 对应的乘法图，将层图终端记录去掉，头部锚点不变。该论证没有在理论中另加任何有限块公理。

## 取消 V=L 的方式

[Layers](../lean/KPLevels/Layers.lean) 从纯 KP 开始，在任意集合上建立所有内部有限赋值及唯一真值表。它对每个合法解析码先做局部表，再以有界收集覆盖全部码，最后拼接。对任意内部序数，先收集并合并所有更短的历史，再添一行。由此真正得到每个序数的构造层。其成员关系是 $\Sigma_1$ 的。对固定公式得到任意有限参数的定义能力，并由此证明各层传递、单调、含有层号以下全部序数。

[InnerKP](../lean/KPLevels/InnerKP.lean) 和 [ClassAbsolute](../lean/KPLevels/ClassAbsolute.lean) 证明内部 $L$ 与环境同序数、同自然数，满足 KP 和 $V=L$。在 $L$ 中对有界公式进行收集时，把见证和它的层号一同在环境中收集，再取共同的层号上界。全公式集合归纳则用 $L$ 的定义逐式相对化。给定环境中的第一不可数序数，在 $L$ 中它仍不可数，足以取得 $L$ 自己的第一不可数序数。良序转回使用 [CarryWO](../lean/KPLevels/CarryWO.lean) 中的新旧实数域比较，旧头部中的排名在任何新增实数下仍排除下降。

带参条件 $\Delta_2$ 分离在环境中足以证明内部 $L$ 的排名或下降列原则，见 [Return](../lean/KPLevels/Return.lean)。若 $a=\omega_1^L<b=\omega_1$，则环境有 $a\hookrightarrow\omega$，因而 $L$ 中没有 $b\hookrightarrow a$。在 $L$ 内对一条无下降列的线序依次取最小剩余点，不可能遍历到 $b$。若 $a=b$，先把 $L$ 中的路径计算相对化为环境中的严格 $\Sigma_2$ 定义，在环境中形成下降列。若这条下降列在 $a$ 中无界，就能用 $L$ 中同时选出的可数证据及这条列把 $a$ 射入 $\omega$。所以它有一个小于 $a$ 的界。限制到这个界以内后，$L$ 的排名在环境中仍有效，再次排除了下降。整个论证没有把环境里的实数认作可构实数。

实数子域递归的上界取已有实数集为第三类对象，允许该域在内部为真类。实数子域无下降时，已有排名。沿排名归纳合并旧解，在每一步把此前各行配成一个实数集。低型公式以实际数集和实数域作量词界，并按该实数集解释历史参数。于是得到所有外部固定递归实例的解。另一方面在第三阶概括中，按存在部分解定义已计算的阶段和命中关系，一块存在族量词足够。

## 为什么得到弱 $\omega$-Y 这一共同下界

[PhaseKey](../lean/KPLevels/PhaseKey.lean) 使用上游 `HeadClock.Phase` 原有的有限维字典序，保留前导自然数、每个序数坐标和两个内部数码计数器。地址由旧域里的实际有序对编码。每个外部固定维数 $k+1$ 都有一张内部可核验的调度表。

* 在实数域递归系统中，[OldPayload](../lean/KPLevels/OldPayload.lean) 先给任一旧对象一份可构实数呈示。它在内部 $L$ 中取可数传递覆盖和枚举，再把枚举上的隶属关系编码为一个可构实数。对同一地址取首个这样的实数，作为实数子域良序中的一个点。任一已有族对该序的限制均有最小点，因为其命中的地址构成在环境中有界可查的类。由 [PhaseRecursion](../lean/KPLevels/PhaseRecursion.lean) 一次求解完整调度，得到每一维原始薄理论的同程序传递 [OmegaLower](../lean/KPLevels/OmegaLower.lean)。
* 在 $K^L$ 中，[PhaseMinimum](../lean/KPLevels/PhaseMinimum.lean) 将最小反例法推广到包含无界量词的固定定义。若有未能排名的地址，就有首个未能排名的地址。收集其所有前驱已有的排名会得到它自己的排名。故可由 [PhaseKernel](../lean/KPLevels/PhaseKernel.lean) 直接作同一个递归。上游提升定理和排名转移给出每一维的同程序包含，见 [OmegaK](../lean/KPLevels/OmegaK.lean)。

最后用上游 `Original.sup_eq_omega`，再用 [WeakBounds](../lean/YNext/WeakBounds.lean) 的 `address_upper` 把下界返回实际地址 $030111$。

## 核验入口

在 `lean` 下使用同一份固定提交的 WO-PTO-Lean 和 IBLP030 源。

~~~sh
python3 -B verify2.py --module KPLevels.Location --pto "$pto" --iblp "$iblp" --jobs 4 --with-upstream
~~~

`Schema.base_iff` 对照原始有界收集和全公式归纳。使用相同底层论域并显式命名 $w,a,L_a$ 得到 `Schema.Marked`，`Schema.expand`、`Schema.forget`、`Schema.conservative` 核验其对纯集合句的保守性。对应 $K$ 的同一核验见 `Schema.name_conservative`。
