# 固定的可数序数时钟与有限薄截断之并

这里的 $S_0$ 是[Strong.Theory](../lean/Strong/Theory.lean) 中的 `Strong.S`。它以 $T_0$ 为底，对每个低型步进式同时求解模型所承认的**全部**数域良序呈示。阶段是一对实数 $I,E$，分别给出域和比较关系。先后关系要求有实数表示从一个良序到另一个真主初段的同构。先前的回答作为一个族输入下一步。同一序型的不同呈示不相互读取，步进公式仍可分别读取它们各自的两个代码。允许任意给定参数，不增加额外的选择模式。

令 $N^+_n$ 为采用共同旧头部的正整数薄截断理论，$N^+_*=\bigcup_{k<\omega}N^+_{k+1}$。对每一份指定域和比较程序的递归呈示 $Q$，
$$
 S_0\vdash\mathrm{WO}(Q)
 \quad\Longleftrightarrow\quad
 N^+_*\vdash\mathrm{WO}(Q)
 \quad\Longleftrightarrow\quad
 \exists k\ N^+_{k+1}\vdash\mathrm{WO}(Q).
$$
向右见 [StrongUpper/Upper](../lean/StrongUpper/Upper.lean) 的 `to_union`、`finite_block`，向左见 [Strong/Lower](../lean/Strong/Lower.lean) 的 `from_union`、`from_finite`。程序在每一步保持不变。于是
$$
 |S_0|_{\mathrm{WO}}=\sup_k |N^+_{k+1}|_{\mathrm{WO}}=\alpha_{1\text{-}Y}=R(02).
$$
[有限证明支持](../lean/Bridge/External.lean) 给出中间的共尾性，[$02$ 的下界和两种程序口径](../lean/Strong/Window.lean) 中的 `lower02`、`primitive_eq` 采用共同的 1-Y 序型。这里的结论限于上述低型递归。它不涉及任意实数域上的良序递归，也没有把 $\mathrm{KP}+\omega_1$ 与它等同。

## 上界的构造

给定满足全部正整数截断的共同模型，记旧头部为 $A$。在 $A$ 中取数和实数。取族时允许有限串旧序数上的递归，每段都走过 $A$ 的全部序数。状态由一个旧序数和任意旧对象组成，前者作为时刻，后者记录全部输入。

1. [ClockSolve](../lean/StrongUpper/ClockSolve.lean) 对每个外部固定的段数 $m$，只用 $m+1$ 块的全局截断就为这种有界递推提供解及环境中有界可定义的读法。端点处的表只需检验严格在先的回答。任意两个正确前缀在公共段上一致，因为若存在差异，在首个相异段能取到首个相异的旧序数。选取首个序数用环境内的分离和基础。这里没有假定旧序数从外部看也是良序。
2. [Expr](../lean/StrongUpper/Expr.lean) 把对旧对象的询问写成布尔操作、已给旧关系、递归表查询和带旧关系条件的存在量词。用有序对记录多元输入。[Runs](../lean/StrongUpper/Runs.lean) 和 [Composition](../lean/StrongUpper/Composition.lean) 给出整个计算唯一、前缀保持及独立程序的串接。[Relative](../lean/StrongUpper/Relative.lean)、[Last](../lean/StrongUpper/Last.lean) 还允许一个暂时自由的族谓词，能将它变成新增末段严格较早时刻的回答。故不同参数所用的程序可先合成同一份有限计算，再追加一段。
3. 数集概括需要额外论证。仅有环境中的一张表，不保证其数值截面属于旧头部。[Hull](../lean/StrongUpper/Hull.lean) 和 [Reflection](../lean/StrongUpper/Reflection.lean) 为有限个公式的每个存在子式登记一次取见证要求，输入把当前时刻及参数配成一对。用 [RealGap/Witness](../lean/RealGap/Witness.lean) 得到一个旧的传递层 $C$，含所有数并对有序对封闭。在 $C$ 中只限制这些出现的存在量词。没有递归表参数的旧关系仍用整个 $A$ 的解释。
4. 按段数归纳取回整张表在 $C$ 上的限制。前段已有旧表示。对本段，称旧对象 $g$ 为到 $q$ 正确，若对所有时刻不超过 $q$ 且地址在 $C$ 中的项，它满足限制后的方程。[OldCompare](../lean/StrongUpper/OldCompare.lean) 对首个相异时刻作内部归纳，证明每个这样的 $g$ 在所称的范围与真实解一致。令 $U(z)$ 表示存在一份到 $z$ 所在时刻正确的旧对象且其回答为真。这个谓词属于旧头部的语言。把它放入本段步进式，再对 $C$ 作一次旧分离得 $g_*$。若 $g_*$ 在所有较早时刻正确，$U$ 在这些时刻与真实解一致，故 $g_*$ 也在当前时刻正确。再用同一旧序数归纳即可。[OldUnion](../lean/StrongUpper/OldUnion.lean) 与 [OldReal](../lean/StrongUpper/OldReal.lean) 由此把任意固定有限程序的数值截面取回为一个旧实数。没有一次性收集所有正确前缀。
5. [Model](../lean/StrongUpper/Model.lean) 将族解释为由上述有限计算定义的旧实数谓词，按外延相等。[Formulas](../lean/StrongUpper/Formulas.lean) 核验任意低型式，包括带族参数的数和实数量词。族概括用表达式闭包，数集概括用前一步的旧实数回收。于是得到 $T_0$ 的模型。
6. [Rank](../lean/StrongUpper/Rank.lean) 由每个已认可良序的最小元性质，在头部对该域坍塌，得到一个旧序数作时刻。[Strict](../lean/StrongUpper/Strict.lean) 证明若有真主初段同构，则两端任取的这样一对见证都严格有序。这一步在源域取秩图不一致的最小点，逐个转移前驱，排除不一致。
7. [Scheme](../lean/StrongUpper/Scheme.lean) 在新段中把 $I,E,x$ 分别保留在输入里。取最终回答时，只读证书正确的时刻。取限制时再检验真主初段关系。由严格性，限制中每个合法地址确实已经计算，故用严格在先部分读出的结果与完整表上的相应限制相同。不同代码无需共享同一输出。
8. 应用 $S_0$ 的原良序证明得到旧实数上的最小元性质，再用 [OldRanks](../lean/JointNext/OldRanks.lean) 把坍塌图传到环境实数。于是同一程序在每个共同模型中成立。用一阶完备性以及[有限证明支持](../lean/Bridge/External.lean)即得上界。

## 复查和界限

在 `lean` 中运行核验脚本，固定的上游版本同[三阶概括](equality.md)。

~~~sh
python3 -B verify2.py --module StrongUpper.Upper --module Strong.Lower --pto "$pto" --iblp "$iblp" --jobs 4 --with-upstream
~~~

上界不假定真算术或所有环境实数都在头部。头部的选择、遗传可数性、可构性与环境中没有从 $\omega$ 到旧高度的满射，来自原定义的 `Bare.Ground`。它们由所比较的薄截断理论给出，没有加入 $S_0$ 本身。
