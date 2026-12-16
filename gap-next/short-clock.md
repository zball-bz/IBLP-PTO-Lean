# 从单个短时钟到全部旧偏移

沿用[整块定理](integers.md)的记号，取 $k\ge0$ 和 $n=k+2$。令 $C_k$ 为 Carry 的 once k，在同一头部底座上，要求一份到
$$
                a\cdot(k+1)+\omega
$$
的严格历史，带有相应的序数地址图与头部锚点，终点只要并集载体。具体公理见 [OpenPoint](../lean/dependencies/Carry/OpenPoint.lean)。

## 结果

[OffsetResult.bounds](../lean/GapNext/OffsetResult.lean) 证明
$$
 \boxed{\rho(1,k+3)<|C_k|<|O_{k+2}|<\rho(1,k+4).}
$$
其中第一个严格号来自已有的 [OpenStrict.above_seed](../lean/dependencies/Carry/OpenStrict.lean)，最后一个见[整块定理](integers.md)。此处新得到的是中间的严格号。对每个 $k$ 有同一份全数域、比较不调用无界搜索的程序，在 $O_{k+2}$ 中可证良序，且序型严格超过 $|C_k|$。按 $k=0$ 得
$$
        \rho(1,3)<|C_0|<|W_0|=|O_2|<\rho(1,4).
$$

还有两个加强。

1. 由 $O_{k+2}$ 个别证明的任意有限多份声明域良序，连同 $C_k$ 放在一起，其可证良序序型的上确界仍然严格小于 $|O_{k+2}|$。见 [InteriorList](../lean/GapNext/InteriorList.lean)。
2. 在上面还可以增加任意有限多条**闭合的严格 $\Sigma_2$ 句子**，只要每条在穷尽版本 $O_{k+2}^{\rm cut}$ 的所有模型中都成立。这里的语法是有限存在前束、有限全称前束和有界矩阵，还允许相应有限合取。见 [InteriorPrefix](../lean/GapNext/InteriorPrefix.lean)、[InteriorPersist](../lean/GapNext/InteriorPersist.lean)、[InteriorLimit.together_wo](../lean/GapNext/InteriorLimit.lean)。因此在共同底座之上，不能只用有限多条这种闭合句就恰好给出穷尽版本的全部模型。这与[已有有限基](integers.md)并不矛盾。后者保留了对每个旧偏移请求局部图的要求。

## 一　选一个足够晚的限层

取穷尽版本的任意模型。给定有限多个参数，各参数已经出现于某个末块旧偏移。用头部的成对运算把参数依次包在一起，只需找到包含这一个对象的传递层。再取严格更大的内部旧极限偏移 $\delta<a$，记 $B$ 为 $a\cdot(k+1)+\delta$ 处的载体。

[OffsetEarly](../lean/GapNext/OffsetEarly.lean) 实际证明 $B$ 中的每个成员都在某个严格更早的末块阶段。给定终点以下的序数，先解出分块地址。前块取末块的 $\omega$ 处作上界，末块则在 $\delta$ 中取更大的偏移。极限层方程和图的一致性给出所需覆盖。此处的 $B$ 是宇宙内的集合，可以直接当作外部有界分离的量词界。

利用 $\delta$ 中每个偏移的后继仍在 $\delta$ 内，可对有限多个赋值参数取共同的早层，再在紧接着的层里作定义。由此证明 $B$ 内有成对、并集和有界分离等基本运算。连做两次后继构造即可容纳积中的所有有序对。$B$ 含有 $A,a,\omega$，内部所见旧对象与原头部逐个对应。见 [OffsetBasic](../lean/GapNext/OffsetBasic.lean)、[OffsetGround](../lean/GapNext/OffsetGround.lean)、[OffsetPairs](../lean/GapNext/OffsetPairs.lean)。

## 二　同一个有限检验适用于所有这些限层

对基础语言的旧公理，允许两种有限证据之一。

* 在两块穷尽版本中，旧集合已有子集的回收与旧域上函数图的像闭合已证明。两条都下传至 $B$。对图的情形，其全部输入、输出都在旧头部，故同一图项的读取双向一致。
* 在三块及更高的穷尽版本中，已存在[两块模型的集合证书](integers.md)。把其载体也列入要求 $B$ 包含的参数。该证书的有效性通过同构下传。

两种证据的析取足以核验旧头部所有公理。再用[两块反射](upper.md)中的有限赋值运算恢复外层有界分离。于是给定有限附加公理表 $L$，得到同一份有限检查规格，其任意模型都满足共同底座和 $L$。

设 $L$ 具有以下性质。在每个穷尽模型中，都存在有限多个参数，使包含它们的任意上述 $B$ 满足 $L$。则[统一比较引理](../lean/GapNext/OffsetSeparate.lean)给出
$$
  |\mathrm{Base}+L| < |O_{k+2}|.
$$
其要点是以 $B$ 为界进行内部有限名字表的归纳。只有原模型需要执行这项归纳，$B$ 自身只需具有有限表的延长运算。检验的标准良基性从整块标准数放置、穷尽截断、所选 $B$ 三步得到。全程没有把模型内部的任意公式当成外部有限公式。

取 $L$ 只有 $C_k$ 的附加公理。先将相应的分块地址图与末块 $\omega$ 偏移处的完整局部历史列入参数。它们的读数对 $B$ 绝对。再在 $B$ 内删除最后一行的满足数据，保留并集载体。于是得到所需的严格时钟。见 [OffsetMoment](../lean/GapNext/OffsetMoment.lean)。

## 三　加入有限多个良序及严格两块前束

原宇宙中已经验证的良序也在 $B$ 中成立。数域用相同的旧头部读取，$B$ 里任一归纳所用的数集也是原宇宙中的数集。见 [InteriorWO](../lean/GapNext/InteriorWO.lean)。

对于闭合的严格两块前束，先在原模型取有限存在块的见证，将它们加进参数。余下全称量词缩域后仍为真，有界矩阵在传递子结构中真值相同。有限合取则把见证列表合并。因此全部加强仍满足上一节的条件。这一论证没有处理把有界全称量词放在存在见证之前而可能需要同时选取一整族见证的语法。

## 四　逐程序共尾列

[InteriorSequence](../lean/GapNext/InteriorSequence.lean) 还给出严格递增的 $T_0,T_1,\ldots$。起点 $T_0=C_k$。每个 $T_i$ 只比 $C_k$ 多有限多条 $O_{k+2}$ 已证的 WO 句。在每一步加入一份统一分隔程序的 WO 句，保证严格增加。另外按自然数依次考虑每一对域与关系程序，若是 $O_{k+2}$ 可证良序的一个合法呈示，也加入其 WO 句。这一步是外部选择，没有声称可判定。对每份 $Q$ 有
$$
 O_{k+2}\vdash\mathrm{WO}(Q)
 \quad\Longleftrightarrow\quad
 \exists i\ T_i\vdash\mathrm{WO}(Q),
 \qquad \sup_i |T_i|=|O_{k+2}|.
$$
取 $k=0$ 即得到 $W_0$ 的同码良序后果和序数的共尾列。该列的构造使用 $O_{k+2}$ 本身的可证性，尚不能据此确定十二项词的等式。

## 复核

在[整块证明](integers.md)后依次编译 [32 个限层与反射模块](offset.modules) 和 [7 个后继比较模块](interior.modules)。参数为 Lean 4.33.1、关闭隐式变量、警告视为错误。本线联合重放涉及 395 个模块、6,461 个不同声明。除[整块证明](integers.md)所列的四个运行时辅助项，无其他跳过。本文各主定理的公理报告仅含 propext、Classical.choice、Quot.sound。
