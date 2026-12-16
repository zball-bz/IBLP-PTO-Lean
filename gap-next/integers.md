# 所有有限整块的严格间隔

记共同头部的序数高度为 $a$。沿用[弱递归](weak.md)与[两块统一反射](upper.md)的语言和递归域良序约定。对每个外部固定的 $n\ge2$，$O_n$ 供给末块各个旧偏移的局部历史，$O_n^{\rm cut}$ 加上这些局部载体穷尽宇宙。$N_n^{-}$ 要求局部载体有一个共同集合界。$N_n^{+}$ 要求直到 $a\cdot n$ 的严格历史，最后一层只读并集载体。

[IterateWindow.labels](../lean/GapNext/IterateWindow.lean) 和 [IterateResult.strict_all](../lean/GapNext/IterateResult.lean) 给出
$$
  \rho(1,n+1)<|O_n|=|O_n^{\rm cut}|
  <|N_n^-|=|N_n^+|=\rho(1,n+2).
$$
第一个严格号取自 [Carry.OpenStrict](../lean/dependencies/Carry/OpenStrict.lean)。第二个严格号适用于所有有限块数，包括 $n=2$。Lean 中相应参数为 $k=n-2$。

还有逐程序见证。给定 $n$，有同一份全数域良序 $P_n$，比较程序不调用无界搜索，满足
$$
 |O_n|<\operatorname{otp}(P_n)<\rho(1,n+2).
$$
$N_n^-,N_n^+$ 及 $O_n$ 加上一条指定的收集要求都证明它良序，$O_n$ 和 $O_n^{\rm cut}$ 均不证明。收集要求使用 [Carry.BareStep](../lean/dependencies/Carry/BareStep.lean) 的 oneMore。见 [strict_program](../lean/GapNext/IterateResult.lean)。程序的存在对每个外部 $n$ 分别成立，未从证明抽取十进制程序号。

## 高块数如何得到有限基

[IterateWindow.basis](../lean/GapNext/IterateWindow.lean) 在同一套一阶集合语言中为 $O_n^{\rm cut}$ 给出有限列表，**模型完全相同**。与未加穷尽的 $O_n$ 比较时，只使用逐程序良序等价。

两块用[原先 28 条有限基](upper.md)。从第三块起，开放供给已经包含一份两块严格历史。把它的末载体记为 $b$。前两块截断的所有对象恰是 $b$ 的成员，所有旧对象都在其中。

1. 用一条一阶句要求存在这样的 $b$，覆盖所有旧对象，并要求上面 28 条在 $b$ 上都成立。翻译时先将存在量词限在 $b$ 内，公式的自由赋值槽也用有界全称量词逐个封闭。$b$ 的变量号高于整份有限列表读写的所有槽。见 [IterateRestrict](../lean/GapNext/IterateRestrict.lean) 至 [IterateProof](../lean/GapNext/IterateProof.lean)。
2. 从这条句恢复完整头部模式。$b$ 内部识别的旧对象与当前全部旧对象逐一对应，成员关系相同。通过同构转移头部的任意分离和替换。见 [IterateCarrier](../lean/GapNext/IterateCarrier.lean)。
3. 大宇宙的有界分离仍由有限赋值运算推出。所需积和传递包络由层图和穷尽提供。将这些运算连同基本公理、开放供给与穷尽写入列表。见 [IterateBasis](../lean/GapNext/IterateBasis.lean) 与 [IterateExact](../lean/GapNext/IterateExact.lean)。

这里仅在 $b$ 上使用两块的子集回收。未用也未断言旧实数域在全部更高层都保持不变。

## 标准数上的可靠性

统一分隔程序会收到任意编号，需要独立保证其所接受的关系在通常自然数上良基。

[IterateFirst](../lean/GapNext/IterateFirst.lean) 取普通自然数、所有自然数子集和小于 $\omega_1$ 的序数，作为上游辅助理论的三种对象。沿有限带号和可数序数的字典序作递归，得到每个受护方程的完整解。相同带号的递归调用只能查看严格更早的坐标，较低带号的表已经全部可用。任意数列的可数序数都有严格可数上界。见 [IterateSolution](../lean/GapNext/IterateSolution.lean)。

对给定块数选上游已打包的程序。完整解满足其稀疏版本的方程，由上游的分情况构造得到 $N_n^+$ 在通常数上的放置。见 [IteratePlaced](../lean/GapNext/IteratePlaced.lean)。这项放置保留算术读取，并能把旧头部中的数域排名拉回全部普通实数所解释的归纳。因此可据有限检验推出通常意义的良基性。见 [IterateAccept](../lean/GapNext/IterateAccept.lean)。

## 对同一份证明去掉真算术

把[两块证明](upper.md)中的有限检验与合并程序改成接受一份任意给定的有限规格。每个规格提供有限列表、一阶性证明，以及任意模型中怎样从列表读出头部与目标理论。有限检查器的语法树、位地址、紧致性和内部有限名称表继续复用。末载体代表整个开放截断的引理及名称表引理已适用于任意有限块数。程序汇合处见 [IterateDominates](../lean/GapNext/IterateDominates.lean) 和 [IterateProved](../lean/GapNext/IterateProved.lean)。

每个 $N_n^+$ 加真算术的模型均能证明对应合并序的归纳。对该单一序使用上游真算术消去，得到上述 $P_n$。所以取弱侧所有程序的上确界后，强侧仍有一份严格超过它的可证良序。

## 复核范围

接在 [统一反射](ceiling.modules) 和 [17 的结构分界](shutter.modules) 后，按 [本组 28 个模块](iterate.modules) 编译。Lean 4.33.1 关闭隐式变量，警告视为错误。本线联合重放覆盖 356 个模块，6,008 个不同声明。四个构造公式的递归函数各有一个 Lean 自动生成的运行时辅助项不进入内核重放，名称为 patch、cover、bundle 和 listBound 下的 _unsafe_rec。相应逻辑定义和证明均正常重放。主定理的公理报告仅含 propext、Classical.choice、Quot.sound。
