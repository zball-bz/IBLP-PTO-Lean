# 第一整数点、弱递归与 TBMS

固定[三阶演算](../lean/ThreeSort/Tower.lean)，$Z_2$ 是同一算术签名上全二阶概括加集合归纳，$W_0$ 是[沿数域良序的低型递归](../gap-next/weak.md)。序数一律按严初段。下列结果均为 Lean 定理，不使用关于 TBMS、弱递归的七项或十二项 1-Y 词猜测。
$$
\begin{gathered}
 R(01)=\rho(Y(1,3))=|Z_2|=|T_0|\\
 <\operatorname{otp}(\mathrm{TBMS})<J_7<|W_0|
   =|O_2|=|T_W^*|<\rho(Y(1,4))=R(022)<R(02).
\end{gathered}
$$
$J_7$ 在此表示 [SpineOrder.rank 7](../lean/GapNext/JState.lean)，与前稿的 IBLP 接缝点 $J_q$ 无关。TBMS 取上游 [TBMS.PTO](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/TBMS/PTO.lean) 的标准式原生次序，使用 [GapNext.DynamicClosure](../lean/GapNext/DynamicClosure.lean) 中的严格下界。另有 $|\mathrm{BMS}|<|\mathrm{TBMS}|$ 的上游证明。本节校准 $Z_2$ 时没有调用 BMS 等式。

关于 $022$，此处合并了后续的[整数点等式](../lean/YNext/BandsExact.lean)。

## 第一整数点的证明

[BaseSpectrum](../lean/ZThree/BaseSpectrum.lean) 证明三阶 $T_0$ 对原二阶句保守。[First](../lean/JointNext/First.lean) 进一步证明，每个原始域、关系编号都保留下来时，
$$
 Z_2\vdash\mathrm{WO}(Q)\quad\Longleftrightarrow\quad
 N^-_1\vdash\mathrm{WO}(Q).
$$
这里 $N^-_1$ 就是 [Bare.minus 1](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/BareGap/Theory.lean#L199)。

从左到右，在任意旧头部中，把二阶数变量限于 $\omega$ 的成员，数集变量限于 $\omega$ 的已有子集，程序谓词用头部纯集合论计算式。第 1 号槽保留给 $\omega$，第 2 号槽不自由出现，故头部的全分离逐式给出二阶概括。这一步即使在外部存在新实数时也可完成。[HeadTruth](../lean/JointNext/HeadTruth.lean) 与 [OldArithmetic](../lean/JointNext/OldArithmetic.lean) 分别给公式解释和算术模型。把声明域以外的数按自然次序垫在前面，对所得关系的每个旧子集取极小元。头部的坍塌定理得到真实存放在其中的排名图。若外部有违反归纳的数集，用外部有界分离取失败点的秩像，基础公理给出极小失败秩，矛盾。见 [OldRanks](../lean/JointNext/OldRanks.lean)。这里没有把“所有外部实数都在旧头部”加进假设。

从右到左，给定 $T_0$ 模型，取有点图商中的遗传可数可构部分。若有首个不在该部分的序数，已有有界情形的模型放置可用。否则取 [RichGround](../lean/GapNext/RichGround.lean) 给出的共同头部与解释。两种情形均获得足以验证第一整数点的模型。将排名沿嵌入传回原数集域。没有在这一步使用 $W_0$ 的递归公理。最后用上游的[整数点定理](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/BareGap/Exact.lean#L31)和 [YNext.One](../lean/YNext/One.lean) 两向几何比较得 $R(01)=|Z_2|$。

## 递归程序与本原递归程序

[Recode.equivalent](../lean/Recode/Equivalence.lean) 证明，对任何包含带标记 $T_0$ 的扩张 $\Gamma$，
$$
 \operatorname{size}_{\mathrm{PR}}(\Gamma)
 =\operatorname{size}_{\mathrm{rec}}(\Gamma).
$$
更强地，每个可证明的递归呈示，都有严格更长的可证明本原递归呈示。该定理保留理论，允许改变程序和序型。它与前面的同码比较用途不同。

1. [Time](../lean/Recode/Time.lean) 为数 $n$ 附上比较程序在所有输入 $u\le\langle n,n\rangle$ 停机的最早共同时间。先把原来的域外元素垫在前面，故这时程序是全域总的。判定候选时间最早只需有界检查。比较两个有效名时用两项时间之和作界。取第一坐标是其域到旧序的同构。
2. [Transport](../lean/Recode/Transport.lean) 在有真算术的模型中逐项解释投影。对新名上的任意数集 $Y$，按低型概括取旧数集 $\{n:\forall i\ (\text{有效}(i)\land\pi_1(i)=n\Rightarrow i\in Y)\}$。用原序上的归纳推出新序上的归纳。
3. 真算术中只需有限多个句子。用[历史树上的保护程序](../lean/IBLPHistory/Guard.lean)使假想下降路径自身携带这些句子的核验证据。标准情况下证据存在，树序型严格增大，故消去真算术后原有下界保留。

[Conventions](../lean/JointNext/Conventions.lean) 将此应用到 $Z_2$、$W_0$ 和三阶片段。对包含 $T_0$ 的良序谱，无最大元也由同一严格改进得到。

## 读出位置

[Window](../lean/JointNext/Window.lean) 与 [TBMS](../lean/JointNext/TBMS.lean) 给出开头的区间和下列加强。

* 有 $W_0$ 可证而 $Z_2$ 不可证的本原递归良序，其序型严格大于原生 TBMS 的序型。
* $W_0$ 可证的每个个别良序都严格低于 $\rho(Y(1,4))$。进一步用[统一反模型检验](../gap-next/upper.md)得到这批良序的上确界也严格小于该点。
* TBMS 在 1-Y 中的唯一秩位置有前缀 $1,3$ 且至少还有一项。TBMS 与 $W_0$ 的序数在 IBLP 中均有唯一标准图，至少五行，前四行正是 $01$。本结论没有确定第 5 行。确定具体 Y 词和确定精确 IBLP 图仍需比这些界更细的比较。

## 两块开放截断的严格定位

[Strict](../lean/JointNext/Strict.lean) 将[十一项下界](../gap-next/sixteen.md)与[共同上界的分离见证](../lean/GapNext/CeilingSame.lean)拼到一起。令 $\alpha=|W_0|$。由原生 1-Y 的序型定义及严格上界，存在唯一生成词 $v$ 使 $\rho(v)=\alpha$。于是有
$$
 (1,3,4,2,5,8,10,4,9,14,16)<_{\rm lex}v<_{\rm lex}(1,4).
$$
它必以 $1,3$ 开头。末两项为 $17,10$ 的猜测词满足这个必要条件。这里仍未得到 $v$ 的全部数字。

也有唯一的标准图 $X$ 给出 $R(X)=\alpha$，有 $01$ 物理前缀且 $R(X)<R(022)$。对[本次翻译](../y-next/embedding.md)有
$$
 \rho(Y(1,3))<\rho(\mathrm{decode}(X))\le\rho(v)=\alpha
   \le R(\mathrm{translate}(v)).
$$
左侧的严格号用到了 $01$ 两种记号的精确校准。右侧两项由保序嵌入和回译的极小性得到。若希望用该翻译直接认出目标，仍须给出新的秩上界。

严格切开两块的关键差别是能否把全部旧指标所请求的局部层放在同一个集合界内。在这里的形式理论中，加入该界得到的 $\mathrm{oneMore}(0)$ 与 $N_2^-,N_2^+$ 对每个声明程序同证良序。三者共用同一个严格超过 $\alpha$ 的见证。这个区别给出了检验“最后的 $+1$”的一种办法。它没有要求某一真实 $L$ 层的下一步恰好出现新实数。
