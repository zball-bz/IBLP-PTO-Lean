# 030 整棵树的补全与复读

这里使用 [IBLP030.lean 原文](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543) 的行、复制和允许路径。$D=I[0][3][0]$。记 $q(v)$ 为第 $v$ 行倒数第二点，$p(v)$ 为切点，$e(v)$ 为中央右点，$d(v)$ 为来源点数。$q(v)\to v$ 称为一条父边。下文的路都沿这些边，两个相邻位置的物理地址可以相隔很远。

## 1　整棵树的父边定理

[Regular.of_path](../lean/YNext/Regular.lean) 证明，若 $\operatorname{Path}(D,X)$ 且 $0<v\le |X|$，则第 $v$ 行的前 $d(v)+1$ 个点从第一个点到中央右点恰为一条连续父链。该行每个严格旧点都是 $q(v)$ 的祖先，允许相等。这个结论对未被选为列的行也成立。没有声称像侧各点两两相邻。

原版良基性证明在接行时保存了所需的局部信息，但其最后导出的 `Sound` 未显式包含这些结论。[extend.py](extend.py) 以原文的固定 SHA256 为输入校验，生成普通 Lean 文件 [Extended.lean](../lean/YNext/Extended.lean)。可在 `lean` 目录运行

```sh
python3 ../y-next/extend.py --check /path/to/IBLP030.lean YNext/Extended.lean
```

去掉 `--check` 时重新生成。生成文件导入原版 `IBLP030`，沿用 `Line`、`Diagram`、`Shape`、`Rows`、`Allowed`、`Path`、`op`、`Sound`、`Board`、`Block` 以及未变的证明。对依赖加强后归纳结论的声明使用新名字，文件中注有原声明行号。加入的条件由 `Board.Sounder` 记录。除 `Sound X` 外，还要求每个可达 $Y+[r]$ 的末行满足上述左链和全部旧引用条件。把这项要求传递到 `ProperRoute` 和 `CompleteRoute`，证明逐块接入后仍满足它。长行和二点行直接核验。普通工作行利用 `WorkRoute.edge`、`central` 和 `refs`，由标记路的紧接性沿 $q$ 递推即可。最终定理为 `IBLP.WF030.sound030Route`。这一步没有重新定义原始展开关系。

## 2　精确插入公式

给任意 $D$ 以下的图 $X$，其活动行 $C$ 的切点 $P>0$。对任意 $m\ge0$，令 $k=(X,m)$。$Y=\operatorname{expand}(X,m+1)$ 是保留到第 $m+1$ 块的实际输出，$\phi(v)$ 是第 $m+1$ 块中 $v$ 所在族的第一行。复制区为 $P\le v<|X|$。

若行 $v$ 有普通来源格 $(x,y;b)$，即 $x,y$ 是连续来源点，$b$ 为 $x$ 的配对像，原版星记录给出的本格补全表一定满足

$$
 \operatorname{fill}_k(v,b)=\operatorname{inner}_Y(\phi(x),\phi(y)).
$$

原 [AtBlock.fill_or_empty](../lean/dependencies/IBLPShift/ExactBlock.lean) 给出右式或空表。若是空表，该格仍以 $(\phi(x),\phi(y);\phi(b))$ 原样出现在新族第一行。父边定理立即给出 $\phi(x)\to\phi(y)$，故右式也为空。这消去了原有的分支。引理的 Lean 名字为 [Exact.fill](../lean/YNext/Precise.lean)，其中普通来源格要求 `InScan`，即在复制区且步长大于一。

进一步，对每个旧地址 $v$ 定义
$$
 w(v)=\#\operatorname{inner}_Y(\phi(q(v)),\phi(v)).
$$

[Width](../lean/YNext/Width.lean) 和 [Quiet](../lean/YNext/Quiet.lean) 证明，对复制区内的 $v$，

$$
 \begin{aligned}
 q_Y(\phi(v)) &= \phi(q(v))+w(v),\\
 w(v)&=w(p(v)) &&(d(v)>1),\\
 w(v)&=0 &&(d(v)\le2\ \text{或}\ q(v)<P),\\
 \#\operatorname{pad}_k(v)&=w(e(v)) &&(\text{步长}>1).
 \end{aligned}
$$

内部点按次序恰好是 $\phi(q(v))+1,\ldots,\phi(q(v))+w(v)$。证明时用最后一个来源格。补全后与每个新来源点配对的点都出现在同一行。这些点同时是该行末端的祖先，因而按物理地址相邻的点也按树父相邻。三点长行仍给 $w(p(v))=0$，因为它本身只改地址，复制后的前两个点仍有父边。对中区和低区不能直接套用高区的递推。低于 $C$ 首点的地址有 $w(v)=0$。

[Exact.transport](../lean/YNext/CarryPath.lean) 证明，若 $y<|X|$ 满足原版 `CanSend C y`，则其每个祖先 $x$ 也满足此条件，且 $\phi(x)$ 为 $\phi(y)$ 的祖先。中区一步先用 $C$ 的配对映射移到先前一块，配对由同一条旧祖先链承载，随即对块数归纳。

## 3　复读与整列搬运

[Seek](../lean/YNext/Seek.lean) 将允许的动作限定为每次只用 $[1]$ 的保长读法。对所有 $D$ 以下的 $X+[r]$，每个 $v\preccurlyeq q(r)$ 都能只用这些动作读到 $(v,|X|+1)/1$。确实，$d(r)>1$ 时最后来源格的左端是 $p(r)$ 的父亲，它的配对像正是 $q(r)$，故一次 $[1]$ 不改树父。由原良基性可达二点行。再读一步便转到上一个父亲。这也覆盖 $v=0$ 时只读到二点行为止的情形。

[Vertical.grow](../lean/YNext/Vertical.lean) 是来源链与配对像搬运的逐项公式。来源列被加宽的边由下标 $a$ 指定，宽度增量为 $d$，旧位置 $i$ 移到
$$
 \sigma(i)=\begin{cases}i&i<a\\i+d&i\ge a.\end{cases}
$$
若新来源列仍是一条父链，而且每个旧点的新像在 $\sigma(i)$，则两旧点之间的所有新来源点按父链唯一确定。若目标列也在对应点后接入同样多的连续物理地址，旧直行就给出一族完整的新直行。中央间隙非空时，族内第 $j$ 行的切点和中央点依次是新来源列 $\sigma(i)+j,\sigma(i)+j+1$。这条引理同时处理补全和原生行族，使用真实星号记录，不假定星号在复制中一律保留。



## 4　平面性、整族边界与祖先关系的反射

增强后的 `Board.Sounder` 还记录 `cover` 和 `blocks`。[Plane](../lean/YNext/Plane.lean) 证明对所有 $D$ 以下的图，
$$
 q(v)<j<v\ \Longrightarrow\ q(v)\le q(j).
$$
在原证明的每个棋盘上加强不变量，要求任一标记点 $u$ 之后的每个物理节点的父都至少为 $u$。剪短标记路只会减少这些要求。接普通单行时新行的父是旧路末点。接整段阶梯时，其余未标出的物理行都紧跟上一成员。于是每次接行都保留了所需条件。沿祖先路归纳得到 `YNext.planar`。若 $x\preccurlyeq z$ 且 $x\le y\le z$，则 $x\preccurlyeq y$。

[Families](../lean/YNext/Families.lean) 证明，对任一普通来源格 $(x,y;b)$，若实际补全非空，则
$$
  P\le b,\qquad
  \#\operatorname{fill}_k(v,b)=\#\operatorname{pad}_k(b).
$$
这个等式比较长度，两张表里存放的点可以不同。证明为每个复制区的物理行保留一个见证。细行的补全必空。可见普通行使用其前一物理前缀的原版 `Block.Reply`。由 `short` 和 `narrow`，非空必有槽号为零且 $y\ge a_C$，再利用闭合射线和 `rayPad`。未标出的阶梯成员满足 `NextRow`，已有格交给前一行，新格直接用前一行的中央间隙。因而对复制区的每条父边，新的父要么是原父的族底，要么是它的整族末点。严格正增长只可能用后一种。

[Paths](../lean/YNext/Paths.lean) 由此证明了祖先关系的双向判别。对两个可发送的旧点 $x,y$，$y<|X|$ 时有
$$
 \phi(x)\preccurlyeq_Y\phi(y)\quad\Longleftrightarrow\quad x\preccurlyeq_X y .
$$
反向的关键在于进入新族底前的内部位置全落在旧父的那一族里，任何其他旧点的族底都不能占据它们。全在复制区内的一条旧路，把每条边 $u\to v$ 换成序列
$$
 \phi(u)+1,\ldots,\phi(u)+w(v),\ \phi(v)
$$
再按顺序拼接，得到整条新路除起点外的全部地址。`Exact.chain` 包含中区，`chain_high` 给出复制区的连续地址式。

[Fibre](../lean/YNext/Fibre.lean) 把这些公式接回物理前缀。`locate` 为新块的每一行给出唯一旧行和族内编号。`take_front`、`take_done`、`take_at` 分别给出族底之前、族末和族内任一行结束处的实际前缀。`take_future` 与 `line_future` 说明同一地址在所有更多整块的展开中逐行不变。

