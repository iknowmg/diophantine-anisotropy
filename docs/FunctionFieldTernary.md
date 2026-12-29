# 函数域上的双参数非范数和三元各向异性

入口文件为 [ActaFunctionTernary.lean](../Acta/FunctionField/ActaFunctionTernary.lean)。设 $k$ 为有限域，$2\ne0$，$K/k(t)$ 为有限扩张。没有假定 $k$ 是 $K$ 的完整常数域。

- `Acta.function_field_nonnorms` 处理 $a\ne0$ 且 $x^2-ay^2=b$ 在 $K$ 无解的所有 $(a,b)$。当 $b=0$ 时，$(0,0)$ 已是解。
- `Acta.main_function_field_three` 处理三元对角型的系数。代入 $a=-a_0a_1,\ b=-a_0a_2$，并使用 [ActaTernary.lean](../Acta/Diophantine/ActaTernary.lean) 中的归约。该引理同时处理零系数。

## 为什么要引入两个素位

写 $N_p(a,b)$ 表示 $x^2-ay^2=b$ 在 $K_p$ 有解，$O_p(a,b)$ 表示无解。对非零参数，循环 Hasse 范数定理给出

$$
\neg N_K(a,b)\ \longleftrightarrow\ \exists p,\ O_p(a,b).
$$

固定的 $s$ 是辅助方程的标记。随输入变化的 $p$ 才是原方程的局部障碍。原方程无需在 $s$ 无解。

### 互反律的两次使用

在 [FTIdele.lean](../Acta/FunctionField/FTIdele.lean) 中取 $L=K(\sqrt u)$。一个局部非范数保证 $u$ 在全局也不是平方。把 $K_p^\times$ 放进仅在 $p$ 处可能非平凡的伊代尔，再取伊代尔类模范数。局部与整体 Artin 映射相容，局部互反律把该类平凡与局部范数条件联系起来。

1. **another**。假设 $(u,v)$ 只在 $s$ 有障碍。从主伊代尔中除去 $s$ 分量，剩下的每个分量都是局部范数，故是伊代尔范数。主伊代尔类平凡，所以 $s$ 分量的类也平凡，与局部障碍矛盾。
2. **prescribe**。在 $s,p$ 指定两个局部非范数。范数商阶为二，两个非平凡类的乘积为一。于是对应的伊代尔可以写成主伊代尔与范数的乘积，得到一个全局参数，在其他每处均为局部范数。

### 从辅助方程恢复输入

[FTLocal.lean](../Acta/FunctionField/FTLocal.lean) 与 [FTTune.lean](../Acta/FunctionField/FTTune.lean) 使用

$$
F(D,u,v):\quad D T^2=uY^2+v(U^2-uV^2),\quad (T,Y,U,V)\ne0.
$$

若 $O_p(u,v)$ 且 $|v|_p<1$，那么 $F(v+z^2,u,v)$ 蕴含 $|z|_p<1$。否则 $1+v/z^2$ 由 Hensel 引理是平方，故 $v+z^2$ 是非零平方。代回方程会推出局部范数，矛盾。交换 $u,v$ 并对第二参数同时使用其逆元，共四个方程。非分裂处两个参数不能同时为单位，故至少一个测试强制严格不等式。

取仅在 $s$ 有零点的 $d$。对 $z=d((a/u)t^2-1)$ 和 $z'=d((b/v)y^2-1)$ 使用这四个测试。在另一个坏素位 $p$，有 $|d|_p\ge1$。因而 $a/u,b/v$ 在 $K_p$ 都是非零平方。缩放变量可得 $O_p(a,b)$。

反方向用弱逼近选 $u$，使它在 $p$ 附近与 $a$ 同平方类，并在标记处与预先选好的常数同平方类。利用 **prescribe** 后再乘一个全局二次范数，调整 $v$ 的局部值，同时保留局部范数类。最后用弱逼近选 $t,y$，使两个测试量在 $p,s$ 足够小。**gen_ball** 通过二次扩张和范数下降，把这些局部条件转成全局四元方程解。

### 去掉例外集合并编码

[FTCertificate.lean](../Acta/FunctionField/FTCertificate.lean) 的 **other_data** 构造第二组参数，使两组标记测试的例外集合互不相交。因此任何坏素位至少能在一个分支中使用。

[FTEncode.lean](../Acta/FunctionField/FTEncode.lean) 的每条分支有 6 个标量见证 $u,v,u^{-1},v^{-1},t,y$，另外有 2 个标记测试和 8 个输入测试。每个四元方程用 4 个坐标和 1 个见证表达非零性。两条分支用相同的变量，由两个多项式的乘积表达析取。因此共需 $6+10\cdot5=56$ 个存在变量。[FTCount.lean](../Acta/FunctionField/FTCount.lean) 给出此上界的 Lean 证明。

## 复核

在仓库根目录运行 `lake build ActaFunctionTernary`。主文件末尾的公理检查覆盖互反律接口、两个素位引理、56 个见证的结论、双参数非范数和三元主定理。

