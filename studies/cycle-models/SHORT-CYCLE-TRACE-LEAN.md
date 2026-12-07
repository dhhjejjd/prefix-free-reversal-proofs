# 任意短圈、任意步长的传递矩阵：Lean 核验

本轮把上一稿的长相位乘积，改组为以**长相位的实际颜色集**分组的传递矩阵，并接到实际 DFA 的反转语言状态上界。

固定正长 $L,d$，$g=\gcd(L,d)$、$A=L/g$。每个长相位的颜色集有三种类型
$P_p=\{0\},\{1\},\{0,1\}$，其长串个数分别为 $1,1,2^A-2$，记为 $w(P_p)$。
对短位 $j$，令
\[
 (M_j)_{u,v}=0 \quad\Longleftrightarrow\quad u=v\text{ 且 }u\in P_{j\bmod g};
\]
其余矩阵元为 1。把短步长 $e$ 的实际循环记为 $\mathcal O$，按沿着 $+e$ 的顺序取积。
Lean 对任意长度和步长证明
\[
 C=\sum_{(P_0,\ldots,P_{g-1})}
       \left(\prod_p w(P_p)\right)
       \prod_{\mathcal O}\operatorname{tr}\left(\prod_{j\in\mathcal O}^{\to}M_j\right),
\]
其中 $C$ 是实际同步三重合并 DFA 的恰好全部无入口掩码数。从循环乘积进一步压缩到
相位轨道的同构幂，还不是本轮的形式化结论；每条实际短圈的矩阵乘积已经形式化。

## 定理连接

- SynchronizedPalette.noEntry_palette_formula：由双射重排长短选择。每一行的类型
  必须等于真实颜色集；常值与混合计数严格分开，不能把允许的颜色情况多算。
- WeightedShortCycle.cycle_sum_eq_trace：对任意有限颜色类型、任意正循环长度，
  在首尾颜色之间作矩阵乘法归纳，证明循环颜色赋值权重等于迹。不枚举所有长度，
  也没有只核验二元的几枚小圈。
- WeightedShortCycle.disjoint_cycles_eq_prod_trace：独立短圈的乘积定理。
- ShortCycleLayout 提供短位的实际算术重标 strideLayout：模 $d$ 的所有位恰好被
  $\gcd(d,e)$ 条循环覆盖，每条长度 $d/\gcd(d,e)$，向下一槽对应实际加 $e$。
  不是由调用者假定的循环划分。
- actual_noEntry_trace_formula 将循环布局、迹与长相位计数拼成实际 DFA 定理。
  executable_trace_capacity 与 executable_trace_capacity_entry 将精确无入口计数接到前一稿
  已核验的可执行最小反转计数，分别得到带旋转余量及不带旋转余量的上界。

另附 SYNCHRONIZED-TRIPLE-SHARP.md：同步三点短圈的两个上界都可取到，
且该固定转移架构在终态可变时的完整子谱已给出严格手写归纳。
可达性宏（充分性）尚未全接进 Lean。这和本稿已经证明的无入口计数不能混称。
