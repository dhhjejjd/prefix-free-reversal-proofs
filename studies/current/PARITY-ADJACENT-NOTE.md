# 保持长圈奇偶性的重排：非空长圈分支

模型：单位枢轴，长圈长度 L ≥ 4，短圈长度 D ≥ 8 且 4 | D，gcd(L,D)=2，有非空固定点链。长圈置换 π 固定 0 且保持奇偶性。势函数 Φ 将长圈的 1 计两次，其余计一次。局部相位条件要求有长圈空位，其奇偶相位的短圈行存在距离 2 的相等位对。

## Lean 已证

- `parity_nonempty_long_unit_rise_descent`：每个满足局部条件且长圈至少有一个 1 的核心掩码，都有一段实际逆像程序到达另一个满足局部条件的核心掩码；终点势低 1，内部不超过起点势加 1。
- `parity_nonexceptional_nonempty_long_descent`：若 π(1) ≠ −1 (mod L)，整个非空长圈分支不需要临时增势。
- 相邻双空位时，`twisted_adjacent_holes` 给出零自由长位下的精确新空位：原锚点 h 始终产生 h−1，另一个当且仅当短圈读到 00 存在，位置为 h+π(1)−1。此式不依赖自由短位。若 π(1)=−1，00 步继续保持相邻双空位。链和短圈拼接能解开的情形使用保势步骤；冻结时，`parity_exceptional_borrow_descent` 从 001 暂借一位，再依次捕获和两次严格下降，四个端点相对于起点的势差是 +1、+1、0、−1。之前的 L=6、D=8、m=1 例子证明这个统一的一单位余量不能删去。
- `parity_reachable_iff_local_using_empty` 和 `parity_reversal_card_using_empty` 已把强归纳、可达性、残差双射和计数公式接通。两者都明确依赖 `EmptyLongParitySolver`，也就是空长圈分支；对一般保持奇偶的重排，还没有证明这个假设。原恒等置换的无条件定理不变。

## 复核

运行 `lake build`、`lake env lean Audit.lean` 和 `lake env leanchecker ReversalFormal.ParityAdjacent`。归档附构建、公理审计、内核复核记录和校验和。

另：`ParityEmptyEleven.lean` 排除了空长圈中仍有短圈 11 的子类；保势捕获 11 后，出现单个长圈 1，且新 00 同相位尚有空位。于是最后的未证部分进一步收缩为：长圈全空，而且两个短圈相位都没有 11。接口为 `EmptyLongNoElevenSolver`。
