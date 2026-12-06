# 反转高位状态谱与计数复杂度

- 状态谱与计数复杂度.md：完整手写证明，含补图分量公式、精确名次与单次查询的 #P-完全性。
- CliqueKernel.lean：Lean 4.33.1 标准库。形式化补图分量的传播与覆盖、平衡三边的方向、二和排除混合反射和进制读数等核心引理。未覆盖整个 DFA 到计数复杂度的端到端证明。
- lean-replay.txt：Lean 公理日志，无 sorryAx；末行是省略低位项扣除后被拒绝的故意破坏性对照。
- check.cjs：独立检查代表置换与补图公式、几张实际逆像 DFA 的子集 BFS、循环图团计数和基数读数。
- test-results.jsonl：查错脚本记录，不是一般定理的前提。

运行：lean CliqueKernel.lean；node check.cjs。
