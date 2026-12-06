# 任意长圈重排证明与复核

- 任意重排证明.md：完整手写证明，包含两种相位退化时的倒解路线。
- CarrierKernel.lean：Lean 4.33.1 标准库。核验异常余数、链接重量守恒、取出阶段只访问下一色、对齐、绕回与抽象终止；不是整篇端到端形式化。
- lean-replay.txt：Lean 公理与故意改错第三步颜色的拒绝记录。
- check.cjs：独立子集 BFS 与障碍族计算，含普通漂移失败的测试。不是证明前提。
- test-results.jsonl：上述脚本的输出。

运行 `lean CarrierKernel.lean` 与 `node check.cjs`。
