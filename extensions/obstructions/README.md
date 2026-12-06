# 二元前缀无关语言反转：复核包

- **证明.md**：一般定理和完整手写证明，含与基线的比对、审查边界。
- **ObstructionKernel.lean**：Lean 4.33.1 / 标准库。形式化核心引理，不是全篇端到端形式化。
- **lean-replay.txt**：原文件通过的公理审计，末尾两条 error 是刻意更改相位及奇偶条件的破坏性对照，被拒绝是预期结果。
- **check.cjs**：独立逐子集复核，从两张转移表做 BFS，再比较障碍族的预测。不是一般证明。
- **test-results.jsonl**：脚本的直接输出。

复验命令：

```sh
lean --version
lean ObstructionKernel.lean
node check.cjs
```

上游比较对象：<https://github.com/dhhjejjd/prefix-free-reversal-proofs/blob/main/proof/upper-spectrum.tex>，证据基线的 Git blob 为 `082843bc744ff0cfe8b8153e95b79dc31a10155e`。


