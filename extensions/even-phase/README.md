# 偶相位反转证明复核包

- 偶相位反转证明.md：两个精确参数区间的完整手写证明、闭式极值、混合情形的两个边界反例。
- EvenRepair.lean：Lean 4.33.1 标准库核验七个局部引理，不是端到端形式化。
- lean-replay.txt：内核公理列表及故意删掉保留邻位后的拒绝记录。
- check.cjs：独立逆像子集 BFS 与障碍族算法，核验 1,099 组参数，不是证明前提。
- mixed-witness.cjs：两个混合情形反例的固定词与固定门验算，不做搜索。
- 两个日志记录运行结果。

复验命令：lean EvenRepair.lean；node check.cjs；node mixed-witness.cjs。
