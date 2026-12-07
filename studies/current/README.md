# 三环无链、长圈任意重排：端到端 Lean 里程碑

**已完成且逐项通过 Lean 4.33.1 内核。** 设长圈长度为 ℓ，短圈长度为 3，无固定点链，3 不整除 ℓ。对每个非零长圈步长 a 和每个固定 0 的长圈双射 π，Lean 从两个实际二元字母的转移函数开始，证明：

1. 得到的是前缀无关语言，并且原 DFA 最小，恰有 ℓ+5 个状态（核心、唯一终态、死态）。
2. 从实际二元词做逆像，一个核心掩码可达，当且仅当它的长圈零位不被论文障碍族覆盖。每个合法长掩码可搭配全部 8 个短掩码。
3. 反转最小状态数恰是 1+8G，G 为满足纸面障碍判据的长圈掩码数；初始终态单点贡献 1。
4. 若 a=1，则任何 π 的反转最小状态数均为 1+8(2^ℓ−1)。

文件中参数名 m 是 ℓ−1，**不是**旧稿表示固定点链长度的 m；本包没有固定链。参数非零及固定零点是构造的明确输入性质，互素条件用 ℓ%3≠0 表述。它们没有被换成“所有掩码可达”或“所有局部门能实现”之类的附加假设。独立锚点在 Anchors.lean 中从模 3 的三种候选移位推出。

## 主声明和复算

- CoprimeThree.lean 的实际 machine：两个字母的具体转移；source_accessible、reached_long、reached_short。
- ExactReach.lean 的 core_reach_iff：真实二元词可达性的双向结论。
- Count.lean 的 source_card、reverse_card：用真实语言剩余计数。
- PaperBridge.lean 的 actualTrap_iff_paperTrap、reverse_card_paper：实际转移采用的简化障碍与纸面全锚点障碍完全等价。
- GeneratorCase.lean 的 unitPivot_reverse_card：a=1 时的闭式。
- Audit.lean 检查主声明依赖，lean-replay.txt 保存全包运行日志；mutation-tests.txt 是刻意改坏两个假设或坐标后的拒绝日志。

用 Lean 4.33.1（lean-toolchain 已固定）在此目录运行：

    lake exe cache get Mathlib.GroupTheory.Perm.Finite Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.SetTheory.Cardinal.Finite
    lake build
    lake env lean Audit.lean

lake-manifest.json 固定 Mathlib 及依赖提交；不需要用本研究的穷举文件。所有主声明的公理列表只使用常规 Lean 公理 propext、Classical.choice、Quot.sound，没有 sorryAx 或添加的公理。

## 独立审查和相对范围

独立审查核验了从具体字母到词、从单点和正向可达性到两种最小性、从纸面障碍到完整逆像分类的引用链。删去互素条件时，Lean 拒绝独立锚点证明（ℓ=3 的两圈同步反例）；错误清空相邻短坐标时，Lean 拒绝逆门和重量等式。这些负例是查错，不是任何一般定理的证明前提。

上游已有抽象障碍引理和一个固定重排的实际 DFA 证明；Mathlib 已有一般 NFA 反转／Myhill–Nerode 的理论。这里的新连接是任意 π 的实际二元转移、严格下降、精确可达及数值，参考上游 [精确见证](https://github.com/dhhjejjd/prefix-free-reversal-proofs/blob/main/proof/ExactWitness.lean) 和 [抽象障碍](https://github.com/dhhjejjd/prefix-free-reversal-proofs/blob/main/proof/HoleSupports.lean)。只声称对该公开基线的补齐，不声称全球优先权。

**项目并未结束。** 三环子类主定理已完成；更长短圈和固定链的已证奇／偶定理还有待接到这条 Lean 链上；混合偶相位和不限制构造的总体状态谱仍有数学工作。

## 后续检查点

参见 [项目验收范围](PROJECT-SCOPE.md)。同一工程新增任意圈长与链的门语义、源最小状态数、长圈障碍上界、反转候选模型及通用正规形。精确计数桥 `GeneralGates.reverse_card_of_complete` 明确带有尚需在各分支消去的 `ReachComplete` 前提，不能作为一般精确计数结论使用。
