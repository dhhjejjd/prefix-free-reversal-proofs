二元前缀无关语言反转 · Lean 重放包 v3

已形式化的主定理
  PrefixFreeReversal.maximum 给出每个 n≥12 的精确最大值。第一项量化所有二元
  前缀无关语言，并把反转残余单射到 Fin(所宣称的上界)。第二项构造同时满足
  两端精确状态数的同一个语言。原状态数按最小完备 DFA 的右语言计数。
  CanonicalReversal.recognizes、lower_bound 证明残余机识别原语言且在状态数上
  最小。PrefixFreeReversal.dfa_semantics 将任一可达且可区分的实际 DFA 与其
  残余机双射。前缀无关性、字母表为 Bool、原状态数恰为 n、n≥12 是题设。
  主定理中没有证书正确、出口唯一、可达子集满足某计数等额外前提。

  PrefixFreeReversal.rigidity 量化任意达到上述值的语言。从两端状态计数推出，
  一个字母在核心上是置换，另一字母有唯一出口。出口圈的长度在 n≡2 (mod 3)
  时为 n-6，其余时为 n-5。圈外有一个三圈，其他核心点全部固定。不可达核心
  子集恰为包含整个出口圈的子集。源码中 orbit 采用置换的逆，正逆置换的圈相同。
  这两个主声明及机器语义声明集中在 PrefixFreeReversal.lean。

重放
  使用 Python 3.13 和 leanprover/lean4:v4.33.1。将 zip 解压到一个空的可写目录，
  在该目录执行 python replay.py。使用 elan 时可先执行 elan toolchain install
  leanprover/lean4:v4.33.1。安装好工具链后重放只需 Python 与 Lean 标准库。
  文件校验使用原始字节。脚本独立重生成二十个区间证书模块和总调度文件，
  检查字节相同后从零编译本地模块。在解压目录内建立再自动清理临时 .olean
  目录。并行度为三。最后对五个结论模块运行 Lean 随附的 leanchecker，并输出
  PASS ... maximum and rigidity for every n >= 12。leanchecker 与 Lean 共用内核。
  SHA256SUMS 用于检测传输损坏。包中没有预编译 .olean、外部求解器或 Mathlib。

数学证明路径
  1. FiniteResidual.exact_count 把任意有限残余机的反转状态数严格化为
     1+2^(n-2)-M，其中 M 是从非空读词无法得到的不同核心子集数。
  2. BinaryReduction.double_defect 用两个坐标等式及其四类奇偶取值计数。
     对近极值机，由此推出恰有一个核心置换字母。UniqueExit、TwoExits 排除
     两个出口；NearStructure 证明另一个字母在非出口处有合并，出口圈非平凡。
     ExitOrbit 的结论直接约束二元实际读词及核心接受列。
  3. CollisionOrbit、InnerCollision、OuterCollision、Synchrony 分析合并对的
     相对位置。MixedCube、TwoExits 给出小参数所需的额外缺失集。
     CycleCoordinates 证明出口圈可由最小正周期标为 Fin ℓ。
  4. InducedCycle.within 证明每个非空、每点在内部有后继的有限区域都含非空
     子集 D，使 D 的每个点恰有一个后继在 D 中。证明取极小区域并验证每个点
     必被一个具有唯一内部后继的点指向，用有限单射必满射收尾。
  5. LongCycles.large 为任意 ℓ≥253 构造 17 个不同的良好零位图案。若两个步长
     的差离零足够远，删去 0,1,...,14；若接近零，删去 0,17,...,238。
     两个后继不可能同时被删，故剩余区域有 D。若 D 的前 16 个平移重复，
     它有不超过 15 的周期。删去的点覆盖该周期的每个剩余类，迫使 D 为空。
     这给出 16 个互异非空图案，再加空集。该论证对无上限的圈长统一成立。
  6. ℓ=3,...,15 采用 CycleAudit 的显式整数集合。ℓ=16,...,252 的书面证书
     经 CycleTransfer.checked_enough 检查。对可拉开步长的差，给出互逆的乘数
     使两个后继相距至少 15，从而复用删点证明。其余步长对按可逆倍乘和交换
     化为共 552 个代表，各给出 17 个正见证。对每个掩码检查位数、互异性及
     后继等式，同时验证覆盖。Python 只产生建议的整数；Lean 用 decide 的
     内核归约证明每个有限算术命题。没有枚举 DFA 或从若干 n 外推普适上界。
  7. FiniteMaximum.exact_range 处理 12≤n≤17；ExactUpper.assemble 把一般自动机
     归约和循环引理合在一起，AllParameters.exact 消去最后一个循环引理前提。
     ExtremalStructure.classify 与 ExtremalOrbit.all_missing 给出取等结构。
  8. 下界由 BinaryWitness.attained 从真实转移、重量下降归纳及两端最小性证明，
     独立于上界证书。两条数值下界与猜想的文献归属见 Jirásek 等，TCS 610
     (2016), 78–90，https://doi.org/10.1016/j.tcs.2015.08.031 。

形式化边界
  本包闭合了 2016 年原猜想的完整参数范围和用户所列的极值循环结构。
  reversal-proof.tex 和 upper-spectrum.tex 保留旧稿的数学论证及其撰写当时的
  形式化进度说明。Lean 采用了不同的全参数循环计数路径；它证明解原猜想所需
  的常数下界。手稿中更强的随圈长线性增长计数、所有 M≤k 的顶部谱充要条件、
  一般奇素数幂见证、置换扭曲族及全部排名推论，尚未全部在本包闭合。
  原猜想的公理报告与上述更强问题的研究状态应分别引用。

加强结果 TopSixteen.spectrum
  n≥19、M≤16 时，存在反转状态数为 1+2^(n-2)-M 的语言，当且仅当
  (M=8 且 n%3≠2) 或 (M=16 且 n%3≠0)。GapBridge.exact_missing 连接真实语言与正规化图案。
