# 短圈计数、同步饱和与对径合并

| 笔记 | 证明范围 | 源码 |
|---|---|---|
| [短圈迹公式](SHORT-CYCLE-TRACE-LEAN.md) | 长相位使用实际颜色集，按短步长的循环分解作矩阵迹乘积；无入口计数与三点短圈的可达性充分性分开。 | [快照](short-cycle-trace.zip) |
| [一般同步构造](SYNCHRONIZED-GENERAL-SATURATION.md) | 闭式无入口数与饱和条件下的精确状态数；饱和的无条件证明见手稿。 | [快照](synchronized-general.zip) |
| [二元对径合并](ANTIPODAL-BINARY-SPECTRUM.md) | 普通二元 DFA 的指定转移架构；Lean 核验单位步长的局部倒解等引理，一般步长的容斥和饱和归纳见手稿。 | [快照](antipodal-binary-spectrum.zip) |

使用 Lean 4.33.1 对三个专项模块及其项目内导入进行构建，并重新检查三个包所列 7、5、7 个声明的公理依赖。四项 Python 回归已运行，包括 576 个小轨道的独立比对。完整历史快照未逐个从空缓存编译，手稿尚未逐行独立复证。公开快照仅含研究文件，剔除了预编译对象与原容器元数据。
