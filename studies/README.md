# 反转问题研究笔记

35 份材料按原阶段分别保留。各包有重合源码，同名模块也有修订。[最大快照的可浏览源码](current/)取自 exact-letter-rank。点击各行 ZIP 可下载对应历史版本。

原 ZIP 的 SHA-256 用于对照来件；公开 ZIP 重建了容器，保留包内文件字节，移除了归档时间、注释和扩展属性。逐包检查了 CRC、所列 SHA-256 和公开内容中的身份标记。

注意范围：奇偶相位与三链笔记分析指定门构造；后期的 unrestricted-spectrum 与 exact-letter-rank 讨论允许改变字母表的一般 DFA。引用时应保留原定理的机器类、字母表和参数。

本次独立的小规模检查在 2≤n,r≤8 的 41 个可实现数对上，重新从见证转移表计算可达状态、可区分性、反转子集数和最大字母秩；没有用有限数据推出一般界。

Lean 4.33.1、mathlib 0df444a 下重新构建了 exact-letter-rank 的 181 个研究模块并运行 Audit.lean。463 项公理报告仅涉及标准公理或无公理。35 个包清单中的 4,834 项哈希均已核对；静态扫描覆盖 3,743 份 Lean 源码（含跨包重复），未发现缺失的项目内导入或显式占位。23 个模块的历史版本与其他快照有差异，旧版本未逐版重新编译。全部手写论证未逐行独立复证。

| 快照 | 包内文件 | 来件 SHA-256 |
|---|---:|---|
| [balanced-and-rare](reversal-balanced-and-rare.zip) | 66 | `b47610d4cb3a71d338fd8ec9a0e28f65225fe33e1f569660b56e85f0d9370ca8` |
| [canonical-phase](reversal-canonical-phase.zip) | 143 | `a1fd79c332b979f54bdffafe1a5d8221249cc4f07fcf72f0af6f313e697e5b7d` |
| [circular-sharp](reversal-circular-sharp.zip) | 80 | `bb4e33148c3af6bf2836a739b48a2827f6bcad391484f4f888827a9d659bae99` |
| [coset-pure](reversal-coset-pure.zip) | 85 | `8554e24294f0c9f95f25fe20a85de5252e48248333a98fde7d8a5e4a672d6ed4` |
| [crossing-spectrum](reversal-crossing-spectrum.zip) | 176 | `d50a217d586830f2dfa25749b68d66d372f8dd5456d7f7110cdaf7d168e674be` |
| [exact-letter-rank](reversal-exact-letter-rank.zip) | 233 | `2cc2c052376c791d85e0a728668c7b310bbfade3aba07ed330317c81a762131a` |
| [first-witnesses](reversal-first-witnesses.zip) | 111 | `1cdc9c508abf6d985bfbd08706944529babc6fc3624ccb9e21ca73d561d24ca8` |
| [focused-coset-exact](reversal-focused-coset-exact.zip) | 203 | `aa2b1f0169c308707ce1db8595c71aa8f2cc9a39376a3fadf3b5d596715d1653` |
| [gap-counting](reversal-gap-counting.zip) | 72 | `7700b80c0d1b7c175d64a1aaed276dc6f44fc76635aee8fef8353801bd50fc58` |
| [general-profiles](reversal-general-profiles.zip) | 199 | `817cddf7df525ace30458868028038b7dee50818b577b9ca64c2976591dea9d1` |
| [generating-pivot](reversal-generating-pivot.zip) | 188 | `3048f77ed645ab7c90efa99b6ec1dbae7e75da28a7796ac973b3cd0b55715fef` |
| [merge-obstructions](reversal-merge-obstructions.zip) | 53 | `5f07a9ff598e3c826c4cb03ebfa706e75f308bae4e5ea2136b2b376a54defcec` |
| [mixed-even-obstruction](reversal-mixed-even-obstruction.zip) | 139 | `4804dbea825bc2bee955fb506b0a5334cd921bd988328a76b11c92f879ad81d9` |
| [multi-short-phase](reversal-multi-short-phase.zip) | 133 | `30c0e4f32a36dd13df0d8f692152883e5b4e6698d46f2f3ba776981900a73610` |
| [odd-pivot-global](reversal-odd-pivot-global.zip) | 184 | `96cf06d0d0fb8aaa3dfa21c7f21ad17b2d3410280b500b00e7901cb3e38d6dfa` |
| [parity-adjacent](reversal-parity-adjacent.zip) | 161 | `3a1536445a75541b436b7348ae5b17f080ef400ddd561d165ba7bfb9eb6a4bcc` |
| [parity-peak-complete](reversal-parity-peak-complete.zip) | 169 | `2dba0ed1f7180f745bcc0e65e39f75da8e6c260d89bcc3108ccf0a6dfa197b77` |
| [parity-swap](reversal-parity-swap.zip) | 158 | `d61ff0e79db141806f882a522b397bb724b822fe776d58ee325b82781e5a696a` |
| [pivot-cosets](reversal-pivot-cosets.zip) | 196 | `8a1050d3f8ee6921d37dc511319f70e422270fc05fd5f292be9728502f12df85` |
| [rotation-copy-strata](reversal-rotation-copy-strata.zip) | 225 | `5759c256c005e549929add74f349f37de972514cba9e0e3ef1257af0226dd627` |
| [shortest-cycles](reversal-shortest-cycles.zip) | 59 | `1304b3a3e340152e2d6808892034c04380a1e8f83faf0e287077ba5faeb7d222` |
| [singular-catalogue](reversal-singular-catalogue.zip) | 208 | `993ee693a340a46bb3626bb8794f684c37a22ca63cf6110e2d8730c1f4a3ab09` |
| [three-chain-and-complexity](reversal-three-chain-and-complexity.zip) | 119 | `73a5a0edc230a8944e174f050dd6cdd185d1f1cba4bd31cf555d311b1f394d15` |
| [three-free-input](reversal-three-free-input.zip) | 92 | `e2808bf5c4b869915b03612d8bdcc1fca62a76d80f85b29de2c7cfef9f132a2c` |
| [three-gap-closed](reversal-three-gap-closed.zip) | 96 | `b457f892a67278649945891bdd505ba66e34f3e3ebc796006d54e659afe45bb6` |
| [three-short-phase](reversal-three-short-phase.zip) | 85 | `02e07be1f666abdc38eb17a6f9db15e42974a5460bac4feae1035769dcc4295c` |
| [top-band-structure](reversal-top-band-structure.zip) | 47 | `4d13c936a22abbc12825dfaad759ef4f8f6916f87c32ff2a917c265f6bfeeeed` |
| [two-phase-all-lengths](reversal-two-phase-all-lengths.zip) | 155 | `858df9c76cea11138302fc946e5ab12ab591d3d603a9be8932516d83520d9e39` |
| [two-phase-boundary](reversal-two-phase-boundary.zip) | 149 | `34f46bd76e6662ee874cb057158322ea0b758b0e2576ef9090d492b2b2f8db2a` |
| [two-phase-complete](reversal-two-phase-complete.zip) | 152 | `53d555ac5e9370d51d89fd6467687f64fc100285fd62dc5fcec96eb6080110c7` |
| [two-phase-macro](reversal-two-phase-macro.zip) | 147 | `347f00f8cc0d4a04d1438e2aeb8f88a1db6c8609e51477978c52d986274875bf` |
| [two-phase-potential](reversal-two-phase-potential.zip) | 145 | `5510b94c5c7aea4a89499481e7f3fe52ce0a79fb81832bfabdba6e1905220667` |
| [unrestricted-spectrum](reversal-unrestricted-spectrum.zip) | 215 | `eb61277fb76736fc0ed97b2957c06bbd391e25b8e2d961ece5ce1b38c59d9ddf` |
| [upper-band-complete](reversal-upper-band-complete.zip) | 125 | `2ee8479905eebc903a2624d9337aa901474fa6cf527eed81425436fc3e1a57a6` |
| [upper-band-necessary](reversal-upper-band-necessary.zip) | 101 | `9e18da334d74a355a4dec726e808f7a73d2b880fc13e5830722ab2e055903f05` |
