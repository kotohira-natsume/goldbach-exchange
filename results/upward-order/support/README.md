# 从单条边到双路线计数

[四题与归约](../README.md) · [源码摘要与编译顺序](manifest.txt) · [公理审计](AUDIT.txt)

本目录汇集 40 个相互依赖的蓝队模块，沿用 [A–D 的记号](../README.md)。下文 $S_L$ 表示标记边的来源集，$V_2$ 是指数恰为 2 的顶点集。$R$ 是其中模 3 余 1 的部分。编号对应可以直接跳转的 Lean 声明。

## A、B · 局部入度与外部来源

- [固定阶出度](UpwardOrder.lean#L15) 与 [固定阶入度](PairCorollaries.lean#L8)　给定实际阶 $d>0$，每个素数 $p$ 至多有 $d-1$ 个更大的目标，每个素数 $q$ 至多有 $\varphi(d)$ 个更小的来源。来源总数与目标总数的统一有界性[等价](UpwardOrder.lean#L109)。单点入度有界本身不限制不同终点的数量。
- [回路峰值的外部输入](UpSharePeak.lean#L79)　若非空 $U\subseteq V_2$ 的每个点都有来自 $U$ 的输入，则 $\max U$ 必须再收到一份来自 $U$ 外的输入。这个来源仍可能属于 $R$，故不能把每个峰值直接计入 B。
- [加权界](UpShareBoundary.lean#L78)　记 $W(S)=\sum_{q\in S}q^2\log q$，$J$ 是 $V_2$ 中等于 3、13 或可从非二次来源沿一至两条边到达的点。则 $W(T_L)\le W(T_L\setminus V_2)+2W(J)$。点的权重随大小变化，直接去掉权重会丢失尺度信息。

## C · 同一大输入的远尺度目标

- [间距二择一](UpShareGap.lean#L12)　对 C 中的三元组，$x+p+1=3q$ 或 $x>6q$。[若 $x\in S_3$](UpShareGap.lean#L69)，则必有 $x>6q$。
- [跨尺度计数](UpRecordCharge.lean#L61)　令 $x\in R$，$Q$ 为一批不同的 $q\in R$，满足 $q<x$ 且 $q\mid F(x)$。若每个 $q$ 都有回到 $x$ 的路径，代价至多 $K_q$，则

$$
\sum_{q\in Q}1/K_q < \begin{cases}1 & x\in S_3,\\2 & x\notin S_3.\end{cases}
$$

[回程代价](UpRecordStep.lean#L78) 从 1 开始，仅在出现路径新最大值时相乘。标记步乘 $L-1$，其他刷新步乘实际阶减一。于是 $x+1\le(q+1)^{K_q}$。若所有代价至多为同一个正整数 $K$，便有 $|Q|<2K$。**这里没有证明统一的 $K$ 存在。** 四题归约中 [`fan_bound`](../UpwardSplit.lean#L303) 对 $q^m>x$ 的部分不要求任何回程控制。

## D · 下降森林与两条追溯路线

[`forest_exists`](UpRecordForest.lean#L16) 允许为每个全部输入都在 $R$ 的内部顶点选一个更大的输入作父点。以下是这个森林上的三个可复用结论。

1. [`pair_volume`](PairForest.lean#L91) 与 [`pair_witness`](PairWitness.lean#L67)　给定目标集 $Q$，子树分值为根是否在 $Q$ 的指示数加最大子分值。根不在 $S_3$ 时再加次大子分值，允许并列。记分值为 $s$，子树中所有目标的 $q+1$ 之积不超过 $(x+1)^s$，且有真实子集的基数恰等于该分值。该子集不保证构成 D 所需的不交三元组。
2. [`two_origins`](PairOrigins.lean#L52)　内部标记目标 $q$ 和一个较小的三阶标记来源 $p$ 都能追到指数不等于 2 的来源，并有 $3(q+1)<(p+1)^2$ 及 $v_3(n)\ge3$。两条追溯路线可能汇合。
3. [`two_route_count`](PairCount.lean#L77) 同时计入直接覆盖与通过小输入的覆盖，容许各来源有自己的首步阶上限与两种分值界。另见 [`real_cut`](PairCorollaries.lean#L26) 和 [`mixed_sharp`](PairCorollaries.lean#L42)。覆盖、分值与尺度假设都写在定理参数里。让这些参数脱离 $n$ 仍是缺口。

[`shared_origin.py`](shared_origin.py) 提供两条路线汇合的局部模型。取 $x=1831$，检查 $7\to19\leftarrow x$，且 $x$ 给 7 贡献两份。四种 $Y$ 均使 2、3、7、19、1831 五列的赋值吻合，但缺少 53、$Y$ 的输入，也未纳入 1093、127、1201 等输出。模型没有满足完全性。

## 复核与适用范围

在[上一级目录](../README.md)准备好依赖后运行

```sh
lake env python3 -B support/verify_support.py
python3 -B support/shared_origin.py
```

[复核脚本](verify_support.py) 先核对每个文件的 SHA-256，再按依赖次序隔离编译，并联合导入重查全部 234 条 `#print axioms` 查询。这里统计查询次数，部分文件只检查主结论。脚本只允许标准三公理的子集。

**检查公理不能消去定理的显式假设。** [AbcInput.lean](AbcInput.lean) 是命题接口，保留了 OpenAI/math 和 goldbach-proofs 的来源与改动说明，附 [Apache 2.0 文本](LICENSE-Apache-2.0.txt)。[Family385Input.lean](Family385Input.lean) 定义了若干外部数论命题。凡签名中包含 `EffectiveAbc`、`Nagell` 等参数的引理均按条件结论使用。单文件 [`UpwardSplit.exact_split`](../UpwardSplit.lean#L585) 不依赖这些模块。
