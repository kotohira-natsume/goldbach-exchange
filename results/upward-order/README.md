# 奇完全数蓝队 · 上行短阶目标的四题归约与复核包

[原题](https://www.goldbach.tech/problems/odd-perfect/?lemma=L-odd-perfect-square-source-upward-order-cap) · [四题招募与推导](https://github.com/kotohira-natsume/goldbach-exchange/pull/2#issuecomment-7743687995) · [Lean 单文件](UpwardSplit.lean) · [归约审计](AUDIT.txt) · [支撑引理索引](support/README.md)

**已证的是双向归约。四个统一界仍待证明。** [`exact_split`](UpwardSplit.lean#L585) 给出 $P\iff A\land B\land C\land D$。只想核对这个结论，下载 `UpwardSplit.lean` 即可。它只导入 Mathlib，不需要其余 40 个模块，也不需要 ABC。

## 选题

设 $n$ 为奇完全数，顶点为它的素因子，$a_p=v_p(n)$，$N_p=\sigma(p^{a_p})$。若 $p\ne q$ 且 $q\mid N_p$，记作 $p\to q$。在 $p<q$、$a_p$ 为偶数、$1<\operatorname{ord}_q(p)\le L$ 时标记这条边。$T_L$ 是标记边的终点集，每个 $q$ 只计一次。这里 $L$ 对应 Lean 中的 `D`。

原题 $P$ 要求对每个 $L$ 给出与 $n$ 无关的上界。记 $R=\{p\in\pi(n):a_p=2,\ p\equiv1\pmod3\}$，其中 $\pi(n)$ 为素因子集。令 $F(t)=t^2+t+1$。C、D 只研究满足以下条件的三元组

$$
p,q,x\in R,\quad p<q,\quad 2q<x,\quad q\mid F(p),\quad q\mid F(x).
$$

| 站内题目 | 待证上界 | 精确题面 |
|---|---|---|
| [A · 高偶指数](https://www.goldbach.tech/problems/odd-perfect/?lemma=L-odd-perfect-up-even-heavy-heads) | $T_L$ 中 $a_q$ 为偶数且至少为 4 的目标至多有 $h(L)$ 个。 | [HighCap](single/A.json) |
| [B · 外部输入](https://www.goldbach.tech/problems/odd-perfect/?lemma=L-odd-perfect-up-square-outside-input) | $T_L$ 中 $a_q=2$ 且有 $y\notin R$ 满足 $y\to q$ 的目标至多有 $b(L)$ 个。$y$ 可与标记来源相同，也可不同。 | [RimCap](single/B.json) |
| [C · 同一大输入](https://www.goldbach.tech/problems/odd-perfect/?lemma=L-odd-perfect-up-cubic-remote-fan) | 存在统一整数 $m\ge2$，每个 $x$ 对应满足 $q^m\le x$ 的不同目标少于 $m$ 个。 | [ThinCap](single/C.json) |
| [D · 不交三元组](https://www.goldbach.tech/problems/odd-perfect/?lemma=L-odd-perfect-up-cubic-disjoint-triples) | 存在绝对常数 $k$，两两不共用素数的三元组至多有 $k$ 组。换角色也算共用。 | [PackingCap](single/D.json) |

## 证明入口

1. [`partition`](UpwardSplit.lean#L264)　由 $\prod N_p=2n$ 知奇指数顶点至多一个。扣掉它和 A、B 后，$a_q=2$ 且所有输入均在 $R$。标记来源 $p$ 满足 $F(p)<q^2$，恰好贡献一份 $q$，实际阶为 3。另一份来自 $x\in R$。利用 $q\mid(x-p)(x+p+1)$ 与模 3 条件，[`second_far`](UpwardSplit.lean#L200) 给出 $x>2q$。
2. [`fan_bound`](UpwardSplit.lean#L303)　固定 $x$，设 $Q$ 是满足 $q^m>x$ 的目标集。因 $(x+1)^{\#Q}\le(\prod_{q\in Q}q)^m\le F(x)^m<(x+1)^{2m}$，这部分至多有 $2m-1$ 个。加上 C 给出的 $m-1$ 个，总数至多为 $3m-2$。
3. [`cover_by_packing`](UpwardSplit.lean#L338) 和 [`fork_count`](UpwardSplit.lean#L368)　每个剩余目标选一个三元组。一个极大不交子族至多用到 $3k$ 个素数，并与所有选出的三元组相交。固定素数充当 $p,q,x$ 时分别至多覆盖 $1,1,3m-2$ 个不同目标。第一项用到 $F(p)<(p+1)^2$。
4. [`finite_bound`](UpwardSplit.lean#L422) 先在给定 $n$ 上合计。[`assemble`](UpwardSplit.lean#L544) 再代入四个统一界，得到

$$
\boxed{|T_L|\le 1+h(L)+b(L)+9mk.}
$$

5. [`necessary`](UpwardSplit.lean#L558)　A、B 直接取原题上界。每个三元组都有 $q\in T_3$。若原题在 $L=3$ 时给出上界 $c$，则 C 可取 $m=c+2$，D 可取 $k=c$。

[`frozen_join`](UpwardSplit.lean#L589) 按 A、B、C、D 顺序接收四段题面原文，结论是原题原文。[E](optional/bridge.json) 对应已证的 [`certificate`](UpwardSplit.lean#L500)，仅用于复核有限计数步骤。

## 复核

Lean 4.36.0，Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。在已配置该环境的工程里可单独运行

```sh
lake env lean -DwarningAsError=true UpwardSplit.lean
```

完整下载后，在包含本页的目录中运行以下命令。第一次准备依赖时需要联网。已有匹配的 Mathlib 缓存时可以跳过第一行。

```sh
lake exe cache get
lake env python3 -B verify.py
python3 -B examples.py
```

[`verify.py`](verify.py) 在全新临时目录中编译，核对四份独立 JSON 和[合集](four-tasks.json)，重新从题面构造 Lean 命题，联合导入并重放双向归约、正向拼接与有限计数。31 条定理在源文件与重新导入后各检查一次，仅允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。[原始输出](AUDIT.txt) 含源码及各题面 SHA-256。脚本离线核对快照，不访问站点。

[`examples.py`](examples.py) 复核两个局部例子。$(7,19,10993)$ 和 $(13,61,10993)$ 共用 $x$ 且都满足 $q^2\le x$。$(7,19,163)$ 和 $(13,61,379)$ 则完全不交。将出现的不同素数各取平方相乘，两例中 19 和 61 的输入赋值都恰好等于 2，但均缺少 3，无法满足完全性。它们只能检验局部推理，不能反驳 C 或 D。

**继续攻坚**　[支撑引理索引](support/README.md) 列出固定阶计数、间距、回路峰值、跨尺度计数与双路线结果。欢迎在[讨论串](https://github.com/kotohira-natsume/goldbach-exchange/pull/2)留下题号、可复核的引理以及仍依赖 $n$ 的参数。
