# 五元素集合的统一构造

AI 辅助研究候选证明；已完成内部数学复核，未完成 Lean 形式化和同行评议。

**定理候选。** 对每个五元素正奇数集 $S=\{1,r,u,v,w\}$，其中 $3\le r<u<v<w$，存在有限连通单圈简单图，使其四圈对顶点的顶点谱支撑恰为 $\{0\}\cup\{\pm q\sqrt2:q\in S\}$，最短正完美态转移时间为 $\pi/\sqrt2$。只论含 1 且恰有五个元素的集合，不覆盖任意有限集。

来源见 [Song，Theorem 7.2 和式（7.1）、（7.2）](https://arxiv.org/pdf/2610.41572v1#page=27)、[式（7.5）](https://arxiv.org/pdf/2610.41572v1#page=28)、[Corollary 7.4](https://arxiv.org/pdf/2610.41572v1#page=31) 和 [Question 8.8](https://arxiv.org/pdf/2610.41572v1#page=39)。下文采用六类槽与树递归，推广首频参数，联动改配并修正端点取整损失。

## 1. 骨架及目标三矩

置 $A=2r^2,\ H=2u^2+1,\ J=2v^2+1,\ X=2w^2$，记 $h=H-A,\ j=J-A,\ \Delta=J-H,\ x=X-A$。奇数间距给 $A\ge18,h\ge33,j\ge81,\Delta\ge48,x\ge144,X-J\ge63$。取四圈 $a_0,c,b_0,d_0$，$c$ 不挂树，$d_0$ 接 $A-4$ 个各带两个叶子的星中心和一特殊根。所有新接子树均取不交副本，故始终只有原四圈。

以 $t$ 作预解式变量，$z=t^2$。置 $W=(z-H)(z-J),\ U=(z-A)W,\ P=(z-H+1)(z-J+1)(z-X),\ Q=P+W,\ D=(z-2)Q,\ N=(z-A)P+2Q$。则

$$D-N=(A-4)Q+U,\qquad (z-2)N-2D=(z-2)(z-A)P.$$

树根对角预解式由 Schur 补为 $1/(t-\sum g_{\rm child})$。为得到特殊根函数 $tU/D$，取 $q=X-A-1=x-1$ 个上层组，每组根函数 $F/(tU)$，要求 $\sum F=zU-D$。展开 $G=(z-q)U-D$，四次与三次项相消。以下三项唯一确定该至多二次式。

$$[z^2]G=\nu=Aq-H-J+5,\quad G(H)=-(H-2)(\Delta-1)(X-H),\quad G(J)=(J-2)(\Delta+1)(X-J).$$

## 2. 联动整数重配

设 $\tau_0$ 为 $(H-2)(X-H)$ 模 $\Delta$ 的最小非负余数。若 $\Delta\le A$，取不超过 $A-1$ 的最大非负同余代表 $\tau$。若 $\Delta>A$，取 $\tau=\tau_0$。总有 $\tau<\max(A,\Delta)$。设

$$Y=\frac{(\Delta-1)((H-2)(X-H)-\tau)}{\Delta},\qquad Z=\frac{(\Delta+1)((J-2)(X-J)-\tau)}{\Delta}.$$

因 $J\equiv H\pmod\Delta$，两者都是整数。又 $\tau<X-H+A$，更直接地 $\tau<A+\Delta<H+\Delta=J$，故 $Z>(J-2)63-J>J$。第 3 节给出 $Y>H$，该估计只用上述参数。

对两轴分别取 $(a,R)$ 和 $(b,S_1)$。对 $(Y,h)$ 及 $(Z,j)$ 均用同一规则：给定 $(y,d)$，若 $d\le A$，取 $c=\lceil(y-A)/d\rceil$，否则取 $c=\lfloor y/d\rfloor$，返回 $(c,y-dc)$。因 $y>A+d$，两轴 $c\ge1$。余数在第一种情况下属于 $(A-d,A]$，第二种属于 $[0,d-1]$。

槽多项式为 $R_{l,m}=(z-l)(z-m)$。下表的容量为每个同类组的最大允许大小下界。

| $(l,m)$ | 重数 | 容量 |
|---|---:|---:|
| $(H-1,J-1)$ | $\tau$ | $A-1$ |
| $(A,J)$ | $a$ | $H$ |
| $(H-1,J)$ | $R$ | $A$ |
| $(A,H)$ | $b$ | $J$ |
| $(H,J-1)$ | $S_1$ | $A$ |
| $(H,J)$ | $n_6=\nu-\tau-a-b-R-S_1$ | $A$ |

在 $H,J$ 两点，首类单槽取值为 $-(\Delta-1),\Delta+1$；其余槽总贡献分别为 $-\Delta(ha+R)=-\Delta Y$ 和 $\Delta(jb+S_1)=\Delta Z$。结合首项系数 $\nu$，得 $\sum_{\rm slots}R_{l,m}=G$。

末项非负性如下。两轴均有 $c\le y/d$。故 $a\le(1+A/h)x,\ b\le(1+1/\Delta)(1+A/j)x$，由 $h\ge33,j\ge81,\Delta\ge48$ 得 $a+b\le(A/10+3)x$。又 $\tau+R+S_1\le3A+3x$，$\nu>A(x-3)-2x$。相减得

$$n_6>(0.9A-8)x-6A>0.$$

## 3. 联合组数预算及旧界撤回

**不采用端点界 $e(a,H)\le A-1-h$ 及另一轴的对应式。** 例如单取 $a=1$ 即有 $e(1,H)=A-1$，不能仅由正整数性推出旧界。以下用比例估计。

定义 $e(n,c)=A\lceil n/c\rceil-n$。首先由 $X-H\ge\Delta+63$ 和 $\tau<A+\Delta$，

$$\frac YH>\left(1-\frac2H\right)(\Delta+63)-1-\frac{63}{\Delta}-\frac{A+\Delta}H>\Delta(1-3/H)+57.$$

最后一步用 $H\ge51,\Delta\ge48,A/H<1$，有 $63-126/51-1-63/48-1>57$。特别 $Y>H$。由两种取整规则均有 $ah\ge Y-H$，于是

$$e(a,H)<A-ah/H\le A+1-Y/H.$$

若 $\Delta\le A$，则 $\tau\ge A-\Delta$，故 $e(\tau,A-1)\le\Delta$，$Y/H-e(\tau,A-1)>54$。若 $\Delta>A$，则 $e(\tau,A-1)<A+\Delta/(A-1)$。因 $1-3/H-1/(A-1)>0$，

$$Y/H-e(\tau,A-1)>57-3A/H-A/(A-1)>52.$$

两种情况均有 $e(\tau,A-1)+e(a,H)<A-51$。对另一端点仅用 $e(b,J)\le A-1$。余数若来自 $d\le A$ 则 $e(y-dc,A)=A-(y-dc)\le d-1$；若 $d>A$，任意非负整数的该损失都不超过 $A-1<d$。故 $e(R,A)\le h-1,\ e(S_1,A)\le j-1$。

设前五类按容量分组所需最少组数为 $g$，则

$$Ag+n_6=\nu+\sum_{i=1}^5 e_i<\nu+H+J-54=Aq-49.$$

所以 $g+\lceil n_6/A\rceil\le q$。又 $\nu-q=(A-1)(x-1)-H-J+5>0$，由 $H,J<X=A+x$ 及 $A\ge18,x\ge144$ 直接得出。零重数行略去，逐次拆分一个非单组至恰好 $q$ 组，随后按实际组大小建树。

## 4. 六类槽的真实树容量

一组大小为 $d$，记 $R_0=(z-l)(z-m),F=U+dR_0$。组根接 $d$ 个同型槽，目标槽函数为 $tR_0/F$。置

$$K=A+H+J-l-m,\quad E=K(l+m)+lm-HJ-A(H+J),\quad V=Klm-AHJ,\quad k=K-d.$$

有 $zR_0-F=kR_0+Ez-V$。当 $E>0$，把 $V$ 分成 $E$ 个相邻整数 $L_i=\lfloor(V+i)/E\rfloor$，$0\le i<E$。同一 $L$ 按容量 $\lfloor(lm-1)/L\rfloor$ 分组，满组加余组，共需 $h_0$ 组。当 $E=V=0$ 取空表。下面核 $l\le L\le m$ 及 $d\le K-h_0$。

第 2、4、6 类分别有 $K=H,J,A$，$E=V=0$，故表列容量可用。第 3 类 $K=A+1,E=H-A-1,V=JE$，只取 $L=J$，容量 $H-2\ge E$。第 5 类 $K=A+1,E=J-A-1,V=HE$，只取 $L=H$，容量 $J-2\ge E$。两类各需一组。

首类 $l=H-1,m=J-1$，$K=A+2,E=H+J-2A-3>0,V=2HJ-(A+2)(H+J-1)$。因 $V-lE=U(l)>0,\ mE-V=-U(m)>0$，相邻整数在所需区间内。又 $2lm-V=A(H+J-1)>E+2m$，所以 $EL\le V+E<2lm-2m$，得 $lm/L>E/2+1$。于是每种值容量 $\lceil lm/L\rceil-1\ge E/2$，至多两种值的分组数和不超过 $\lceil2E/E\rceil+1=3$。故允许 $d\le A-1$。

## 5. 从整数槽到树

每槽接 $k$ 个孩子，其中 $h_0$ 个对应非空组，其余为单点。对大小 $e$、同值 $L$ 的非空组，令 $B_i=R_0+e(z-L)$，$p=l+m-L-e$，$\eta=lm-eL\ge1$。由 $L(l+m-L)\ge lm$，有 $p\ge1$，且 $T=pL-\eta=(L-l)(m-L)\in[0,pL]$。

该孩子接 $e$ 个同型下层根。每个下层根接 $p$ 个节点，编号 $0\le i<p$ 的节点接 $v_i=\lfloor(T+i)/p\rfloor$ 个新点，各新点接 $L-v_i$ 个叶子。于是 $\sum v_i=T$，$0\le v_i\le L$。节点函数为 $(z-L+v_i)/(t(z-L))$，下层根函数为 $t(z-L)/B_i$，孩子函数为 $B_i/(tR_0)$。单点补位取 $B_i=R_0$。由 $\sum B_i=kR_0+Ez-V=zR_0-F$，槽函数为 $tR_0/F$，若 $k=0$ 则为单点。组根函数为 $F/(tU)$，因 $F-dR_0=U$。退化约分均在有理函数域内合法。

## 6. 交错、谱支撑与最短时间

特殊根接全部组根，$\sum F=qU+G=zU-D$，故其函数为 $tU/D$。每个二叶星中心为 $t/(z-2)$，于是 $g_{d_0}=D/(tN)$，$g_c=1/t$。对称单位向量 $(e_{a_0}+e_{b_0})/\sqrt2$ 到两个附着根各以 $\sqrt2$ 耦合，故

$$g_+=\frac1{t-2/t-2D/(tN)}=\frac{tN}{(z-2)(z-A)P}.$$

$N=(z-A+2)P+2W$。有 $N(2)>0$，$N(A)=2[(H-A)(J-A)-(H-A-1)(J-A-1)(X-A)]<0$，因前两因子分别至多是相应减一因子的两倍且 $X-A>4$。其余为 $N(H-1)=2(\Delta+1)>0,\ N(J-1)=-2(\Delta-1)<0,\ N(X)=2(X-H)(X-J)>0$。四次首一式严格交错。十个非零极点均保留，谱分解表明它们恰为对称向量的支撑。

反对称单位向量因两端邻居相同而属零特征空间。两支撑不交，故两端各自具有所述十一点支撑。正时间转移若相位为 $\gamma$，投影到反对称零模给 $\gamma=-1$，再投至 $\sqrt2$ 频率得 $\exp(-iT\sqrt2)=-1$，故 $T\ge\pi/\sqrt2$。等号时所有非零频率均是奇倍，相位皆为 $-1$，零模不变，确实实现转移。

## 7. 复核边界

候选证明已通过内部全链数学复核，有限整数回归（27,580 组改配非负与组数检查）不替代通式证明。没有运行 Lean，未主张图阶最优，未解决一般六元素及更大集合。

**归因及审查范围。** [Song Theorem 1.1(i),(iii)](https://arxiv.org/pdf/2610.41572v1#page=2) 已给四圈对顶结构、最短时间和相位，[Theorem 1.2](https://arxiv.org/pdf/2610.41572v1#page=3) 已给指定顶点谱支撑形式与关系。根预解式递归及按重数合并来自 [Lemma 7.1、Theorem 7.2、式(7.1)](https://arxiv.org/pdf/2610.41572v1#page=27)，正留数排除跨子树真实极点相消，[式(7.8)](https://arxiv.org/pdf/2610.41572v1#page=30) 允许单式内部约分，[式(7.5)](https://arxiv.org/pdf/2610.41572v1#page=28) 与 [Remark 8.7](https://arxiv.org/pdf/2610.41572v1#page=39) 给局部分拆机制；[Corollary 7.4](https://arxiv.org/pdf/2610.41572v1#page=31) 的 x=A、R=A−3 是单点侧、A−4 个二叶星和特殊分支的首层先例。本文的候选增量是全部含1的五元素正奇数集的统一非空实现、联动重配与严格组数预算，非上述方法本身。范围只覆盖 [Question 8.8](https://arxiv.org/pdf/2610.41572v1#page=39) 的 |S|=5 层，不涵盖更大支撑、全图谱、最小图阶。全链及整数分配、谱、联合预算和真实容量已分项内部交叉复核。限定查新未见相同全层或更强直接公开结果，全球优先权未经认证。未运行 Lean，未获同行评议。

[研究说明与范围](README.md) · [仓库许可范围](../LICENSE.md)
