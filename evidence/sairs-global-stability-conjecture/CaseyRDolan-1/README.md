# Global convergence in the constant-rate SAIRS model

This submission addresses [Ottaviano, Sensi and Sottile, Conjecture 15](https://arxiv.org/abs/2109.05122) on [Left to Solve](https://lefttosolve.com/biology/p/sairs-global-stability-conjecture).

**Certified progress submitted for review.** Sections 1–3 and `run.py` give a uniform Lyapunov certificate for the two closed boxes below. Each has eight freely varying rates, $\beta_A>\delta_I$ and $R_0>1$. The scalar in `claim.json` is their total volume, $2627924553/250000$, in the displayed coordinates. The boxes are disjoint in $\gamma$. The rate ratios are more informative than the volume, which depends on the choice of time unit.

| Rate | Edge | Wide |
|---|---|---|
| $\mu$ | $[1/1000,1/100]$ | $[1/1000,1/10]$ |
| $\nu$ | $[1/10,1/5]$ | $[1/1000,1/10]$ |
| $\gamma$ | $[39,40]$ | $[1,2]$ |
| $\alpha$ | $[980,1000]$ | $[4,8]$ |
| $\delta_A$ | $[1/100,1/50]$ | $[1/4,2]$ |
| $\delta_I$ | $[14/5,31/10]$ | $[3,6]$ |
| $\beta_A$ | $[5,10]$ | $[7,64]$ |
| $\beta_I$ | $[20,50]$ | $[128,1024]$ |

**General argument for independent review.** I propose that the endemic equilibrium is globally asymptotically stable on the simplex with $A+I>0$ whenever $R_0>1$. The proof below allows nonnegative constant rates with $\mu,\alpha,\beta_I>0$. Sections 4–7 cover the cases outside Section 3. Section 7 uses an exact two-variable polynomial check included in `run.py`. The [companion note](../../../notes/sairs-global-stability-conjecture/CaseyRDolan-1.md) gives a standalone Lean proof with weaker positivity assumptions, including global existence, invariance and Lyapunov stability. The final theorem `SAIRS.global_result` allows $\mu=0$ and $\beta_I=0$ subject to the conditions in the note. The [verification package](https://github.com/CaseyRDolan/left-to-solve-biology/tree/dd18a783ef0d49030efef85484fa84c05d275b4b/verification/sairs) contains proof files and local guard verdicts for both proposed translations, #989 and #1133. It uses a different kinetic term in Section 6 and checks the matrices directly in Section 7. The theorem still needs review against the intended statement. The repository's machine-readable claim remains the two-box volume.

The proof in Section 3 lets a logarithmic term depend on the instantaneous growth rate. Its derivative brings in a second logarithm, whose sign can be controlled on the region entered by every trajectory. This treats all $\beta_I\ge\beta_A$ left after two simpler reductions. When $\beta_I<\beta_A$, a different choice of kinetic coefficient and a reduction to four quadratic forms suffice.

## 1. Domain, equilibrium and case split

Write $p=\beta_A$, $q=\beta_I$, $g=\gamma$, $\lambda=pA+qI$, and define

$$
\begin{aligned}
a&=\alpha+\delta_A+\mu, & b&=\delta_I+\mu, & m&=\mu+\nu+g,\\
P&=bp+\alpha q, & k&=b+\alpha, & C&=a+b+g,\\
D&=ab+gk, & \sigma&=abp/P, & \ell&=a+b-\sigma .
\end{aligned}
$$

Take $h=P/p$ for $p>0$. For $p=0$ use $h=\infty$ with $1/h=0$, so all ratios with denominator $h$ have their limiting values. Put $M=\max(a,b)$ and $n=\min(a,b)$. Always $h>b$, $\ell>b$, and $k>n$.

The vector field is

$$
\begin{aligned}
S'&=\mu+gR-(\mu+\nu+\lambda)S, & A'&=\lambda S-aA,\\
I'&=\alpha A-bI, & R'&=\delta_A A+\delta_I I+\nu S-(g+\mu)R .
\end{aligned}
$$

The sum of the derivatives is $\mu(1-S-A-I-R)$ and all zero faces have nonnegative inward flux. The unit simplex is compact and invariant, giving global existence. Starting with $A+I>0$, variation of constants gives $S,A,I>0$ at every positive time, since $\mu,\alpha,q>0$. The face $A=I=0$ is invariant and excluded. We never divide by $R$.

Set $S_0=(\mu+g)/m$. With $R$ eliminated, $S'=m(S_0-S)-\lambda S-g(A+I)$. Solving $I'=0$, then $A'=0$ for $A>0$, then $S'=0$ forces

$$
S_*=\frac{ab}{P},\qquad L=P(S_0-S_*),\qquad
A_*=\frac{b m L}{P D},\qquad I_*=\frac{\alpha m L}{P D},\qquad
R_*=\frac{\delta_A A_*+\delta_I I_*+\nu S_*}{g+\mu}.
$$

The formula for $R_*$ agrees with conservation by the sum identity. The divisors are positive and $R_0=S_0/S_*>1$ makes $L>0$. This proves uniqueness of the endemic equilibrium.

**Local stability in every case.** In $(S,A,I)$ coordinates the Jacobian there, with $\Lambda=pA_*+qI_*>0$, is

$$
\begin{pmatrix}
-m-\Lambda&-\sigma-g&-qS_*-g\\
\Lambda&\sigma-a&qS_*\\
0&\alpha&-b
\end{pmatrix}.
$$

Its characteristic polynomial is $z(z+m)(z+\ell)+\Lambda(z^2+Cz+D)$. The coefficients $1,c_1,c_2,c_3$ are positive and

$$
c_1c_2-c_3=(m+\ell)m\ell+C\Lambda^2+
\Lambda[m\ell+(m+\ell)C-D]>0
$$

since $m+\ell>b+g$ and $(b+g)C-D=b^2+g(a+b-\alpha+g)>0$. The cubic Routh–Hurwitz test gives local exponential stability. It remains to prove attraction.

**Partition of the proof.** Use the first applicable row.

| Condition | Argument |
|---|---|
| $h\le a$ | Section 4 |
| $h>a$ and $mC\ge D$ | Section 5 |
| $h>a$, $mC<D$ and $h\ge k$ | Sections 2–3 |
| $h>a$, $mC<D$ and $h<k$ | Sections 2, 6–7 |

In the last two rows $h>M$. Since $m>g$, we have $g^2+g(a-\alpha)<ab$ and hence $g<\sqrt{ab}\le M$. The two certified boxes are in the third row. In fact Section 3 just needs $h>M$, $h\ge k$ and $g<M$.

## 2. Growth coordinates and a compact range for the ratios

For $h>M$, put

$$
\begin{aligned}
X&=P(S-S_*), & v&=I', & r&=v/I, & \kappa&=P/\alpha,\\
H&=1+r/h, & J&=g(1-k/h), &
T&=\frac{r(r+\ell)}{H}, & Q&=D+\frac{Jr}{H}.
\end{aligned}
$$

Here $H,T,Q$ are functions of $r$. We have $\alpha A=(r+b)I$ and $\alpha\lambda=PIH$. Direct substitution gives

$$
\begin{aligned}
v'&=IHX-\ell v, & (v+\ell I)'&=IHX,\\
r'&=H(X-T)=(X+ab)H-(r+a)(r+b),\\
X'&=m(L-X)-\kappa IH(X+Q).
\end{aligned}
$$

Useful identities are

$$
T+ab=\frac{(r+a)(r+b)}{H},\quad Q=ab+\frac{g(r+k)}{H},\quad
H(T+Q)=F(r)=r^2+Cr+D,\quad \frac{dQ}{dr}=\frac J{H^2}.
$$

**Entry.** For positive times $r>-b$ and $S'\ge\mu-(\mu+\nu+\max(p,q))S$, so eventually $S$ has a positive lower bound. On $-b<r\le-n$ the product $(r+a)(r+b)$ is nonpositive and $H\ge1-b/h>0$. Thus $r'$ is eventually bounded below by a positive constant there and, by continuity, up to $-n+\varepsilon$ for some small $\varepsilon>0$. Every trajectory eventually stays above $-n+\varepsilon$. Also $r'\le P(1+r/h)-r^2$ for $r\ge0$, giving a finite upper bound. Hence $H>0$, $r+\ell>0$, $T>-ab$, $Q\ge ab$ and $F>0$ on a compact interval containing both zero and the tail of $r$. In particular no singularity occurs for $g=0$.

We also have $X\le L$ eventually. At $X=L$ the vector field points strictly downwards. If instead $X>L$ forever, then on the compact range just obtained $r'=H(X-T)$ has a positive lower bound for $r\le\varepsilon_1$ with $\varepsilon_1>0$ sufficiently small, since $T\le0$ for $r\le0$. This would force $I$ to grow at least exponentially eventually. Finally $T$ is strictly increasing from zero to infinity on $r\ge0$. At its positive root of $T=L$, $r'\le0$ once $X\le L$. Remaining above that root forever would again force exponential growth of $I$. We can therefore use $T\le L$ on the trajectory tail.

## 3. A logarithm with a variable scale when $J\ge0$

Assume $h>M$, $h\ge k$ and $g<M$. Define

$$
x=X/Q,\quad t=T/Q,\quad K(u)=\log(1+u)-\frac{u}{1+u},\qquad
B(X,r)=X-Q\log(1+X/Q).
$$

Here $x,t>-1$, since $X+ab=PS>0$ and $T+ab>0$. Use

$$
G(r)=\int_0^r \frac{Q(u)}{H(u)(T(u)+Q(u))^2}\,du,
\qquad
V=B+\kappa I(r+\ell)-mL\left[\frac{\ell}{D}\log(I/I_*)+G(r)\right].
$$

The derivatives $B_X=x/(1+x)$ and $B_r=-JK(x)/H^2$ give cancellation of $-\kappa IHX$ against $\kappa(v+\ell I)'$. Also $\dot G=(x-t)/(1+t)^2$. The exact identity

$$
\frac{x}{1+x}-\frac{t}{1+t}-\frac{x-t}{(1+t)^2}
=-\frac{(x-t)^2}{(1+x)(1+t)^2}
$$

then gives

$$
\begin{aligned}
V'={}&-mL\left[A(r)+\frac{(x-t)^2}{(1+x)(1+t)^2}\right]
       -mQ\frac{x^2}{1+x}+\frac{J}{H}Q(t-x)K(x),\\
A(r)={}&\frac{\ell r}{D}-\frac{t}{1+t}
       =\frac{r^2[\ell(C+r)-D]}{D F(r)} .
\end{aligned}
$$

### Two scalar estimates

First $k-\ell\le\sigma$ since $k\le a+b$. We also have $k-\ell\le M-\sigma$. This follows immediately when $\sigma\le M/2$. Otherwise $h<2n$ and

$$
k-\ell\le h-\ell=(h-M)(h-n)/h\le M(h-n)/h=M-\sigma .
$$

In particular $k-\ell\le M/2$. It follows that

$$
\ell(C-n)-D=M(M-\sigma)-g(k-\ell)\ge(M-g)(M-\sigma)>0.
$$

Thus $A(r)>0$ for $r\ne0$. Second, for $r\ge0$ we have the stronger estimate $A(r)\ge K(t)$. Indeed,

$$
t=\frac{r(\ell+r)}{D+(\sigma+g)r},\qquad
\ell^2+2\ell(\sigma+g)-2D=M^2+n^2-\sigma^2-2g(k-\ell)>0
$$

because $\sigma\le n$ and $g<M$. Clearing denominators now gives $t\le y+y^2/2$ with $y=\ell r/D$. Hence $1+t\le e^y$, as required.

### Controlling the last term of the derivative

We have $0\le J/H\le g<m$ because $k\ge n$. Also $K(0)=0$, $K'(u)=u/(1+u)^2$, and $0\le(1+u)K(u)\le u^2$ by $\log(1+u)\le u$.

* If $x\ge t$, the last term is nonpositive.
* If $x<t\le0$, then $t-x<1$. The term is bounded by $mQx^2/(1+x)$.
* If $0\le x<t$, then $K(x)\le K(t)\le A(r)$ and $Q(t-x)\le T\le L$. The term is bounded by $mL A(r)$.
* If $x<0<t$, then $(t-x)/(1+t)\ge -x$, $L\ge Qt$ and $t-x\le1+t$. Thus

$$
\frac{J}{H}Q(t-x)K(x)\le \frac{mQ(1+t)x^2}{1+x}
\le mQ\frac{x^2}{1+x}+mL\frac{(x-t)^2}{(1+x)(1+t)^2}.
$$

Consequently $V'\le0$, with equality possible only when $r=X=0$. In the third case $t>0$, and if $x=0$ the last term vanishes.

**Convergence.** On the tail, $G$ is bounded and $B,\kappa I(r+\ell)\ge0$. The negative logarithm prevents $I$ from approaching zero. The trajectory closure on this tail is compact in the domain of $V$. On its omega limit set $V$ is constant, so $X=r=0$. For these values $X'=mL-\kappa ID$ forces $I=I_*$ on any invariant subset. The only limit point is the endemic equilibrium. Together with Section 1 this proves global asymptotic stability in this case.

## 4. The case $h\le a$

Here $p>0$. Write $s=S-S_*$, $y=A-A_*$, $w=(I-I_*)/\alpha$, $\theta=q/p$, $f=A+\theta I$, $d=I-\alpha A/b$ and $\eta=\theta(a-h)/h\ge0$. For $\mathcal H(u)=u-u_*-u_*\log(u/u_*)$ let

$$
E=\mathcal H(f)+\eta\mathcal H(I).
$$

Since $f'=psf+\eta b d$, $I'=-bd$ and $I_*f-f_*I=-A_*d$,

$$
E'=p s(f-f_*)-\eta b A_*d^2/(If).
$$

To integrate the first term, introduce the scalar filter $z'=-mz+w$, initialized at zero at any positive time. Substitution of $w'=y-bw$ and $(s+y)'=-ms-(a+g)y-g\alpha w$ gives

$$
f-f_*=z''+(m+h)z'+mhz,\qquad
s=e-(z''+Cz'+Dz),\qquad e'=-me.
$$

Indeed $s+z''+Cz'+Dz=s+y+(C-m-b)w+(D-m(C-m))z$. This construction includes the parameter surface where the coefficient of $z$ vanishes.

Put $U=m+h$, $W=mh$, $B=CU-D-W$. With $c=h-b\le a-b$ we get

$$
B=b^2+(m-g)(a-c)+g(a-\alpha)+gm+c(a+b)>0.
$$

Multiplying the two second-order expressions gives

$$
\begin{aligned}
-s(f-f_*)&=Q_4'+(z'')^2+B(z')^2+DWz^2-e(f-f_*),\\
2Q_4&=(C+U)(z')^2+2(D+W)zz'+(CW+UD)z^2 .
\end{aligned}
$$

All filter variables through the third derivative are bounded because $m>0$ and the original state and its derivatives are bounded. In particular $Q_4$ is bounded. The derivative of $E+pQ_4$ bounds the time integral of the three squares, since $E\ge0$ and $e(f-f_*)$ is absolutely integrable. Uniform continuity then forces $z,z',z''\to0$ (otherwise there are disjoint time intervals of uniformly positive integral). The reconstruction above yields $w,y,s\to0$.

## 5. The case $h>a$ and $mC\ge D$

Use $s=S-S_*$, $z=I-I_*$, $v=I'$, $j=C-m$, $d=D-mj$ and $B=2m^2-d=m^2+mC-D\ge m^2$. Set $U=-\alpha s-v$, $Y=U-Dz/m$. The equations give

$$
U'=-mY+jv,\qquad Y'=-mY-dv/m,\qquad v'=-\lambda U-(\lambda+\ell)v .
$$

In addition $\lambda'+b\lambda=pS\lambda+(P-pa)A\ge0$, also for $p=0$. Take

$$
V=\frac{v^2}{2\lambda}+\frac{D}{2m}z^2+\frac{m}{2B}Y^2 .
$$

At positive times $\lambda>0$, and

$$
-V'=(1-m^2/B)v^2+(m^2/B)(Y+v)^2+
\left(\ell+\frac{\lambda'}{2\lambda}\right)\frac{v^2}{\lambda}.
$$

The last coefficient is at least $\ell-b/2>0$. Since $\lambda\le\max(p,q)$, $v^2$ and $(Y+v)^2$ are integrable and uniformly continuous. Thus $v,Y\to0$, including at $mC=D$.

On the omega limit set, $v=Y=0$. If $I>0$, invariance forces $U=0$ from $v'=0$, hence $z=0$ and the state is the endemic equilibrium. If $I=0$, then $A=0$ and $Y=0$ gives $S=S_0$. The omega limit set is connected as the nested intersection of compact connected tail closures. It must be a singleton. Convergence to the disease-free point is impossible since $v+\ell I=\alpha A+(\ell-b)I$ is positive and its derivative $\alpha\lambda(S-S_*)$ would eventually be positive.

## 6. The case $h>M$, $mC<D$, $h<k$ with small $g n$ after scaling

In Sections 6–7 divide all rates by $M$ and measure time accordingly. Recompute all derived quantities in these units. Now $M=1$, $ab=n\le1$, $g<\sqrt n$ and $1<h<k<1+n$. Section 6 treats $gn\le4/11$ and Section 7 treats $gn>4/11$.

Put $\tau=h-1\in(0,n)$ and define

$$
\ell=1+n\tau/h,\qquad j=-J=g(k-h)/h,\qquad
E=\ell h/\tau,\qquad B=1-D/E,\qquad w=1+X/E.
$$

We have $1<\ell\le3/2$, $w\ge1-n/E=1/\ell$ and

$$
B=\frac{h-gk\tau}{\ell h}>0,\qquad
\frac{j}{B}\le g\ell\frac{n-\tau}{1-n\tau}\le gn\ell,
$$

since $h-gk\tau\ge1-n\tau>0$ and $n\le1$. Use Section 2 and define

$$
f(u)=\frac{u(1-u/L)}{1+u/E},\qquad
G_6(r)=\int_0^r\frac{f'(T(s))}{H(s)}\,ds.
$$

For the scalar tangent estimate, direct expansion gives

$$
\begin{aligned}
f(T)+f'(T)(X-T)-f(X)&=\frac{(1/L+1/E)(X-T)^2}{(1+T/E)^2w},\\
(1+T/E)H^2(\ell r-f(T))&=r^2\left[H\left(\frac{\ell(r+\ell)}E-(1-\ell/h)\right)+\frac{(r+\ell)^2}{L}\right].
\end{aligned}
$$

The bracket is positive because $E(1-\ell/h)=\ell(\ell-n)$ and $r\ge-n$. Thus $f(X)-\ell r-f'(T)(X-T)\le0$ with equality only at $X=r=0$.

Now set

$$
V=\int_0^X\frac{u}{1+u/E}\,du
+\kappa I\left[D(r+\ell)+\frac{j r^2}{2(r+\ell)}\right]
-mL\left[\ell\log(I/I_*)+G_6(r)\right].
$$

Differentiation gives

$$
\begin{aligned}
V'&=mL[f(X)-\ell r-f'(T)(X-T)]+\frac{\kappa I}w\,\mathcal Q,\\
\mathcal Q&=-BH X^2+jrX+\frac{jw}2 H\frac{r(r+2\ell)}{(r+\ell)^2}X
-jw\frac{\ell r^2}{r+\ell}.
\end{aligned}
$$

If $j=0$ or $rX\le0$ then $\mathcal Q\le0$. Otherwise put

$$
U=\sqrt H\,|X|,\qquad Y=\ell|r|/\sqrt{r+\ell},\qquad Z=(r+\ell)/H.
$$

We have $1\le Z<h$ since $r+\ell-H=(r+n)(1-1/h)\ge0$ and $\ell<h$. For $r<0$, $Z\le\ell$. Also $|rX|=\sqrt Z\,UY/\ell$ and $H|rX|/(r+\ell)=UY/(\ell\sqrt Z)$.

**Positive $r,X$.** Split $w=1+X/E$ in the cross term and use $r(r+2\ell)/(r+\ell)^2\le\min(1,2r/(r+\ell))$. This gives

$$
\mathcal Q\le -(B-j/(2E))U^2+(j/\ell)(\sqrt h+1)UY-(j/\ell)Y^2 .
$$

This is negative definite since $4B\ell/j\ge11$ whereas $(\sqrt h+1)^2+2\ell/E<7$.

**Negative $r,X$.** Use $r(r+2\ell)/(r+\ell)^2=2r/(r+\ell)-r^2/(r+\ell)^2$. The second piece costs $jw|X|Y^2/(2\ell^2Z)\le jwnY^2/(2\ell^2)$. Thus

$$
\mathcal Q\le -BU^2+(j/\ell)(\sqrt\ell+w)UY-
(jw/\ell)(1-n/(2\ell))Y^2 .
$$

The discriminant is negative. Indeed $1/\ell\le w\le1$, so $\ell/w+w$ decreases with $w$ on this interval. Therefore

$$
\frac{(\sqrt\ell+w)^2}{w}\le\ell^2+1/\ell+2\sqrt\ell
\le9/4+2/3+5/2<11/2
\le\frac{4B\ell}j(1-n/(2\ell)).
$$

The middle estimate uses that $\ell^2+1/\ell$ increases on $[1,3/2]$. This proves $\mathcal Q\le0$. As in Section 3, the integral and the terms multiplied by $I$ are nonnegative, $G_6$ is bounded on the tail, and the logarithm keeps $I$ bounded away from zero. The equality condition from the tangent estimate again gives only the endemic equilibrium in the limit set.

## 7. The case of Section 6 with $gn>4/11$

Here $g>1/3$ and $n>1/2$, since $g<\sqrt n$ and $(1/2)^{3/2}<4/11$. Continue to use $M=1$ in parameter formulas. For derivatives in this section only, use time $a$ times the current time. Write

$$
b_0=b/a,\qquad m_0=m/a,\qquad g_0=g/a,\qquad j_0=\alpha/b,\qquad
N=1+g_0(1+j_0)=D/(ab).
$$

Use $\sigma_0=b/h$, $s=1-\sigma_0$ and

$$
\eta=\frac{m\ell}{D}=\frac{m_0(b_0+s)}{N b_0},\quad
H_0=\frac b\ell=\frac{b_0}{b_0+s},\quad
q_0=\frac{\sigma_0+g_0}{N},\quad
u=\frac1{R_0-1},\quad \rho=\frac{A_*}{S_*}=\frac{m_0}{Nu}.
$$

### Reduction to four forms

Let $x=S/S_*$, $Y=A/A_*$, $Z=I/I_*$, $z=Z-1$, $e=Y-Z$, $W=u(x-1)$ and $v=x-1+\rho(Y-1+sz/b_0)$. The equations imply

$$
Y'=x(\sigma_0Y+sZ)-Y,\qquad Z'=b_0e,\qquad
v'=-m_0(x-1)-\rho N(z+q_0e).
$$

For $D_0(y)=y-1-\log y$, $d=3/4$ and $\omega=\eta(q_0+H_0/2)/d$, take

$$
V=D_0(Y)+\frac s{b_0}D_0(Z)+\frac{v^2}{2d\rho N}+\frac{\omega z^2}{2ub_0}.
$$

Define

$$
\begin{aligned}
A_1&=1+\eta-d,\qquad B_1=q_0+\eta H_0-d\sigma_0,\\
Q(A,B)&=W^2+\eta z^2+\eta H_0 q_0 e^2+A Wz+B We+\frac{\eta H_0}2 ez .
\end{aligned}
$$

In these local variables differentiation gives

$$
-udV'=Q(A_1,B_1)+ds\left[\frac{u e^2}{YZ}-\frac{We}{Y}\right].
$$

For $W\ge0$ the bracket is at least $-We/Y$. For $W\le0$ use $u\ge-W$ to obtain the bound $-We/Z$. If $We\le0$ this suffices. For $We>0$ the bound is $-We/\max(Y,Z)$.

* When $\max(Y,Z)\ge1$ use $-We$.
* When $Z<Y<1$ we have $e/Y\le-z$ because $(1-Y)Z\ge0$. Since $W>0$ use $Wz$.
* When $Y<Z<1$ we have $e/Z\ge z+e$ because $(1-Z)Y\ge0$. Since $W<0$ use $-W(z+e)$.

It therefore suffices to prove positive definiteness for the four pairs below.

$$
(A_1,B_1),\quad (A_1,B_1-ds),\quad
(A_1+ds,B_1),\quad(A_1-ds,B_1-ds).
$$

### Exact sign certificate

Since $g\le1$, $h<k\le1+n$, $m\ge g>1/3$ and $mC<D$,

$$
\frac{\ell}{1+4n}\le\eta\le\frac{\ell}{4/3+n},
\qquad
\frac b h\frac{n+h}{1+2n}\le q_0=\frac b h\frac{n+gh}{n+gk}\le \frac b h .
$$

Indeed $D/g=n/g+k\le1+4n$ and $C=1+n+g\ge4/3+n$. For the lower bound on $q_0$ first increase $k$ to $1+n$, then increase $g$ to 1. Both operations decrease the ratio. Each matrix is affine in $\eta$ and in $q_0$ separately. Its value in this rectangle is a convex combination of its four corner values.

Parameterize $n=(1+x_1)/2$ and $h=1+nx_2$ on the closed unit square. Use both $b=n$ and $b=1$. Write the corner values as $\eta=\ell/d_1$ and $q_0=b l_1/(hN_1)$, where

$$
d_1\in\{1+4n,4/3+n\},\qquad
(l_1,N_1)\in\{(n+h,1+2n),(1,1)\}.
$$

For each of the $4\cdot2\cdot2\cdot2=32$ matrices, `four_forms()` multiplies the matrix of $2Q$ by $4hd_1N_1>0$. Before scaling, in variable order $(W,z,e)$, the matrix is

$$
\begin{pmatrix}
2 & A & B\\
A & 2\eta & \eta H_0/2\\
B & \eta H_0/2 & 2\eta H_0q_0
\end{pmatrix}.
$$

Its bottom diagonal entry is positive. The scaled trailing $2\times2$ minor and full determinant are polynomials. For each polynomial $\sum c_{ij}x_1^ix_2^j$ of separate degrees $(m_1,m_2)$, the code checks every tensor Bernstein coefficient

$$
\sum_{i\le r,\,j\le t} c_{ij}
\frac{\binom ri\binom tj}{\binom{m_1}i\binom{m_2}j},
\qquad 0\le r\le m_1,\quad 0\le t\le m_2 .
$$

This formula follows by expanding $x^i(x+1-x)^{m_1-i}$ and the corresponding expression in the second variable. The basis functions are nonnegative and sum to one. All 480 minor coefficients are at least $15$ and all 1,024 determinant coefficients are at least $164/3$. Sylvester's criterion in reverse coordinate order proves the required positivity throughout.

Thus $V'<0$ except at $W=z=e=0$, which is exactly the endemic equilibrium. Both entropy weights are positive. A sublevel reached at positive time keeps $Y,Z$ away from zero on the compact simplex. The derivative argument also holds at $S=0$, so the only possible omega limit point is the equilibrium. This completes the proposed general argument.

## Reproduction and scope

Run `python3 -I run.py` with Python 3.12. The program uses integers and rational numbers only. It checks 19 polynomial identities, carries out the Section 7 computation, and emits the two boxes, equilibrium enclosures, positive divisors for uniqueness, uniform lower bounds and volumes. The final line contains the exact interval for the volume of the union. The interval checks use each whole box as one leaf. State dependence was eliminated analytically in Sections 2–3, so no trajectory sampling or search over initial conditions is used.

Both boxes have $h>M$, $D>mC$ and $8g>n$. On Edge the program also checks

$$
1-b/h>15/16,\quad 1<D/(m\ell)<10/9,\quad R_0>7/4 .
$$

These imply the $s,t,u$ restrictions highlighted in desk handoff 7818, with $s=1-b/h$, $t=D/(m\ell)$ and $u=1/(R_0-1)$. Edge misses the two recovery tests of PR 442 as well. It has $\nu>\delta_A$ and $2500(g/U_*)^4S_*>169$ with $U_*=(\mu+\nu)S_*+aA_*$. This comparison concerns the hypotheses of those tests. It gives no evidence against stability.

The checker verifies finite algebra and bounds. The differential inequalities, entry argument, case coverage and limit-set reasoning are supplied for mathematical review. Only the two boxes enter the machine-readable claim.

## Prior work and attribution

* [Ottaviano, Sensi and Sottile](https://arxiv.org/abs/2109.05122), system (1) and Conjecture 15.
* [dhirabhishek, PR 389](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/389) gives the force entropy and quadratic identity behind Section 4. The scalar filter here avoids a singular parameter split.
* [mrcoven94, PR 442](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/442) supplies the kinetic variables of Section 5. Keeping the semidefinite derivative handles equality there.
* [mrcoven94, PR 563](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/563) gives the local cubic, growth variables and tangent method. Section 3 changes the storage to a variable logarithmic scale. Section 6 adapts the kinetic correction and the choice of $E$.
* Section 7 uses the normalized entropy family of keiichisince1986-bot, [desk note 6902](https://github.com/keiichisince1986-bot/left-to-solve-biology/blob/adf06f0ec1f212b2689c3da51b605e7a63be4612/notes/sairs-global-stability-conjecture/keiichisince1986-bot-2.md) and [desk note 7274](https://github.com/keiichisince1986-bot/left-to-solve-biology/blob/57e7d2ea672aefcb95c9de77a67265b3fcc92d60/notes/sairs-global-stability-conjecture/keiichisince1986-bot-4.md). The weights, four quadratic bounds and two-variable certificate here are derived above. No prior computer certificate is assumed.
