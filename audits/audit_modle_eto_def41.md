# Internal Line-by-Line Semantic Audit: `Unification.ModLe` and `Unification.NoModOrder` vs. Eto Definition 4.1

**Primary sources audited:**
1. `lean_unification/Unification/Defs.lean` (lines 17–22, 71–90, 136–222)
2. `lean_unification/Unification/ThreeWayEquiv.lean` (lines 895–1551, 1638–2407)
3. Eto (`arXiv:2612.39031`, HTML/Markdown extraction `eto_2612_39031.md`: Section 2.1 lines 163–198, Section 2.3 lines 233–237, Section 4.2 lines 663–691, Section 4.3–4.6 lines 695–939, Section 7.1–7.5 lines 1561–1924, Appendix B.1 lines 2978–2998, Appendix F.4 lines 4004–4010)
4. `lean_unification/README.md` (lines 1–29)

---

## Executive Verdict

- **On `Unification.ModLe` restricted to 4-leg integral tensors with nonempty finite alphabets:** **EQUIVALENT UP TO BENIGN NORMALIZATION** (effectively an **EXACT MATCH** to Eto's Definition 4.1 on that domain; every reformulation is provably bi-implicational).
- **On `Unification.NoModOrder` vs. Eto Definition 4.1's $\exists b \ge 1,\ X_2^{\otimes b} \not\preceq_M U_b$:** **EXACT MATCH** (all alphabets are nonempty and all tensors are 4-leg $\{0,1\}$-integral, so `NoModOrder ↔ (∃ b ≥ 1, X_2^{\otimes b} ⋠_M^{\text{Eto 4.1}} U_b)` holds unconditionally, and by Eto Theorem 4.3(b) also `↔ (∃ b ≥ 1, X_2^{\otimes b} ⋠_{\mathrm{A}}^{\text{Eto 4.2}} U_b)`).
- **On `Unification.ModLe`'s full polymorphic signature vs. Eto Definition 4.1:**
  1. **Domain specialization (strictly narrower):** fixed leg set $V = \mathrm{Fin}\, 4$ instead of arbitrary finite nonempty $V$, and integral tensors ($\mathbb{Z}$) instead of rational tensors ($\mathbb{Q}$). Both specializations remain inside the exact common domain of Eto Theorem 4.3(b), Corollary 4.5, and OpenAI `[22, §5.1]`.
  2. **Missing `Nonempty` typeclass hypothesis (minor domain overshoot):** `Defs.lean:155` omits `[∀ v, Nonempty (X v)] [∀ v, Nonempty (Y v)]` (required by Eto Definition 2.1, line 165). This causes degenerate behavior on empty alphabets, does **not** affect `NoModOrder` or any proof in `ThreeWayEquiv.lean`, and does **not** obstruct instantiating `ModSpectralPoint4` / `ModularFlatOnSquare` from genuine Eto objects (proved in §4 below).
  3. **Provenance/wording precision gap in `README.md`:** `README.md:3` loosely refers to `NoModOrder` as "our Mathlib transcription (`NoModOrder`) of Eto's two-error modular preorder (`arXiv:2612.39031`, Definition 4.1)." In fact, `ModLe` transcribes Eto Definition 4.1, whereas `Ub` and `NoModOrder` do **not** appear in `eto_2612_39031.md` — they are `lean_unification`'s own 4-cycle non-order formulation over `ModLe` (which `noRingIdentity_iff_noModOrder` proves equivalent to Alpöge's 4-cycle root statement recorded in Eto Appendix F.4, Theorem F.1, lines 4004–4008).

---

## 1. Clause-by-Clause Comparison: `Unification.ModLe` vs. Eto Definition 4.1

Eto's Definition 4.1 (`eto_2612_39031.md:665–678`) defines $S \preceq_M T$ for a nonempty finite leg set $V$, formats $\mathbf{X}=(X_v)_{v\in V}$ and $\mathbf{Y}=(Y_v)_{v\in V}$ of finite nonempty alphabets (`line 165`), and rational tensors $S \in \mathbb{Q}^{\mathbf{X}}$, $T \in \mathbb{Q}^{\mathbf{Y}}$ by:
> $\forall \varepsilon \in \mathbb{R}_{>0},\ \forall c \in \mathbb{Z}_{\ge 1},\ \exists K, N \in \mathbb{N},\ \forall n \ge N,\ \exists m \in \mathbb{Z}$ with $0 \le m \le 2^{\varepsilon n}$, $\exists M_v \in \mathbb{Z}[1/2]^{X_v^n \times ([m] \times Y_v^n)}$ with all entries satisfying $\operatorname{ht}(a) \le Kn$, and $\exists G_n, L_n \in \mathbb{Q}^{\mathbf{X}^n}$ such that
> $$S^{\otimes n} = \Bigl(\bigotimes_v M_v\Bigr)\bigl(\langle m \rangle \otimes T^{\otimes n}\bigr) + G_n + L_n, \quad G_n(x) \in 2^{cn}\mathbb{Z}, \quad |L_n(x)| \le 2^{-cn} \quad (\forall x). \tag{3}$$

`Unification.ModLe` (`Defs.lean:155–165`) defines:
```lean
def ModLe {X Y : Fin 4 → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℤ) (T : (∀ v, Y v) → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 1 ≤ c → ∃ K N : ℕ, ∀ n ≥ N,
    ∃ (m : ℕ) (M : ∀ v : Fin 4, (Fin n → X v) → Fin m → (Fin n → Y v) → ℚ)
      (G : (∀ v, Fin n → X v) → ℤ),
      (m : ℝ) ≤ 2 ^ (ε * n) ∧
      (∀ v x r y, IsDyadicHeight (K * n) (M v x r y)) ∧
      ∀ x, |(tensorPow S n x : ℚ) -
        (∑ r : Fin m, ∑ y : ∀ v, Fin n → Y v,
          (∏ v : Fin 4, M v (x v) r (y v)) * (tensorPow T n y : ℚ)) -
        (2 : ℚ) ^ (c * n) * G x| ≤ (2 : ℚ)⁻¹ ^ (c * n)
```

| Clause | Eto (`eto_2612_39031.md`) | Lean (`Defs.lean`) | Classification |
|---|---|---|---|
| **Preorder direction** | $S$ (target) on left, $T$ (supply) on right (`lines 237, 657, 673`) | `ModLe S T`: `S` on left, `T` inside restriction (`lines 156, 162–165`) | **Exact match** |
| **Outer quantifiers** | $\forall \varepsilon \in \mathbb{R}_{>0},\ \forall c \in \mathbb{Z}_{\ge 1},\ \exists K, N \in \mathbb{N},\ \forall n \ge N$ (`line 669`; `line 677` confirms $K$ chosen before $N$, i.e. independent of $n$) | `∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 1 ≤ c → ∃ K N : ℕ, ∀ n ≥ N` (`line 157`) | **Exact match** (invariant to $0 \in \mathbb{N}$ vs. $0 \notin \mathbb{N}$; see §2.4) |
| **Copy count $m$** | Integer $0 \le m \le 2^{\varepsilon n}$; $\langle 0 \rangle \otimes T = 0$ (`lines 665, 669`) | `(m : ℕ)`, `(m : ℝ) ≤ 2 ^ (ε * n)`; empty sum over `Fin 0` is `0` (`lines 158, 160, 163`) | **Exact match** |
| **Tensor power $S^{\otimes n}, T^{\otimes n}$** | Leg-wise Kronecker power on format $\mathbf{X}^n$ (`lines 195, 665`); $T^{\otimes 0} = \langle 1 \rangle$ on singletons (`line 811`) | `tensorPow S n x := ∏ i : Fin n, S (fun v => x v i)` on `∀ v, Fin n → X v` (`lines 146–148`) | **Exact match** |
| **Restriction of $\langle m \rangle \otimes T^{\otimes n}$** | $(\bigotimes_v M_v)(\langle m \rangle \otimes T^{\otimes n})$ (`lines 235, 665, 673`), expanded in fact (E1) (`line 727`) | `∑ r : Fin m, ∑ y : ∀ v, Fin n → Y v, (∏ v : Fin 4, M v (x v) r (y v)) * (tensorPow T n y : ℚ)` (`lines 163–164`) | **Benign normalization** (provably identical; see §2.2) |
| **Matrix domain & dyadic height** | $M_v \in \mathbb{Z}[1/2]^{X_v^n \times ([m] \times Y_v^n)}$, entries have $\operatorname{ht}(a) \le Kn$: $a \in \mathbb{Z}[1/2]$ with reduced denom $\le 2^{Kn}$ and $|a| \le 2^{Kn}$ (`lines 665, 669`) | `M v : (Fin n → X v) → Fin m → (Fin n → Y v) → ℚ` with `IsDyadicHeight (K * n) (M v x r y)`: $\exists k \in \mathbb{Z},\ a = k/2^{Kn} \land |a| \le 2^{Kn}$ (`lines 142–143, 158, 161`) | **Benign normalization** (provably equivalent for all $a \in \mathbb{Q}, H \in \mathbb{N}$; see §2.1) |
| **High error $G_n$** | $G_n \in \mathbb{Q}^{\mathbf{X}^n}$ with $G_n(x) \in 2^{cn}\mathbb{Z}$ (`lines 669, 673`) | `G : (∀ v, Fin n → X v) → ℤ`, term `(2 : ℚ) ^ (c * n) * G x` (`lines 159, 165`) | **Benign normalization** (exact bijection $G_n = 2^{cn} G$; see §2.3) |
| **Low error $L_n$ & norm** | $L_n \in \mathbb{Q}^{\mathbf{X}^n}$ with $S^{\otimes n} = P_n + G_n + L_n$, entrywise ($\ell_\infty$) $|L_n(x)| \le 2^{-cn}$ (`lines 669, 673`) | Eliminated as $S^{\otimes n} - P_n - 2^{cn} G$, entrywise `|...| ≤ (2 : ℚ)⁻¹ ^ (c * n)` in `ℚ` (`lines 162–165`) | **Benign normalization** (provably equivalent; see §2.3) |
| **Leg set $V$** | Any finite nonempty set $V$ (`line 665`) | Fixed $V = \mathrm{Fin}\, 4$ (`line 155`) | **Domain specialization** (narrower; exact match for 4-leg tensors) |
| **Coefficient ring of $S, T$** | Rational $S \in \mathbb{Q}^{\mathbf{X}}, T \in \mathbb{Q}^{\mathbf{Y}}$ (`lines 665, 677`; `[22, §5.1]` uses dyadic; Thm. 4.3(b) & Cor. 4.5 use integral) | Integral `S : (∀ v, X v) → ℤ`, `T : (∀ v, Y v) → ℤ` (`line 156`) | **Domain specialization** (narrower; exact match on integral tensors) |
| **Nonemptiness of alphabets** | Every $X_v, Y_v$ finite **and nonempty** (`Def. 2.1, line 165`) | `[∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]` — **no `Nonempty`** (`line 155`) | **Minor semantic gap** on empty alphabets only (zero effect on `NoModOrder`; see §3.1) |

---

## 2. Proofs of Equivalence for Benign Normalization Differences

### 2.1 Dyadic height: `IsDyadicHeight H a` $\iff$ Eto's $a \in \mathbb{Z}[1/2] \land \operatorname{ht}(a) \le H$

**Claim.** For every $H \in \mathbb{N}$ and every $a \in \mathbb{Q}$,
$$\bigl(\exists k \in \mathbb{Z},\ a = k / 2^H \ \land\ |a| \le 2^H\bigr) \iff \bigl(a \in \mathbb{Z}[1/2] \ \land\ \operatorname{denom}_{\mathrm{red}}(a) \le 2^H \ \land\ |a| \le 2^H\bigr).$$

**Proof.**
- ($\Rightarrow$) Write $a = k / 2^H$ with $k \in \mathbb{Z}$. Clearly $a \in \mathbb{Z}[1/2]$. Express $a = p / q$ in lowest terms ($q \in \mathbb{Z}_{>0}$, $\gcd(|p|, q) = 1$). Then $p \cdot 2^H = k \cdot q$; since $\gcd(|p|, q) = 1$, $q \mid 2^H$, hence $q \le 2^H$. The bound $|a| \le 2^H$ is identical.
- ($\Leftarrow$) Suppose $a \in \mathbb{Z}[1/2]$ has reduced fraction $a = p / q$ with $q \le 2^H$ and $|a| \le 2^H$. Since $a \in \mathbb{Z}[1/2]$, $a = m / 2^e$ for some $m \in \mathbb{Z}, e \in \mathbb{N}$, so $p \cdot 2^e = m \cdot q$, forcing $q \mid 2^e$. Hence $q = 2^r$ for some $r \in \mathbb{N}$. Since $2^r = q \le 2^H$, we have $r \le H$, so $k := p \cdot 2^{H - r} \in \mathbb{Z}$ satisfies $a = p / 2^r = k / 2^H$. The bound $|a| \le 2^H$ is identical. (For $a = 0$, $p = 0, q = 1 = 2^0 \le 2^H$ and $k = 0$.) $\square$

*Remark on alternative height conventions.* Even if `[22, §5.1]` were read with reduced-numerator/denominator height $\max(|p|, q) \le 2^H$, one has $\max(|p|, q) \le 2^H \implies \operatorname{ht}(a) \le H \implies \max(|p|, q) \le 2^{2H}$; since $H = Kn$ with $K$ existentially quantified before $N$, replacing $K$ by $2K$ gives the identical relation $\preceq_M$. Similarly, Eto's reading of "$O_{X,Y,c,\varepsilon}(n)$" as $\le Kn$ (`line 677`) is equivalent to $\le Kn + C_0$ for all $n \ge 1$ via $K' = K + C_0$.

### 2.2 Curried matrix sum vs. $(\bigotimes_v M_v)(\langle m \rangle \otimes T^{\otimes n})$

By Eto's Definition 2.4 (`line 235`) and Section 4.2 (`line 665`), $\langle m \rangle \otimes T^{\otimes n}$ has alphabets $[m] \times Y_v^n$ and entry $\mathbf{1}[r_0 = r_1 = r_2 = r_3]\, T^{\otimes n}(y)$ at $((r_v, y_v))_{v \in \mathrm{Fin}\, 4}$ (and equals $0$ when $m = 0$). Contracting with $M_v \in \mathbb{Z}[1/2]^{X_v^n \times ([m] \times Y_v^n)}$ gives
$$\Bigl(\Bigl(\bigotimes_{v \in \mathrm{Fin}\, 4} M_v\Bigr)(\langle m \rangle \otimes T^{\otimes n})\Bigr)(x) = \sum_{r \in \mathrm{Fin}\, m} \sum_{y \in \prod_v Y_v^n} \Bigl(\prod_{v \in \mathrm{Fin}\, 4} M_v(x_v, (r, y_v))\Bigr) T^{\otimes n}(y),$$
which is definitionally the sum at `Defs.lean:163–164` (matching Eto's fact (E1), `line 727`), including $m = 0$ where both evaluate to $0$. Leg-wise locality is strictly enforced by Lean's typing: `M v` receives only `x v` and `y v`, never `x w` or `y w` for $w \neq v$.

### 2.3 Elimination of $L_n$, factoring $G_n = 2^{cn} G$, and inequality in $\mathbb{Q}$ vs. $\mathbb{R}$

In Eto's Eq. (3), $G_n(x) \in 2^{cn}\mathbb{Z} \iff \exists G(x) \in \mathbb{Z},\ G_n(x) = 2^{cn} G(x)$. Given $S \in \mathbb{Z}^{\mathbf{X}}, T \in \mathbb{Z}^{\mathbf{Y}}, M_v$ dyadic, and $G \in \mathbb{Z}^{\mathbf{X}^n}$, the tensor $L_n := S^{\otimes n} - P_n - 2^{cn} G$ is automatically rational (in fact in $2^{-4Kn}\mathbb{Z}^{\mathbf{X}^n} \subseteq \mathbb{Q}^{\mathbf{X}^n}$), so quantifying $\exists L_n \in \mathbb{Q}^{\mathbf{X}^n}$ (or $\mathbb{R}^{\mathbf{X}^n}$) satisfying Eq. (3) is identical to asserting $|S^{\otimes n}(x) - P_n(x) - 2^{cn} G(x)| \le 2^{-cn}$. In Lean 4, `⁻¹` binds tighter than `^`, so `(2 : ℚ)⁻¹ ^ (c * n) = (2 ^ (c * n))⁻¹ = 2^{-cn}` (confirmed in `ThreeWayEquiv.lean:1537, 2235`), and $\mathbb{Q} \hookrightarrow \mathbb{R}$ preserves order and absolute value.

### 2.4 Convention on $0 \in \mathbb{N}$ for $K, N$

Whether $\mathbb{N}$ includes $0$ or starts at $1$, `∃ N, ∀ n ≥ N, P n` is provably invariant (replace $N = 0$ by $N = 1$). Likewise, `IsDyadicHeight` is monotone in $H$ ($a = k/2^{H_1} = (k \cdot 2^{H_2 - H_1})/2^{H_2}$ for $H_1 \le H_2$), so `∃ K : ℕ` and `∃ K ≥ 1` are provably equivalent once $n \ge 1$.

---

## 3. Genuine Semantic Gaps & Scope Distinctions

### 3.1 Missing `Nonempty` hypothesis on alphabets (`Defs.lean:155, 200, 215`)

- **Gap:** Eto's Definition 2.1 (`line 165`) requires every alphabet $X_v, Y_v$ to be nonempty. `Defs.lean:155` requires only `[∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]`.
- **Exact behavior on empty alphabets:**
  - If $\exists v,\ X_v = \emptyset$: for all $n \ge 1$, `Fin n → X v` is empty, so `∀ x, ...` in `ModLe S T` holds vacuously (take $N = 1, K = 0, m = 0$). Thus `ModLe S T` is unconditionally **true** for all $T$ (even $T = 0$).
  - If $\forall v,\ X_v \neq \emptyset$ and $\exists v,\ Y_v = \emptyset$: for all $n \ge 1$, `∀ v, Fin n → Y v` is empty, so the restriction sum is $0$. Then `ModLe S T` holds iff $S = 0$: if $S(x_0) = a \in \mathbb{Z}\setminus\{0\}$, choosing $c = \lceil \log_2(|a| + 1) \rceil + 1$ gives $0 < |a|^n < \frac{1}{2} 2^{cn}$ for every $n \ge 1$, whence $|a^n - 2^{cn} g| \ge \min(|a|^n, \frac{1}{2} 2^{cn}) \ge 1 > 2^{-cn}$ for all $g \in \mathbb{Z}$.
- **Impact on `NoModOrder` and `ThreeWayEquiv.lean`:** **None.** Every concrete tensor in `Defs.lean` and `ThreeWayEquiv.lean` has nonempty alphabets (`Fin 2`, `Fin b → Fin 2`, `Fin (b + 1) × (Fin b → Fin 2)`).

### 3.2 Domain specialization ($|V| = 4$ and $\mathbb{Z}$-coefficients)

- `ModLe` is defined only on $V = \mathrm{Fin}\, 4$ and integral tensors ($\mathbb{Z}$), whereas Eto's Definition 4.1 (`lines 665–677`) covers arbitrary nonempty finite $V$ and rational tensors ($\mathbb{Q}$).
- Thus `ModLe` cannot express Eto's general multi-site/lattice relations (e.g. Definition 4.6 on $\Lambda_m$, Theorem 4.3(c)–(d) on non-integral tensors, or Theorem 8.16 on 8–9 points). However, on 4-leg integral tensors with nonempty alphabets — which includes all tensors in `NoModOrder` and sits inside the exact domain of Eto Theorem 4.3(b) and Corollary 4.5 — `ModLe` agrees with Eto Definition 4.1 identically.

### 3.3 Provenance of `Ub` and `NoModOrder` vs. Eto's paper

- **What matches Eto:**
  - `X2` (`Defs.lean:168–169`) is $\mathrm{EPR}_2(0, 2) \otimes \mathrm{EPR}_2(1, 3)$, matching Eto's $X_2$ (`line 1565`) under Eto's cyclic 4-cycle vertex numbering $(0, 1, 2, 3) = (a, b, a', b')$ (`Appendix F.4, line 4004`; `Def. 7.1, line 1576`).
  - `T1`, `T2` (`Defs.lean:172–177`) are the two opposite-edge-pair tensors $\mathrm{EPR}_2(0, 1) \otimes \mathrm{EPR}_2(2, 3)$ and $\mathrm{EPR}_2(1, 2) \otimes \mathrm{EPR}_2(3, 0)$ (their entrywise sum is Eto's $W_2$, `Remark 7.14, line 1918`). *Notational caution:* in Eto Section 7.1 (`lines 1602, 1612`), $T_1 = T_{\kappa=1} = X_2$ and $T_2 = T_{\kappa=2}$, which is unrelated to `Defs.lean`'s `T1, T2`.
  - `cycleBlock b p` (`Defs.lean:180–185`) equals $T_1^{\otimes p} \otimes T_2^{\otimes (b-p)}$ under the canonical leg-wise bijection `Fin b → Fin 2 ≃ (Fin p → Fin 2) × (Fin (b - p) → Fin 2)`, and `Ub b` (`Defs.lean:188–191`) equals the direct sum $\bigoplus_{p=0}^b (T_1^{\otimes p} \otimes T_2^{\otimes (b-p)})$ (Eto `line 195`).
- **What is NOT in Eto:** `eto_2612_39031.md` never defines $U_b$ or states `NoModOrder`. Instead, Eto Appendix F.4 (`Theorem F.1, lines 4004–4008`) states Alpöge's **4-cycle root statement**, which matches `AbcFoundations.NoRingIdentity` (`Defs.lean:71–90`) verbatim!
- **Why the quantifier `∃ b ≥ 1` in `NoModOrder` is essential (and sharp):**
  - At $b = 1$, **`ModLe (tensorPow X2 1) (Ub 1)` is unconditionally TRUE** — in fact $X_2 \lesssim U_1$ holds by exact $\{0,1\}$-restriction!
    *Proof:* Contracting $T_1 \otimes T_2 = \mathrm{EPR}_2(0,1)\otimes\mathrm{EPR}_2(2,3)\otimes\mathrm{EPR}_2(1,2)\otimes\mathrm{EPR}_2(3,0)$ at legs $1, 3$ (via $e_{(a,b)} \mapsto \delta_{ab} e_0$) yields $\mathrm{EPR}_4(0, 2)$; contracting at legs $0, 2$ yields $\mathrm{EPR}_4(1, 3)$; hence $(T_1 \otimes T_2)^{\otimes 2} \ge \mathrm{EPR}_4(0, 2) \otimes \mathrm{EPR}_4(1, 3) = X_2^{\otimes 2}$. In $U_1^{\otimes 4k} = (T_1 \oplus T_2)^{\otimes 4k}$, keeping the $\binom{4k}{2k}$ balanced summands gives $U_1^{\otimes 4k} \ge \langle \binom{4k}{2k} \rangle \otimes (T_1 \otimes T_2)^{\otimes 2k}$. Since $(4k+1)\binom{4k}{2k} \ge 2^{4k}$,
    $$\langle 4k + 1 \rangle \otimes U_1^{\otimes 4k} \ge \langle 2^{2k} \rangle \otimes \langle 2^{2k} \rangle \otimes X_2^{\otimes 2k} \ge \mathrm{EPR}_{2^{2k}}(0,2) \otimes \mathrm{EPR}_{2^{2k}}(1,3) \otimes X_2^{\otimes 2k} = X_2^{\otimes 4k}.$$
    Padding $r = n \bmod 4 \le 3$ by $\langle 4^r \rangle \le \langle 64 \rangle$ yields $\langle 64(n+1) \rangle \otimes U_1^{\otimes n} \ge X_2^{\otimes n}$ for all $n \ge 1$ via $\{0,1\}$-maps ($K = 0$, $G_n = L_n = 0$). Hence $X_2 \lesssim U_1$ and (by Eto Proposition 4.12) $X_2 \preceq_M U_1$.
  - Furthermore, inspecting `crossingBuilt_of_forall_modLe` (`ThreeWayEquiv.lean:1638–1654`), the proof only uses a single $b$ satisfying $b + 1 \le 2^{(\delta/4)b}$ for each $\delta > 0$, so `NoModOrder` is actually equivalent to the stronger-looking eventual form:
    $$\text{Seed.Claim} \iff \text{NoRingIdentity} \iff \exists b \ge 1,\ X_2^{\otimes b} \not\preceq_M U_b \iff \forall^\infty b,\ X_2^{\otimes b} \not\preceq_M U_b.$$

---

## 4. Audit of `ThreeWayEquiv.lean` Bridges and Axiomatized Interfaces (`ModSpectralPoint4`, `ModularFlatOnSquare`)

1. **`seedClaim_iff_noModOrder` & `noRingIdentity_iff_noModOrder` (`ThreeWayEquiv.lean:1425–2305`):**
   - **Forward (`crossingBuilt_implies_forall_modLe`, lines 1425–1551):** Given `b ≥ 1, ε > 0, c ≥ 1`, applies `bounded_ringIdentity_of_crossingBuilt` at `δ = ε / b`, `C = c`, scale $N = bn$, producing $J \le 2^{\varepsilon n}$, height $K = (2c+5)b$, $G = 2^{c(b-1)n} Z$, and real error $\le 2^{-cbn} \le 2^{-cn}$. Every clause of Eto Definition 4.1 is witnessed faithfully without cheating on heights, copy counts, or error norms.
   - **Backward (`crossingBuilt_of_forall_modLe`, lines 1638–2289):** Uses `ModLe (tensorPow X2 b) (Ub b)` at a single $b$ with $b + 1 \le 2^{(\delta/4)b}$, expands height-$Kn$ dyadic entries into $2(2Kn+1)$ signed binary bits (matching Eto's fact (E4), `line 742`), expands `Ub b^n` over $(b+1)^n$ block profiles, pads $k = bn + r$ ($r < b$), and applies `ofInt_mem_nearSpan_of_twoError`. Clean and sound.

2. **`ModSpectralPoint4` / `HasModSpec4` (`Defs.lean:199–210`) & `ModularFlatOnSquare` (`Defs.lean:214–220`):**
   - **Strictly weaker interfaces (safe for one-way implications):** Neither structure encodes the full axioms of Eto Definitions 2.8, 3.1, or 4.4; both retain only the minimal consequences needed for `hasModSpec4_implies_noModOrder` (`ThreeWayEquiv.lean:2360–2407`) and `modularFlat_not_modLe_at_b8` (`lines 2330–2344`).
   - **Instantiation check (zero tensors & empty alphabets):** Even though `mono` (`Defs.lean:202–203, 216–217`) omits Eto's `Nonempty` and `S ≠ 0, T ≠ 0` hypotheses (cf. Eto Cor. 4.5, `line 788`), every genuine Eto modular flat $F$ (with Alpöge's convention $F(0) = 0 \le F(T)$, `line 371`) and every genuine modular spectral point $\varphi$ (with $\varphi(0) = 0$, $\varphi(\langle 1 \rangle) = 1 \le \varphi(T)$ for $T \neq 0$, `line 279`) validly instantiates `ModularFlatOnSquare` / `ModSpectralPoint4` by assigning `val S := 0` on empty formats:
     - `mono`: if $S = 0$ or some $X_v = \emptyset$, `val S = 0 ≤ val T`; if $S \neq 0$ with all $X_v \neq \emptyset$ and `ModLe S T`, then $T \neq 0$ and all $Y_v \neq \emptyset$ (by §3.1's proof), so Eto Corollary 4.5 / modularity applies directly.
     - `mul_pow` at $b = 0$: `tensorPow S 0` is $\langle 1 \rangle$ on nonempty singleton alphabets `Fin 0 → X v` even if $S = 0$ or some $X_v = \emptyset$, and in Lean `0 ^ 0 = 1 = φ(⟨1⟩)`.
     - `val_X2_pow` & `val_Ub_le`: at $y_\square$, Eto Example 2.12 (`line 315`), Theorem 3.9 (`line 541`), (T3) (`line 1680`), and Theorem 7.6 (`line 1702`) give $\mathrm{w}(y_\square) = 2\sqrt{2}$, $F(X_2^{\otimes b}; y_\square) = 4b\log 2$, $F(T_1) = F(T_2) = 2\sqrt{2}\log 2$, and $R_{y_\square}(U_b) = (b+1)2^b$, yielding exact equality $F(U_b; y_\square) = 2\sqrt{2}(b + \log_2(b+1))\log 2$ for every flat (including $b = 0$).

---

## 5. Recommended Edits to `Defs.lean` and `README.md`

### 5.1 `lean_unification/Unification/Defs.lean`
1. **Add `[∀ v, Nonempty (X v)] [∀ v, Nonempty (Y v)]` (optional hygiene edit; requires re-running build/leanchecker/SHA locks if applied):**
   - On `ModLe` (`line 155`), `ModSpectralPoint4.{val, nonneg, mono, mul_pow}` (`lines 200–205`), and `ModularFlatOnSquare.{val, mono}` (`lines 215–217`), adding `[∀ v, Nonempty (X v)]` eliminates the vacuous empty-alphabet behavior and matches Eto Definition 2.1 (`line 165`) literally. (All proofs in `ThreeWayEquiv.lean` pass unchanged because every alphabet used there is nonempty.)
2. **Tighten docstrings (`lines 150, 171–177, 193, 197`):**
   - Line 193 (`NoModOrder`): clarify that `U_b` and `NoModOrder` are this library's blocked 4-cycle non-order formulation over Eto's Definition 4.1 preorder (not a named definition in `eto_2612_39031.md`, while `noRingIdentity_iff_noModOrder` proves it equivalent to Eto's Appendix F.4 Theorem F.1 root statement).
   - Line 197 (`ModSpectralPoint4`): change `"A 4-point modular spectral point"` to `"Interface capturing a 4-point modular spectral point"` to match `ModularFlatOnSquare`'s docstring (`line 212`).
   - Lines 171–177 (`T1, T2`): add a brief note distinguishing `T1, T2` (opposite edge-pair tensors) from Eto Section 7.1's $T_{\kappa=1}, T_{\kappa=2}$.

### 5.2 `lean_unification/README.md`
1. **Line 3:** Replace
   > `and also equivalent to our Mathlib transcription (NoModOrder) of Eto's two-error modular preorder (arXiv:2612.39031, Definition 4.1).`
   with
   > `and also equivalent to the blocked 4-cycle non-order statement NoModOrder (∃ b ≥ 1, X_2^{\otimes b} ≰_M U_b) formulated over our Mathlib transcription (ModLe) of Eto's two-error modular preorder (arXiv:2612.39031, Definition 4.1) on 4-leg integral tensors.`
2. **Lines 18 & 22:** Update the pending-audit note (`NoModOrder`'s semantic fidelity to Eto's Definition 4.1 remains a separate audit) to cite `../audit_modle_eto_def41.md`, explicitly noting:
   - `ModLe` is an exact match (up to provably equivalent normalizations) to Eto Definition 4.1 on 4-leg integral tensors with nonempty alphabets (and omits `Nonempty` on arbitrary types, with zero effect on `NoModOrder`);
   - `Ub` and `NoModOrder` are `lean_unification`'s own 4-cycle statement over `ModLe` (proved equivalent to Eto's Appendix F.4 Theorem F.1 root statement via `noRingIdentity_iff_noModOrder`).
