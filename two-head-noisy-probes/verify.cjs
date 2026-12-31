function verify(emit) {
  function check(condition, label) {
    if (!condition) throw new Error(label)
  }

  // Sparse multivariate polynomials over the integers.
  const polynomial = (name) => new Map([[name, 1n]])
  function add(...inputs) {
    const out = new Map()
    for (const input of inputs) {
      for (const [m, c] of input) {
        const value = (out.get(m) ?? 0n) + c
        if (value === 0n) out.delete(m)
        else out.set(m, value)
      }
    }
    return out
  }
  function mul(left, right) {
    return add(...Array.from(left, ([m, c]) => new Map(
      Array.from(right, ([n, d]) => [[...(m + n)].sort().join(""), c * d])
    )))
  }
  function minus(left, right) {
    return add(left, mul(new Map([["", -1n]]), right))
  }
  const [a, b, c, z, p0, p1, p2] = [..."abczijk"].map(polynomial)
  const a2 = mul(a, a)
  const z2 = mul(z, z)
  const W = add(a2, minus(c, mul(a, b)))
  const WA = add(p0, mul(a2, p2), minus(new Map(), mul(a, p1)))
  const WB = minus(WA, mul(W, p2))
  const WC = add(mul(minus(b, a), WA), mul(W, minus(mul(a, p2), p1)))
  const Q = add(z2, mul(b, z), c)
  const P = add(mul(p2, z2), mul(p1, z), p0)
  const residual = minus(minus(mul(WA, Q), mul(add(z, a), add(mul(WB, z), WC))), mul(W, P))
  check(residual.size === 0, "cleared perturbation identity")
  emit("PASS symbolic perturbation identity; residual has 0 monomials")

  const interpolation = [0n, 1n, 2n].map(
    d => 6n * (1n ** d) - 8n * (2n ** d) + 3n * (3n ** d)
  )
  check(interpolation.every((value, d) => value === (-1n) ** BigInt(d)), "interpolation basis")
  emit("PASS interpolation basis (-1)^d for d=0,1,2: " + interpolation.join(","))

  // All box endpoints are integers divided by 32.
  const den = 32n
  const aHi = 81n
  const bHi = 161n
  const cLo = 167n
  const cHi = 169n
  const wErrNum = 1n + den + aHi
  const qAtMinus1 = den - bHi + cLo
  const qAtMinus4 = 16n * den - 4n * bHi + cLo
  const qAt3 = 9n * den + 3n * bHi + cHi
  check(8n * wErrNum < den ** 2n, "abs(W+1) < 1/8")
  check(den < 79n && aHi < 4n * den, "a lies in (1,4)")
  check(qAtMinus1 > 0n && qAtMinus4 > 0n, "endpoint signs")
  check(cLo > 5n * den && qAt3 < 30n * den, "denominator bounds")
  for (const [lo, hi] of [[79n, aHi], [159n, bHi], [cLo, cHi]]) {
    check(hi < 2n * lo, "box coefficient ratio < 2")
  }
  emit(`PASS box |W+1| <= ${wErrNum}/${den ** 2n}, Q(-1) >= ${qAtMinus1}/${den}, Q(-4) >= ${qAtMinus4}/${den}, Q(3) <= ${qAt3}/${den}`)

  check(8n * aHi ** 2n * 10n < 74n * 7n * den ** 2n, "|A| < 7.4")
  check(10n * (8n * aHi ** 2n + 7n * den ** 2n) < 84n * 7n * den ** 2n, "|B| < 8.4")
  check((bHi - 79n) * 74n < 20n * 10n * den && aHi < 20n * den, "|C| < 20")
  check(20n * 64n === 1280n && 64n * 50n === 25n * 128n, "step and probe margins")
  emit("PASS sign-normalized direction < 20; box step 1/1280; three-probe noise factor 1/50")

  const lagrangeNumerators = [[6n, -5n, 1n], [3n, -4n, 1n], [2n, -3n, 1n]]
  const lagrangeDenominators = [2n, -1n, 2n]
  const abs = n => n < 0n ? -n : n
  const weights = lagrangeNumerators.map((cs, i) =>
    cs.reduce((n, c) => n + abs(c), 0n) / abs(lagrangeDenominators[i])
  )
  check(weights.join(",") === "6,8,3" && weights.reduce((a, b) => a + b, 0n) === 17n, "Lagrange coefficient budget")
  check(17n * 30n ** 2n === 15300n, "evaluation separation constant")
  emit("PASS Lagrange coefficient budget 17; evaluation separation denominator 15300")
}
verify(console.log)
