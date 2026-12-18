import AvgPrec.Poly

/-! The polynomials whose nonnegativity makes up a certificate, built from the table of `U`. -/
namespace AvgPrec

/-- chart polynomials `(x, w, r)` in the variables `(x, l, m)` -/
def chartA : P3 × P3 × P3 :=
  (vX, Ops.add (Ops.mul vX vX) (Ops.mul vL (sub3 vX (Ops.mul vX vX))), Ops.mul vM vX)

def chartB : P3 × P3 × P3 :=
  (vX, Ops.add (Ops.mul vX vX) (Ops.mul (Ops.mul vL (sub3 (const3 1) vM)) (sub3 vX (Ops.mul vX vX))),
   Ops.add vX (Ops.mul vM (sub3 vX (Ops.mul vX vX))))

def Ux (U : P3) : P3 := lder U
def Uw (U : P3) : P3 := U.map lder
def Ur (U : P3) : P3 := U.map fun a => a.map lder

def compC (c : P3 × P3 × P3) (U : P3) : P3 := comp3 c.1 c.2.1 c.2.2 U

/-- `den * (U + U_x (r-x) + U_w (r²-w) + U_r r(1-r) - 2r((2-r)x-w))` on a chart -/
def polyH (den : ℤ) (U : P3) (c : P3 × P3 × P3) : P3 :=
  let x := c.1; let w := c.2.1; let r := c.2.2
  Ops.add (Ops.add (Ops.add (Ops.add (compC c U) (Ops.mul (compC c (Ux U)) (sub3 r x)))
    (Ops.mul (compC c (Uw U)) (sub3 (Ops.mul r r) w)))
    (Ops.mul (compC c (Ur U)) (Ops.mul r (sub3 (const3 1) r))))
    (Ops.scl (-2 * den) (Ops.mul r (sub3 (Ops.mul (sub3 (const3 2) r) x) w)))

/-- `- den * U_r` on a chart -/
def polyD (U : P3) (c : P3 × P3 × P3) : P3 := Ops.scl (-1) (compC c (Ur U))

/-- `den * bd * (bn/bd - (U(x,w,0) + w(1+2x) - 3x²))` with `w = x² + l(x-x²)` -/
def polyT (den bn bd : ℤ) (U : P3) : P3 :=
  let x := chartA.1; let w := chartA.2.1
  sub3 (const3 (bn * den))
    (Ops.scl bd (Ops.add (comp3 x w [] U)
      (Ops.scl den (sub3 (Ops.mul w (Ops.add (const3 1) (Ops.scl 2 x))) (Ops.scl 3 (Ops.mul x x))))))

end AvgPrec
