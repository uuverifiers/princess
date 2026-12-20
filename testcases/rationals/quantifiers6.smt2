; Princess should be able to handle this quantifier, expected result sat

(set-logic ALL)
(assert (forall ((x Real) (y Real))
    (=> (<= x y) (< x (+ y 0.5)))
)
)
(check-sat)
