; Princess should be able to handle this quantifier, expected result sat

(set-logic ALL)
(assert (forall ((x10 Int))
    (not (= x10 (/ 19 9)))
)
)
(check-sat)
