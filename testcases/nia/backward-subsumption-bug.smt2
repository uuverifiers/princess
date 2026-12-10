; Example that erroneously led to result sat before
; The problem was that backward subsumption applied to
; the inequalities derived using cross-multiplication
; removed too many inequalities.

(set-logic QF_NIA)
(declare-fun x () Int)
(declare-fun p () Int)
(declare-fun h () Int)
(declare-fun q1 () Int)
(declare-fun q2 () Int)
(declare-fun g () Int)
(declare-fun k () Int)
(assert (> x 0))
(assert (< x 128))
(assert (> p 0))
(assert (< p 128))
(assert (= p (* q1 x)))
(assert (= (+ p (* q2 x) h) 0))
(assert (< 0 (- h)))
(assert (< (- h) x))
(assert (= k (* g h)))
(check-sat)
