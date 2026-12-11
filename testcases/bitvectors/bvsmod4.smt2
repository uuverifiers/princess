(set-logic QF_BV)
(declare-fun x () (_ BitVec 2))
(declare-fun y () (_ BitVec 2))
(assert (= x #b10))  ; x = 2
(assert (= y #b00))  ; y = 0

; (assert (not (= (bvsmod x y) x))) ; x % y != x (this is unsat)
(assert (= (bvadd (bvsmod x y) #b10) #b00)) ; this previously gave unsat, but should be sat

(check-sat)

