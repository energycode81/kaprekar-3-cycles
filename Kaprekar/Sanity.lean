import Kaprekar.Card

/-! Sanity checks of the definitions, and the axioms used so far. -/

#eval kaprekar 6174                       -- expect 6174
#eval kaprekar 495                        -- expect 495
#eval (kaprekar 64308654, kaprekar 83208762, kaprekar 86526432)
                                          -- expect (83208762, 86526432, 64308654)
#eval kaprekar 2111                       -- expect 999 (leading zero dropped)
#eval ((threeCyclePoints 3).card, (threeCyclePoints 4).card)   -- expect (0, 0)
#eval conjPoly 8 0 / 40                   -- a(8), expect 1
#eval conjPoly 1 1 / 40                   -- a(19), expect 1

#print axioms Kap.kap_state
#print axioms Kap.bridge

#print axioms Kap.cycle_in_fam
#eval ((Kap.PXset 12).card, (Kap.PYset 12).card)   -- expect (12, 6): a(12) = (12 + 3*6)/3 = 10
