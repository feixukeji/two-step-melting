import Melting

/-! `two_step_melting` proves the proposition `Theorem1` of `Melting/Statement.lean`. -/

#check (Melting.two_step_melting : Melting.Theorem1)
#print axioms Melting.two_step_melting

-- Comparison inequalities (Section 3)
#print axioms Melting.comparisons
-- Hexatic upper bounds (Section 4)
#print axioms Melting.u
-- Hexatic and solid lower bounds (Sections 5 and 6)
#print axioms Melting.l
-- The liquid (Section 7)
#print axioms Melting.Hot.liquid
-- Gibbs states in infinite volume (Section 8)
#print axioms Melting.volume
