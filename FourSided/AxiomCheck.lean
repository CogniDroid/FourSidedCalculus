/-
Which axioms the main results rest on. None may list `sorryAx`.

Not imported by `FourSided.lean`, so the ordinary build stays quiet. Run on demand with
  lake build FourSided.AxiomCheck
-/
import FourSided.HalfSlot
import FourSided.Crossing
import FourSided.AdjointTie
import FourSided.AddCrossing
import FourSided.CopyCrossing
import FourSided.JoinedCopy
import FourSided.JoinedCut
import FourSided.AtomTie
import FourSided.TieCut
import FourSided.TieShadow
import FourSided.BothWays

#print axioms FourSided.HalfSlot.balance
#print axioms FourSided.HalfSlot.quarter_unbalanced
#print axioms FourSided.empty_of_crossing
#print axioms FourSided.empty_of_unmarked_tie
#print axioms FourSided.empty_of_adding_crossing
#print axioms FourSided.copy_doubles
#print axioms FourSided.empty_of_copying_crossing
#print axioms FourSided.Joined.no_empty
#print axioms FourSided.Joined.empty_with_mix
#print axioms FourSided.Joined.cut_needed
#print axioms FourSided.AtomTie.cross
#print axioms FourSided.AtomTie.conservative
#print axioms FourSided.AtomTie.sharp
#print axioms FourSided.AtomTie.not_schematic
#print axioms FourSided.tie_cutElim
#print axioms FourSided.AtomTie.cross_pos
#print axioms FourSided.AtomTie.odot_fails
#print axioms FourSided.AtomTie.reverse_fails
#print axioms FourSided.BothWays.cutElim
#print axioms FourSided.BothWays.conservative
#print axioms FourSided.BothWays.sharp_fwd
#print axioms FourSided.BothWays.sharp_back
#print axioms FourSided.BothWays.fwd_one_way
#print axioms FourSided.BothWays.back_one_way
#print axioms FourSided.BothWays.mixed_fwd
#print axioms FourSided.BothWays.mixed_back
#print axioms FourSided.Adjoint.cut_admissible
#print axioms FourSided.Adjoint.link
