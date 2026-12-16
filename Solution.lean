module

public import HatGuessingHourglass

@[expose] public section

/-!
# Proof of the advertised statement

Comparator checks that the theorem below has the same statement as in `Challenge.lean`, and that
the definitions it depends on are the same.
-/

namespace HatGuessingHourglass

/-- **The proper hat guessing number of the hourglass is 6.** -/
theorem properHatGuessingNumber_hourglass : properHatGuessingNumber hourglass = 6 :=
  IsGreatest.csSup_eq ⟨⟨strat, strat_winning⟩, winning_le_6⟩

end HatGuessingHourglass
