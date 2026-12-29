import Dogma.VendingStock
set_option autoImplicit false


namespace Dogma.Timing.Vending.Visit.Duty.Boundary.Stock.Example
def sale : Sale := ⟨14,31,32,55,8,7⟩
def shop (s : Evidence) : Terms :=
  ⟨sale,.machine 55,.machine 55,.machine 55,s,false,false,none⟩
def book (n : Nat) (xs : List (Item Release) := []) (complete := true) : File :=
  ⟨sale,⟨101,14,⟨10,2⟩,⟨sale,n,true⟩⟩,xs,complete⟩
def issue (m : Nat) : Item Release := ⟨102,14,⟨10+m,3⟩,⟨sale,101,true⟩⟩
def cut : Moment := ⟨40,4⟩
def d : Award := ⟨sale,.fewMinutesAfter 101 ⟨10,2⟩⟩
def late := some (d,some (Observation.mk false .late))

theorem readings (s : Evidence) :
    answer .purchase (shop s) (book 7) cut = late ∧
    answer .provenStock (shop s) (book 7) cut = (if s=.yes then late else none) ∧
    consult (shop s) (book 7) cut = (if s=.yes then late else none) ∧
    answer .purchase (shop s) (book 6) cut = none ∧
    answer .provenStock (shop s) (book 6) cut = none := by
  cases s <;> repeat' first | apply And.intro | rfl

theorem delivery :
    answer .purchase (shop .unknown) (book 7 [] false) cut = some (d,none) ∧
    answer .purchase (shop .unknown) (book 7 [issue 29]) cut =
      some (d,some ⟨true,.needsReading⟩) ∧
    answer .purchase (shop .unknown) (book 7 [issue 30]) cut = some (d,some ⟨true,.late⟩) ∧
    answer .purchase (shop .unknown) (book 7 [issue 31]) cut = late ∧
    answer .purchase {shop .unknown with booking:=true} (book 7) cut = none ∧
    answer .purchase {shop .unknown with collectAt:=.machine 56} (book 7) cut = none ∧
    answer .purchase {shop .unknown with expressMinutes:=some 3} (book 7) cut = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Timing.Vending.Visit.Duty.Boundary.Stock.Example
