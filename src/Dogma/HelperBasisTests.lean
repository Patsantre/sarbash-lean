import Dogma.HelperBasisReceipt


set_option autoImplicit false
namespace Dogma.Foreign.HelperBasis.Tests
open Actor PersonalOffer

def raw : File := {frame := (sale 9).frame, due := ⟨9,1⟩}
def late : File := {raw with due := ⟨8,9⟩}
def attach (f : File) (a : Story) : File :=
  {f with exhibit := some ⟨f.frame.principal,f.frame.proposal,a⟩}
def goods : Purchase := ⟨10,20,30,71,71,⟨2,0⟩,⟨9,0⟩,true,true,true,true⟩
def friend (p : Purchase) := attach raw (.fertilizer p)
def neighbourFile := friend goods
def home : Sublet := ⟨20,10,30,8,8,17,true,⟨9,0⟩,none⟩
def shelter (h : Sublet) := attach late (.housing h)
def resident := shelter home
def credit : File := {frame := (securedPayment 7).frame, due := ⟨4,9⟩}
def borrowing (l : Lease) := attach credit (.securedCredit 10 l)
def renter := borrowing lease

def reasons (f) (s := EndPoint.enforced) := grounds .examples (tender f s)
def view (f) := assess f .enforced
def mode (f) := decision .examples f .enforced


theorem witnesses :
    (tender neighbourFile .enforced).assistance = [localHelp] ∧
    view neighbourFile = .excludesInStrictSense .forBuyer ∧
    reasons neighbourFile = [.management] ∧ mode neighbourFile = .required ∧
    grounds .listed (tender neighbourFile .enforced) = [] ∧
    decision .listed neighbourFile .enforced = .unresolved ∧
    housing resident home = Tenants.flat ∧
    view resident = .excludesInStrictSense .keepHome ∧
    reasons resident = [.overdue] ∧ mode resident = .required ∧
    decision .listed resident .enforced = .required ∧
    tender renter .enforced = Tenants.withRisk Tenants.payment ∧
    view renter = .excludesInStrictSense .keepLease ∧
    reasons renter = [.overdue,.loss] ∧ mode renter = .required ∧
    decision .listed renter .enforced = .required := by
  repeat' first | apply And.intro | rfl

theorem purchase :
    view (friend {goods with knowsFirmIntention := false}) = .unaddressed ∧
    view (friend {goods with ownRisk := false}) = .unaddressed ∧
    view (friend {goods with arrived := 72}) = .unaddressed ∧
    view (friend {goods with arrival := ⟨9,2⟩}) = .unaddressed ∧
    view (friend {goods with buyer := 11}) = .unaddressed ∧
    view (friend {goods with seller := 21}) = .unaddressed ∧
    view (friend {goods with neighbour := 31}) = .unaddressed ∧
    mode (friend {goods with ownRisk := false}) = .unresolved ∧
    reasons {neighbourFile with due := late.due} = [.overdue,.management] ∧
    decision .listed {neighbourFile with due := late.due} .enforced = .required := by
  repeat' first | apply And.intro | rfl

def short := shelter {home with longAt := ⟨9,2⟩}
theorem tenancy :
    view short = .unaddressed ∧ mode short = .required ∧
    reasons short = [.overdue] ∧
    view (shelter {home with occupied := 9}) = .unaddressed ∧
    view (shelter {home with parent := 18}) = .unaddressed ∧
    view (shelter {home with occupant := 31}) = .unaddressed ∧
    view (shelter {home with ends := some ⟨9,1⟩}) = .unaddressed ∧
    view (shelter {home with ends := some ⟨9,2⟩}) = .excludesInStrictSense .keepHome ∧
    mode {resident with excuseDelay := true} = .unresolved ∧
    view {resident with excuseDelay := true} = .unaddressed := by
  repeat' first | apply And.intro | rfl



def dangerOnly := {renter with excuseDelay := true}
theorem security :
    reasons dangerOnly = [.loss] ∧ decision .listed dangerOnly .enforced = .required ∧
    decision .listed dangerOnly .rightArises = .unresolved ∧
    reasons renter .rightArises = [.overdue] ∧
    assess renter .rightArises = .unaddressed ∧
    decision .examples renter .rightArises = .required ∧
    view (borrowing {lease with consent := true}) = .unaddressed ∧
    mode (borrowing {lease with consent := true}) = .required ∧
    reasons (borrowing {lease with target := 11}) = [.overdue] ∧
    reasons (borrowing {lease with letAt := lease.charged}) = [.overdue] ∧
    reasons (borrowing {lease with lessee := 31}) = [.overdue] ∧
    reasons (borrowing {lease with foreclosure := ⟨7,1⟩}) = [.overdue] ∧
    reasons (attach credit (.securedCredit 11 lease)) = [.overdue] := by
  repeat' first | apply And.intro | rfl

def otherBond (f : File) :=
  {f with frame := {f.frame with principal := {f.frame.principal with source := 99}}}
def otherOffer (f : File) :=
  {f with frame := {f.frame with proposal := {f.frame.proposal with uid := 90}}}
def asked (a : Item Order) :=
  {neighbourFile with frame := {raw.frame with directions := [a]}}
def instructionNow := instruction true false

theorem identity :
    mode (otherBond neighbourFile) = .unresolved ∧ mode (otherOffer neighbourFile) = .unresolved ∧
    view (otherBond resident) = .unaddressed ∧ view (otherOffer resident) = .unaddressed ∧
    reasons (otherBond renter) = [.overdue] ∧ reasons (otherOffer renter) = [.overdue] ∧
    view (asked instructionNow) = .unaddressed ∧ reasons (asked instructionNow) = [.order] ∧
    mode (asked instructionNow) = .required ∧
    mode (asked {instructionNow with uid := 8}) = .outside ∧
    mode {neighbourFile with frame := {raw.frame with jobs := [staff]}} = .outside ∧
    mode {neighbourFile with frame := forDebtor (.money 1) 30 9 80} = .outside ∧
    mode {neighbourFile with otherDefect := true} = .outside ∧
    mode {neighbourFile with frame := forDebtor (.thing 1) 30 9 100} = .outside := by
  repeat' first | apply And.intro | rfl

def reply (a : Choice) : Item Response :=
  ⟨12,17,⟨9,2⟩,⟨20,30,raw.frame.principal,8,a⟩⟩
def log (a : Choice) : Journal := ⟨⟨9,4⟩,[reply a]⟩
def readAt (f : File) (j : Journal) := evaluate .examples f .enforced j
def personalFile (f : File) (p : Source) := {f with personal := [p]}

theorem sources (p : Source) :
    mode (personalFile neighbourFile p) = .mayDecline ∧
    mode (personalFile resident p) = .mayDecline ∧
    mode (personalFile renter p) = .mayDecline ∧
    mode (personalFile (asked instructionNow) p) = .mayDecline ∧
    mode (personalFile raw p) = .mayDecline ∧
    readAt (personalFile neighbourFile p) (log .accept) =
      some ⟨.excludesInStrictSense .forBuyer,.mayDecline,some .accept,some true⟩ ∧
    readAt (personalFile neighbourFile p) (log .decline) =
      some ⟨.excludesInStrictSense .forBuyer,.mayDecline,some .decline,some false⟩ := by
  repeat' first | apply And.intro | rfl

def yes := reply .accept
def silent : Report := ⟨.excludesInStrictSense .forBuyer,.required,none,none⟩
theorem responses :
    readAt raw (log .accept) = some ⟨.unaddressed,.unresolved,some .accept,some true⟩ ∧
    evaluate .listed neighbourFile .enforced (log .accept) =
      some ⟨.excludesInStrictSense .forBuyer,.unresolved,some .accept,some true⟩ ∧
    readAt neighbourFile (log .accept) =
      some ⟨.excludesInStrictSense .forBuyer,.required,some .accept,some true⟩ ∧
    readAt neighbourFile (log .decline) =
      some ⟨.excludesInStrictSense .forBuyer,.required,some .decline,some false⟩ ∧
    readAt neighbourFile ⟨⟨9,4⟩,[]⟩ = some silent ∧
    readAt neighbourFile ⟨⟨9,1⟩,[yes]⟩ = some silent ∧
    readAt neighbourFile ⟨⟨9,4⟩,[{yes with what := {yes.what with offer := 9}}]⟩ = some silent ∧
    readAt neighbourFile ⟨⟨9,4⟩,[{yes with what := {yes.what with byWhom := 21}}]⟩ = some silent ∧
    readAt neighbourFile ⟨⟨9,4⟩,[yes,{reply .decline with uid := 13,time := ⟨9,3⟩}]⟩ = none ∧
    readAt neighbourFile ⟨⟨9,4⟩,[{yes with uid := 8}]⟩ = none := by
  repeat' first | apply And.intro | rfl




theorem not_from_grounds :
    ¬∃ rule : List Reason → Assessment, ∀ f, Within f → rule (reasons f) = view f := by
  rintro ⟨rule,h⟩
  have a : rule [.overdue] = .excludesInStrictSense .keepHome :=
    h resident ((valid_iff ..).mp rfl)
  have b : rule [.overdue] = .unaddressed := h short ((valid_iff ..).mp rfl)
  cases a.symm.trans b

theorem not_from_duty :
    ¬∃ rule : Modality → Option Bool, ∀ j z,
      readAt neighbourFile j = some z → rule z.mode = z.received := by
  rintro ⟨rule,h⟩
  have a : rule .required = some true :=
    h (log .accept) ⟨.excludesInStrictSense .forBuyer,.required,some .accept,some true⟩ rfl
  have b : rule .required = some false :=
    h (log .decline) ⟨.excludesInStrictSense .forBuyer,.required,some .decline,some false⟩ rfl
  cases a.symm.trans b






theorem garden_unknown (got : Bool) :
    (tender neighbourFile .enforced).frame = (garden false false).frame ∧
    taken (tender neighbourFile .enforced) got = taken (garden false false) got ∧
    Evidence.conclude (readings .listed .unknown .unknown got) Variant.mustTake = .unknown ∧
    Evidence.conclude (readings .examples .unknown .unknown got) Variant.mustTake = .yes ∧
    (∀ v z, z ∈ readings v .unknown .unknown got →
      z.fact = got ∧ (z.mustTake = true ↔ v = .examples ∨ z.arrears = true ∨ z.loss = true)) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro v z h
  obtain ⟨d,a,_,_,⟨m,n⟩,k,c⟩ := (readings_iff ..).mp h
  exact ⟨c,by rw [m,n]; exact k⟩

end Dogma.Foreign.HelperBasis.Tests
