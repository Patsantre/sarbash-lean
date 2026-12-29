import Dogma.VenueHistoryTrace



set_option autoImplicit false
namespace Dogma.Venue.History.Tests

open Certainty

def rule : Reading := ⟨.quote, .all, false⟩
def nextBank := Bank.via [Bank.b]
def b := knownBank.claim
def t := knownBank.born
def findSite := resolve rule b t

theorem addresses :
    findSite [knownBank] = some 33 ∧ findSite [nextBank] = some 34 ∧
    findSite [oneSite,knownBank] = some 33 ∧ findSite [twoSites] = none ∧
    covered rule b t [twoSites] = true ∧
    covered rule b t [knownBank,nextBank] = true ∧ findSite [knownBank,nextBank] = none ∧
    covered rule b t [knownBank,noBank] = false ∧
    findSite [knownBank,noBank] = none ∧ findSite [noBank,knownBank] = none ∧
    findSite [] = none ∧ findSite [noBank] = none ∧
    findSite [{knownBank with born := ⟨2,2⟩}] = none ∧
    findSite [{knownBank with claim := {b with key := 8}}] = none := by decide

theorem fallbackLimits :
    resolve rule (carrier none).claim t [carrier none] = none ∧
    resolve rule (shortAt 1).claim t [shortAt 1] = some 31 ∧
    resolve rule (shortAt 2).claim t [shortAt 2] = some 11 ∧
    correct .quote .all false (land 31 32) (act 31) = true ∧
    correct .quote .all false (land 31 32) (act 32) = false := by decide



def draft (office : Service) := setAddress knownBank office.site

theorem assent :
    findSite (termCases (draft Bank.b) .no) = some 33 ∧
    findSite (termCases (draft Bank.b) .yes) = some 34 ∧
    findSite (termCases (draft Bank.b) .unknown) = none ∧
    findSite (termCases (draft Bank.a) .unknown) = some 33 ∧
    findSite (termCases (draft Bank.a) .conflict) = none := by decide

def clear : Option View := some ⟨t,[knownBank]⟩
def unclear : Option View := some ⟨t,[knownBank,nextBank]⟩
def delayed : Option View := some ⟨⟨2,2⟩,[knownBank]⟩
def opening : Frame := ⟨[knownBank], clear, some ⟨⟨2,0⟩,[knownBank,oneSite]⟩⟩
def entry (id : Key) (date : Moment) (f : Frame) : Entry := ⟨id,b.deal,date,f⟩
def start (f : Frame) := entry 1 t f
def middle (xs : List Case) := entry 2 ⟨8,0⟩ { facts := xs }
def finish (xs : List Case) := entry 3 ⟨8,1⟩ { facts := xs }
def run (f : Frame) (later : List Entry) : Span := ⟨b, start f, later, ⟨8,1⟩⟩

def stay := run opening [finish [knownBank]]
def move := run opening [finish [nextBank]]
def returnTrip := run opening [middle [nextBank], finish [knownBank]]
def gap := run opening [middle [noBank], finish [knownBank]]
def delayedStart := {opening with debtor := delayed}
def late := run delayedStart [entry 2 ⟨2,2⟩ delayedStart, finish [knownBank]]

theorem twoParties :
    assess rule b t t opening.facts opening.debtor = .knows 33 ∧
    assess rule b t t opening.facts opening.creditor = .knows 33 ∧
    atBirth stay rule = some 33 ∧ atBirth move rule = some 33 ∧
    both rule b t t {opening with debtor := unclear} = none ∧
    both rule b t t {opening with creditor := unclear} = none ∧
    assess rule b t t opening.facts unclear = .unsettled ∧
    assess rule b t t opening.facts none = .missing ∧
    assess rule b t t opening.facts (some ⟨t,[]⟩) = .incompatible ∧
    assess rule b t t opening.facts (some ⟨t,[nextBank]⟩) = .incompatible ∧
    assess rule b t t opening.facts (some ⟨t,[knownBank,noBank]⟩) = .unsettled ∧
    assess rule b t t opening.facts (some ⟨t,termCases (draft Bank.b) .unknown⟩) =
      .unsettled := by decide

theorem timing :
    assess rule b t t opening.facts delayed = .missing ∧
    atBirth late rule = none ∧ address late rule late.first = some 33 ∧
    both rule b t ⟨2,2⟩ delayedStart = some 33 ∧ examine late rule = .preserved 33 ∧
    examine (run {opening with debtor := none, creditor := none} [finish [nextBank]]) rule =
      .changed 33 := by decide

theorem histories :
    examine stay rule = .preserved 33 ∧
    examine (run opening [finish [oneSite]]) rule = .preserved 33 ∧
    examine move rule = .changed 33 ∧ address move rule (finish [nextBank]) = some 34 ∧
    examine returnTrip rule = .changed 33 ∧ examine gap rule = .unresolved ∧
    examine (run opening [middle [noBank], finish [nextBank]]) rule = .changed 33 ∧
    examine (run opening [finish [twoSites]]) rule = .unresolved ∧
    examine (run {facts := [noBank]} [finish [noBank]]) rule = .unresolved ∧
    examine (run {facts := [noBank]} [finish [nextBank]]) rule = .unresolved ∧
    examine (run opening [finish (termCases (draft Bank.b) .unknown)]) rule = .unresolved ∧
    examine {stay with later := [], performed := t} rule = .preserved 33 := by decide



theorem observations :
    observe late rule t = some ⟨true,some 33,.missing,.knows 33,none⟩ ∧
    observe late rule ⟨2,2⟩ = some ⟨true,some 33,.knows 33,.knows 33,some 33⟩ ∧
    observe returnTrip rule t = some ⟨true,some 33,.knows 33,.knows 33,some 33⟩ ∧
    observe returnTrip rule ⟨8,0⟩ = some ⟨true,some 34,.missing,.missing,none⟩ ∧
    observe returnTrip rule ⟨8,1⟩ = some ⟨true,some 33,.missing,.missing,none⟩ ∧
    observe gap rule ⟨8,0⟩ = some ⟨false,none,.missing,.missing,none⟩ ∧
    observe stay rule ⟨8,0⟩ = none ∧ observe move rule ⟨8,2⟩ = none ∧
    observe (run opening []) rule t = none := by decide

theorem reject :
    examine (run opening []) rule = .invalid ∧
    examine (run opening [finish []]) rule = .invalid ∧
    examine (run opening [finish [{knownBank with born := ⟨2,2⟩}]]) rule = .invalid ∧
    examine (run opening [finish [{knownBank with claim := {b with key := 9}}]]) rule = .invalid ∧
    examine (run opening [finish [{knownBank with creditorHomeAtBirth := .company 42}]]) rule =
      .invalid ∧
    examine (run opening [entry 2 ⟨8,1⟩ opening, finish [knownBank]]) rule = .invalid ∧
    examine (run opening [finish [knownBank], middle [nextBank]]) rule = .invalid ∧
    examine (run opening [finish [knownBank], entry 4 ⟨8,2⟩ opening]) rule = .invalid ∧
    examine (run opening [entry 1 ⟨8,1⟩ opening]) rule = .invalid ∧
    examine (run opening [{finish [knownBank] with deal := 19}]) rule = .invalid := by decide


def choices := [{Bank.b with chosenBy := b.debtor}, {Bank.b with chosenBy := b.creditor}]
def unknownChoice := run opening [finish (choices.map fun service => Bank.via [service])]

theorem actorUnknown :
    Evidence.conclude choices (fun service => service.chosenBy == b.creditor) = .unknown ∧
    examine unknownChoice rule = .changed 33 ∧
    address unknownChoice rule (finish (choices.map fun service => Bank.via [service])) =
      some 34 := by decide


theorem counterexamples :
    (∃ s, Valid s ∧ AtSite s rule s.first 33 ∧ atBirth s rule = none) ∧
    (∃ s, Valid s ∧ atBirth s rule = some 33 ∧ Break s rule 33) ∧
    (∃ s, Valid s ∧ AtSite s rule s.first 33 ∧
      (∃ e ∈ s.later, e.time = s.performed ∧ AtSite s rule e 33) ∧ ¬ SameAfter s rule 33) := by
  obtain ⟨ok,initial,br⟩ := (History.changed_iff returnTrip rule 33).mp (by decide)
  exact ⟨⟨late, (valid_iff ..).mp (by decide), (address_iff ..).mp (by decide), by decide⟩,
    ⟨returnTrip,ok,by decide,br⟩,
    ⟨returnTrip,ok,initial,⟨finish [knownBank],by decide,rfl,(address_iff ..).mp (by decide)⟩,
      fun h => exclusive _ _ _ h br⟩⟩


theorem samples :
    majority rule [] = none ∧ majority rule [stay] = some true ∧
    majority rule [move] = some false ∧ majority rule [stay,move] = some false ∧
    majority rule [stay,late,move] = some true ∧
    majority rule [stay,move,returnTrip] = some false ∧
    majority rule [stay,gap] = none ∧ majority rule [stay,run opening []] = none := by decide

end Dogma.Venue.History.Tests
