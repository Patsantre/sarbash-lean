import Storyline
set_option autoImplicit false
namespace Life.Model.Examples



theorem D00 : status (sample 0) = some (.chronology (.notOpenBy 701 0)) := rfl

def start := Transfer.Phase.noAgreement
def signed := Transfer.Phase.acceptance ⟨false,true,false⟩
def declined := Transfer.Phase.acceptance ⟨false,true,true⟩

def alone := (start,(none : Option Transfer.Mode),some true,some false,100,0,Surety.Cover.noPolicy,
  Surety.Cover.noPolicy,some 0,some 0,(none : Option Bool))
def gone := (signed,some Transfer.Mode.released,some false,some true,100,0,
  Surety.Cover.originalLeft,Surety.Cover.consentOpen,some 0,some 0,(none : Option Bool))
def group (left used limit : Money) (cap : Option Money) (called : Option Bool)
    (next : Surety.Cover := .consentOpen) :=
  (declined,some Transfer.Mode.solidary,some true,some true,left,used,
   Surety.Cover.retained,next,some limit,cap,called)

theorem D01 : control 1 = some alone := rfl
theorem D02 : control 2 = some (start,none,some true,some false,100,0,
    .retained,.noTransfer,some 60,some 0,none) := rfl
theorem D03 : control 3 = some gone ∧
    see (sample 3) (fun a => a.transfer.activation?.map Transfer.Mark.id) = some (some 3) :=
  ⟨rfl,rfl⟩
theorem D04 : control 4 = some gone ∧
    see (sample 4) (fun a => (a.security.noticeDispatched,a.security.noticeDelivered)) =
      some (some true,some false) := ⟨rfl,rfl⟩
theorem D05 : control 5 = some gone ∧
    see (sample 5) (fun a => a.security.noticeDelivered) = some (some true) := ⟨rfl,rfl⟩
theorem D06 : control 6 = some gone ∧
    see (sample 6) (fun a => a.security.approval) = some .running := ⟨rfl,rfl⟩
theorem D07 : control 7 = some (group 100 0 60 (some 0) none) ∧
    result (sample 7 cautious) mode = some .retained := ⟨rfl,rfl⟩
theorem D08 : control 8 = some (group 100 0 60 (some 0) none) ∧
    see (sample 8) (fun a => (a.security.original.response.presented,
      a.security.original.response.received)) = some (some true,some false) := ⟨rfl,rfl⟩
theorem D09 : control 9 = some (group 100 0 60 none none) ∧
    see (sample 9) (fun a => a.security.original.response.received) = some (some true) := ⟨rfl,rfl⟩
theorem D10 : control 10 = some (group 100 0 60 (some 0) none) ∧
    see (sample 10) (fun a => a.security.original.response.expired) = some (some false) := ⟨rfl,rfl⟩
theorem D11 : control 11 = some (group 100 0 60 (some 0) none) ∧
    see (sample 11) (fun a => a.security.original.remedies.bar) = some .clear := ⟨rfl,rfl⟩
theorem D12 : control 12 = some (group 100 0 60 (some 60) none) ∧
    see (sample 12) (fun a => (a.security.original.response.noDispatchInTime,
      a.security.original.response.noReceiptInTime)) = some (some false,some true) ∧
    result (sample 12 dispatch) oldCap = some 0 := ⟨rfl,rfl,rfl⟩
theorem D13 : control 13 = some (group 100 0 60 (some 60) (some true)) ∧
    result (sample 13 dispatch) atCall = some false ∧
    result (sample 13 cautious) atCall = none := ⟨rfl,rfl,rfl⟩
theorem D14 : control 14 = some (group 100 0 60 (some 60) (some true)) ∧
    see (sample 14) (fun a => a.security.facts.answerReceived.map Event.id) = some (some 14) :=
  ⟨rfl,rfl⟩
theorem D15 : control 15 = some (group 100 0 60 (some 60) (some true)) ∧
    see (sample 15) (fun a => a.security.facts.callReceived.map Event.id) = some (some 15) :=
  ⟨rfl,rfl⟩
theorem D16 : control 16 = some (group 75 25 35 none (some true)) ∧
    see (sample 16) (fun a => (a.security.original.remedies.stale,a.book.suretyFor 20)) =
      some (true,25) := ⟨rfl,rfl⟩
theorem D17 : control 17 = some (group 45 25 35 none (some true)) ∧
    see (sample 17) (fun a => a.book.creditedBy .incoming) = some 30 := ⟨rfl,rfl⟩
theorem D18 : control 18 = some (group 45 25 35 none (some true) .noTimelyConsent) ∧
    result (sample 18 wide) oldCover = some false ∧
    see (sample 18) (fun a => a.security.comparable1865) = some true := ⟨rfl,rfl,rfl⟩
theorem D19 : control 19 = some (group 25 25 25 none (some true) .noTimelyConsent) := rfl
theorem D20 : control 20 = some (group 0 25 0 (some 0) (some true) .noTimelyConsent) ∧
    see (sample 20) (fun a => (a.book.creditedBy .original,a.book.creditedBy .incoming,
        a.spent,a.book.excess)) = some (20,55,25,0) := ⟨rfl,rfl⟩
theorem D21 : control 21 = some (group 0 25 0 (some 0) (some true) .noTimelyConsent) := rfl

end Life.Model.Examples
