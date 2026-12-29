import Dogma.CompoundQuote
set_option autoImplicit false
namespace Dogma.Interest.Compound.Connection.Quote.Trial

def debt : Bond := ⟨8,9,0,.agreement,11,15,.doAct,.money 1,100⟩
def filed : Record := ⟨debt,.yes,.no,.yes,.yes⟩
def answer (d c : Evidence) (r:=true) (t:=Evidence.yes) (s:=Evidence.no) :=
  choices debt {filed with forDebtor:=d,forCreditor:=c,term:=t,savings:=s} r

theorem pair :
    answer .yes .yes false=[.exception] ∧ answer .yes .yes=[.exception] ∧
    answer .no .no=[.void] ∧ answer .yes .no=[.void] ∧ answer .no .yes=[.void] ∧
    answer .no .no false .yes .yes=[.exception] ∧
    answer .yes .yes true .no .yes=[.absent] ∧
    answer .yes .unknown=[.void,.exception] ∧ answer .unknown .no=[.void] ∧
    answer .unknown .unknown false .unknown=[.absent,.void,.exception] ∧
    answer .yes .conflict=[] := by
  repeat' first | apply And.intro | rfl

theorem records :
    choices {debt with deal:=10} filed true=[] ∧
    choices {debt with key:=7} filed true=[] ∧
    choices {debt with creditor:=12} filed true=[] ∧
    choices {debt with debtor:=13} filed true=[] ∧
    effect .contract linkedOnly=.void ∧ text linkedOnly=.exception ∧
    effect .status privateDeal=.exception ∧ text privateDeal=.void := by
  repeat' first | apply And.intro | rfl
end Dogma.Interest.Compound.Connection.Quote.Trial
