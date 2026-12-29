import Dogma.ConditionalClusterTerms
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Conditions.Relation.Cluster
namespace Tests

def ten : Bond := ⟨51,71,6,.agreement,31,42,.doAct,.money 1,10⟩
def big := {ten with key:=52,units:=25}
def job := {ten with key:=53,units:=7,object:=.work 4}
def foreign := {big with deal:=72}
def doc : Document := ⟨ten,big,[big,foreign,ten],16⟩
def two := pairLayout doc
def three := {two with opening:=job::two.opening}
def term (c : Change) : Term := ⟨71,⟨1,0⟩,.invoice 42 31 52,c,true,true⟩
def only := term .endRight
def entire := term .endDeal
def first : Item Incident := ⟨102,71,⟨2,3⟩,.invoice 42 31 51⟩
def cause : Item Incident := ⟨103,71,⟨2,6⟩,.invoice 42 31 52⟩
def cut : Moment := ⟨3,0⟩
def bills : Watch := ⟨[first,cause],cut,cut,.yes,true⟩
def nowAt (p : Nat) := {bills with now:=⟨2,p⟩}
def entry (x : Layout) (a : Term) (w := bills) :=
  (confirm .commentary x a w (signed x a w)).map fun r => r.book x a.deal
def amount (b : Bond) : Outstanding.Request := ⟨b.deal,b.key,b.answer⟩
def request (p : Nat) : Item (Key × Demand) := ⟨111,71,⟨2,p⟩,(51,ten.answer)⟩

theorem crossInvoice :
    Relation.run .commentary doc only bills=none ∧
    entry two only (nowAt 3)=some [ten,big,foreign] ∧
    entry two only (nowAt 6)=some [big,foreign] ∧
    entry two entire (nowAt 6)=some [foreign] ∧
    holds .commentary two only bills (amount ten)=some false ∧
    holds .commentary two only bills (amount big)=some true ∧
    holds .commentary two entire bills (amount big)=some false ∧
    entry three only=some [job,big,foreign] ∧ entry three entire=some [foreign] ∧
    holds .commentary three only bills (amount job)=some true := by decide

theorem causeMatters :
    entry three only {bills with entries:=[{cause with deal:=72}]}=some [ten,job,big,foreign] ∧
    entry three only {bills with entries:=[{cause with what:=.invoice 42 32 52}]}=
      some [ten,job,big,foreign] ∧
    entry three only {bills with entries:=[first]}=some [ten,job,big,foreign] ∧
    entry three {only with content:=.invoice 42 31 54}=none ∧
    entry three {only with content:=.invoice 42 32 52}=none ∧
    entry {three with opening:=big::three.opening} only=none ∧
    entry {three with opening:={job with source:=8}::two.opening} only=none ∧
    entry three {only with permitted:=false}=none ∧
    entry three {only with agreed:=false}=none ∧
    entry three only {bills with full:=.unknown}=none := by decide

def absent := {bills with entries:=[first],onAct:=false}
def draft := {three with opening:=[job,foreign,big]}
theorem silence :
    entry three only {absent with now:=⟨2,9⟩}=some [ten,job,big,foreign] ∧
    entry three only absent=some [job,big,foreign] ∧
    entry three only {absent with full:=.unknown}=none ∧
    entry three only {bills with onAct:=false}=some [ten,job,big,foreign] ∧
    entry draft (term .create)=some [ten,job,big,foreign] ∧
    entry draft (term .create) (nowAt 5)=some [job,big,foreign] ∧
    run .quotation draft (term .create) bills=none ∧
    run .quotation three entire bills=none ∧
    entry three (term .alter)=some [{ten with units:=16},job,big,foreign] := by decide

theorem grant :
    holds .commentary three (term .use) (nowAt 5) (amount ten)=some true ∧
    exercise .commentary three (term .use) bills (request 5)=false ∧
    exercise .commentary three (term .use) bills (request 6)=true ∧
    exercise .commentary three only bills (request 6)=false ∧
    exercise .commentary three (term .use) bills
      {request 6 with what:=(52,big.answer)}=false := by decide

theorem consent :
    confirm .commentary three entire bills (signed three only bills)=none ∧
    confirm .commentary three only absent (signed three only bills)=none ∧
    confirm .commentary three only bills {signed three only bills with complete:=.unknown}=none ∧
    confirm .commentary three only bills ⟨.yes,[(31,document three only bills)]⟩=none ∧
    confirm .commentary three only (nowAt 3) (signed three only bills)=
      some ⟨none,some ten,[job,big],none⟩ ∧
    confirm .commentary {three with opening:=[job,big,ten]} only bills (signed three only bills)=
      some ⟨some (.act cause),none,[job,big],none⟩ := by decide

end Tests
end Dogma.Conditions.Relation.Cluster
