import Dogma.InterestPublication
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Overdue.PublicationFile.Tests
open Overdue.Trials (debt list home first second third terms)
def location : Residence := ⟨home,1,3,⟨2,2⟩,.yes⟩
def file : Papers := ⟨location,⟨home,list,none⟩⟩
def view (f : Papers) (d := 2) := rate debt ⟨3,1⟩ f d
def sheet (x : Publication) := view {file with rates:={file.rates with table:=[x]}}
def council : Forum := ⟨5,.company 7⟩
def other : Forum := ⟨5,.individual 4⟩
def move (f : Forum) := {file with rates:={file.rates with forum:=f}}
def certificate (f : Forum) := {move f with place:={location with holder:=f}}
theorem place :
    view file=some 750 ∧ view (move other)=none ∧ view (certificate other)=some 500 ∧
    view (move council)=none ∧ view (certificate council)=some 750 ∧
    view (certificate ⟨4,.individual 7⟩)=none ∧
    view {file with place:={location with last:=1}}=none ∧
    view {file with place:={location with first:=3}}=none ∧
    view {file with place:={location with accepted:=.unknown}}=none ∧
    view {file with place:={location with known:=⟨3,2⟩}}=none ∧
    sheet {second with issuer:=false}=none ∧ sheet {second with market:=8}=none ∧
    sheet {second with currency:=8}=none ∧ sheet {second with product:=.key}=none ∧
    sheet {second with product:=.businessDeposit}=none ∧
    sheet {second with known:=4}=none ∧ sheet first=none ∧ sheet third=none := by decide

def change (q : Special) (xs := list) :=
  {file with rates:={file.rates with special:=some q,table:=xs}}
def same := {terms with rate:=750}
def actual (f : Papers) := (route debt 3 2 f.rates.special,view f)
theorem coincident :
    actual file=(.normal,some 750) ∧ actual (change same)=(.exceptional same,some 750) ∧
    view (change terms [])=some 1200 ∧
    view (change {terms with source:=.law} [])=some 1200 ∧
    view (change {terms with source:=.act} [])=none ∧
    view (change {terms with source:=.act})=some 750 ∧
    view (change {terms with justified:=.no})=some 750 ∧
    view (change {terms with justified:=.unknown})=none ∧
    view (change {terms with justified:=.conflict})=none ∧
    view (change {terms with known:=4})=none ∧
    view (change {terms with debt:={debt with units:=9999}})=some 750 ∧
    view {file with rates:={file.rates with table:={second with rate:=700}::list}}=none ∧
    view {file with rates:={file.rates with table:=second::list}}=some 750 := by decide
end Dogma.Overdue.PublicationFile.Tests
