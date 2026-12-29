import Dogma.TwoGiftsTests
import Dogma.WrittenIntent
set_option autoImplicit false
namespace Dogma.Bilateral.Intent.Written.Trials
open Tests (unrelated article cash)

def old := Tests.purchase
def first := Sale.Signed.file
def second := {first with terms:={Sale.terms with concluded:=⟨1,2⟩},signatures:=Sale.Signed.current}
def list := [saleText first,saleText second]
def testimony (d : Sale.DealFile) : Pair (Signed Sale.Signed.Draft) :=
  ⟨⟨saleText d,⟨10,article,.inReturn cash⟩⟩,⟨saleText d,⟨20,cash,.inReturn article⟩⟩⟩
def before := {Sale.pay with time:=⟨1,3⟩}
def advance := {old with second:=before}
def tape := {first with events:=[before,Sale.give]}

theorem amend :
    sale old list first=true ∧ sale old list second=true ∧
    purchase old list first (testimony first)=true ∧
    purchase old list second (testimony first)=false ∧
    purchase old list first (testimony second)=false ∧
    purchase old list second (testimony second)=true ∧
    purchase old list second ⟨(testimony second).first,(testimony first).second⟩=false ∧
    purchase old list first ⟨(testimony first).first,(testimony second).second⟩=false ∧
    purchase old list first {testimony first with
      first:={ (testimony first).first with will:=⟨10,article,.give⟩ }}=false ∧
    purchase old (list++[saleText first]) first (testimony first)=false := by
  repeat' first | apply And.intro | rfl

theorem advancePaid :
    sale advance list tape=false ∧ (Sale.Signed.read list tape).isSome=true ∧
    dealing advance=true ∧ purchase advance list tape (testimony first)=true ∧
    purchase advance list {tape with events:=[Sale.give,before]} (testimony first)=false ∧
    purchase advance list {tape with atTime:=⟨1,3⟩} (testimony first)=false ∧
    purchase advance list {tape with events:=[before,before]} (testimony first)=false := by
  repeat' first | apply And.intro | rfl

def x : Gift := ⟨4,⟨1,1⟩,article⟩
def y : Gift := ⟨9,⟨1,2⟩,Tests.gift⟩
def accept (g : Gift) : Pair (Signed Gift) :=
  ⟨⟨g,⟨g.debt.debtor,g.debt,.give⟩⟩,⟨g,⟨g.debt.creditor,g.debt,.accept⟩⟩⟩
def ok (z : Gift) := gifts unrelated [x,z] (accept x) (accept z)
theorem bothGifts :
    movements old=movements unrelated ∧ ok y=true ∧
    ok {y with draft:=4}=false ∧ ok {y with atTime:=⟨2,3⟩}=false ∧
    gifts unrelated [x,y] (accept x) ⟨(accept y).first,(accept {y with draft:=5}).second⟩=false ∧
    gifts unrelated [x,y] (accept x) ⟨(accept y).first,(accept {y with atTime:=⟨1,1⟩}).second⟩=false ∧
    gifts unrelated [x,y] (accept x) ⟨(accept y).first,⟨y,⟨10,Tests.gift,.refuse⟩⟩⟩=false := by
  repeat' first | apply And.intro | rfl

end Dogma.Bilateral.Intent.Written.Trials
