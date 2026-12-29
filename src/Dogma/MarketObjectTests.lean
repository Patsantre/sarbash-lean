import Dogma.MarketObjectRun



set_option autoImplicit false
namespace Dogma.Injury.Replace.MarketObject.Tests

def day (d : Nat) : Moment := ⟨d,0⟩
def author : Request := ⟨.explanation,.subsequent,.full,.rest,.group⟩
def literal := {author with reading := .quotation}
def initial : Bond := ⟨7,17,5,.agreement,2,1,.doAct,.right 81,1⟩
def terms (b : Bond) : Contract :=
  ⟨b,Venue.setAddress {Venue.misc with claim := b} 7,day 5,day 5,true,some (day 4),.yes,1,100⟩
def c := terms initial
def d : NewDeal :=
  ⟨1,3,18,7,17,.right 81,.right 82,day 6,day 7,.yes,.yes,1,1,130⟩
def q (k : Nat) : Spot := ⟨k,target c,.right 82,1,day 5,day 7,true,125⟩
def subjects (j : Key) : Pair := ⟨⟨17,7,.right 81⟩,1,2,day 5,1,.right j⟩
def sale : Finding := ⟨subjects 82,.agreement 18 1 3 (day 6),day 7,.yes⟩
def rate (k : Nat) : Finding := ⟨subjects 82,.market k (day 5),day 7,.yes⟩
def trip : Transit := ⟨subjects 82,12,7,.yes,.yes,day 7,some 0,some 4⟩
def home : File := ⟨c,day 7,day 7,.absent,[q 7],[rate 7],none⟩
def abroad : File := ⟨c,day 7,day 7,.absent,[q 12],[rate 12],some trip⟩
def order (w : NewDeal) : File := {home with access := .agreed w, findings := [sale,rate 7]}
def answers (f : File) (r : Request := author) := (evaluate r f).map Report.additional
def old (f : File) :=
  (run author f.original f.cut f.seen f.access f.quotes (f.route.bind Transit.read)).map
    Report.additional
def move (t : Transit) := answers {abroad with route := some t}



def oldSale (j : Nat) := old (order {d with product := .right j})
def oldHome (j : Nat) := old {home with quotes := [{q 7 with product := .right j}]}
def oldAway (j : Nat) :=
  old {abroad with
      quotes := [{q 12 with product := .right j}],
        route := some {trip with freight := some 8}}

theorem replay :
    oldSale 81 = [30] ∧ oldSale 82 = [] ∧
    oldHome 81 = [25] ∧ oldHome 82 = [] ∧
    oldAway 81 = [37] ∧ oldAway 82 = [] ∧
    answers (order d) = [30] ∧ answers home = [25] ∧
    move {trip with freight := some 8} = [37] := by
  repeat' first | apply And.intro | rfl

theorem main :
    evaluate author (order {d with each := 90}) = [⟨1,0,0,0,none⟩] ∧
    answers (order {d with each := 100}) = [0] ∧
    answers {order {d with each := 100} with original := {c with each := 90}} = [10] ∧
    evaluate author home = [⟨0,1,0,25,some ⟨7,125,0,7⟩⟩] ∧
    evaluate author abroad = [⟨0,1,0,29,some ⟨12,125,4,7⟩⟩] ∧
    move {trip with freight := none} = [] ∧ move {trip with other := none} = [] ∧
    move {trip with other := some 0} = [25] := by
  repeat' first | apply And.intro | rfl



def another := order {d with seller := 4}
def newSale (j : Nat) := order {d with product := .right j}
def newHome (j : Nat) := {home with quotes := [{q 7 with product := .right j}]}
def newAway (j : Nat) := {abroad with quotes := [{q 12 with product := .right j}]}
theorem changeOne :
    answers (newSale 83) = [] ∧ answers (newHome 83) = [] ∧ answers (newAway 83) = [] ∧
    answers {newSale 83 with findings := [{sale with objects := subjects 83}]} = [30] ∧
    answers {newHome 83 with findings := [{rate 7 with objects := subjects 83}]} = [25] ∧
    answers {newAway 83 with
      findings := [{rate 12 with objects := subjects 83}]} = [] ∧
    answers {newAway 83 with
      findings := [{rate 12 with objects := subjects 83}],
      route := some {trip with objects := subjects 83}} = [29] ∧
    answers another = [] ∧
    answers {another with findings := [{sale with occasion := .agreement 18 1 4 (day 6)}]} = [30] := by
  repeat' first | apply And.intro | rfl

def earlier (t : Moment) :=
  {order {d with agreed := t} with findings := [{sale with occasion := .agreement 18 1 3 t}]}
theorem timing :
    answers (order {d with agreed := day 5}) = [] ∧ answers (earlier (day 5)) = [30] ∧
    answers (earlier ⟨4,99⟩) = [] ∧
    answers (earlier ⟨4,99⟩) {author with time := .fromBreach} = [30] ∧
    answers {order d with findings := [{sale with known := day 8}]} = [] ∧
    answers {home with
      quotes := [{q 7 with atTime := ⟨5,1⟩}],
      findings := [{rate 7 with occasion := .market 7 ⟨5,1⟩}]} = [] ∧
    answers {home with quotes := [q 7,{q 7 with atTime := day 6, price := 160}]} = [25] := by
  repeat' first | apply And.intro | rfl

def changedOriginal : File :=
  let v := terms {initial with object := .right 80}
  {home with original := v, quotes := [{q 7 with against := target v}]}



theorem boundaries :
    answers changedOriginal = [] ∧
    answers {home with original := terms {initial with debtor := 4}} = [] ∧
    answers {home with original := terms {initial with creditor := 4}} = [] ∧
    answers {order d with original := terms {initial with debtor := 4}} = [] ∧
    answers {order d with findings := [rate 7]} = [] ∧
    answers {home with findings := [sale]} = [] ∧
    answers (newSale 81) = [] ∧ answers (newHome 81) = [] ∧ answers (newAway 81) = [] ∧
    answers {newSale 81 with findings := []} = [] ∧
    answers {newSale 81 with findings := [{sale with objects := subjects 81}]} = [30] ∧
    answers {home with findings := [{rate 7 with known := day 8}]} = [] ∧
    answers {home with findings := [rate 7,{rate 7 with result := .no}]} = [] ∧
    answers {home with findings := [{rate 7 with result := .unknown}]} = [] ∧
    answers {home with findings := [rate 12]} = [] ∧
    answers {home with quotes := [{q 7 with comparable := false}]} = [] ∧
    answers (order {d with comparable := .unknown}) = [] ∧
    answers (order {d with replaces := .unknown}) = [] ∧
    answers (order {d with before := .right 80}) = [] := by
  repeat' first | apply And.intro | rfl

def both := {abroad with quotes := [q 12,q 7], findings := [rate 7,rate 12]}
def below := {abroad with quotes := [{q 12 with price := 95}]}
def freight (x y : Nat) :=
  answers {below with route := some {trip with freight := some x,other := some y}}

theorem prices :
    answers {home with quotes := [{q 7 with price := 100}]} = [0] ∧
    answers {home with quotes := [{q 7 with price := 99}]} = [0] ∧
    freight 8 4 = [7] ∧ freight 8 0 = [3] ∧ freight 0 4 = [0] ∧
    answers both = [25] ∧
    answers {both with route := some {trip with freight := none}} = [25] ∧
    answers {both with quotes := [q 12,q 7,{q 7 with price := 126}]} = [] ∧
    answers {abroad with quotes := [q 12,{q 12 with price := 126}]} = [] ∧
    move {trip with absent := .unknown} = [] ∧ move {trip with absent := .no} = [] ∧
    move {trip with reasonable := .unknown} = [] ∧ move {trip with reasonable := .no} = [] ∧
    move {trip with destination := 8} = [] ∧ move {trip with known := day 8} = [] ∧
    move {trip with objects := {subjects 82 with stopped := day 6}} = [] := by
  repeat' first | apply And.intro | rfl

def isolatedOnly := {author with context := .isolated}
def noCause (f : File) := {f with original := {f.original with caused := .unknown}}
def withSignature (w : NewDeal) :=
  {order w with findings := [{sale with occasion := signing w},rate 7]}

theorem guards :
    answers {home with access := .uncertain} = [] ∧
    answers {abroad with access := .uncertain} = [] ∧
    evaluate {author with plan := .deals} home = [⟨0,0,1,0,none⟩] ∧
    answers (withSignature {d with seller := 2}) = [] ∧
    answers (withSignature {d with victim := 7}) = [] ∧
    answers (withSignature {d with contract := 17}) = [] ∧
    answers (withSignature {d with qty := 2}) = [] ∧
    answers (withSignature {d with source := 9}) = [] ∧
    answers (withSignature {d with currency := 2}) = [] ∧
    answers (order d) {author with plan := .spotOnly} = [] ∧
    answers (noCause (order d)) isolatedOnly = [] ∧
    answers (noCause home) = [] ∧ answers (noCause home) isolatedOnly = [25] ∧
    answers (noCause abroad) = [] ∧ answers (noCause abroad) isolatedOnly = [29] := by
  repeat' first | apply And.intro | rfl

def goods : Contract :=
  let b := {initial with object := .thing 81}
  {terms b with venue := {Venue.delivered with claim := b}}
def supply := {d with before := .thing 81, product := .thing 82}
def item (k : Nat) := {q k with against := target goods, product := .thing 82}
def stock : File := ⟨goods,day 7,day 7,.absent,[item 7],[],none⟩
def distant : File :=
  let a : Elsewhere := ⟨12,.yes,.yes,day 7,8,4,7,target goods,1,day 5⟩
  {stock with quotes := [{item 12 with price := 95}], route := some (fromTerms goods (.thing 82) a)}

theorem quotation :
    answers (order d) literal = [] ∧ answers (newSale 81) literal = [] ∧
    answers home literal = [] ∧ answers abroad literal = [] ∧
    answers {stock with access := .agreed supply} literal = [30] ∧
    answers stock literal = [25] ∧ answers distant literal = [7] ∧
    answers stock = [25] ∧ answers distant = [7] := by
  repeat' first | apply And.intro | rfl

end Dogma.Injury.Replace.MarketObject.Tests
