import Dogma.Defences
set_option autoImplicit false
namespace Dogma.Plural.Defence.Trials

def now : Moment := ⟨4,1⟩
def any (p : Point) : Reason := ⟨7,17,20,.shared,p⟩
def own (x : Person) (p : Point) : Reason := {any p with belongs:=.parties [x]}
def onlyOne := {house with group:= {house.group with payers:=⟨10,[]⟩}}
def showOne (p : Point) := owns onlyOne now 10 (own 10 p)
def dates (l i : Bool) (p : Person) := own p (.timeBar l i)

theorem timing :
    showOne (.early ⟨4,2⟩) = true ∧ showOne (.early now) = false ∧
    showOne (.conditional false) = true ∧ showOne (.conditional true) = false ∧
    showOne (.void true) = true ∧ showOne (.void false) = false ∧
    owns house now 10 (dates true false 10) = true ∧
    owns house now 11 (dates true true 11) = false ∧
    owns house now 11 (dates true false 10) = false ∧
    owns house now 10 {dates true false 10 with deal:=18} = false ∧
    owns house now 11 (own 10 (.clause true)) = false ∧
    owns house now 10 (own 10 (.clause true)) = true ∧
    belongs house now 11 (own 10 (.deceit 10 true)) .counterclaim = false ∧
    belongs house now 11 (any (.deceit 10 true)) .counterclaim = false := by decide

def someOf := {any (.clause true) with belongs:=.parties [10,12]}
theorem two :
    owns trio now 10 someOf = true ∧ owns trio now 11 someOf = false ∧
    owns trio now 12 someOf = true := by decide

def missing (d : Nat) (advance := false) (ban := false) : Exchange.Case :=
  let price := house.route d 20
  let supply := {price with key:=8,debtor:=20,creditor:=d,object:=.thing 7}
  let links : Exchange.Pair := if advance then ⟨price,supply,true⟩ else ⟨supply,price,true⟩
  ⟨links,⟨4,0⟩,[], {suspend:={agreed:=if ban then some 0 else none}}⟩

def supplies (p : Person) (t : Moment) (first excluded : Bool) :=
  owns house t p (any (.goods (missing p first excluded)))
def exception10 := own 10 (.goods (missing 10))
def covers : Security := ⟨10,11,20,7,17,true,false,true⟩
def defence (v : Version) (w : Option Security) := raisePoint v house now 11 w exception10

theorem outsider :
    raisePoint .withBan house now 30 none exception10 = false ∧
    raisePoint .withBan house now 30 (some {covers with guarantor:=30}) exception10 = true ∧
    raisePoint .withBan house now 30 (some {covers with guarantor:=30})
      (own 10 (.goods (missing 10 true))) = false := by decide

def sharedBook (xs : List (Item Delivery)) :=
  any (.goods {missing 10 with xs})
def positions (xs : List (Item Delivery)) :=
  (owns house now 10 (sharedBook xs), owns house now 11 (sharedBook xs))
def handed := Exchange.sent (missing 10).p.first 100 1 now
def paidOther := Exchange.sent (house.route 11 20) 1 2 now

def proposed (mode : Mode) (o : Object) :=
  let a := missing 10
  let proposal := {a with p:={a.p with first:={a.p.first with conduct:=mode,object:=o}}}
  owns house now 11 (any (.goods proposal))

theorem saleOnly :
    proposed .doAct (.thing 7) = true ∧ proposed .abstain (.thing 7) = false ∧
    proposed .doAct (.service 7) = false ∧ proposed .doAct (.money 7) = false := by decide

theorem sameGoods :
    positions [] = (true,true) ∧ positions [handed] = (false,false) ∧
    positions [paidOther] = (false,false) ∧
    positions [{handed with time:=⟨4,2⟩}] = (true,true) ∧
    positions [{handed with what:={handed.what with recipient:=30}}] = (true,true) ∧
    owns house now 11 (any (.goods (missing 30))) = false ∧
    owns house now 11 {sharedBook [] with deal:=18} = false ∧
    owns house now 11 exception10 = false := by decide

theorem conditions :
    supplies 10 now false false = true ∧ supplies 11 now false false = true ∧
    supplies 11 now true false = false ∧ supplies 11 now false true = false ∧
    supplies 11 ⟨4,0⟩ false false = false ∧
    owns house now 11 (any (.goods (missing 10))) = true ∧
    defence .withBan none = false ∧ defence .withBan (some covers) = true ∧
    defence .ownOnly (some covers) = false ∧
    defence .withBan (some {covers with holder:=21}) = false ∧
    defence .withBan (some {covers with debt:=8}) = false ∧
    defence .withBan (some {covers with transferable:=false}) = false ∧
    defence .withBan (some {covers with restriction:=true}) = true ∧
    defence .clauseAlone (some {covers with restriction:=true}) = false := by decide

def expires (p : Person) (l k : Bool) := k && owns house now p (dates l false 10)

def face (p : Person) (r : Nat) (l k common : Bool) :=
  Passive.demand Passive.Trials.flat r [p] 60 && !expires p l k &&
    !owns house now p (any (.void common))

def query (l k common : Bool) (paid : Nat) :=
  (Passive.report Passive.Trials.flat ⟨2,2⟩ (Passive.Trials.after paid)).map
    fun z => [(face 10 z.due l k common).toNat,(face 11 z.due l k common).toNat,z.due]

theorem both (r : Nat) (l k c : Bool) :
    (face 10 r l k c = true ↔ 60 ≤ r ∧ ¬(l = true ∧ k = true) ∧ c = false) ∧
    (face 11 r l k c = true ↔ 60 ≤ r ∧ c = false) := by
  have d (p : Person) (h : p ∈ house.group.payers.ids) :
      Passive.demand Passive.Trials.flat r [p] 60 = true ↔ 60 ≤ r := by
    rw [Passive.every Passive.Trials.flat r p 60 ((Passive.ready_iff Passive.Trials.flat).mp (by decide)) h]
    simp
  have a : expires 10 l k = (k && l) := by cases l <;> cases k <;> decide
  have b : expires 11 l k = false := by cases l <;> cases k <;> decide
  have w : owns house now 10 (any (.void c)) = c := by cases c <;> decide
  have z : owns house now 11 (any (.void c)) = c := by cases c <;> decide
  simp [face,d 10 (by decide),d 11 (by decide),a,b,w,z,and_assoc]
  cases l <;> cases k <;> simp

theorem statement :
    query true true false 40 = some [0,1,60] ∧ query true false false 40 = some [1,1,60] ∧
    query false false true 40 = some [0,0,60] ∧ query true false false 41 = some [0,0,59] := by decide

end Dogma.Plural.Defence.Trials
