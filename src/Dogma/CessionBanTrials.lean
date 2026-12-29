import Dogma.CessionAdvance
set_option autoImplicit false
namespace Dogma.Cession.Ban.Trials
open Cession.Trials

def cash := claim 100
def goods := {cash with b:={cash.b with object:=.thing 75}}
def court (won := true) : Litigation := ⟨2,m,⟨6,1⟩,if won then some ⟨7,2⟩ else none⟩
def ban (i : Knowledge) (case_ : Option Litigation := none) : Situation :=
  {ban:=true,release:=false,prepaidShort:=0,knowledge:=i,action:=case_}
def today : Moment := ⟨8,0⟩
def award (r : Right) (i : Knowledge) (case_ : Option Litigation) (v := Reading.systematic) :=
  assess v .listed r m today (ban i case_)
def suit := some (court true)

theorem atEvent :
    (assess .systematic .listed cash m ⟨5,0⟩ (ban ⟨false,false⟩)).broken=false ∧
    (assess .systematic .listed cash m ⟨5,0⟩ (ban ⟨false,false⟩)).liabilityPreserved=false ∧
    (assess .systematic .listed cash m ⟨5,1⟩ (ban ⟨false,false⟩)).liabilityPreserved=true ∧
    (assess .systematic .listed cash {m with deal:=18} ⟨5,1⟩ (ban ⟨false,false⟩)).broken=false ∧
    (assess .systematic .listed (claim 0) m ⟨5,1⟩ (ban ⟨false,false⟩)).broken=false := by decide

def moved := {m with deal:=18}
def changed := {goods with b:={goods.b with deal:=18}}
def stage (doc : Litigation) :=
  assess .systematic .listed changed moved today (ban ⟨false,true⟩ (some doc))
theorem identity :
    (stage (court true)).inSuit=false ∧ (stage (court true)).defeated=false ∧
    (stage {court true with contested:=moved}).defeated=true ∧
    (stage {court true with contested:={moved with next:=7}}).defeated=false ∧
    (stage {court true with contested:={moved with date:=⟨5,2⟩}}).defeated=false := by decide

theorem contestable :
    award goods ⟨false,false⟩ suit = ⟨true,false,true,false,none,false⟩ ∧
    award goods ⟨false,true⟩ suit = ⟨true,true,true,true,none,false⟩ ∧
    (award goods ⟨false,true⟩ suit .actualOnly).defeated = false ∧
    (award goods ⟨true,false⟩ none).defeated = false ∧
    (award goods ⟨true,false⟩ (some (court false))).inSuit = true ∧
    (award goods ⟨true,false⟩ (some (court false))).defeated = false ∧
    (award goods ⟨true,false⟩ (some {court true with contested:={m with id:=12}})).defeated = false ∧
    (award goods ⟨true,false⟩ (some {court true with claimant:=3})).defeated = false ∧
    (award goods ⟨true,false⟩ (some {court true with upheld:=some ⟨9,1⟩})).defeated = false ∧
    award cash ⟨true,false⟩ suit = ⟨true,false,true,false,some false,true⟩ ∧
    (award cash ⟨true,false⟩ suit .isolated).defeated = true ∧
    (award cash ⟨false,false⟩ none).liabilityPreserved = true := by decide

def sale (execution bankruptcy : Bool) :=
  {ban ⟨true,true⟩ suit with sale:=⟨execution,bankruptcy⟩}
def judicial (u : Sales) (s : Situation) (other := true) :=
  outcome .systematic u goods (event (.auction s.sale m true 100)) today s other

theorem execution :
    judicial .listed (sale true false) = some (splitAt goods m 100) ∧
    judicial .listed (sale false true) = some (splitAt goods m 100) ∧
    judicial .cumulative (sale true false) = none ∧
    judicial .listed (sale true false) false = none ∧
    (assess .systematic .listed goods m today (sale false false)).ground = true ∧
    (0 ≤ 100-min 100 60 ∧ 40 ≤ 100-min 100 60 ∧ ¬41 ≤ 100-min 100 60) := by decide

def moneyRow (day pos id amount giver : Nat) : Item Delivery :=
  ⟨id,17,⟨day,pos⟩,⟨11,giver,2,.money 1,amount⟩⟩
def advance (old buyer : Nat) :=
  [moneyRow 2 1 1 old 3,moneyRow 3 1 2 buyer 6]
def late (day pos : Nat) := moneyRow day pos 3 5 6
def amount (day pos : Nat) (s : List Approval := []) :=
  shortfall m s 1 20 (advance 10 5 ++ [late day pos])

theorem lastFive :
    amount 4 1 = some 0 ∧ amount 5 0 = some 0 ∧ amount 5 1 = some 5 ∧
    amount 5 2 = some 5 ∧ amount 6 1 = some 5 ∧
    amount 6 1 [⟨m,2,cut,false⟩] = some 5 ∧
    amount 6 1 [⟨m,2,m.date,false⟩] = some 5 ∧ amount 6 1 [⟨m,2,m.date,true⟩] = some 0 ∧
    shortfall m [] 1 20 (advance 10 5 ++ [moneyRow 4 1 2 5 6]) = none ∧
    shortfall m [] 1 20 (advance 10 5 ++ [moneyRow 4 1 3 5 4]) = some 5 ∧
    shortfall m [] 1 20 (advance 10 5 ++ [{late 4 1 with what:=⟨11,6,2,.money 2,5⟩}]) = some 5 ∧
    shortfall m [] 1 20 (advance 10 5 ++ [{late 4 1 with what:=⟨11,6,9,.money 1,5⟩}]) = some 5 := by decide

def oneVote (day : Nat) :=
  if day = 0 then [] else [Approval.mk m 2 ⟨day,1⟩ false]

def simple (restriction day law paid : Nat) :=
  let r := claim (100-paid)
  let v := {ban ⟨false,false⟩ with ban:=restriction==1,release:=yes m 2 m.date (oneVote day)}
  let h := assess .systematic .listed r m today v
  let ok := law = 0
  let holder := (outcome .systematic .listed r (event (deal true true)) today v (decide ok)).map
    (fun z => z.acquired.b.creditor)
  [holder.getD m.old,r.b.units,h.broken.toNat,(!h.broken && decide ok).toNat]

def byTime (cashFlag knows old buyer day : Nat) :=
  let xs := advance old buyer ++ if day = 0 then [] else [late day 1]
  (shortfall m [] 1 20 xs).map fun q =>
    let risk := contest .systematic (cashFlag==1) (decide (0<q)) ⟨knows==1,false⟩
    [q,(0<q : Bool).toNat,if risk then 3 else 1,6]

theorem bound :
    simple 1 6 0 30 = [6,70,1,0] ∧ simple 1 5 0 30 = [6,70,0,1] ∧
    simple 0 0 1 30 = [3,70,0,0] ∧
    byTime 0 1 10 5 4 = some [0,0,1,6] ∧ byTime 0 1 10 5 5 = some [5,1,3,6] ∧
    byTime 1 1 10 5 5 = some [5,1,1,6] := by decide

end Dogma.Cession.Ban.Trials
