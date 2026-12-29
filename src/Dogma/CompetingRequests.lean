import Dogma.MatterCases
set_option autoImplicit false
namespace Dogma.Deposit.Directions.Matter.Competition
open Dogma.Deposit.Trials

theorem held (f d xs t r y k kind a o n q)
    (h : request f d xs t r y k kind = some (a,o,n,q)) :
    check f d xs t = some .held ∧ payments (part xs t) = [] ∧
    a = Payee.who f k ∧ o = f.debt.object ∧ n = f.debt.units := by
  have right := ((request_iff ..).mp h).2
  obtain ⟨acc,_,_,_,_,who,obj,units,_⟩ := (prospect_iff ..).mp right
  exact ⟨(check_iff ..).mpr acc,acc.2.2,who.symm,obj.symm,units.symm⟩

theorem compete (f d xs t r y s land b c o p n m q v)
    (condition : release f = .title land)
    (buyer : request f d xs t r y .buyer (.sale s) = some (b,o,n,q))
    (seller : request f d xs t r y .seller (.sale s) = some (c,p,m,v)) :
    b=f.debt.debtor ∧ c=f.debt.creditor ∧ o=p ∧ n=m ∧
    payments (part xs t)=[] ∧ left f xs t s=false ∧
    ∃ e ∈ part xs t, e.what.move=.title land := by
  obtain ⟨_,empty,hb,bo,bn⟩ := held _ _ _ _ _ _ _ _ _ _ _ _ buyer
  obtain ⟨_,_,hc,co,cn⟩ := held _ _ _ _ _ _ _ _ _ _ _ _ seller
  obtain ⟨law,cash⟩ := (request_iff ..).mp seller
  have legal : left f xs t s=false := law.2.2.2.resolve_left (by decide)
  have ok := ((prospect_iff ..).mp cash).2.1.resolve_left (by decide)
  exact ⟨hb,hc,bo.trans co.symm,bn.trans cn.symm,empty,legal,
    (after_title _ _ _ condition).mp ok⟩

def common (parcel : Key) := [sent realty,Trials.title parcel,demandAt realty,here realty]
def get (k : Payee) (parcel := 80) (cut : Moment := ⟨8,2⟩) :=
  request realty (tender realty) (common parcel) cut .author ⟨1,5,0,0⟩ k
    (.sale (contract false none))
def saw (xs : Tape) := saleCheck realty (tender realty) xs (endDay 8) (contract false none)

theorem cashRace :
    get .seller 80 ⟨7,4⟩=none ∧ get .seller 81=none ∧
    get .seller=some (20,.money 1,100,some 5) ∧
    get .buyer=some (10,.money 1,100,some 5) ∧
    saw (common 80)=some .held ∧
    saw (common 80 ++ [disburse realty .seller])=some (.out .seller) ∧
    saw (common 80 ++ [disburse realty .buyer])=some (.out .buyer) ∧
    saw (common 80 ++ [disburse realty .buyer,disburse realty .seller 4])=none ∧
    saw (common 80 ++ [disburse realty .seller,disburse realty .buyer 4])=none := by
  repeat' first | apply And.intro | rfl

def share := promised (disable paper false) (.other 72)
def pass (key : Key) := act share 9 7 5 (.satisfied key)
def paperBook (xs : Tape) := view share (xs ++ [disburse share .seller]) (endDay 8)
theorem securities :
    compulsory share=true ∧ byLaw share=false ∧
    paperBook [pass 72,here share]=some (.out .seller) ∧
    paperBook [pass 73,here share]=none ∧
    paperBook [here share]=none ∧ paperBook [pass 72]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Directions.Matter.Competition
