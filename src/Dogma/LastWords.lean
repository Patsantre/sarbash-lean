import Dogma.DestinationLength
set_option autoImplicit false
namespace Dogma.Destination.Last



inductive Reading where | connected | exceptionOnly | separate
  deriving Repr, DecidableEq

def choose (v : Reading) (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :=
  match v with
  | .connected => select {r with isolatedTie:=false} p es s d
  | .exceptionOnly => select {r with isolatedTie:=true} p es s d
  | .separate =>
    if consistent s d && enoughToAsk p es && samePast p es then .target .isolatedTie es
    else select {r with isolatedTie:=false} p es s d

def post (v r p es s d) := run r d es.length p es (choose v r p es s d)

theorem route (v r p es s d z) : post v r p es s d=z ↔
    PathOf r d es.length p es (choose v r p es s d) z := path_iff ..

theorem bound (v r p es s d) :
    let z := post v r p es s d
    spent z.rows+z.held=p.units ∧ ∀ x ∈ z.rows, x.received≤x.entry.bond.units := run_balance ..

theorem oneLine (r p es s d a ys) (under : enoughToAsk p es=true)
    (common : ∃ u, u≤p.whenPaid.day ∧ ∀ z ∈ es, z.due=some u) :
    choose .separate r p es s d=.target a ys ↔
      Histories s d ∧ a=.isolatedTie ∧ ys=es := by
  have ne : es≠[] := by rintro rfl; simp [enoughToAsk,sameKind] at under
  have same := (past_iff p es ne).mpr common
  rw [←consistent_iff]
  cases h : consistent s d <;> simp [choose,h,select,under,same,eq_comm]

theorem onlyException (r p es s d a ys) (under : enoughToAsk p es=true)
    (common : ∃ u, u≤p.whenPaid.day ∧ ∀ z ∈ es, z.due=some u) :
    choose .exceptionOnly r p es s d=.target a ys ↔
      Histories s d ∧ d.third.statute=.no ∧ d.third.contract=.no ∧ a=.isolatedTie ∧ ys=es := by
  have ne : es≠[] := by rintro rfl; simp [enoughToAsk,sameKind] at under
  have same := (past_iff p es ne).mpr common
  unfold choose
  rw [validChoice]
  simp [priority,under,same,stage_iff,eq_comm (a:=a),eq_comm (a:=ys)]

theorem apart (r p es s d) (h : samePast p es=false) :
    choose .separate r p es s d=choose .connected r p es s d ∧
    choose .exceptionOnly r p es s d=choose .connected r p es s d := by
  simp [choose,select,priority,h]
  <;> rfl




def inspect (r : Rule) (p : Payment) : Selection → Selection
  | .target .equalCalendar ys =>
    if clock ys == .births && !r.birthTie then .stop .equalWithoutTerm
    else if clock ys == .terms && !r.futureTie && !samePast p ys then .stop .datesNotDue
    else .target (tie (clock ys)) ys
  | other => other

theorem recheck (r p es s d ys a zs)
    (h : select r p es s d=.target .equalCalendar ys) :
    inspect r p (select r p es s d)=.target a zs ↔
      (clock ys=.births → r.birthTie=true) ∧
      (clock ys=.terms → r.futureTie=true ∨ samePast p ys=true) ∧
      a=tie (clock ys) ∧ zs=ys := by
  rw [h]
  cases q : clock ys <;> cases b : r.birthTie <;> cases t : r.futureTie <;>
    cases k : samePast p ys <;> simp [inspect,q,b,t,k,eq_comm (a:=a),eq_comm (a:=zs)]

theorem other (r p v) (h : ∀ ys, v≠.target .equalCalendar ys) : inspect r p v=v := by
  cases v with
  | stop => rfl
  | target a ys => cases a <;> first | rfl | exact (h ys rfl).elim

def cautious (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :=
  report {r with subgroupClock:=true} p es s d

theorem noExcess (r p es s d) : let z := cautious r p es s d
    spent z.rows+z.held=p.units ∧ ∀ x ∈ z.rows, x.received≤x.entry.bond.units := conservation ..

def repeatException (r : Rule) (p : Payment) (es : List Entry) (d : Departures) :=
  nextSelection {r with recheckSole:=true} p es d

theorem carryOne (r p e d a xs) :
    repeatException r p [e] d=.target a xs ↔
      d.second.statute=.no ∧ d.second.contract=.no ∧
      d.third.statute=.no ∧ d.third.contract=.no ∧ a=.soleRemainder ∧ xs=[e] := by
  simp [repeatException,nextSelection,stage_iff,eq_comm (a:=a),eq_comm (a:=xs)]
end Dogma.Destination.Last
