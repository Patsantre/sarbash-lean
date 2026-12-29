import Dogma.Nature
set_option autoImplicit false
namespace Dogma.Redress.Nature.Remainder




structure Trial where
  born : Moment
  contract : Bond
  due : Moment
  ended : Option Moment
  exceptions : List Limit
  express : List Limit
  feasible : Bool
  substitute : Bool
  parts : Bool
  deriving Repr,DecidableEq

abbrev Book := List (Item Delivery)

def past (x : Trial) (t : Moment) (es : Book) :=
  es.filter (fun e => e.time.inside x.born t)

def proper (x : Trial) (t : Moment) (es : Book) :=
  Trace.ordered es && x.born.through x.due && x.born.through t &&
  x.ended.all (x.born.through ·) && decide (0<x.contract.units) &&
  x.contract.creditor != x.contract.debtor &&
  es.all (fun e => !x.contract.direct e || x.born.through e.time)

def plea (x : Trial) (d : Demand) : Suit :=
  ⟨{x.contract with units:=d.quantity}, x.due,d,x.ended,none,x.exceptions,
    Trials.express x.express,x.feasible,x.substitute⟩

def consider (v : Policy) (x : Trial) (t : Moment) (es : Book) (d : Demand) : Option Bool :=
  if proper x t es then
    let n := (balance x.contract t (past x t es)).openAmount
    some (decide (0<d.quantity) && decide (d.quantity≤n) &&
      (x.parts || d.quantity==n) && admits v (plea x d) t)
  else none

def Intact (x : Trial) (t : Moment) (es : Book) :=
  Trace.Admissible es ∧ x.born.through x.due=true ∧ x.born.through t=true ∧
  (∀ z, x.ended=some z → x.born.through z=true) ∧ 0<x.contract.units ∧
  x.contract.creditor≠x.contract.debtor ∧ ∀ e ∈ es, Qualifies x.contract e → x.born.through e.time=true

theorem lawful (x t es) : proper x t es=true ↔ Intact x t es := by
  have eq (a b : Bool) : (a=false ∨ b=true) ↔ (a=true → b=true) := by cases a <;> simp
  cases h : x.ended <;> simp [proper,Intact,h,Option.all,Trace.ordered_iff,
    List.all_eq_true,← direct_iff,and_assoc,eq]

def Text (v : Policy) (x : Trial) (t : Moment) (es : Book) (d : Demand) :=
  Intact x t es ∧
  (∃ n, Received x.contract t (past x t es) n ∧ 0<d.quantity ∧
    n+d.quantity≤x.contract.units ∧ (x.parts=true ∨ n+d.quantity=x.contract.units)) ∧
  x.contract.debtor=d.against ∧ x.contract.creditor=d.byWhom ∧
  x.contract.conduct=d.conduct ∧ x.contract.object=d.object ∧
  x.due.through t=true ∧ (∀ z, x.ended=some z → t.earlier z=true) ∧
  x.contract.conduct=.doAct ∧ x.feasible=true ∧ x.exceptions=[] ∧
  (v.admission=.openRule ∨ .code ∈ x.express ∨ .law ∈ x.express ∨ .nature ∈ x.express) ∧
  (personal x.contract.object=false ∨ v.task=.general ∨ v.task=.lastResort ∧ x.substitute=false)

theorem figures (n a q : Nat) (p : Bool) :
    ((0<q ∧ q≤a-n) ∧ (p=true ∨ q=a-n)) ↔
    (0<q ∧ n+q≤a ∧ (p=true ∨ n+q=a)) := by cases p <;> simp [and_assoc] <;> intro <;> constructor <;> omega

theorem recover (v x t es d) : consider v x t es d=some true ↔ Text v x t es d := by
  cases h : proper x t es with
  | false => simp [Text,consider,← lawful,h]
  | true =>
    simp only [consider,h,if_true,Option.some.injEq,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,beq_iff_eq,admits_iff,Text,← lawful,true_and,← received_iff,
      exists_eq_left',balance,settle,Eligible,plea,Owes,alive_iff,Trials.specific_iff]
    rw [figures]
    simp [and_assoc]

theorem accounted (v x t es d) (ok : consider v x t es d=some true) :
    volume x.contract t (past x t es)+d.quantity≤x.contract.units ∧
    0<d.quantity ∧ x.exceptions=[] := by
  obtain ⟨_,⟨n,h,g,k,_⟩,_,_,_,_,_,_,_,_,e,_⟩ := (recover ..).mp ok
  rw [(received_iff ..).mpr h]
  exact ⟨k,g,e⟩

theorem splitLaw (w x t es d) :
    consider ⟨.permission,w⟩ x t es d=some true ↔
      consider ⟨.openRule,w⟩ x t es d=some true ∧
      (.code ∈ x.express ∨ .law ∈ x.express ∨ .nature ∈ x.express) := by
  cases h : proper x t es <;> simp [consider,h,permission,plea,Trials.specific_iff,and_assoc]

end Dogma.Redress.Nature.Remainder
