import Dogma.TeamVersion
import Dogma.TeamConservation



set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Allocation

abbrev Sheet := Key → Option (List Part)
def single : Sheet := fun _ => none
def rows (b : Sheet) (e : Line) : List Part :=
  (b e.uid).getD [⟨e.what.part,e.what.delivery.units⟩]

def valid (v : Form) (r : Rule) (b : Sheet) (e : Line) :=
  let a := rows b e
  decide (e.what.part ∈ a.map Part.who) && EventKeys.distinct (a.map Part.who) &&
  sum Part.face a == e.what.delivery.units &&
  a.all fun z => decide (0<z.face) &&
    v.parts.any (fun y => y.who==z.who && access r v.header.debt.debtor [e.what.delivery.giver] y)

def Correct (v : Form) (r : Rule) (b : Sheet) (e : Line) :=
  e.what.part ∈ (rows b e).map Part.who ∧ EventKeys.Unique ((rows b e).map Part.who) ∧
  sum Part.face (rows b e)=e.what.delivery.units ∧
  ∀ z ∈ rows b e, 0<z.face ∧
    (∃ y ∈ v.parts, y.who=z.who ∧ access r v.header.debt.debtor [e.what.delivery.giver] y=true)

theorem correct_iff (v r b e) : valid v r b e=true ↔ Correct v r b e := by
  simp only [valid,Correct,EventKeys.distinct_iff,Bool.and_eq_true,
    List.all_eq_true,List.any_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]

def towards (p : Person) (zs : List Part) :=
  sum (fun z => if z.who==p then z.face else 0) zs

def paidOn (b : Sheet) (p : Person) : List Line → Nat
  | [] => 0
  | e::es => towards p (rows b e) + paidOn b p es
def amount (b : Sheet) (ts : List Line) (t : Moment) (p : Person) := paidOn b p (receipts ts t)

def run (v : Form) (s : List Sign) (u t : Moment) (ask : List Person) (ts : List Line)
    (force : Option Form) (b : Sheet) :=
  (read v).bind fun r =>
    if Edition.choice v s u force && checks v s u t r ts &&
        (receipts ts t).all (valid v r b) then
      available v s u ask (amount b ts t) else none

def Booked (v s u t r ts force b) :=
  Edition.Current v s u force ∧ Fair v s u t r ts ∧
  ∀ e ∈ receipts ts t, Correct v r b e

theorem result (v s u t ask ts force b n) :
    run v s u t ask ts force b=some n ↔ ∃ r,
      CanAsk v s u r ask (amount b ts t) ∧ Booked v s u t r ts force b ∧
      n=capacity r v.header.debt.debtor ask (amount b ts t) v.parts := by
  have step (r) : (Edition.choice v s u force && checks v s u t r ts &&
        (receipts ts t).all (valid v r b))=true ↔ Booked v s u t r ts force b := by
    simp only [Bool.and_eq_true,Edition.criterion,fair_iff,
      List.all_eq_true,correct_iff,Booked,and_assoc]
  simp only [run,Option.bind_eq_some]
  constructor
  · rintro ⟨r,k,h⟩;split at h
    · obtain ⟨r',g,n⟩ := (available_iff ..).mp h
      have same := Option.some.inj (k.symm.trans g.2.1)
      subst r'
      exact ⟨r,g,(step r).mp (by assumption),n⟩
    · cases h
  · rintro ⟨r,a,h,z⟩
    exact ⟨r,a.2.1,by rw [if_pos ((step r).mpr h)];exact (available_iff ..).mpr ⟨r,a,z⟩⟩

theorem noReuse {v s u t ask ts force b n} (h : run v s u t ask ts force b=some n)
    {x y : Line} (a : x ∈ receipts ts t) (c : y ∈ receipts ts t) (same : x.uid=y.uid) :
    x=y ∧ rows b x=rows b y := by
  obtain ⟨_,_,⟨_,g,_⟩,_⟩ := (result ..).mp h
  have k := Trace.unique_id g.2.2.1 (List.mem_filter.mp a).1 (List.mem_filter.mp c).1 same
  exact ⟨k,congrArg _ k⟩

theorem exclusive {v w s u t ask ts force b n t' ask' ts' b' m}
    (h : run v s u t ask ts force b=some n)
    (g : run w s u t' ask' ts' force b'=some m) (k : Edition.key v=Edition.key w) : v=w := by
  obtain ⟨_,_,⟨p,_⟩,_⟩ := (result ..).mp h
  obtain ⟨_,_,⟨q,_⟩,_⟩ := (result ..).mp g
  exact Edition.unique ((Edition.criterion ..).mpr p) ((Edition.criterion ..).mpr q) k

end Dogma.Personal.Team.Book.Account.Allocation
