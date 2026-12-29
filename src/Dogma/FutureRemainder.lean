import Dogma.FutureSelection



set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace Dogma.Cession.Prospect.Named.General.Sums

inductive Meaning where | nominal | outstanding
  deriving DecidableEq, Repr



inductive Stage where | birth | agreement | transfer
  deriving DecidableEq, Repr


inductive Scope where | future | existing | both
  deriving DecidableEq, Repr



inductive Circle where | original | live
  deriving DecidableEq, Repr

structure Clause where
  terms : Agreement
  wording : Description
  choice : Choice
  meaning : Meaning
  date : Moment
  stage : Stage
  scope : Scope
  circle : Circle := .original
  deriving DecidableEq, Repr

def rule (w : Clause) := if w.stage=.birth then At.birth w.date else At.transfer

def compatible (w : Clause) (x : Sale) :=
  match w.stage with
  | .birth => w.terms.agreed.earlier x.born
  | .agreement => x.born.earlier w.terms.agreed
  | .transfer => w.terms.agreed.earlier x.born || x.born.earlier w.terms.agreed

def compared (w : Clause) (x : Sale) (t : Moment) :=
  match w.stage with
  | .birth => x.born
  | .agreement => w.terms.agreed
  | .transfer => t

structure Book where
  claims : List Sale
  cash : Live.Payments
  complete : Bool
  deriving DecidableEq, Repr

def dated (ps : Live.Payments) (t : Moment) := ps.filter fun p => p.time.through t
def addressed (x : Sale) (p : Item Delivery) :=
  decide ((p.deal,p.what.forKey)=pair x)
def wires (j : Book) (x : Sale) (t : Moment) := (dated j.cash t).filter (addressed x)
def basis (j : Book) (x : Sale) (t : Moment) := balance x.right.b t (wires j x t)

theorem related (j x t p) : p∈wires j x t ↔
    p∈j.cash ∧ p.time.through t=true ∧ (p.deal,p.what.forKey)=pair x := by
  simp [wires,dated,addressed,List.mem_filter,and_assoc]


def proper (x : Sale) (p : Item Delivery) :=
  addressed x p && x.born.earlier p.time && x.right.b.direct p

def posted (w : Clause) (j : Book) (t : Moment) :=
  let xs := stock j.claims t
  let ps := dated j.cash t
  Trace.ordered ps && ps.all (fun p => p.uid != w.terms.id && xs.any (fun x => proper x p))

def Posted (w : Clause) (j : Book) (t : Moment) :=
  Trace.Admissible (dated j.cash t) ∧
  ∀ p∈dated j.cash t, p.uid≠w.terms.id ∧
    ∃ x∈stock j.claims t, (p.deal,p.what.forKey)=pair x ∧
        x.born.earlier p.time=true ∧ Qualifies x.right.b p

theorem posted_iff (w j t) : posted w j t=true ↔ Posted w j t := by
  simp [posted,Posted,Trace.ordered_iff,proper,addressed,List.all_eq_true,List.any_eq_true,
    direct_iff,and_assoc]

def showAs (w : Clause) (j : Book) (x : Sale) :=
  match w.meaning with
  | .nominal => x
  | .outstanding => Live.remaining x (basis j x w.date)

def admitted (w : Clause) (x : Sale) :=
  match w.scope with
  | .future => w.terms.agreed.earlier x.born
  | .existing => x.born.earlier w.terms.agreed
  | .both => true

def pool (w : Clause) (j : Book) := (stock j.claims w.date).filter (admitted w)

theorem inScope (w j x) : x∈pool w j ↔
    x∈j.claims ∧ x.born.through w.date=true ∧
    (w.scope=.future → w.terms.agreed.earlier x.born=true) ∧
    (w.scope=.existing → x.born.earlier w.terms.agreed=true) := by
  cases u : w.scope <;> simp [pool,admitted,u,List.mem_filter,stock_iff,and_assoc]




def earlierCash (w : Clause) (j : Book) :=
  {j with cash:=j.cash.filter fun p => p.time.earlier w.date}

def candidate (w : Clause) (j : Book) (x : Sale) :=
  w.circle==Circle.original || decide (0<(basis j x w.date).openAmount)

def catalog (w j) := ((pool w j).filter (candidate w j)).map (showAs w j)

theorem competitors (w j y) : y∈catalog w j ↔
    ∃ x∈pool w j,(w.circle=.original ∨ 0<(basis j x w.date).openAmount) ∧
      showAs w j x=y := by
  simp [catalog,candidate,List.mem_map,List.mem_filter,and_assoc]

theorem originalNames (w j) (h : w.circle=.original) :
    catalog w j=(pool w j).map (showAs w j) := by
  have identity (l : List Sale) : l.filter (candidate w j)=l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.filter_cons,ih];simp [candidate,h]
  rw [catalog,identity]

theorem coordinates (w j x) : pair (showAs w j x)=pair x := by
  unfold showAs
  cases w.meaning <;> rfl

theorem byPair {xs : List Sale} {x y : Sale} (ids : Many.Distinct (xs.map pair))
    (i : x∈xs) (j : y∈xs) (same : pair x=pair y) : x=y := by
  induction xs with
  | nil => cases i
  | cons a t ih =>
    cases ids with | cons u v =>
      rcases List.mem_cons.mp i with m|p <;> rcases List.mem_cons.mp j with n|q
      · exact m.trans n.symm
      · subst x
        exact False.elim (u (List.mem_map.mpr ⟨y,q,same.symm⟩))
      · subst y
        exact False.elim (u (List.mem_map.mpr ⟨x,p,same⟩))
      · exact ih v p q

theorem realWire (w j t) (pays : Posted w j t)
    (ids : Many.Distinct ((stock j.claims t).map pair))
    (x) (known : x∈stock j.claims t) (p) (mem : p∈wires j x t) :
    p.uid≠w.terms.id ∧
    x.born.earlier p.time=true ∧ Qualifies x.right.b p := by
  obtain ⟨a,y,m,h,v⟩ := pays.2 p (List.mem_filter.mp mem).1
  have u := byPair ids known m (((related ..).mp mem).2.2.symm.trans h)
  subst y
  exact ⟨a,v⟩
end Dogma.Cession.Prospect.Named.General.Sums
