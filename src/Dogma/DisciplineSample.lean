import Dogma.InterestPolicy




set_option autoImplicit false
namespace Dogma.Overdue.Period.Discipline

structure Entry where
  debt : Bond
  deadline : Moment
  deliveries : List (Item Delivery)
  deriving DecidableEq

structure Sample where
  market : Key
  currency : Key
  first : Moment
  last : Moment
  certified : Moment
  complete : Evidence
  rows : List Entry
  deriving DecidableEq

def timely (e : Entry) := volume e.debt e.deadline e.deliveries
def late (e : Entry) := decide (timely e<e.debt.units)

theorem late_iff (e : Entry) : late e=true ↔
    ∃ n, Received e.debt e.deadline e.deliveries n ∧ n<e.debt.units := by
  simp [late,timely,←received_iff]

def matchRow (s : Sample) (e : Entry) :=
  s.first.through e.deadline && e.deadline.through s.last &&
    e.debt.object==.money s.currency && e.debt.conduct==.doAct &&
    e.debt.debtor != e.debt.creditor && decide (0<e.debt.units) &&
    Trace.ordered e.deliveries &&
    e.deliveries.all (fun a => e.debt.direct a && a.time.through s.certified)

def Proper (s : Sample) (e : Entry) :=
  s.first.through e.deadline=true ∧ e.deadline.through s.last=true ∧
    e.debt.object=.money s.currency ∧ e.debt.conduct=.doAct ∧
    e.debt.debtor≠e.debt.creditor ∧ 0<e.debt.units ∧
    Trace.Admissible e.deliveries ∧
    ∀ a ∈ e.deliveries, Qualifies e.debt a ∧ a.time.through s.certified=true

theorem match_iff (s e) : matchRow s e=true ↔ Proper s e := by
  simp [matchRow,Proper,Trace.ordered_iff,direct_iff,List.all_eq_true,and_assoc]

def fresh : List (Key × Key) → Bool
 | [] => true
 | x::xs => decide (x ∉ xs) && fresh xs

def Unique : List (Key × Key) → Prop
 | [] => True
 | x::xs => x ∉ xs ∧ Unique xs

theorem fresh_iff (xs) : fresh xs=true ↔ Unique xs := by
  induction xs with
  | nil => simp [fresh,Unique]
  | cons a as ih => simp [fresh,Unique,ih]

def names (s : Sample) := s.rows.map fun r => (r.debt.deal,r.debt.key)
def valid (s : Sample) (atTime : Moment) :=
  s.complete==.yes && s.first.through s.last && s.last.through s.certified &&
    s.certified.earlier atTime && !s.rows.isEmpty &&
    fresh (names s) && s.rows.all (matchRow s)

def Complete (s : Sample) (atTime : Moment) :=
  s.complete=.yes ∧ s.first.through s.last=true ∧ s.last.through s.certified=true ∧
    s.certified.earlier atTime=true ∧ s.rows≠[] ∧
    Unique (names s) ∧ ∀ r ∈ s.rows, Proper s r

theorem valid_iff (s t) : valid s t=true ↔ Complete s t := by
  have n (xs : List Entry) : xs.isEmpty=false ↔ xs≠[] := by cases xs <;> simp [List.isEmpty]
  simp [valid,Complete,n,fresh_iff,match_iff,List.all_eq_true,and_assoc]

structure Gauge where
  share : Nat
  outOf : Nat
  base : Nat
  stress : Nat
  limit : Nat
  known : Moment
  market : Key
  currency : Key
  deriving DecidableEq

def delayed (s : Sample) := (s.rows.filter late).length
def extra (g : Gauge) := min g.limit (g.stress-g.base)
def weak (s : Sample) (g : Gauge) := decide (s.rows.length*g.share < delayed s*g.outOf)

def allow (s : Sample) (g : Gauge) (t : Moment) (k : Nat) :=
  k==0 || (valid s t && g.known.earlier t && s.certified.through g.known &&
    s.market==g.market && s.currency==g.currency && decide (0<g.outOf ∧ g.share≤g.outOf) &&
    weak s g && k==extra g)

def Permitted (s : Sample) (g : Gauge) (t : Moment) (k : Nat) :=
  k=0 ∨ (Complete s t ∧ g.known.earlier t=true ∧ s.certified.through g.known=true ∧
    s.market=g.market ∧ s.currency=g.currency ∧ 0<g.outOf ∧ g.share≤g.outOf ∧
    s.rows.length*g.share < delayed s*g.outOf ∧ k=min g.limit (g.stress-g.base))

theorem allow_iff (s g t k) : allow s g t k=true ↔ Permitted s g t k := by
  simp [allow,Permitted,weak,extra,valid_iff,and_assoc]

theorem optional (s g t) : allow s g t 0=true := by simp [allow]

theorem notAutomatic (s g t k) (h : allow s g t k=true) (p : 0<k) :
    Complete s t ∧ weak s g=true ∧ g.base<g.stress ∧ k≤g.limit ∧
      k≤g.stress-g.base ∧ (k=g.limit ∨ k=g.stress-g.base) := by
  rcases (allow_iff ..).mp h with z|⟨x,_,_,_,_,_,_,u,e⟩
  · omega
  refine ⟨x,decide_eq_true u,?_⟩
  omega

theorem onlyOne (s g t k j) (a : allow s g t k=true) (b : allow s g t j=true)
    (x : 0<k) (y : 0<j) : k=j := by
  rcases (allow_iff ..).mp a with z|⟨_,_,_,_,_,_,_,_,e⟩
  · omega
  rcases (allow_iff ..).mp b with z|⟨_,_,_,_,_,_,_,_,f⟩
  · omega
  exact e.trans f.symm
end Dogma.Overdue.Period.Discipline
