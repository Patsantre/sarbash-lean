import Dogma.RiskCompanyVote
import Dogma.RiskSaleDocument



set_option autoImplicit false
namespace Dogma.Indemnify.Recovery

structure File where
  full : Evidence
  other : List (Item Delivery)
  deriving Repr, DecidableEq

def separated (r : File) (xs : List (Item Delivery)) :=
  r.other.all fun x => xs.all fun y => x.uid != y.uid && x.time != y.time

def otherSource (w : Window) (a : Agreement) (l : Loss) (e : Item Delivery) :=
  e.what.forKey==l.unit && e.what.recipient==l.bearer &&
  e.what.giver != l.bearer && e.what.object==Object.money l.currency &&
  l.since.through e.time && e.time.through w.cut && decide (0<e.what.units) &&
  !(e.deal==a.contract && e.what.forKey==a.duty)

def sum : List (Item Delivery) → Nat
  | [] => 0
  | x::xs => x.what.units+sum xs

def supportedBy (w : Window) (a : Agreement) (l : Loss) (xs : List (Item Delivery)) (r : File) :=
  r.full==Evidence.yes && Trace.ordered r.other && Trace.ordered xs &&
  separated r xs && r.other.all (otherSource w a l) &&
  (xs.all fun y => y.time.inside l.since w.cut && (obligation a 0).direct y) &&
  l.restored==sum r.other && decide (l.restored≤l.gross)

theorem separate (w a l xs r) (h : supportedBy w a l xs r=true) :
    l.restored=sum r.other ∧ l.restored≤l.gross ∧
    (∀ x ∈ r.other, ∀ y ∈ xs, x.uid≠y.uid ∧ x.time≠y.time) ∧
    (∀ x ∈ r.other, ¬(x.deal=a.contract ∧ x.what.forKey=a.duty)) ∧
    ∀ y ∈ xs, Qualifies (obligation a 0) y := by
  simp only [supportedBy,Bool.and_eq_true,separated,List.all_eq_true,
    bne_iff_ne,beq_iff_eq,decide_eq_true_eq,and_assoc,direct_iff] at h
  obtain ⟨_,_,_,d,b,k,u,v⟩ := h
  refine ⟨u,v,d,?_,fun y g => (k y g).2⟩
  intro x g
  have m := b x g
  rintro ⟨p,q⟩
  simp [otherSource,p,q] at m

def vote (f : Ballots.Vote.File) (v : Syntax) (l : Location) (b : Basis) (r : File) :=
  if supportedBy f.window f.agreement f.expense f.payments r then
    some (Ballots.Vote.according b f v l)
  else none
theorem voting (f v l b r n k u x) :
    vote f v l b r=some (.owed n k u x) ↔
      supportedBy f.window f.agreement f.expense f.payments r=true ∧
      Ballots.Vote.Due b f v l n k u x := by
  simp [vote,Defects.if_result,Ballots.Vote.according_iff]
theorem scale (b c) (f : Ballots.Vote.File) (h : ∀ n, f.agreement.rate≠Rate.fixed n) :
    Ballots.Vote.evaluate b f=Ballots.Vote.evaluate c f := by
  have k : method f.agreement b=method f.agreement c := by
    cases z : f.agreement.rate <;> simp [method,z]
    exact False.elim (h _ z)
  simp only [Ballots.Vote.evaluate,amount,k]

def sale (i w) (c : Sale.Case) (q d x xs r) :=
  if supportedBy w c.terms c.loss xs r then Sale.Document.run i w c q d x xs else none

theorem document (i w c q d x xs r paid rows) :
    sale i w c q d x xs r=some (paid,rows) ↔
    supportedBy w c.terms c.loss xs r=true ∧ Sale.Document.matchesSale i c=true ∧
    Sale.Document.recorded w c xs=some paid ∧
    rows=(Sale.award w c q d x).map (fun a => (a.1,a.2.map (Sale.Document.account paid))) := by
  rw [sale,Defects.if_result,Sale.Document.computed]
end Dogma.Indemnify.Recovery
