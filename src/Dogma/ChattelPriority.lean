import Dogma.ChattelPrice
set_option autoImplicit false
namespace Dogma.Redress.Chattel.Price.Queue
open Exchange.Batch (Entries)




inductive Circle where | rights | suits deriving DecidableEq, Repr
structure Suit where
  sale : Sale
  ask : Request
  deriving DecidableEq, Repr

def paymentsFor (xs : Entries) (s : Suit) :=
  xs.filter fun e => e.deal==s.sale.x.debt.deal

def alone (m : When) (f : File) (xs : Entries) (s : Suit) :=
  hear m .direct f s.sale .debtor s.ask (paymentsFor xs s)
def eligible (m : When) (f : File) (xs : Entries) (s : Suit) :=
  alone m f xs s==some (.grant .creation)

def docket (m : When) (f : File) (xs : Entries) (s : Suit) :=
  s.sale.x.title==Replacement.Title.owner &&
  (eligible m f xs s || (alone m f xs s==some .blocked))

def legal (m : When) (f : File) (ss : List Suit) (xs : Entries) :=
  let ys := xs.filter fun e => e.time.through f.cut
  Many.distinct (ss.map fun s => s.sale.x.debt.deal) &&
  Many.distinct (ss.map fun s => s.sale.x.debt.key) &&
  ss.all (docket m f xs) && Trace.ordered ys &&
  ys.all fun e => ss.any fun s => s.sale.price.direct e && s.sale.x.high.through e.time

def Admissible (m : When) (f : File) (ss : List Suit) (xs : Entries) :=
  Many.Distinct (ss.map fun s => s.sale.x.debt.deal) ∧
  Many.Distinct (ss.map fun s => s.sale.x.debt.key) ∧
  (∀ s ∈ ss, s.sale.x.title=.owner ∧
    (Facts m .direct f s.sale .debtor s.ask (paymentsFor xs s) .creation ∨ alone m f xs s=some .blocked)) ∧
  Trace.Admissible (xs.filter fun e => e.time.through f.cut) ∧
  ∀ e ∈ xs, e.time.through f.cut=true → ∃ s ∈ ss, Qualifies s.sale.price e ∧ s.sale.x.high.through e.time=true

theorem solo (m f xs s) : eligible m f xs s=true ↔
    Facts m .direct f s.sale .debtor s.ask (paymentsFor xs s) .creation := by
  simp [eligible,alone,grant_iff]

theorem legal_iff (m f ss xs) : legal m f ss xs=true ↔ Admissible m f ss xs := by
  simp [legal,Admissible,Many.distinct_iff,docket,solo,List.all_eq_true,Trace.ordered_iff,
    List.mem_filter,List.any_eq_true,direct_iff,and_imp,and_assoc]

def field (r : Circle) (m : When) (f : File) (ss : List Suit) (xs : Entries) :=
  (ss.filter fun s => r==.rights || eligible m f xs s).map fun s => s.sale.x

theorem members (r m f ss xs y) : y ∈ field r m f ss xs ↔
    ∃ s ∈ ss, (r=.rights ∨ Facts m .direct f s.sale .debtor s.ask (paymentsFor xs s) .creation) ∧
      s.sale.x=y := by
  simp [field,List.mem_filter,List.mem_map,solo,and_assoc]

def give (r : Circle) (m : When) (k : ProofState) (f : File) (ss : List Suit)
    (xs : Entries) (s : Suit) : Option Why :=
  if legal m f ss xs && decide (s ∈ ss) && eligible m f xs s then
    byClaim k (field r m f ss xs) s.sale.x else none

theorem give_iff (r m k f ss xs s w) :
    give r m k f ss xs s=some w ↔ Admissible m f ss xs ∧ s ∈ ss ∧
      Facts m .direct f s.sale .debtor s.ask (paymentsFor xs s) .creation ∧
      Chosen k (field r m f ss xs) s.sale.x w := by
  have law (q : Bool) (z : Option Why) : (if q then z else none)=some w ↔ q=true ∧ z=some w := by
    cases q <;> simp
  unfold give
  rw [law]
  simp [legal_iff,solo,byClaim_iff,and_assoc]

theorem one (r m k f ss xs s t w v) (a : give r m k f ss xs s=some w)
    (b : give r m k f ss xs t=some v) : s.sale.x=t.sale.x ∧ w=v := by
  have p := ((give_iff ..).mp a).2.2.2
  have q := ((give_iff ..).mp b).2.2.2
  exact sameRight _ _ _ _ _ _ ((byClaim_iff ..).mpr p) ((byClaim_iff ..).mpr q)

end Dogma.Redress.Chattel.Price.Queue
