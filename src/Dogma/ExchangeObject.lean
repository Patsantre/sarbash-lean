import Dogma.ExchangeTitle
import Dogma.Defects
set_option autoImplicit false
namespace Dogma.Cession.Exchange.Box



inductive Status where
  | notKnown
  | conflict
  | noCashRule
  | defective (decision : Return.Result)
  | actual (received remaining bySurety : Nat)
  deriving DecidableEq, Repr

def separate (x : File) (ps ds : Entries) := ds.all fun d =>
    ps.all (fun p => p.uid != d.uid) && d.uid != x.m.id

def benefit (x : File) (t : Moment) (ds : Entries) (c : Option Warranty.Cover)
    (s : Share) : Option Status := do
  let (q,n) ← Warranty.afterSale x.right x.m x.consent (some x.m.date) true c ds t false
  if q=s then
    let received := volume q.acquired.b t ds
    if received ≤ q.acquired.b.units then
      some (.actual received (q.acquired.b.units-received) n)
    else none
  else none

def examine (x : File) (u : Review) (v : Return.Test) (t seen : Moment)
    (ps ds : Entries) (cs : List Return.Cost) (c : Option Warranty.Cover) : Option Status := do
  let z ← decideFile x u v t seen ps cs
  if !separate x ps ds then none else
    match z.title with
    | .pending => some .notKnown
    | .conflict => some .conflict
    | .acquired s => benefit x t ds c s
    | .invalidBarter => some .noCashRule
    | .invalid r => if ds.isEmpty && c.isNone then some (.defective r) else none

theorem different (x t ds c s p n g) :
    benefit x t ds c s=some (.actual p n g) ↔
    Warranty.afterSale x.right x.m x.consent (some x.m.date) true c ds t false=some (s,g) ∧
    Received s.acquired.b t ds p ∧ p+n=s.acquired.b.units := by
  rw [← received_iff]
  unfold benefit
  cases h : Warranty.afterSale x.right x.m x.consent (some x.m.date) true c ds t false with
  | none => simp
  | some pair =>
    obtain ⟨q,a⟩ := pair
    by_cases same : q=s
    · subst q
      by_cases r : volume s.acquired.b t ds ≤ s.acquired.b.units <;> simp [r] <;> omega
    · simp [same]

theorem invalid (x u v t seen ps ds cs c r) :
    examine x u v t seen ps ds cs c=some (.defective r) ↔
    valid x t ps=true ∧ t.through seen=true ∧ answer x u seen=.yes ∧
    cash x=true ∧ request x u v t seen ps cs=r ∧ ds=[] ∧ c=none := by
  by_cases a : valid x t ps=true
  · by_cases b : t.through seen=true
    · have clear (s : Share) : benefit x t ds c s≠some (.defective r) := by
        unfold benefit
        cases Warranty.afterSale x.right x.m x.consent (some x.m.date) true c ds t false with
        | none => simp
        | some p => obtain ⟨q,n⟩ := p; simp; split <;> simp
      cases h : answer x u seen <;> cases o : x.offer <;> cases ds <;> cases c <;>
        simp [examine,decideFile,a,b,effects,h,o,cash,separate,clear,List.isEmpty] <;>
        (try split <;> simp [clear])
    · simp [examine,decideFile,b]
  · simp [examine,decideFile,a]

theorem tangible (v) (c : Defects.Case) (k p)
    (e : c.frame.principal.object=.thing k) :
    Defects.quality v c=some p ↔ c.delivered=true ∧ c.defect=true ∧ Actor.Same c.frame ∧
      c.frame.proposal.time.through c.asOf=true ∧ Defects.Responsible c.frame (Defects.statute v c) p := by
  simp [Defects.quality_iff,Defects.Bad,e,and_assoc]

end Dogma.Cession.Exchange.Box
