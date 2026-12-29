import Dogma.SecondDispositionTests
import Dogma.EventKeys





set_option autoImplicit false
namespace Dogma.Cession.SecondDisposition.Journal

def clip (t : Moment) (ps : Option Exchange.Entries) :=
  ps.map (fun xs => xs.filter fun e => e.time.through t)

def asOf (q : Case) (r : Records) : Records :=
  {r with firstPrice:=clip q.view.cut r.firstPrice,secondPrice:=clip q.view.cut r.secondPrice,payments:=clip q.view.cut r.payments}

def acts (q : Case) :=
  ([q.a.doc.m,q.c.doc.m].filter fun m => m.date.through q.view.cut).map Move.id

def keys (ps : Option Exchange.Entries) := (ps.getD []).map Item.uid
def ordered (q : Case) (r : Records) :=
  let a := asOf q r
  EventKeys.distinct (acts q ++ keys a.firstPrice ++ keys a.secondPrice ++ keys a.payments)

def SameFile (q : Case) (r : Records) :=
  let a := asOf q r
  EventKeys.Unique (acts q ++ keys a.firstPrice ++ keys a.secondPrice ++ keys a.payments)

theorem agreement (q r) : ordered q r=true ↔ SameFile q r :=
  EventKeys.distinct_iff _

structure Finding where
  together : Bool
  rows : Answer
  deriving Repr, DecidableEq

def erase (x : Row) : Row := {x with collection:=none,priceBack:=none}
def hide (x : Answer) : Answer := ⟨erase x.earlier,erase x.later⟩
def read (q : Case) (r : Records) : Finding :=
  let answers := evaluate q (asOf q r)
  if ordered q r then ⟨true,answers⟩ else ⟨false,hide answers⟩

theorem result (q r a) : read q r=a ↔
    (SameFile q r ∧ a=⟨true,evaluate q (asOf q r)⟩) ∨
    (¬SameFile q r ∧ a=⟨false,hide (evaluate q (asOf q r))⟩) := by
  cases h : ordered q r <;> simp [read,←agreement,h,eq_comm]

theorem preserve (q r) :
    let a := (read q r).rows
    let b := evaluate q r
    a.earlier.claims=b.earlier.claims ∧ a.later.claims=b.later.claims ∧
    a.earlier.unperformed=b.earlier.unperformed ∧ a.later.unperformed=b.later.unperformed ∧
    a.earlier.transfer=b.earlier.transfer ∧ a.later.transfer=b.later.transfer := by
  cases h : ordered q r <;>
    simp only [read,h,Bool.false_eq_true,if_false,if_true,hide,erase] <;>
    exact paymentsIndependent q _ _

theorem prices (q r u v) :
    ((read q r).rows.earlier.priceBack=some u ∧ (read q r).rows.later.priceBack=some v) ↔
    SameFile q r ∧
    Refund q.a q.view (earlierRequests q) r.mode (asOf q r).firstPrice u ∧
    Refund q.c q.view (requests q) r.mode (asOf q r).secondPrice v := by
  cases h : ordered q r with
  | false => simp [read,h,←agreement,hide,erase]
  | true =>
    simp only [read,h,if_true,←agreement,true_and]
    exact and_congr (price_iff q _ _).1 (price_iff q _ _).2

theorem splitKeys (a b : List Key) (h : EventKeys.Unique (a++b)) :
    EventKeys.Unique b ∧ ∀ k ∈ a, k ∉ b := by
  induction a with
  | nil => exact ⟨h,by simp⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | add n t =>
      have p := ih t
      refine ⟨p.1,?_⟩
      intro k m
      rcases List.mem_cons.mp m with rfl|m
      · exact fun b => n (List.mem_append_of_mem_right _ b)
      exact p.2 k m

theorem distinct (q r u v) (a : (read q r).rows.earlier.priceBack=some u)
    (b : (read q r).rows.later.priceBack=some v) :
    ∀ k ∈ keys (asOf q r).firstPrice, k ∉ keys (asOf q r).secondPrice := by
  have m := ((prices ..).mp ⟨a,b⟩).1
  unfold SameFile at m
  simp only [List.append_assoc] at m
  have p := (splitKeys _ _ (splitKeys _ _ m).1).2
  exact fun k t s => p k t (List.mem_append_of_mem_left _ s)

end Dogma.Cession.SecondDisposition.Journal
