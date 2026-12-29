import Dogma.GuaranteeProofOfCopies


set_option autoImplicit false
set_option maxHeartbeats 5100000
namespace Dogma.Guarantee.Cost.Audit.Identifiers
open End (Reading ended)
open End.Accord
open Ledger (allowed Payment)
open Review (Source)
open Review (Appearance)

inductive System where | localKeys | shared deriving DecidableEq,Repr
def plain (x : Case) : Closing.File := ⟨x,none,none⟩
def numbers (s : System) (x : Case) := s==.localKeys || Closing.globalKeys (plain x)

def compare (s : System) (r : Reading) (v : Source) (x : Case)
    (ds : List Appearance) (p : Pact) (c : Key) :=
  if numbers s x then
    (recover v x ds p c,assess r x,(Closing.report r (plain x)).map fun y => (y.1,y.2.1))
  else (none,none,none)

theorem global (r v x ds p c) (e : Item Payment) (m : e∈money x)
    (h : allowed (text x) x.cut e=true) (f : Call.Request) (a : f∈x.requests)
    (k : e.uid=f.main.demand) :
    compare .shared r v x ds p c=(none,none,none) := by
  have g : Closing.globalKeys (plain x)≠true := by
    intro w
    have y := List.all_eq_true.mp w e m
    simp only [plain,h,Bool.not_true,Bool.false_or,List.all_eq_true] at y
    have j := y f a
    simp [k] at j
  simp [compare,numbers,g]

theorem withheld (r x) (o : Original x) (s : x.assent=none) (e : Item Payment) (m : e∈x.history) :
    Closing.aside r (plain x) e=false := by
  by_cases a : allowed (text x) x.cut e=true
  · have t : e.time.through x.cut=true := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp a).1).2
    have y := o.2.2.2.2.2.2.2 e (List.mem_filter.mpr ⟨m,t⟩)
    have d := (y.resolve_left (by simp [a])).1
    simp [Closing.aside,Closing.voluntary,plain,agreement,s,Option.any,Nat.not_lt.mpr d]
  · simp [Closing.aside,plain,a]

theorem history (r x) (o : Original x) (s : x.assent=none)
    (positive : ∀ e∈x.history,0<e.what.units) :
    Closing.used r (plain x)=x ∧ Closing.audit r (plain x)=[] := by
  have same (xs : Ledger.History) (p : Item Payment → Bool)
      (h : ∀ e∈xs,p e=true) : xs.filter p=xs := by
    induction xs with
    | nil => rfl
    | cons e ys ih => simp [List.filter,h e (by simp),ih (fun w k => h w (by simp [k]))]
  have m : Closing.movements (plain x)=x.history := by
    exact same _ _ (fun e a => decide_eq_true (positive e a))
  have b : x.history.filter (fun e => !Closing.aside r (plain x) e)=x.history :=
    same _ _ (fun e a => by simp [withheld r x o s e a])
  have c : x.history.filter (Closing.aside r (plain x))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e y
    obtain ⟨a,j⟩ := List.mem_filter.mp y
    rw [withheld r x o s e a] at j
    contradiction
  simp only [Closing.used,Closing.audit,m,b,c]
  cases x; simp_all [plain]

theorem sameFacts (r x) (o : Original x) (s : x.assent=none)
    (positive : ∀ e∈x.history,0<e.what.units) :
    ∃ y,assess r x=some y ∧ Closing.report r (plain x)=some (y,paid x,[]) ∧
      (y=true ↔ paid x=x.limit ∨ (text x).last<x.cut.day) := by
  obtain ⟨u,a⟩ := history r x o s positive
  have f : Closing.Fit r (plain x) :=
    ⟨rfl,o.2.2.2.2.2.2.1.2.1,o.2.2.2.2.2.1,by rw [u];exact o⟩
  have h : Agreed x → False := by rintro ⟨d,y,_⟩; simp [s] at y
  let y := ended r .listed (summary x)
  have b : assess r x=some y := by simp [assess,(admission ..).mpr o,y]
  have z : y=true ↔ paid x=x.limit ∨ (text x).last<x.cut.day := by
    have y' := ends r x
    rw [b] at y'
    simpa [o,h,show ¬Agreed x from h] using y'
  refine ⟨y,b,(Closing.complete ..).mpr ⟨f,?_,by rw [u],a.symm⟩,z⟩
  rw [z,Closing.Ended,u]
  have no : ¬ Closing.ByChoice r (plain x) (plain x).source.cut := by
    simp [Closing.ByChoice,Closing.Renounced,plain,Agreed,s]
  rw [or_iff_left no]
  rfl

theorem paidOnce (r v x ds p c n) (a : recover v x ds p c=some n)
    (t : p.term≠.insurance) (s : x.assent=none) (positive : ∀ e∈x.history,0<e.what.units) :
    ∃ y, compare .localKeys r v x ds p c=(some n,some y,some (y,n)) ∧
      (y=true ↔ n=x.limit ∨ (text x).last<x.cut.day) := by
  obtain ⟨_,o,q⟩ := (recover_iff ..).mp a
  have n' := ((q.resolve_left (fun b => t b.1))).2
  obtain ⟨y,e,u,j⟩ := sameFacts r x o.2.2.2.2 s positive
  refine ⟨y,by simp [compare,numbers,a,e,u,n'],by rwa [n']⟩

end Dogma.Guarantee.Cost.Audit.Identifiers
