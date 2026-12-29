import Dogma.GuaranteeCost
import Dogma.GuaranteeAll
import Dogma.GuaranteeNumbered



set_option autoImplicit false
namespace Dogma.Guarantee.Cost.Audit
open Guarantee.End.Accord (Case text paid money)
open Guarantee.Ledger (History Payment allowed total)
open Guarantee.Call (Request Time chosen)
open Guarantee.Review (Appearance Inquiry Source arrived point)

def folder (x : Case) (ds : List Appearance) (f : Request) (u : Time) : Inquiry :=
  let g := text x
  let r := x.dispatch.filing
  ⟨g,r,g.secured,x.limit,ds,r.required.map (·.kind),x.dispatch.since,g.last,chosen r f.main.sent u⟩



def examined (y : Inquiry) (f : Request) (v : Source) :=
  Review.Numbered.inspect y f v && Review.Numbered.inspect y f .demand && Review.Numbered.allPapers y f

theorem examined_iff (y f v) : examined y f v=true ↔
    Review.Numbered.inspect y f v=true ∧ Review.Numbered.inspect y f .demand=true ∧ Review.Numbered.allPapers y f=true := by
  simp [examined,and_assoc]

def packet (v : Source) (x : Case) (ds : List Appearance) (e : Item Payment) (f : Request) :=
  f.main.demand==e.what.call && (arrived f).any fun u =>
    (point u).earlier e.time && examined (folder x ds f u) f v

def verified (v : Source) (x : Case) (ds : List Appearance) (e : Item Payment) :=
  x.requests.any (packet v x ds e)

theorem verified_iff (v x ds e) : verified v x ds e=true ↔
    ∃ f ∈ x.requests, f.main.demand=e.what.call ∧
      ∃ u, arrived f=some u ∧ (point u).earlier e.time=true ∧ examined (folder x ds f u) f v=true := by
  have test (f) : packet v x ds e f=true ↔ f.main.demand=e.what.call ∧
      ∃ u, arrived f=some u ∧ (point u).earlier e.time=true ∧ examined (folder x ds f u) f v=true := by
    cases a : arrived f <;> simp [packet,a,Option.any,and_assoc]
  simp [verified,List.any_eq_true,test]

def complete (v : Source) (x : Case) (ds : List Appearance) :=
  (money x).all (fun e => !allowed (text x) x.cut e || verified v x ds e)



def recover (v : Source) (x : Case) (ds : List Appearance) (p : Pact) (c : Key) :=
  if complete v x ds then claim x p c else none

def Checked (v : Source) (x : Case) (ds : List Appearance) :=
  ∀ e ∈ money x, allowed (text x) x.cut e=true →
    ∃ f ∈ x.requests, f.main.demand=e.what.call ∧
      ∃ u, arrived f=some u ∧ (point u).earlier e.time=true ∧ examined (folder x ds f u) f v=true

theorem all_iff (v x ds) : complete v x ds=true ↔ Checked v x ds := by
  have imp (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  simp only [complete,Checked,List.all_eq_true,imp,verified_iff]

theorem recover_iff (v x ds p c n) :
    recover v x ds p c=some n ↔ Checked v x ds ∧ ProperFile x p c ∧
      ((p.term=.insurance ∧ n=0) ∨ (p.term≠.insurance ∧ n=paid x)) := by
  cases a : complete v x ds <;> simp [recover,a,← all_iff,amount]

theorem asStated (v x ds) (p : Pact) (c z) :
    recover v x ds {p with term:=.silent} c=recover v x ds {p with term:=.credit,price:=z} c := by
  simp only [recover,price (p:={p with term:=.credit})]
  change (if complete v x ds then claim x {p with term:=.silent} c else none) = _
  split <;> rfl

def confirmed (v : Source) (x : Case) (ds : List Appearance) (yes : Bool) :=
  total (fun e => allowed (text x) x.cut e && verified v x ds e==yes) (money x)

theorem splitPaid (v x ds) :
    confirmed v x ds true + confirmed v x ds false = paid x := by
  unfold confirmed paid
  induction money x with
  | nil => rfl
  | cons e es ih =>
    simp only [total]
    by_cases a : allowed (text x) x.cut e=true <;> by_cases b : verified v x ds e=true <;>
      simp [a,b] at ih ⊢ <;> omega

theorem documents (v x ds p c n) (yes : recover v x ds p c=some n)
    (e : Item Payment) (m : e ∈ money x) (a : allowed (text x) x.cut e=true) :
    ∃ f ∈ x.requests, f.main.demand=e.what.call ∧
      (∀ r ∈ x.requests, r.main.demand=e.what.call → r=f) ∧
      ∃ u, arrived f=some u ∧ (point u).earlier e.time=true ∧
        examined (folder x ds f u) f v=true := by
  obtain ⟨ok,prop⟩ := (recover_iff ..).mp yes
  obtain ⟨f,mf,call,passed⟩ := ok e m a
  obtain ⟨_,_,_,_,r,_,_,_,_,uniq⟩ := explained _ _ _ _ ((amount ..).mpr prop) e m a
  exact ⟨f,mf,call,fun z mz k => (uniq z mz k).trans (uniq f mf call).symm,passed⟩

end Dogma.Guarantee.Cost.Audit
