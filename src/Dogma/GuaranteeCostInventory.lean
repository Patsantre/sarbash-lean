import Dogma.GuaranteeCostAuditTests
set_option autoImplicit false
namespace Dogma.Guarantee.Cost.Audit
open Guarantee.End.Accord (Case text money)
open Guarantee.Review (Appearance selected)
open Guarantee.Ledger (Payment allowed)



theorem eachPaper (v x ds p c n) (yes : recover v x ds p c=some n)
    (e : Item Payment) (m : e ∈ money x) (a : allowed (text x) x.cut e=true)
    (f : Call.Request) (mem : f ∈ x.requests) (key : f.main.demand=e.what.call)
    (b : Call.Annexure) (mb : b ∈ f.main.annexes) :
    b.conforms=some true ∧ ∃ s ∈ ds, s.guarantee=f.main.guarantee ∧ s.filedWith=true ∧
      s.demand=e.what.call ∧ s.exhibit=b.kind ∧ s.form=true ∧ s.contents=true ∧
      s.particulars=true ∧ s.dated≤f.main.sent.day ∧ ∀ d, x.dispatch.since=some d → d≤s.dated := by
  obtain ⟨r,_,_,unique,u,_,_,ok⟩ := documents _ _ _ _ _ _ yes e m a
  have eq := unique f mem key
  subst r
  obtain ⟨present,one⟩ :=
    (Review.Numbered.all_iff ..).mp ((examined_iff ..).mp ok).2.2 b mb
  obtain ⟨s,ms,kind,id,_,form,content,details,time,date⟩ :=
    Review.Numbered.individual _ _ _ _ one 0 one.1
  simp [selected,key,and_assoc] at kind
  exact ⟨present,s,ms,kind.1,kind.2.1,kind.2.2,id,form,content,details,time,date⟩

theorem demandFirst (v x ds p c n) (yes : recover v x ds p c=some n) :
    recover .demand x ds p c=some n := by
  obtain ⟨checked,rest⟩ := (recover_iff ..).mp yes
  refine (recover_iff ..).mpr ⟨?_,rest⟩
  intro e m a
  obtain ⟨f,mem,k,u,h,d,t⟩ := checked e m a
  obtain ⟨_,a,b⟩ := (examined_iff ..).mp t
  exact ⟨f,mem,k,u,h,d,(examined_iff ..).mpr ⟨a,a,b⟩⟩

namespace Tests
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
open Cost.Trials (book usual e)
def withNote : Case := {book with requests:=[Unified.record (some true) false],history:=[e]}
def issue : Appearance := {Review.old with issuedWith:=true,filedWith:=false,demand:=99}
theorem dated :
    answer withNote [stamp 8 9]=(50,0,50,none) ∧
    answer withNote [stamp 8 9,note 8 13]=(50,0,50,none) ∧
    answer withNote [stamp 8 9,note 17 9]=(50,0,50,none) ∧
    answer withNote [stamp 8 9,note 8 9]=(50,50,0,some 50) ∧
    answer withNote [stamp 8 9,{note 8 9 with actual:=some false}]=(50,50,0,some 50) ∧
    answer both [stamp 8 9,note 8 9,stamp 17 9,note 17 13]=(81,50,31,none) ∧
    recover .issued both [issue] usual 1=none ∧
    recover .issued both [issue,stamp 8 9,note 8 9,stamp 17 9] usual 1=none ∧
    recover .issued both [issue,stamp 8 9,note 8 9,stamp 17 9,note 17 9] usual 1=some 81 := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Guarantee.Cost.Audit
