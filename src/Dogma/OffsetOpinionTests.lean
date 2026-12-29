import Dogma.OffsetOpinionViews
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Hearing.Opinion.Trials
open Examples
def entry (f : File) : Record :=
  ⟨f.d,f.bornActive,f.bornPassive,f.canPrepay,f.protested,f.prohibited⟩
def full := Facts.mk true false false
def mistake := Facts.mk true false true
def applicable (f := normal) := debit {} (entry f) full (atDay 3)
def other := {normal with d:={normal.d with passive:={normal.d.passive with
  b:={normal.d.passive.b with debtor:=7}}}}
def missingReceipt := {normal with d:={normal.d with notice:={normal.d.notice with
  what:={normal.d.notice.what with received:=none}}}}

theorem three :
    applicable=8 ∧ applicable other=0 ∧
    applicable (swapObjects normal (.money 1) (.money 2))=0 ∧
    applicable (swapObjects normal (.work 1) (.work 1))=0 ∧
    applicable (active (.on (atDay 4)))=0 ∧ applicable (active .missing)=8 ∧
    applicable (active .demand)=8 ∧ applicable (active (.on (atDay 4)) true)=8 ∧
    applicable missingReceipt=0 ∧ applicable {normal with prohibited:=true}=0 ∧
    applicable (record 12 0 12)=0 ∧ applicable (record 12 8 5)=5 := by
  repeat' first | apply And.intro | rfl

def a : Result := ⟨none,some 8,0⟩
def b : Result := ⟨some 12,some 8,0⟩
def c : Result := ⟨some 4,some 0,8⟩
def see (x : Facts) (v := ErrorRule.actual) (f := normal) :=
  read {objection:=v} (entry f) x (atDay 3)
theorem title :
    see ⟨false,false,true⟩=a ∧ see ⟨true,true,true⟩=b ∧
    see mistake=c ∧ see mistake .justifiedBelief=b ∧
    see full .justifiedBelief {normal with protested:=true}=c ∧
    see mistake .justifiedBelief {normal with protested:=true}=b ∧
    see full .actual (record 8 12 8)=⟨some 0,some 4,8⟩ ∧
    see full .actual {normal with bornActive:=atDay 4}=a := by
  repeat' first | apply And.intro | rfl

def inquiry (e : Evidence) : Inquiry := ⟨entry normal,e,.no,.yes⟩
def runAt (e : Evidence) (v := ErrorRule.actual) :=
  survey {objection:=v} (inquiry e) [atDay 2,atDay 3,atDay 4]
def ghost := Facts.mk false false true
theorem tracks :
    runAt .no=[(ghost,[a,a,a])] ∧
    runAt .unknown=[(ghost,[a,a,a]),(mistake,[b,c,c])] ∧
    runAt .conflict=[] ∧
    runAt .unknown .justifiedBelief=[(ghost,[a,a,a]),(mistake,[b,b,b])] ∧
    (mistake,[b,b,c]) ∉ runAt .unknown ∧
    (mistake,[a,c,c]) ∉ runAt .unknown := by
  repeat' first | apply And.intro | rfl | decide

end Dogma.Offset.Hearing.Opinion.Trials
