import Dogma.BackingAsset
import Dogma.BackingAssent


set_option autoImplicit false
namespace Dogma.Backing.Scope
open Obligations.Security

theorem incentive (q : Request) (i a b)
    (h : q.r.method=.penalty ∨ q.r.method=.earnest) :
    Asset.share q i a b=none ∧ (same q=true → capacity q=some 0) ∧
    q.r.method≠.surety ∧ q.r.method≠.independentGuarantee := by
  have p : Asset.paired q i a b=false := by
    rw [←Bool.not_eq_true,Asset.paired_iff]
    rintro ⟨_,_,_,u,_⟩
    rcases h with e|e <;> simp [e] at u
  refine ⟨by simp [Asset.share,p],?_,?_,?_⟩
  · intro u
    have eq : q.instrument.method=q.r.method := by
      simp only [same,Bool.and_eq_true,beq_iff_eq,and_assoc] at u
      exact u.2.1
    rcases h with e|e <;> simp [capacity,u,available,earmarked,eq,e]
  all_goals rcases h with e|e <;> simp [e]



structure Recognition where
  name : String
  code : Key
  begins : Moment
  confirmed : Evidence
  deriving DecidableEq, Repr

def statutory (x : Recognition) (name : String) (code : Key) (atTime : Moment) :=
  let s := Source.mk (x.name==name && x.code==code && x.begins.through atTime &&
    x.confirmed==Evidence.yes) false false true
  authorized s (.other .law name)

theorem openList (x n k t) :
    statutory x n k t=true ↔ Method.other .law n ∉ methods ∧
    x.name=n ∧ x.code=k ∧ x.begins.through t=true ∧ x.confirmed=.yes := by
  simp [statutory,authorized,methods,and_assoc]

def ordinary (x : Recognition) (n : String) (k : Key) (t : Moment) :=
  Evidence.conclude x.confirmed.options (fun b =>
    statutory {x with confirmed:=.ofOption (some b)} n k t)
theorem considered (x n k t) :
    (ordinary x n k t).allows true=true ↔
      x.confirmed.allows true=true ∧ x.name=n ∧ x.code=k ∧ x.begins.through t=true := by
  simp only [ordinary,Evidence.conclude_iff,Evidence.option_iff,openList]
  constructor
  · rintro ⟨b,h,_,a,c,d,e⟩
    cases b
    · contradiction
    exact ⟨h,a,c,d⟩
  rintro ⟨h,p,q,w⟩
  exact ⟨true,h,by simp [methods],p,q,w,rfl⟩

namespace Tests
open Forms (loanFile)
open Asset (lot rival)
def factor : Recognition := ⟨"factor",981,⟨3,1⟩,.yes⟩
theorem contrast :
    Asset.share (loanFile 10 1 10) 81 (lot 10) rival=some ⟨60,20,0⟩ ∧
    Asset.share (loanFile 10 2 10) 81 (lot 10) rival=some ⟨60,20,0⟩ ∧
    Asset.share (loanFile 10 5 10) 81 (lot 10) rival=none ∧
    Asset.share (loanFile 10 6 30) 81 (lot 30) rival=none ∧
    capacity (loanFile 10 6 30)=some 0 ∧
    ordinary factor "factor" 981 ⟨3,1⟩=.yes ∧
    ordinary factor "sale" 981 ⟨3,1⟩=.no ∧
    ordinary factor "factor" 982 ⟨3,1⟩=.no ∧
    ordinary factor "factor" 981 ⟨3,0⟩=.no ∧
    ordinary {factor with confirmed:=.unknown} "factor" 981 ⟨3,1⟩=.unknown := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Backing.Scope
