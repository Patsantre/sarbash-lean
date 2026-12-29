import Dogma.LossReductionFile




set_option autoImplicit false
namespace Dogma.Indemnify.Increase.AwardGap

structure Comparison where
  agreedShortfall : Nat
  judicialCut : Nat
  uncovered : Nat
  deriving Repr, DecidableEq

def compare (loss promised granted : Nat) : Option Comparison :=
  if granted≤promised ∧ promised≤loss then
    some ⟨loss-promised,promised-granted,loss-granted⟩
  else none

theorem split (l n k d) : compare l n k=some d ↔
    k+d.judicialCut=n ∧ n+d.agreedShortfall=l ∧
    d.uncovered=d.agreedShortfall+d.judicialCut := by
  cases d
  simp [compare,Defects.if_result]
  omega

theorem coincide (l n k d) (p : compare l n k=some d) :
    d.uncovered=d.judicialCut ↔ l=n := by
  obtain ⟨_,_,_⟩ := (split ..).mp p
  omega

theorem contractOnly (l n k d) (p : compare l n k=some d) :
    k=n ↔ d.uncovered=d.agreedShortfall := by
  obtain ⟨_,_,_⟩ := (split ..).mp p
  omega



def comparison (f : File) (w : Window) (xs : List Loss)
    (b : Option Ballots.Record) : Option Comparison := do
  let j ← f.act
  let n ← amountAt f w xs b j
  compare (faceAt f w xs j) n j.award

theorem fromDocument (f w xs b d) :
    comparison f w xs b=some d ↔
      ∃ j, f.act=some j ∧ ∃ n, amountAt f w xs b j=some n ∧
        j.award+d.judicialCut=n ∧ n+d.agreedShortfall=faceAt f w xs j ∧
        d.uncovered=d.agreedShortfall+d.judicialCut := by
  simp only [comparison,bind,Option.bind_eq_some,split]

theorem exception (o f w xs b n k) (a : Record.examine .claimant o f w xs b=some (.adjudicated n k))
    (lt : k<n) :
    f.testimony.issue=f.matter.key ∧ f.testimony.actor=f.terms.group.claimant.person ∧
    f.testimony.cause=true ∧ 0<f.testimony.amount ∧ f.testimony.degree=some .deliberate ∧
    ∃ j, f.act=some j ∧ j.award=k ∧
      f.testimony.finding.atTime.through (Redress.Fault.record f.close j.known)=true ∧
      f.testimony.finding.fact=.yes := by
  obtain ⟨j,h,_,_,_,_,_,_,_,_,_,_,_,_,_,p,r⟩ := (Record.reduced _ _ _ _ _ _ _ _ lt).mp a
  simp only [may,intentional] at p
  obtain ⟨c,u,e,m,d,t,y⟩ := p
  rcases u with u|⟨ne,_⟩
  · exact ⟨c,u,e,m,d,j,h,r,t,y⟩
  contradiction

theorem ordinary (o f w xs b n k d)
    (a : Record.examine .claimant o f w xs b=some (.adjudicated n k))
    (g : comparison f w xs b=some d)
    (h : f.testimony.degree≠some .deliberate ∨ f.testimony.cause=false ∨
      f.testimony.actor≠f.terms.group.claimant.person ∨ f.testimony.finding.fact≠.yes) :
    k=n ∧ d.judicialCut=0 ∧ d.uncovered=d.agreedShortfall := by
  obtain ⟨_,size,j,bj,t,r⟩ := validAward _ _ _ _ _ _ _ _ ((Record.award ..).mp a)
  have eq : k=n := by
    by_cases small : k<n
    · obtain ⟨_,p,c,_,z,_,_,_,_,y⟩ := exception _ _ _ _ _ _ _ a small
      rcases h with h|h|h|h <;> simp_all
    omega
  obtain ⟨j',e,n',g',a₁,_,a₂⟩ := (fromDocument ..).mp g
  rw [bj] at e
  cases e
  rw [t] at g'
  cases g'
  exact ⟨eq,by omega,by omega⟩

def onFile (o : Order) (f : File) (w : Window) (xs : List Loss)
    (b : Option Ballots.Record) :=
  match Record.examine .claimant o f w xs b with
  | some (.adjudicated n k) => (comparison f w xs b).map fun d => (n,k,d)
  | _ => none

theorem onFile_iff (o f w xs b n k d) :
    onFile o f w xs b=some (n,k,d) ↔
    Record.examine .claimant o f w xs b=some (.adjudicated n k) ∧
      comparison f w xs b=some d := by
  cases h : Record.examine .claimant o f w xs b with
  | none => simp [onFile,h]
  | some z =>
    cases z <;> cases e : comparison f w xs b <;>
      simp [onFile,h,e,and_assoc]

end Dogma.Indemnify.Increase.AwardGap
