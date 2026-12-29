import Dogma.OffsetIsolation
import Dogma.CashAtCut


set_option autoImplicit false
namespace Dogma.Plural.Against.Timeline
open Passive ShareBack
open Contract (Acceptance Deed)

def initialShares (q : Inquiry) (own complete : Evidence) (u : Terms) (xs : List Acceptance) :=
  (equivalent q own u).bind fun f => Fraction.Cash.inspect f complete xs

theorem openShares (q own c u xs z) : initialShares q own c u xs=some z ↔
    ∃ f,equivalent q own u=some f ∧ Fraction.Basis (Fraction.Cash.forActual f xs) ∧
      (∃ n,f.b.file.object=.money n) ∧ c=.yes ∧
      (∀ a∈xs,Fraction.Cash.textInForce f xs a.deed=false ∧ Fraction.Cash.clash f xs a.deed=false) ∧
      (∀ e∈f.steps,Contract.insideTransfer f.b.file f.t e=false) ∧
      z=⟨Fraction.share f,Fraction.othersDue f,Fraction.share f,Fraction.totalBack f⟩ := by
  simp only [initialShares,Option.bind_eq_some,Fraction.Cash.money]

theorem wholeExpense {q own c u xs z} (h : initialShares q own c u xs=some z) :
    own=.yes ∧ c=.yes ∧ (applied q).book.due=0 ∧
    byPerson q.a.via (applied q).book.credits=q.a.loan.file.face ∧
    q.a.via∉z.people ∧
    (∀ p,p∈z.people ↔ p∈q.a.loan.file.group.payers.ids ∧ p≠q.a.via) ∧
    z.ownPart=z.each ∧ z.each=⟨q.a.loan.file.face,q.a.loan.file.group.payers.ids.length⟩ ∧
    z.ownPart.total+z.together.total=q.a.loan.file.face*z.each.count := by
  obtain ⟨f,k,m⟩ := Option.bind_eq_some.mp h
  have a := (initial k).1
  obtain ⟨b,_,w,_,_,e⟩ := (Fraction.Cash.money ..).mp m
  have g := (Fraction.usable ..).mpr b
  simp only [Fraction.readyAt,Fraction.Cash.forActual,Bool.and_eq_true,beq_iff_eq] at g
  unfold report at a
  split at a
  · have paid := g.1.1.2
    rw [Option.some.inj a] at paid
    simp only [single,Bool.and_eq_true,beq_iff_eq] at paid
    have l := (Fraction.Cash.full m).2.2.2.2.1
    obtain ⟨_,_,_,_,_,rfl⟩ := (representation ..).mp k
    refine ⟨g.1.2,w,paid.1.2,paid.2,?_,?_,?_,?_,l⟩
    all_goals simp [e,Fraction.othersDue,Fraction.ids,List.mem_filter,Fraction.share]
  contradiction

def signedExpense (q : Inquiry) (own : Evidence) (d : Deed) (xs : List Acceptance) := do
  if d.payer≠q.a.via then none else
  let f ← equivalent q own (.set (Contract.accord d xs))
  Contract.inside f.b f.t f.steps d xs own

theorem contracted (q own d xs r) : signedExpense q own d xs=some r ↔
    d.payer=q.a.via ∧ ∃ f,equivalent q own (.set (Contract.accord d xs))=some f ∧
      Contract.gate f.b f.t f.steps d xs=true ∧
      calculate f.b d.payer f.t f.steps own (.set (Contract.accord d xs))=some r := by
  by_cases h : d.payer=q.a.via
  · simp only [signedExpense,ne_eq,h,not_true_eq_false,if_false,bind,Option.bind_eq_some,
      Contract.special,true_and]
  · simp [signedExpense,h]
end Dogma.Plural.Against.Timeline
