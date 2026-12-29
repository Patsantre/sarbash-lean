import Dogma.ActiveBalance



set_option autoImplicit false
namespace Dogma.Plural.Active.FreePayment

def hand (a : FileAt) (i : Key) (t : Moment) (k : Person) : Wire :=
  let f := a.debt.file
  ⟨i,f.deal,t,⟨f.key,debtor a,k,f.object,f.face⟩⟩

def event (a : FileAt) (ls : List Letter) (i : Key) (t : Moment) (k : Person) : Tape :=
  ⟨ls,[hand a i t k]⟩

def Silent (a : FileAt) (ls : List Letter) (t : Moment) :=
  ∀ e ∈ ls, live a (debtor a) (after t) e=false

theorem eligible (a i t k) :
    proper a (hand a i t k) = true ↔ k ∈ a.debt.file.group.holders.ids ∧
      0 < a.debt.file.face := by
  simp [proper,hand,Bond.direct,external,Parties.member_iff,File.route,debtor,Parties.Side.ids]

theorem seen (a ls i t k) (quiet : Silent a ls t) :
    scope a (event a ls i t k) t = ⟨[],[hand a i t k]⟩ := by
  have empty : ls.filter (live a (debtor a) (after t)) = [] := by
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      have u := quiet x (by simp)
      have w := ih (fun j h => quiet j (by simp [h]))
      simp [List.filter,u,w]
  simp [scope,event,Trace.snapshot,empty,hand,Moment.through]

def Opened (a : FileAt) :=
  active a.debt = true ∧ a.debt.file.group.payers.others = [] ∧
  ceiling a.debt (debtor a) a.debt.file.group.holders.one = some a.debt.file.face

theorem reaches (u v a ls i t k) (quiet : Silent a ls t) :
    evaluate u v a (event a ls i t k) t = some ⟨0,[(k,a.debt.file.face)],0⟩ ↔
    Opened a ∧ k ∈ a.debt.file.group.holders.ids := by
  have good : coherent a ⟨[],[hand a i t k]⟩ = true ↔
      Opened a ∧ k ∈ a.debt.file.group.holders.ids ∧ 0 < a.debt.file.face := by
    have e (ps : List Person) : ps.isEmpty=true ↔ ps=[] := by cases ps <;> simp [List.isEmpty]
    simp [coherent,Opened,e,Many.distinct,Trace.ordered,eligible,and_assoc]
  rw [evaluate_iff,seen a ls i t k quiet,←coherent_iff,good]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.1⟩
  · rintro ⟨ok,person⟩
    have pos : 0 < a.debt.file.face :=
      ((JointDuty.determined_iff ..).mp ok.1).1.2.2.2
    refine ⟨⟨ok,person,pos⟩,Moves.step (Or.inl ⟨pos,?_,?_⟩) (.done _)⟩
    · simp [permission,route,target,free,effect]
    · simp [Passive.credit,start,hand]

theorem everyone (u v a ls i t k) (quiet : Silent a ls t)
    (ok : Opened a) (chosen : k ∈ a.debt.file.group.holders.ids) :
    ∀ other ∈ a.debt.file.group.holders.ids,
      Balance.check u v a (event a ls i t k) t other = some .closed := by
  intro other member
  exact (Balance.closed_iff ..).mpr
    ⟨member,_,(reaches u v a ls i t k quiet).mpr ⟨ok,chosen⟩,rfl⟩

theorem avoids (a : FileAt) (e : Letter) (d : Person) (t : Moment)
    (notYet : late a d e.what.creditor e.time=true) :
    live a d t e=false := by simp [live,notYet]

open Trials
theorem parties :
    evaluate .fixed .all (delay [20]) (event (delay [20]) [ask20 4] 3 ⟨10,5⟩ 21) ⟨10,5⟩ =
      some ⟨0,[(21,100)],0⟩ ∧
    evaluate .fixed .all (delay [20]) (event (delay [20]) [ask21 4] 3 ⟨10,5⟩ 20) ⟨10,5⟩ =
      some ⟨100,[],100⟩ ∧
    evaluate .fixed .all (delay [20,21]) (event (delay [20,21]) [ask21 4] 3 ⟨10,5⟩ 20) ⟨10,5⟩ =
      some ⟨0,[(20,100)],0⟩ ∧
    Balance.check .fixed .first base (event base [ask20 6] 3 ⟨10,5⟩ 21) (day 10) 20 =
      some .closed ∧
    evaluate .fixed .all base (event base [ask20 5] 3 ⟨10,5⟩ 21) ⟨10,5⟩ = none ∧
    evaluate .fixed .all base (event base [] 3 ⟨10,5⟩ 22) ⟨10,5⟩ = none := by decide

end Dogma.Plural.Active.FreePayment
