import Dogma.SameReading
set_option autoImplicit false
namespace Dogma.Repeat.Common
open Life Life.Ledger Mixed Revision Integrated

def Supported (h : History) (q : Plan) (p : Rights) (d k m u : Nat) : Prop :=
  h.pick q.election = some .repeatRegress ∧
  h.cash.fromCreditor+h.cash.fromDebtor = h.actual.paid ∧
  p.regress=true ∧ Realizable h.e.claim.limit p (some .debtor) h.cash ∧
  (q.trigger=.filing1239 → h.e.act=.yes) ∧ Cause h.file q.trigger h.e.claim.limit m ∧
  d=h.e.claim.debtor ∧ k=h.file.creditor ∧ h.returned+u=m

theorem assess_iff (h : History) (q : Plan) (p : Rights) (d k m u : Nat) :
    assess h q p = .due d k m u ↔ Supported h q p d k m u := by
  unfold Supported
  constructor
  · intro a
    unfold assess at a
    split at a
    · rename_i pass
      split at a
      · rename_i chosen
        have ⟨total,reg,paid⟩ := (validPayment _ _ _ chosen).mp pass
        split at a
        · rename_i val step
          have ⟨filing,amount⟩ := (event_iff _ _ _ _ _).mp step
          split at a
          · cases a
            exact ⟨chosen,total,reg,paid,filing,amount,rfl,rfl,by omega⟩
          · contradiction
        · rename_i r err
          split at a
          · subst r
            exact False.elim (errorNotDue _ _ _ _ d k m u err)
          · contradiction
      · split at a <;> contradiction
      · split at a <;> contradiction
      · contradiction
    · contradiction
  · rintro ⟨c,t,r,v,i,x,rfl,rfl,b⟩
    have pass := (validPayment h q.election p c).mpr ⟨t,r,v⟩
    have action := (event_iff h.e.act h.file q.trigger h.e.claim.limit m).mpr ⟨i,x⟩
    simp only [assess,pass,if_true,c,action,if_pos (show h.returned ≤ m by omega)]
    congr 1
    omega

theorem due_iff (h : History) (q : Plan) (w : Facts) (p : Rights) (d k m u : Nat) :
    ⟨w,p,.due d k m u⟩ ∈ rows h q ↔ h.e.act ≠ .conflict ∧ Extends h.e.file w ∧
      MayClaim q.notice w p ∧ Supported h q p d k m u := by rw [rows_iff,assess_iff]

theorem cannotSeparate (h : History) (q : Plan) (w : Facts) (p : Rights)
    (d k m u : Nat) (yes : ⟨w,p,.due d k m u⟩ ∈ rows h q) :
    p.regress=true ∧ p.refund=true ∧ h.cash.fromCreditor=0 ∧
    h.file.received=h.actual.paid ∧ h.actual.paid≤h.e.claim.limit ∧ h.returned+u=m := by
  obtain ⟨_,_,rights,_,paid,reg,alt,_,_,_,_,remain⟩ := (due_iff _ _ _ _ _ _ _ _).mp yes
  have direct := rights.1.mpr (rights.2.mp reg).1
  have both : h.cash.fromCreditor=0 ∧ h.cash.fromDebtor=h.actual.paid ∧
      h.actual.paid≤h.e.claim.limit := by
    rcases alt with a | ⟨_,x,_⟩ | ⟨_,_,n,_,upper,a⟩
    · simp [a] at paid ⊢
      exact ⟨paid,paid ▸ Nat.zero_le _⟩
    · simp at x
    · simp [a] at paid ⊢
      exact ⟨paid,paid ▸ upper⟩
  exact ⟨reg,direct,both.1,both.2.1,both.2.2,remain⟩

structure Result where
  history : History
  comparison : Integrated.FilingStatus
  answers : List Row
  deriving Repr, DecidableEq

def run (z : Integrated.Report) (s : Supplement) (q : Plan) : Except Problem Result := do
  let e ← extract z s
  let h := collect z s e
  return ⟨h,z.filingStatus s.source,rows h q⟩

def check (i : Integrated.Request) (v : Integrated.Policy) (s : Supplement) (q : Plan) :=
  (Integrated.evaluate i v).map fun z => run z s q

theorem check_iff (i : Integrated.Request) (v : Integrated.Policy) (s : Supplement)
    (q : Plan) (a : Result) :
    check i v s q=.ok (.ok a) ↔ ∃ z e, Integrated.Recorded i z ∧ z.passes v=true ∧
      extract z s=.ok e ∧ a.history=collect z s e ∧
      a.comparison=z.filingStatus s.source ∧ a.answers=rows a.history q := by
  constructor
  · intro h
    unfold check at h
    cases b : Integrated.evaluate i v with
    | error => simp [b,Except.map] at h
    | ok z =>
      simp only [b,Except.map,Except.ok.injEq, run, bind, Except.bind,pure,Except.pure] at h
      cases e : extract z s with
      | error => simp [e] at h
      | ok x =>
        simp [e] at h
        subst a
        exact ⟨z,x,(Integrated.graph.mp b).1,(Integrated.graph.mp b).2,e,rfl,rfl,rfl⟩
  · rintro ⟨z,e,f,g,x,y,t,u⟩
    have good := Integrated.graph.mpr (show Integrated.Recorded i z ∧ z.passes v=true from ⟨f,g⟩)
    cases a
    simp only at y t u
    simp [check,good,Except.map,run,bind,Except.bind,pure,Except.pure,x,y,t,u]

end Dogma.Repeat.Common
