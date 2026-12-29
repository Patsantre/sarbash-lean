import Dogma.SecondaryNotice



set_option autoImplicit false
namespace Dogma.Secondary.Triangle.Notice.Attendance
open Means.Instant.Presentation

def submitted (r : Relation) (d : Means.Instant.Presentation.Demand) :=
  additional .citation r d.what.sender d.what.against d.time &&
  d.deal==r.debt.deal && d.what.debt==r.debt.key &&
  r.debt.conduct==.doAct && r.debt.object==.money d.what.currency &&
  decide (0<d.what.amount) && d.uid != d.what.principalCall

def Incoming (r : Relation) (d : Means.Instant.Presentation.Demand) :=
  r.debt.creditor=d.what.sender ∧ r.additional=d.what.against ∧
  Established .citation r d.time ∧ d.deal=r.debt.deal ∧ d.what.debt=r.debt.key ∧
  r.debt.conduct=.doAct ∧ r.debt.object=.money d.what.currency ∧
  0<d.what.amount ∧ d.uid≠d.what.principalCall

theorem incoming (r d) : submitted r d=true ↔ Incoming r d := by
  simp [submitted,Incoming,additional,source_iff,and_assoc]

theorem priorMerits {x r} (h : hearClaim x=some r) :
    submitted x.file.relation x.demand=true := by
  have g := (identity h).2.2.2.1
  obtain ⟨_,_,_,_,c,_,_,_,_,u,_⟩ := ((Prefix.current ..).mp ((hearing ..).mp h).1).1
  obtain ⟨deal,_,_,key,call,cur,n,id,_⟩ := u
  have j : x.demand.uid≠x.demand.what.principalCall := by rw [call];exact id
  simp only [submitted,g,deal,key,c,cur,beq_self_eq_true,decide_eq_true n,bne_iff_ne,
    Bool.and_eq_true,true_and]
  exact j


def atCut (x : Claim) (a : File) (c : Moment) : Option At :=
  let u := seen a c
  let p := relation x u
  if x.demand.time.through c && u.complete==.yes && fits x u &&
      submitted x.file.relation x.demand then
    some ⟨Warning.informed p ⟨c.day,c.pos+1⟩ u.letters,p.suit.isSome,
      Warning.joined p ⟨c.day,c.pos+1⟩ u.joins⟩ else none

theorem factsAt (x a c z) : atCut x a c=some z ↔
    let u := seen a c
    let p := relation x u
    x.demand.time.through c=true ∧ u.complete=.yes ∧ Attributed x u ∧
    Incoming x.file.relation x.demand ∧
    z=⟨Warning.informed p ⟨c.day,c.pos+1⟩ u.letters,p.suit.isSome,
      Warning.joined p ⟨c.day,c.pos+1⟩ u.joins⟩ := by
  simp [atCut,incoming,linked,and_assoc]
  intros;exact eq_comm



def acts (v : Warning.Horizon) (p : Payment) (a : File) :=
  let u := seen a p.cut
  if u.complete==.yes && fits p.x u && Notice.apart p u && Triangle.admissible p &&
      submitted p.x.file.relation p.x.demand then
    Warning.observed v (relation p.x u) p.actual.time p.cut u.letters u.joins
  else none

theorem afterPay (v p a b) : acts v p a=some b ↔
    let u := seen a p.cut
    u.complete=.yes ∧ Attributed p.x u ∧ Notice.apart p u=true ∧ Triangle.Proper p ∧
    Incoming p.x.file.relation p.x.demand ∧
    Warning.observed v (relation p.x u) p.actual.time p.cut u.letters u.joins=some b := by
  unfold acts
  dsimp only
  split
  · rename_i h
    simp [linked,Triangle.paid,incoming,and_assoc] at h
    exact ⟨fun e => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,e⟩,fun b => b.2.2.2.2.2⟩
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,linked,Triangle.paid,incoming,and_assoc] at h
    exact ⟨fun b => by contradiction,fun b =>
      (h ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1⟩).elim⟩

theorem onceHeard {x r} (h : hearClaim x=some r) (a : File) (c : Moment) :
    atCut x a c=progress x a c := by
  simp [atCut,progress,h,priorMerits h]

theorem unchanged {p : Payment} {r} (h : hearClaim p.x=some r) (v : Warning.Horizon) (a : File) :
    acts v p a=completed v p a := by
  simp [acts,completed,h,priorMerits h]

theorem before {p a b} (h : acts .paid p a=some b) :
    let u := seen a p.cut
    let r := relation p.x u
    (b=true ↔
      (∃ e∈u.letters, Warning.Proper r e r.callId r.called p.actual.time) ∧
      ∀ i t,r.suit=some (i,t) → t.earlier p.actual.time=true →
        ∃ e∈u.joins, Warning.Proper r e i t p.actual.time) := by
  obtain ⟨_,_,_,_,_,k⟩ := (afterPay ..).mp h
  rw [← ((Warning.prior ..).mp k).2.2]
  exact Warning.duties_iff ..

end Dogma.Secondary.Triangle.Notice.Attendance
