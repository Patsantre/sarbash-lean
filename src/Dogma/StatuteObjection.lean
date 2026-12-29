import Dogma.StatuteInterest
set_option autoImplicit false
namespace Dogma.Cession.InterestShare.Law
open Mail Defence





def calendar (d : Docket) : File :=
  ⟨d.original,d.box,d.earlier,d.move,⟨d.move.old,d.move.next,false,false,0⟩,
    {},⟨false,false,0,⟨false,false⟩,none,⟨false,false⟩⟩,d.later⟩

theorem noSale (d) : openBook (calendar d) = none := by
  cases e : openBook (calendar d) with
  | none => rfl
  | some z =>
    obtain ⟨_,_,a,_,ok,_⟩ := (openBook_iff ..).mp e
    have bad := ok.2.2.2.2.2.1
    simp [calendar,Trigger] at bad

def project (f : File) (source : Option Share) (v : Terms) (q : Query) :
    Option Answer := do
  if !(checks f v q) then none else
  let s ← source
  let b ← point f s q.period
  let n ← point f s q.submitted
  if knownPast v s b then some (make f s v q b n) else none

theorem agreement (f v q) :
    project f (openBook f) v q = InterestShare.evaluate f v q := rfl

theorem ignoreSale (f source v q b p u) :
    project {f with bargain:=b,facts:=p,limits:=u} source v q = project f source v q := rfl

def decideFor (d : Docket) (v : Terms) (q : Query) :=
  project (calendar d) (title d) v q

theorem compare (d : Docket) (v q) (f : File)
    (o : f.original=d.original) (x : f.box=d.box) (e : f.earlier=d.earlier)
    (m : f.move=d.move) (l : f.later=d.later)
    (u : openBook f=title d) :
    InterestShare.evaluate f v q=decideFor d v q := by
  rw [←agreement,u]
  obtain ⟨a,b,c,w,t,g,k,j⟩ := f
  change a=d.original at o
  change b=d.box at x
  change c=d.earlier at e
  change w=d.move at m
  change j=d.later at l
  subst a b c w j
  rfl

def Opinion (d : Docket) (v : Terms) (q : Query) (a : Answer) :=
  let f := calendar d
  Valid f v q ∧ Recorded d a.share ∧ At f a.share q.period a.thenBase ∧
  At f a.share q.submitted a.now ∧
  (a.thenBase.intervening=0 ∨ a.share.prior.b.units=0 ∨ ∃ i, v.past=some i) ∧
  Results f v q a

theorem decideFor_iff (d v q a) : decideFor d v q=some a ↔ Opinion d v q a := by
  have past (s b) : knownPast v s b=true ↔
      b.intervening=0 ∨ s.prior.b.units=0 ∨ ∃ i, v.past=some i := by
    cases e : v.past <;> simp [knownPast,e,or_assoc]
  simp only [decideFor,project,Bool.not_eq_true',Bool.eq_false_iff,ite_not,guard_some,
    Option.bind_eq_bind,Option.bind_eq_some,Option.some.injEq,checks_iff,
    title_iff,point_iff,past,Opinion,←make_iff]
  constructor
  · rintro ⟨h,s,hs,b,hb,n,hn,k,rfl⟩
    exact ⟨h,hs,hb,hn,k,rfl⟩
  · rintro ⟨h,hs,hb,hn,k,r⟩
    exact ⟨h,_,hs,_,hb,_,hn,k,r⟩

theorem noResult (d v q) :
    decideFor d v q=none ↔ ∀ a, ¬Opinion d v q a := by
  simp only [←decideFor_iff]
  cases decideFor d v q <;> simp

theorem caseParts {d v q a} (e : decideFor d v q=some a) :
    a.share.acquired.b.units=d.receipt.delivery.what.units ∧
    a.share.acquired.b.creditor=d.person ∧
    a.thenBase.total+a.thenBase.paid=d.original.b.units ∧
    a.now.total+a.now.paid=d.original.b.units := by
  obtain ⟨_,u,h,t,_⟩ := (decideFor_iff ..).mp e
  obtain ⟨i,j,_⟩ := exactParts ((title_iff ..).mpr u)
  exact ⟨i,j,conserve _ _ _ _ h,conserve _ _ _ _ t⟩

end Dogma.Cession.InterestShare.Law
