import Dogma.MovedAccrual
import Dogma.CessionSilent

set_option autoImplicit false

namespace Dogma.Cession.MovedAccrual
open InterestShare

theorem Slice.opened {x h t z} (a : Slice x h t z) :
    openBook x.file = some z.account.share :=
  (openBook_iff ..).mpr a.history.2.1

theorem Slice.parties {x h t z} (a : Slice x h t z) :
    Matches x.file.original x.file.move := by
  obtain ⟨_,only,u,r,e,_⟩ := a.history.2.1
  have same := sameRightAfter _ _ _ _ ((Mail.checked ..).mp r).2
    (fun y j => only y (List.mem_filter.mp j).1)
  have m := e.2.2.1
  rw [same] at m
  exact m



theorem Slice.balances {x h t z} (a : Slice x h t z) :
    z.account.thenBase.total + z.account.thenBase.paid = x.file.original.b.units ∧
    z.account.now.total + z.account.now.paid = x.file.original.b.units ∧
    (∃ u, Mail.review x.file.original x.file.box t (record x.file) = some u ∧
      u.current.b.units = z.account.thenBase.total) ∧
    (∃ u, Mail.review x.file.original x.file.box h.submitted (record x.file) = some u ∧
      u.current = {z.account.share.acquired with
        b:={z.account.share.acquired.b with units:=z.account.now.total}}) := by
  obtain ⟨v,_,p,n,_⟩ := a.history
  obtain ⟨u,ru,eu,_⟩ := replayFull _ _ _ _ a.opened a.qualified.single a.whole p
  obtain ⟨w,rw,_,_,f⟩ := replayFull _ _ _ _ a.opened a.qualified.single a.whole n
  exact ⟨conserve _ _ _ _ p,conserve _ _ _ _ n,⟨u,ru,eu⟩,w,rw,(f v.1).2.2⟩

theorem Slice.atMove {x h z} (a : Slice x h x.file.move.date z) :
    z.account.thenBase.total = z.account.share.acquired.b.units ∧
    z.account.thenBase.total = x.file.bargain.quantity ∧ 0 < z.account.thenBase.total := by
  have d : x.file.move.date.through x.file.move.date = true := by simp [Moment.through]
  have p := a.history.2.2.1
  have g := afterMove _ _ _ _ a.opened p d
  obtain ⟨k,s⟩ := beforeMove _ _ _ _ a.opened p d
  obtain ⟨_,_,_,u,pos,_⟩ := opening _ _ a.opened
  simp only [Base.total,k,s,g,a.whole,Nat.zero_add,Nat.add_zero]
  exact ⟨True.intro,u,pos⟩



def stated (n : Nat) : Option Nat := if n = 0 then none else some n

def feeLink (x : Loan) (z : Panel) :=
  link x .creditInterest x.price x.issued (stated z.useFee.units)

def sureLink (x : Loan) (z : Panel) :=
  link x .guaranty x.security x.issued (stated z.cover.units)

def lateLink (x : Loan) (z : Panel) :=
  link x x.remedy.kind x.liability x.file.move.date (some z.sanction.units)

def stock (x : Loan) (z : Panel) :=
  feeLink x z :: sureLink x z ::
    (if 0 < z.sanction.units then [lateLink x z] else [])

def event (x : Loan) : Event :=
  ⟨x.file.move,.agreement x.file.bargain,some x.file.move.date⟩

def moved (x : Loan) (z : Panel) :=
  Bundle.attached .together x.file.move (stock x z)

def main (x : Loan) (z : Panel) :=
  Bundle.linkedRight z.account.share.acquired (moved x z)

theorem live {x h t z} (a : Slice x h t z) (s : Bundle.Satellite) (j : s ∈ stock x z) :
    Bundle.Attached x.file.move s := by
  obtain ⟨d,k,_,o,_⟩ := a.parties
  have since := a.qualified.issued
  have one (w c n) (v : Moment) (ok : v.through x.file.move.date = true) :
      Bundle.Attached x.file.move (link x w c v n) :=
    ⟨d,k,o,ok,by simp [link],rfl⟩
  simp only [stock,List.mem_cons] at j
  rcases j with rfl|rfl|rest
  · exact one _ _ _ _ since
  · exact one _ _ _ _ since
  split at rest
  · simp at rest
    subst s
    exact one _ _ _ _ (by simp [Moment.through])
  · contradiction

theorem separate {x h t z} (a : Slice x h t z) :
    Many.Distinct (x.file.original.b.key :: (stock x z).map (·.term.key)) := by
  have sep := a.qualified.separate
  by_cases b : 0 < z.sanction.units
  · simpa [stock,b,keys,feeLink,sureLink,lateLink,link] using sep
  · simp [stock,b,feeLink,sureLink,link]
    simp [keys,← Many.distinct_iff,Many.distinct] at sep ⊢
    exact ⟨⟨sep.1.1,sep.1.2.1⟩,sep.2.1.1⟩

theorem explained {x h t z} (a : Slice x h t z) :
    Bundle.linkedRight x.file.original ((stock x z).filter (Bundle.present x.file.move)) =
    x.file.original := by
  have fp := (Bundle.present_iff ..).mpr (live a (feeLink x z) (.head _))
  have gp := (Bundle.present_iff ..).mpr (live a (sureLink x z) (.tail _ (.head _)))
  let ys := (stock x z).filter (Bundle.present x.file.move)
  have sec : Bundle.pointer Bundle.secures ys x.file.original.terms.security =
      x.file.original.terms.security := by
    rw [a.qualified.security,Bundle.pointer_iff]
    exact ⟨rfl,sureLink x z,List.mem_filter.mpr ⟨.tail _ (.head _),gp⟩,rfl,rfl⟩
  have fee : Bundle.pointer Bundle.earns ys x.file.original.terms.interestTerms =
      x.file.original.terms.interestTerms := by
    rw [a.qualified.price,Bundle.pointer_iff]
    exact ⟨rfl,feeLink x z,List.mem_filter.mpr ⟨.head _,fp⟩,rfl,rfl⟩
  change Bundle.linkedRight _ ys = _
  unfold Bundle.linkedRight
  rw [sec,fee]



def Passed (x : Loan) (z : Panel) (b : Right) (ys : List Bundle.Satellite) :=
  ∃ u, Mail.review x.file.original x.file.box x.file.move.date x.file.earlier = some u ∧
    Bundle.checked true u.current (event x) x.file.move.date true .together
      (stock x z) = some (b,ys)

theorem bundle_iff {x h z} (a : Slice x h x.file.move.date z) (b ys) :
    Passed x z b ys ↔ main x z = b ∧ moved x z = ys := by
  obtain ⟨_,only,u,r,_,title⟩ := a.history.2.1
  have same := sameRightAfter _ _ _ _ ((Mail.checked ..).mp r).2
    (fun y j => only y (List.mem_filter.mp j).1)
  have step := ((Votes.title_iff ..).mp title).2.2
  have checked : Bundle.checked true u.current (event x) x.file.move.date true .together
      (stock x z) = some (main x z,moved x z) := by
    refine (Bundle.checked_iff ..).mpr ⟨rfl,?_,(Bundle.whole_iff ..).mpr
      ⟨_,step,a.whole,?_,rfl,rfl⟩⟩
    · rw [same]
      have e := explained a
      exact congrArg (fun y : Right => {y with b:={y.b with units:=u.current.b.units}}) e
    · rw [same]; exact separate a
  constructor
  · rintro ⟨v,g,w⟩
    obtain rfl := Option.some.inj (g.symm.trans r)
    exact Prod.mk.inj (Option.some.inj (checked.symm.trans w))
  · rintro ⟨rfl,rfl⟩
    exact ⟨u,r,checked⟩

structure Result where
  transfer : Panel
  period : Panel
  acquired : Right
  companions : List Bundle.Satellite
  deriving Repr, DecidableEq

def evaluate (x : Loan) (h : Hearing) (t : Moment) : Option Result := do
  let z ← inspectAt x h x.file.move.date
  let p ← inspectAt x h t
  return ⟨z,p,main x z,moved x z⟩

def Allowed (x : Loan) (h : Hearing) (t : Moment) (r : Result) :=
  Slice x h x.file.move.date r.transfer ∧ Slice x h t r.period ∧
  Passed x r.transfer r.acquired r.companions

theorem evaluate_iff (x h t r) : evaluate x h t = some r ↔ Allowed x h t r := by
  cases r with
  | mk a p b ys =>
    simp only [evaluate,bind,Option.bind_eq_some,inspect_iff,pure,Option.some.injEq,
      Result.mk.injEq,Allowed]
    constructor
    · rintro ⟨_,u,_,v,rfl,rfl,rfl,rfl⟩
      exact ⟨u,v,(bundle_iff u ..).mpr ⟨rfl,rfl⟩⟩
    · rintro ⟨u,v,e⟩
      exact ⟨_,u,_,v,rfl,rfl,(bundle_iff u ..).mp e⟩


theorem Entitled.holders {m c k p r} (e : Entitled m c k p r) (ne : m.old ≠ m.next) :
    (r.holder = m.next ↔ Bundle.Default .together c) ∧
    (r.holder = m.old ↔ ¬Bundle.Default .together c) := by
  rcases e.2.2.2 with ⟨g,h⟩|⟨g,h⟩ <;> simp [h,g,ne,Ne.symm ne]

theorem Slice.owners {x h t z} (a : Slice x h t z) :
    (z.useFee.holder = x.file.move.next ↔ Bundle.Default .together x.price) ∧
    (z.sanction.holder = x.file.move.next ↔ Bundle.Default .together x.liability) ∧
    (z.cover.holder = x.file.move.next ↔ Bundle.Default .together x.security) := by
  obtain ⟨_,_,_,f,s,c⟩ := a.figures
  have ne := (opening _ _ a.opened).2.2.1
  exact ⟨(f.holders ne).1,(s.holders ne).1,(c.holders ne).1⟩

def toBuyer (x : Loan) (s : Bundle.Satellite) := {s with holder:=x.file.move.next}



theorem members {x h t r} (a : Allowed x h t r) (y : Bundle.Satellite) :
    let z := r.transfer
    let b := x.file.move.next
    y ∈ r.companions ↔
      (z.useFee.holder=b ∧ toBuyer x (feeLink x z)=y) ∨
      (z.cover.holder=b ∧ toBuyer x (sureLink x z)=y) ∨
      (0 < z.sanction.units ∧ z.sanction.holder=b ∧ toBuyer x (lateLink x z)=y) := by
  obtain ⟨u,_,w⟩ := a
  obtain ⟨_,eq⟩ := (bundle_iff u ..).mp w
  obtain ⟨f,s,c⟩ := u.owners
  dsimp only
  rw [← eq,moved,Bundle.follows,f,s,c]
  constructor
  · rintro ⟨z,j,_,g,d⟩
    simp only [stock,List.mem_cons] at j
    rcases j with rfl|rfl|j
    · exact Or.inl ⟨g,d⟩
    · exact Or.inr (Or.inl ⟨g,d⟩)
    split at j
    · next b =>
      simp at j; subst z
      exact Or.inr (Or.inr ⟨b,g,d⟩)
    · contradiction
  · rintro (⟨g,e⟩|⟨g,e⟩|⟨b,g,e⟩)
    · exact ⟨feeLink x r.transfer,.head _,live u _ (.head _),g,e⟩
    · exact ⟨sureLink x r.transfer,.tail _ (.head _),live u _ (.tail _ (.head _)),g,e⟩
    · have j : lateLink x r.transfer ∈ stock x r.transfer := by simp [stock,b]
      exact ⟨_,j,live u _ j,g,e⟩

theorem principal {x h t r} (a : Allowed x h t r) :
    r.acquired.b = {x.file.original.b with
      creditor:=x.file.move.next, units:=r.transfer.account.thenBase.total} ∧
    r.acquired.terms.due = x.file.original.terms.due ∧
    r.transfer.account.share = r.period.account.share ∧
    r.transfer.account.now = r.period.account.now := by
  obtain ⟨u,v,w⟩ := a
  have p := Option.some.inj (u.opened.symm.trans v.opened)
  have d := (point_iff ..).mpr v.history.2.2.2.1
  rw [← p] at d
  have same := Option.some.inj (((point_iff ..).mpr u.history.2.2.2.1).symm.trans d)
  obtain ⟨b,_⟩ := (bundle_iff u ..).mp w
  obtain ⟨_,only,i,g,_,title⟩ := u.history.2.1
  have orig := sameRightAfter _ _ _ _ ((Mail.checked ..).mp g).2
    (fun y j => only y (List.mem_filter.mp j).1)
  obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := ((Votes.title_iff ..).mp title).2.2
  refine ⟨?_,?_,p,same⟩
  · rw [← b,u.atMove.1]
    change r.transfer.account.share.acquired.b = _
    rw [eq,orig]; rfl
  · rw [← b]
    exact congrArg (fun a => a.due) (sameTerms _ _ u.opened).1



theorem pointers {x h t r} (a : Allowed x h t r) :
    (r.acquired.terms.interestTerms = some x.price.key ↔
      r.transfer.useFee.holder = x.file.move.next) ∧
    (r.acquired.terms.security = some x.security.key ↔
      r.transfer.cover.holder = x.file.move.next) ∧
    (r.transfer.useFee.holder ≠ x.file.move.next → r.acquired.terms.interestTerms = none) ∧
    (r.transfer.cover.holder ≠ x.file.move.next → r.acquired.terms.security = none) := by
  have m := members a
  have u := a.1
  obtain ⟨b,ys⟩ := (bundle_iff u ..).mp a.2.2
  have shape : r.acquired = Bundle.linkedRight r.transfer.account.share.acquired r.companions :=
    by rw [← b,← ys]; rfl
  have d := u.qualified.separate
  simp [keys,← Many.distinct_iff,Many.distinct] at d
  have f := d.2.1.1
  have g := d.2.1.2
  have j := d.2.2
  have terms := (sameTerms _ _ u.opened).1
  have i : r.acquired.terms.interestTerms =
      Bundle.pointer Bundle.earns r.companions (some x.price.key) := by
    rw [shape]; simp only [Bundle.linkedRight,terms,u.qualified.price]
  have s : r.acquired.terms.security =
      Bundle.pointer Bundle.secures r.companions (some x.security.key) := by
    rw [shape]; simp only [Bundle.linkedRight,terms,u.qualified.security]
  have price (k) : r.acquired.terms.interestTerms = some k ↔
      x.price.key = k ∧ r.transfer.useFee.holder = x.file.move.next := by
    rw [i,Bundle.pointer_iff,Option.some.injEq]
    apply and_congr_right; rintro rfl
    constructor
    · rintro ⟨y,a',eq,_⟩
      rcases (m y).mp a' with ⟨z,_⟩|⟨_,rfl⟩|⟨_,_,rfl⟩
      · exact z
      · exact False.elim (f eq.symm)
      · exact False.elim (g eq.symm)
    · intro q
      exact ⟨_,(m _).mpr (.inl ⟨q,rfl⟩),rfl,rfl⟩
  have secure (k) : r.acquired.terms.security = some k ↔
      x.security.key = k ∧ r.transfer.cover.holder = x.file.move.next := by
    rw [s,Bundle.pointer_iff,Option.some.injEq]
    apply and_congr_right; rintro rfl
    constructor
    · rintro ⟨y,a',eq,_⟩
      rcases (m y).mp a' with ⟨_,rfl⟩|⟨z,_⟩|⟨_,_,rfl⟩
      · exact False.elim (f eq)
      · exact z
      · exact False.elim (j eq.symm)
    · intro q
      exact ⟨_,(m _).mpr (.inr (.inl ⟨q,rfl⟩)),rfl,rfl⟩
  refine ⟨by simp [price],by simp [secure],?_,?_⟩
  · intro n
    cases e : r.acquired.terms.interestTerms with
    | none => rfl
    | some k => exact False.elim (n ((price k).mp e).2)
  · intro n
    cases e : r.acquired.terms.security with
    | none => rfl
    | some k => exact False.elim (n ((secure k).mp e).2)





def prepare (q : Sole.Reference) (r : Right) (b : Mail.Box)
    (before : List (Item Mail.Action)) (after : List (Item Delivery))
    (facts : Votes.Facts) (limits : Ban.Situation) : Option InterestShare.File := do
  if q.amount.isSome then none else
  let u ← Mail.review r b q.atDate before
  return ⟨r,b,before,(Sole.transfer q u.current).move,
    ⟨q.seller,q.buyer,q.agreed,q.accepted,u.current.b.units⟩,facts,limits,
    after.map fun p => ⟨p.uid,p.deal,p.time,.sold,p.what⟩⟩

theorem prepared {q r b before after facts limits f}
    (ok : prepare q r b before after facts limits = some f) :
    q.amount = none ∧ ∃ u, Mail.review r b q.atDate before = some u ∧
      f.bargain.quantity + u.toHolder + u.toOthers = r.b.units ∧
      (Event.mk f.move (.agreement f.bargain) (some f.move.date)) = Sole.transfer q u.current := by
  simp only [prepare,bind,Option.bind_eq_some,pure] at ok
  cases e : q.amount with
  | some n => simp [e] at ok
  | none =>
    simp [e] at ok
    obtain ⟨u,g,rfl⟩ := ok
    exact ⟨rfl,_,g,(Mail.no_duplicate _ _ _ _ _ g).1,by simp [Sole.transfer,e]⟩

def reference (x : Loan) : Sole.Reference :=
  let m := x.file.move
  ⟨m.deal,m.old,m.next,x.file.bargain.willGive,x.file.bargain.willTake,m.date,m.id,none⟩



theorem silent {x h t r} (a : Allowed x h t r) :
    ∃ u, Mail.review x.file.original x.file.box x.file.move.date x.file.earlier = some u ∧
      Silent.assign (reference x) true true [u.current] .together (stock x r.transfer) =
        some (r.acquired,r.companions) := by
  obtain ⟨tr,_,⟨u,g,w⟩⟩ := a
  obtain ⟨_,only,v,gv,e,_⟩ := tr.history.2.1
  obtain rfl := Option.some.inj (gv.symm.trans g)
  have orig := sameRightAfter _ _ _ _ ((Mail.checked ..).mp g).2
    (fun y j => only y (List.mem_filter.mp j).1)
  obtain ⟨_,_,_,q,_,_,s,gs,units,_⟩ := opening _ _ tr.opened
  obtain rfl := Option.some.inj (gs.symm.trans g)
  rw [tr.whole,Nat.zero_add,q] at units
  obtain ⟨d,k,l,_⟩ := e.2.2.1
  obtain ⟨f,y,_,_⟩ := e.2.2.2.2.2.1
  have one : Sole.unique (reference x) [s.current] = some s.current := by
    rw [Sole.unique_iff]
    simp [Sole.listFor,reference,d]
  have bas : s.current.b.basis = .agreement := by rw [orig]; exact tr.qualified.contract
  have cash := (Foreign.cashBond_iff ..).mpr ⟨e.1,e.2.1⟩
  have eq : Sole.transfer (reference x) s.current = event x := by
    have agree : Bargain.mk x.file.move.old x.file.move.next x.file.bargain.willGive
        x.file.bargain.willTake s.current.b.units = x.file.bargain := by
      rw [← f,← y,← units]
    simp only [Sole.transfer,reference,event,Option.getD,k,l,agree]
  refine ⟨_,g,?_⟩
  simp only [Silent.assign,one,Option.some_bind,bas,cash,eq]
  exact w

end Dogma.Cession.MovedAccrual
