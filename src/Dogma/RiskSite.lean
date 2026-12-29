import Dogma.RiskPartialTitle



set_option autoImplicit false
namespace Dogma.Indemnify.Title.Site
structure Contract where
  main : Bond
  sub : Bond
  area : Key
  equipment : Key
  areaAtLoss : Key
  owner : Person
  whenDamaged : Moment
  wrongdoer : Person
  born : Moment
  right : Cession.Right
  record : Act
  deriving Repr, DecidableEq

def connection (f : File) (k : Contract) :=
  k.main.basis==Ground.agreement && k.sub.basis==Ground.agreement &&
  k.main.conduct==Mode.doAct && k.sub.conduct==Mode.doAct &&
  k.main.object==Object.work k.area && k.sub.object==Object.work k.area &&
  k.main.key != k.sub.key && k.main.key==k.sub.source &&
  k.main.debtor==provider f && k.main.creditor != k.main.debtor &&
  k.main.creditor != victim f && k.sub.deal==f.terms.contract && k.sub.key==f.terms.main &&
  k.sub.debtor==victim f && k.sub.creditor==provider f &&
  f.terms.risk==Risk.damage k.equipment && f.terms.target==k.owner &&
  k.owner==victim f && k.areaAtLoss==k.area && k.whenDamaged==f.cause.date &&
  k.wrongdoer==k.record.actor && k.right==f.original &&
  f.damage.since.through k.born && k.born.through f.original.terms.due

def valid (f : File) (k : Contract) (w : Window) (xs : List (Item Delivery)) :=
  connection f k &&
  (seen w xs).all fun x =>
    addressee f f.damage.gross x==Side.unrelated || k.born.through x.time

def shift (f k p w es e) :=
  if valid f k w (es++[e]) then Partial.last f k.record p w es e else none

theorem exact (f k p w es e z) :
    shift f k p w es e=some z ↔ valid f k w (es++[e])=true ∧
      Partial.Transition f k.record p w es e z := by
  rw [shift,Defects.if_result,Partial.changed]

theorem triangle (f k p w es e z) (h : shift f k p w es e=some z) :
    k.main.debtor=provider f ∧ k.sub.creditor=provider f ∧ k.sub.debtor=victim f ∧
      k.owner=victim f ∧ k.areaAtLoss=k.area ∧ k.right=f.original ∧
      k.wrongdoer=f.original.b.debtor ∧ k.wrongdoer≠victim f ∧ k.wrongdoer≠provider f ∧
      k.born.through e.time=true ∧ z.acquired.b.debtor=k.wrongdoer ∧
      z.acquired.b.creditor=provider f ∧ z.acquired.terms=f.original.terms := by
  obtain ⟨v,n,_,a,t,sc,_,_,y,l,_,_,_,r,_⟩ := (exact ..).mp h
  simp only [valid,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at v
  obtain ⟨q,as⟩ := v
  have inList : e ∈ seen w (es++[e]) := List.mem_filter.mpr
    ⟨List.mem_append_of_mem_right _ (List.mem_cons_self ..),t⟩
  have side : addressee f f.damage.gross e=.coverage := (route ..).mpr ⟨l,by
    rw [← direct_iff] at y ⊢; exact y⟩
  have early : k.born.through e.time=true := by simpa [side] using as e inList
  simp only [Partial.admitted,Bool.and_eq_true,and_assoc] at a
  obtain ⟨_,origin,_⟩ := (refers_iff ..).mp a.1
  obtain ⟨_,d,g,_⟩ := (identity ..).mp sc
  simp only [connection,Bool.and_eq_true,beq_iff_eq,and_assoc] at q
  obtain ⟨_,_,_,_,_,_,_,_,i,_,_,_,_,j,m,_,_,o,s,_,b,rr,_⟩ := q
  have actor := b.trans origin
  refine ⟨i,m,j,o,s,rr,actor,by rwa [actor],by rwa [actor],early,?_,?_,?_⟩ <;>
    simp [r,prior,source,actor]
end Dogma.Indemnify.Title.Site
