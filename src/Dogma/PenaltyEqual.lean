import Dogma.PenaltyAlone
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Redress.Release.Penalty.Series
open Nature (Suit alive)
open Forfeit
theorem forward (h w n x t) (ok : closes h w n x t=true) :
    fromHistory .exact h w (award h x) [row x] t=some [row x] := by
  obtain ⟨⟨same,cause,_,assign,key,_,date,currency,nt⟩,⟨start,_,pos,age,_⟩,
    ⟨intent,asset,assent,g⟩,live,still,r⟩ := (Penalty.exact ..).mp ok
  have dur : periodSize h (award h x)=n := (Penalty.unique _ _ _ _ _ ok).1.symm
  obtain ⟨reach,paper,deal,forK,src,dst,_,money,len,amt,whenAt,tm,_⟩ := g
  change x.reached=true at reach
  change x.cash.time.through t=true at tm
  have proper : Really (award h x) (row x) := by
    refine ⟨reach,(direct_iff ..).mp ?_⟩
    simp [Bond.direct,award,row,transfer,sanction,Forfeit.debt,episode] at deal forK src dst money amt len ⊢
    exact ⟨⟨⟨⟨⟨deal,forK⟩,src⟩,dst⟩,money.trans (asset.trans currency.symm)⟩,amt.symm ▸ len⟩
  refine (alone ..).mpr ⟨?_,?_,tm,proper,still,paper,whenAt,amt,age⟩
  · have charge := assessed _ _ _ _ _ ok
    have ad := ((Forfeit.paid ..).mp r).choose_spec.2.2.2.1
    have valid : days h n=true := by
      have u := ((period ..).mpr ((Penalty.exact ..).mp ok).2.1)
      simp only [complete,Bool.and_eq_true] at u
      exact u.2
    unfold Assessed
    dsimp only
    rw [dur]
    refine ⟨same,cause,start,pos,valid,ad,rfl,key,charge,?_⟩
    intro e mem _ _
    simp [received,row,reach] at mem
    subst e;exact date
  exact ⟨assign.symm,key,(show h.title.obligation.deal=x.suit.obligation.deal from congrArg Bond.deal same),congrArg Bond.key same,
    congrArg Ground.derived (congrArg Bond.key same),(show h.title.obligation.debtor=x.suit.obligation.debtor from congrArg Bond.debtor same),
    (show h.title.obligation.creditor=x.suit.obligation.creditor from congrArg Bond.creditor same),rfl,currency,intent,asset.trans currency.symm,
    nt,rfl,len,assent,live⟩

theorem reverse (h w x t)
    (ok : fromHistory .exact h w (award h x) [row x] t=some [row x]) :
    closes h w (periodSize h (award h x)) x t=true := by
  obtain ⟨⟨same,cause,k,pos,allDays,_,_,ne,_,_⟩,nm,time,auth,live,paper,sent,amt,age⟩ :=
    (alone ..).mp ok
  obtain ⟨namedK,_,_,_,_,_,_,_,currency,intent,asset,no,_,len,assent,existed⟩ := nm
  obtain ⟨date,_,_,_,_⟩ := spans _ _ _ _ _ _ _ _ ok (.head _)
  have reach : x.reached=true := auth.1
  have through : (row x).time.through t=true := time
  have balanceOk := sameAccount _ _ _ _ _ ((from_iff ..).mp ok).1
    ((found ..).mp ⟨_,((from_iff ..).mp ok).2.1,show row x∈[row x] from .head _⟩).1
    t ((from_iff ..).mp ok).1.2.2.2.2.2.1 (by simp [Moment.through])
  have pay : (transfer (row x)).time.through t=true := time
  have direct := (direct_iff ..).mpr auth.2
  simp only [tape,List.filter_cons,through,if_true,List.filter_nil,received,
    show (row x).what.reached=true from reach,List.map_cons,List.map_nil,balance,
    volume,pay,direct,true_and,Nat.add_zero] at balanceOk
  have units : (transfer (row x)).what.units=(award h x).fine.units := amt
  rw [units] at balanceOk
  have money : receipt h w (periodSize h (award h x)) x t=some ⟨x.terms.count,0,0⟩ := by
    unfold receipt
    rw [if_pos reach]
    have val : settle (award h x).fine.units (award h x).fine.units=⟨x.terms.count,0,0⟩ := by
      simp [settle,award,sanction,debt]
    rw [val] at balanceOk
    exact balanceOk
  apply (Penalty.exact ..).mpr
  have target : h.title.countervalue=.money x.currency := currency
  have subject : x.cash.what.forKey=x.key := auth.2.2.1
  have early : x.suit.due.earlier ⟨h.start,0⟩=true := by
    rw [Moment.before_iff];exact Or.inl (by change x.suit.due.day<h.start;change h.start=x.suit.due.day+1 at k;omega)
  refine ⟨⟨same,cause,early,namedK.symm,ne,subject,date,target,no⟩,
    (period ..).mp ?_,⟨intent,asset.trans currency,assent,?_⟩,existed,live,money⟩
  · have p : periodSize h (award h x)=h.observe.day-x.suit.due.day := rfl
    change h.start=x.suit.due.day+1 at k
    simp only [complete,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨k,by omega⟩,pos⟩,age⟩,allDays⟩
  · obtain ⟨deal,tag,⟨who,other,_,obj,_⟩,_⟩ := auth.2
    exact ⟨reach,paper,deal,tag,who.symm,other.symm,Or.inr ⟨_,asset.trans currency⟩,
      obj.symm.trans asset.symm,len,amt,sent,time,fun h => Bool.noConfusion (no.symm.trans h)⟩

theorem singleCase (h w x t) :
    answer h w x t=true ↔ fromHistory .exact h w (award h x) [row x] t=some [row x] :=
  ⟨forward _ _ _ _ _,reverse _ _ _ _⟩
end Dogma.Redress.Release.Penalty.Series
