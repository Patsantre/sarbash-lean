import Dogma.SecondaryPartRight
set_option autoImplicit false
namespace Dogma.Secondary.Triangle.PartCall
open Opposition

theorem full {p f} (h : ledger p p.x.file.relation.debt.units=some f)
    (r : Warning.defaultRoute p.x.file.relation.basis=.recourse) :
    range p=some ⟨f.used,f.used⟩ := by
  obtain ⟨a,_,s,y,k,rfl⟩ := (closed ..).mp h
  obtain ⟨_,_,_,t,_⟩ := bound ((hearing ..).mpr y)
  apply (returned ..).mpr
  refine ⟨a,r,s,y,?_⟩
  simp only [allocation,span,compute,previously,initial,Span.mk.injEq]
  omega

theorem agreement {p f} (h : ledger p p.x.file.relation.debt.units=some f)
    (r : Warning.defaultRoute p.x.file.relation.basis=.recourse)
    (v : Warning.Horizon) (a : Notice.File) (q : Opposition.Request) (m : Objection) :
    assess v p a q m=(ask v p a q m).map
      (fun e => Assessment.mk ⟨f.used,f.used⟩ .yes e) := by
  have g := full h r
  cases u : respond v p a f.used q m with
  | none => simp [assess,ask,g,h,rule,u]
  | some e =>
    obtain ⟨_,⟨_,_,_,s,w,_⟩,_⟩ := (withinRule ..).mp u
    have c : coverage ⟨f.used,f.used⟩ q.bill.what.amount=.yes := by
      simp [coverage,Evidence.conclude,s,w]
    simp [assess,ask,g,h,u,rule,c]

theorem specific {v p a q m r} (h : assess v p a q m=some r) (k : Nat)
    (u : r.amounts.least≤k) (w : k≤r.amounts.most) (e : q.bill.what.amount≤k) :
    0<k ∧ k≤p.actual.what.units ∧ k≤p.x.demand.what.amount ∧
    q.bill.what.debtor=m.holder ∧ q.bill.what.paid=p.actual.uid ∧
    chosen v p a q m k=some (title p k,r.ifSupported) := by
  obtain ⟨l,j,_⟩ := (ordered ..).mp h
  obtain ⟨_,⟨_,_,b,s,_⟩,⟨x,_⟩,_⟩ := (withinRule ..).mp j
  obtain ⟨_,_,o,i,_⟩ := debt l
  refine ⟨Nat.lt_of_lt_of_le s e,Nat.le_trans w i,Nat.le_trans w o,?_,?_,
    (allAmounts h k).mpr ⟨u,w,e⟩⟩
  · rw [b];exact x.symm
  · rw [b];rfl

end Dogma.Secondary.Triangle.PartCall
