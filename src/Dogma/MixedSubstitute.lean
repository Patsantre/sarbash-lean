import Dogma.MixedWarning
set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Prices
open Injury.Replace (Contract Request alternative supported history test calculate run run_iff)
def claim (v r x n t ys) :=
  if sound x then Opportunity.collect v r (matter x) n t ys else []

theorem relief (v r x n t ys e q z) : (e,q,z)∈claim v r x n t ys ↔
    Sale x ∧ Opportunity.Feasible v r (matter x) e.omission n ∧
    e.breach=false ∧ e.growth=false ∧ q=⟨.neither,false,Opportunity.choice v (matter x) e.omission⟩ ∧
    Money.Admissible (Opportunity.dossier (matter x)) t ys ∧
    let paid := volume (Money.debt (Opportunity.dossier (matter x))) t ys
    z=⟨n,gross x-n-paid,paid-(gross x-n)⟩ := by
  cases h : sound x <;> simp [claim,←replacement,h,Opportunity.money,Opportunity.court,and_assoc]
  all_goals simp [matter,loss]

theorem price (v x n t ys e q z) (h : (e,q,z)∈claim v .limited x n t ys)
    (u : 0<n) :
    informed x=true ∧ delayed x=true ∧ earlier x+n≤gross x ∧ x.reasonable=true ∧
      (v.omitted=.objective ∨ e.omission=true) := by
  obtain ⟨_,⟨_,_,_,_,w,b⟩,_⟩ := (relief ..).mp h
  have k := (power ..).mp (w.resolve_left (by omega))
  have p : n≤avoidable x := b rfl
  rw [avoidable,if_pos k.1] at p
  exact ⟨k.1,k.2.1,by omega,k.2.2.2⟩

def request : Request := ⟨.quotation,.subsequent,.full,.deals,.group⟩
def Also (x : Case) (c : Contract) :=
  c.duty=x.file.breach.debt ∧ c.each=x.original ∧ c.currency=x.receipt.currency ∧
  c.incident=some x.file.breach.event ∧ supported request.reading c=true ∧
  history c x.evaluated x.court=true ∧ test c=true ∧ c.stopped.through x.receipt.agreed=true ∧ c.venue.born=x.born ∧
  c.venue.born.through x.warning.sent=true ∧ (∃ a,c.venue.category=.goods a)

theorem earlierChapter (x c) (a : Sale x) (k : Also x c) :
    run request c x.evaluated x.court (.agreed x.receipt) [] none=
      [⟨x.receipt.qty,0,0,gross x,none⟩] := by
  obtain ⟨_,item,_,_,u,t,y,z,r,s,o,b,j,p,l,m,_,d,g,_⟩ := a
  obtain ⟨e,f,i,_,h,v,q,w,_⟩ := k
  have time := (Injury.Replace.chronology ..).mp v
  have through (x y z : Moment) (a : x.through y=true) (b : y.through z=true) :
      x.through z=true := by simp only [Moment.through_iff] at *;omega
  have event := through _ _ _ d g
  have later := through _ _ _ g time.2.2.2.2.2
  have valid : alternative request.time c x.receipt x.evaluated x.court=true := by
    apply (Injury.Replace.concrete ..).mpr
    simp only [e,i]
    refine ⟨u,t,z,by rwa [z],s,trivial,p,Nat.le_of_eq j,l,m,event,d,later,w,y,o,?_⟩
    simp [o,b,item,Injury.Replace.alike]
  simp only [run,h,v,Bool.and_self,if_true,Injury.Replace.isolated,q,valid]
  simp [request,Injury.Replace.useMarket,calculate,gross,e,f,j]
end Dogma.Redress.Shared.Division.Prices
