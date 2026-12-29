import Dogma.PluralDemand
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace Dogma.Plural.External
open Active




theorem single (x d k w n)
    (a : valid x=true) (p : ticks x.c d k=some n) (s : entries x d k=[w])
    (h : 0<n) : (account x d k).map Statement.balance=some 0 ↔
    n≤w.what.units ∧ Counts x w := by
  rw [←permitted]
  have z : n≠0 := Nat.ne_of_lt h |>.symm
  cases u : allows x w with
  | none => simp [account,a,p,s,certain,settled,z,u]
  | some b =>
    cases b <;> simp [account,a,p,s,certain,settled,u,report,received,paid,z,Nat.sub_eq_zero_iff_le]

theorem freePayment (x d k w n) (a : valid x=true) (p : ticks x.c d k=some n)
    (s : entries x d k=[w]) (h : 0<n) (m : n≤w.what.units)
    (t : separate x w=true) (q : known x w.what.giver w.time=true)
    (f : ∀ e∈messages x,live x.c.atDebt w.what.giver w.time e=false) :
    (account x d k).map Statement.balance=some 0 :=
  (single _ _ _ _ _ a p s h).mpr ⟨m,.inr (.inr (.inl ⟨q,.inl ⟨t,.inl ((voluntary ..).mpr f)⟩⟩))⟩

theorem noMore (x d k w n ys) (a : valid x=true) (p : ticks x.c d k=some n)
    (s : entries x d k=w::ys) (m : n≤w.what.units) (t : allows x w=some true) :
    (account x d k).map Statement.balance=some 0 := by
  have b : n-w.what.units=0 := by omega
  have c : n-(w.what.units + received x ys)=0 := by omega
  simp [account,a,p,s,certain,settled,t,report,received,paid,b,c,emptyDebt]

theorem endsForEach (x d k j w n ys) (a : valid x=true) (p : ticks x.c d k=some n)
    (s : entries x d k=w::ys) (m : n≤w.what.units) (t : allows x w=some true)
    (solid : toAll x.c=true) (u : about x.c d k=true) (v : about x.c d j=true) :
    (account x d j).map Statement.balance=some 0 ∧ ∀ r,ask x d j r=some false := by
  have g := noMore _ _ _ _ _ _ a p s m t
  rw [(holderSide _ _ _ _ solid u v).2] at g
  refine ⟨g,?_⟩
  obtain ⟨z,y,e⟩ := Option.map_eq_some'.mp g
  exact fun r => closed _ _ _ _ r y e

theorem oneHand (x d k w n) (a : valid x=true) (p : ticks x.c d k=some n)
    (s : entries x d k=[w]) (h : 0<n) (m : n≤w.what.units) (t : allows x w=some true) :
    (account x d k).map Statement.credited=some [⟨w,n⟩] := by
  have z : n≠0 := by omega
  simp [account,a,p,s,certain,settled,t,report,post,paid,Nat.min_eq_left m,z]




theorem further (x y d k z w r) (a : account x d k=some z) (b : account y d k=some r)
    (g : x.c=y.c) (s : entries y d k=entries x d k++[w])
    (e : ∀ u∈entries x d k,allows x u=allows y u) :
    r.balance=z.balance-paid y w ∧ total r.credited=total z.credited+min z.balance (paid y w) := by
  have move (ws) (same : ∀ u∈ws,allows x u=allows y u) : received y ws=received x ws := by
    induction ws with
    | nil => rfl
    | cons u us ih =>
      simp [received,paid,same u (by simp),ih (fun v m => same v (by simp [m]))]
  obtain ⟨ac,_,ar,_⟩ := actual _ _ _ _ a
  obtain ⟨bc,_,br,_⟩ := actual _ _ _ _ b
  have ta := ((clear ..).mp ac).2.1
  rw [g,((clear ..).mp bc).2.1] at ta
  have eq := Option.some.inj ta
  have u := (reconciled _ _ _ _ a).1
  have v := (reconciled _ _ _ _ b).1
  rw [s,receivedJoin,move _ e] at br
  simp only [received] at br
  omega

end Dogma.Plural.External
