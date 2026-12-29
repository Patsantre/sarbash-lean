import Dogma.AgencyOnce
import Dogma.Attribution



set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Agency.Posted
open Ledger Recipient

def credited (b : Bond) (a : Leg) :=
  {a with first:=Actor.Frame.asDebtor {principal:=b,proposal:=a.first}}

def report (f : File) (xs : List Leg) := xs.map (credited f.bond)
def entries (v f xs) := payments v f (report f xs)
def total (v f xs t) := sum v f t (report f xs)

def valid (f : File) (xs : List Leg) :=
  f.bond.debtor != f.bond.creditor && Trace.ordered (rows xs) &&
    xs.all (fun a => a.first.what.giver != a.first.what.recipient &&
      a.first.what.giver != f.bond.creditor) &&
    accepted f (report f xs)

def Proven (f : File) (xs : List Leg) :=
  f.bond.debtor≠f.bond.creditor ∧ Trace.Admissible (rows xs) ∧
    (∀ a∈xs,a.first.what.giver≠a.first.what.recipient ∧ a.first.what.giver≠f.bond.creditor) ∧
    Trace.Admissible (rows (report f xs)) ∧ ∀ a∈xs,Chain f (credited f.bond a)

theorem valid_iff (f xs) : valid f xs=true ↔ Proven f xs := by
  simp [valid,Proven,Trace.ordered_iff,List.all_eq_true,history,report,List.mem_map,and_assoc]

theorem paid (v f xs t) (h : Proven f xs) :
    volume f.bond t (entries v f xs)=total v f xs t ∧
    (∀ n, total v f xs t=n ↔ Counted v f t (report f xs) n) ∧
    ∀ k, count k (allRows (fun a => a.first::a.later) xs)≤1 := by
  have a := (valid_iff ..).mpr h
  have e := (Bool.and_eq_true ..).mp a |>.2
  refine ⟨whole _ _ _ _ e,fun n => exactSum _ _ _ _ _ ((history ..).mp e).2,fun k => ?_⟩
  have g := countedOnce k _ h.2.1
  rwa [rows,allCount] at g

theorem receivedRow (f x ys e) (h : ∀ y∈ys,Spent f x y y.time)
    (a : e∈received f ys) :
    f.bond.direct e=true ∧ ∃ y∈ys,Attained f y ∧ e=closing f.bond y := by
  induction ys with
  | nil => simp [received] at a
  | cons y ys ih =>
    have next (w : e∈received f ys) :
        f.bond.direct e=true ∧ ∃ z∈y::ys,Attained f z ∧ e=closing f.bond z := by
      obtain ⟨z,u,r,d⟩ := (ih (fun b k => h b (List.mem_cons_of_mem _ k)) w).2
      exact ⟨(ih (fun b k => h b (List.mem_cons_of_mem _ k)) w).1,z,List.mem_cons_of_mem _ u,r,d⟩
    rw [received] at a
    split at a
    · next k =>
      rcases List.mem_cons.mp a with rfl|b
      · exact ⟨(relay f x y (h y (by simp))).1,y,by simp,(arrives_iff ..).mp k,rfl⟩
      · exact next b
    · exact next a

theorem source (v f xs) (h : Proven f xs) (e) (m : e∈entries v f xs) :
    Qualifies f.bond e ∧ ∃ y∈rows xs,e.uid=y.uid ∧ e.time=y.time ∧
      e.deal=y.deal ∧ e.what.object=y.what.object ∧ e.what.units=y.what.units := by
  rw [entries,payments,orderedSet,member] at m
  obtain ⟨a,k,g⟩ := m
  obtain ⟨b,q,rfl⟩ := List.mem_map.mp k
  have i := h.2.2.2.2 b q
  rw [events] at g
  split at g
  · simp at g
    rw [g]
    have u := (direct_iff ..).mpr i.2.1
    rw [direct] at u
    exact ⟨(direct_iff ..).mp u,b.first,(physical ..).mpr ⟨b,q,.inl rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · obtain ⟨u,y,d,_,rfl⟩ := receivedRow _ _ _ _ i.2.2.2.1 g
    exact ⟨(direct_iff ..).mp u,y,(physical ..).mpr ⟨b,q,.inr d⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem date (v f xs s) (h : Proven f xs) (b : ∀ y∈rows xs,Moment.through s y.time=true) :
    ∀ e∈entries v f xs,s.through e.time=true := by
  intro e m
  obtain ⟨y,a,_,g,_⟩ := (source v f xs h e m).2
  rw [g]
  exact b y a

end Dogma.Agency.Posted
