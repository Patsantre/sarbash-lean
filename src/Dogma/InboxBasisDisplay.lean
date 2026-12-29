import Dogma.InboxBasisReport
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)





structure Detail where
  cost : Life.Event
  information : Facts
  allowed : Rights
  proposed : List Path
  selected : Option Path
  fullForm : Bool
  movements : List Model.Recourse
  received : Receipts
  returned : Nat
  effect : Consequence
  deriving Repr, DecidableEq

def detail (s : Packet) (q : Question) (l : Pair.Letter) (x : Cell) :=
  let h := x.history
  Detail.mk h.e.second x.facts (useRights s q l x) h.actual.proposed (h.pick q.plan.election)
    h.filedFully h.actual.payments h.cash h.returned x.consequence

def table (s : Packet) (q : Question) (ys : List Rated) (u : Finding) :=
  (u.common,u.course.map (detail s q (digest s.asOf ys)))

def display (v : Reading) (i : Integrated.Request) (s : Packet) (q : Question) :=
  (check v i s q).reviewed.map fun a =>
    (a.1.stamp,a.1.instruction,a.2.map fun ts =>
      ts.map fun b => (b.1,b.2.map fun us => us.map (table s q b.1)))

theorem belongs (v i s q d b ys p rows) :
    (∃ ts fs, display v i s q=some (d,b,.ok ts) ∧
      (ys,.ok fs) ∈ ts ∧ (p,rows) ∈ fs) ↔
    ∃ z u, Found v i s q ⟨d,z,b⟩ ys u ∧ table s q ys u=(p,rows) := by
  cases e : (check v i s q).reviewed with
  | none => simp [display,Found,e]
  | some t =>
    obtain ⟨⟨d',z,b'⟩,r⟩ := t
    cases r with
    | error => simp [display,Found,e,Except.map]
    | ok ts =>
      constructor
      · rintro ⟨ts',fs,g,m,k⟩
        simp only [display,e,Option.map,Except.map,Option.some.injEq,Prod.mk.injEq,Except.ok.injEq] at g
        obtain ⟨rfl,rfl,rfl⟩ := g
        obtain ⟨⟨y,w⟩,inside,c⟩ := List.mem_map.mp m
        obtain ⟨rfl,r⟩ := Prod.mk.inj c
        cases w with
        | error => contradiction
        | ok us =>
          cases Except.ok.inj r
          obtain ⟨u,y,t⟩ := List.mem_map.mp k
          exact ⟨z,u,⟨ts,us,e,inside,y⟩,t⟩
      · rintro ⟨z',u,⟨xs,us,g,m,k⟩,r⟩
        rw [e] at g
        cases g
        refine ⟨ts.map (fun b => (b.1,b.2.map fun us => us.map (table s q b.1))),
          us.map (table s q ys),by rw [display,e];rfl,?_,
          List.mem_map.mpr ⟨u,k,r⟩⟩
        exact List.mem_map.mpr ⟨(ys,.ok us),m,rfl⟩

theorem shown {v i s q f ys u} (h : Found v i s q f ys u) (r) (m : r ∈ (table s q ys u).2) :
    ∃ x ∈ u.course, r=detail s q (digest s.asOf ys) x ∧
      Bundle.OfLetters s.asOf (atEvent r.cost) ys r.information ∧
      (r.received.fromCreditor=0 ∨ r.received.fromDebtor=0) ∧
      (∀ d c n b, r.effect=.regular (.due d c n b) →
        r.information.noRetention=true ∧ Supported x.history q.plan r.allowed d c n b) := by
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,g,t,_⟩ := (found_iff ..).mp h
  have a := letters g t k
  obtain ⟨_,_,_,j⟩ := t
  have w := localValid _ _ _ _ _ j x k
  exact ⟨x,k,rfl,a,(once w).2,fun _ _ _ _ => (restitution w ..).mp⟩


end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
