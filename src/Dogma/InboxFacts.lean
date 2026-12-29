import Dogma.InboxWorld
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated Aligned)
open Bundle.Standard (Mark marks fitsAt consistentAt)

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {z : Integrated.Report} {ys : List Rated} {b : Hearing} {k : Series.Version} {a : Series.Entry}

theorem supportedFacts (s : Packet) (ys : List Rated) (v : Trigger)
    (g : Admissible s ys) (t : Time) (k : Moment) (x y : Bool)
    (o : ((stamp (digest s.asOf ys) v).atCut t (tick k)).1.allows x=true)
    (p : ((stamp (digest s.asOf ys) v).atCut t (tick k)).2.allows y=true) :
    x=Bundle.occurred s.asOf k v ys ∧ y=Bundle.prompt s.asOf k v ys := by
  have b := (Bundle.Standard.possible _).mpr (g.2 v)
  rw [←seen,←soon _ _ _ _ b]
  rw [extractMark] at o p
  cases e : on s.asOf v ys with
  | none =>
    rw [e] at o p
    cases x <;> cases y <;> first | rfl | exact ⟨rfl,rfl⟩ | contradiction
  | some m =>
    rw [e] at o p
    have c : earlier (tick m.1) (tick k)=m.1.earlier k := rfl
    simp only [step,Step.atCut,c] at o p
    split at o
    · contradiction
    · next h =>
      rw [if_neg h] at p
      cases f : m.1.earlier k <;> cases g : m.2 <;> cases x <;> cases y <;>
        simp [f,g,observed,timelyBefore,Option.any,Evidence.ofOption,Evidence.allows] at *



theorem lettersAtCost (h : Accepted i s q z u ys b k) (x : a ∈ k.course) :
    Bundle.OfLetters s.asOf (atEvent a.history.e.second) ys a.row.facts := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,all⟩ := sameBook h
  obtain ⟨_,c,_,fromBook,_⟩ := all a x
  have ext := ((Positions.actual _ _ _ fromBook _).mp (determined h x).1).1
  obtain ⟨_,_,possible,rfl,_⟩ := (accepted_iff ..).mp h
  obtain ⟨m,n,r,y,_⟩ := ext
  have snd := supportedFacts s ys .dispatch possible (instant a.history.e.obligation.paid)
    (atEvent a.history.e.second) a.row.facts.sent a.row.facts.timelySend m n
  have r' := (Evidence.meet_iff _ _ _).mp r
  have got := supportedFacts s ys .delivery possible (instant a.history.e.obligation.paid)
    (atEvent a.history.e.second) a.row.facts.delivered a.row.facts.timelyDelivery r'.1 y
  exact ⟨snd.1,got.1,snd.2,got.2⟩

def Breach (s : Packet) (ys : List Rated) (v : Trigger) :=
  (s.scope v).expired=.yes ∧
  ¬ ∃ y ∈ ys, Bundle.grade v y=true ∧ ∃ a, act s.asOf y.original v=some a

theorem lapse (s ys v) (g : Admissible s ys) :
    Missed s (digest s.asOf ys) v ↔ Breach s ys v := by
  unfold Missed Breach
  apply and_congr_right; intro _
  rw [←Bool.not_eq_true,latestJudge _ _ _ ((Bundle.Standard.possible _).mpr (g.2 v))]
  apply not_congr
  constructor
  · rintro ⟨m,p,u⟩
    obtain ⟨y,j,a,e,rfl⟩ := (Bundle.Standard.dated ..).mp p
    exact ⟨y,j,u,a,e⟩
  · rintro ⟨y,j,e,a,w⟩
    exact ⟨_,(Bundle.Standard.dated ..).mpr ⟨y,j,a,w,rfl⟩,e⟩

theorem rightsAtCost (h : Accepted i s q z u ys b k) (x : a ∈ k.course) :
    let v := q.plan.notice.trigger
    let p := Hearing.rights s q b a
    MayClaim q.plan.notice a.row.facts a.row.rights ∧
    (p.refund=true ↔ a.row.rights.refund=true ∧ (q.basis≠.both ∨ Breach s ys v)) ∧
    (p.regress=true ↔ a.row.rights.regress=true ∧ (q.basis=.atExpense ∨ Breach s ys v)) := by
  obtain ⟨_,_,g,rfl,_⟩ := (accepted_iff ..).mp h
  obtain ⟨_,r,p,_⟩ := determined h x
  unfold Grant at p
  dsimp only
  rw [←lapse _ _ _ g]
  exact ⟨r,p⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox
