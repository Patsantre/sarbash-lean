import Dogma.ImmediatePolicy
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 30000
namespace Dogma.Repeat.Immediate.SeriesLink
open Life Life.Ledger Mixed Revision Integrated Common



structure Hearing where
  letter : Pair.Letter
  ledger : Except Integrated.Error (Except Series.Fault Series.Answer)

def Hearing.accepts (s : Packet) (q : Question) (b : Hearing) :=
  match b.ledger with
  | .ok (.ok d) => d.readings.filter fun (u : Series.Version) =>
      u.course.all fun (a : Series.Entry) => eligible (gate s q b.letter) a.history q.plan
  | _ => []

def Hearing.active (s : Packet) (q : Question) (b : Hearing) (u : Series.Version) :=
  u.available.filter (covers (gate s q b.letter))

def Hearing.rights (s : Packet) (q : Question) (b : Hearing) (a : Series.Entry) :=
  narrow (gate s q b.letter) a.row.rights

def test (i : Integrated.Request) (q : Question) (l : Pair.Letter) : Hearing :=
  ⟨l,Public.series i strict (form q l)⟩

def consult (i : Integrated.Request) (s : Packet) (q : Question) :
    Except Fault (Answer × List Hearing) :=
  if simultaneous i s then do
    let u ← docket i q.discharge s
    let ls ← letters s
    return (u,ls.map (test i q))
  else .error .notCurrent

theorem consult_iff (i s q u bs) :
    consult i s q=.ok (u,bs) ↔ OneCut i s ∧ docket i q.discharge s=.ok u ∧
      ∃ ls, letters s=.ok ls ∧ bs=ls.map (test i q) := by
  rw [← simultaneous_iff]
  cases e : simultaneous i s <;> cases a : docket i q.discharge s <;> cases b : letters s <;>
    simp [consult,e,a,b,bind,Except.bind,pure,Except.pure,eq_comm]

theorem hearings {i s q u bs} (ok : consult i s q=.ok (u,bs)) (b : Hearing) :
    b ∈ bs ↔ Possible s b.letter ∧ b.ledger=Public.series i strict (form q b.letter) := by
  obtain ⟨_,_,ls,h,rfl⟩ := (consult_iff ..).mp ok
  rw [←letters_iff,h,List.mem_map]
  simp only [Except.ok.injEq,exists_eq_left']
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,rfl⟩
  · obtain ⟨l,y⟩ := b
    rintro ⟨p,k⟩
    change y=Public.series i strict (form q l) at k
    subst y
    exact ⟨l,p,rfl⟩

def Respects (s : Packet) (q : Question) (l : Pair.Letter) (a : Series.Entry) :=
  assess a.history q.plan (narrow (gate s q l) a.row.rights)=a.row.result ∧
    a.row.result≠.incompatible

theorem compatible (s q l a)
    (h : Series.Valid (form q l) a) :
    eligible (gate s q l) a.history q.plan=true ↔ Respects s q l a := by
  obtain ⟨_,_,_,eq,h0⟩ := h
  change assess a.history q.plan a.row.rights=a.row.result at eq
  simp only [Respects,sameOutcome,eq,h0,and_true]
  cases eligible (gate s q l) a.history q.plan <;> simp [h0,Ne.symm h0]

theorem consistent_iff (s q b u) :
    u ∈ Hearing.accepts s q b ↔
      ∃ d, b.ledger=.ok (.ok d) ∧ u ∈ d.readings ∧
        ∀ a ∈ u.course, eligible (gate s q b.letter) a.history q.plan=true := by
  cases e : b.ledger with
  | error => simp [Hearing.accepts,e]
  | ok r => cases r <;> simp [Hearing.accepts,e,List.mem_filter,List.all_eq_true]

theorem path_iff {i s q u bs} (ok : consult i s q=.ok (u,bs))
    {b : Hearing} (atCase : b ∈ bs) (k) :
    k ∈ Hearing.accepts s q b ↔
      ∃ z hs, Integrated.Recorded i z ∧ z.passes strict=true ∧
      Series.inspect z (form q b.letter)=.ok hs ∧ k.course.map Series.Entry.history=hs ∧
      Series.Consistent (form q b.letter) k.course ∧
      k.available=Series.joint (form q b.letter) k.course ∧
      ∀ a ∈ k.course, Respects s q b.letter a := by
  rw [consistent_iff,(hearings ok b).mp atCase |>.2]
  constructor
  · rintro ⟨d,e,g,h⟩
    obtain ⟨z,r,p,j,t⟩ := (Public.series_iff ..).mp e
    rw [t] at g
    obtain ⟨c,m,x⟩ := (Series.versions_iff ..).mp g
    exact ⟨z,d.expenses,r,p,j,c,m,x,fun a y =>
      (compatible _ _ _ _ (Series.memberValid _ _ m a y)).mp (h a y)⟩
  · rintro ⟨z,hs,r,p,j,c,m,x,h⟩
    exact ⟨⟨hs,Series.versions (form q b.letter) hs⟩,(Public.series_iff ..).mpr ⟨z,r,p,j,rfl⟩,
      (Series.versions_iff ..).mpr ⟨c,m,x⟩,fun a y =>
        (compatible _ _ _ _ (Series.memberValid _ _ m a y)).mpr (h a y)⟩
end Dogma.Repeat.Immediate.SeriesLink
