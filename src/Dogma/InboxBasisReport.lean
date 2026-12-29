import Dogma.InboxBasisMenu
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)






structure Comparison where
  input : Integrated.Request
  original : Except Integrated.Error Integrated.Report
  reviewed : Option (Frame × Except Fault Hearings)

def check (v : Reading) (i : Integrated.Request) (s : Packet) (q : Question) :=
  Comparison.mk i (Integrated.evaluate i strict)
    ((frame v i s q).map fun f => (f,allMenus v f s q))

theorem preserves (v i s q) :
    (check v i s q).input=i ∧
    (check v i s q).original=Integrated.evaluate i strict ∧
    (check v i s q).input.base.offers=i.base.offers ∧
    (check v i s q).input.input.story.raw.events=i.input.story.raw.events :=
  ⟨rfl,rfl,rfl,rfl⟩

def Found (v i s q f ys) (u : Finding) :=
  ∃ t fs, (check v i s q).reviewed=some (f,.ok t) ∧
    (ys,.ok fs) ∈ t ∧ u ∈ fs

theorem found_iff (v i s q f ys u) : Found v i s q f ys u ↔
    Ready v i s q f ∧ full s=true ∧ Admissible s ys ∧
    PathOK v s q f.book (digest s.asOf ys) u.course ∧ Complete f.stamp f.book u.course ∧
    u.common=ways s q (digest s.asOf ys) u.course := by
  rw [←menu_iff]
  constructor
  · rintro ⟨t,fs,w,m,y⟩
    cases e : frame v i s q with
    | none => simp [check,e] at w
    | some f' =>
      simp only [check,e,Option.map,Option.some.injEq,Prod.mk.injEq] at w
      obtain ⟨rfl,h⟩ := w
      obtain ⟨a,g,x⟩ := (location ..).mp ⟨t,h,m⟩
      exact ⟨(frame_iff ..).mp e,a,g,fs,x,y⟩
  · rintro ⟨k,a,g,fs,x,y⟩
    obtain ⟨t,h,m⟩ := (location ..).mpr ⟨a,g,x⟩
    exact ⟨t,fs,by simp [check,(frame_iff ..).mpr k,h],m,y⟩



theorem unchanged (i s q z a ys xs) :
    (∃ ps, Found .shared i s q ⟨.certified,z,a⟩ ys ⟨xs,ps⟩) ↔
      ∃ k, Accepted i s q z a ys (packetAt i s q ys) k ∧ xs=k.course.map liftRow := by
  rw [←original]
  constructor
  · rintro ⟨ps,h⟩
    obtain ⟨⟨e,⟨r,t⟩,d,w,g⟩,m,l,u,_⟩ := (found_iff ..).mp h
    exact ⟨⟨e,r,t,d,w,g⟩,m,l,rfl,u⟩
  · rintro ⟨⟨e,r,t,d,w,g⟩,m,l,_,u⟩
    exact ⟨ways s q (digest s.asOf ys) xs,(found_iff ..).mpr ⟨⟨e,⟨r,t⟩,d,w,g⟩,m,l,u,True.intro,rfl⟩⟩

theorem oldWays {i s q z a ys b k} (h : Accepted i s q z a ys b k) (p) :
    p ∈ ways s q b.letter (k.course.map liftRow) ↔ p ∈ Hearing.active s q b k := by
  obtain ⟨_,_,_,_,_,_,_,_,ne,_⟩ := sameBook h
  rw [ways_iff,Inbox.shared h]
  constructor
  · rintro ⟨_,f⟩ x j
    exact f _ (List.mem_map.mpr ⟨x,j,rfl⟩)
  · intro f
    refine ⟨by cases e : k.course with | nil => exact False.elim (ne e) | cons => simp,?_⟩
    intro y j
    obtain ⟨c,k,rfl⟩ := List.mem_map.mp j
    exact f _ k

theorem disclosure {v i s q f ys u} (h : Found v i s q f ys u) :
    (f.stamp=.certified ∧ (check v i s q).original=.ok f.book) ∨
    (v=.separate ∧ ∃ n w, f.stamp=.conditional n w ∧
      (check v i s q).original=.error (.history (.primary (.recovery n (.condition w)))) ∧
      Physical i f.book ∧ i.base.offers=[] ∧
      ∀ m ∈ f.book.answer.receipts, ∃ x ∈ u.course, m ∈ x.history.actual.payments) := by
  obtain ⟨⟨_,r,_⟩,_,_,_,j,_⟩ := (found_iff ..).mp h
  cases e : f.stamp with
  | certified =>
    rw [e] at r
    exact .inl ⟨rfl,Integrated.graph.mpr r⟩
  | conditional n w =>
    rw [e] at r j
    obtain ⟨x,g,t⟩ := r
    have m := t
    obtain ⟨_,_,_,_,_,a,_⟩ := m
    exact .inr ⟨x,n,w,rfl,g,t,a,j⟩

theorem completeOnce {v i s q f ys u n w}
    (h : Found v i s q f ys u) (c : f.stamp=.conditional n w)
    (m : Model.Recourse) (j : m ∈ f.book.answer.receipts) :
    ∃ x ∈ u.course, m ∈ x.history.actual.payments ∧
      ∀ y ∈ u.course, ∀ t ∈ y.history.actual.payments, m.payment=t.payment → x=y ∧ m=t := by
  obtain ⟨⟨_,r,_⟩,_,_,k,a,_⟩ := (found_iff ..).mp h
  rw [c] at a
  obtain ⟨x,g,b⟩ := a m j
  exact ⟨x,g,b,fun _ w _ q => uniqueReceipt r k g w b q⟩


end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
