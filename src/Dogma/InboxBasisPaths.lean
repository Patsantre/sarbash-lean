import Dogma.InboxBasisBridge
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)





def single (s : Packet) (q : Question) (l : Pair.Letter) (x : Cell) : Series.Entry :=
  {previousRow x with row:={(previousRow x).row with rights:=useRights s q l x}}

def ways (s q l) (xs : List Cell) := Series.joint (form q l) (xs.map (single s q l))

def Can (s) (q : Question) (l) (x : Cell) (p : Path) :=
  (∀ t, x.history.pick q.plan.election=some t → t=p) ∧
  ((p=.refund ∧ (useRights s q l x).refund=true) ∨
   (p=.repeatRegress ∧ (useRights s q l x).regress=true))

theorem ways_iff (s q l xs p) :
    p ∈ ways s q l xs ↔ xs≠[] ∧ ∀ x ∈ xs, Can s q l x p := by
  rw [ways,Series.joint_iff]
  constructor
  · rintro ⟨ne,h⟩
    exact ⟨fun e => ne (by rw [e];rfl), fun x g => h _ (List.mem_map.mpr ⟨x,g,rfl⟩)⟩
  · rintro ⟨ne,h⟩
    refine ⟨by cases xs <;> simp_all,?_⟩
    intro a k
    obtain ⟨x,g,rfl⟩ := List.mem_map.mp k
    exact h _ g

def enumerate (v s q) (z : Integrated.Report) (l : Pair.Letter) :=
  (Series.inspect z (form q l)).map (choose v s q l)

def PathOK (v s q z l) (xs : List Cell) :=
  ∃ hs, Series.inspect z (form q l)=.ok hs ∧ xs.map Cell.history=hs ∧ Joint v s q l xs

theorem enumerate_iff (v s q z l xs) :
    (∃ rows, enumerate v s q z l=.ok rows ∧ xs ∈ rows) ↔ PathOK v s q z l xs := by
  cases e : Series.inspect z (form q l) <;>
    simp [enumerate,e,Except.map,choose_iff,PathOK]

theorem conservative (s q z ys xs) :
    PathOK .shared s q z (digest s.asOf ys) xs ↔
    ∃ k, Schedule s q z ys k ∧ xs=k.course.map liftRow := by
  let l := digest s.asOf ys
  constructor
  · rintro ⟨hs,u,m,j⟩
    obtain ⟨as,rfl,g,w⟩ := (sharedChain ..).mp j
    refine ⟨⟨as,Series.joint (form q l) as⟩,⟨hs,u,?_,g,rfl,w⟩,rfl⟩
    rw [List.map_map] at m
    exact m
  · rintro ⟨k,⟨hs,u,m,j,_,w⟩,rfl⟩
    refine ⟨hs,u,?_,(sharedChain ..).mpr ⟨k.course,rfl,j,w⟩⟩
    rw [List.map_map]
    exact m



theorem original (i s q z u ys b xs) :
    (Record i s q z u ∧ full s=true ∧ Admissible s ys ∧ b=packetAt i s q ys ∧
      PathOK .shared s q z (digest s.asOf ys) xs) ↔
      ∃ k, Accepted i s q z u ys b k ∧ xs=k.course.map liftRow := by
  rw [conservative]
  constructor
  · rintro ⟨e,j,a,r,k,t,w⟩
    exact ⟨k,(schedule ..).mpr ⟨e,j,a,r,t⟩,w⟩
  · rintro ⟨k,g,rfl⟩
    obtain ⟨e,j,a,r,t⟩ := (schedule ..).mp g
    exact ⟨e,j,a,r,k,t,rfl⟩

theorem source (v s q z l xs) (h : PathOK v s q z l xs) :
    ∃ d, duty z q.discharge=some d ∧ Series.sources z d≠[] ∧
      q.costs.map Pair.Cost.source=Series.sources z d ∧
      Series.keys (xs.map Cell.history)=q.costs.map Pair.Cost.source ∧
      ∀ x ∈ xs, ∃ c ∈ q.costs, Pair.From z (Series.info (form q l) c) x.history := by
  obtain ⟨hs,rfl',eq,_⟩ := h
  obtain ⟨d,g,t,k,j⟩ := (Series.inspect_iff ..).mp rfl'
  subst hs
  obtain ⟨d0,h0⟩ := Series.everyKey _ _ _ _ j
  exact ⟨d,g,t,k,d0,fun x m => h0 _ (List.mem_map.mpr ⟨x,m,rfl⟩)⟩


end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
