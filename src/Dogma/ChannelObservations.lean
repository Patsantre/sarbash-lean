import Dogma.ChannelWitness
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)

open Bundle.Standard (marks)



def Same (v : Trigger) (s : Packet) (ys : List Rated) (s' : Packet) (ys' : List Rated) :=
  (s.scope v).expired=(s'.scope v).expired ∧
    ∀ m, m ∈ marks s.asOf v ys ↔ m ∈ marks s'.asOf v ys'

def Fixed (q : Question) (s : Packet) (ys : List Rated) (s' : Packet) (ys' : List Rated) :=
  Same q.plan.notice.trigger s ys s' ys' ∧
    (q.plan.notice.test≠.literal → Same .delivery s ys s' ys')

theorem occurred (v s ys t) :
    Bundle.occurred s t v ys=true ↔
      ∃ m ∈ marks s v ys, m.1.earlier t=true := by
  simp only [Bundle.occurred,List.any_eq_true,Bundle.event]
  constructor
  · rintro ⟨x,j,a⟩
    cases g : act s x.original v with
    | none => rw [g] at a;cases a
    | some r =>
      rw [g] at a
      exact ⟨_,(Bundle.Standard.dated ..).mpr ⟨x,j,r,g,rfl⟩,a⟩
  · rintro ⟨m,g,a⟩
    obtain ⟨x,j,r,e,rfl⟩ := (Bundle.Standard.dated ..).mp g
    exact ⟨x,j,by rw [e];exact a⟩

theorem timely (v s ys t) :
    Bundle.prompt s t v ys=true ↔
      ∃ m ∈ marks s v ys, m.1.earlier t=true ∧ m.2=true := by
  simp only [Bundle.prompt,List.any_eq_true,Bool.and_eq_true,Bundle.event]
  constructor
  · rintro ⟨x,j,a,b⟩
    cases g : act s x.original v with
    | none => rw [g] at a;cases a
    | some r =>
      rw [g] at a
      exact ⟨_,(Bundle.Standard.dated ..).mpr ⟨x,j,r,g,rfl⟩,a,b⟩
  · rintro ⟨m,g,a,b⟩
    obtain ⟨x,j,r,e,rfl⟩ := (Bundle.Standard.dated ..).mp g
    exact ⟨x,j,by rw [e];exact a,b⟩

theorem unchanged {v s ys s' ys'} (h : Same v s ys s' ys') (t) :
    Bundle.occurred s.asOf t v ys=Bundle.occurred s'.asOf t v ys' ∧
    Bundle.prompt s.asOf t v ys=Bundle.prompt s'.asOf t v ys' ∧
    (Breach s ys v ↔ Breach s' ys' v) := by
  have b (s : Packet) (ys : List Rated) :
      Breach s ys v ↔ (s.scope v).expired=.yes ∧ ¬∃ m ∈ marks s.asOf v ys, m.2=true := by
    unfold Breach
    apply and_congr_right
    intro _
    apply not_congr
    constructor
    · rintro ⟨x,j,g,r,e⟩
      exact ⟨_,(Bundle.Standard.dated ..).mpr ⟨x,j,r,e,rfl⟩,g⟩
    · rintro ⟨m,j,w⟩
      obtain ⟨x,g,r,e,rfl⟩ := (Bundle.Standard.dated ..).mp j
      exact ⟨x,g,w,r,e⟩
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,?_⟩
  · simp only [occurred,h.2]
  · simp only [timely,h.2]
  · simp only [b,h.1,h.2]

theorem blame {i s q z u ys b k} (m : Case i s q z u ys b k) :
    missed s b.letter q.plan.notice.trigger=true ↔ Breach s ys q.plan.notice.trigger := by
  rw [m.2.2.2.1]
  exact (missed_iff ..).trans (lapse _ _ _ m.2.2.1)

theorem gate_unchanged {i s q z u ys b k s' z' u' ys' b' k'}
    (a : Case i s q z u ys b k) (w : Case i s' q z' u' ys' b' k')
    (g : Fixed q s ys s' ys') :
    missed s b.letter q.plan.notice.trigger=missed s' b'.letter q.plan.notice.trigger ∧
    gate s q b.letter=gate s' q b'.letter := by
  have e := Bool.eq_iff_iff.mpr ((blame a).trans
    ((unchanged g.1 s.asOf).2.2.trans (blame w).symm))
  exact ⟨e,by simp only [gate,e]⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
