import Dogma.OpenLetter
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Dogma.Cession.Mail.WithoutLetter.Common.Original
open Outcomes Bank.Remainder

theorem allOrders {q : Case} {o : Roll} (h : Valid q o)
    (w : Demand.OldLetter q.mail q.date o.move) (b) (good : Completion q o.move b) :
    Common.read (addMail q b) = some (barred q.date o) := by
  have d := good.2.2.2.1
  have old := original good w
  obtain ⟨⟨trace,c,a,ys,form,k,t⟩,_⟩ := h
  obtain ⟨g,_,_,st⟩ := (step_iff ..).mp k
  have history : o.state.history = [o.move] := by rw [← st];rfl
  have timed : ∀ m ∈ o.state.history, ConsistentDates b m q.date := by
    rw [history]
    simpa using d
  apply (read_iff ..).mpr
  refine ⟨trace,?_⟩
  intro p _
  let firstBook := Book.mk o.state []
  obtain ⟨v,e,j,l,n,z,r⟩ := stays t b p firstBook rfl (Nat.le_refl _) timed
  have entry : Course (addMail q b) p v := by
    change play b p (initial q.right) (atDate q.date q.moves) = some v
    rw [form,play]
    simp only [initial,Option.bind,stage,next,beginAt,bne_self_eq_false,if_false,
      and_self,if_true]
    change play b p ((transfer (beginAt q.right) o.move c a).map (fun s => Book.mk s [])) ys = _
    rw [k]
    exact e
  change v.state.history = o.state.history at j
  change v.state.current.terms = o.state.current.terms at l
  change v.state.current.b = {o.state.current.b with units:=n} at z
  have keeps : Justified b o.move q.date n .yes (.decided false (some .excluded)) := by
    obtain ⟨x,m,i,_⟩ := original good w
    refine ⟨r,rfl,d,iff_of_false Bool.false_ne_true (fun u => u.1 old),⟨x,m,i⟩,old⟩
  refine ⟨v,entry,?_⟩
  simp only [Justifies,barred,addMail,j,history,z,l]
  exact ⟨rfl,trivial,by simpa using d,trivial,trivial,trivial,trivial,keeps⟩

theorem allCompletions (q d) :
    answer q = some d ↔
    ∃ o, Valid q o ∧ barred q.date o = d ∧
     ∀ b, Completion q o.move b → Common.read (addMail q b) = some d := by
  rw [answer_iff]
  constructor
  · rintro ⟨o,h,w,rfl⟩;exact ⟨o,h,rfl,allOrders h w⟩
  rintro ⟨o,h,rfl,k⟩
  obtain ⟨_,_,u⟩ := witness (k _ (first h.2.2))
  exact ⟨o,h,u.2.2.2.2.2.2.2.2.2.2.2.2,rfl⟩

def read (q : Case) :=
  if q.inventory = .yes then Common.read q else answer q

theorem old {q d} (h : Common.read q = some d) : read q = some d := by
  obtain ⟨_,_,u⟩ := witness h
  rw [read,if_pos u.2.1,h]

theorem readAll (q d) : read q = some d ↔
    Common.read q = some d ∨
    (q.inventory ≠ .yes ∧ ∃ o, Valid q o ∧ barred q.date o = d ∧
      ∀ b, Completion q o.move b → Common.read (addMail q b) = some d) := by
  rw [← allCompletions]
  refine ⟨?_,?_⟩
  · unfold read;split
    · exact Or.inl
    · next h => exact fun a => .inr ⟨h,a⟩
  rintro (h|⟨h,b⟩)
  · exact old h
  · rw [read,if_neg h,b]

end Dogma.Cession.Mail.WithoutLetter.Common.Original
