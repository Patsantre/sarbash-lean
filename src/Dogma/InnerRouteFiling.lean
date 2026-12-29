import Dogma.InnerRouteLink




set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.InnerRoute
open Inside
open Review (point)

def eligible (k : Key) (x : File) : Bool :=
  relates k x && belongs x && x.request.additions.isEmpty &&
  Call.Bundle.known x.request &&
  Reliance.result x.document (point x.request.main.sent) silent == some (.nominal x.face) &&
  Reliance.result x.document x.paid.time silent == some (.nominal x.face) &&
  decide (x.paid.what.units ≤ x.request.requested) && decide (x.request.requested ≤ x.face) &&
  (rule x).withinDeadline (text x).last (filed x) &&
  Call.written x.request && Call.mentions x.request &&
  EventKeys.distinct ((rule x).required.map (·.kind)) &&
  Unified.fullFile (inspect x) x.request && settled x &&
  x.grants.all (fun a => a.effective != .conflict)

structure Scope (k : Key) (x : File) : Prop where
  id : Identified k x
  pact : belongs x = true
  single : x.request.additions = []
  inventory : x.request.main.inventoryKnown = true
  observed : ∀ a ∈ x.request.main.annexes, a.conforms.isSome = true
  sent : Reliance.result x.document (point x.request.main.sent) silent = some (.nominal x.face)
  paid : Reliance.result x.document x.paid.time silent = some (.nominal x.face)
  amount : x.paid.what.units ≤ x.request.requested
  limit : x.request.requested ≤ x.face
  timely : Call.By (rule x) (text x).last (filed x)
  written : Call.written x.request = true
  mentioned : Call.mentions x.request = true
  unique : EventKeys.Unique ((rule x).required.map (·.kind))
  inspected : Unified.fullFile (inspect x) x.request = true
  closed : x.complete = .yes
  known : ∀ a ∈ x.grants, a.effective ≠ .unknown
  consistent : ∀ a ∈ x.grants, a.effective ≠ .conflict

theorem eligible_iff (k x) : eligible k x = true ↔ Scope k x := by
  have empty : x.request.additions.isEmpty = true ↔ x.request.additions = [] := by
    cases x.request.additions <;> simp [List.isEmpty]
  simp only [eligible, relates_iff, Call.Bundle.known, Bool.and_eq_true, and_assoc,
    empty, List.all_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    Call.by_iff, EventKeys.distinct_iff, settled_iff]
  constructor <;> rintro ⟨a,b,c,d,e,f,g,h,i,j,l,m,n,o,p,q,r⟩ <;>
    exact ⟨a,b,c,d,e,f,g,h,i,j,l,m,n,o,p,q,r⟩

theorem Scope.settled {k x} (s : Scope k x) : Inside.settled x = true :=
  (settled_iff _).mpr ⟨s.closed,s.known⟩

theorem Scope.sentBy {k x} (s : Scope k x) (a : Allowed x) :
    Review.submitted (text x) (rule x) x.request (filed x) = true :=
  (submitted_iff s.id).mpr ⟨s.single,s.inventory,a,s.timely⟩

theorem actual_iff {k x} (s : Scope k x) : actual x = true ↔ Allowed x := by
  simp only [actual, Bool.and_eq_true, and_assoc, Call.Bundle.ready_iff,
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq, linked_iff s.id]
  obtain ⟨_,_,_,_,asset,_,pos,_,_,_,_,_,_,_,_,_,different,_⟩ := s.id
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,a,_⟩
    exact a
  · exact fun a => ⟨s.pact,s.inventory,s.observed,s.sentBy a,s.sent,asset,pos,s.limit,
      s.paid,s.single,s.inventory,a,s.timely,different,s.amount⟩

def Annexes (x : File) : Prop :=
  ∀ r ∈ (rule x).required, ∃ a ∈ x.request.main.annexes, Call.appears a r = true

theorem paperwork_iff {k x} (s : Scope k x) :
    Call.paperwork (text x) (rule x) x.request = true ↔ Annexes x := by
  obtain ⟨_,id,b,g,_,t,_⟩ := s.id
  simp only [Call.paperwork, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, id, b, g, t, s.written, s.mentioned, true_and, Annexes]


theorem inventory {k x} (s : Scope k x) (p : Annexes x) :
    Review.CompleteInventory (inspect x) x.request .demand ∧
    Review.test .demand x.request (inspect x).exhibits (inspect x).since x.stamps = true := by
  have seen (j : Key) (h : j ∈ (inspect x).exhibits) :
      (∃ r ∈ (rule x).required, r.kind = j) ∧
      Review.uniquePaper (inspect x) x.request .demand j = true ∧
      ∃ y ∈ x.stamps, Review.selected .demand x.request y = true ∧ y.exhibit = j ∧
        Review.sound (inspect x).since y = true := by
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,i,ok⟩ := p r m
    have eq : a.kind = r.kind := by
      simp only [Call.appears, Bool.and_eq_true, beq_iff_eq] at ok
      exact ok.1.1
    have u := List.all_eq_true.mp s.inspected a i
    simp only [Bool.and_eq_true, List.any_eq_true, eq, beq_iff_eq, and_assoc] at u
    exact ⟨⟨r,m,rfl⟩,u.2⟩
  rw [← Review.inventory_iff]
  simp only [Review.complete, Review.test, Bool.and_eq_true, and_assoc, List.all_eq_true,
    List.any_eq_true, EventKeys.distinct_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨s.unique,s.unique,fun r m => List.mem_map.mpr ⟨r,m,rfl⟩,
    fun j h => ⟨(seen j h).1,(seen j h).2.1⟩,fun j h => (seen j h).2.2⟩



theorem good_iff {k x} (s : Scope k x) : good x = true ↔ Allowed x ∧ Annexes x := by
  rw [Inside.good_iff]
  constructor
  · rintro ⟨_,⟨h,_⟩⟩
    obtain ⟨_,_,pp,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sub,_⟩ := h
    exact ⟨((submitted_iff s.id).mp sub).2.2.1,(paperwork_iff s).mp pp⟩
  · rintro ⟨a,p⟩
    have b := s.pact
    simp only [belongs, Bool.and_eq_true, and_assoc, beq_iff_eq] at b
    obtain ⟨_,_,_,people,money,q,_⟩ := b
    obtain ⟨_,_,_,_,asset,_,_,d,g,n,o,r,i,c,w,z,_,_,u,got,_,before⟩ := s.id
    obtain ⟨inv,stamps⟩ := inventory s p
    exact ⟨s.inspected,⟨people,q,(paperwork_iff s).mpr p,rfl,asset,s.limit,rfl,inv,stamps,
      d,g,n,o,r,i,c,w,z,s.amount,s.sentBy a,u,got,before⟩,(Unified.currency ..).mp money⟩



def examine (k : Key) (x : File) (m : Pause.Maturity.File) : Pause.Maturity.File :=
  {m with
    copy := x.document, face := x.face, request := x.request, linked := k,
    stamps := x.stamps, paid := [x.paid]}

theorem reviewed {k x} (s : Scope k x) (m : Pause.Maturity.File) :
    Pause.Scrutiny.known (examine k x m) = true := by
  obtain ⟨_,id,_,g,_,_,pos,_,_,_,_,_,_,_,_,_,_,sent,u,got,seq,_⟩ := s.id
  have b := s.pact
  simp only [belongs, Bool.and_eq_true, beq_iff_eq, and_assoc] at b
  obtain ⟨_,_,_,_,money,q,day⟩ := b
  have read := ((Reliance.depends ..).mp s.sent).1
  have known : Call.Bundle.known x.request = true := by
    simp only [Call.Bundle.known, Bool.and_eq_true, List.all_eq_true]
    exact ⟨s.inventory,s.observed⟩
  have single : x.request.additions.isEmpty = true := by rw [s.single]; rfl
  have whenGot : Pause.Scrutiny.arrives (examine k x m) = point u := by
    simp [Pause.Scrutiny.arrives,examine,got]
  have seen : (Review.arrived x.request).isSome = true := by rw [got]; rfl
  have key := s.id.1
  subst k
  simp only [Pause.Scrutiny.known, Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq,
    EventKeys.distinct_iff, List.all_eq_true, whenGot]
  exact ⟨day,read,sent,q,Nat.lt_of_lt_of_le pos s.limit,money,id,g,single,known,seen,
    seq,s.unique,fun a h => ((Unified.fullFile_iff ..).mp s.inspected a h).2.1⟩

theorem diagnosis {k x} (s : Scope k x) (m : Pause.Maturity.File) (r : Pause.Reason) :
    ((Pause.Scrutiny.reasons (examine k x m)).any (fun rs => decide (r ∈ rs)) = true) ↔
    match r with
    | .request => ¬ Allowed x
    | .annex => ¬ Annexes x
    | .late => False := by
  have key := s.id.1
  subst k
  have request : Pause.Scrutiny.proper (examine (text x).secured x m) = true ↔ Allowed x := by
    obtain ⟨_,_,byB,_,asset,ground,pos,_⟩ := s.id
    simp only [Pause.Scrutiny.proper, Bool.and_eq_true, beq_iff_eq, and_assoc, decide_eq_true_eq]
    exact ⟨fun h => (route_iff x).mp h.2.2.2.2.2.2.1,
      fun a => ⟨byB,rfl,asset,s.written,ground,s.mentioned,(route_iff x).mpr a,pos,s.limit⟩⟩
  have papers : Pause.Scrutiny.attached (examine (text x).secured x m) = true ↔ Annexes x := by
    rw [Pause.Scrutiny.attached_iff]
    exact ⟨fun h => h.1,fun h => ⟨h,s.inspected⟩⟩
  rw [Pause.Scrutiny.named, and_iff_right (reviewed s m)]
  cases r
  · simpa only [Bool.not_eq_true] using not_congr request
  · simpa only [Bool.not_eq_true] using not_congr papers
  · exact iff_false_intro (fun h => h s.timely)

end Dogma.Guarantee.Recourse.InnerRoute
