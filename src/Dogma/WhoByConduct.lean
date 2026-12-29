import Dogma.WhoByEvent




set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Plural.Formation.Originating
open Parties

def tort : Statute := ⟨[],[.caused],[.owner]⟩
def damage (a : Conduct) : Fact :=
  ⟨⟨a.event,a.thing⟩,a.actor,if a.caused then .caused else .acted⟩
def owners (h : Incident) := [h.first,h.second]
def actors (h : Incident) := h.acts.map Conduct.actor
def title (h : Incident) (k : Person) : Fact := ⟨⟨h.episode,h.title⟩,k,.owner⟩

def history (h : Incident) : EvidenceFile :=
  ⟨⟨h.episode,h.damaged⟩,actors h ++ owners h,
    h.acts.map damage ++ (owners h).map (title h),.yes,h.willing⟩

theorem responsible (h d) :
    Has (history h) d .caused ↔ ∃ a ∈ h.acts,
      a.event=h.episode ∧ a.thing=h.damaged ∧ a.actor=d ∧ a.caused=true := by
  simp only [Has,history,Joint.append,List.mem_map,damage,title,Fact.mk.injEq,
    Episode.mk.injEq]
  simp [and_assoc]

theorem title_iff (h k) :
    Has (history h) k .owner ↔ k ∈ owners h ∧ h.title=h.damaged := by
  have aux (p : Bool) : (if p then Feature.caused else .acted) ≠ .owner := by cases p <;> decide
  simp only [Has,history,Joint.append,List.mem_map,damage,title,Fact.mk.injEq,
    Episode.mk.injEq,aux]
  simp [and_left_comm,and_assoc,and_comm]

theorem names (h d k) :
    Selects (history h) tort d k ↔
      d ≠ k ∧ (∃ a ∈ h.acts, a.event=h.episode ∧ a.thing=h.damaged ∧ a.actor=d ∧ a.caused=true) ∧
      k ∈ owners h ∧ h.title=h.damaged := by
  simp only [Selects,Circumstance,tort,List.mem_cons,List.not_mem_nil,or_false]
  simp only [false_implies,forall_const,true_and,forall_eq,responsible,title_iff]
  constructor
  · exact fun v => v.2.2.2
  · rintro ⟨n,⟨a,p,e,t,d',c⟩,m,g⟩
    exact ⟨fun _ => True.intro, Joint.append.mpr (.inl (List.mem_map.mpr ⟨_,p,d'⟩)),
      Joint.append.mpr (.inr m),n,⟨_,p,e,t,d',c⟩,m,g⟩

theorem disjoint {xs ys : List Person} (x : Many.Distinct xs) (y : Many.Distinct ys)
    (sep : ∀ d ∈ xs, d ∉ ys) : Many.Distinct (xs++ys) := by
  induction x with
  | nil => exact y
  | @cons a as out _ ih =>
    refine .cons ?_ (ih (fun d p => sep d (List.mem_cons_of_mem _ p)))
    intro p
    exact (Joint.append.mp p).elim out (sep a (List.mem_cons_self ..))

theorem proper_history {z h f} (r : injury z h = some f) : Proper (history h) tort := by
  obtain ⟨w,_,_,_,distinct,_,events,_⟩ := (incident_iff ..).mp r
  refine ⟨rfl,by decide,by decide,disjoint distinct w.2.1 ?_,?_⟩
  · intro d p
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp p
    exact w.2.2.1 _ (events a m).1
  · intro a p _
    rcases Joint.append.mp p with s|s
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp s
      exact Joint.append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩))
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp s
      exact Joint.append.mpr (.inr m)

theorem old_injury {z h f} (r : injury z h = some f) (d k) :
    (∃ pairs, parties (history h) tort = some pairs ∧ (d,k) ∈ pairs) ↔ external f d k = true := by
  rw [parties_iff,and_iff_right (proper_history r),names,endpoints]
  obtain ⟨w,_,t,_,_,all,events,rfl⟩ := (incident_iff ..).mp r
  constructor
  · rintro ⟨_,⟨a,u,_,_,rfl,_⟩,m,_⟩
    exact ⟨(events a u).1,m⟩
  · rintro ⟨p,m⟩
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp (all d p)
    obtain ⟨_,e,g,c⟩ := events a u
    exact ⟨fun q => w.2.2.1 _ p (q.symm ▸ m),⟨a,u,e,g,rfl,c⟩,m,t⟩

end Dogma.Plural.Formation.Originating
