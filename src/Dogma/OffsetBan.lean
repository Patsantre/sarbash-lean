import Dogma.OffsetReasons
import Dogma.OffsetVeto
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Dogma.Offset.Veto

def Established (v : Social) (i : Issue) (s : Statement) :=
  i.law=.yes ∨ (i.contract=.yes ∧ covers i.scope s=true) ∨ guards v i.first i.second=true

theorem prohibits (v : Social) (i : Issue) (s : Statement) (x : Bool × Bool)
    (ok : x ∈ worlds i) (h : Established v i s) : reject v i s x=true := by
  obtain ⟨l,c⟩ := x
  obtain ⟨a,b⟩ := (worlds_iff ..).mp ok
  rcases h with w|⟨w,g⟩|w
  · rw [w] at a
    change l=true at a
    simp [reject,a]
  · rw [w] at b
    change c=true at b
    simp [reject,b,g]
  · simp [reject,w]

theorem established (p v i) (f : Hearing.File) (t) (h : Established v i f.d.notice.what) :
    canNet p v i f t=false := by
  rw [Bool.eq_false_iff,Ne,canNet_iff]
  rintro ⟨u,_⟩
  obtain ⟨l,c,a,b,good⟩ := (choices ..).mp u
  rw [prohibits _ _ _ _ ((worlds_iff ..).mpr ⟨a,b⟩) h] at good
  contradiction



theorem unavoidable (v i s) (someFacts : ∃ x, x ∈ worlds i) :
    barredBy v i s=.yes ↔ Established v i s := by
  rw [barredBy,Evidence.certain_iff,and_iff_right someFacts]
  constructor
  · intro all
    have alternative (u : Evidence) (k : ∃ b, u.allows b=true) :
        u=.yes ∨ u.allows false=true := by
      obtain ⟨b,h⟩ := k
      cases u <;> cases b <;> simp [Evidence.allows] at h ⊢
    obtain ⟨⟨l,c⟩,ok⟩ := someFacts
    obtain ⟨a,b⟩ := (worlds_iff ..).mp ok
    rcases alternative _ ⟨l,a⟩ with t|t
    · exact Or.inl t
    refine Or.inr ?_
    have eliminate (d) (g : i.contract.allows d=true) :
        (d=true ∧ covers i.scope s=true) ∨ guards v i.first i.second=true := by
      have y := all (false,d) ((worlds_iff ..).mpr ⟨t,g⟩)
      simpa [reject] using y
    rcases alternative _ ⟨c,b⟩ with e|e
    · rw [e] at b
      change c=true at b
      cases b
      have a' := eliminate true (by rw [e]; rfl)
      simpa [e] using a'
    · simpa using Or.inr (a:=i.contract=.yes ∧ covers i.scope s=true)
        (by simpa using eliminate false e : guards v i.first i.second=true)
  · exact fun e x good => prohibits v i s x good e

end Dogma.Offset.Veto

namespace Dogma.Offset.Register.Audit.Ban

structure Common where
  statute : Evidence
  agreement : Evidence
  scope : Veto.Terms := {}
  kind : Key → Veto.Kind := fun _ => .other

def common (u : Common) : Veto.Issue :=
  {law:=u.statute,contract:=u.agreement,scope:=u.scope}

def terms (u : Common) (f : Hearing.File) : Veto.Issue :=
  {common u with first:=u.kind f.d.active.b.key,second:=u.kind f.d.passive.b.key}

def registry (r : Registry) (v : Veto.Social) (u : Common) (x : Bool × Bool) : Registry :=
  {r with acts:=fun i => (r.acts i).map fun f => Veto.qualify v (terms u f) f x}



def versions (m : Copies) (r : Registry) (p : Policy) (v : Veto.Social) (u : Common)
    (xs : List Event) (t : Moment) :=
  (Veto.worlds (common u)).map fun x => (x,Detail.audit m (registry r v u x) p xs t)

theorem versions_iff (m r p v u xs t x y) :
    (x,y) ∈ versions m r p v u xs t ↔
    u.statute.allows x.1=true ∧ u.agreement.allows x.2=true ∧
      Detail.audit m (registry r v u x) p xs t=y := by
  rw [versions,List.mem_map]
  constructor
  · rintro ⟨w,legal,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨a,b⟩ := (Veto.worlds_iff ..).mp legal
    exact ⟨a,b,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,(Veto.worlds_iff ..).mpr ⟨a,b⟩,rfl⟩

theorem consistent (m r p v u xs t x y)
    (ok : (x,y) ∈ versions m r p v u xs t) (f : Hearing.File) :
    x ∈ Veto.worlds (terms u f) := by
  obtain ⟨a,b,_⟩ := (versions_iff ..).mp ok
  exact (Veto.worlds_iff ..).mpr ⟨a,b⟩

end Dogma.Offset.Register.Audit.Ban
