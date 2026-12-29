import Dogma.HelperBasisReceipt
set_option autoImplicit false
namespace Dogma.Foreign.HelperBasis.Continuity
open Actor



structure Case where
  frame : Frame
  due : Moment
  debt : Bond
  offer : Item Delivery
  housing : Sublet
  subsisting : Evidence := .unknown
  excuseDelay : Bool := false
  personal : List Source := []
  otherDefect : Bool := false

def caseOf (f : File) (e : Evidence) : Option Case :=
  match f.exhibit with
  | some ⟨b,x,.housing h⟩ =>
    some ⟨f.frame,f.due,b,x,h,e,f.excuseDelay,f.personal,f.otherDefect⟩
  | _ => none

def file (a : Case) (d : Option Moment) : File :=
  ⟨a.frame,a.due,a.excuseDelay,a.personal,a.otherDefect,
    some ⟨a.debt,a.offer,.housing {a.housing with ends:=d}⟩⟩

theorem faithful (f e a) (h : caseOf f e = some a) :
    file a a.housing.ends = f ∧ a.subsisting = e := by
  unfold caseOf at h
  split at h
  · rename_i b x k p
    cases h
    simp [file]
    rw [←p]
  contradiction



def live (a : Case) (d : Option Moment) := d.all a.frame.proposal.time.earlier

def Compatible (a : Case) (d : Option Moment) :=
  (a.housing.ends = none ∨ a.housing.ends = d) ∧
  a.subsisting.allows (live a d) = true




def dates (a : Case) : List (Option Moment) :=
  match a.housing.ends with
  | some t => [some t]
  | none => [some a.frame.proposal.time,none]

def possible (a : Case) :=
  (dates a).filter fun d => a.subsisting.allows (live a d)

theorem possible_iff (a d) :
    d ∈ possible a ↔ d ∈ dates a ∧ Compatible a d := by
  simp only [possible,List.mem_filter,Compatible]
  cases k : a.housing.ends with
  | none => simp
  | some t =>
    simp [dates,k]
    exact fun p _ => p.symm

theorem represents {a d} (h : Compatible a d) :
    ∃ u ∈ possible a, live a u = live a d := by
  cases g : a.housing.ends with
  | some z =>
    have e : some z = d := g.symm.trans (h.1.resolve_left (by simp [g]))
    exact ⟨d,(possible_iff ..).mpr ⟨by simp [dates,g,e.symm],h⟩,rfl⟩
  | none =>
    have y : ∃ u ∈ dates a, live a u = live a d := by
      cases live a d with
      | false =>
        exact ⟨some a.frame.proposal.time,by simp [dates,g],
          by simp [live,Option.all,Moment.earlier]⟩
      | true => exact ⟨none,by simp [dates,g],rfl⟩
    obtain ⟨u,m,k⟩ := y
    exact ⟨u,(possible_iff ..).mpr ⟨m,Or.inl g,by rw [k]; exact h.2⟩,k⟩

theorem sameQuestion (v a s j d u) (h : live a d = live a u) :
    evaluate v (file a d) s j = evaluate v (file a u) s j := by
  have k : interest (file a d) s = interest (file a u) s := by
    simp only [interest,file,unasked,Option.bind,identify,housing,Tenants.active,plain]
    unfold live at h
    simp only [h]
    rfl
  have w (c) : make v (file a d) s c = make v (file a u) s c := by
    simp only [make,assess,k]
    rfl
  have x : make v (file a d) s = make v (file a u) s := funext w
  unfold evaluate
  rw [x]; rfl

end Dogma.Foreign.HelperBasis.Continuity
