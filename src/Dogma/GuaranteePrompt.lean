import Dogma.GuaranteePrincipalFile


set_option autoImplicit false
namespace Dogma.Guarantee.Review.Principal.Rate
open Guarantee.Call (Request)
abbrev Bound := Duty → Option Moment
def relevant (v : Reading) (d : Duty) := v==Reading.both || d.act==Action.notify
def assess (g : Undertaking) (f : Request) (t : Moment) (xs : List Transfer)
    (v : Reading) (k : Bound) (d : Duty) :=
  if relevant v d && (k d).any (fun a => a.earlier d.ready) then none
  else some (timing (address g f t) (xs.map (message f)) d (k d) v)
def check (g : Undertaking) (f : Request) (t : Moment) (xs : List Transfer)
    (v : Reading) (k : Bound) (d : Duty) :=
  (d.act,done (address g f t) (xs.map (message f)) d,assess g f t xs v k d)
def listFor (g : Undertaking) (f : Request) (t : Moment) (xs : List Transfer)
    (v : Reading) (k : Bound) :=
  (report .actual g t f xs none).map (fun z =>
    (z.allKnown,z.complete,z.due.map (check g f t xs v k)))

theorem hand (g f t xs v k d) :
    (check g f t xs v k d).2.1=true ↔ Performed g f t xs d := performed_iff ..
theorem separate (g f t xs v k d) (i : d.act ≠ .notify) :
    assess g f t xs v k d=some .noSeparateDeadline ↔ v=.noticeOnly := by
  cases v <;> cases h : k d <;> simp [assess,timing,i,relevant,h,Option.any] <;>
    repeat' first | split | simp_all

theorem promptFor (g f t xs v k d) :
    assess g f t xs v k d=some .prompt ↔
    (v=.both ∨ d.act=.notify) ∧ (∀ b, k d=some b → b.earlier d.ready=false) ∧
    ∃ m ∈ xs, m.doc=g.id ∧ m.demand=f.main.demand ∧
      m.sender=g.parties.guarantor ∧ m.recipient=g.parties.principal ∧
      d.ready.through m.time=true ∧ m.time.through t=true ∧ Proves f m d.act ∧
      (m.time=d.ready ∨ ∃ b, k d=some b ∧ m.time.through b=true) := by
  have u : ((k d).any (fun a => a.earlier d.ready))=false ↔
      ∀ b, k d=some b → b.earlier d.ready=false := by cases k d <;> simp [Option.any]
  have base : assess g f t xs v k d=some .prompt ↔
      (v=.both ∨ d.act=.notify) ∧ (k d).any (fun a => a.earlier d.ready)=false ∧
      ∃ m ∈ xs.map (message f), valid (address g f t) d m=true ∧
        (m.time=d.ready ∨ ∃ b, k d=some b ∧ m.time.through b=true) := by
    cases h : relevant v d <;> cases e : (k d).any (fun a => a.earlier d.ready) <;>
      have z := h <;> simp [relevant] at z <;> simp [assess,h,e,prompt_iff,z]
  rw [base,u]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨m,u,x,r⟩
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp u
    simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,copies] at x
    exact ⟨a,j,x.1.1.1.1.1.1,x.1.1.1.1.1.2,x.1.1.1.1.2,x.1.1.1.2,x.1.1.2,x.1.2,x.2,r⟩
  · rintro ⟨a,j,l,w,y,p,b,c,e,r⟩
    refine ⟨_,List.mem_map.mpr ⟨a,j,rfl⟩,?_,r⟩
    simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,copies]
    exact ⟨⟨⟨⟨⟨⟨l,w⟩,y⟩,p⟩,b⟩,c⟩,e⟩
end Dogma.Guarantee.Review.Principal.Rate
