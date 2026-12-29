import Dogma.AnyTime
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Priority.AnyTime

def Identified (b : Bond) (t : Moment) (q : Search) :=
  b=q.debt ∧ t=q.asOf

def Reviewed (b : Bond) (t : Moment) (q : Search) :=
  Identified b t q ∧ q.needed=true ∧ q.completeness=.yes

def Reason (b : Bond) (t : Moment) (q : Search) : Answer → Prop
  | .anotherFile => ¬Identified b t q
  | .unnecessary => Identified b t q ∧ q.needed=false
  | .incomplete e => Identified b t q ∧ q.needed=true ∧ e=q.completeness ∧ e≠.yes
  | .prior xs => Reviewed b t q ∧ xs=obstructions b q ∧ xs≠[]
  | .incompatibleNature => Reviewed b t q ∧ obstructions b q=[] ∧ q.incompatible=true
  | .general r => Gap b t q ∧ r=⟨314,0⟩

theorem explained (b t q a) : consult b t q=a ↔ Reason b t q a := by
  unfold consult
  split
  · rename_i bad
    have z : ¬Identified b t q := by
      rintro ⟨rfl,rfl⟩; simp at bad
    have g : ¬ Gap b t q := fun u => z ⟨u.1.symm,u.2.1.symm⟩
    cases a <;> simp [Reason,Reviewed,z,g]
  rename_i eq
  simp at eq
  have z : Identified b t q := ⟨eq.1.symm,eq.2.symm⟩
  have known : Gap b t q ↔ q.needed=true ∧ q.completeness=.yes ∧
      obstructions b q=[] ∧ q.incompatible=false := by
    simp only [Gap,←gaps,and_iff_right eq.1,and_iff_right eq.2]
  cases h : q.needed
  · cases a <;> simp [Reason,Reviewed,z,known,h]
  by_cases ok : q.completeness=.yes
  · by_cases empty : obstructions b q=[]
    · cases k : q.incompatible <;> cases a <;> simp [Reason,Reviewed,z,known,h,ok,empty,k,standard]
      exact eq_comm
    cases a <;> simp [Reason,Reviewed,z,known,h,ok,empty]
    exact ⟨fun p => ⟨p.symm,p ▸ empty⟩,fun p => p.1.symm⟩
  cases a <;> simp [Reason,Reviewed,z,known,h,ok]
  exact ⟨fun p => ⟨p.symm,p ▸ ok⟩,fun p => p.1.symm⟩

theorem other (b t q x) (foreign : x.debt≠b ∨ x.issue≠.time) :
    consult b t {q with notes:=x::q.notes}=consult b t q := by
  have skip : relevant b x=false := by
    rcases foreign with u|u <;> simp [relevant,u]
  have keep : obstructions b {q with notes:=x::q.notes}=obstructions b q := by
    simp [obstructions,List.filter_cons,skip]
  simp only [consult,keep]
end Dogma.Priority.AnyTime
