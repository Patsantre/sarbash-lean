import Dogma.Solidarity
import Dogma.CommonShare
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace Dogma.Plural.JointDuty
open Parties



def quota (f : File) (s : SideKind) (r : Reasons)
    (a : Option Agreement) (p : Person) : Option Ratio :=
  if wellFormed f && (f.side s).member p then
    if determined f s r then some ⟨f.face,1⟩
    else match terms .externalBasis f s a with
      | none => some ⟨f.face,(f.side s).ids.length⟩
      | some rows => (amount f s (some rows) p).map (fun n => ⟨n,1⟩)
  else none

def Quota (f : File) (s : SideKind) (r : Reasons) (a : Option Agreement)
    (p : Person) (q : Ratio) :=
  Frame f ∧ p∈(f.side s).ids ∧
    ((determined f s r=true ∧ q=⟨f.face,1⟩) ∨
     (determined f s r=false ∧
       ((terms .externalBasis f s a=none ∧ q=⟨f.face,(f.side s).ids.length⟩) ∨
       ∃ rows n, terms .externalBasis f s a=some rows ∧ Division f s rows ∧
         (p,n)∈rows ∧ q=⟨n,1⟩)))

theorem assigned (f s ys p n) : amount f s (some ys) p=some n ↔
    Division f s ys ∧ (p,n)∈ys := by
  simp [amount_iff,Agrees]
  exact ⟨fun ⟨_,⟨v,rfl⟩,m⟩ => ⟨v,m⟩,fun ⟨v,m⟩ => ⟨ys,⟨v,rfl⟩,m⟩⟩

theorem quota_iff (f s r a p q) : quota f s r a p=some q ↔ Quota f s r a p q := by
  simp only [quota,Quota,←frame_iff,←member_iff]
  cases wellFormed f <;> cases (f.side s).member p <;> cases determined f s r <;>
    cases terms .externalBasis f s a <;>
    simp [Option.map_eq_some',assigned,and_assoc,eq_comm]
  rw [eq_comm,Option.map_eq_some']
  simp only [assigned]
  exact ⟨fun ⟨z,⟨h,m⟩,e⟩ => ⟨h,z,m,e.symm⟩, fun ⟨h,z,m,e⟩ => ⟨z,⟨h,m⟩,e.symm⟩⟩

theorem positiveUnit (f s r a p q) (h : quota f s r a p=some q) : 0<q.count := by
  obtain ⟨_,_,⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,_,_,_,_,rfl⟩⟩⟩ := (quota_iff ..).mp h
  all_goals exact Nat.zero_lt_succ _

theorem asUnits (n : Nat) : (Ratio.mk n 1).integer=some n :=
  (integer_iff ..).mpr ⟨Nat.zero_lt_succ _,Nat.mul_one _⟩

theorem equally (f s p n) (valid : Frame f) (m : p∈(f.side s).ids) :
    amount f s none p=some n ↔ n*(f.side s).ids.length=f.face := by
  rw [amount_iff]
  constructor
  · rintro ⟨xs,⟨_,h|⟨_,w,e,rfl⟩⟩,k⟩
    · cases h
    · simp [equalTable,List.mem_map] at k
      obtain ⟨_,_,_,rfl⟩ := k
      exact e
  · intro v
    have h := computed (f.side s).ids n
    refine ⟨_,⟨⟨valid,h.1,h.2.trans v⟩,.inr ⟨rfl,n,v,rfl⟩⟩,?_⟩
    exact List.mem_map.mpr ⟨p,m,rfl⟩

theorem integral (f s r a p n) :
    limit .externalBasis f s r a p=some n ↔
      ∃ q,quota f s r a p=some q ∧ n*q.count=q.total := by
  by_cases t : wellFormed f=true ∧ (f.side s).member p=true
  · have f0 := (frame_iff f).mp t.1
    have m := (member_iff ..).mp t.2
    simp only [quota,limit,t.1,t.2,Bool.and_self,if_true,due]
    cases determined f s r
    · cases terms .externalBasis f s a with
      | none => simp [equally f s p n f0 m]
      | some ys => cases k : amount f s (some ys) p <;> simp [k,eq_comm]
    · simp [eq_comm]
  · have z : (wellFormed f && (f.side s).member p)=false := by
      simp only [← Bool.not_eq_true,Bool.and_eq_true];exact t
    simp [quota,limit,z]

theorem equalPart (f s r a p q) (pass : determined f s r=false)
    (no : terms .externalBasis f s a=none) :
    quota f s r a p=some q ↔ defaultPart f s p=some q := by
  simp [quota,pass,no,defaultPart]

end Dogma.Plural.JointDuty
