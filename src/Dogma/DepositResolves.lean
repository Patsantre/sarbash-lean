import Dogma.RefusedClear
import Dogma.Defects


set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Deposit.Price.Ending

def over (r : Route) (xs : Tape) (t : Moment) :=
  r.ends.any (·.through t) || has (part xs t) .clear

def Over (r : Route) (xs : Tape) (t : Moment) :=
  (∃ v,r.ends=some v ∧ v.through t=true) ∨
  ∃ e∈xs,e.time.through t=true ∧ e.what.move=.clear

theorem ended (r xs t) : over r xs t=true ↔ Over r xs t := by
  cases h : r.ends <;> simp [over,Over,h,Option.any,has_iff,part_iff,and_assoc]

def can (r : Route) (d : Contribution) (xs : Tape) (t : Moment) (k : Payee) :=
  if hear r (some d) xs t=some (.lodged .held) then
    some (k==.buyer || over r xs t)
  else none

theorem right (r d xs t k) : can r d xs t k=some true ↔
    hear r (some d) xs t=some (.lodged .held) ∧ (k=.buyer ∨ Over r xs t) := by
  simp [can,Defects.if_result,ended]

theorem openAt (r d xs t v) (h : hear r (some d) xs t=some (.lodged .held))
    (i : r.ends=some v) :
    can r d xs t .seller=some true ↔ v.through t=true := by
  rw [right]
  constructor
  · rintro ⟨_,no|⟨w,a,b⟩|⟨e,m,s,c⟩⟩
    · cases no
    · rw [i] at a; cases a; exact b
    rw [consistent _ _ _ _ _ h e ((part_iff ..).mpr ⟨m,s⟩) c v i]
    exact s
  exact fun k => ⟨h,.inr (.inl ⟨v,i,k⟩)⟩

theorem held (r d xs t) (h : hear r (some d) xs t=some (.lodged .held)) :
    Accounted (file r d) d xs t .held := by
  obtain ⟨_,y,a,_,_,_,b⟩ := (depositedAt ..).mp h
  have k : d=y := by
    unfold seen at a
    cases j : d.accepted && d.receipt.time.through t <;>
      simp [Option.filter,j] at a
    exact a
  exact k.symm ▸ b

theorem ordinary (r d xs t k) (h : r.ends=none) :
    can r d xs t k=some true ↔ possible r d xs t k=true := by
  have no : compulsory (file r d)=false := by simp [compulsory,file,Option.any]
  rw [right,request,Directions.available_iff]
  apply and_congr_right
  intro g
  simp [held _ _ _ _ g,after_clear _ _ no,Over,h,part_iff,and_assoc]

theorem distinction (r d xs t) :
    (can r d xs t .seller=some true ∧ possible r d xs t .seller=false) ↔
    hear r (some d) xs t=some (.lodged .held) ∧
    (∃ v,r.ends=some v ∧ v.through t=true) ∧ ¬∃ e∈xs,e.time.through t=true ∧ e.what.move=.clear := by
  have no : compulsory (file r d)=false := by simp [compulsory,file,Option.any]
  have neg (b : Bool) : b=false ↔ ¬b=true := by cases b <;> decide
  rw [neg,request,Directions.available_iff,right,and_assoc]
  apply and_congr_right
  intro g
  simp [held _ _ _ _ g,after_clear _ _ no,Over,part_iff,and_assoc,g]
  exact fun c x m u a => False.elim (c x m u a)
end Dogma.Deposit.Price.Ending
