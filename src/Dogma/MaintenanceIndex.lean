import Dogma.TwoPeriods
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Maintenance.Ordinary



def Assured (z : Facts) :=
  Subject {} z ∧ z.differentLaw=.no ∧ z.legallyEstablished=.yes ∧
  0<z.oldIndex ∧ 0<z.newIndex ∧ 0<z.bond.units ∧ z.bond.debtor≠z.bond.creditor

instance (z : Facts) : Decidable (Assured z) := by
  have h : Assured z ↔ subject {} z=true ∧ z.differentLaw=.no ∧
      z.legallyEstablished=.yes ∧ 0<z.oldIndex ∧ 0<z.newIndex ∧ 0<z.bond.units ∧
      z.bond.debtor≠z.bond.creditor := by rw [subject_iff];rfl
  exact decidable_of_iff _ h.symm

theorem up (z x) : calculate {} z=.increased x ↔
    Assured z ∧ z.oldIndex < z.newIndex ∧ x*z.oldIndex=z.bond.units*z.newIndex := by
  rw [increased_iff]
  constructor
  · rintro ⟨a,b,c,d,e,h,_,_,k,r⟩
    exact ⟨⟨a,b,c,d,Nat.lt_trans d h,e,k⟩,h,r⟩
  · rintro ⟨⟨a,b,c,d,_,e,k⟩,h,r⟩
    exact ⟨a,b,c,d,e,h,by simp,by simp,k,r⟩

theorem flat (z) : calculate {} z=.noIncrease ↔
    Assured z ∧ z.newIndex ≤ z.oldIndex := by
  simp only [calculate,Assured,← subject_iff,initiated]
  split
  · simp_all
  · split
    · simp_all
    · split
      · simp_all [Nat.pos_iff_ne_zero];intros;simp_all
      · split
        · simp_all [Nat.pos_iff_ne_zero]
        · cases (scale z).exact z.bond.units <;> simp_all <;> omega

theorem ready (z) (k : Assured z) (higher : z.oldIndex<z.newIndex) :
    calculate {} z =
      match (scale z).exact z.bond.units with
      | some x => .increased x
      | none => .precision := by
  obtain ⟨a,b,c,d,e,h,j⟩ := k
  simp [calculate,(subject_iff ..).mpr a,b,c,Nat.ne_of_gt d,Nat.ne_of_gt e,Nat.ne_of_gt h,
    j,Nat.not_le_of_lt higher,initiated]
  cases (scale z).exact z.bond.units <;> rfl

theorem remainder (z) (k : Assured z) (higher : z.oldIndex<z.newIndex) :
    calculate {} z=.precision ↔ ¬∃ x, x*z.oldIndex=z.bond.units*z.newIndex := by
  constructor
  · rintro h ⟨x,e⟩
    rw [(up z x).mpr ⟨k,higher,e⟩] at h;cases h
  · intro h
    rw [ready z k higher]
    cases g : (scale z).exact z.bond.units
    · rfl
    · exact False.elim (h ⟨_,((Scale.exact_iff ..).mp g).2⟩)

def multiply (z : Facts) (m : Nat) :=
  {z with oldIndex:=z.oldIndex*m,newIndex:=z.newIndex*m}

theorem invariant (z : Facts) (m x : Nat) (p : 0<m) :
    calculate {} (multiply z m)=.increased x ↔ calculate {} z=.increased x := by
  rw [up,up]
  have q : Assured (multiply z m) ↔ Assured z := by
    simp [Assured,multiply,Subject,Nat.mul_pos_iff_of_pos_right p]
  rw [q]
  simp only [multiply,←Nat.mul_assoc]
  have less : z.oldIndex*m < z.newIndex*m ↔ z.oldIndex < z.newIndex :=
    ⟨Nat.lt_of_mul_lt_mul_right,fun e => Nat.mul_lt_mul_of_pos_right e p⟩
  have eq (i j : Nat) : i*m=j*m ↔ i=j := ⟨Nat.mul_right_cancel p,fun h => by rw [h]⟩
  rw [less,eq]

theorem projectedDomain (z c cost s) (h : Periods.projected z c cost=some s) :
    Assured z ∧ Periods.mapped z c=true := by
  obtain ⟨d,g⟩ := (Periods.projected_iff ..).mp h
  refine ⟨?_,d⟩
  rcases g with ⟨n,b,_⟩|⟨k,_⟩
  · exact ((up ..).mp ((increased_iff ..).mpr b)).1
  · exact ((flat ..).mp k).1
end Dogma.Maintenance.Ordinary
