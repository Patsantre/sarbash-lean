import Dogma.FilingSeriesAmount
set_option autoImplicit false
namespace Dogma.Optional.Filing.Nominal.Presentation.Series
open Alternative Time Demand

def Conclusion (u : Unit) (r : Rule) (f : File) (s : Step) (xs : List Tender)
    (q : Tender) (y : Line) :=
  Book f s xs q ∧ y.earlier=paid xs ∧
    (y.duty=.yes ↔ Window r f.i s ∧ Required u f xs q) ∧
    (y.duty=.priority ↔ right r f.i s=.priority ∧ Required u f xs q) ∧
    (y.taken=true ↔ Taken f q) ∧ (∀ a, y.account=some a ↔ Posts f xs q a)

theorem tie {u r f s xs q y} (h : read u r f s xs q=some y) :
    y.duty=.priority ↔ right r f.i s=.priority ∧ Required u f xs q := by
  have k := (facts h).1
  rw [read,if_pos ((book_iff ..).mpr k)] at h
  cases Option.some.inj h
  simp only [restrict_priority,allows_iff]

theorem read_iff (u r f s xs q y) : read u r f s xs q=some y ↔ Conclusion u r f s xs q y := by
  constructor
  · intro h
    obtain ⟨k,l,m,n⟩ := facts h
    exact ⟨k,l,m,tie h,n⟩
  · rintro ⟨k,b,d,a,e,j⟩
    obtain ⟨z,w⟩ := (available u r ..).mpr k
    obtain ⟨_,b',d',e',j'⟩ := facts w
    have g : z.duty=y.duty := by
      have y1 := d'.trans d.symm
      have y2 := (tie w).trans a.symm
      cases u1 : z.duty <;> cases u2 : y.duty <;> simp [u1,u2] at y1 y2 ⊢
    have l : z.account=y.account := by
      have p (x) := (j' x).trans (j x).symm
      cases c : z.account with
      | some x => exact ((p x).mp c).symm
      | none =>
        cases v : y.account with
        | none => rfl
        | some x => rw [(p x).mpr v] at c; contradiction
    have u1 : z.taken=y.taken := Bool.eq_iff_iff.mpr (e'.trans e.symm)
    have m := b'.trans b.symm
    rw [w]
    cases z
    cases y
    simp only [Option.some.injEq,Line.mk.injEq]
    exact ⟨m,g,u1,l⟩

theorem single {r f s q y} (ok : read .original r f s [] q=some y) :
    (examine r f s).duty=some y.duty ∧ y.earlier=0 ∧
      y.taken=received f ∧ (∀ a, y.account=some a → a=account f) := by
  obtain ⟨k,e,_,tk,l⟩ := facts ok
  have h : f.i.h.tender=some q := k.2.1
  have a : order f q=true := (order_iff ..).mpr k.2.2.2.2.1.1
  have start := (nonempty k).2.2
  have rcv : y.taken=received f :=
    Bool.eq_iff_iff.mpr (tk.trans (by rw [Filing.received_iff _ _ h,and_iff_right k.2.2.2.2.1]))
  refine ⟨?_,e,rcv,?_⟩
  · rw [read,if_pos ((book_iff ..).mpr k)] at ok
    cases Option.some.inj ok
    have sep : (Unit.original == Unit.residual)=false := rfl
    simp [examine,must,first_iff,k.1,due,proposal,h,a,start,allows,Option.any,sep]
  · intro a u
    rcases (l a).mp u with ⟨j,g⟩|⟨p,g⟩
    · have t : received f=true := rcv ▸ tk.mpr j
      simp [g,account,t,h,paid,size]
    · have no : received f≠true := by
        rw [←rcv,Ne,tk]
        rintro ⟨b,d,_⟩
        rw [p] at d
        contradiction
      simp [g,account,no,paid]

def review (u r f s xs q) := (examine r f s,read u r f s xs q)

theorem original (u r f s xs q) :
    (review u r f s xs q).1.file=check r f s ∧
    (review u r f s xs q).1.duty=must r f ∧
    (review u r f s xs q).1.byTerms=holder f.i.x f.i.z := ⟨rfl,rfl,rfl⟩

end Dogma.Optional.Filing.Nominal.Presentation.Series
