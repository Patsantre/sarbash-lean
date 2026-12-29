import Dogma.WindUpDutyClaims



set_option autoImplicit false
namespace Dogma.Windup.Duty.Document

structure Deed where
  original : Bond
  promise : Personal.End.Bond
  known : Moment
  proof : Evidence

structure Archive where
  deed : Deed
  suits : List Personal.End.Demand
  noSpecial : Evidence

def Archive.file (a : Archive) : File := ⟨a.deed.promise,a.suits,a.noSpecial⟩
def admissible (a : Archive) (b : Bond) (s : Moment) :=
  a.deed.original==b && a.deed.proof==.yes &&
  a.deed.promise.opens.through a.deed.known && a.deed.known.through s

def Refers (a : Archive) (b : Bond) (s : Moment) :=
  a.deed.original=b ∧ a.deed.proof=.yes ∧
  a.deed.promise.opens.through a.deed.known=true ∧ a.deed.known.through s=true

theorem refers_iff (a b s) : admissible a b s=true ↔ Refers a b s := by
  simp [admissible,Refers,and_assoc]

structure Reading where
  debtor : Option Row
  guarantee : Option Answer
  deriving Repr, DecidableEq

def read (f : Sheet) (c s : Moment) (b : Bond) (a : Archive) : Reading :=
  ⟨inspect f c s b,if admissible a b s then review f c s b a.file else none⟩

theorem debtor_iff (f c s b a r) : (read f c s b a).debtor=some r ↔
    Facts f c s ∧ b ∈ f.debts ∧ Accounted f c b r := inspect_iff ..

theorem backed_iff (f c s b a z) : (read f c s b a).guarantee=some z ↔
    Refers a b s ∧ Correct f c s b a.file z := by
  by_cases m : Refers a b s <;> simp [read,refers_iff,review_iff,m]

theorem agrees (f c s b a z) (h : (read f c s b a).guarantee=some z) :
    (read f c s b a).debtor=some z.account := by
  obtain ⟨_,p,m,_,u,_⟩ := (backed_iff ..).mp h
  exact (debtor_iff ..).mpr ⟨p,m,u⟩

theorem independent (f c s b a a') :
    (read f c s b a).debtor=(read f c s b a').debtor := rfl

theorem unique (f g c t s k b d a z r)
    (h : (read f c s b a).guarantee=some z)
    (p : (read g t k d a).guarantee=some r) : b=d :=
  (((backed_iff ..).mp h).1.1).symm.trans (((backed_iff ..).mp p).1.1)

theorem paid_iff (f c s b a) :
    (read f c s b a).guarantee=some ⟨⟨b.units,0,none⟩,0,.paid⟩ ↔
    Refers a b s ∧ Facts f c s ∧ b ∈ f.debts ∧ Linked f c b a.file ∧ Received b c f.acts b.units := by
  rw [backed_iff,← review_iff,payment_iff]

end Dogma.Windup.Duty.Document
