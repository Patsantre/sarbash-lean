import Dogma.AlertTransfer


set_option autoImplicit false
namespace Dogma.Personal.Alert.Omission
open Secondary.Warning (Proper)
open Transfer Exceptions

def Absent (f : File) :=
  let p := (atPayment f).p
  (¬ ∃ e ∈ f.letters, Proper p e p.callId p.called f.stop) ∧
  (¬ ∃ k u, p.suit=some (k,u) ∧ ∃ e ∈ f.letters, Proper p e k u f.stop) ∧
  (¬ ∃ k u, p.suit=some (k,u) ∧ ∃ e ∈ f.joined, Proper p e k u f.stop)

theorem silent (f) (h : Absent f) (w) :
    notice w (atPayment f).p f.stop f.letters f.joined=false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,notice_iff]
  rintro (⟨_,e⟩|⟨k,u,a,_,z⟩|r)
  · exact h.1 e
  · exact h.2.1 ⟨k,u,a,z⟩
  · exact h.2.2 r

theorem preserve (v w r f d a b p law rules claim t x) (h : Absent f) :
    oppose v w r f d a b p law rules claim t=some x ↔
    distinctFile f a=true ∧ Papers.bound a b p=true ∧ retains law a.i .title rules=some true ∧
      (∃ z, result a t=some z ∧ matchesDebt (atPayment f) a z claim=true) ∧ x=false := by
  rw [oppose_iff,noLetter v w r (atPayment f) d true (silent f h w)]

theorem allVersions (v w r f d a b p law rules claim t)
    (h : Absent f) (admitted : (oppose v w r f d a b p law rules claim t).isSome=true)
    (v' w' r') :
    oppose v' w' r' f d a b p law rules claim t=some false := by
  apply (preserve _ _ _ _ _ _ _ _ _ _ _ _ _ h).mpr
  cases e : oppose v w r f d a b p law rules claim t with
  | none => simp [e] at admitted
  | some x =>
    obtain ⟨i,j,k,l,_⟩ := (preserve _ _ _ _ _ _ _ _ _ _ _ _ _ h).mp e
    exact ⟨i,j,k,l,rfl⟩

namespace Test
open Against
def quiet := {book with joined:=[],letters:=[]}
def note (p key : Nat) (u : Moment) :=
  {quiet with letters:=[⟨45,11,u,⟨2,p,key⟩⟩]}

theorem changes :
    Absent quiet ∧ excludedAfter quiet=some false ∧ opposeClaim quiet=some false ∧
    excludedAfter book=some true ∧ excludedAfter (note 0 23 ⟨2,0⟩)=some true ∧
    excludedAfter (note 1 23 ⟨2,0⟩)=some false ∧
    excludedAfter (note 0 22 ⟨2,0⟩)=some false ∧
    opposeClaim (note 0 22 ⟨2,0⟩)=some true ∧
    excludedAfter (note 0 23 ⟨2,1⟩)=some false ∧
    excludedAfter quiet {called with key:=13}=none ∧
    excludedAfter quiet called ⟨2,0⟩=none := by
  refine ⟨by simp [Absent,quiet,atPayment],?_⟩
  repeat' first | apply And.intro | rfl

end Test
end Dogma.Personal.Alert.Omission
