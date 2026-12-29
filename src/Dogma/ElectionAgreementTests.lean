import Dogma.ElectionAgreementLegacy
set_option autoImplicit false
namespace Dogma.MixedElection.History.Both.Examples
open Alternative
def t (n : Nat) : Moment := ⟨8,n⟩
def job : Act := ⟨.doAct,.work 42,1⟩
def cash : Act := ⟨.doAct,.money 13,100⟩
def transferFile : Whole :=
  ⟨⟨41,102,11,21,t 0,t 3,[job,cash],none,.agreement⟩,
   ⟨500,102,41,11,21,31,t 2⟩,21,31,true,true,⟨t 5,none,none⟩,true⟩
def signal (i : Nat) : Cession.Mail.Letter :=
  ⟨transferFile.m,21,11,31,true,true,t 2,some (t i)⟩
def book (i : Nat) (xs : List Event) (deliveryAt := 2) : History :=
  ⟨transferFile,{},t i,xs,[signal deliveryAt]⟩
def say (i who toId : Nat) (a : Act := cash) : Event :=
  ⟨600+i,102,t i,⟨41,who,a,.oral toId false⟩⟩
def give (i who : Nat) (a : Act) (n : Nat) : Event :=
  ⟨700+i,102,t i,⟨41,11,a,.conduct ⟨41,11,who,a.object,n⟩⟩⟩
def dp : Power := ⟨11,.defaultDebtor⟩
def cp : Power := ⟨31,.debtorLate⟩
def owedJob : Bond := ⟨41,102,41,.agreement,11,31,.doAct,.work 42,1⟩
def owedCash : Bond := ⟨41,102,41,.agreement,11,31,.doAct,.money 13,100⟩
def chose := say 1 11 21 job
def fixedJob := Finding.bound chose dp (t 2) (some owedJob)

def retry := say 2 11 31
def confirm := say 3 11 31
def twice := book 3 [retry,confirm]
def bound (e : Event) := Finding.bound e dp e.time (some owedCash)
def cashClaim := Transfer.Answer.afterTransfer (.claim owedCash)

theorem orders :
    Simultaneous.review twice = none ∧
    pairs (book 2 [retry]) = [(.speechFirst,.openChoice dp),(.transferFirst,bound retry)] ∧
    common (book 2 [retry]) = none ∧
    pairs twice = [(.speechFirst,bound confirm),(.transferFirst,bound retry)] ∧
    common twice = some cashClaim ∧
    common (book 3 [retry,say 3 11 31 job]) = none ∧
    pairs (book 3 [chose,retry]) = [(.speechFirst,fixedJob),(.transferFirst,fixedJob)] ∧
    common (book 3 [chose,retry]) = some (.afterTransfer (.claim owedJob)) := by
  repeat' first | apply And.intro | rfl

theorem discharge :
    common (book 4 [retry,confirm,give 4 31 cash 100]) = some (.afterTransfer .discharged) ∧
    common (book 4 [retry,confirm,give 4 31 job 1]) = some cashClaim ∧
    common (book 4 [retry,confirm,give 4 21 cash 100] 2) = some cashClaim ∧
    common (book 4 [retry,confirm,give 4 21 cash 100] 5) = some (.afterTransfer .discharged) ∧
    pairs (book 3 [give 2 31 cash 100]) = [] ∧
    pairs (book 3 [retry,{confirm with uid := retry.uid}]) = [] := by
  repeat' first | apply And.intro | rfl

end Dogma.MixedElection.History.Both.Examples
