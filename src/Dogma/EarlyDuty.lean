import Dogma.EarlyFiles
set_option autoImplicit false
namespace Dogma.Destination.Early

def departs (p es m) (f : File) :=
  matched explanation p es m f && !f.heard.followed




def violation (p : Payment) (es : List Entry) (m : Message) (d : Departures) (fs : List File) :
    Option Evidence :=
  if consistent (.only m) d then
    if enoughToAsk p es && covered m fs then
      some (Evidence.conclude (fs.filter (admissible explanation p es m)) (departs p es m))
    else none
  else some .conflict

theorem established (p es m d fs) :
    violation p es m d fs=some .yes ↔
    Histories (.only m) d ∧ Pool p es ∧ 0<p.units ∧ p.units<principal es ∧ Covers m fs ∧
    (∃ f ∈ fs, Compatible explanation p es m f) ∧
    ∀ f ∈ fs, Compatible explanation p es m f →
      Manifest explanation p es m f.heard ∧ identifiable m es f.papers=true ∧ f.heard.followed=false := by
  have aux : violation p es m d fs=some .yes ↔
      consistent (.only m) d=true ∧ enoughToAsk p es=true ∧ covered m fs=true ∧
      Evidence.conclude (fs.filter (admissible explanation p es m)) (departs p es m)=.yes := by
    unfold violation
    cases consistent (.only m) d <;> cases enoughToAsk p es <;> cases covered m fs <;> simp
  simp [aux,consistent_iff,applies_iff,covers_iff,
    Evidence.certain_iff,List.mem_filter,admissible_iff,departs,matched,chosen_iff,and_assoc]

theorem sameDirection (p es m d fs) (r : Rule) (h : r.view=explanation)
    (bad : violation p es m d fs=some .yes) :
    first r p es m d fs=.target .appointed (directGroup es m.forKey) ∧
    ∀ f ∈ fs, Compatible explanation p es m f → f.heard.followed=false := by
  obtain ⟨a,b,c,e,cov,one,all⟩ := (established ..).mp bad
  refine ⟨(credited ..).mpr ?_, fun f s k => (all f s k).2.2⟩
  rw [h]
  exact ⟨a,b,c,e,cov,one,fun f s k => ⟨(all f s k).1,(all f s k).2.1⟩,rfl⟩

theorem plain (p es m k) :
    Destination.violation p es m k=true ↔
    enoughToAsk p es=true ∧ Possible m k ∧ departs p es m ⟨k,[]⟩=true := by
  simp [Destination.violation,completions_iff,departs,matched,identifiable,clear,and_assoc]

namespace Trials
def ignored := {before with followed:=.no}
def refuse (f : File) := {f with heard:={f.heard with followed:=false}}
def checkDuty (fs : List File) (m := ignored) :=
  violation (paid 100) pair m usual fs

theorem identicalInformation :
    let gap := (0,0,0,100,some Problem.missingDirection)
    applied [known] unobserved=gap ∧ checkDuty [known] unobserved=none ∧
    applied [silent] unobserved=gap ∧ checkDuty [silent] unobserved=none ∧
    applied [known,silent] unobserved=gap ∧ checkDuty [known,silent] unobserved=some .no ∧
    applied [known] (note 8)=toB ∧ checkDuty [known] (note 8)=some .no ∧
    applied [known,known] unobserved=gap := by
  dsimp only; repeat' first | apply And.intro | rfl

theorem earlyRefusal :
    Destination.violation (paid 100) pair ignored (refuse missing).heard=false ∧
    checkDuty [refuse missing]=some .no ∧ applied [refuse missing] ignored=toA ∧
    checkDuty [refuse known]=some .yes ∧ applied [refuse known] ignored=toB ∧
    checkDuty [refuse known,refuse missing]=some .unknown ∧
    checkDuty [refuse collision]=some .conflict ∧
    checkDuty [refuse known] {ignored with followed:=.unknown}=none ∧
    checkDuty [refuse known,known] {ignored with followed:=.unknown}=some .unknown ∧
    checkDuty [refuse missing] {ignored with sent:=⟨2,0⟩}=some .yes ∧
    applied [refuse known] ignored strong=toA ∧ applied [refuse known] ignored quotation=toA := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Destination.Early
