import Dogma.HistoryBenefitsUse



set_option autoImplicit false
namespace Dogma.Personal.Transfer.HistoryBenefits.Delay
open Obligations.Penalty (Selected)
open Forfeit.Writing (Offer samePaper Valid)
open Forfeit.Law (within project covered_iff)
open Forfeit.Law.File.Source (uniform)

def onDelay (b : Bond) : Material → Material
  | .written o p =>
    if uniform o then .written (project o b .delay) p else .written o p
  | m => m

def Applies (b : Bond) (m : Material) (v : Option Selected) : Prop :=
  match m with
  | .written o p =>
    samePaper o=true ∧ uniform o=true ∧ o.debtor=⟨b.debtor,true⟩ ∧
      o.creditor=⟨b.creditor,true⟩ ∧
      (∃ r ∈ o.subject, r.1=b ∧ within r.2 .delay=true) ∧
      o.form≠.oral ∧ o.other=true ∧ p=.yes ∧ v=some ⟨.contract,o.tariff⟩
  | x => Attached b x v

theorem onePaper (o b) : uniform (project o b .delay)=true := by
  unfold project
  split <;> simp [Forfeit.Law.File.Source.uniform_iff]

def select (b : Bond) (m : Material) := read b (onDelay b m)

theorem select_iff (b m v) : select b m=some v ↔ Applies b m v := by
  unfold select
  rw [read_iff]
  cases m with
  | bare | statute => rfl
  | written o p =>
    cases h : uniform o
    · simp [onDelay,h,Applies,Attached]
    · have e : samePaper (project o b .delay)=samePaper o := rfl
      have t : (project o b .delay).tariff=o.tariff := rfl
      simp [onDelay,h,Applies,Attached,e,t,onePaper,covered_iff,and_assoc]

theorem agreed (x : Forfeit.Law.File.Page) (o v)
    (d : x.papers.draft=some o) (p : x.papers.proof=.established) :
    select (Forfeit.Law.File.Source.key x) (.written o .yes)=some (some v) ↔
      Forfeit.Law.File.Source.ruleAt x .delay .agreement=.chosen v := by
  rw [select_iff,Forfeit.Law.File.Source.direct]
  simp [Applies,d,p]

theorem keeps (b m v) (a : read b m=some v) : select b m=some v := by
  rw [read_iff] at a
  rw [select_iff]
  cases m with
  | bare | statute => exact a
  | written o p =>
    obtain ⟨s,u,⟨⟨d,c,m⟩,f,k⟩,t,e⟩ := a
    exact ⟨s,u,d,c,⟨(b,.delay),m,rfl,rfl⟩,f,k,t,e⟩

theorem added (b o p v) :
    (select b (.written o p)=some v ∧ read b (.written o p)=none) ↔
      Applies b (.written o p) v ∧ (b,Forfeit.Trigger.delay) ∉ o.subject := by
  rw [select_iff]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,fun m => ?_⟩
    obtain ⟨s,u,d,c,_,f,k,t,e⟩ := a
    have z := (read_iff ..).mpr (show Attached b (.written o p) v from
      ⟨s,u,⟨⟨d,c,m⟩,f,k⟩,t,e⟩)
    rw [h] at z
    contradiction
  rintro ⟨a,h⟩
  refine ⟨a,?_⟩
  cases z : read b (.written o p)
  · rfl
  · exact False.elim (h ((read_iff ..).mp z).2.2.1.1.2.2)

end Dogma.Personal.Transfer.HistoryBenefits.Delay
