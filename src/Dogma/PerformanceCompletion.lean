import Dogma.AcceptanceCases




set_option autoImplicit false
namespace Dogma.Accepted.Completion

inductive Scope where
  | delivery
  | decision (rule : View)
  deriving Repr, DecidableEq

def title (o : Quality.Order) (g : Quality.Event) (faulty other : Bool) (t : Moment) :=
  if !other && g.act.time.through t && (Quality.inspect .alternative o g).finished &&
      !faulty then State.ended else .noConclusion

def read (s : Scope) (f : File) (t : Moment) :=
  match s with
  | .delivery => [title f.order f.goods f.faulty f.otherGround t]
  | .decision v => (answers v f t).map Result.original

theorem direct (f t) : .ended ∈ read .delivery f t ↔
    f.otherGround=false ∧ f.goods.act.time.through t=true ∧ Proper f := by
  simp only [read,title,Proper,Quality.complete_iff,Bool.and_eq_true,Bool.not_eq_true']
  split <;> simp_all [Quality.complete_iff,and_assoc]

theorem independent (f : File) (cut : Moment) (notice : Item Decision) (money : List (Item Sum)) :
    read .delivery {f with decision:=notice,awards:=money} cut=read .delivery f cut := rfl

theorem confirmed (v f t) : State.ended ∈ read (.decision v) f t ↔
    Frame f t ∧ f.decision.what.finalReceipt.allows true=true ∧ f.otherGround=false ∧
    (Proper f ∨ v=.acceptance ∨ v=.qualitySurvives ∧ f.faulty=false) := by
  simp only [read,List.mem_map,answers,←entered_iff]
  cases _h : entered f t
  · simp
  simp only [if_true,List.mem_map]
  constructor
  · rintro ⟨r,⟨k,m,rfl⟩,z⟩
    obtain ⟨u,rfl,w⟩ := (end_iff v f k).mp z
    exact ⟨True.intro,(Evidence.option_iff ..).mp m,u,w⟩
  rintro ⟨_,m,u,w⟩
  exact ⟨consequence v f true,⟨true,(Evidence.option_iff ..).mpr m,rfl⟩,(end_iff ..).mpr ⟨u,rfl,w⟩⟩

theorem corroborated (f t) (h : State.ended ∈ read (.decision .quotation) f t) :
    State.ended ∈ read .delivery f t := by
  obtain ⟨frame,_,u,p⟩ := (confirmed ..).mp h
  have d : f.goods.act.time.through t=true := by
    have e := (entered_iff ..).mpr frame
    simp only [entered,Bool.and_eq_true,and_assoc] at e
    obtain ⟨_,_,_,_,_,_,_,_,l,k,_⟩ := e
    simp only [Moment.before_iff] at l
    simp only [Moment.through_iff] at k ⊢
    omega
  exact (direct ..).mpr ⟨u,d,by simpa using p⟩

theorem divide (f t) (h : Frame f t) (k : State.ended ∈ read .delivery f t) :
    State.ended ∉ read (.decision .quotation) f t ↔
      f.decision.what.finalReceipt=.no ∨ f.decision.what.finalReceipt=.conflict := by
  obtain ⟨u,_,d⟩ := (direct ..).mp k
  rw [show (State.ended ∉ read (.decision .quotation) f t) ↔
          ¬(State.ended ∈ read (.decision .quotation) f t) from Iff.rfl,confirmed]
  cases _j : f.decision.what.finalReceipt <;> simp [Evidence.allows,h,u,d]

namespace Trials
def refusal := {proper with decision:=receipt .no}
def possible := {proper with decision:=receipt .unknown}
theorem casesBook :
    read .delivery refusal ⟨5,1⟩=[.noConclusion] ∧
    read .delivery refusal ⟨5,2⟩=[.ended] ∧
    read (.decision .quotation) refusal ⟨5,2⟩=[] ∧
    read .delivery refusal t=[.ended] ∧
    read (.decision .quotation) refusal t=[.noConclusion] ∧
    read (.decision .acceptance) refusal t=[.remains] ∧
    read (.decision .quotation) possible t=[.noConclusion,.ended] ∧
    read .delivery possible t=[.ended] ∧
    read (.decision .quotation) {proper with decision:=receipt .conflict} t=[] ∧
    read .delivery {proper with goods:=Quality.truck 2 false} t=[.noConclusion] ∧
    read .delivery delayed t=[.noConclusion] ∧
    read (.decision .acceptance) delayed t=[.ended] ∧
    read .delivery accepted t=[.noConclusion] ∧
    read (.decision .qualitySurvives) accepted t=[.remains] ∧
    (Quality.count delayed.order delayed.goods t).openAmount=0 := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Accepted.Completion
