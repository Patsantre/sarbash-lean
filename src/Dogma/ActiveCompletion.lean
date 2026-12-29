import Dogma.ActiveLetters
set_option autoImplicit false
namespace Dogma.Plural.Active.Mail

def Later (v : DemandTime.Clock) (a : FileAt) (c : Moment) (ps : List Packet) (e : Letter) :=
  ∃ p∈letters a c ps,sound v a c p=false ∧
    p.notice.what.received=none ∧ p.notice.time.through e.time=true ∧
    (p.delivery=.unknown ∨ (p.delivery=.no ∧ p.untilDate.earlier e.time=true)) ∧
    e=dated p e.time




def Completion (v a c ps) (ys : List Letter) :=
  (∀ e∈view v a c ps,e∈ys) ∧ (∀ e∈ys,e∈view v a c ps ∨ Later v a c ps e)

theorem noArrival {v a c ps t e} (g : known v a c ps t=true)
    (l : Later v a c ps e) (z : e.time.through t=true) : False := by
  obtain ⟨p,m,k,_,u,j,_⟩ := l
  have h := (List.all_eq_true ..).mp g p m
  simp [k,and_assoc] at h
  rcases h with b|⟨b,_,s⟩
  · simp only [Moment.before_iff,Moment.through_iff] at *
    omega
  rcases j with w|⟨_,d⟩
  · rw [b] at w;contradiction
  simp only [Moment.before_iff,Moment.through_iff] at *
  omega

theorem allDates {v u w a c ps xs z} (h : consider v u w a c ps xs=some z)
    (notFull : valid v a c ps=false) (ys : List Letter)
    (g : Completion v a c ps ys) (d : Coherent a (scope a ⟨ys,xs⟩ c)) :
    z.due=0 ∧ evaluate u w a ⟨ys,xs⟩ c=some z := by
  have i (t) (s : known v a c ps t=true) :
      Local t (scope a ⟨view v a c ps,xs⟩ c).demands (scope a ⟨ys,xs⟩ c).demands := by
    intro e b
    simp only [scope,List.mem_filter]
    apply and_congr _ Iff.rfl
    exact ⟨g.1 e,fun m => (g.2 e m).resolve_right (fun k => noArrival s k b)⟩
  obtain ⟨m,n⟩ := retained h notFull _ i
  exact ⟨m,(evaluate_iff ..).mpr ⟨d,(walk_iff ..).mp n⟩⟩

theorem witness {v u w a c ps xs z} (h : consider v u w a c ps xs=some z) :
    ∃ ys,Completion v a c ps ys ∧ evaluate u w a ⟨ys,xs⟩ c=some z :=
  ⟨view v a c ps,⟨fun _ m => m,fun _ m => Or.inl m⟩,(evaluate_iff ..).mpr ((result ..).mp h).2⟩

end Dogma.Plural.Active.Mail
