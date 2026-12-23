import CodexBAristaLocal

/- Codex B · El intercepto de la ley afín local da una segunda
   aplicación de los admisibles. Sólo utiliza centros enteros. -/
namespace CodexBLimiteL
open Filter Salidas CodexBEntorno CodexBCima CodexBCopia CodexBEntrada
open CodexBRecorrido CodexBProyectar CodexBBajada CodexBFlechaAfin CodexBFila
open CodexBAristaLocal CodexBCimaAfin IgualdadIdentitaria
variable {x y z : ℕ}

theorem existe (p : Admite x) : ∃ y, Admite y ∧ Afin L x y := by
  by_cases r : Repite x
  · obtain ⟨X,_,_,_,_,_,_,u,l,g,h,v,w⟩ := CodexBBaseLocal.ciclo p r
    obtain ⟨s,t⟩ := CodexBAristaLocal.cierre g h.zona l v w h.zona u
    obtain ⟨y,a,e⟩ := proyecta g s
    exact ⟨y,e.admite.mp (adm u),proyectada h e t⟩
  obtain ⟨C,_,q⟩ := acotada (cima_afin x)
  obtain ⟨X,_,_,_,_,_,u,_,g,h,l,v⟩ := CodexBBaseLocal.fuga p r C
    (P:=fun z=>cima z≤C*z) q
  obtain ⟨s,t⟩ := interior g h.zona u (v.trans l)
  obtain ⟨y,a,e⟩ := proyecta g s
  exact ⟨y,e.admite.mp (adm u),proyectada h e t⟩

open Classical in
noncomputable def limite (x : ℕ) := if p : Admite x then (existe p).choose else x

theorem ambos (p : Admite x) : Admite (limite x) ∧ Afin L x (limite x) := by
  rw [limite,dite_eq_left p]
  exact (existe p).choose_spec

theorem ley (p : Admite x) : Afin L x (limite x) := (ambos p).2
theorem admisible (p : Admite x) : Admite (limite x) := (ambos p).1

theorem regular (x : ℕ) : Afin L x (limite x) := by
  by_cases p : Admite x
  · exact ley p
  rw [limite,dite_eq_right p]
  refine ⟨6,6,seis 1,seis 1,⟨0,0,fun _=>rfl⟩,?_⟩
  intro t _
  exact ite_eq_right (show ¬Admite (x+6*t) from
    fun w=>p ((CodexBEntornoZona.admite6 x _ (dvd_mul_right 6 t)).mp w))

theorem inyectiva : Function.Injective limite := by
  intro x y e
  have h := regular x
  rw [e] at h
  exact h.inyectiva (regular y) total

theorem iterada (x n : ℕ) : Afin (L^[n]) x (limite^[n] x) := by
  induction n with
  | zero => exact Afin.id x
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ' L]
    exact ih.comp (regular _)

theorem conserva (p : Admite x) (n : ℕ) :
    Admite (limite^[n] x) ∧ Identicos x (limite^[n] x) := by
  refine ⟨?_,(iterada x n).centro⟩
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact admisible ih

end CodexBLimiteL

#print axioms CodexBLimiteL.existe
#print axioms CodexBLimiteL.ley
#print axioms CodexBLimiteL.inyectiva
#print axioms CodexBLimiteL.iterada
#print axioms CodexBLimiteL.conserva
