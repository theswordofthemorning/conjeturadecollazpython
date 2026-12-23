import CodexBEncuentroAntesDelDescenso

/- Codex B · Con 22 y 21 ascensos, la V del paso 24 y el
   primer descenso del mayor en 35, se fija a voluntad el
   prefijo siguiente del menor. Ambos pueden llegar a 1. -/
namespace CodexBDemoraEntreDosPadres
open Salidas (T iterar sumar)
open CodexBPrimerAscenso (Pico Alto Primera)
open CodexBDosSubidasUnaBajada (subidas juntos)
open CodexBDosPadresEnAscenso (Padres)
open CodexBEncuentroAntesDelDescenso (X Y U datos espera)
open CodexBCartografia (anota)
open CodexBImpulsoDelUltimo (racha)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {s z a b m n : ℕ}
set_option maxHeartbeats 1800000

def Fija (x : ℕ) := Padres x ∧ Pico x 22 ∧ Pico (x/2) 21 ∧
    anota x 24 (x/2) 23 (1,0) ∧ Primera x 35

theorem fija (s : ℕ) : Fija (X s) := by
  obtain ⟨g,p,_⟩ := datos s
  exact ⟨g,(subidas p).1,(subidas p).2,juntos p,(espera s).1⟩

theorem libre (b n : ℕ) :
    ∃ u<2^n, ∀ t, U (u+2^n*t) ≡ b [MOD 2^n] := by
  obtain ⟨u,l,e⟩ := CodexBDosOrdenesUnPeso.fija (by positivity : 0<2^n)
    ((by decide : Nat.Coprime (31381059609*657) 2).pow_right n) 3644282605621 b
  rw [add_comm] at e
  refine ⟨u,l,fun t=>?_⟩
  unfold U
  rw [mul_add,←add_assoc,mul_left_comm (31381059609*657) (2^n)]
  exact (show U u+2^n*((31381059609*657)*t) ≡ U u [MOD 2^n] from
    Nat.add_mul_mod_self_left _ _ _).trans e

theorem determina (p : U s ≡ b [MOD 2^n]) (v : z%3≠0) (B J : ℕ) :
    ∃ t j, B<t ∧ J<j ∧ U (s+2^n*t) ≡ b [MOD 2^n] ∧ iterar j (U (s+2^n*t))=z := by
  obtain ⟨t,j,l,m,e⟩ := CodexBCualquierProgresion.alcanza
    (by positivity : 0<2^n*(31381059609*657)) v (U s) B J
  have u : U (s+2^n*t)=U s+2^n*(31381059609*657)*t := by unfold U;ring
  refine ⟨t,j,l,m,?_,by rwa [u]⟩
  rw [u,mul_assoc (2^n)]
  exact (show U s+2^n*((31381059609*657)*t) ≡ U s [MOD 2^n] from
    Nat.add_mul_mod_self_left _ _ _).trans p

theorem demora (f : 2^n∣U s+1) : Alto (Y s) (34+n) := by
  intro i t l
  by_cases r : i≤34
  · exact (espera s).2 _ t r
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 34 ≤ i)
  rw [CodexBEncuentroAntesDelDescenso.juntos]
  exact (datos s).2.2.2.1.le.trans (racha f (by omega : k≤n)).1

theorem todos (b n B J : ℕ) (v : z%3≠0) :
    ∃ s j, B<s ∧ J<j ∧ Fija (X s) ∧ U s ≡ b [MOD 2^n] ∧
      iterar (35+j) (X s)=z ∧ iterar (34+j) (Y s)=z := by
  obtain ⟨u,_,g⟩ := libre b n
  have f := g 0
  rw [mul_zero,add_zero] at f
  obtain ⟨t,j,x,y,h,e⟩ := determina f v B J
  have r := Nat.le_mul_of_pos_left t (by positivity : 0<2^n)
  exact ⟨u+2^n*t,j,by omega,y,fija _,h,by rw [sumar,
    (CodexBEncuentroAntesDelDescenso.fechas _).1,e],
    by rw [CodexBEncuentroAntesDelDescenso.juntos,e]⟩

theorem ilimitada (n B : ℕ) (v : z%3≠0) :
    ∃ s j, B<s ∧ Fija (X s) ∧ Alto (Y s) (35+n) ∧
      iterar (35+j) (X s)=z ∧ iterar (34+j) (Y s)=z := by
  obtain ⟨s,j,l,_,g,f,h,w⟩ := todos (2^(n+1)-1) (n+1) B (n+1) v
  have u := f.add_right 1
  rw [Nat.sub_add_cancel (by positivity : 0<2^(n+1))] at u
  have t : 2^(n+1)∣U s+1 := Nat.dvd_of_mod_eq_zero
    (Eq.trans u (Nat.mod_self _))
  exact ⟨s,j,l,g,by rw [show 35+n=34+(n+1) by omega];exact demora t,h,w⟩

theorem empate (B : ℕ) (v : z%3≠0) :
    ∃ s j, B<s ∧ Fija (X s) ∧ Primera (Y s) 35 ∧
      iterar (35+j) (X s)=z ∧ iterar (34+j) (Y s)=z := by
  obtain ⟨s,j,l,_,g,f,h,w⟩ := todos 0 1 B 1 v
  exact ⟨s,j,l,g,(CodexBEncuentroAntesDelDescenso.paridad _).mpr f,h,w⟩

end CodexBDemoraEntreDosPadres
#print axioms CodexBDemoraEntreDosPadres.fija
#print axioms CodexBDemoraEntreDosPadres.libre
#print axioms CodexBDemoraEntreDosPadres.determina
#print axioms CodexBDemoraEntreDosPadres.demora
#print axioms CodexBDemoraEntreDosPadres.todos
#print axioms CodexBDemoraEntreDosPadres.ilimitada
#print axioms CodexBDemoraEntreDosPadres.empate
