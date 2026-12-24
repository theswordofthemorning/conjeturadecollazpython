import CodexBAvocetasTreintaYCinco

/- Codex B · R686 · Avocetas. Se envía cada llegada del nivel h a una excepción nueva del nivel h más treinta y seis. El valor de partida se recupera sin ambigüedad. -/
namespace CodexBAvocetasAjusteDeParidad
open CodexBAvocetasReflejo (retro menos)
open CodexBAvocetasPesoReflejado (cuenta sigue)
open CodexBAvocetasDosBordes (W Derecha)
open CodexBAvocetasLevantarElReflejo (Nivel partir)
open CodexBAvocetasReducirExcepciones (Nueva duplica)
open CodexBAvocetasTreintaYCinco (codigo codifica)
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta

def ajusta (h y : ℕ) := if cuenta (h+1) y%2=0 then 2*y else y
def envia (h y : ℕ) := codigo (ajusta h y)
def recupera (h j : ℕ) :=
  let z := retro 35 (W j)
  if retro (h+1) z=1 then z else menos z

variable {y h : ℕ}

theorem unidad (g : Nivel h y) : ajusta h y%3≠0 := by
  have b := g.1
  unfold ajusta
  split <;> omega

theorem par (g : Nivel h y) :
    retro h (ajusta h y)≠1 ∧ retro (h+2) (ajusta h y)=1 ∧ cuenta (h+2) (ajusta h y)%2=0 := by
  unfold ajusta
  split
  next t =>
    have f := duplica 1 h y
    have k := duplica 1 (h+1) y
    rw [pow_one,add_comm 1 h] at f
    rw [pow_one,show 1+(h+1)=h+2 by omega] at k
    rw [k.1,k.2]
    refine ⟨fun e=>g.2.1 ?_,g.2.2,t⟩
    exact f.1.symm.trans (sigue e 1).1
  next t =>
    have f := sigue g.2.2 1
    rw [f.1,f.2]
    exact ⟨g.2.1,rfl,by omega⟩

theorem vuelve (g : Nivel h y) : recupera h (envia h y)=y := by
  simp only [recupera,envia,(codifica (unidad g)).1]
  unfold ajusta
  split
  · have f := (duplica 1 h y).1
    rw [add_comm 1 h,pow_one] at f
    rw [f,ite_eq_right g.2.1]
    unfold menos
    split <;> omega
  rw [ite_eq_left g.2.2]

theorem nueva (g : Nivel h y) : Nueva (h+36) (envia h y) := by
  obtain ⟨u,l,b⟩ := codifica (unidad g)
  obtain ⟨f,t,v⟩ := par g
  unfold envia
  refine ⟨?_,fun d a h₀=>?_,b⟩
  · rw [Derecha,show h+36+1=35+(h+2) by omega,(partir ..).1,(partir ..).2,u,l]
    exact ⟨t,by omega⟩
  have e := h₀.1
  rw [show d+1=35+h by omega,(partir ..).1,u] at e
  exact f e

theorem distintas {z : ℕ} (u : Nivel h y) (v : Nivel h z) (e : envia h y=envia h z) :
    y=z := by rw [←vuelve u,e,vuelve v]

end CodexBAvocetasAjusteDeParidad
#print axioms CodexBAvocetasAjusteDeParidad.unidad
#print axioms CodexBAvocetasAjusteDeParidad.par
#print axioms CodexBAvocetasAjusteDeParidad.vuelve
#print axioms CodexBAvocetasAjusteDeParidad.nueva
#print axioms CodexBAvocetasAjusteDeParidad.distintas
