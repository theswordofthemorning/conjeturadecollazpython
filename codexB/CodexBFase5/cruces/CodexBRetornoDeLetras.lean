import CodexBOchoFilas

/- Codex B · R182–183. Las ocho fórmulas son primeros retornos
   reales a los sitios. Cada viajero tiene una entrada común a
   la segunda fecha. -/
namespace CodexBRetornoDeLetras
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras
open CodexBOchoFilas
open CodexBEncuentroDieciseis (viajero en)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {w x y z i j : ℕ}
set_option maxHeartbeats 1500000

theorem concreta_de (p : Sitio z) :
    lee z=(tabla (fila z)).letra ∧ U z%9=(tabla (fila z)).fin ∧ Sitio (U z) ∧
    peso (largo z) z = impares z := by
  have a : ∃ f n, z = inicio f n := ⟨_,_,origen p⟩
  obtain ⟨f,n,rfl⟩ := a
  obtain ⟨g,e,_⟩ := concreta f n
  obtain ⟨v,t⟩ := avanza f n
  rw [v,impares,g]
  exact ⟨e,(modulos f n).1,(modulos f n).2,t⟩

theorem sitio (p : Sitio z) : Sitio (U z) := (concreta_de p).2.2.1

theorem datos (p : Sitio z) :
    (tabla (fila z)).letra=lee z ∧ (tabla (fila z)).fin=tipo (lee (U z)) := by
  rw [de_sitio (sitio p)]
  exact ⟨(concreta_de p).1.symm,(concreta_de p).2.1.symm⟩

theorem legal (p : Sitio z) : admite (lee z) (lee (U z)) :=
  (permitida ..).mpr ⟨_,datos p⟩

theorem pareja (p : Sitio x) (q : Sitio y) (a : pos (lee x)=pos (lee y))
    (b : tipo (lee (U x))=tipo (lee (U y))) : fila x=fila y := by
  apply identifica
  · rw [(datos p).2,(datos q).2,b]
  rw [(datos p).1,(datos q).1,a]

theorem plazo (z : ℕ) : 0<largo z ∧ largo z≤4 :=
  ⟨(cotas _).1,(cotas _).2.1⟩

theorem primera (p : Sitio z) (l : 0 < i) (r : i<largo z) : ¬Sitio (iterar i z) := by
  obtain ⟨f,n,rfl⟩ := (show ∃ f n, z = inicio f n from ⟨_,_,origen p⟩)
  rw [largo,(concreta f n).1] at r
  exact intermedia f n l r

theorem dos (p : viajero w) :
    4*iterar 2 w=9*w+5 ∧ iterar 2 w%9=8 ∧ peso 2 w=2 := by
  have h := CodexBNudoDeV.cuatro (en p)
  have r : T w=(3*w+1)/2 := by rw [T,ite_eq_right (by omega)]
  have a : T w%2=1 := by omega
  have f : iterar 2 w=(3*T w+1)/2 := by
    rw [iterar,iterar,iterar,T,ite_eq_right (by omega)]
  refine ⟨by omega,by omega,?_⟩
  rw [peso,peso,peso,a,show w%2=1 by omega]

theorem comun (p : viajero w) : Sitio (iterar 2 w) ∧ lee (iterar 2 w)=.D := by
  have r := (dos p).2.1
  have g : iterar 2 w%4≠0 := by
    intro h
    have u : peso 2 (iterar 2 w)=0 := by
      generalize iterar 2 w=z at *
      rw [peso,peso,peso,T,ite_eq_left (by omega)]
      omega
    have a := CodexBDieciochoImpares.inicio (en p) (by decide : 0<2+2) (by decide)
    rw [Cota.sumaPeso,u,(dos p).2.2] at a
    exact absurd a (by decide)
  exact ⟨.inr r,by rw [lee,ite_eq_right (by omega),ite_eq_left g]⟩

theorem sobrevive (p : viajero w) : CodexBTodasLasUniones.Union (iterar 2 w) :=
  CodexBTodasLasUniones.sitio (comun p).1

theorem inyectiva (p : viajero x) (q : viajero y) (a : iterar 2 x = iterar 2 y) : x=y := by
  have := (dos p).1
  have := (dos q).1
  omega

end CodexBRetornoDeLetras
#print axioms CodexBRetornoDeLetras.concreta_de
#print axioms CodexBRetornoDeLetras.legal
#print axioms CodexBRetornoDeLetras.pareja
#print axioms CodexBRetornoDeLetras.primera
#print axioms CodexBRetornoDeLetras.dos
#print axioms CodexBRetornoDeLetras.comun
#print axioms CodexBRetornoDeLetras.sobrevive
#print axioms CodexBRetornoDeLetras.inyectiva
