import CodexBAlargaLaSegunda

/- Codex B · La mitad es el único viajero menor en toda la bola.
   El tamaño de la bola se escoge después de fijar la distancia.
   Al mirar desde la mitad, la misma exclusión se hereda hacia abajo. -/
namespace CodexBUnaSolaMitad
open Salidas (iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBRectasConUnaV (Lista padres)
open CodexBLongitudDelVector (distancia exacta)
open CodexBAlargaLaSegunda (Y salto alarga)
open CodexBCadenaDeRelevos (cadena concatena)
open CodexBCartografia (Ruta ventana marca tope)
open CodexBDistanciaConCoordenadas (olvida registra)
open CodexBRedDeOmar (Minima)
open CodexBCuatroEnlaces (cuatro ruta)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x y m R b L k i j : ℕ} {u : ℤ × ℤ}
set_option maxHeartbeats 2600000

structure Datos (x m R : ℕ) : Prop where
  lista : Lista m (45*R) x
  racha : 2^(45*R-(m+2))∣iterar (m+2) x+1

theorem reconoce (a : Datos x m R) (p : viajero y) (q : y<x)
    (v : i≤45*R) (w : j≤45*R) (f : iterar i x = iterar j y) :
    y=x/2 ∧ m+2 ≤ i ∧ j+1 = i ∧ peso j y=peso i x := by
  obtain ⟨_,e⟩ := a.lista.origen15
  exact CodexBDespuesDeLaV.aislada (by have := a.lista.largo;omega)
    a.lista.impares a.lista.pares e p q a.racha (by omega) f.symm
    (by have := Cota.tope j y;omega)

theorem coordenadas (a : Datos x m R) (q : y<x)
    (h : k≤R) (e : Ruta (ventana 45) x y k u) :
    y=x/2 ∧ u=(1,0) ∧ distancia m≤k := by
  obtain ⟨i,g,j,l,f⟩ := tope e
  have v : viajero y := by
    have E := CodexBCadenaDeRelevos.invierte (olvida e)
    cases k with
    | zero => rw [cadena] at E;omega
    | succ k => exact (Exists.choose_spec E).1.1
  obtain ⟨Y,_,r,t⟩ := reconoce a v q (by omega) (by omega) f.1
  have U : u=(1,0) := by
    rw [←f.2]
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub,marca] <;> omega
  refine ⟨Y,U,?_⟩
  rw [Y,U] at e
  obtain ⟨_,_,p,s,_⟩ := padres a.lista
  exact (exacta p s (by have := a.lista.largo;omega)
    a.lista.impares a.lista.pares).2 _ e

theorem unica (a : Datos x m R) (q : y<x)
    (h : k≤R) (e : cadena 45 k x y) : y=x/2 ∧ distancia m≤k := by
  obtain ⟨_,z⟩ := registra e
  have f := coordenadas a q h z
  exact ⟨f.1,f.2.2⟩

theorem ida (a : Datos x m R) : Ruta (ventana 45) x (x/2) (distancia m) (1,0) := by
  obtain ⟨_,_,p,s,_⟩ := padres a.lista
  exact (exacta p s (by have := a.lista.largo;omega)
    a.lista.impares a.lista.pares).1

theorem hereda (a : Datos x m R) (q : y<x/2) (l : distancia m+k≤R) :
    ¬cadena 45 k (x/2) y := by
  intro h
  have g := (padres a.lista).2.2.2.2.2
  have := (unica a (by omega) l (concatena (olvida (ida a)) h)).1
  omega

theorem anterior (a : Datos x m R) (h : 3≤R) : Minima x := by
  by_contra f
  obtain ⟨y,z,i,j,q,r,s,u,v,_⟩ := CodexBNoventaYOcho.plazos f
  obtain ⟨p,e⟩ := ruta r
  obtain ⟨o,g⟩ := ruta s
  have t := o.mpr (p.mp (padres a.lista).2.2.1)
  have := (reconoce a t q.2.1 (by omega) (by omega) (e.trans g.symm)).2.2.1
  omega

theorem ambas (a : Datos x m R) (l : distancia m+4≤R) :
    Minima x ∧ Minima (x/2) := by
  refine ⟨anterior a (by omega),?_⟩
  by_contra f
  obtain ⟨y,q,e⟩ := cuatro (padres a.lista).2.2.2.1 f
  exact hereda a q l e

theorem elige (h : 44≤m) (p : 1≤R) :
    ∃ v<salto m (45*R) (45*R-(m+2)), ∀ t,
      Datos (Y m (45*R) (45*R-(m+2)) v t) m R := by
  obtain ⟨v,u,g⟩ := alarga h (by omega : 2≤45*R) (45*R-(m+2))
  exact ⟨v,u,fun t=>⟨(g t).1,(g t).2⟩⟩

end CodexBUnaSolaMitad
#print axioms CodexBUnaSolaMitad.coordenadas
#print axioms CodexBUnaSolaMitad.unica
#print axioms CodexBUnaSolaMitad.ida
#print axioms CodexBUnaSolaMitad.hereda
#print axioms CodexBUnaSolaMitad.ambas
#print axioms CodexBUnaSolaMitad.elige
