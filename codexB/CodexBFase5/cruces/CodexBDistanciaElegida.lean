import CodexBMinimoDeLaPareja

/- Codex B · Distancia prescrita y radio de observación independiente.
   Raíz → padre 65535 → 45R+29 bits y 45R+43 tritos. -/
namespace CodexBDistanciaElegida
open Salidas (iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBRectasConUnaV (padres)
open CodexBAlargaLaSegunda (Y salto)
open CodexBLongitudDelVector (distancia precio)
open CodexBCadenaDeRelevos (cadena)
open CodexBUnaSolaMitad (Datos coordenadas elige ida)
open CodexBCartografia (Ruta ventana)
open CodexBRedDeOmar (Minima)
open CodexBCincoDescartes (Descarta)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x y R D k : ℕ} {u : ℤ × ℤ}

def largo (D : ℕ) := 24+20*(D/2)+D%2
def periodo (R : ℕ) := 2^(45*R+29)*3^(45*R+43)
def P (R a t : ℕ) := 65535+589824*(a+periodo R*t)
def Pareja (D R x : ℕ) := 2≤D ∧ D≤R ∧ Datos x (largo D) (R+1)

theorem cuenta (h : 2≤D) : 44≤largo D ∧ distancia (largo D)=D := by
  unfold distancia precio largo
  omega

theorem fabrica (h : 2≤D) (l : D≤R) :
    ∃ a<periodo R, ∀ t, Pareja D R (P R a t) := by
  have m := (cuenta h).1
  obtain ⟨a,u,f⟩ := elige m (by omega : 1≤R+1)
  have E : salto (largo D) (45*(R+1)) (45*(R+1)-(largo D+2))=periodo R := by
    unfold salto periodo largo
    rw [show 24+20*(D/2)+D%2-14+(45*(R+1)-(24+20*(D/2)+D%2+2))=45*R+29 by omega,
      show 45*(R+1)-2=45*R+43 by omega]
  rw [E] at u
  unfold Y at f
  rw [E] at f
  exact ⟨a,u,fun t=>⟨h,l,f t⟩⟩

theorem par (a : Pareja D R x) :
    x%589824=65535 ∧ (x/2)%589824=327679 ∧ viajero x ∧ viajero (x/2) ∧ x/2<x := by
  obtain ⟨u,v,p,q,_,l⟩ := padres a.2.2.lista
  exact ⟨u,v,p,q,l⟩

theorem marca (a : Pareja D R x) : Ruta (ventana 45) x (x/2) D (1,0) := by
  have := ida a.2.2
  rwa [(cuenta a.1).2] at this

theorem llegada (a : Pareja D R x) : cadena 45 D x (x/2) :=
  CodexBDistanciaConCoordenadas.olvida (marca a)

theorem unica (a : Pareja D R x) (q : y<x) (l : k≤R)
    (e : Ruta (ventana 45) x y k u) : y=x/2 ∧ u=(1,0) ∧ D≤k := by
  have g := coordenadas a.2.2 q (by omega) e
  rwa [(cuenta a.1).2] at g

theorem todo_menor (a : Pareja D R x) (q : y<x)
    (e : cadena 45 k x y) : D≤k ∧ (k≤R → y=x/2) := by
  have h := a.2.1
  by_cases u : k≤R
  · obtain ⟨_,z⟩ := CodexBDistanciaConCoordenadas.registra e
    obtain ⟨r,_,s⟩ := unica a q u z
    exact ⟨s,fun _=>r⟩
  omega

theorem heredada (a : Pareja D R x) (q : y<x/2)
    (e : cadena 45 k (x/2) y) : R<k := by
  by_contra! l
  exact CodexBMinimoDeLaPareja.radio a.2.2 q (by omega) e

theorem juntas (a : Pareja D R x) :
    Minima x ∧ Minima (x/2) ∧ Descarta x (x/2) ∧
    ∀ i, 0 < i → i≤largo D+2 → x < iterar i x := by
  obtain ⟨h,l,f⟩ := a
  obtain ⟨p,q⟩ := CodexBMinimoDeLaPareja.ambas f (by omega)
  exact ⟨p,q,CodexBMasAllaDeLosPatrones.descarta f.lista⟩

theorem demora (a : Pareja D R x) (q : y<x/2) {i j : ℕ} (l : i≤45*R)
    (e : iterar j y = iterar i (x/2)) :
    peso i (x/2)+45*(R+1)<peso j y :=
  CodexBMinimoDeLaPareja.demora a.2.2 q (by omega) e

end CodexBDistanciaElegida
#print axioms CodexBDistanciaElegida.cuenta
#print axioms CodexBDistanciaElegida.fabrica
#print axioms CodexBDistanciaElegida.par
#print axioms CodexBDistanciaElegida.marca
#print axioms CodexBDistanciaElegida.unica
#print axioms CodexBDistanciaElegida.todo_menor
#print axioms CodexBDistanciaElegida.heredada
#print axioms CodexBDistanciaElegida.juntas
#print axioms CodexBDistanciaElegida.demora
