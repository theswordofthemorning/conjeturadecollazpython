import CodexBUnoOInfinitos
import CodexBOchentaYUnEnlaces

/- Codex B · El caso 327 se reconoce comparando dos ramas de
   la primera capa. El punto central a solas no basta. -/
namespace CodexBDosRamasDe327
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBCartografia
open CodexBComparacionDeRutas (valor Inversion)
open CodexBOrdenDeLaBola (Compatible Lectura)
open CodexBLeeElCentro (minimo)
open CodexBUnoOInfinitos (antes inversion)
variable {x y i j : ℕ} {u : Coordenadas}
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000

theorem datos : viajero 327 ∧ iterar 45 327=668 ∧ viajero 1395439 ∧ viajero 1395871 ∧
    anota 1395439 42 327 22 (20,5) ∧ anota 1395871 44 327 5 (39,17) := by
  unfold viajero anota marca
  decide +kernel

attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes

theorem traza (h : 4 < iterar 45 x) (a : i≤45) (b : j≤45)
    (g : iterar i x = iterar j x) : i=j := by
  suffices s : ∀ m n, m≤45 → n≤45 → iterar m x = iterar n x → m≤n by
    exact le_antisymm (s _ _ a b g) (s _ _ b a g.symm)
  intro m n p q e
  by_contra! l
  have t := continua e (45-n)
  rw [Nat.add_sub_of_le q,show m+(45-n)=45+(m-n) by omega,sumar] at t
  have c := Cota.tope (m-n) (iterar 45 x)
  exact CodexBRetorno5947.sin_retorno
    (k:=m-n+peso (m-n) (iterar 45 x)) h (by omega) (by omega)
    (by rw [CodexBUveReal.atajo,t])

theorem unico (h : 4 < iterar 45 x) (r : Lectura 0 x y u) : u=0 := by
  rcases r with ⟨n,b,a⟩|⟨⟨n,b,v,a⟩,z,t,w,e,⟨m,c,d⟩,g⟩
  · obtain rfl : n=0 := by omega
    cases a
    rfl
  obtain rfl : n=0 := by omega
  obtain rfl : m=0 := by omega
  cases a
  cases d
  obtain ⟨_,_,i,j,k,l,f,s⟩ := e
  rw [traza h k l f,sub_self] at s
  rw [g,←s,add_zero]

theorem inferior (p : viajero x) (h : 4 < iterar 45 x) : 0<minimo x := by
  apply (antes p).mpr
  intro a b u v c d _
  rw [unico h c,unico h d]

theorem par : Inversion 1 327 := by
  obtain ⟨p,_,q,r,h,s⟩ := datos
  refine ⟨1395439,1395871,1,1,(20,5),(39,17),by decide,le_rfl,le_rfl,
    camino ⟨q,p,42,22,by unfold ventana;decide,by unfold ventana;decide,h⟩,
    camino ⟨r,p,44,5,by unfold ventana;decide,by unfold ventana;decide,s⟩,?_⟩
  have g := CodexBImparAntesDeInvertir.angulos
    (by decide +kernel : (2:ℕ)^20*3^17>2^39*3^5)
  unfold valor
  change CodexBCosteDelUno.angulo 39 17<CodexBCosteDelUno.angulo 20 5 at g
  unfold CodexBCosteDelUno.angulo at g
  norm_num at g ⊢
  exact g

theorem radio : minimo 327=1 := by
  have c := inferior datos.1 (by rw [datos.2.1];decide)
  have b := inversion datos.1 par
  omega

end CodexBDosRamasDe327
#print axioms CodexBDosRamasDe327.datos
#print axioms CodexBDosRamasDe327.traza
#print axioms CodexBDosRamasDe327.inferior
#print axioms CodexBDosRamasDe327.par
#print axioms CodexBDosRamasDe327.radio
