import CodexBImparAntesDeInvertir
import CodexBCoordenadasEn45
import CodexBRedEnUno

/- Codex B · Una inversión a un enlace sólo se puede observar en
   la componente del 1. En toda ella se llega a una inversión que
   ocurre antes del ciclo. Por tanto la presencia de tal arista en
   la componente caracteriza el destino, sin cota de distancia. -/
namespace CodexBInversionLocal
open Salidas (iterar)
open Reinicios (peso)
open Hienas IgualdadIdentitaria
open CodexBIdentidad (shortcut)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBCartografia (marca Ruta ventana realiza)
open CodexBImparAntesDeInvertir (corta)
open CodexBCoordenadasEn45 (registra)
variable {x a b i j : ℕ}
set_option maxRecDepth 28000
set_option maxHeartbeats 14000000

def Arista (a b i j : ℕ) :=
  viajero a ∧ viajero b ∧ a<b ∧ i≤45 ∧ j≤45 ∧
    iterar i a = iterar j b ∧ 2^j*3^peso i a<2^i*3^peso j b

def Ve (x : ℕ) :=
  ∃ a b i j n u, Arista a b i j ∧ 2 < iterar i a ∧ Ruta (ventana 45) x a n u

theorem ejemplo : Arista 8751 8895 34 45 ∧ iterar 34 8751=8 ∧
    iterar 33 8751=5 ∧ iterar 44 8895=16 := by
  unfold Arista viajero
  decide +kernel

theorem copia : viajero 338151365157423 ∧ viajero 316659348808383 ∧
    iterar 34 338151365157423=282429536489 ∧ iterar 45 316659348808383=282429536489 ∧
    peso 34 338151365157423=15 ∧ peso 45 316659348808383=22 ∧
    316659348808383<338151365157423 := by
  unfold viajero
  decide +kernel

attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes

theorem acierta (e : Arista a b i j) :
    Identicos a 1 ∧ Identicos b 1 ∧ ∃ k < i, iterar k a%2=1 ∧ iterar k a<640 := by
  obtain ⟨p,_,g,h,l,t,u⟩ := e
  have q : 0<a := lt_of_lt_of_le (by decide : 0<27) (grande p)
  obtain ⟨k,v,w,r⟩ := corta q g.le h l t u
  have a₁ : Identicos a 1 := identicos_trans
    ((shortcut a (iterar k a)).mpr ⟨k,0,by rw [iterar]⟩)
    (CodexBCartaEnUno.lab _ (BasesPadres.positivo k a q) (by omega))
  exact ⟨a₁,identicos_trans ((shortcut b a).mpr ⟨j,i,t.symm⟩) a₁,k,v,w,r⟩

theorem criterio (p : viajero x) : Ve x ↔ Identicos x 1 := by
  constructor
  · rintro ⟨a,b,i,j,n,u,f,_,r⟩
    obtain ⟨s,t,h⟩ := realiza r
    exact identicos_trans ((shortcut _ _).mpr ⟨s,t,h.1⟩) (acierta f).1
  intro h
  obtain ⟨e,t,_⟩ := ejemplo
  obtain ⟨s,l,g⟩ := (shortcut _ _).mp (identicos_trans h (identicos_symm (acierta e).1))
  exact ⟨_,_,_,_,_,_,e,by omega,registra p e.1 g⟩

theorem solo_orden (p : viajero x) :
    (∃ a b i j n u, Arista a b i j ∧ Ruta (ventana 45) x a n u) ↔ Identicos x 1 := by
  constructor
  · rintro ⟨a,b,i,j,n,u,f,r⟩
    obtain ⟨s,t,h⟩ := realiza r
    exact identicos_trans ((shortcut _ _).mpr ⟨s,t,h.1⟩) (acierta f).1
  intro h
  obtain ⟨a,b,i,j,n,u,f,_,r⟩ := (criterio p).mpr h
  exact ⟨a,b,i,j,n,u,f,r⟩

end CodexBInversionLocal
#print axioms CodexBInversionLocal.ejemplo
#print axioms CodexBInversionLocal.copia
#print axioms CodexBInversionLocal.acierta
#print axioms CodexBInversionLocal.criterio
#print axioms CodexBInversionLocal.solo_orden
